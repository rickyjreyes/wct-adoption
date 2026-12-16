#!/usr/bin/env python3
"""Convergence report in the eight-category protocol (Papers/ConvergenceAudit.md).

Inputs: the per-paper item records (Correspondence/papers/*.json), the cross-repository screen
(Correspondence/crossrepo/screen.json) and its adjudication (Correspondence/crossrepo/adjudication.json).

Category map (mutually exclusive, one per item):
  Exact       EXACT_MATCH, EQUIVALENT_MATCH
  Derived     SPECIALIZATION            (the external claim is an instance of a Reyes result)
  Partial     CONDITIONAL_MATCH, GENERALIZATION, PARTIAL_MATCH
  Structural  STRUCTURAL_MATCH          (analogy only; not convergence)
  Compared, no match  NO_MATCH
  Incompatible INCOMPATIBLE
  Unresolved  UNRESOLVED, NOT_CHECKED
Formalized = items with at least one cited external or bridge Lean declaration.
Compared = Exact + Derived + Partial + Structural + NO_MATCH + Incompatible.
Coverage = Compared/Total; verified convergence = (Exact + Derived)/Compared;
publication-wide convergence = (Exact + Derived)/Total. A total is printed "n+" (and the
percentages over it marked provisional) when the record's extraction is incomplete.

Usage: convergence.py [--check]
"""
import json, os, sys, glob, collections
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
C = os.path.join(ROOT, 'Correspondence')
OUT = os.path.join(ROOT, 'Papers', 'ConvergenceAudit.md')
CAT = {'EXACT_MATCH': 'exact', 'EQUIVALENT_MATCH': 'exact', 'SPECIALIZATION': 'derived',
       'CONDITIONAL_MATCH': 'partial', 'GENERALIZATION': 'partial', 'PARTIAL_MATCH': 'partial',
       'STRUCTURAL_MATCH': 'structural', 'NO_MATCH': 'nomatch', 'INCOMPATIBLE': 'incompatible',
       'UNRESOLVED': 'unresolved', 'NOT_CHECKED': 'unresolved'}
COLS = ['total', 'formalized', 'compared', 'exact', 'derived', 'partial', 'structural', 'nomatch',
        'incompatible', 'unresolved']


def pct(a, b, prov=False):
    if not b:
        return 'unknown'
    return '%.1f%s' % (100.0 * a / b, ' (prov.)' if prov else '')


def lean_cited(it):
    L = it.get('lean') or {}
    return any(L.get(k) for k in ('external', 'bridge'))


def paper_rows():
    rows = []
    for p in sorted(glob.glob(os.path.join(C, 'papers', '*.json'))):
        d = json.load(open(p))
        c = collections.Counter()
        for it in d['items']:
            c['total'] += 1
            c[CAT.get(it.get('classification'), 'unresolved')] += 1
            if lean_cited(it):
                c['formalized'] += 1
        c['compared'] = sum(c[k] for k in ('exact', 'derived', 'partial', 'structural', 'nomatch', 'incompatible'))
        rows.append((d, c))
    return rows


def table(rows):
    out = ['| Track | Case | Permanent id | Total | Formalized | Compared | Exact | Derived | Partial | Structural | No match | Incompatible | Unresolved | Coverage | Verified convergence | Publication-wide convergence |',
           '|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|---|']
    agg = {'WCT': collections.Counter(), 'RCA': collections.Counter()}
    aggprov = {'WCT': False, 'RCA': False}
    for d, c in rows:
        complete = bool(d.get('extraction_complete'))
        prov = not complete
        tot = '%d%s' % (c['total'], '' if complete else '+')
        case = d.get('requested_case', '').split('(')[0].strip() or d['pid']
        pid = d.get('permanent_id') or d.get('doi') or d['pid']
        conv = c['exact'] + c['derived']
        out.append('| %s | %s | %s | %s | %d | %d | %d | %d | %d | %d | %d | %d | %d | %s | %s | %s |' % (
            d.get('track') or 'WCT', case, pid, tot, c['formalized'], c['compared'], c['exact'], c['derived'],
            c['partial'], c['structural'], c['nomatch'], c['incompatible'], c['unresolved'],
            pct(c['compared'], c['total'], prov), pct(conv, c['compared']), pct(conv, c['total'], prov)))
        t = d.get('track') or 'WCT'
        agg[t].update(c)
        aggprov[t] |= prov
    out.append('')
    out.append('| Track | Records | Total | Formalized | Compared | Exact | Derived | Partial | Structural | No match | Incompatible | Unresolved | Coverage | Verified convergence | Publication-wide convergence |')
    out.append('|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|---|')
    for t in ('WCT', 'RCA'):
        c = agg[t]
        n = sum(1 for d, _ in rows if (d.get('track') or 'WCT') == t)
        conv = c['exact'] + c['derived']
        out.append('| %s | %d | %d%s | %d | %d | %d | %d | %d | %d | %d | %d | %d | %s | %s | %s |' % (
            t, n, c['total'], '+' if aggprov[t] else '', c['formalized'], c['compared'], c['exact'],
            c['derived'], c['partial'], c['structural'], c['nomatch'], c['incompatible'], c['unresolved'],
            pct(c['compared'], c['total'], aggprov[t]), pct(conv, c['compared']), pct(conv, c['total'], aggprov[t])))
    return out


def screen_section():
    scr = json.load(open(os.path.join(C, 'crossrepo', 'screen.json')))
    adj = json.load(open(os.path.join(C, 'crossrepo', 'adjudication.json')))
    man = json.load(open(os.path.join(C, 'crossrepo', 'manifest.json')))
    out = ['## Cross-repository screen', '',
           'Every external declaration formalised in this repository (External/**, the external part of '
           'Bridges/Correspondence/**, Counterexamples/**) was ranked against every declaration of the pinned '
           'Reyes corpus by normalised-statement similarity (`Correspondence/tools/crossrepo.py`: local names '
           'alpha-renamed, Mathlib spellings canonicalised, same-repository definitions unfolded once; names, '
           'docstrings and citations are not used). The screen proposes candidates; it proves nothing. Pairs '
           'whose best score is at least %.1f were adjudicated by hand; lower-scoring pairs are screened but '
           'not adjudicated.' % adj['threshold'], '',
           '| Reyes repository | Commit | Declarations |', '|---|---|---:|']
    for r in man['reyes']:
        out.append('| %s | %s | %d |' % (r['repo'], r['sha'][:10], r['declarations']))
    out += ['', '- Reyes declarations indexed: %d' % sum(r['declarations'] for r in man['reyes']),
            '- External declarations screened: %d' % len(scr),
            '- With best score ≥ %.1f (adjudicated): %d' % (adj['threshold'], sum(1 for x in scr if x['candidates'] and x['candidates'][0]['score'] >= adj['threshold'])), '']
    cnt = collections.Counter(e['verdict'] for e in adj['entries'])
    out += ['| Verdict | Pairs | Meaning |', '|---|---:|---|']
    meaning = {'BRIDGED': 'new Lean bridge, counted in the cross-repository ledger',
               'BRIDGED_SUPPORTING': 'Lean bridge between elementary supporting lemmas; not counted as substantive',
               'EXISTING_BRIDGE': 'already covered by an earlier bridge (no duplicate written)',
               'GENERIC': 'same elementary fact or technique on both sides; not counted',
               'LEXICAL': 'token overlap only; different facts'}
    for k in ('BRIDGED', 'BRIDGED_SUPPORTING', 'EXISTING_BRIDGE', 'GENERIC', 'LEXICAL'):
        out.append('| %s | %d | %s |' % (k, cnt.get(k, 0), meaning[k]))
    out += ['', '### Bridged and supporting pairs', '',
            '| External declaration | Reyes declaration | Class | Lean bridge | Note |', '|---|---|---|---|---|']
    for e in adj['entries']:
        if e['verdict'] in ('BRIDGED', 'BRIDGED_SUPPORTING'):
            out.append('| `%s` | %s `%s` | %s | %s | %s |' % (e['external'], e['reyes']['repo'], e['reyes']['name'],
                       e['class'], ', '.join('`%s`' % b.split('.')[-1] for b in e['lean_bridge']), e['note']))
    out += ['', '### Full adjudication list (best candidate per external declaration)', '',
            '| Score | External declaration | Best Reyes candidate | Verdict | Note |', '|---:|---|---|---|---|']
    for e in adj['entries']:
        sc = '%.2f' % e['score'] if e['score'] is not None else '—'
        out.append('| %s | `%s` | %s `%s` | %s | %s |' % (sc, e['external'], e['reyes']['repo'], e['reyes']['name'], e['verdict'], e['note']))
    if adj.get('scope_note'):
        out += ['', '**Scope.** ' + adj['scope_note']]
    if adj.get('band_review'):
        out += ['', '**Band 0.5–0.6.** ' + adj['band_review']]
    if adj.get('registry_fidelity'):
        out += ['', '### Registry fidelity (transcription vs Reyes Lean code)', '',
                'Bridges written against `WCT.Registry` depend on the transcription being faithful. Every registry '
                'object with a Lean counterpart in the Reyes repositories is checked here against a pinned verbatim '
                'copy (`WCT/Pinned/WCTLeanCore.lean`, `WCT/Pinned/PhaseLockingNearest.lean`), and the Reyes theorems '
                'are transferred back to the bridged external objects.', '',
                '| Registry object | Reyes Lean object | Relation | Fidelity theorem | Transferred results |', '|---|---|---|---|---|']
        for f in adj['registry_fidelity']:
            out.append('| `%s` | %s | %s | `%s` | %s |' % (f['registry'], f['reyes'], f['relation'], f['lean'].replace('Bridges.Correspondence.RegistryFidelity.', ''),
                       ', '.join('`%s`' % t.split('.')[-1] for t in f['transfer']) or '—'))
    if adj.get('priority_targets'):
        out += ['', '### Priority targets (§3): search ledger and outcome', '',
                'Each target was searched over all indexed Reyes declarations, by name and normalised statement, with '
                'the regular expression shown. A zero-hit search is recorded as an absence in the Reyes Lean corpus, '
                'not as an absence in the Reyes papers.', '',
                '| Target | Search (pattern: hits) | Outcome | Lean modules | Note |', '|---|---|---|---|---|']
        for t in adj['priority_targets']:
            srch = t['search']
            if 'pattern' in srch:
                ss = '`%s`: %d %s' % (srch['pattern'].replace('|', '\\|'), srch['hits'], srch['by_repo'] or '')
            else:
                ss = '; '.join('%s `%s`: %d' % (k, v['pattern'].replace('|', '\\|'), v['hits']) for k, v in srch.items())
            out.append('| %s | %s | %s | %s | %s |' % (t['target'], ss, t['verdict'], ', '.join(t['modules']) or '—', t['note']))
    return out


def ledger_section():
    led = json.load(open(os.path.join(C, 'crossrepo', 'chronology.json')))
    out = ['## Chronology and adoption ledger (cross-repository bridges)', '',
           'Convergence, priority and adoption are separate fields. A Reyes repository commit date is the '
           'earliest verifiable timestamp of the Reyes Lean statement, not of the underlying idea; external '
           'dates are first public versions. No entry is evidence of transmission.', '',
           '| External statement | External first version | Reyes statement | Reyes earliest commit | Transformation | Predates both | Stronger side | Adoption |',
           '|---|---|---|---|---|---|---|---|']
    for e in led:
        out.append('| %s | %s | %s | %s | %s | %s | %s | %s |' % (e['external'], e['external_date'], e['reyes'],
                   e['reyes_date'], e['transformation'], e['predates_both'], e['stronger'], e['adoption']))
    return out


def main(check):
    rows = paper_rows()
    lines = ['# Convergence audit (eight-category protocol)', '',
             'Generated by `Correspondence/tools/convergence.py`; do not edit by hand. Categories are mutually '
             'exclusive per item (map in the tool docstring). Elementary supporting lemmas are not items. '
             'Unexamined claims are Unresolved, never No match. Citation, priority and adoption do not enter any figure.',
             '', '## Per-publication convergence (item records)', ''] + table(rows) + [''] + screen_section() + [''] + ledger_section() + ['']
    text = '\n'.join(lines)
    if check:
        if not os.path.exists(OUT) or open(OUT).read() != text:
            print('stale Papers/ConvergenceAudit.md: run convergence.py'); sys.exit(1)
        print('ConvergenceAudit OK')
    else:
        open(OUT, 'w').write(text)
        print('wrote', OUT)


if __name__ == '__main__':
    main('--check' in sys.argv)
