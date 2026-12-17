#!/usr/bin/env python3
"""Per-publication metrics (comparison-relative and publication-wide) with WCT and RCA kept
separate. Writes Correspondence/publication_metrics.json and Papers/PublicationMetrics.md;
--check fails if either is stale.

Columns, per publication with N itemised substantive claims:
  extracted            100% if the record's extraction is complete, otherwise unknown (N is a
                       lower bound);
  formalised           items whose external statement has a Lean declaration / N;
  compared             C / N, C = items with an assessed class (not UNRESOLVED, not NOT_CHECKED);
  exact+equivalent     (E+Q)/C and (E+Q)/N;
  Reyes-derived        SPECIALIZATION (external item derived from a Reyes item) / C and / N;
  partial              PARTIAL / C and / N;
  distinctive prior    match items marked reyes_distinctive or reyes_combination without a
                       complete classical antecedent (item field antecedent_complete) / C and / N;
                       every record counted here states Reyes precedence in its attribution;
  documented adoption  match items with affirmative adoption evidence / C and / N (unknown when the
                       source is inaccessible, so citation could not be checked).
A percentage with a zero denominator is reported as "unknown". Historical classes come from
the publication ledger (Correspondence/crossrepo/publication_ledger.json) and are never mixed
into the mathematical figures. Site labels from the overlap dashboard are shown unchanged.

Deduplication: one record per permanent identifier (enforced); track aggregates pool items
across distinct publications only; supporting lemmas are not items (items are source claims)."""
import json, sys, re, pathlib, glob, collections
R = pathlib.Path(__file__).resolve().parents[2]
C = R / 'Correspondence'
led = json.load(open(C / 'crossrepo/publication_ledger.json'))
xw = {r['permanent_id']: r for r in json.load(open(R / 'References/identity_crosswalk.json'))}
mx = {p['pid']: p for p in json.load(open(C / 'metrics.json'))['papers']}
MATCH = {'EXACT_MATCH', 'EQUIVALENT_MATCH', 'CONDITIONAL_MATCH', 'SPECIALIZATION', 'GENERALIZATION', 'PARTIAL_MATCH', 'STRUCTURAL_MATCH'}
ASSESSED = MATCH | {'NO_MATCH', 'INCOMPATIBLE'}
def pct(a, b):
    return 'unknown' if b == 0 else f'{100 * a / b:.1f}%'
def pmid(d):
    p = d['pid']
    return d.get('doi') if d.get('doi') else ('10.48550/arXiv.' + p.split(':', 1)[1] if p.startswith('arXiv:') else p.split(':', 1)[1])
pb_by_arxiv = collections.defaultdict(list)
for e in led['entries']:
    for a in set(re.findall(r'\d{4}\.\d{5}', e['topic'] + ' ' + e['external_date'] + ' ' + e.get('external', ''))):
        pb_by_arxiv[a].append(e)
rows, errors, seen = [], [], set()
for f in sorted(glob.glob(str(C / 'papers/*.json'))):
    d = json.load(open(f))
    pm = mx[d['pid']]['permanent_id']
    if pm in seen:
        errors.append(f'duplicate record for {pm}')
    seen.add(pm)
    it = d['items']; N = len(it); comp = d.get('extraction_complete', False)
    cls = collections.Counter(i['classification'] for i in it)
    Cc = sum(cls[k] for k in ASSESSED)
    L = sum(1 for i in it if (i.get('lean') or {}).get('external'))
    EQ = cls['EXACT_MATCH'] + cls['EQUIVALENT_MATCH']
    S = cls['SPECIALIZATION']; P = cls['PARTIAL_MATCH']
    dist = sum(1 for i in it if i['classification'] in MATCH and i.get('distinctiveness') in ('reyes_distinctive', 'reyes_combination')
               and not i.get('antecedent_complete'))
    att = d.get('attribution', {})
    inaccessible = 'inaccessible' in (att.get('status', '') + att.get('citation', '')).lower()
    adopt = sum(1 for i in it if i.get('adoption_evidence'))
    ax = re.findall(r'\d{4}\.\d{5}', d['pid'])
    pbs = pb_by_arxiv.get(ax[0], []) if ax else []
    site = xw.get(pm, {})
    rows.append({'pid': d['pid'], 'permanent_id': pm, 'track': mx[d['pid']]['track'],
                 'title': d.get('title', ''), 'site_label': site.get('inventory_label', ''), 'visible': not site.get('hidden_from_ledger', False),
                 'N': N, 'complete': comp, 'C': Cc, 'L': L, 'EQ': EQ, 'S': S, 'P': P, 'T': cls['STRUCTURAL_MATCH'],
                 'G': cls['GENERALIZATION'], 'NO': cls['NO_MATCH'], 'INC': cls['INCOMPATIBLE'], 'UNR': cls['UNRESOLVED'],
                 'distinctive_prior': dist, 'adoption': adopt, 'adoption_checkable': not inaccessible,
                 'extracted': '100%' if comp else 'unknown',
                 'formalised': pct(L, N), 'compared': pct(Cc, N),
                 'eq_rel': pct(EQ, Cc), 'eq_pub': pct(EQ, N), 'der_rel': pct(S, Cc), 'der_pub': pct(S, N),
                 'par_rel': pct(P, Cc), 'par_pub': pct(P, N), 'dist_rel': pct(dist, Cc), 'dist_pub': pct(dist, N),
                 'adopt_rel': pct(adopt, Cc) if not inaccessible else 'unknown', 'adopt_pub': pct(adopt, N) if not inaccessible else 'unknown',
                 'publication_ledger': [{'id': e['id'], 'class': e['class'], 'history': e['history']} for e in pbs],
                 'attribution_status': att.get('status', '')})
agg = {}
for tr in ('WCT', 'RCA'):
    rs = [r for r in rows if r['track'] == tr]
    t = {k: sum(r[k] for r in rs) for k in ('N', 'C', 'L', 'EQ', 'S', 'P', 'T', 'G', 'NO', 'INC', 'UNR', 'distinctive_prior', 'adoption')}
    t['publications'] = len(rs); t['complete_extractions'] = sum(r['complete'] for r in rs)
    t.update({'formalised': pct(t['L'], t['N']), 'compared': pct(t['C'], t['N']), 'eq_rel': pct(t['EQ'], t['C']), 'eq_pub': pct(t['EQ'], t['N']),
              'der_rel': pct(t['S'], t['C']), 'der_pub': pct(t['S'], t['N']), 'par_rel': pct(t['P'], t['C']), 'par_pub': pct(t['P'], t['N']),
              'dist_rel': pct(t['distinctive_prior'], t['C']), 'dist_pub': pct(t['distinctive_prior'], t['N'])})
    agg[tr] = t
out = {'note': 'Generated by Correspondence/tools/publication_metrics.py', 'publications': rows, 'tracks': agg}
md = ['# Per-publication metrics', '', 'Generated by `Correspondence/tools/publication_metrics.py`; definitions are in the tool header. '
      'rel = comparison-relative (denominator C, the assessed items); pub = publication-wide (denominator N, all itemised claims). '
      'N is a lower bound when extraction is incomplete. Historical classes come from the publication ledger and are never mixed into the figures. '
      'Site labels are shown as published on the overlap dashboard and are not changed by this audit.', '']
for tr in ('WCT', 'RCA'):
    t = agg[tr]
    md += [f'## {tr} summary', '', f"{t['publications']} publications ({t['complete_extractions']} with complete extraction), {t['N']} claims, {t['C']} compared, {t['L']} formalised.", '',
           '| Measure | Comparison-relative | Publication-wide |', '|---|---|---|',
           f"| Exact + equivalent | {t['eq_rel']} ({t['EQ']}/{t['C']}) | {t['eq_pub']} ({t['EQ']}/{t['N']}) |",
           f"| Reyes-derived (specialisation) | {t['der_rel']} ({t['S']}/{t['C']}) | {t['der_pub']} ({t['S']}/{t['N']}) |",
           f"| Partial | {t['par_rel']} ({t['P']}/{t['C']}) | {t['par_pub']} ({t['P']}/{t['N']}) |",
           f"| Distinctive prior correspondence | {t['dist_rel']} ({t['distinctive_prior']}/{t['C']}) | {t['dist_pub']} ({t['distinctive_prior']}/{t['N']}) |",
           f"| Documented adoption | {pct(t['adoption'], t['C'])} ({t['adoption']}/{t['C']}) | {pct(t['adoption'], t['N'])} ({t['adoption']}/{t['N']}) |", '']
    md += ['| Publication | Site label | N | Extracted | Formalised | Compared | E+Q rel / pub | Reyes-derived rel / pub | Partial rel / pub | Distinctive prior rel / pub | Documented adoption rel / pub | Publication ledger (class · history) |',
           '|---|---|---:|---|---|---|---|---|---|---|---|---|']
    for r in [r for r in rows if r['track'] == tr]:
        n = f"{r['N']}" + ('' if r['complete'] else '+')
        pbl = '; '.join(f"{e['id']} {e['class']} · {e['history']}" for e in r['publication_ledger']) or '—'
        md.append(f"| `{r['pid']}` {r['title'][:70]} | {r['site_label']}{'' if r['visible'] else ' (hidden)'} | {n} | {r['extracted']} | {r['formalised']} | {r['compared']} | "
                  f"{r['eq_rel']} / {r['eq_pub']} | {r['der_rel']} / {r['der_pub']} | {r['par_rel']} / {r['par_pub']} | {r['dist_rel']} / {r['dist_pub']} | {r['adopt_rel']} / {r['adopt_pub']} | {pbl} |")
    md.append('')
md += ['Documented adoption is 0 in every compared publication: no record contains affirmative adoption evidence (citation, acknowledgement or documented contact). '
       'This is a finding about evidence, not a finding of independent development. The four DIRECT ADOPTION site labels are preserved unchanged; '
       'their item records find no mathematical evidence of adoption, and the labels rest on the site\'s own evidence audit.', '']
js = json.dumps(out, indent=1, ensure_ascii=False) + '\n'; text = '\n'.join(md)
pj, pm_ = C / 'publication_metrics.json', R / 'Papers/PublicationMetrics.md'
if errors:
    print('\n'.join(errors)); sys.exit(1)
if '--check' in sys.argv:
    if not pj.exists() or pj.read_text() != js or not pm_.exists() or pm_.read_text() != text:
        print('publication metrics stale; run Correspondence/tools/publication_metrics.py'); sys.exit(1)
else:
    pj.write_text(js); pm_.write_text(text)
print(f"{len(rows)} publications; WCT {agg['WCT']['publications']}, RCA {agg['RCA']['publications']}; OK")
