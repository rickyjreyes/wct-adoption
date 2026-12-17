"""Validate per-paper correspondence records and compute the protocol quantities.

Usage:
- `python3 Correspondence/tools/metrics.py`: validate, then write
  `Papers/CorrespondenceMatrix.md`, `Correspondence/metrics.json` and
  `SemanticAudit/CorrespondenceLedger.lean`.
- `python3 Correspondence/tools/metrics.py --check`: validate, then fail if any generated file
  differs from what is committed.

Classes, mutually exclusive, one per item:

| Code | Class |
|---|---|
| E | EXACT_MATCH |
| Q | EQUIVALENT_MATCH |
| K | CONDITIONAL_MATCH |
| S | SPECIALIZATION |
| G | GENERALIZATION |
| P | PARTIAL_MATCH |
| T | STRUCTURAL_MATCH |
| NO | NO_MATCH |
| INC | INCOMPATIBLE |
| UNR | UNRESOLVED |
| NC | NOT_CHECKED |

Quantities:
- N = enumerated items.
- C = conclusively assessed items = E+Q+K+S+G+P+T+NO+INC (UNRESOLVED and NOT_CHECKED are not
  assessed).
- Coverage = 100 C/N.
- Exact/equivalent match rate = 100 (E+Q)/C.
- Confirmed exact/equivalent paper overlap = 100 (E+Q)/N.
- Broader verified correspondence rate = 100 (E+Q+S+G+P+T)/C.
- Broader confirmed paper overlap = 100 (E+Q+S+G+P+T)/N.

A zero denominator prints "unknown". When a paper's extraction is incomplete (a component is
inaccessible, so the true N is unknown), N is printed as "n+". Coverage and the two
paper-overlap figures are then upper bounds and print as "<=x"; the match rates over C are
unaffected.

Second-protocol table (request of 2026-12-15), computed from the same classes:
X = E (exact), Q (equivalent), K (conditional), G = S+G (specialization/generalization),
S = P+T (partial/structural), U = NO+INC (unmatched, incompatibles also listed apart),
R = UNR (unresolved). E_x (extracted) = enumerated items; L = items with an independent Lean
formalization of the external object (a record field `lean.external`, or a bridge theorem,
which states the external object in its own variables). Rates are printed over C and over N;
an incomplete extraction marks N as "n+" and the figures over N as provisional.
Inventory aggregates (WCT 286, RCA 81, from References/identity_crosswalk.json, visible
records) count papers completed (complete extraction, NC = UNR = 0), partial, and not started.

Validation rules:
- every match class (E Q S G P T) names a bridge declaration and at least one Reyes item;
- INCOMPATIBLE names an obstruction declaration;
- NO_MATCH carries a corpus-search record;
- every cited Reyes item exists in the registry or in reyes_paper_items.json;
- every cited Lean declaration is emitted into the generated ledger, which CI elaborates and
  axiom-audits, so a missing or axiom-dependent declaration fails the build."""
import json, os, sys, glob, re
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
C = os.path.join(ROOT, 'Correspondence')
CLASSES = {'EXACT_MATCH': 'E', 'EQUIVALENT_MATCH': 'Q', 'CONDITIONAL_MATCH': 'K', 'SPECIALIZATION': 'S',
           'GENERALIZATION': 'G', 'PARTIAL_MATCH': 'P', 'STRUCTURAL_MATCH': 'T', 'NO_MATCH': 'NO',
           'INCOMPATIBLE': 'INC', 'UNRESOLVED': 'UNR', 'NOT_CHECKED': 'NC'}
MATCH = {'E', 'Q', 'K', 'S', 'G', 'P', 'T'}
ASSESSED = ('E', 'Q', 'K', 'S', 'G', 'P', 'T', 'NO', 'INC')
DISTINCT = {'established', 'reyes_distinctive', 'reyes_combination', 'undetermined'}
def load_reyes_ids():
    ids = {i['rid'] for i in json.load(open(os.path.join(C, 'reyes_registry.json')))['items']}
    p = os.path.join(C, 'reyes_paper_items.json')
    if os.path.exists(p):
        ids |= {i['rid'] for i in json.load(open(p))['items']}
    return ids
def pct(num, den, bound=False):
    if den == 0: return 'unknown'
    v = 100.0 * num / den
    return ('≤' if bound and num > 0 else '') + f'{v:.1f}'
def prov(num, den, complete):
    if den == 0: return 'unknown'
    return f'{100.0 * num / den:.1f}' + ('' if complete else ' (prov.)')
def permanent_id(d):
    if d.get('permanent_id'): return d['permanent_id']
    pid = d['pid']
    if pid.startswith('arXiv:'): return '10.48550/arXiv.' + pid[6:]
    if pid.startswith('doi:'): return pid[4:]
    return pid
def main(check):
    reyes = load_reyes_ids()
    xall = json.load(open(os.path.join(ROOT, 'References', 'identity_crosswalk.json')))
    xw = [r for r in xall if not r['hidden_from_ledger']]
    hidden = {r['permanent_id'] for r in xall if r['hidden_from_ledger']}
    errs, papers, decls = [], [], []
    for f in sorted(glob.glob(os.path.join(C, 'papers', '*.json'))):
        d = json.load(open(f))
        pid = d['pid']
        cnt = {v: 0 for v in CLASSES.values()}
        seen = set(); nl = 0
        for it in d['items']:
            iid = it['id']
            if not iid.startswith(pid + '#'): errs.append(f'{iid}: id must start with {pid}#')
            if iid in seen: errs.append(f'{iid}: duplicate')
            seen.add(iid)
            cl = CLASSES.get(it.get('classification'))
            if cl is None: errs.append(f'{iid}: bad class {it.get("classification")}'); continue
            cnt[cl] += 1
            lean = it.get('lean', {}) or {}
            if lean.get('external') or lean.get('bridge'): nl += 1
            if it.get('distinctiveness') and it['distinctiveness'] not in DISTINCT:
                errs.append(f'{iid}: bad distinctiveness {it["distinctiveness"]}')
            for r in it.get('reyes', []):
                if r not in reyes: errs.append(f'{iid}: unknown Reyes item {r}')
            if cl in MATCH:
                if not lean.get('bridge'): errs.append(f'{iid}: match without bridge')
                if not it.get('reyes'): errs.append(f'{iid}: match without Reyes item')
                if not it.get('relation'): errs.append(f'{iid}: match without relation text')
            if cl == 'K' and not it.get('assumptions'): errs.append(f'{iid}: CONDITIONAL_MATCH without assumptions')
            if cl == 'INC' and not lean.get('obstruction'): errs.append(f'{iid}: INCOMPATIBLE without obstruction')
            if cl == 'NO' and not it.get('search'): errs.append(f'{iid}: NO_MATCH without search record')
            if cl == 'UNR' and not it.get('rationale'): errs.append(f'{iid}: UNRESOLVED without rationale')
            for k in ('external', 'reyes', 'bridge', 'obstruction'):
                v = lean.get(k)
                for x in ([v] if isinstance(v, str) else (v or [])):
                    decls.append((x, iid, k))
        N = len(d['items'])
        complete = d.get('extraction_complete', False)
        Cc = sum(cnt[k] for k in ASSESSED)
        EQ = cnt['E'] + cnt['Q']
        B = sum(cnt[k] for k in MATCH)
        pmid = permanent_id(d)
        track = d.get('track') or next((('WCT' if r['track'] == 'physics' else 'RCA') for r in xall if r['permanent_id'] == pmid), '')
        papers.append({'pid': pid, 'permanent_id': pmid, 'track': track, 'visible': pmid not in hidden, 'doi': d.get('doi', ''),
                       'case': d.get('requested_case', ''), 'title': d.get('title', ''), 'N': N,
                       'complete': complete, 'C': Cc, 'L': nl, **cnt,
                       'X': cnt['E'], 'Gs': cnt['S'] + cnt['G'], 'Ss': cnt['P'] + cnt['T'], 'U': cnt['NO'] + cnt['INC'],
                       'R': cnt['UNR'], 'done': complete and cnt['NC'] == 0 and cnt['UNR'] == 0,
                       'coverage': pct(Cc, N, not complete), 'eq_rate': pct(EQ, Cc),
                       'eq_overlap': pct(EQ, N, not complete), 'broad_rate': pct(B, Cc),
                       'broad_overlap': pct(B, N, not complete), 'attribution': d.get('attribution', {}),
                       'EQ': EQ, 'B': B, 'file': os.path.relpath(f, ROOT)})
        if pmid not in {r['permanent_id'] for r in xall}:
            errs.append(f'{pid}: permanent id {pmid} not in the inventory crosswalk')
    if errs:
        print('\n'.join(errs)); sys.exit(1)
    agg = {}
    for tr, tot_n in (('WCT', sum(1 for r in xw if r['track'] == 'physics')), ('RCA', sum(1 for r in xw if r['track'] == 'ai'))):
        ps = [p for p in papers if p['track'] == tr and p['visible']]
        a = {'inventory': tot_n, 'records': len(ps), 'hidden_records': sum(1 for p in papers if p['track'] == tr and not p['visible']), 'completed': sum(p['done'] for p in ps),
             'partial': sum(not p['done'] for p in ps), 'not_started': tot_n - len(ps)}
        for k in ('N', 'C', 'L', 'X', 'Q', 'K', 'Gs', 'Ss', 'U', 'INC', 'R', 'NC'):
            a[k] = sum(p[k] for p in ps)
        agg[tr] = a
    outs = {}
    outs['Correspondence/metrics.json'] = json.dumps({'papers': papers, 'aggregate': agg}, indent=1, ensure_ascii=False) + '\n'
    L = ['# Mathematical correspondence matrix', '',
         'Generated by `Correspondence/tools/metrics.py` from `Correspondence/papers/*.json`; do not edit by hand.',
         'Definitions: `Correspondence/README.md`. Citation, priority and attribution are recorded separately and do not enter any figure.', '',
         '## Inventory progress', '',
         '| Track | Inventory | Records | Completed | Partial | Not started | N | C | L | X | Q | K | G | S | U | (INC) | R |',
         '|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
    for tr, a in agg.items():
        L.append(f"| {tr} | {a['inventory']} | {a['records']} | {a['completed']} | {a['partial']} | {a['not_started']} | {a['N']} | {a['C']} | {a['L']} | "
                 f"{a['X']} | {a['Q']} | {a['K']} | {a['Gs']} | {a['Ss']} | {a['U']} | {a['INC']} | {a['R']} |")
    L += ['', 'Inventory progress counts visible inventory records only. Records of hidden inventory entries (prior-art and control works): '
          + ', '.join(f"`{p['pid']}`" for p in papers if not p['visible']) + '.']
    L += ['', '## Per-paper metrics (second protocol)', '',
          'X exact, Q equivalent, K conditional, G specialization+generalization, S partial+structural, U unmatched (NO+INC), R unresolved. '
          'E_x = extracted = N. Figures over N are provisional when the extraction is incomplete (N printed "n+").', '',
          '| Track | Paper | Permanent id | N | E_x | C | L | X | Q | K | G | S | U | R | E_x/N | C/N | L/N | (X+Q)/C | (X+Q)/N |',
          '|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|---|---|---|']
    for p in papers:
        n = f"{p['N']}" + ('' if p['complete'] else '+'); c = p['complete']
        L.append(f"| {p['track']} | {p['case']} {p['title']} | {p['permanent_id']} | {n} | {n} | {p['C']} | {p['L']} | {p['X']} | {p['Q']} | {p['K']} | "
                 f"{p['Gs']} | {p['Ss']} | {p['U']} | {p['R']} | {prov(p['N'], p['N'], c)} | {prov(p['C'], p['N'], c)} | {prov(p['L'], p['N'], c)} | "
                 f"{pct(p['EQ'], p['C'])} ({p['EQ']}/{p['C']}) | {prov(p['EQ'], p['N'], c)} ({p['EQ']}/{n}) |")
    L += ['', '## First-protocol table', '',
         '| Paper | DOI | Total mathematics | Checked | Exact | Equivalent | Partial | Coverage % | Exact/equivalent match % | Broader match % | Confirmed paper overlap % |',
         '|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
    for p in papers:
        n = f"{p['N']}" + ('' if p['complete'] else '+')
        L.append(f"| {p['case']} {p['title']} (`{p['pid']}`) | {p['doi']} | {n} | {p['C']} | {p['E']} | {p['Q']} | {p['P']} | "
                 f"{p['coverage']} | {p['eq_rate']} | {p['broad_rate']} | {p['eq_overlap']} / {p['broad_overlap']} |")
    L += ['', '"Confirmed paper overlap" shows exact+equivalent / broader (all match classes), both over N.', '',
          '## Auditable numerators and denominators', '',
          '| Paper | N | C | E | Q | K | S | G | P | T | NO | INC | UNR | NC | Coverage C/N | (E+Q)/C | match/C | (E+Q)/N | match/N |',
          '|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|---|---|---|']
    for p in papers:
        n = f"{p['N']}" + ('' if p['complete'] else '+')
        L.append(f"| `{p['pid']}` | {n} | {p['C']} | {p['E']} | {p['Q']} | {p['K']} | {p['S']} | {p['G']} | {p['P']} | {p['T']} | {p['NO']} | {p['INC']} | {p['UNR']} | {p['NC']} | "
                 f"{p['C']}/{n} | {p['EQ']}/{p['C']} | {p['B']}/{p['C']} | {p['EQ']}/{n} | {p['B']}/{n} |")
    L += ['', '## Attribution evidence (separate from all figures)', '',
          '| Paper | Distinctiveness | Reyes precedence | Earlier antecedents | Citation of Reyes | Transmission evidence | Attribution status |',
          '|---|---|---|---|---|---|---|']
    for p in papers:
        a = p['attribution']
        if a:
            L.append(f"| `{p['pid']}` | {a.get('distinctiveness','')} | {a.get('precedence','')} | {a.get('antecedents','')} | {a.get('citation','')} | {a.get('transmission','')} | {a.get('status','')} |")
    tot = {k: sum(p[k] for p in papers) for k in ('N', 'C', 'E', 'Q', 'K', 'S', 'G', 'P', 'T', 'NO', 'INC', 'UNR', 'NC', 'EQ', 'B', 'L')}
    L += ['', f"Totals over {len(papers)} papers: N={tot['N']}, C={tot['C']}, L={tot['L']}, E={tot['E']}, Q={tot['Q']}, K={tot['K']}, S={tot['S']}, G={tot['G']}, "
          f"P={tot['P']}, T={tot['T']}, NO={tot['NO']}, INC={tot['INC']}, UNR={tot['UNR']}, NC={tot['NC']}.", '']
    outs['Papers/CorrespondenceMatrix.md'] = '\n'.join(L)
    uniq = sorted({x for x, _, _ in decls})
    led = ['import Bridges', 'import External', 'import RCA', 'import WCT', 'import Counterexamples', '',
           '/-! Generated by `Correspondence/tools/metrics.py`. Every Lean declaration cited by a',
           'correspondence record is elaborated here and its axioms are printed; CI rejects any',
           'axiom outside `propext`, `Classical.choice`, `Quot.sound`. -/', '']
    led += [f'#print axioms {x}' for x in uniq]
    outs['SemanticAudit/CorrespondenceLedger.lean'] = '\n'.join(led) + '\n'
    bad = []
    for rel, txt in outs.items():
        path = os.path.join(ROOT, rel)
        if check:
            if not os.path.exists(path) or open(path).read() != txt: bad.append(rel)
        else:
            open(path, 'w').write(txt)
    if bad:
        print('stale generated files:', bad); sys.exit(1)
    print(f'{len(papers)} papers, {tot["N"]} items, {len(uniq)} Lean declarations cited; OK')
if __name__ == '__main__':
    main('--check' in sys.argv)
