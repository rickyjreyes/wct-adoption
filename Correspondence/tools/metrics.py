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
- C = conclusively assessed items = E+Q+S+G+P+T+NO+INC (UNRESOLVED and NOT_CHECKED are not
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
CLASSES = {'EXACT_MATCH': 'E', 'EQUIVALENT_MATCH': 'Q', 'SPECIALIZATION': 'S', 'GENERALIZATION': 'G',
           'PARTIAL_MATCH': 'P', 'STRUCTURAL_MATCH': 'T', 'NO_MATCH': 'NO', 'INCOMPATIBLE': 'INC',
           'UNRESOLVED': 'UNR', 'NOT_CHECKED': 'NC'}
MATCH = {'E', 'Q', 'S', 'G', 'P', 'T'}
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
def main(check):
    reyes = load_reyes_ids()
    errs, papers, decls = [], [], []
    for f in sorted(glob.glob(os.path.join(C, 'papers', '*.json'))):
        d = json.load(open(f))
        pid = d['pid']
        cnt = {v: 0 for v in CLASSES.values()}
        seen = set()
        for it in d['items']:
            iid = it['id']
            if not iid.startswith(pid + '#'): errs.append(f'{iid}: id must start with {pid}#')
            if iid in seen: errs.append(f'{iid}: duplicate')
            seen.add(iid)
            cl = CLASSES.get(it.get('classification'))
            if cl is None: errs.append(f'{iid}: bad class {it.get("classification")}'); continue
            cnt[cl] += 1
            lean = it.get('lean', {}) or {}
            for r in it.get('reyes', []):
                if r not in reyes: errs.append(f'{iid}: unknown Reyes item {r}')
            if cl in MATCH:
                if not lean.get('bridge'): errs.append(f'{iid}: match without bridge')
                if not it.get('reyes'): errs.append(f'{iid}: match without Reyes item')
                if not it.get('relation'): errs.append(f'{iid}: match without relation text')
            if cl == 'INC' and not lean.get('obstruction'): errs.append(f'{iid}: INCOMPATIBLE without obstruction')
            if cl == 'NO' and not it.get('search'): errs.append(f'{iid}: NO_MATCH without search record')
            if cl == 'UNR' and not it.get('rationale'): errs.append(f'{iid}: UNRESOLVED without rationale')
            for k in ('external', 'reyes', 'bridge', 'obstruction'):
                v = lean.get(k)
                for x in ([v] if isinstance(v, str) else (v or [])):
                    decls.append((x, iid, k))
        N = len(d['items'])
        complete = d.get('extraction_complete', False)
        Cc = sum(cnt[k] for k in ('E', 'Q', 'S', 'G', 'P', 'T', 'NO', 'INC'))
        EQ = cnt['E'] + cnt['Q']
        B = sum(cnt[k] for k in MATCH)
        papers.append({'pid': pid, 'doi': d.get('doi', ''), 'case': d.get('requested_case', ''),
                       'title': d.get('title', ''), 'N': N, 'complete': complete, 'C': Cc, **cnt,
                       'coverage': pct(Cc, N, not complete), 'eq_rate': pct(EQ, Cc),
                       'eq_overlap': pct(EQ, N, not complete), 'broad_rate': pct(B, Cc),
                       'broad_overlap': pct(B, N, not complete),
                       'EQ': EQ, 'B': B, 'file': os.path.relpath(f, ROOT)})
    if errs:
        print('\n'.join(errs)); sys.exit(1)
    outs = {}
    outs['Correspondence/metrics.json'] = json.dumps(papers, indent=1, ensure_ascii=False) + '\n'
    L = ['# Mathematical correspondence matrix', '',
         'Generated by `Correspondence/tools/metrics.py` from `Correspondence/papers/*.json`; do not edit by hand.',
         'Definitions: `Correspondence/README.md`. Citation, priority and attribution are recorded separately and do not enter any figure.', '',
         '| Paper | DOI | Total mathematics | Checked | Exact | Equivalent | Partial | Coverage % | Exact/equivalent match % | Broader match % | Confirmed paper overlap % |',
         '|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
    for p in papers:
        n = f"{p['N']}" + ('' if p['complete'] else '+')
        L.append(f"| {p['case']} {p['title']} (`{p['pid']}`) | {p['doi']} | {n} | {p['C']} | {p['E']} | {p['Q']} | {p['P']} | "
                 f"{p['coverage']} | {p['eq_rate']} | {p['broad_rate']} | {p['eq_overlap']} / {p['broad_overlap']} |")
    L += ['', '"Confirmed paper overlap" shows exact+equivalent / broader (E+Q+S+G+P+T), both over N.', '',
          '## Auditable numerators and denominators', '',
          '| Paper | N | C | E | Q | S | G | P | T | NO | INC | UNR | NC | Coverage C/N | (E+Q)/C | (E+Q+S+G+P+T)/C | (E+Q)/N | (E+Q+S+G+P+T)/N |',
          '|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---|---|---|---|']
    for p in papers:
        n = f"{p['N']}" + ('' if p['complete'] else '+')
        L.append(f"| `{p['pid']}` | {n} | {p['C']} | {p['E']} | {p['Q']} | {p['S']} | {p['G']} | {p['P']} | {p['T']} | {p['NO']} | {p['INC']} | {p['UNR']} | {p['NC']} | "
                 f"{p['C']}/{n} | {p['EQ']}/{p['C']} | {p['B']}/{p['C']} | {p['EQ']}/{n} | {p['B']}/{n} |")
    tot = {k: sum(p[k] for p in papers) for k in ('N', 'C', 'E', 'Q', 'S', 'G', 'P', 'T', 'NO', 'INC', 'UNR', 'NC', 'EQ', 'B')}
    L += ['', f"Totals over {len(papers)} papers: N={tot['N']}, C={tot['C']}, E={tot['E']}, Q={tot['Q']}, S={tot['S']}, G={tot['G']}, "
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
