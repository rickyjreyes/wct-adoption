#!/usr/bin/env python3
"""Validate item-record JSON files without writing anything (safe to run concurrently).
Usage: python3 validate_record.py Correspondence/papers/<file>.json [...]
Applies the metrics.py item rules, checks Reyes item ids, checks that every cited Lean
declaration is declared in a .lean file of the working tree, and checks the
'correspondence' block on proved matches."""
import json, sys, re, pathlib
R = pathlib.Path(__file__).resolve().parents[2]
C = R / 'Correspondence'
reyes = {i['rid'] for i in json.load(open(C / 'reyes_registry.json'))['items']} | {i['rid'] for i in json.load(open(C / 'reyes_paper_items.json'))['items']}
CL = {'EXACT_MATCH', 'EQUIVALENT_MATCH', 'CONDITIONAL_MATCH', 'SPECIALIZATION', 'GENERALIZATION', 'PARTIAL_MATCH', 'STRUCTURAL_MATCH', 'NO_MATCH', 'INCOMPATIBLE', 'UNRESOLVED', 'NOT_CHECKED'}
MATCH = {'EXACT_MATCH', 'EQUIVALENT_MATCH', 'CONDITIONAL_MATCH', 'SPECIALIZATION', 'GENERALIZATION', 'PARTIAL_MATCH', 'STRUCTURAL_MATCH'}
PROVED = {'EXACT_MATCH', 'EQUIVALENT_MATCH', 'CONDITIONAL_MATCH', 'SPECIALIZATION', 'GENERALIZATION'}
src = '\n'.join(p.read_text() for p in R.rglob('*.lean') if '.lake' not in p.parts)
def declared(q):
    parts = q.split('.')
    n = parts[-1]
    for tail in (n, '.'.join(parts[-2:])):
        if re.search(r'(theorem|lemma|def|abbrev|structure|inductive|class)\s+' + re.escape(tail) + r"(?![\w'])", src):
            return True
    # structure field: the parent structure is declared and the field appears in it
    return len(parts) > 1 and re.search(r'(structure|class)\s+' + re.escape(parts[-2]) + r"(?![\w'])", src) is not None \
        and re.search(r'^\s+' + re.escape(n) + r'\s*:', src, re.M) is not None
errs = []
for f in sys.argv[1:]:
    d = json.load(open(f))
    for k in ('pid', 'title', 'versions_read', 'extraction_complete', 'attribution', 'items'):
        if k not in d: errs.append(f'{f}: missing {k}')
    for it in d['items']:
        i, c, lean = it['id'], it['classification'], it.get('lean') or {}
        if not i.startswith(d['pid'] + '#'): errs.append(f'{i}: bad id')
        if c not in CL: errs.append(f'{i}: bad class {c}')
        for r in it.get('reyes', []):
            if r not in reyes: errs.append(f'{i}: unknown Reyes item {r}')
        if c in MATCH:
            if not lean.get('bridge'): errs.append(f'{i}: match without bridge')
            if not it.get('reyes'): errs.append(f'{i}: match without Reyes item')
            if not it.get('relation'): errs.append(f'{i}: match without relation')
        if c in PROVED:
            cc = it.get('correspondence') or {}
            for k in ('reyes_equation', 'reyes_doi', 'reyes_date', 'external_equation', 'external_doi', 'external_date', 'transformation', 'assumptions', 'lean_theorem', 'attribution', 'transmission_evidence'):
                if k not in cc: errs.append(f'{i}: correspondence block missing {k}')
        if c == 'CONDITIONAL_MATCH' and not it.get('assumptions'): errs.append(f'{i}: CONDITIONAL without assumptions')
        if c == 'INCOMPATIBLE' and not lean.get('obstruction'): errs.append(f'{i}: INCOMPATIBLE without obstruction')
        if c == 'NO_MATCH' and not it.get('search'): errs.append(f'{i}: NO_MATCH without search')
        if c == 'UNRESOLVED' and not it.get('rationale'): errs.append(f'{i}: UNRESOLVED without rationale')
        for k, v in lean.items():
            for q in ([v] if isinstance(v, str) else v or []):
                if not declared(q): errs.append(f'{i}: Lean declaration not found: {q}')
print('\n'.join(errs) if errs else f'OK ({len(sys.argv) - 1} files)')
sys.exit(1 if errs else 0)
