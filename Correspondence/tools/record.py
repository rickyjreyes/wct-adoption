"""Helpers used by the per-paper builder scripts in Correspondence/build/.

A builder script declares a paper's items with `item(...)` and calls `write(...)`.
`write` emits `Correspondence/papers/<pid-with-dots>.json`. Each NO_MATCH item stores the terms
of its corpus search, which `search(...)` re-runs against the local Reyes corpus at build time,
so the hit counts recorded in the JSON can be reproduced."""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import corpus_search
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
def search(*terms, considered=(), note=''):
    hits = corpus_search.search(list(terms))
    top = dict(list(sorted(hits.items(), key=lambda kv: -sum(kv[1])))[:8])
    return {'terms': list(terms), 'n_sources_with_all_terms': len(hits), 'top_hits': top,
            'reyes_items_considered': list(considered), 'note': note}
def item(pid, n, kind, loc, statement, cls, reyes=(), relation='', assumptions=(), lean=None,
         search=None, rationale='', generic_overlap='', distinctiveness=''):
    d = {'id': f'{pid}#I{n:02d}', 'kind': kind, 'source_location': loc, 'statement': statement,
         'classification': cls, 'reyes': list(reyes)}
    if relation: d['relation'] = relation
    if assumptions: d['assumptions'] = list(assumptions)
    if lean: d['lean'] = lean
    if search: d['search'] = search
    if rationale: d['rationale'] = rationale
    if generic_overlap: d['generic_overlap'] = generic_overlap
    if distinctiveness: d['distinctiveness'] = distinctiveness
    return d
PROVED = {'EXACT_MATCH', 'EQUIVALENT_MATCH', 'CONDITIONAL_MATCH', 'SPECIALIZATION', 'GENERALIZATION'}
def _date(s):
    import re
    m = re.search(r'(\d{4}-\d{2}-\d{2})', s or '')
    return m.group(1) if m else None
def _autofill(meta, it):
    """Fill correspondence fields that the builder did not set, from data already in the
    record and the Reyes item tables. Explicit values always take precedence."""
    import datetime
    pap = json.load(open(os.path.join(HERE, 'reyes_paper_items.json')))
    reg = json.load(open(os.path.join(HERE, 'reyes_registry.json')))
    items = {i['rid']: i for i in pap['items']}
    regi = {i['rid']: i for i in reg['items']}
    eqs, dois, dates = [], [], []
    for r in it.get('reyes', []):
        if r in items:
            pp = pap['papers'].get(items[r]['paper'], {})
            eqs.append(f"{r} ({items[r]['paper']} {items[r].get('loc', '')}): {items[r]['statement']}")
            dois.append(pp.get('doi') or f"no DOI ({pp.get('file', '')})")
            dates.append(_date(' '.join(pp.get('in_text_dates', [])[:1])) or _date(pp.get('first_commit', '')))
        elif r in regi:
            eqs.append(f"{r} ({reg['registry_file']} {regi[r].get('source', '')}): {regi[r].get('title', '')}")
            dois.append(f"no DOI ({reg['source_repo']} {reg['registry_file']} @ {reg['registry_commit']})")
            dates.append(reg['registry_date'])
    ext_date = _date(' '.join(meta.get('versions_read', [])))
    rd = sorted(d for d in dates if d)
    lead = None
    if ext_date and rd:
        lead = (datetime.date.fromisoformat(ext_date) - datetime.date.fromisoformat(rd[0])).days
    lean = it.get('lean') or {}
    b = lean.get('bridge'); b = [b] if isinstance(b, str) else (b or [])
    att = meta.get('attribution', {})
    auto = {'reyes_equation': ' | '.join(eqs), 'reyes_doi': '; '.join(dict.fromkeys(dois)),
            'reyes_date': rd[0] if rd else 'undetermined', 'external_equation': f"{it['source_location']}: {it['statement']}",
            'external_doi': meta.get('doi', ''), 'external_date': ext_date or 'undetermined',
            'lead_time_days': lead, 'transformation': it.get('relation', ''),
            'assumptions': '; '.join(it.get('assumptions', [])) or 'none beyond those stated in the transformation',
            'lean_theorem': b, 'verification': 'compiled in CI (axiom audit: standard axioms only) once listed in a passing receipt',
            'attribution': att.get('citation', 'not checked'), 'transmission_evidence': att.get('transmission', 'none found')}
    c = dict(it.get('correspondence') or {})
    for k, v in auto.items():
        c.setdefault(k, v)
    c['autofilled'] = sorted(k for k in auto if k not in (it.get('correspondence') or {}))
    it['correspondence'] = c
def write(meta, items):
    for it in items:
        if it.get('classification') in PROVED:
            _autofill(meta, it)
    meta = dict(meta); meta['items'] = items
    fn = os.path.join(HERE, 'papers', meta['pid'].replace(':', '.').replace('/', '_') + '.json')
    json.dump(meta, open(fn, 'w'), indent=1, ensure_ascii=False)
    open(fn, 'a').write('\n')
    print('wrote', fn, len(items), 'items')
