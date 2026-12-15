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
def write(meta, items):
    meta = dict(meta); meta['items'] = items
    fn = os.path.join(HERE, 'papers', meta['pid'].replace(':', '.').replace('/', '_') + '.json')
    json.dump(meta, open(fn, 'w'), indent=1, ensure_ascii=False)
    open(fn, 'a').write('\n')
    print('wrote', fn, len(items), 'items')
