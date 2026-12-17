#!/usr/bin/env python3
"""Export the correspondence audit to the overlap dashboard.

Usage: python3 site_export.py <site-repo-dir> <wct-adoption commit> <CI run id>
Writes <site>/overlap/audit/audit-data.js (window.wctAudit). Every classification carries
its evidence: item statement and source location, the Reyes item statement, the relation
text, and links to the Lean declarations at the given wct-adoption commit (file and line),
plus the CI receipt. Deterministic for a fixed commit."""
import json, sys, re, pathlib, glob, subprocess
R = pathlib.Path(__file__).resolve().parents[2]
C = R / 'Correspondence'
site, commit, run = pathlib.Path(sys.argv[1]), sys.argv[2], sys.argv[3]
REPO = 'https://github.com/rickyjreyes/wct-adoption'
files = subprocess.run(['git', 'ls-files', '*.lean'], cwd=R, capture_output=True, text=True).stdout.split()
index = {}
for f in files:
    for n, line in enumerate((R / f).read_text().splitlines(), 1):
        m = re.match(r'\s*(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+|private\s+|protected\s+)*(theorem|lemma|def|abbrev|structure|inductive)\s+([^\s:({\[]+)', line)
        if m:
            index.setdefault(m.group(2), []).append((f, n))
def link(q):
    name = q.split('.')[-1]
    ns = q.rsplit('.', 1)[0] if '.' in q else ''
    cands = index.get(name, [])
    best = [c for c in cands if ns and (ns.replace('.', '/') in c[0] or ns in (R / c[0]).read_text())] or cands
    if not best and '.' in ns:
        parent = link(ns)
        if parent['url']:
            return {'name': q, 'url': parent['url']}
    if not best:
        mod = R / (q.replace('.', '/') + '.lean')
        return {'name': q, 'url': f'{REPO}/blob/{commit}/{q.replace(".", "/")}.lean' if mod.exists() else None}
    f, n = best[0]
    return {'name': q, 'url': f'{REPO}/blob/{commit}/{f}#L{n}'}
reyes = {i['rid']: i for i in json.load(open(C / 'reyes_registry.json'))['items']}
reyes.update({i['rid']: i for i in json.load(open(C / 'reyes_paper_items.json'))['items']})
pm = {p['pid']: p for p in json.load(open(C / 'publication_metrics.json'))['publications']}
tracks = json.load(open(C / 'publication_metrics.json'))['tracks']
pubs = []
for f in sorted(glob.glob(str(C / 'papers/*.json'))):
    d = json.load(open(f))
    items = []
    for it in d['items']:
        lean = it.get('lean') or {}
        L = {k: [link(x) for x in ([v] if isinstance(v, str) else v)] for k, v in lean.items() if v}
        items.append({'id': it['id'], 'kind': it['kind'], 'loc': it['source_location'], 'statement': it['statement'],
                      'class': it['classification'], 'relation': it.get('relation', ''), 'rationale': it.get('rationale', ''),
                      'reyes': [{'rid': r, 'statement': re.sub(r'\*\*Current effective status:\*\*[^\n]*\n*', '', reyes.get(r, {}).get('statement', ''))[:600]} for r in it.get('reyes', [])],
                      'lean': L, 'search_note': (it.get('search') or {}).get('note', ''), 'antecedent': it.get('antecedent', '')})
    p = pm[d['pid']]
    pubs.append({**{k: p[k] for k in p if k not in ('attribution_status',)}, 'attribution': d.get('attribution', {}),
                 'versions_read': d.get('versions_read', []), 'items': items,
                 'record_url': f"{REPO}/blob/{commit}/{pathlib.Path(f).relative_to(R)}"})
led = json.load(open(C / 'crossrepo/publication_ledger.json'))
for e in led['entries']:
    e['lean_links'] = [link(q) for q in e['lean']]
    e['strictness_links'] = [link(q) for q in e.get('strictness_witness', [])]
    e['counterexample_links'] = [link(q) for q in e['counterexamples']]
reg = json.load(open(C / 'fingerprints/registry.json')); scr = json.load(open(C / 'fingerprints/screen.json'))
for fp in reg['fingerprints']:
    fp['lean_links'] = [link(q) for q in fp['lean']]
    r = scr['results'][fp['id']]
    fp['screen'] = {'texts': len(scr['texts_screened']), 'near': [x['text'] for x in r['near_or_complete'] if x['components_hit'] < x['of']],
                    'complete': [{'text': t, **scr['adjudication'].get(f"{fp['id']}:{t}", {})} for t in r['complete']]}
out = {'commit': commit, 'ci_run': f'{REPO}/actions/runs/{run}', 'repo': REPO, 'tracks': tracks, 'publications': pubs,
       'ledger': {'classes': led['classes'], 'history_classes': led['history_classes'], 'history_rule': led.get('history_rule', ''), 'entries': led['entries']},
       'fingerprints': reg['fingerprints'], 'fingerprint_note': reg['note']}
dst = site / 'overlap/audit'
dst.mkdir(parents=True, exist_ok=True)
(dst / 'audit-data.js').write_text('window.wctAudit = ' + json.dumps(out, ensure_ascii=False, indent=0) + ';\n')
print('wrote', dst / 'audit-data.js', len(pubs), 'publications', len(led['entries']), 'ledger entries')
