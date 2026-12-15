"""Build Correspondence/reyes_registry.json from Reyes's canonical equation registry.

Usage: python3 build_reyes_registry.py <path-to-geometry_of_resonance> <out.json>
Each canonical object (M*, E*, CLE*, G1, EX, EY, EZ, FA, CM*, TOP*, CORR*) becomes one
registry item.

Recorded per item:
- the heading line, the status line and the body text;
- the commit and date of the registry file read;
- the earliest commit date at which the object's heading appears in `EQUATIONS.md` or the
  corrected registry. This is attribution metadata only; it is never used in scoring.

Tags are added from `reyes_tags.json` (hand-assigned object signatures)."""
import json, re, subprocess, sys, os
repo, out = sys.argv[1], sys.argv[2]
F = 'WCT_FULL_EQUATION_LIST_CORRECTED.md'
src = open(os.path.join(repo, F)).read().split('\n')
head = subprocess.check_output(['git', '-C', repo, 'log', '-1', '--format=%H %ad', '--date=short', '--', F], text=True).split()
items = []
cur = None
for i, line in enumerate(src, 1):
    m = re.match(r'^## ([A-Z]+[0-9]*[A-Z]?) — (.*)$', line)
    if m:
        if cur: items.append(cur)
        cur = {'rid': 'WCT:' + m.group(1), 'title': m.group(2).strip(), 'source': f'{F}:{i}', 'body': []}
        continue
    if line.startswith('# ') and cur:
        items.append(cur); cur = None; continue
    if cur is not None: cur['body'].append(line)
if cur: items.append(cur)
tags = json.load(open(os.path.join(os.path.dirname(out), 'reyes_tags.json')))
def first_date(code):
    pat = f'{code} —'
    r = subprocess.run(['git', '-C', repo, 'log', '--format=%ad %h', '--date=short', '-S', pat, '--',
                        'EQUATIONS.md', F], capture_output=True, text=True).stdout.split('\n')
    r = [x for x in r if x.strip()]
    return r[-1] if r else None
for it in items:
    body = '\n'.join(it.pop('body')).strip()
    st = re.search(r'Current effective status:\*\*\s*\S*\s*`([A-Z]+)`', body)
    it['status'] = st.group(1) if st else None
    it['statement'] = re.sub(r'\n{3,}', '\n\n', body)
    code = it['rid'].split(':')[1]
    it['first_appearance'] = first_date(code)
    it['registry_commit'] = head[0][:12]
    it['tags'] = tags.get(it['rid'], [])
json.dump({'source_repo': 'rickyjreyes/geometry_of_resonance', 'registry_file': F,
           'registry_commit': head[0], 'registry_date': head[1], 'items': items},
          open(out, 'w'), indent=1, ensure_ascii=False)
print(len(items), sum(1 for i in items if not i['tags']), 'untagged')
