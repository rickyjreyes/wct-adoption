#!/usr/bin/env python3
"""Render SemanticAudit/E10Adjudication.md from Correspondence/crossrepo/e10_adjudication.json.
With --check, fail if the rendered file differs from the committed one."""
import json, sys, collections, pathlib
R = pathlib.Path(__file__).resolve().parents[2]
d = json.load(open(R / 'Correspondence/crossrepo/e10_adjudication.json'))
c = collections.Counter(o['verdict'] for o in d['entries'])
d['counts'] = dict(sorted(c.items()))
md = ['# E10 unmentioned-premise adjudication (trojan-horse)', '', 'Scope: ' + d['scope'] + '.', '',
      'Only `REMOVED`, `REMOVED_IN_CORRECTED_MODULE` and `WEAKENED_IN_CORRECTED_MODULE` (pinned statement kept, corrected statement compiled '
      'in a separate module), `WEAKENED`, `NECESSARY_MECHANISED` and `UNNECESSARY_IN_PINNED_SOURCE` are backed by '
      'compiled Lean. `NECESSARY_ARGUED`, `STRONGER_THAN_NEEDED` and `ARGUED_UNNECESSARY_UNMECHANISED` are '
      'reasoned verdicts that have not been compiler-checked; they are not counted as verified.', '',
      '| verdict | count |', '|---|---|']
md += [f'| {k} | {v} |' for k, v in d['counts'].items()]
md += ['', '| # | module | declaration | premise | verdict | evidence |', '|---|---|---|---|---|---|']
for i, o in enumerate(d['entries']):
    md.append(f"| {i} | {o['path'].split('/')[-1]} | `{o['declaration']}` | "
              f"`{o['premise']} : {o['type'].replace('|', '∣')}` | {o['verdict']} | {o['evidence']} |")
text = '\n'.join(md) + '\n'
out = R / 'SemanticAudit/E10Adjudication.md'
if '--check' in sys.argv:
    ok = out.exists() and out.read_text() == text
    print('E10Adjudication', 'OK' if ok else 'STALE'); sys.exit(0 if ok else 1)
out.write_text(text)
json.dump(d, open(R / 'Correspondence/crossrepo/e10_adjudication.json', 'w'), ensure_ascii=False, indent=1)
print(d['counts'])
