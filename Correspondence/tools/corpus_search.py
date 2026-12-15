"""Search the dated Reyes corpus for a set of terms (case-insensitive regex).

Corpus roots searched, in this order:
- the canonical registry objects (reyes_registry.json);
- the text of every Reyes PDF in geometry_of_resonance/Papers, extracted with pdftotext;
- the Markdown files of geometry_of_resonance, wct-lean and rickyjreyes.github.io;
- the Lean files of geometry_of_resonance/lean and wct-lean.

Usage: python3 corpus_search.py <regex> [<regex> ...]
Prints the hit count per source together with the first hit locations. Item records cite the
hit counts in their `search` field so that a NO_MATCH verdict can be re-run."""
import json, os, re, sys, glob
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = '/home/user/rickyjreyes'
TXT = os.environ.get('REYES_TXT', '/tmp/claude-0/s/428894061671/scratchpad/reyes/all')
def sources():
    reg = json.load(open(os.path.join(HERE, '..', 'reyes_registry.json')))
    for it in reg['items']:
        yield 'registry:' + it['rid'], it['title'] + '\n' + it['statement']
    for f in sorted(glob.glob(os.path.join(TXT, '*.txt'))):
        yield 'paper:' + os.path.basename(f)[:90], open(f, errors='ignore').read()
    for repo in ['geometry_of_resonance', 'wct-lean', 'rickyjreyes.github.io']:
        for f in sorted(glob.glob(os.path.join(ROOT, repo, '**', '*.md'), recursive=True)) + \
                 sorted(glob.glob(os.path.join(ROOT, repo, '**', '*.lean'), recursive=True)):
            if '/.lake/' in f: continue
            yield 'repo:' + os.path.relpath(f, ROOT), open(f, errors='ignore').read()
def search(terms):
    out = {}
    pats = [re.compile(t, re.I) for t in terms]
    for name, text in sources():
        n = [len(p.findall(text)) for p in pats]
        if all(n):
            out[name] = n
    return out
if __name__ == '__main__':
    r = search(sys.argv[1:])
    print(json.dumps({'terms': sys.argv[1:], 'n_sources': len(r),
                      'hits': dict(list(sorted(r.items(), key=lambda kv: -sum(kv[1])))[:25])}, indent=1))
