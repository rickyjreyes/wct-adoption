#!/usr/bin/env python3
"""Cross-repository declaration index and candidate screen.

Builds a declaration-level index of the Reyes Lean corpus (pinned repository
SHAs) and of the external declarations formalised in wct-adoption, then ranks,
for every external declaration, the Reyes declarations whose *normalised
statements* are closest.  The screen compares statement text after
alpha-renaming of local names and canonicalisation of Mathlib spellings; it
does not use declaration names, docstrings, citations or keywords.

The screen is a candidate generator, not a verifier: a high score is a reason
to attempt a proof, never a correspondence by itself.  Every pair that is
counted as a match must carry a Lean bridge theorem (see metrics.py).

Usage:
  python3 crossrepo.py index  <out.json> name=path [name=path ...]
  python3 crossrepo.py screen <reyes_index.json> <external_index.json> <out.json> [k]
"""
import json, math, os, re, subprocess, sys
from collections import Counter, defaultdict

DECL = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*'
                  r'(theorem|lemma|def|abbrev|structure|class|inductive|instance|axiom|opaque)\s+([^\s:({\[]+)?')
NS = re.compile(r'^\s*namespace\s+(\S+)')
END = re.compile(r'^\s*end(?:\s+(\S+))?\s*$')
SEC = re.compile(r'^\s*(?:noncomputable\s+)?section(?:\s+(\S+))?\s*$')


def strip_comments(src):
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith('/-', i):
            depth += 1; i += 2; continue
        if depth and src.startswith('-/', i):
            depth -= 1; i += 2; continue
        if depth:
            out.append('\n' if src[i] == '\n' else ' '); i += 1; continue
        if src.startswith('--', i):
            j = src.find('\n', i)
            i = n if j < 0 else j
            continue
        out.append(src[i]); i += 1
    return ''.join(out)


def statement_of(lines, k):
    """Text from the declaration keyword up to the first top-level `:=`, `where` or `|`."""
    buf, depth = [], 0
    for line in lines[k:k + 60]:
        j = 0
        while j < len(line):
            c = line[j]
            if c in '([{⟨':
                depth += 1
            elif c in ')]}⟩':
                depth -= 1
            elif depth <= 0 and line.startswith(':=', j):
                buf.append(line[:j]); return ' '.join(buf)
            j += 1
        if depth <= 0 and buf and re.match(r'^\s*(\||where\b)', line):
            return ' '.join(buf)
        buf.append(line)
        if len(' '.join(buf)) > 4000:
            break
    return ' '.join(buf)


def index_repo(name, root):
    try:
        sha = subprocess.check_output(['git', '-C', root, 'rev-parse', 'HEAD'], text=True).strip()
    except Exception:
        sha = None
    recs = []
    for dp, dn, fn in os.walk(root):
        dn[:] = [d for d in dn if d not in ('.lake', '.git', 'lake-packages', 'build')]
        for f in sorted(fn):
            if not f.endswith('.lean'):
                continue
            p = os.path.join(dp, f)
            rel = os.path.relpath(p, root)
            try:
                raw = open(p, encoding='utf-8', errors='replace').read()
            except Exception:
                continue
            lines = strip_comments(raw).split('\n')
            stack = []
            for k, line in enumerate(lines):
                m = NS.match(line)
                if m:
                    stack.append(('ns', m.group(1))); continue
                m = SEC.match(line)
                if m:
                    stack.append(('sec', m.group(1) or '')); continue
                m = END.match(line)
                if m and stack:
                    stack.pop(); continue
                m = DECL.match(line)
                if not m or not m.group(2):
                    continue
                kind, short = m.group(1), m.group(2)
                ns = '.'.join(s for t, s in stack if t == 'ns')
                full = short if short.startswith('_root_.') or not ns else ns + '.' + short
                st = statement_of(lines, k)
                if kind in ('def', 'abbrev'):
                    body = []
                    for j in range(k, min(k + 40, len(lines))):
                        if j > k and (DECL.match(lines[j]) or NS.match(lines[j]) or END.match(lines[j]) or not lines[j].strip()):
                            break
                        body.append(lines[j])
                    st = ' '.join(body)
                st = re.sub(r'\s+', ' ', st).strip()
                recs.append({'repo': name, 'sha': sha, 'path': rel, 'line': k + 1, 'kind': kind,
                             'name': full.replace('_root_.', ''), 'statement': st[:3000]})
    return recs


# ---------------------------------------------------------------- normalisation
CANON = {
    'Real.sqrt': 'sqrt', '√': 'sqrt', 'Real.exp': 'exp', 'Complex.exp': 'cexp', 'Real.log': 'log',
    'Real.sin': 'sin', 'Real.cos': 'cos', 'Real.pi': 'pi', 'π': 'pi', 'Real.cosh': 'cosh', 'Real.sinh': 'sinh',
    'Real.tanh': 'tanh', 'Real.arctan': 'arctan', 'Complex.abs': 'cabs', 'Complex.normSq': 'normSq',
    'normSq': 'normSq', 'deriv': 'deriv', 'HasDerivAt': 'deriv', 'iteratedDeriv': 'deriv', 'fderiv': 'deriv',
    'intervalIntegral': 'integral', '∫': 'integral', 'MeasureTheory.integral': 'integral',
    '∑': 'sum', 'Finset.sum': 'sum', '∏': 'prod', 'dotProduct': 'dot', 'inner': 'dot', '⬝ᵥ': 'dot',
    'Matrix': 'Matrix', 'trace': 'trace', 'det': 'det', 'mulVec': 'mulVec', 'Fin': 'Fin',
    'ℝ': 'R', 'ℂ': 'C', 'ℕ': 'N', 'ℤ': 'Z', 'ℚ': 'Q', 'Real': 'R', 'Complex': 'C', 'Nat': 'N', 'Int': 'Z',
    '∀': 'forall', '∃': 'exists', '→': 'imp', '↔': 'iff', '∧': 'and', '∨': 'or', '¬': 'not',
    '≤': 'le', '<': 'lt', '≥': 'le', '>': 'lt', '=': 'eq', '≠': 'ne', '^': 'pow', '*': 'mul', '/': 'div',
    '+': 'add', '-': 'sub', '•': 'smul', '‖': 'norm', '|': 'abs', 'Icc': 'Icc', 'Ioo': 'Ioo',
    'Real.arccos': 'arccos', 'Real.rpow': 'pow', 'Real.cosh_sq': 'cosh', 'Function.Periodic': 'periodic',
    'Filter.Tendsto': 'tendsto', 'Tendsto': 'tendsto', 'Continuous': 'continuous', 'Differentiable': 'differentiable',
    'StrictMono': 'mono', 'Monotone': 'mono', 'StrictAnti': 'anti', 'Antitone': 'anti', 'IsLeast': 'extremum',
    'IsGreatest': 'extremum', 'IsMinOn': 'extremum', 'IsMaxOn': 'extremum', 'IsLocalMin': 'extremum',
    'IsLocalMax': 'extremum', 'Prime': 'prime', 'Nat.Prime': 'prime', 'Irrational': 'irrational',
    'Polynomial': 'poly', 'Finset.range': 'range', 'List': 'List', 'Set': 'Set', 'Finset': 'Finset',
    'Bool': 'Bool', 'Prop': 'Prop', 'cexp': 'cexp', 'I': 'I', 'arg': 'arg', 'Complex.arg': 'arg',
}
TOK = re.compile(r'[A-Za-z_][A-Za-z0-9_.\'₀-₉]*|\d+(?:\.\d+)?|[^\sA-Za-z0-9_]')
BINDERS = set('()[]{}⟨⟩,:')


def tokens(st):
    """Canonical token stream: Mathlib names mapped to math tokens, numbers kept, other names alpha-renamed."""
    st = re.sub(r'^\s*\S+\s+\S+', '', st, count=1)  # drop keyword and declared name
    out, ren = [], {}
    for t in TOK.findall(st):
        if t in BINDERS:
            continue
        if t in CANON:
            out.append(CANON[t]); continue
        base = t.split('.')[-1]
        if t[0].isdigit():
            out.append('#' + t); continue
        if t in ('fun', 'λ', '↦', '=>', 'by', 'let', 'in', 'have', 'show', 'if', 'then', 'else', 'with', 'match'):
            out.append(t); continue
        if '.' in t and t.split('.')[0] in ('Real', 'Complex', 'Nat', 'Int', 'Finset', 'Matrix', 'Set', 'List', 'Polynomial'):
            out.append(t.split('.')[0][0] + '.' + base); continue
        if t not in ren:
            ren[t] = 'v%d' % len(ren)
        out.append(ren[t])
    return out


def features(st):
    tk = tokens(st)
    math_tk = [t for t in tk if not re.match(r'v\d+$', t)]
    f = Counter(math_tk)
    for a, b in zip(tk, tk[1:]):
        f[a + '~' + b] += 1
    for a, b, c in zip(tk, tk[1:], tk[2:]):
        if a.startswith('v') and c.startswith('v') and not b.startswith('v'):
            f['v~' + b + '~v'] += 1
    return f, ' '.join(tk)


def unfold(recs):
    """Append, once, the bodies of same-repository definitions a statement mentions, so that a
    theorem about a local definition is compared through that definition's formula."""
    defs = defaultdict(dict)
    for r in recs:
        if r['kind'] in ('def', 'abbrev'):
            defs[r['repo']][r['name'].split('.')[-1]] = r['statement']
    out = []
    for r in recs:
        st = r['statement']
        if r['kind'] not in ('def', 'abbrev', 'structure', 'inductive'):
            seen, extra = set(), []
            for t in TOK.findall(st):
                b = t.split('.')[-1]
                if b in defs[r['repo']] and b not in seen and b != r['name'].split('.')[-1]:
                    seen.add(b)
                    body = defs[r['repo']][b]
                    i = body.find(':=')
                    extra.append(body[i + 2:] if i >= 0 else '')
            st = st + ' ; ' + ' ; '.join(extra)
        out.append(st)
    return out


def screen(reyes, external, k=5):
    rs, es = unfold(reyes), unfold(external)
    docs = [features(s) for s in rs]
    df = Counter()
    for f, _ in docs:
        df.update(set(f))
    N = len(docs)
    idf = {t: math.log((N + 1) / (c + 1)) + 1 for t, c in df.items()}
    def vec(f):
        v = {t: (1 + math.log(c)) * idf.get(t, math.log(N + 1) + 1) for t, c in f.items()}
        n = math.sqrt(sum(x * x for x in v.values())) or 1.0
        return {t: x / n for t, x in v.items()}
    rv = [vec(f) for f, _ in docs]
    inv = defaultdict(list)
    for i, v in enumerate(rv):
        for t, x in v.items():
            inv[t].append((i, x))
    shape = defaultdict(list)
    for i, (_, s) in enumerate(docs):
        shape[s].append(i)
    out = []
    for e, est in zip(external, es):
        f, s = features(est)
        v = vec(f)
        acc = defaultdict(float)
        for t, x in v.items():
            for i, y in inv.get(t, ()):
                acc[i] += x * y
        top = sorted(acc.items(), key=lambda p: -p[1])[:k]
        exact = [i for i in shape.get(s, [])]
        out.append({'external': e['name'], 'path': e['path'], 'line': e['line'], 'statement': e['statement'][:600],
                    'exact_shape': [{'repo': reyes[i]['repo'], 'name': reyes[i]['name']} for i in exact][:10],
                    'candidates': [{'score': round(sc, 3), 'repo': reyes[i]['repo'], 'sha': reyes[i]['sha'],
                                    'path': reyes[i]['path'], 'line': reyes[i]['line'], 'name': reyes[i]['name'],
                                    'statement': reyes[i]['statement'][:600]} for i, sc in top]})
    return out


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'index':
        recs = []
        for arg in sys.argv[3:]:
            name, root = arg.split('=', 1)
            recs += index_repo(name, root)
        json.dump(recs, open(sys.argv[2], 'w'), ensure_ascii=False, indent=0)
        print(len(recs), 'declarations')
    elif cmd == 'screen':
        reyes = json.load(open(sys.argv[2]))
        ext = json.load(open(sys.argv[3]))
        k = int(sys.argv[5]) if len(sys.argv) > 5 else 5
        res = screen(reyes, ext, k)
        json.dump(res, open(sys.argv[4], 'w'), ensure_ascii=False, indent=1)
        print(len(res), 'external declarations screened')
