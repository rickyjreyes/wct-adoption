import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'arXiv:2612.04282'
X = 'External.Patterns.SwiftHohenbergFamily.'
B = 'Bridges.Correspondence.SwiftHohenbergFamilyBridge.'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
a('equation', '§1, eqs. (1.1)–(1.2)', 'Quadratic–cubic SH u_t = ru − (1+Δ)²u + bu² − u³ on ℝ², stationary form with b = 8/5, μ = −r', 'PARTIAL_MATCH', reyes=['PFF:14'],
  relation='Without the quadratic term this is PFF (14) at k⋆ = 1. With b = 8/5 ≠ 0 it is not a PFF instance (quadratic_obstruction).',
  lean={'bridge': [B + 'hex_patch_form', B + 'quadratic_obstruction']}, distinctiveness='established')
a('result', '§1, introduction', 'At u = 0 a mode grows at rate r − (1−|ξ|²)²; all modes decay for r < 0, |ξ| = 1 neutral at r = 0', 'EXACT_MATCH', reyes=['PFF:14', 'WCT:E12'],
  relation='Same rate as PFF (14) / E12 (turing_is_pff_e12).', lean={'external': [X + 'turing_onset', X + 'critical_wavenumber'], 'bridge': B + 'turing_is_pff_e12'}, distinctiveness='established')
a('result', 'Theorem 1.2 (1)–(4)', 'Under the arithmetic model, a compact connected D₆-invariant branch of localised hexagonal patches with two nondegenerate folds and coexistence of two patches for r ∈ [−0.24686, −0.24684]', 'UNRESOLVED',
  rationale='Computer-assisted proof (interval arithmetic); not reproducible in Lean in scope. No Reyes counterpart.', distinctiveness='established')
a('result', 'Corollary 5.1', 'Folds and coexistence persist for b in a neighbourhood of 8/5', 'UNRESOLVED',
  rationale='Computer-assisted.', distinctiveness='established')
a('construction', '§2, eqs. (2.1)–(2.5), Theorem 2.5', 'Weighted-integral coordinate ℓ(u) through folds; whole-plane chart by contraction (radii polynomial)', 'NO_MATCH',
  search=search(r'fold', considered=['PFF:14'], note='No continuation framework in the corpus.'), distinctiveness='established')
write({'pid': P, 'doi': '10.48550/arXiv.2612.04282', 'requested_case': 'Inventory internal id 127 (POST-DATE CONVERGENCE; claim WCT-PFF-001)', 'track': 'WCT',
       'title': 'Xie, Wu, Xie, Growth and coexistence of localized hexagonal patches in the planar Swift–Hohenberg equation',
       'versions_read': ['arXiv v1 (2026-12-02) PDF via export.arxiv.org; §§1–2 and theorem statements read'],
       'extraction_complete': False, 'extraction_note': 'Principal theorem, corollary and equations itemised; computer-assisted lemmas of §§3–6 are not.',
       'attribution': {'distinctiveness': 'Quadratic–cubic SH and localised hexagons are classical (Lloyd, Sandstede, Avitabile, Champneys 2008).',
                       'precedence': 'PFF precedes v1; classical sources precede both.', 'antecedents': 'Lloyd et al. (2008).',
                       'citation': 'No citation of Reyes, WCT or PFF (full text searched).', 'transmission': 'None found.',
                       'status': 'Linear part EXACT, equation PARTIAL; historical CLASSICAL_ANTECEDENT'}}, I)
