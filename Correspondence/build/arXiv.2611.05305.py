import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'arXiv:2611.05305'
X = 'External.Patterns.SwiftHohenbergFamily.'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
a('equation', '§II, eqs. (1)–(2)', 'Coupled Lugiato–Lefever equations with second- and third-order dispersion, detuning, loss, linear coupling κ and phase-locked pumps', 'NO_MATCH',
  lean={'external': X + 'linTOD'}, search=search(r'Lugiato', considered=['PFF:14'], note='The corpus has no driven Kerr cavity model and only even-order dispersion.'), distinctiveness='established')
a('result', '§I/§II', 'TOD breaks the parity symmetry of the soliton profile', 'INCOMPATIBLE', reyes=['PFF:14'],
  relation='A real statement: the dispersion part is reflection-invariant iff d = 0 (parity_iff_no_tod), so TOD is outside every even-order Reyes symbol (PFF eq. (8), (14)). This is a disjointness of model classes, not a contradiction.',
  lean={'external': X + 'reflection_flips_tod', 'obstruction': X + 'parity_iff_no_tod'}, distinctiveness='established')
a('equation', '§III, eqs. (3)–(5)', 'Asymptotic reduction for weak coupling: solvability conditions give ∂τξ₁,₂ from projections on adjoint modes ψ₁,₂', 'NO_MATCH',
  search=search(r'adjoint', r'solvability', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('equation', '§III, eqs. (8)–(9)', 'Effective interaction equations for ξ₊ (collective drift) and ξ₋ (separation) with TOD-dependent S±, C±', 'NO_MATCH',
  search=search(r'interaction', r'soliton', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('result', '§IV, Figs. 3–7', 'Multiple stable and unstable soliton clusters; stability controlled by the pump phase δ and the group-velocity mismatch; TOD induces collective drift', 'UNRESOLVED',
  rationale='Numerical results.', distinctiveness='established')
a('result', '§IV, symmetry remark', 'Symmetry (V, δ, A₁, A₂) → (−V, −δ, A₂, A₁) of the coupled LLEs', 'NO_MATCH',
  search=search(r'symmetry', r'coupled', considered=[], note='Not in the corpus.'), distinctiveness='established')
write({'pid': P, 'doi': '10.48550/arXiv.2611.05305', 'requested_case': 'Inventory internal id 172 (POST-DATE CONVERGENCE; claim WCT-PFF-001)', 'track': 'WCT',
       'title': 'Vladimirov, Effect of high order dispersion on soliton interaction in coupled Kerr cavities',
       'versions_read': ['arXiv v1 (2026-11-03) PDF via export.arxiv.org, full text'],
       'extraction_complete': True, 'extraction_note': 'All numbered equations and stated results itemised.',
       'attribution': {'distinctiveness': 'Classical driven Kerr cavity physics.', 'precedence': 'PFF precedes v1.',
                       'antecedents': 'Lugiato–Lefever (1987); TOD Cherenkov radiation (Akhmediev–Karlsson 1995).',
                       'citation': 'No citation of Reyes, WCT or PFF (full text searched).', 'transmission': 'None found.',
                       'status': 'NO_MATCH except a model-class disjointness (odd- vs even-order dispersion); historical CLASSICAL_ANTECEDENT'}}, I)
