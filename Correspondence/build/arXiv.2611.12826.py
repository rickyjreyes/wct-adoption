import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'arXiv:2611.12826'
X = 'External.Patterns.SwiftHohenbergFamily.'
B = 'Bridges.Correspondence.SwiftHohenbergFamilyBridge.'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
a('equation', '§1, eq. (1.1)', '∂ₜu = −(I+Δ)²u − μu + γu² − u³ on a periodic domain in ℝ²', 'PARTIAL_MATCH', reyes=['PFF:14'],
  relation='F(u) is the SH residual with ν₁ = −γ (vdbb_form). For γ ≠ 0 not a PFF (14) instance (quadratic_obstruction); at γ = 0 it is PFF (14) with μ_PFF = −μ, k⋆ = 1.',
  lean={'bridge': [B + 'vdbb_form', B + 'quadratic_obstruction']}, distinctiveness='established')
a('equation', '§1, eq. (1.2); §2.1', 'SH is the L² gradient flow of E(u) = ∫ ½((I+Δ)u)² + (μ/2)u² − (γ/3)u³ + (1/4)u⁴', 'NO_MATCH',
  lean={'external': [X + 'local_gradient', X + 'gradient_flow_dissipation']},
  search=search(r'Lyapunov', considered=['PFF:14', 'PFF:35'], note='PFF states an effective energy for the gauge envelope (35), but no Lyapunov functional for (14).'), distinctiveness='established')
a('result', '§1, translation invariance', 'Every translate of a stationary pattern is a stationary pattern; DF(ũ)∂ᵢũ = 0', 'NO_MATCH',
  lean={'external': X + 'orbit_tangent_in_kernel'}, search=search(r'translation', r'zero mode', considered=['D4:compact'], note='D4 quotients by translations in compactness, but has no zero-mode statement for periodic patterns.'), distinctiveness='established')
a('result', 'Theorem 1.1 and §5', 'μ = 0.25, γ = 1.6, d₁ = d₂ = 15: stationary ũ within 4×10⁻⁹ of u₀, locally unique up to translation; 0 has multiplicity two; one negative eigenvalue (unstable); three further solutions', 'UNRESOLVED',
  rationale='Computer-assisted proofs; not reproducible in Lean in scope.', distinctiveness='established')
a('construction', '§§2–4, Theorems 2.2, 3.2, 3.8', 'Radii-polynomial contraction with a translation-fixing border; eigenvalue enclosure and spectral gap', 'NO_MATCH',
  search=search(r'radii polynomial', considered=[], note='Not in the corpus.'), distinctiveness='established')
write({'pid': P, 'doi': '10.48550/arXiv.2611.12826', 'requested_case': 'Inventory internal id 75 (POST-DATE CONVERGENCE; claim WCT-PFF-001)', 'track': 'WCT',
       'title': 'van den Berg, Blanco, Stability of patterns in variational systems with continuous symmetries: a computer-assisted approach',
       'versions_read': ['arXiv v1 (2026-11-09) PDF via export.arxiv.org; §§1–2 and theorem statements read'],
       'extraction_complete': False, 'extraction_note': 'Principal theorem and the stated structural facts itemised; technical lemmas not.',
       'attribution': {'distinctiveness': 'Classical model and gradient structure.', 'precedence': 'PFF precedes v1.',
                       'antecedents': 'Swift–Hohenberg (1977); radii polynomials (van den Berg, Lessard).',
                       'citation': 'No citation of Reyes, WCT or PFF (full text searched).', 'transmission': 'None found.',
                       'status': 'Equation PARTIAL; historical CLASSICAL_ANTECEDENT'}}, I)
