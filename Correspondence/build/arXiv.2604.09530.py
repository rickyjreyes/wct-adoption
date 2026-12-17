import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'arXiv:2604.09530'
X = 'External.Patterns.SwiftHohenbergFamily.'
B = 'Bridges.Correspondence.SwiftHohenbergFamilyBridge.'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
a('equation', '§1, eq. (1.1)', '∂ₜu = −(1+Δ)²u + μu + N(u, Du, D²u, D³u; ϑ) on ℝ², Assumptions A (O(2) invariance) and B (quadratic resonance of order ε)', 'GENERALIZATION', reyes=['PFF:14'],
  relation='PFF (14) at k⋆ = 1 is eq. (1.1) with N = −γ₃u³ (pff_is_admissible_cubic), which satisfies A and B with β₂ = 0. The external class is strictly larger (quadratic and gradient nonlinearities).',
  lean={'external': X + 'turingGrowth', 'reyes': 'WCT.Registry.pffSHRhs', 'bridge': B + 'pff_is_admissible_cubic'}, distinctiveness='established')
a('result', '§1, after eq. (1.1); App. A', 'Turing instability at μ = 0 with critical wavenumber k_c = 1; modes grow for μ > 0 near |k| = 1', 'EXACT_MATCH', reyes=['PFF:14', 'WCT:E12'],
  relation='Same growth rate μ − (1−k²)² = E12 rate with r = μ − 1, a = 2, b = 1 = PFF (14) linear rate at k⋆ = 1 (turing_is_pff_e12).',
  lean={'external': [X + 'turing_onset', X + 'critical_wavenumber'], 'bridge': B + 'turing_is_pff_e12'}, distinctiveness='established')
a('result', '§1.1, eq. (1.2) and Assumption B', 'Hexagonal resonance k₁ + k₂ + k₃ = 0, |kⱼ| = 1, |kⱼ + kₗ| = 1', 'NO_MATCH',
  lean={'external': X + 'hex_resonance'}, search=search(r'hexagon', considered=['PFF:14'], note='The corpus has no hexagonal-lattice analysis.'), distinctiveness='established')
a('equation', '§1.1, eqs. (1.4)–(1.6)', 'Three-mode Ginzburg–Landau amplitude system with β₂ĀĀ resonance and K₀, K₂ cubic coefficients; travelling-wave reduction', 'NO_MATCH',
  search=search(r'amplitude equation', r'hexagon', considered=['PFF:14', 'PFF:WZ'], note='PFF has a single-envelope SH reduction (14) and a U(N) Wilczek–Zee envelope theory; no three-mode hexagonal GL system. Only the amplitude-equation method is shared, which is classical and not a mathematical match.'), distinctiveness='established')
a('result', '§1.2, eqs. (1.7)–(1.8)', 'Marginal-stability (pinched double root) front speed and frequency for pulled fronts', 'NO_MATCH',
  search=search(r'front', r'speed', considered=['PFF:14'], note='No front-speed selection in the corpus.'), distinctiveness='established')
a('result', '§1.4, Theorem 3.10', 'For ε small, cot θ ∈ √3ℚ: a finite-dimensional locally invariant centre manifold with reduced equations (1.6)', 'UNRESOLVED',
  rationale='Infinite-dimensional centre-manifold theorem with a non-uniform spectral gap; not formalisable in scope. No Reyes counterpart.', distinctiveness='established')
a('result', '§1.4, Theorem 4.14', 'For μ₀ > 0, K₀ < 0, K₂ < −K₀, c₀ > 0: persistent heteroclinic orbits ⇒ planar pattern interfaces invading the homogeneous state', 'UNRESOLVED',
  rationale='Principal existence result; not formalised. No Reyes counterpart (the corpus has no invasion fronts).', distinctiveness='established')
a('result', '§2 and App. A', 'Spectral geometry: eigenvalues from intersections of the line ℓ_γ with the unit circle; spectral gap iff cot θ ∈ √3ℚ', 'NO_MATCH',
  search=search(r'spectral gap', considered=['PFF:14'], note='Not in the corpus.'), distinctiveness='established')
a('result', '§5', 'Square-lattice pattern interfaces (non-resonant case)', 'NO_MATCH',
  search=search(r'square lattice', considered=[], note='Not in the corpus.'), distinctiveness='established')
write({'pid': P, 'doi': '10.48550/arXiv.2604.09530', 'requested_case': 'Inventory internal id 153 (POST-DATE CONVERGENCE; claim WCT-PFF-001)', 'track': 'WCT',
       'title': 'Hilder, Jansen, Slow-moving pattern interfaces in general directions for a two-dimensional Swift–Hohenberg-type equation',
       'versions_read': ['arXiv v1 (2026-04-10) PDF via export.arxiv.org; §§1–2 and the main-results summary read in full; §§3–5 proofs read for statements only'],
       'extraction_complete': False,
       'extraction_note': 'The principal theorems and every numbered equation of §1 are itemised; lemma-level statements of §§3–4 are not.',
       'attribution': {'distinctiveness': 'Swift–Hohenberg and Turing onset are classical (Turing 1952; Swift–Hohenberg 1977).',
                       'precedence': 'PFF (2025-09-08) precedes v1 (2026-04-10); both postdate the classical sources.',
                       'antecedents': 'Swift–Hohenberg (1977); Doelman et al. (2003) planar interfaces; Hoyle (2006).',
                       'citation': 'No citation of Reyes, WCT or PFF (full text searched).', 'transmission': 'None found.',
                       'status': 'Linear part EXACT, equation class GENERALIZATION of PFF (14); historical CLASSICAL_ANTECEDENT'}}, I)
