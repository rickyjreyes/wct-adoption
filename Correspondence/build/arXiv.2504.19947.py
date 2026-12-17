import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'arXiv:2504.19947'
X = 'External.Solitons.ConservativeSH.'
B = 'Bridges.Correspondence.ConservativeSHD4.'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
a('equation', '§2, eq. (2)', 'Conservative cubic–quintic complex Swift–Hohenberg equation iψ_t = −(1+∂ₓₓ)²ψ + b₃|ψ|²ψ − |ψ|⁴ψ on ℝ', 'SPECIALIZATION', reyes=['D4:eq'],
  relation='Pointwise, the right-hand side is minus the D4 operator at k = 1, β = b₃, γ = 1 (csh_rhs_eq_neg_d4), so ψ̄ satisfies the D4 evolution (csh_conj_solves_d4). The D4 problem is posed on ℝ² and the external one on ℝ. A y-independent field has Δ = ∂ₓₓ, so external solutions are pointwise D4 solutions, but outside the D4 space H²(ℝ²). The external equation is the one-dimensional reduction of the D4 differential expression.',
  lean={'external': X + 'cshRhs', 'reyes': 'WCT.Registry.d4ELResidual', 'bridge': [B + 'csh_rhs_eq_neg_d4', B + 'csh_conj_solves_d4', B + 'd4_conj']}, distinctiveness='established')
a('equation', '§2, eq. (5)', 'Standing waves ψ = e^{−iωt}u: −ωu − (1+∂ₓₓ)²u + b₃u³ − u⁵ = 0', 'EQUIVALENT_MATCH', reyes=['D4:EL'],
  relation='Exactly the D4 Euler–Lagrange residual with ω_D4 = −ω (stationary_eq_d4_EL); for real u the two equations have the same solutions.',
  lean={'external': X + 'stationary', 'reyes': 'WCT.Registry.d4ELResidual', 'bridge': B + 'stationary_eq_d4_EL'}, distinctiveness='established')
a('result', '§3, eq. (8)', 'Uniform states u₀ = 0, u±² = (b₃ ± √(b₃² − 4(ω+1)))/2', 'NO_MATCH',
  lean={'external': [X + 'uniform_iff', X + 'uniform_roots']},
  search=search(r'uniform state', considered=['D4:EL'], note='D4 studies H² ground states, not uniform states.'), distinctiveness='established')
a('result', '§3, eqs. (9)–(10)', 'u₀ is spectrally stable for every k (−L₁L₂ ≤ 0)', 'NO_MATCH',
  lean={'external': X + 'trivial_stable'}, search=search(r'modulational', considered=['D4:orbital'], note='No uniform-state linear stability in D4.'), distinctiveness='established')
a('result', '§3, eqs. (9)–(10) and Fig. 2', 'Nontrivial uniform states u± are modulationally unstable (−L₁L₂ > 0 on a band of k)', 'NO_MATCH',
  lean={'external': [X + 'uniform_modulational_instability', X + 'shift_instability', X + 'L_on_uniform', X + 'shift_sq', X + 'degenerate_shift_zero']},
  search=search(r'modulational', considered=['D4:orbital'], note='Proved here with an explicit unstable k, under the nondegeneracy b₃² ≠ 4(ω+1) that the paper leaves implicit.'), distinctiveness='established')
a('result', '§3, Figs. 1 and 3', 'Periodic states bifurcate from ω = 0; stability of periodic branches (numerical)', 'UNRESOLVED',
  rationale='Numerical spectra.', distinctiveness='established')
a('result', '§4, eq. (11)', 'Weakly nonlinear localised state u_l ≈ 2√(2ω/3b₃) sech(x√ω/2) cos(x + φ)', 'NO_MATCH',
  search=search(r'sech', r'snaking', considered=['D4:EL'], note='D4 obtains ground states variationally, with no multiple-scales ansatz or snaking.'), distinctiveness='established')
a('result', '§4, Figs. 4–9', 'Homoclinic snaking of localised states; symmetric states stable, antisymmetric unstable; time dynamics', 'UNRESOLVED',
  rationale='Numerical continuation and simulation.', distinctiveness='established')
a('result', '§5, Theorem 1', 'Vakhitov–Kolokolov criterion: with n₊(L₋) = 0, linear stability iff n₊(L₊) = 0 or (n₊(L₊) = 1 and dP/dω has the stabilising sign)', 'UNRESOLVED', reyes=['D4:orbital'],
  rationale='Both concern stability of localised standing waves of the same equation, but D4 proves orbital stability of the minimising set on ℝ² by Cazenave–Lions concentration compactness, while the external theorem is a spectral VK/GSS criterion on ℝ resting on a numerical hypothesis n₊(L₋) = 0. D4:orbital has no Lean declaration and the external criterion is not formalised, so the comparison is open; it is not evidence of incompatibility.',
  distinctiveness='established')
a('result', '§6, conclusion', 'Stability of the same state differs between the dissipative SHE and the conservative CSHE', 'NO_MATCH',
  search=search(r'conservative', r'dissipative', considered=['PFF:14', 'D4:eq'], note='The corpus has both a dissipative (PFF 14) and a conservative (D4) SH, but no comparison of stability between them.'), distinctiveness='established')
write({'pid': P, 'doi': '10.48550/arXiv.2504.19947', 'requested_case': 'Inventory internal id 138 (PRIOR ART / CONTROL; claim WCT-PFF-001)', 'track': 'WCT',
       'title': 'Kusdiantara, Susanto, Nonlinear states of the conservative complex Swift–Hohenberg equation',
       'versions_read': ['arXiv v2 (2025-07-18) PDF via export.arxiv.org, full text; v1 2025-04 (identifier)'],
       'extraction_complete': True,
       'extraction_note': 'Every numbered equation and stated result is itemised; numerical results are UNRESOLVED.',
       'attribution': {'distinctiveness': 'The conservative cubic–quintic CSHE predates both sides (the paper cites earlier work, its ref. [28]).',
                       'precedence': 'External v1 (2025-04) predates Reyes D4 (2026-10-23) and PFF (2025-09-08).',
                       'antecedents': 'Fourth-order NLS (Karpman; Fibich–Ilan–Papanicolaou); Burke–Knobloch snaking; Vakhitov–Kolokolov.',
                       'citation': 'Predates Reyes; Reyes D4 documents do not cite it (not checked for every D4 file).',
                       'transmission': 'Not applicable to adoption by the external authors; the reverse direction is undetermined.',
                       'status': 'Equation-level SPECIALIZATION/EQUIVALENT with D4; historical EXTERNAL_PRIORITY. Consistent with the site label PRIOR ART / CONTROL.'}}, I)
