import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'arXiv:2509.10375'
B = 'Bridges.Correspondence.SwiftHohenbergDihedral.'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
a('equation', '§1, eq. (1) and the decomposition of G', 'Autonomous semilinear problem F(u) = Lu + G(u) = 0 on ℝ^m, lim_{|x|→∞} u = 0, u G-symmetric; L constant-coefficient linear, G = Σ_{i=2}^{N_G} G_i with G_i = G_{i,1}u ⋯ G_{i,i}u', 'NO_MATCH',
  search=search(r'semilinear', r'localized', considered=['D4:eq', 'PFF:26'], note='No general semilinear localized-solution framework in the corpus; D4 is one specific fourth-order NLS.'), distinctiveness='established')
a('equation', '§1, eq. (2)', 'Planar Swift–Hohenberg equation u_t = −((Id + Δ)²u + μu + ν₁u² + ν₂u³), x ∈ ℝ², μ > 0, (ν₁, ν₂) ∈ ℝ²', 'PARTIAL_MATCH', reyes=['PFF:14', 'WCT:E13'],
  relation='Proved: eq. (2) = PFF eq. (14) with μ_PFF = −μ, k⋆ = 1, γ₃ = ν₂, minus ν₁u² (sh_rhs_eq_pff); likewise eq. (2) = E13 (r = −1 − μ, a = 2, b = 1, β = ν₂) at real u, minus ν₁u² (sh_rhs_eq_e13). Shared: the (Δ + k⋆²)² linear operator with cubic saturation. Proved obstructions: no PFF (14) or E13 parameters (even complex E13 ones) reproduce (2) unless ν₁ = 0, because both Reyes right-hand sides are odd in u and ν₁u² is even (no_pff_instance, no_e13_instance). Every proved pattern (Theorems 5.1–5.7) uses ν₁ = −1.6, so it lies outside the shared sub-case. PFF (14) is written for the pattern-forming sign; the paper needs μ_PFF = −μ < 0.',
  assumptions=['ν₁ = 0 for equality', 'k⋆ = 1', 'real u', 'pointwise values of Δu and Δ²u'],
  lean={'external': [B + 'shRhs', B + 'shResidual'], 'reyes': ['WCT.Registry.pffSHRhs', 'WCT.Registry.e13Rhs'], 'bridge': [B + 'sh_rhs_eq_pff', B + 'no_pff_instance', B + 'sh_rhs_eq_e13', B + 'e13_odd', B + 'no_e13_instance']},
  generic_overlap='Swift–Hohenberg (1977); quadratic–cubic SH is the standard model for localized planar patterns (Lloyd–Sandstede–Avitabile–Champneys, Makrides–Sandstede). PFF (14) cites Swift–Hohenberg 1977.', distinctiveness='established')
a('assumption', '§1.1, Assumption 1 for eq. (27); §4, L = (Id + Δ)² + μ', 'Fourier symbol l(ξ) polynomial with |l(ξ)| > 0 for all ξ; for SH, l = (1 − |2πξ|²)² + μ > 0 iff μ > 0 ("the sign of μ is essential")', 'EQUIVALENT_MATCH', reyes=['WCT:E12'],
  relation='Proved: −l(k) is the E12 growth rate with r = −1 − μ, a = 2, b = 1 (sh_linear_is_e12), with E12 band centre k⋆ = √(a/2b) = 1 and E64 wavelength λ⋆ = 2π (sh_selected_wavenumber), and E12 peak value r + a²/4b = −μ (sh_e12_square). Assumption 1 (l > 0 for μ > 0, sh_symbol_pos) is therefore equivalent to E12 having no growing mode (sh_no_growing_band): the paper works in the damped regime, the opposite of the E12 band-selection regime μ_E12 > 0.',
  assumptions=['angular wavenumber k = 2π|ξ|'],
  lean={'external': [B + 'shSymbol', B + 'sh_symbol_pos'], 'reyes': 'WCT.Registry.e12Rate', 'bridge': [B + 'sh_linear_is_e12', B + 'sh_e12_square', B + 'sh_no_growing_band', B + 'sh_selected_wavenumber']},
  generic_overlap='Swift–Hohenberg linear growth rate (textbook).', distinctiveness='established')
a('equation', '§4, eq. (27)', 'Stationary localized problem F(u) = (Id + Δ)²u + μu + ν₁u² + ν₂u³ = 0, x ∈ ℝ², lim_{|x|→∞} u = 0, with L = (Id + Δ)² + μ, G(u) = ν₁u² + ν₂u³', 'PARTIAL_MATCH', reyes=['D4:eq'],
  relation='Proved: for real u, F(u) = D4 Euler–Lagrange residual with k = 1, β = −ν₂, γ = 0, ω = −μ, plus ν₁u² (sh_residual_eq_d4); l(k) = d4Symbol(1, k²) − ω (sh_symbol_is_d4), so Assumption 1 is ω below the spectrum [0, ∞) of (Δ + 1)², the sign D4:EL also has (ω < 0). Obstructions: no D4 parameters reproduce (27) unless ν₁ = 0 (no_d4_instance); γ = 0 is outside D4\'s range (its lower bound needs γ > 0); D4 is a complex Hamiltonian (NLS) problem with a mass constraint, (27) a real gradient-flow equilibrium.',
  assumptions=['ν₁ = 0 and γ = 0 for equality', 'real u'],
  lean={'external': B + 'shResidual', 'reyes': ['WCT.Registry.d4ELResidual', 'WCT.Registry.d4Symbol'], 'bridge': [B + 'sh_residual_eq_d4', B + 'sh_symbol_is_d4', B + 'd4_odd', B + 'no_d4_instance']},
  generic_overlap='Fourth-order NLS with (Δ + k²)² dispersion and localized SH equilibria are both standard.', distinctiveness='established')
a('definition', '§1.1, Assumptions 2–3, eqs. (4)–(5)', 'H^l = {u ∈ L² : ∫|û|²|l|² < ∞} with ‖u‖_l = ‖Lu‖₂; G-symmetric subspaces L²_G, H^l_G; F : H^l_G → L²_G', 'NO_MATCH',
  search=search(r'H\^?l', r'symmetric subspace', considered=['D4:H'], note='D4 works in H²(ℝ²; ℂ) without symmetry reduction.'), distinctiveness='established')
a('result', '§2, Lemma 2.1', 'For a square-lattice space group gx = Ax + b: u(gx) = u(x) for all g iff α_g(n)u_{β_g(n)} = u_n with β_g(n) = An, α_g(n) = exp(2πiβ_g(n)·b)', 'NO_MATCH',
  search=search(r'space group', r'Fourier coefficient', considered=['PFF:WZ'], note='No crystallographic symmetry reduction of Fourier series in the corpus.'), distinctiveness='established')
a('result', '§2.1, Lemma 2.2 and Definition 2.1', 'γ_G : L²_{G,Ω₀} → ℓ²_G is an isometric isomorphism (Parseval); maximal square-lattice space subgroup H of G', 'NO_MATCH',
  search=search(r'Parseval', considered=[], note='Generic Parseval mentions only.'), distinctiveness='established')
a('result', '§3.1, Theorem 3.1 (radii polynomial, case H = G)', '‖AF(u₀)‖_l ≤ Y₀, ‖Id − ADF(u₀)‖_l ≤ Z₁, ‖A(DF(h) − DF(u₀))‖_l ≤ Z₂(r)‖h − u₀‖_l; if ½Z₂r² − (1 − Z₁)r + Y₀ < 0 and Z₁ + Z₂r < 1 then a unique zero exists in B_r(u₀)', 'NO_MATCH',
  search=search(r'Newton.Kantorovich', r'radii polynomial', considered=[], note='Not in the corpus.'),
  lean={'external': B + 'radii_forces_Z1'},
  rationale='Proved scalar consequence only: the first inequality with Y₀, Z₂ ≥ 0 already forces Z₁ < 1 (radii_forces_Z1). The fixed-point argument is cited from [30] and not formalised.', distinctiveness='established')
a('result', '§3.2, Theorem 3.2 (H < G isolating)', 'With w₀ = (1/|G|)Σ g·u₀ and H the maximal square-lattice subgroup, the radii-polynomial conditions with extra bounds Y_s, Z_s give a unique G-symmetric zero', 'NO_MATCH',
  search=search(r'symmetri[sz]ation', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('construction', '§3.3.1, eqs. (19)–(20), Lemmas 3.3–3.5', 'For j an odd prime and SE(2)-invariant solution sets: unfolding parameter f(β, w) = Lw + G(w) + β∂_{x₂}w₀/ρ, augmented F(β, w) = ((L(w − w₀), ∂_{x₂}w₀)₂/ρ, f(β, w)); zeros have β = 0 when w₀ ≠ 0', 'NO_MATCH',
  search=search(r'unfolding', r'Lagrange multiplier', considered=['D4:compact'], note='D4:compact handles translation invariance by compactness modulo translations, not by an unfolding parameter.'), distinctiveness='established')
a('result', '§3.3.3, Lemma 3.6 and Theorem 3.7', 'Rotations R_θ commute with DF(0, w₀)⁻¹ on the relevant subspace; for odd m ≠ 3 the augmented radii polynomial yields a unique D_m-symmetric zero', 'NO_MATCH',
  search=search(r'dihedral', considered=['PFF:WZ'], note='PFF mentions a D4 lattice cell (discrete primer), not dihedral symmetry of localized solutions.'), distinctiveness='established')
a('result', '§4, Lemma 4.1', 'For G = D_j: H = D_j (j = 2, 4), H = D_{j₀} with j₀ the largest of {2, 4} dividing j (j composite, not 4), H = Z₂ × Z₁ (j an odd prime)', 'NO_MATCH',
  search=search(r'dihedral group', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('construction', '§4, initial guess and eq. (28)', 'ū₀(x) = α Σ_{k=0}^{j−1} sech(β|R_{2πk/j}x|), Newton refinement on a Galerkin projection, trace conditions ∂_n^j u|_{∂Ω₀} = 0 (j ≤ 3), symmetrisation u₀ = (1/|H|)Σ h·u₀^full', 'NO_MATCH',
  search=search(r'sech', considered=['D4:neg'], note='D4:neg uses an anisotropic Gaussian trial function for a variational bound, not a sech ring for Newton iteration.'), distinctiveness='established')
a('result', '§4.1–4.2 and Appendices A–B, Lemmas 4.2–4.10', 'Explicit computable bounds Y₀, Z₁, Z_u, Y_s, Z₂, Z_s (constant κ of (30), multiplier estimates, ‖w − g·w‖₂ via continuous integrals)', 'NO_MATCH',
  search=search(r'interval arithmetic', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('result', '§5, Theorems 5.1–5.7', 'Computer-assisted existence and local uniqueness of localized D₂ (μ = 0.24), D₄ (0.28), D₆ (0.32), D₈ (0.28), D₁₀ (0.25), D₁₂ (0.28) and D₅ (0.2) patterns with ν₁ = −1.6, ν₂ = 1 and radii r₀ from 7·10⁻⁶ to 3·10⁻⁴; first proof of a D₅ localized pattern', 'NO_MATCH',
  search=search(r'localized pattern', considered=['D4:compact', 'D4:binding'], note='D4 proves existence of a minimiser by concentration–compactness, not a symmetric localized SH pattern; and ν₁ ≠ 0 places these patterns outside the PFF (14) / E13 / D4 equations (no_pff_instance, no_e13_instance, no_d4_instance).'), distinctiveness='established')
a('remark', '§6, Conclusion', 'Outlook: symmetric branches and symmetry-breaking bifurcations; bottleneck ‖w − g·w‖₂ computations; hexagonal-lattice space groups (D₃, D₆) not yet compatible', 'NO_MATCH',
  search=search(r'hexagonal', considered=[], note='Corpus hexagon mentions concern lattice cells and cymatics, not this method.'), distinctiveness='established')
write({'pid': P, 'doi': '10.48550/arXiv.2509.10375', 'requested_case': '#47 (inventory physics rank 47; POST-DATE CONVERGENCE; related claim WCT-PFF-001)', 'track': 'WCT',
       'title': 'Blanco, Cadiot, Proving symmetry of localized solutions and application to dihedral patterns in the planar Swift-Hohenberg PDE',
       'versions_read': ['arXiv v1 (2025-09-12), full text (2919 lines incl. appendices)'],
       'extraction_complete': True,
       'extraction_note': 'Complete v1 enumerated at statement level: 16 items; numbered equations (1)–(30) and every lemma and theorem are assigned to one item.',
       'attribution': {'distinctiveness': 'The overlaps are Swift–Hohenberg structure: the (Δ + k⋆²)² linear operator, its E12 growth rate and the cubic term. This is textbook pattern-formation mathematics (Swift–Hohenberg 1977, cited by PFF itself). The paper\'s substance (symmetric Fourier spaces, Newton–Kantorovich computer-assisted proofs, unfolding parameters) has no Reyes counterpart. The quadratic term ν₁u², present in every proved result, is outside all Reyes forms.',
                       'precedence': 'PFF in-text original release 2025-09-08 (four days before v1, 2025-09-12); the corpus copy carries a 2025-11-11 revision, so whether eq. (14) was in the 2025-09-08 release is not established. E12/E13 first appear 2025-12-19 and D4 2026-10-23, both after v1. The authors\' own earlier SH proofs ([12], [13]) precede both.',
                       'antecedents': 'Cited: Cadiot–Lessard–Nave [12], [13] (localized solutions, non-radial SH patterns), Lloyd–Sandstede and Lloyd–Sandstede–Avitabile–Champneys [20], [22], Makrides–Sandstede [23], Mielke [25], Hill–Bramburger–Lloyd [17], [18] (dihedral patterns), van den Berg et al. [28]–[31]. Reference [3] (D4Fourier.jl) refers to the dihedral group D4, not to Reyes.',
                       'citation': 'No citation of Reyes, WCT or PFF (31 references checked).',
                       'transmission': 'None found.',
                       'status': 'POST-DATE CONVERGENCE label retained as inventory label (the relevant Reyes items mostly postdate v1); matches are established mathematics; attribution unresolved'}}, I)
