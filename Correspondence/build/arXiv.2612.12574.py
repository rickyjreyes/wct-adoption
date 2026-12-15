import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'arXiv:2612.12574'
X = 'External.Adoption.QuarticLugiatoLefever.'
B = 'Bridges.Correspondence.QuarticLLE.'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
a('equation', 'eq. (1)/(2), §II; restated as eq. (17)', 'Quartic Lugiato–Lefever equation u_t = −(1+iΔ)u + i|u|²u + σ i ∂ₓ⁴u + S, σ = −1 (anomalous quartic dispersion), steady states from (2)', 'PARTIAL_MATCH', reyes=['WCT:E13', 'WCT:E12'],
  relation='Proved: eq. (1) = S + E13(r = −(1+iΔ), a = 0, b = −σi, β = −i) in one dimension (quartic_lle_is_complex_e13). The shared part is the E13 operator shape (cubic term plus fourth-order derivative) with complexified coefficients. Proved obstructions: no real-coefficient E13 instance reproduces (1) unless σ = 0 (no_real_e13_instance); the linear part of (1) about u = 0 has real part −1 for every wavenumber (lle_linear_damping_uniform), while the E12 growth symbol is uniform only for a = b = 0 (pff_symbol_not_uniform). The quartic term is dispersive here and dissipative band selection in E12/E13. The pump S has no E13 counterpart.',
  assumptions=['complexified E13 coefficients (E13 has real a, b > 0)', 'one space dimension, Δ² = ∂ₓ⁴', 'pointwise values of the derivatives'],
  lean={'external': [B + 'lleRhs', X + 'lle_linear_damping_uniform'], 'reyes': 'WCT.Registry.e13Rhs', 'bridge': [B + 'quartic_lle_is_complex_e13', B + 'no_real_e13_instance', X + 'pff_symbol_not_uniform']},
  generic_overlap='Lugiato–Lefever (1987); pure-quartic Kerr cavity models (Taheri–Matsko–Maleki; Bao et al.; Runge et al. 2020–2025).', distinctiveness='established')
a('equation', 'eq. (3), §II A', 'Homogeneous steady states 0 = −(1+iΔ)u₀ + i|u₀|²u₀ + S; intensity relation |S|² = I(1 + (Δ − I)²), I = |u₀|²; bistable lower branch', 'NO_MATCH',
  search=search(r'homogeneous (state|solution)', r'bistab', considered=['WCT:E13'], note='E13 has no pump term, so it has no nonzero homogeneous state of this form.'),
  lean={'external': X + 'homogeneous_intensity'}, generic_overlap='Standard LLE homogeneous-state relation.', distinctiveness='established')
a('result', 'Fig. 1 caption and text before eq. (4)', '|u₀| = 1 ⇔ |S|² = 1 + (Δ − 1)²; then λ⁴ = −(Δ − 2) is a double root and the λ lie on the diagonals Im λ = ±Re λ, four points of multiplicity two', 'NO_MATCH',
  search=search(r'diagonal', r'eigenvalue', considered=[], note='No spatial-eigenvalue geometry in the corpus.'),
  lean={'external': [X + 'fig1_condition', B + 'fig1_double_root', B + 'fig1_diagonals']}, distinctiveness='established')
a('equation', 'eqs. (4)–(7), §II A', 'Tail linearization σ η\'\'\'\' + (i − Δ + 2|u₀|²)η + u₀²η* = 0 with its conjugate; exponential ansatz gives the 2×2 system (6); vanishing determinant gives λ⁴ = [(Δ − 2|u₀|²) ± i√(1 − |u₀|⁴)]/σ; λ and iλ share λ⁴ (quartet structure); Fig. 2: for |u₀| < 1 the two λ⁴ form a conjugate pair', 'NO_MATCH',
  search=search(r'spatial eigenvalue', r'oscillat\w* tail', considered=['WCT:E12', 'D4:eq'], note='"oscillatory tail" occurs in the corpus only for LIGO ringdown (Constants paper). E12 is a temporal growth symbol in k², not a spatial decay problem about a pumped background; D4:eq has no background state.'),
  lean={'external': [X + 'tail_determinant_zero', B + 'eq7_is_kappa4', B + 'kappa4_discriminant', B + 'quartet_rotation']}, distinctiveness='established')
a('construction', 'text after eq. (7) and eq. (8)', 'Eigenvector amplitudes A = iu₀²C, B = (1 ± √(1 − |u₀|⁴))C; general tail η(x) = iu₀²Ce^{λx} + (1 ± √(1−|u₀|⁴))C*e^{λ*x}', 'NO_MATCH',
  search=search(r'tail solution', considered=[], note='Not in the corpus.'), lean={'external': X + 'tail_amplitudes_solve'}, distinctiveness='established')
a('result', 'eqs. (9)–(10) and the paragraph after them; Fig. 3', 'Two decaying modes η₁ ∝ e^{−rx}, η₂ ∝ e^{−kx} with exponents −r + ik and −k − ir; at Δ = 20, S = 6: |u₀|² ≈ 0.0906, r = 1.51104, k = 1.47357; fitted C₁, θ₁, C₂, θ₂, residual 3.4×10⁻⁴; amplitude ratio (1 + √(1−|u₀|⁴))/|u₀|² = 22.03; single-mode fit exponent −1.48317 + 1.50099i is not a root of (7)', 'NO_MATCH',
  search=search(r'decay rate', r'two modes', considered=[], note='Not in the corpus.'),
  lean={'external': [X + 'intensity_value', B + 'mode_exponents_rotate', B + 'amplitude_ratio_value']},
  rationale='Proved: the second exponent is i times the first; |u₀|² = 0.0906 satisfies (3) at Δ = 20, |S|² = 36 within 0.01; the amplitude ratio lies in (22.02, 22.04). r and k were reproduced numerically from (7) in the first protocol (Papers/AdoptionBatch1-Corrected.md).', distinctiveness='established')
a('remark', '§II A, last paragraph', 'Quadratic cavity solitons have monotonic tails over most of parameter space (oscillatory only for Δ < 2); monotonic tails prevent soliton molecules and give slow drift', 'NO_MATCH',
  search=search(r'soliton molecule', r'monotonic tail', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('definition', 'eqs. (11)–(12), §II B 1', 'Momentum density p(x,t) = Im(u* uₓ) and momentum P_[x₁,x₂](t) = ∫ Im(u* uₓ) dx', 'EXACT_MATCH', reyes=['RCA:J'],
  relation='Same expression: the one-dimensional RCA current J = Im(ψ*∇ψ) (RCA §9.1) and the momentum density (11) coincide as functions of (u, uₓ) (momentum_is_rca_current, both defined independently). Roles differ: the RCA uses it as the probability current of a Schrödinger-type continuity law ∂ₜρ + ∇·J = 0; in (1) it is the field momentum of a damped, driven equation and is not conserved.',
  lean={'external': B + 'momentumDensity', 'reyes': 'RCA.Registry.rcaCurrent', 'bridge': B + 'momentum_is_rca_current'},
  generic_overlap='Textbook Schrödinger current / NLS momentum density (Madelung 1927; any quantum mechanics text). Not distinctive.', distinctiveness='established')
a('result', 'eq. (13)', 'Momentum balance d/dt P = [Im(u* u_t)]_{x₁}^{x₂} + 2∫ Im(u_t* uₓ) dx (integration by parts)', 'NO_MATCH',
  search=search(r'momentum (balance|flux)', considered=['RCA:J', 'PFF:WZ'], note='The RCA continuity law balances density ρ, not momentum. "momentum flux" occurs in PFF as ∇·T of a stress tensor, not this half-line balance.'),
  lean={'external': B + 'eq13_swap'}, generic_overlap='Manton (1979) force calculation; Manton–Sutcliffe, Topological Solitons.', distinctiveness='established')
a('construction', 'eqs. (14)–(18), §II B 2', 'Single soliton u_s = u₀ + ζ; two-soliton superposition u = u₀ + ζ_L + ζ_R with ζ_L(x) = ζ(x + x_c), ζ_R(x) = ζ(x − x_c), Δx = 2x_c; N[u₀] = N[u₀ + ζ_{L,R}] = 0', 'NO_MATCH',
  search=search(r'superposition', r'two.soliton', considered=[], note='Corpus "superposition" hits are linear mode superpositions, not soliton pairs on a background.'), distinctiveness='established')
a('result', 'eqs. (19)–(20)', 'Only the cubic term survives: u_t = i[|u₀+ζ_L+ζ_R|²(u₀+ζ_L+ζ_R) − |u₀+ζ_L|²(u₀+ζ_L) − |u₀+ζ_R|²(u₀+ζ_R) + |u₀|²u₀], expanded to the bracket of (20)', 'NO_MATCH',
  search=search(r'cross term', considered=[], note='Not in the corpus.'), lean={'external': B + 'cubic_remainder'},
  rationale='Proved as a polynomial identity in u₀, ζ_L, ζ_R and their conjugates; the printed bracket of (20) is correct.', distinctiveness='established')
a('result', 'eqs. (21)–(25), §II B 3', 'Boundary term: [Im(u* u_t)]₀^∞ with u* u_t → 0 at ∞; at x = 0, u = u₀ + 2ζ(x_c), u_t(0) = i(4u₀|ζ|² + 2u₀*ζ² + 6|ζ|²ζ) (23); u* u_t (24); quadratic part −2|u₀|²|ζ(x_c)|² − 4(Re(u₀*ζ(x_c)))² (25), using 4(Re z)² = 2Re(z²) + 2|z|²', 'NO_MATCH',
  search=search(r'boundary term', considered=[], note='Not in the corpus.'),
  lean={'external': [B + 'midpoint_bracket', B + 'eq24', B + 're_sq_identity', B + 'eq25']},
  rationale='Proved: (23), (24) and the quadratic part of (25) follow exactly from (20) at ζ_L = ζ_R = ζ(x_c). In (25) the extracted text shows "4ℜ(u₀*ζ(x_c))" with the square on a separate line; the identity holds with the square.', distinctiveness='established')
a('result', 'eqs. (26)–(35)', 'Integral term 2∫₀^∞ Im(u_t* uₓ): with u = u_R + ζ_L, (28)–(31) keep first order in ζ_L; G(x) built from u_s (32)–(33); first-order formula (34); dropped terms of order |η(x_c)|³ (35)', 'NO_MATCH',
  search=search(r'first order in', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('result', 'eqs. (36)–(44)', 'Shift x ↦ x + 2x_c and insert the tail (37); Laplace transform Ĝ(λ) = ∫G(x)e^{λx}dx (41); Z_j = A_j Ĝ(λ̂*_j)* (43); integral term −2|Z₁|e^{−2rx_c}cos(2kx_c + arg Z₁) − 2|Z₂|e^{−2kx_c}cos(2rx_c − arg Z₂) (44)', 'NO_MATCH',
  search=search(r'Laplace transform', considered=[], note='Corpus Laplace hits are Laplacian operators, not transforms of soliton profiles.'), distinctiveness='established')
a('result', 'eqs. (45)–(49), §II B 4', 'Force F = dP_[0,∞)/dt at t = 0 = boundary (25) + integral (44); in x_c alone (46)–(47); slow-mode asymptotics F ≃ e^{−2kx_c}(A₀ + A₂cos(2rx_c + φ)) (48) with explicit A₀, A₂, φ (49), valid for e^{−(r−k)x_c} ≪ 1', 'NO_MATCH',
  search=search(r'force between', r'tail.interaction', considered=['WCT:E13'], note='No soliton-interaction force in the corpus; WCT "force" statements concern emergent field forces, not tail-overlap forces between localized states.'),
  generic_overlap='Manton (1979); Gorshkov–Ostrovsky (1981); Malomed (1991) soliton-interaction asymptotics.', distinctiveness='established')
a('construction', '§III, numerical methods; eq. (50)', 'Steady states by Newton/continuation; Gaussian approximations u ≈ u₀ + Σ a e^{−(x−x_j)²/w²} (50) as initial data; dynamics by split-step', 'NO_MATCH',
  search=search(r'Gaussian (approximation|ansatz)', considered=[], note='Not in the corpus as a soliton-pair initial datum.'), distinctiveness='established')
a('result', '§III A; Figs. 4–6', 'Two-soliton bound states at separations dx_n (Fig. 5: 2.6845, 4.6590, 6.7640, 8.8593, 10.9532), alternately stable and unstable; linearization spectrum symmetric about Re λ = −1 with translational eigenvalues 0 and −2', 'NO_MATCH',
  search=search(r'bound state', r'linearization spectrum', considered=['D4:binding', 'D4:orbital'], note='D4:binding concerns strict subadditivity of a minimization problem (one minimizer splitting), not equilibria between two localized states; D4:orbital is orbital stability of a minimizing set.'),
  lean={'external': B + 'homogeneous_charpoly'},
  rationale='Proved only for the homogeneous background: on e^{iqx} the characteristic polynomial is (λ+1)² − (ρ⁴ − β²), so the spectrum is symmetric about −1. The soliton-spectrum statement is numerical in the paper and is not formalized.', distinctiveness='established')
a('result', 'eq. (51); Fig. 7; Table I', 'One-mode force F ≃ e^{−1.48317Δx}(A₀ + A₂cos(1.50099Δx + 0.8361)), A₀ = −21.07, A₂ = 7758.5; effective mass m = 6.58; Table I zeros of acceleration, one-mode, two-mode force and dx_n', 'NO_MATCH',
  search=search(r'acceleration', r'zero crossing', considered=[], note='Not in the corpus.'),
  rationale='Numerical check (not Lean): the zeros of eq. (61) at Δx = 2x_c reproduce Table I column 4 to ≤ 1×10⁻⁴ (2.5675, 4.6655, 6.7676, 8.8612, 10.9592, 13.0485, 15.1426, 17.2276). The zeros of eq. (51) as printed are 2.5843, 4.6737, 6.7703, 8.8597, 10.9564, 13.0457, 15.1424, 17.2318, which differ from column 3 by between 0.0004 and 0.023. The column is labeled "interpolated", so the difference may come from interpolating a sampled curve; this is recorded as an observation, not as an error.', distinctiveness='established')
a('result', '§III B; Figs. 8–12', 'Soliton triplets and quadruplets built from the pair spacings dx₁, dx₂; configurations of up to 17 solitons with equal spacing; stability by linearization and direct simulation', 'NO_MATCH',
  search=search(r'triplet', r'soliton crystal', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('result', 'Appendix A, eqs. (52)–(57)', 'General dispersive order κ: σ i^{κ+1}∂ₓ^κ u; linearization (53); system (54) with α = 2ρ² − Δ; determinant (λ^κ)² + B_κλ^κ + 3ρ⁴ − 4Δρ² + Δ² + 1 = 0 (55) with B_κ = 2σ(−1)^{κ/2}α for even κ (56) and B_κ = −2σ(−1)^{(κ+1)/2} for odd κ (57); for κ = 4 this is eq. (7)', 'NO_MATCH',
  search=search(r'dispersive order', r'higher.order dispersion', considered=['WCT:E12'], note='No general-order dispersion analysis in the corpus.'),
  lean={'external': [B + 'tailDet', B + 'appendixA_even', B + 'appendixA_odd', B + 'kappa4_root', B + 'eq7_is_kappa4']},
  rationale='Proved for every m: (55)–(56) for κ = 2m and (55), (57) for κ = 2m + 1 (σ² = 1, |u₀|² = ρ²); the κ = 4 root −σα ± i√(1−ρ⁴) and its agreement with (7).', distinctiveness='established')
a('result', 'Appendix B, eqs. (58)–(63); Fig. 13', 'Two-mode force: cross terms (58), full expression (59)–(60), numerical constants at Δ = 20, S = 6 giving (61); case Δ = 3, S = 1.7 with r = 0.96702, k = 0.79512 giving (62) and one-mode (63); dx_i = 4.2662, 6.9949, 9.9236, 13.0177, 16.2426', 'NO_MATCH',
  search=search(r'two.mode', considered=[], note='Not in the corpus.'),
  rationale='Numerical check: the zeros of (61) reproduce Table I column 4 (see I18). The zeros of (62) (4.087, 7.020, 10.095, 13.066, 16.395) and (63) (3.348, 6.467, 9.861, 12.981, 16.375) approximate the dx_i asymptotically, consistent with the paper\'s Fig. 13 discussion.', distinctiveness='established')
a('remark', '§IV, conclusions', 'The fixed points are a consequence of the oscillatory tails (9)–(10); outlook: other dispersive orders, two dimensions, fractional dispersion', 'NO_MATCH',
  search=search(r'fractional (derivative|dispersion)', considered=[], note='Not in the corpus.'), distinctiveness='established')
write({'pid': P, 'doi': '10.48550/arXiv.2612.12574', 'requested_case': '#68 (inventory internal id 76; POST-DATE CONVERGENCE; related claim WCT-PFF-001)', 'track': 'WCT',
       'title': 'Decker, Demirkaya, de Sterke, Kevrekidis, Lustri, Runge, Silvestri, Tsolias, Soliton Interactions and Bound States in the Quartic Lugiato–Lefever Equation',
       'versions_read': ['arXiv v1 (2026-12-08), full text including Appendices A and B'],
       'extraction_complete': True,
       'extraction_note': 'Complete v1 enumerated at statement level: 22 items. Numbered equations (1)–(63) are each assigned to exactly one item; figures and Table I are attached to the result they illustrate.',
       'attribution': {'distinctiveness': 'All objects are established (Lugiato–Lefever model, pure-quartic dispersion, Manton-type force calculation, oscillatory-tail binding). The overlaps with Reyes objects are the E13 operator shape with complexified coefficients (PARTIAL, with proved obstructions) and the textbook current Im(ψ*∇ψ) (EXACT, not distinctive).',
                       'precedence': 'WCT-PFF-001 (2025-09-08) and RCA (2025-06-11/2025-11-26) precede v1 (2026-12-08). Precedence alone is not evidence of transmission.',
                       'antecedents': 'Cited: Lugiato–Lefever, pure-quartic soliton literature (Runge, de Sterke, Blanco-Redondo, Taheri, Bao), Manton force method, Parra-Rivas et al. on tails and molecules.',
                       'citation': 'No citation of Reyes, WCT or RCA (full text and references checked).',
                       'transmission': 'None found.',
                       'status': 'POST-DATE CONVERGENCE label retained as inventory label; matches are established mathematics; attribution unresolved'}}, I)
