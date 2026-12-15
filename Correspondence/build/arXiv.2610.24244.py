import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'arXiv:2610.24244'
X = 'External.Adoption.BiharmonicBlowupScaling.'
B = 'Bridges.Correspondence.BiharmonicBlowup.'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
a('equation', 'eq. (1.1), Abstract', 'Focusing mass-critical inhomogeneous biharmonic NLS i∂_t u = Δ²u − |x|^{−b}|u|^{(8−2b)/N}u, 0 < b < min{4, N/2}, u(0) = u₀ ∈ H²(ℝ^N)', 'NO_MATCH',
  search=search(r'biharmonic|fourth.order Schr', considered=['D4:eq', 'WCT:E13', 'WCT:E14'],
                note='D4:eq is i u_t = (Δ+k²)²u − β|u|²u + γ|u|⁴u on ℝ², k > 0, γ > 0 (defocusing quintic). At N = 2, b = 0 the external equation would be D4 with k = 0, β = 0, γ < 0, outside both domains (b > 0 here; k, γ > 0 in D4). Proved: a negative dilation coefficient forces γ < 0 (negative_energy_needs_focusing); with γ ≥ 0 the D4 dilation energy is positive (d4_dilation_positive); with P < 0 it is unbounded below (dilation_unbounded_below). E13/E14 are real gradient flows with −bΔ² damping, not Hamiltonian Δ² dispersion (linear_flow_unitary).'),
  generic_overlap='Karpman (1996), Karpman–Shagalov (2000), Boulenger–Lenzmann (2017); inhomogeneous form Guzmán–Pastor (2020), Liu–Zhang.',
  lean={'external': X + 'linear_flow_unitary', 'bridge': [B + 'negative_energy_needs_focusing', B + 'd4_dilation_positive', B + 'dilation_unbounded_below']},
  distinctiveness='established')
a('functional', '§1, display after (1.1); eq. (1.3) form', 'Mass M(u) = ‖u‖²_{L²} and energy E(u) = ½‖Δu‖² − (N/(2N+8−2b))∫|x|^{−b}|u|^{(2N+8−2b)/N} = ½‖Δu‖² − (1/q)∫|x|^{−b}|u|^q, conserved', 'STRUCTURAL_MATCH', reyes=['D4:H'],
  relation='At N = 2, b = 0 (q = 6), E = ½D − C/6 = ½·H_D4(k = 0, β = 0, γ = −1) (proved). No common admissible instance: the paper requires b > 0, D4 requires k > 0 and γ > 0.',
  assumptions=['N = 2', 'b = 0 (excluded by the paper)', 'k = 0, β = 0, γ = −1 (excluded by D4)'],
  lean={'external': X + 'energy_power_matches', 'reyes': 'WCT.Registry.d4Energy', 'bridge': B + 'energy_at_N2_b0_is_d4'},
  generic_overlap='Standard biharmonic NLS energy (Fibich–Ilan–Papanicolaou 2002; Boulenger–Lenzmann 2017).', distinctiveness='established')
a('construction', '§1, display after (1.1)', 'Mass-critical scaling u_λ(t,x) = λ^{N/2}u(λ⁴t, λx): (1.1) is invariant and the L² norm is preserved', 'PARTIAL_MATCH', reyes=['HUB:B', 'D4:dilation'],
  relation='The spatial part λ^{N/2}u(λx) is the Derrick–Pohozaev dilation of HUB:B with η = N/2, s = 1, and at N = 2 it is the D4 mass-preserving dilation λu(λx). Proved from the integral on ℝ^d: the weighted potential term scales by λ^{sb+ηq−ds} (weighted_nonlinear_scaling). It scales like the bilaplacian term iff Np + 2b = 8 (mass_critical_iff_equal_scaling), giving E(u_λ) = λ⁴E(u); D4 at k = 0, B = 0 has the same λ⁴ homogeneity (d4_dilation_homogeneous). Partial: HUB:B has α > 0 (a gradient term absent here) and no weight |x|^{−b}; D4 has k > 0. Reyes-side defect: the printed HUB:B nonlinear exponent d − (p+2)η is inconsistent with the printed gradient exponent for every η ≠ 0 (hub_stated_exponents_inconsistent).',
  assumptions=['η = N/2, s = 1', 'α = 0 (HUB requires α > 0)', 'b = 0 for the HUB:B comparison'],
  lean={'external': [X + 'critical_exponent_equation', X + 'critical_exponent_energy', X + 'mass_invariant'], 'reyes': 'WCT.Registry.hubStatedExponents',
        'bridge': [B + 'weighted_nonlinear_scaling', B + 'mass_critical_iff_equal_scaling', B + 'd4_dilation_homogeneous', B + 'hub_stated_exponents_inconsistent', B + 'hub_quadratic_exponents_are_s_neg_one']},
  generic_overlap='Derrick (1964), Pohozaev (1965) scaling; both cited by Reyes (HUB, PFF).', distinctiveness='established')
a('definition', 'eq. (1.3)', 'p := (8−2b)/N, q := p + 2 = (2N+8−2b)/N; mass-critical relation Np + 2b = 8; m := M(u₀)', 'NO_MATCH',
  search=search(r'mass.critical', considered=['HUB:B'], note='No mass-critical exponent in the corpus; HUB:B keeps p free.'),
  lean={'external': [X + 'energy_power_matches', B + 'mass_critical_relation']}, distinctiveness='established')
a('result', '§1, local theory paragraph', 'Liu–Zhang local theory: unique maximal solution u ∈ C((−T₋,T₊); H²), conservation of M and E, blow-up alternative T₊ < ∞ ⇒ ‖u(t)‖_{H²} → ∞', 'NO_MATCH',
  search=search(r'well.posed', r'blow.?up alternative', considered=['D4:GWP'], note='D4:GWP (after this v1) proves global H² well-posedness for the defocusing-quintic D4 equation via the coercivity bound; same Duhamel/blow-up-alternative framework, different equation and conclusion.'),
  generic_overlap='Cazenave (2003) local theory; Pausader; Liu–Zhang.', distinctiveness='established')
a('result', 'Theorem 1.1', 'Nonradial finite-time blow-up: N ≥ 1, 0 < b < min{4, N/2}, E(u₀) < 0 ⇒ T₊ < ∞ and T₋ < ∞, ‖u(t)‖_{H²} → ∞ at both ends', 'NO_MATCH',
  search=search(r'blow.?up', r'negative energy', considered=['HUB:B', 'D4:GWP'], note='HUB:B uses "blow-up" for the scaling limit E[A_λ] → −∞ (a static energy statement, not finite-time dynamics). D4:GWP excludes blow-up for γ > 0, consistent with the sign obstruction of I01.'),
  generic_overlap='Glassey-type virial blow-up; Boulenger–Lenzmann; Bai–Majdoub–Saanouni; Cardoso–Farah.', distinctiveness='established')
a('remark', 'Remark 1.2', 'Range of b: θ = 1 − b/4 ∈ (0,1) needs 0 < b < 4; b < N/2 comes only from the H² local theory', 'NO_MATCH',
  search=search(r'1 . b/4', considered=[], note='Not in the corpus.'), lean={'external': B + 'gn_exponents'}, distinctiveness='established')
a('remark', 'Remark 1.3', 'Homogeneous limit b = 0: the gain 1 − b/4 < 1 degenerates, the absorption fails; complementary radial b = 0 result of L. Dinh [16]', 'NO_MATCH',
  search=search(r'homogeneous limit', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('remark', 'Remark 1.4', 'E(u₀) < 0 is sufficient, not necessary; threshold dynamics would need ground state and Pohozaev functional', 'NO_MATCH',
  search=search(r'threshold', r'ground state', considered=['D4:binding'], note='D4 threshold statements concern binding masses, not blow-up thresholds.'), distinctiveness='established')
a('construction', '§2, definitions and eq. (2.1)', 'Exponential multiplier h(s) = e^{−s⁴}, ∇ϕ_R = x h(|x|/R), defect ω_R = 1 − e^{−|x|⁴/R⁴} with c min(|x|⁴/R⁴, 1) ≤ ω_R ≤ min(|x|⁴/R⁴, 1), D_R(u) = ∫ω_R|D²u|²_F, Plancherel ∫|D²u|²_F = ‖Δu‖²', 'NO_MATCH',
  search=search(r'e\^\{?−s', r'localiz', considered=['WCT:E10'], note='No exponential virial weight in the corpus.'),
  lean={'external': [B + 'h_pos', B + 'h_le_one', B + 'h_hasDerivAt', B + 'defect_lower', B + 'defect_upper']}, distinctiveness='established')
a('result', 'Lemma 2.1', 'Eigenvalues of D²ϕ_R: λ_tan = h(s), λ_rad = h(s)(1 − 4s⁴); I − D²ϕ_R ≥ ω_R I; Δϕ_R = h(s)(N − 4s⁴)', 'NO_MATCH',
  search=search(r'radial eigenvalue|tangential', considered=[], note='Not in the corpus.'),
  lean={'external': [B + 'radial_eigenvalue', B + 'eigen_defect', B + 'multiplier_laplacian']}, distinctiveness='established')
a('result', 'Lemma 2.2', 'Derivative bounds |∇²Δϕ_R| + |Δ²ϕ_R| ≤ C R^{−2}ω_R^{1/2}, |Δ³ϕ_R| ≤ C R^{−4} (scaling ϕ_R = R²ϕ₁(x/R), Taylor expansion at 0)', 'NO_MATCH',
  search=search(r'ϕ_R|phi_R', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('result', 'Proposition 3.1, eqs. (3.1)–(3.6)', 'Weighted Gagliardo–Nirenberg: ∫ω_R|x|^{−b}|u|^q ≤ εD_R(u) + C R^{−4}(‖u‖^{2+4p/b} + ‖u‖^q); proof by dyadic annuli A_j, cutoffs η_j, d_j = min((ρ_j/R)⁴,1), local estimate (3.3)–(3.4), θ = 1 − b/4, γ = p/2 + b/4, coefficient bounds ρ_j^{−b}d_j^{1−θ} ≤ R^{−b}, d_jρ_j^{−b−4θ} ≤ R^{−4}, Hölder with γ/(1−θ) = 1 + 2p/b, Young with b/(1−θ) = 4', 'NO_MATCH',
  search=search(r'Gagliardo', considered=['WCT:E66'], note='E66 (geometry_of_resonance EQUATIONS.md, 2025-12-29) is the H¹ inequality ‖u‖_p ≤ C‖∇u‖^θ‖u‖^{1−θ}, carried as an analytic hypothesis in wct-lean; here a weighted, localized H² inequality is proved.'),
  lean={'external': [B + 'gn_exponents', B + 'young_exponents', B + 'inner_coefficient', B + "inner_coefficient'"]}, distinctiveness='established')
a('result', '§3 Step 2 (cited [19])', 'H² Gagliardo–Nirenberg inequality ‖u‖_q^q ≲ ‖D²u‖^{N(q−2)/4}‖u‖^{q−N(q−2)/4} = ‖D²u‖^{2θ}‖u‖^{2γ}', 'NO_MATCH',
  search=search(r'Gagliardo', considered=['WCT:E66'], note='E66 is the first-order (∇u) member of the Gagliardo–Nirenberg family; this is the second-order member. Neither is an instance of the other.'),
  generic_overlap='Gagliardo (1959), Nirenberg (1959).', lean={'external': B + 'gn_exponents'}, distinctiveness='established')
a('result', 'Lemma 3.2, eqs. (3.7)–(3.10)', 'Weighted gradient estimate R^{−2}∫ω_R^{1/2}|∇u|² ≤ εD_R(u) + C R^{−4}‖u‖²', 'NO_MATCH',
  search=search(r'weighted gradient', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('result', '§4, localized virial identity', 'M_ϕ(u) = 2 Im∫ū∇ϕ·∇u; d/dt M_ϕ = 8 Re∑∂_{jk}ϕ ∂_{ik}ū ∂_{ij}u − 4 Re∑∂_{jk}Δϕ ∂_jū ∂_ku − 2∫Δ²ϕ|∇u|² + ∫Δ³ϕ|u|² − (2p/q)∫Δϕ|x|^{−b}|u|^q + (4/q)∫∇ϕ·∇|x|^{−b}|u|^q', 'NO_MATCH',
  search=search(r'virial', considered=['PFF:26', 'D4:dilation'], note='PFF:26 is a stationary Pohozaev-type identity (x·∇φ̄ test) with a gradient term; D4:dilation eq. (3) is a scalar stationarity identity. Neither is a time-dependent localized Morawetz/virial identity.'),
  generic_overlap='Boulenger–Lenzmann Lemma 3.1; Dinh (2021) Lemma 4.3; Liu–Zhang Lemma 3.3.', distinctiveness='established')
a('result', 'Proposition 4.1; Remark 4.2', 'Coercive virial estimate M′_R ≤ 16E(u₀) − c D_R(u) + C R^{−4}F_{b,p}(m), F = m + m^{q/2} + m^{1+2p/b}; Steps: Hessian bound, lower-order terms via Lemma 3.2, nonlinear term rewritten with Np + 2b = 8 as −(16/q)∫ + (2/q)∫Θ_R, Θ_R = 8ω_R + 4ps⁴h, 0 ≤ Θ_R ≤ (8+4p)ω_R, energy recovery 8‖Δu‖² − (16/q)∫ = 16E; the retained defect is essential (Remark 4.2)', 'NO_MATCH',
  search=search(r'coerciv', r'virial', considered=['D4:lower'], note='D4:lower is the static bound H ≥ T − CM, not a virial derivative estimate.'),
  lean={'external': [B + 'nonlinear_virial_rewrite', B + 'theta_bounds', B + 'xexp_le_defect', B + 'energy_recovery', B + 'coercive_virial_assembly']}, distinctiveness='established')
a('result', 'Proposition 5.1', 'Virial–defect estimate |M_R| ≤ C m + C R m^{3/4}D_R(u)^{1/4}: a = x h, ∂_j(a_ja_k) = h(N+1−8s⁴)a_k, |a|⁴ ≲ R⁴ω_R, X² ≤ Cm^{1/2}X + CR²m^{1/2}D_R^{1/2} solved as a quadratic', 'NO_MATCH',
  search=search(r'virial', r'defect', considered=[], note='Not in the corpus.'),
  lean={'external': [B + 'transport_factor', B + 'multiplier_fourth_power', B + 'quadratic_bound']}, distinctiveness='established')
a('result', '§6, proof of Theorem 1.1', 'Riccati argument: choose R with C R^{−4}F ≤ 8e; M′_R ≤ −8e − cD_R; y = −M_R ≥ 2Cm eventually; D_R ≥ cR^{−4}m^{−3}y⁴; y′ ≥ c R^{−4}m^{−3}y⁴ forces y^{−3} ≤ 0 in finite time; backward statement by time reversal ũ(t,x) = u(−t,x) as printed (extracted text; a complex conjugation, needed for NLS time reversal, may be lost in extraction)', 'NO_MATCH',
  search=search(r'Riccati', considered=[], note='No Riccati inequality in the corpus.'),
  lean={'external': B + 'riccati_no_global'}, distinctiveness='established')
a('result', 'Corollary 1.5; eq. (1.2); Remarks 1.6, 7.2', 'Strong instability of every nontrivial standing wave e^{iωt}Q, Δ²Q + ωQ − |x|^{−b}|Q|^pQ = 0: Q_c = cQ has E(Q_c) = ½‖ΔQ‖²(c² − c^q) < 0 for c > 1, ‖Q_c − Q‖_{H²} = (c−1)‖Q‖ → 0; no ground-state, radial or minimizing assumption', 'NO_MATCH',
  search=search(r'standing wave', r'unstab', considered=['D4:orbital', 'D4:EL'], note='Corpus "standing wave" hits (GoR, PFF) are linear confined modes or stable minimizers; D4:orbital (after this v1) proves stability of the defocusing D4 minimizing set. No strong-instability statement.'),
  generic_overlap='Bonheure–Castéras–Gou–Jeanjean (2019); Saanouni–Ghanmi.',
  lean={'external': [B + 'scaled_energy_negative', B + 'scaled_distance']}, distinctiveness='established')
a('result', 'Lemma 7.1; Remark 1.7', 'Pohozaev identities ‖ΔQ‖² + ω‖Q‖² − ∫|x|^{−b}|Q|^q = 0 and ((N−4)/2)‖ΔQ‖² + (N/2)ω‖Q‖² − ((N−b)/q)∫|x|^{−b}|Q|^q = 0; hence E(Q) = 0, ω‖Q‖² = ((4−b)/N)‖ΔQ‖², ω > 0', 'STRUCTURAL_MATCH', reyes=['D4:dilation'],
  relation='At N = 2, b = 0 (q = 6) the zero-energy relation ½D − C/6 = 0 is half of the D4 dilation-stationarity identity (3) evaluated at k = 0, β = 0, γ = −1 (d4_stationarity_is_pohozaev). As in I02 there is no common admissible instance. PFF:26 is a Pohozaev-type identity with a mandatory gradient term (d−2)∫|∇φ|² and a different normalization; not compared further.',
  assumptions=['N = 2', 'b = 0 (excluded by the paper)', 'k = 0, β = 0, γ = −1 (excluded by D4)'],
  lean={'external': B + 'pohozaev_consequences', 'reyes': 'WCT.Registry.d4Stationarity', 'bridge': B + 'd4_stationarity_is_pohozaev'},
  generic_overlap='Pohozaev (1965); biharmonic version Bonheure–Castéras–Gou–Jeanjean Lemma 2.1.', distinctiveness='established')
write({'pid': P, 'doi': '10.48550/arXiv.2610.24244', 'requested_case': '#247 (DIRECT ADOPTION label)', 'track': 'WCT',
       'title': 'Nguyen, Dinh, Nonradial finite-time blow-up for the mass-critical inhomogeneous biharmonic NLS',
       'versions_read': ['arXiv v1 (2026-10-16; manuscript date 2026-09-19), the only version (arXiv API checked 2026-12-15)'],
       'extraction_complete': True,
       'extraction_note': 'Complete v1 enumerated at statement level: 21 items (every theorem, proposition, lemma, corollary, remark with mathematical content, definition and displayed construction). Proof-internal estimates (3.3)–(3.10) and the Step computations are merged into the statement they serve. Remarks 1.6 and 7.2 are folded into I20, Remark 1.7 into I21, Remark 4.2 into I17.',
       'reyes_side_findings': ['HUB:B printed scaling exponents: the gradient and bilaplacian exponents fit A_λ(x) = λ^η A(x/λ), but the nonlinear exponent d − (p+2)η matches no convention λ^η A(λ^s x) unless η = 0 (Lean: hub_stated_exponents_inconsistent with weighted_nonlinear_scaling). The correct nonlinear exponent for the x/λ convention is d + (p+2)η.'],
       'attribution': {'distinctiveness': 'All objects are established (biharmonic NLS: Karpman, Fibich–Ilan–Papanicolaou, Boulenger–Lenzmann; Derrick–Pohozaev scaling; Gagliardo–Nirenberg; localized virial identities). The Reyes overlaps (HUB:B Derrick count, D4 energy and dilation identity) are established mathematics, and the D4 comparison points lie outside both parameter domains.',
                       'precedence': 'HUB (release 2025-08-13, in-text 2025-09-08, first commit 2026-06-03) precedes v1 (2026-10-16). The D4 documents (2026-10-23/29) postdate v1.',
                       'antecedents': 'Explicitly cited: Karpman [14], Karpman–Shagalov [15], Boulenger–Lenzmann [4], Cho–Ozawa–Wang [8], Dinh [9,10], Bai–Majdoub–Saanouni [1], Cardoso–Farah [6], Bonheure–Castéras–Gou–Jeanjean [3], Liu–Zhang [17], Nguyen–Dinh [18].',
                       'citation': 'No citation of Reyes or WCT (full text and references checked).',
                       'transmission': 'None found.',
                       'status': 'DIRECT ADOPTION label retained as inventory label; no mathematical evidence of adoption; attribution unresolved'}}, I)
