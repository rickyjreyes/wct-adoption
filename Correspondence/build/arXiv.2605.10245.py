import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'arXiv:2605.10245'
X = 'External.Mass.CompactCycleKoideSource.'
X0 = 'External.Mass.CompactCycleKoide.'
B = 'Bridges.Correspondence.GreenDressedKoide.'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
a('equation', '§I, eq:SMYukawa and the text after it', 'SM charged-lepton Yukawa term −L̄_i(Y_e)_{ij}HE_j + h.c.; after EWSB in unitary gauge M_e = vY_e/√2, v ≃ 246 GeV', 'NO_MATCH',
  search=search(r'Yukawa', considered=['KO:1'], note='Corpus Yukawa mentions are qualitative; no Yukawa matrix in KO or LCF.'), generic_overlap='Standard Model (Glashow, Weinberg, Salam; Higgs mechanism).', distinctiveness='established')
a('definition', '§I, eq:Koide', 'Koide ratio Q_ℓ = (m_e + m_μ + m_τ)/(√m_e + √m_μ + √m_τ)² ≃ 2/3 (pole masses)', 'EXACT_MATCH', reyes=['KO:1'],
  relation='Proved: for nonnegative masses Q_ℓ = koideFromRoots(√m) (koideQ_eq_r14), the R14 transcription of KO eq. (1).',
  lean={'external': B + 'koideQ', 'reyes': 'ReleaseProofs.R14.koideFromRoots', 'bridge': B + 'koideQ_eq_r14'},
  generic_overlap='Koide (1981, 1983); textbook definition.', distinctiveness='established')
a('construction', '§I, Foot interpretation', 'z = (√m_e, √m_μ, √m_τ), d̂ = (1,1,1)/√3; Q = 2/3 ⇔ the angle between z and d̂ is π/4', 'EQUIVALENT_MATCH', reyes=['KO:2'],
  relation='KO eq. (2): Q = 1/(3cos²θ) with θ the angle to (1,1,1) (R14 koide_geometric_invariant: Q·cos²θ = 1/3); Q = 2/3 ⇔ cos²θ = 1/2 ⇔ θ = π/4.',
  lean={'external': B + 'footCosSq', 'reyes': 'ReleaseProofs.R14.koide_geometric_invariant', 'bridge': [B + 'footCosSq_eq_r14', B + 'koide_iff_foot']}, generic_overlap='Foot (1994), cited by the paper.', distinctiveness='established')
a('remark', '§I, novelty paragraph', 'The Z₃ square-root-mass parametrization and δ ≃ 2/9 predate the paper (Żenczykowski 2012, 2014); claimed novelty is the combination (i) antiperiodic two-mode seed, (ii) periodic symmetric-square carrier, (iii) coherent branch-real order parameter, (iv) quadratic overlap map, (v) endpoint-dipole Green/Berry matching', 'NO_MATCH',
  search=search(r'2/9', considered=['LCF:78'], note='No 2/9 phase in the Reyes texts read (KO, LCF). A Reyes TeX "koide_236_A2_SU3_braid_phase_window_covariance_upgrade" (revised 2026-10-06; cited as P05 in geometry_of_resonance docs/GEOMETRIC_SCALE_OPERATOR_AUDIT.md, commit a84a4f0, 2026-10-07) calls 2/9 an "empirical-motivated conjectural target"; its full text is not in the corpus. It postdates v1 (2026-05-11), and Żenczykowski (2012) predates both.'),
  distinctiveness='established')
a('construction', '§II, eqs. antiperiodic, lowestdoublet, Hsign, sym2basis', 'Antiperiodic sector ψ(φ+2π) = −ψ(φ); lowest modes ξ_± = e^{±iφ/2}; Sym²(span{ξ₊,ξ₋}) = span{e^{iφ}, 1, e^{−iφ}} with √2ξ₊ξ₋ = √2', 'STRUCTURAL_MATCH', reyes=['KO:14', 'KO:29'],
  relation='Both constructions tie the 45° Koide cone to a spin-½ (antiperiodic) structure: KO through K(s)² = 2s/(2s+1) at s = ½, the paper through the coherent symmetric square of the antiperiodic doublet. Proved common endpoint: the self-dual cone β = √2 is exactly the KO spin label s = 1/β² = ½ (selfdual_iff_spin_half). The mechanisms differ (rank-one Clebsch–Gordan normalization versus a curvature harmonic), and no map between the constructions is proved beyond the endpoint value.',
  lean={'external': [B + 'antiperiodic_mode', B + 'sym_square'], 'bridge': B + 'selfdual_iff_spin_half'},
  generic_overlap='Antiperiodic (Neveu–Schwarz) spin structure on S¹ and Sym² of a spin-½ doublet are standard.', distinctiveness='undetermined')
a('construction', '§III, eq:Qdef, eq:Qmatrix, eq:Zphi', 'Neutral symmetric order parameter Q_AB; branch-real form Q = [[d, s/√2],[s/√2, d*]], s ∈ ℝ, d = |d|e^{iθ}; form factor Z(φ) = Q₊₊e^{iφ} + √2Q₊₋ + Q₋₋e^{−iφ} = s + 2|d|cos(φ+θ); masses ∝ |Z(φ_a)|²', 'EQUIVALENT_MATCH', reyes=['LCF:57'],
  relation='Proved: Z(2πa/3) is the LCF sampled profile a + b cos(δ + 2πj/3) with a = s, b = 2|d|, δ = θ (formFactor_sample_is_lcf). LCF also sets m_j ∝ (sample)².',
  lean={'external': [B + 'formFactor', B + 'orderParam'], 'reyes': 'WCT.Registry.sampledProfile', 'bridge': B + 'formFactor_sample_is_lcf'},
  generic_overlap='Brannen-type parametrization √m_j = a + b cos(δ + 2πj/3) (Brannen 2006; Koide; Żenczykowski).', distinctiveness='established')
a('result', '§IV, eqs. coherent-square, rank-one-condition, det-Q-sd, selfdual-condition, branch-reality-spinor–branch-real-s-d', 'Coherent sector Q_AB = q_Aq_B ⇔ det Q = 0; det Q = |d|² − s²/2, so rank one ⇔ s² = 2|d|² (self-dual); branch reality q₋ = q₊* gives d = q₊², s = √2|q₊|²', 'NO_MATCH',
  search=search(r'rank.one', r'self.dual', considered=['LCF:70'], note='No order-parameter matrix in the corpus; its consequence s² = 2|d|² is compared in I08.'),
  lean={'external': [B + 'det_orderParam', B + 'rank_one_iff_self_dual', B + 'branch_real_self_dual', B + 'branch_real_rank_one']}, distinctiveness='established')
a('result', '§IV, eqs. Z-kappa-form, kappa-sqrt-two, circle-inner-product and the equal-norm sentence', 'Z = s[1 + κcos(φ+θ)], κ = 2|d|/s; self-dual ⇔ κ = √2 ⇔ singlet norm s² equals doublet norm 2|d|² in ⟨f,g⟩ = ∫f*g dφ/2π', 'EQUIVALENT_MATCH', reyes=['LCF:70', 'LCF:62'],
  relation='Proved: for s ≠ 0 the three samples satisfy Q = 2/3 iff s² = 2r² (selfdual_iff_koide); LCF:70 states the same equal-norm condition as θ = π/4 ⇔ a = b in an orthonormal decomposition.',
  lean={'external': [X0 + 'koide_from_equal_norms'], 'bridge': B + 'selfdual_iff_koide'},
  generic_overlap='Equal singlet/doublet norm form of Koide (Foot 1994; Brannen 2006).', distinctiveness='established')
a('result', '§IV, eqs. three-sampling-points, sampled-root-vector, C3-trig-identities, sampled-vector-sums, Koide-from-selfdual-samples', 'z_a = 1 + √2cos(θ + 2πa/3); Σcos = 0, Σcos² = 3/2; Σz_a = 3, Σz_a² = 6; on the positive branch Q = 6/9 = 2/3; signed square-root vector in general', 'EQUIVALENT_MATCH', reyes=['LCF:62'],
  relation='LCF eqs. (61)–(62): the Koide-circle parametrization gives Q = 2/3. Proved: c3_sum, c3_sumsq (Σx_a² = 3 + 3β²/2), selfdual_Q.',
  lean={'external': [B + 'c3_sum', B + 'c3_sumsq'], 'reyes': 'ReleaseProofs.R14.koideFromRoots', 'bridge': B + 'selfdual_Q'},
  generic_overlap='Standard Z₃ trigonometric sums.', distinctiveness='established')
a('construction', '§V, eqs. clock, ordering, bareweyl', 'Family space span{|0⟩,|1⟩,|2⟩}; clock V|a⟩ = ω^a|a⟩, ω = e^{2πi/3}; ordering |0⟩ = τ, |1⟩ = μ, |2⟩ = e; shift U₀|a⟩ = |a+1⟩, U₀V = ω^{−1}VU₀, U₀³ = 1; U₀ is the projection of a displacement Δ = 2π/3 on the full circle', 'NO_MATCH',
  search=search(r'clock', r'shift operator', considered=['LCF:78'], note='LCF uses ϕ_j = δ + 2πj/3 sampling but no clock–shift algebra.'),
  generic_overlap='Sylvester/Weyl clock–shift matrices.', distinctiveness='established')
a('construction', '§VI, eqs. berry-kernel, circle-green-function, endpoint-dipole-source, endpoint-dipole-fourier, general-berry-functional, berry-phase-general, lambdaB', 'Fast compact sector K = −∂²_φ, Green function Ge^{inφ} = e^{inφ}/n² (n ≠ 0); endpoint dipole j_Δ = δ_{2π}(φ) − δ_{2π}(φ−Δ), (j_Δ)_n = 1 − e^{−inΔ}; S_B = −κ_B⟨a,Ka⟩ + g_B⟨j_Δ,a⟩; Gaussian ratio e^{iγ(Δ)}, γ = (g_B²/4κ_B)⟨j,Gj⟩ = (λ_B/π²)Σ(1 − cos nΔ)/n², λ_B = π²g_B²/κ_B', 'NO_MATCH',
  search=search(r'Berry', r'Green function', considered=['RE:3.9', 'RE:I.1', 'PFF:WZ'], note='Reyes holonomy (RE:3.9, RE:I.1) is a spin-connection/flux phase in the loop winding index ℓ + Φ/Φ₀ + sΓ; PFF:WZ is a Wilczek–Zee connection. Neither uses an inverse-Laplacian endpoint-dipole response.'),
  lean={'external': [X + 'link_factor', X + 'complete_square', X + 'stationary_value']}, generic_overlap='Berry (1984), Simon (1983), Wilczek–Zee (1984); Gaussian integration.', distinctiveness='established')
a('result', '§VI, eqs. general-holonomy, matched-shift-general', 'Σ_{n≥1}(1 − cos(2πn/3))/n² = 2π²/9, γ_{C3} = 2λ_B/9, δ_f = 3γ = 2λ_B/3; λ_B undetermined; U_eff = e^{iγ}U₀, U_eff³ = e^{iδ_f}', 'NO_MATCH',
  search=search(r'2/9', r'Green sum', considered=[], note='See I04 for the only Reyes 2/9 reference (P05, 2026-10-06, not in corpus).'),
  lean={'external': [X + 'green_sum', X + 'gammaC3_eq']}, distinctiveness='established')
a('construction', '§VII, eqs. Z-clock-operator, Z-clock-samples', 'Z(V) = s1 + dV + d*V†; Z(V)|a⟩ = Z(φ_a)|a⟩', 'NO_MATCH',
  search=search(r'clock operator', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('construction', '§VII, eqs. internal-profile-expansion, local-internal-yukawa, yukawa-overlap, aligned-profiles, tight-C3-limit, yukawa-diagonal-samples, quadratic-yukawa-operator', 'Internal profiles L = ΣL_a f^L_a, E = ΣE_b f^R_b; local Yukawa on the cycle; (Y)_ab = y₀∫f^L_a* f^R_b; aligned f^{L,R}_a = Z w_a; tight C₃ limit gives (Y)_ab ≃ y₀|Z(φ_a)|²δ_ab, Y = y*Z†(V)Z(V); no Higgs–Q portal', 'PARTIAL_MATCH', reyes=['LCF:57'],
  relation='Common law: masses are squares of a sampled amplitude (LCF: m_j ∝ σ_j = (a + b cos ϕ_j)²; here m_a ∝ |Z(φ_a)|²). Proved consequence on the self-dual cone: masses_from_samples. The derivation differs: LCF obtains σ_j from curvature-flow filament localization; here it comes from an overlap integral of aligned chiral profiles, which has no LCF counterpart.',
  lean={'reyes': 'WCT.Registry.sampledProfile', 'bridge': B + 'masses_from_samples'}, generic_overlap='Overlap-integral Yukawa textures (split fermions; Arkani-Hamed–Schmaltz).', distinctiveness='established')
a('result', '§VII, eqs. masses-from-Z-samples, general-selfdual-spectrum, mass-scale-M', 'm_a = (v/√2)y*|Z(φ_a)|²; on the cone m_a = M[1 + √2cos(2πa/3 + θ)]², M = (v/√2)y*s²; θ not fixed by the cone', 'EXACT_MATCH', reyes=['LCF:78'],
  relation='Proved: the one-scale spectrum is the LCF two-parameter Koide family μ(1 + √2cos(δ + 2πj/3))² with μ = M, δ = θ (selfdual_spectrum_is_koide_circle), and c·Z(φ_a)² = koideCircleMass(c s², θ, a) on the self-dual cone (masses_from_samples).',
  lean={'reyes': 'WCT.Registry.koideCircleMass', 'bridge': [B + 'selfdual_spectrum_is_koide_circle', B + 'masses_from_samples']},
  generic_overlap='Brannen (2006) mass formula m_n = μ(1 + √2cos(δ + 2πn/3))²; Koide; Żenczykowski (2012).', distinctiveness='established')
a('result', '§VIII, eqs. Zdeltaf-definition, det-Zdeltaf, d-phase-theta, effective-potential-det, theta-potential, theta-minimum-condition, theta-lepton-general', 'Shift-space amplitude 𝒵 = s1 + dU_eff + d*U_eff†; det 𝒵 = s³ − 3s|d|² + e^{iδ}d³ + e^{−iδ}d*³; V_eff ⊃ λ_SD|det Q|² − ρRe det 𝒵; V_θ = −2ρ|d|³cos(3θ + δ_f); minimum 3θ + δ_f ≡ 0 (mod 2π); physical chamber θ⁽⁰⁾ = −δ_f/3 = −2λ_B/9; dressed three-link vertex picture', 'NO_MATCH',
  search=search(r'cos\s*\(?3', r'orientation', considered=['LCF:78'], note='A Reyes audit (geometry_of_resonance GEOMETRIC_SCALE_OPERATOR_AUDIT.md, 2026-10-07) uses the permutation-invariant cubic C₃ = cos 3φ to reconstruct the orientation but states that it does not select it. LCF leaves δ free.'),
  lean={'external': [X + 'det_Z_shift', X + 'det_Z_polar', X + 'orientation_min_iff', X + 'orientation_min_degenerate', X + 'selected_angle', X + 'lambda_reaches_every_angle', X + 'angle_injective_in_lambda']},
  rationale='Proved earlier: the minimum is three-fold degenerate, so the chamber choice is an extra selection, and λ_B reaches every angle.', distinctiveness='established')
a('remark', '§IX, eq:poleY', 'Pole-mass matching Y^pole = (√2/v)M^pole = y*Z†Z as an infrared boundary condition; running Koide differs by ≈ 0.2% at M_Z (Xing–Zhang)', 'NO_MATCH',
  search=search(r'pole mass', considered=['KO:1'], note='KO compares to PDG masses without a pole/running distinction.'), distinctiveness='established')
a('result', '§X, eqs. fit-input-masses, theta-error-compact, ratio-residual, required-delta-Ze; Table I', 'PDG 2026 masses; θ_eμ = −0.222222047074(388), θ_eμ + 2/9 = 1.75148(388)×10⁻⁷ (451.7σ, experimental only); ratio residual −9.8334×10⁻⁶; weighted fit M = 313.8564003 MeV, χ² = 0.188/1, λ_B^fit = 0.9999992118; m_τ from cone 1776.969027 MeV (0.434σ) and from λ_B = 1 1776.967497 MeV (0.417σ); |δZ_e| ≃ (1.8–2.0)×10⁻⁷', 'NO_MATCH',
  search=search(r'1776', considered=['KO:29'], note='KO checks Q = 2/3 against PDG masses; no orientation fit.'),
  lean={'external': [X + 'koide_quadratic_iff', X + 'koide_cone_root', X + 'trig_masses_on_cone']},
  rationale='Reproduced numerically (mpmath, Papers/WCT-07.md). The cone m_τ test uses only the Koide relation (trig_masses_on_cone).', distinctiveness='established')
a('remark', '§XI, eqs. q-fluctuation-coupling, lfv-power-counting', 'Discussion: two matching assumptions (λ_B = 1, pole level); higher-harmonic sensitivity; fluctuation couplings (C_r)/Λ_Q and power counting of C_{4ℓ}, C_{eγ}; alignment removes off-diagonal terms; LFV and lepton-universality constraints', 'NO_MATCH',
  search=search(r'lepton.flavou?r violation', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('result', 'Appendix A (app:perturb)', 's² = 2|d|²(1+η), θ = θ⁽⁰⁾ + Δθ; β = 2|d|/s = √(2/(1+η)); x_a = 1 + βcos(2πa/3 + θ); Q_ℓ = 1/3 + β²/6 = 2/3 − η/3 + O(η²); δln(m_e/m_μ) ≃ 23.06η + 56.14Δθ, δln(m_μ/m_τ) ≃ 1.303η − 4.917Δθ', 'EQUIVALENT_MATCH', reyes=['KO:42', 'KO:29', 'KO:14'],
  relation='Proved: Q_ℓ = 1/3 + β²/6 (appendixA_Q) equals the KO spin-harmonic ratio Q(s) = (2s+1)/(6s) = 1/3 + 1/(6s) under the bijection s = 1/β² (appendixA_is_harmonicQ), and Foot\'s cos²θ = 2/(2+β²) equals K(s)² (foot_cos_sq_is_harmonicK2). In the paper\'s variables s = (1+η)/2 (appendixA_eta_spin); the exact remainder of the η expansion is η²/(3(1+η)) (appendixA_eta). The KO reading (s a spin label, cosθ = K(s)) and the external reading (η a deformation of the rank-one cone) assign different meanings to the same one-parameter family.',
  assumptions=['positive square-root branch', 'β ≠ 0'],
  lean={'external': [B + 'appendixA_Q', B + 'appendixA_eta'], 'reyes': ['ReleaseProofs.R14.harmonicQ', 'ReleaseProofs.R14.harmonicK2'], 'bridge': [B + 'appendixA_is_harmonicQ', B + 'foot_cos_sq_is_harmonicK2', B + 'appendixA_eta_spin']},
  rationale='The four response coefficients were reproduced numerically (mpmath: 23.0597, 56.1439, 1.30324, −4.91709).',
  generic_overlap='Q = (1 + β²/2)/3 for the parametrization 1 + β cos(·) is a standard consequence of the Z₃ sums (Koide; Brannen).', distinctiveness='established')
a('result', 'Appendix B (app:higher)', 'Truncation Z = s + de^{iφ} + d*e^{−iφ}; higher harmonics δZ = c₂e^{2iφ} + c.c. + …; δm_e/m_e ≃ 2δZ_e/Z_e; at θ = −2/9, Z_e ≃ 0.04035; 10⁻⁵ accuracy needs |δZ_e| ≲ 2×10⁻⁷', 'NO_MATCH',
  search=search(r'higher harmonic', considered=['LCF:78'], note='LCF does not discuss harmonic truncation of the sampled profile.'),
  rationale='Z_e = 1 + √2cos(4π/3 − 2/9) = 0.0403499 reproduced numerically.', distinctiveness='established')
write({'pid': P, 'doi': '10.48550/arXiv.2605.10245', 'requested_case': '#7 (WCT; supplied relationship: post-date convergence, potential adoption unverified)', 'track': 'WCT',
       'title': 'K. Shulga, Charged-Lepton Koide Geometry from a Green-Dressed Compact Family Cycle (J. Phys. G 53, 105001 (2026))',
       'versions_read': ['latest arXiv TeX source (lepton_prd_revision_clean.tex, file date 2026-10-05; accepted manuscript), full text including Appendices A and B', 'v1 (2026-05-11) and v2 read in earlier passes (Papers/WCT-07.md, CompactCycleKoideSource)'],
       'extraction_complete': True,
       'extraction_note': 'Complete latest version enumerated at statement level: 21 items; every labelled equation is assigned to one item. Equation numbers differ between versions, so items cite TeX labels.',
       'reyes_side_findings': ['The only Reyes source with the phase 2/9 (P05, koide_236 TeX revised 2026-10-06) is not in the corpus and postdates v1; it calls 2/9 an empirical conjectural target.'],
       'attribution': {'distinctiveness': 'The Koide-side matches (Koide ratio, Foot angle, sampled profile, Koide-circle spectrum, deformed ratio 1/3 + β²/6) are established Koide–Foot–Brannen–Żenczykowski mathematics. The one structural parallel with a Reyes-characteristic flavour, linking the 45° cone to spin-½ (KO s = ½ versus the antiperiodic doublet), has different mechanisms and is recorded as undetermined.',
                       'precedence': 'KO (2025-12-10) and LCF (2026-03-10, in-text) precede v1 (2026-05-11); LCF has no DOI and its first public commit is 2026-06-03. Precedence is not evidence of transmission.',
                       'antecedents': 'Explicitly cited: Koide (1981–1990), Foot (1994), Rivero–Sponer, Sumino, Koide (2010), Rodejohann–Zhang, Kartavtsev, Cao, Żenczykowski (2012, 2014), Gérard et al., Berry, Wilczek–Zee.',
                       'citation': 'No citation of Reyes, WCT, KO or LCF (full text and bibliography checked).',
                       'transmission': 'None found.',
                       'status': 'Inventory label retained; matches are established mathematics; attribution unresolved'}}, I)
