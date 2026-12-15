import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'arXiv:2608.19277'
X = 'External.Adoption.KoideEquipartition.'
B = 'Bridges.Correspondence.KoideFlavon.'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
a('definition', 'eq. (1), p.1', 'Koide ratio Q = (m_e+m_μ+m_τ)/(√m_e+√m_μ+√m_τ)², with Q ≈ 2/3 empirically',
  'EXACT_MATCH', reyes=['KO:1'],
  relation='Identical definition. KO eq. (1) defines the same ratio for a mass triplet; R14 formalises it on square roots. For nonnegative masses koideQ(m) = koideFromRoots(√m).',
  assumptions=['m_k ≥ 0'],
  lean={'reyes': 'ReleaseProofs.R14.koideFromRoots', 'bridge': B + 'koideQ_eq_r14'})
a('result', 'p.1', 'Bounds 1/3 ≤ Q < 1 (Q = 1/3 degenerate, Q → 1 extreme hierarchy); permutation invariance',
  'NO_MATCH', search=search(r'1/3\s*≤\s*Q|Q\s*≤\s*1|between 1/3', considered=['KO:2'],
  note='Neither KO nor LCF states the range of Q.'),
  generic_overlap='Follows from KO eq. (2), Q = 1/(3cos²θ), with 1/3 ≤ cos²θ ≤ 1 (Cauchy–Schwarz). Not stated in the corpus.')
a('definition', 'eq. (2), p.2', 'Flavon Φ = Σ_{a=0}^{8} ϕ_a T_a, T_0 = I₃/√6, T_a = λ_a/2 (Gell-Mann)',
  'NO_MATCH', search=search(r'Gell-Mann', considered=[], note='Corpus SU(3) mentions (GoR, constants paper) are gauge-group statements; no adjoint flavon expansion.'))
a('functional', 'eq. (3), p.2', 'L = Tr[∂_μΦ ∂^μΦ] − V_F(Φ) + L_Y', 'NO_MATCH',
  search=search(r'flavon', considered=[], note='No flavon Lagrangian in the corpus.'))
a('equation', 'eq. (4), p.2', 'Effective Yukawa operator L_Y^eff = −(c_F/Λ_F²) Ψ̄_L Φ H Φ Ψ_R + h.c.', 'NO_MATCH',
  search=search(r'Yukawa', considered=[], note='GoR §19 Yukawa-like profile Y_n = κ_n W(x) is a different object.'))
a('construction', 'eq. (5), p.2', 'UV completion: messengers F₁, F₂; c_F = y₁y₂y₃, Λ_F² = M₁M₂', 'NO_MATCH',
  search=search(r'Froggatt|messenger', considered=[], note='No Froggatt–Nielsen construction in the corpus.'))
a('definition', 'eq. (6), p.3', 'Singlet/octet split Φ = Φ₍₀₎ + Φ₍₈₎, I₀ = Tr Φ₍₀₎² = ϕ₀²/2, I₈ = Tr Φ₍₈₎² = ½Σϕ_a², Tr Φ² = I₀ + I₈',
  'PARTIAL_MATCH', reyes=['LCF:70'],
  relation='For the diagonal VEV the split is the LCF decomposition y = a e₀ + b u along the democratic axis: I₀ = (Σλ)²/3 is the squared democratic component, and I₈ = Σλ² − (Σλ)²/3 is the squared orthogonal component Σ(λ_k − S/3)². The general Hermitian (off-diagonal) decomposition has no LCF counterpart.',
  assumptions=['diagonal ⟨Φ⟩ (eq. (11))'],
  lean={'bridge': B + 'octet_is_orthogonal_component'})
a('functional', 'eq. (7), p.3', 'V_F = −μ²(I₀+I₈) + (κ/2)(I₀+I₈)² + (κ′/2)(I₀−I₈)², μ², κ, κ′ > 0', 'NO_MATCH',
  search=search(r'Ginzburg', considered=['WCT:E14'], note='PFF, RE and Cymatics mention Ginzburg–Landau amplitude equations, not a two-invariant biquadratic potential.'),
  generic_overlap='Ginzburg–Landau quartic form (E14 band-pass Lyapunov functional is also quartic).')
a('equation', 'eqs. (8)–(9), p.3', 'Stationarity −μ² + κ(I₀+I₈) ± κ′(I₀−I₈) = 0', 'NO_MATCH',
  search=search(r'stationar', r'invariant', considered=['WCT:E35'], note='No invariant-coordinate stationarity system in the corpus.'),
  generic_overlap='External formalisation: ' + X + 'stationary_equipartition.')
a('result', 'eq. (10), p.3', 'Equipartition I₀ = I₈ = μ²/(2κ) = v_F²/4',
  'PARTIAL_MATCH', reyes=['LCF:70', 'KO:29'],
  relation='The equality I₀ = I₈ is, for the diagonal VEV, the LCF condition a² = b² (θ = π/4), which KO derives at s = 1/2 (θ_ℓ = 45°). The value μ²/(2κ) and the potential-minimisation mechanism have no Reyes counterpart.',
  assumptions=['diagonal ⟨Φ⟩', 'κ, κ′ ≠ 0'],
  lean={'external': X + 'stationary_equipartition', 'bridge': [B + 'octet_is_orthogonal_component', 'Bridges.CurveClosureLocking.koide_equipartition_is_wct_spin_half']})
a('result', 'p.3, after eq. (10)', 'Hessian: the equipartition point is a stable global minimum for κ, κ′ > 0', 'NO_MATCH',
  search=search(r'Hessian', r'equipartition', considered=[], note='Corpus Hessians concern S004/R16 ghost analyses, not this potential.'))
a('construction', 'eq. (11), p.3', '⟨Φ⟩ = (v_F/√2) diag(λ₁,λ₂,λ₃), λ_k > 0, Σλ_k² = 1 (spectral theorem, U(3) rotation)', 'NO_MATCH',
  search=search(r'diag\(', r'spectral theorem', considered=['LCF:70'], note='LCF works with an arbitrary square-root mass vector, not a normalised VEV spectrum.'))
a('result', 'p.3', 'Breaking U(3)_F → U(1)³: 6 Goldstone bosons; radial masses m_hR = √κ v_F = √2 μ, m_hA = √κ′ v_F', 'NO_MATCH',
  search=search(r'Goldstone', considered=[], note='GoR and cross-paper notes mention Goldstone modes generically, not this count or these masses.'))
a('construction', 'eq. (12), p.3', 'λ_k = a₀ + 2a₈ cos(θ_F + 2kπ/3), claimed to parametrise any real triple with a₀ > 0, a₈ > 0',
  'EXACT_MATCH', reyes=['LCF:57', 'LCF:70'],
  relation='Same formula as the LCF sampled profile a + b cos(δ + 2πj/3) (eq. (60)) under a = a₀, b = 2a₈, δ = θ_F, k ≡ j (mod 3). Both papers assert completeness: LCF via the democratic-axis decomposition and polar angle (eqs. (70)–(77)). The completeness is proved here with a₀ ∈ ℝ and a₈ ≥ 0. External defect: completeness with strict positivity is false, refuted by (1,1,1) for a₈ > 0 and (−1,−1,−1) for a₀ > 0.',
  assumptions=['index k = 3 identified with j = 0'],
  lean={'reyes': 'WCT.Registry.sampledProfile', 'bridge': [B + 'flavonEigen_is_sampled_profile', B + 'flavon_parametrization_complete'],
        'obstruction': [B + 'strict_a8_fails_degenerate', B + 'positive_a0_fails_negative_sum']})
a('identity', 'p.3–4, after eq. (12)', 'Normalisation Σλ_k² = 1 ⇔ 3a₀² + 6a₈² = 1',
  'EQUIVALENT_MATCH', reyes=['LCF:70'],
  relation='Σλ_k² = 3a₀² + 6a₈² = (√3 a₀)² + (√6 a₈)². This is the LCF norm split |y|² = a² + b² with a = √3 a₀, b = √6 a₈.',
  lean={'bridge': B + 'flavonEigen_norm'})
a('result', 'eq. (13), p.4', 'Equipartition ⇔ Tr⟨Φ⟩² = (2/3)(Tr⟨Φ⟩)² ⇔ Σλ² = (2/3)(Σλ)² ⇔ a₀ = √2 a₈',
  'EQUIVALENT_MATCH', reyes=['LCF:70', 'KO:29', 'KO:2'],
  relation='In LCF coordinates (a = √3a₀, b = √6a₈) the sum rule is a² = b², i.e. the LCF condition θ = π/4 ⇔ a = b (eqs. (72)–(73)). KO reaches this condition at s = 1/2 (θ = 45°, K² = 1/2). On nonnegative amplitudes a = b ⇔ a₀ = √2 a₈. Proved in both directions.',
  assumptions=['a₀, a₈ ≥ 0 for the last equivalence'],
  lean={'external': [X + 'equipartition_iff_sum_rule', X + 'equipartition_iff_cos_sq_half'], 'reyes': ['ReleaseProofs.R14.koide_geometric_invariant', 'ReleaseProofs.R14.spin_harmonic_invariant'],
        'bridge': [B + 'sum_rule_iff_lcf_a_eq_b', B + 'lcf_a_eq_b_iff_a0_eq']})
a('construction', 'eq. (14), p.4', 'Breaking chain U(3)_F × SU(2)_L × U(1)_Y → U(1)³_F × SU(2)_L × U(1)_Y → U(1)³_F × U(1)_em', 'NO_MATCH',
  search=search(r'U\(1\)\s*em|U\(1\)_\{?em', considered=[], note='No flavour-breaking chain in the corpus.'))
a('equation', 'eqs. (15)–(16), p.4', 'Tree-level masses m_k = (v/√2)(c_F v_F²/(2Λ_F²)) λ_k², i.e. m_k ∝ λ_k²',
  'EQUIVALENT_MATCH', reyes=['LCF:57'],
  relation='LCF eqs. (57)–(59): m_j = μ σ_j with σ_j = (a + b cos ϕ_j)². Together with eq. (12), the external masses C λ_k² are the LCF masses under μ = C, a = a₀, b = 2a₈, δ = θ_F.',
  lean={'reyes': 'WCT.Registry.sampledProfile', 'bridge': B + 'flavon_masses_are_lcf_masses'})
a('equation', 'eq. (17), p.4', 'M = (v/√2) Y_eff, Y_eff = (c_F/Λ_F²)⟨Φ⟩²', 'NO_MATCH',
  search=search(r'Y_\{?eff|effective Yukawa', considered=[], note='No effective Yukawa matrix in the corpus.'))
a('result', 'eq. (18), p.4', 'm_k ∝ λ_k² and Σλ² = (2/3)(Σλ)² ⇒ Q = 2/3 (tree level)',
  'EQUIVALENT_MATCH', reyes=['KO:29', 'LCF:62'],
  relation='For C > 0 and λ_k ≥ 0, Q(Cλ²) = koideFromRoots(λ) (R14), so Q = 2/3 ⇔ the R14 condition ⇔ the sum rule. This is the KO/LCF statement that θ = π/4 gives Q = 2/3 (KO eq. (29) at s = 1/2, LCF Theorem 9.4). The sign condition λ_k ≥ 0 is necessary (external counterexample).',
  assumptions=['C > 0', 'λ_k ≥ 0', 'Σλ ≠ 0'],
  lean={'external': [X + 'sum_rule_gives_koide', X + 'sign_condition_needed'], 'reyes': 'ReleaseProofs.R14.koideFromRoots',
        'bridge': [B + 'flavon_koide_is_r14', 'Bridges.KoideTriangle.cone_iff_r14_ratio']})
a('result', 'p.4, "Mass scale hierarchy"', 'Overall suppression (v_F/Λ_F)² ≪ 1 separates electroweak and lepton scales', 'NO_MATCH',
  search=search(r'suppress', r'Λ_?F|v_?F', considered=[], note='No two-scale suppression argument in the corpus.'))
a('result', 'eq. (19), p.5', 'a₀ = 1/√6, a₈ = 1/√12; m_k = (v/√2) ε_F² (1 + √2 cos(θ_F + 2kπ/3))², ε_F = √(c_F) v_F/(√12 Λ_F); spectrum fixed by two parameters (ε_F, θ_F)',
  'EXACT_MATCH', reyes=['LCF:78'],
  relation='Identical to the LCF two-parameter Koide-saturated family m_j = μ(1 + √2 cos(δ + 2πj/3))² (eqs. (78)/(83)) under μ = (v/√2)ε_F² (= C/6) and δ = θ_F. Both papers state that the family has exactly two free parameters (scale and phase). Derived in Lean from a₀ = √2a₈ and 3a₀² + 6a₈² = 1.',
  assumptions=['a₀ = √2 a₈', '3a₀² + 6a₈² = 1'],
  lean={'reyes': 'WCT.Registry.koideCircleMass', 'bridge': B + 'flavon_spectrum_is_koide_circle'})
a('result', 'p.5', 'Fitted θ_F ≈ 0.22222 rad ≈ 2/9 from m_μ/m_e and m_τ/m_e; φ_e ≈ 132.73°, φ_μ ≈ −107.27°, φ_τ ≈ 12.73°; null mass at φ = ±135°; ε_F ≈ 0.0425', 'NO_MATCH',
  search=search(r'0\.2222|2/9', considered=['LCF:78'], note='LCF leaves δ undetermined. Corpus hits for "2/9" are a GoR table row and S004/scale-audit numerals, not a flavour phase.'))
a('result', 'p.5, "Koide relation for pole masses"', 'Tree-level vs pole masses; MS-bar running Q(M_Z) ≈ 0.6679 ≠ 2/3 (radiative sensitivity)', 'NO_MATCH',
  search=search(r'pole mass|running mass|M_Z', considered=['KO:29'], note='KO compares Q with experiment but does not discuss scheme dependence.'))
write({'pid': P, 'doi': '10.48550/arXiv.2608.19277', 'requested_case': '#23',
       'title': 'Rousselle, Effective flavor interaction for the charged-lepton mass hierarchy and the Koide relation',
       'versions_read': ['v1', 'v2', 'v3 (record follows v3, 26 Oct 2026)'],
       'extraction_complete': True,
       'extraction_note': 'v3 has no supplement. Excluded as non-mathematical: Table 2 (electroweak/flavour analogy), Albert-algebra remark (cited, not derived), quark/neutrino outlook. Permutation invariance merged into I02; null-mass angle and the 2/9 remark merged into I23.',
       'attribution': {'cites_reyes': False, 'note': 'Recorded in Papers/AdoptionBatch1-Corrected.md. The 45° and singlet–octet forms predate both works (Foot 1994; Koide 1990, the paper\'s ref. [4]). Priority does not affect classification.'}}, I)
