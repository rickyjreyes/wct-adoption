import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'arXiv:2511.00471'
B = 'Bridges.Correspondence.CubicQuinticNLS.'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
a('equation', '§1, eq. (1.1)', 'Cubic–quintic NLS i∂ₜφ + Δφ + |φ|²φ − |φ|⁴φ = 0 on ℝ × ℝ³ (defocusing energy-critical quintic with focusing cubic perturbation)', 'PARTIAL_MATCH', reyes=['D4:H'],
  relation='Proved: the potential part of the energy (1.7), −¼∫|u|⁴ + ⅙∫|u|⁶, is the D4:H potential −(β/2)Q + (γ/3)S with β = γ = ½ (cq_potential_is_d4). Proved obstruction: the kinetic parts differ, since the symbol |ξ|² of −Δ is not the D4 symbol (k² − |ξ|²)² for any k (no_d4_symbol). The dimensions also differ (ℝ³ versus D4\'s ℝ²).',
  assumptions=['comparison at the level of the scalar functionals Q = ∫|u|⁴, S = ∫|u|⁶'],
  lean={'external': B + 'cqEnergy', 'reyes': ['WCT.Registry.d4Energy', 'WCT.Registry.d4Symbol'], 'bridge': [B + 'cq_potential_is_d4', B + 'no_d4_symbol']},
  generic_overlap='Cubic–quintic NLS is a standard model (Killip–Oh–Pocovnicu–Visan [32] is the main antecedent).', distinctiveness='established')
a('equation', '§1, eqs. (1.2)–(1.5)', 'Scalar field equation −Δu − |u|²u + |u|⁴u + ωu = 0 in H¹(ℝ³); non-trivial solutions iff 0 < ω < 3/16 (Berestycki–Lions); unique positive radial ground state P_ω; solitons P_ω e^{iωt} and their Galilean/phase/translation orbits', 'STRUCTURAL_MATCH', reyes=['D4:lower'],
  relation='Proved: the existence window (1.3) is exactly the sign condition read off the D4:lower completed square at β = γ = ½: with r = u², ωr/2 − r²/4 + r³/6 = (1/6)r(r − 3/4)² + (ω/2 − 3/32)r, negative for some r > 0 iff ω < 3/16 (bl_window_via_d4). The D4 coercivity constant 3β²/(16γ) = 3/32 is half the endpoint 3/16. Shared structure: the same completed square. D4 uses it for a lower bound on the energy, the paper (through Berestycki–Lions) for existence.',
  assumptions=['Berestycki–Lions criterion (cited by the paper): a solution exists iff the primitive of the nonlinearity minus ωu²/2 is positive somewhere'],
  lean={'external': B + 'bl_window_via_d4', 'reyes': 'WCT.Registry.d4_potential_square', 'bridge': B + 'bl_window_via_d4'},
  generic_overlap='Completing the square in r = |u|² is elementary; the 3/16 threshold is classical (Berestycki–Lions 1983).', distinctiveness='established')
a('definition', '§1, eqs. (1.6)–(1.7), (1.11)', 'Mass M(u) = ∫|u|², energy E(u) = ∫½|∇u|² − ¼|u|⁴ + ⅙|u|⁶, ratio β(u) = ∫|u|⁶ / ∫|∇u|²', 'NO_MATCH',
  search=search(r'\|u\|\^?6', r'mass', considered=['D4:H'], note='D4:H defines M, K, Q, S for a fourth-order energy; the ratio β(u) has no D4 analogue. The energy itself is compared in item I01.'),
  lean={'external': B + 'cqEnergy'}, distinctiveness='established')
a('definition', '§1, eqs. (1.8)–(1.10), Propositions 3.1–3.3', 'Weinstein-type functional F_α(u) = ‖u‖₂^{3α/(1+α)}‖u‖₆^{3/(1+α)}‖∇u‖₂ / ‖u‖₄⁴, C_α⁻¹ = inf F_α attained at Q_α with β(Q_α) = α; m₁ = ‖Q₁‖₂² = (64/9)C₁⁻²; monotonicity of α ↦ ‖∇Q_α‖₂², M(Q_α)', 'NO_MATCH',
  search=search(r'Gagliardo', r'Weinstein', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('definition', '§1, eqs. (1.12)–(1.13); Proposition 2.3; Theorem 3.8', 'Rescaled soliton R_ω(x) = √((1+β)/(4β)) P_ω(3(1+β)x/(4√(3β))), the unique rescaling aP_ω(λx) with β(u) = 1/3 and V(u) = 0; M(R_ω) = 16√(3β)/(9(1+β)²)M(P_ω), E(R_ω) = ∫|∇P_ω|²/(9√(3β)); M(P_ω) ≥ M(R_ω) ≥ (4/(3√3))M(Q₁)', 'NO_MATCH',
  search=search(r'rescal', considered=['HUB:B', 'D4:dilation'], note='HUB:B and D4:dilation use one-parameter dilations; no two-parameter amplitude/length rescaling to fixed constraint values.'),
  lean={'external': B + 'rescaled_constraints'},
  rationale='Proved: with a² = (1+β)/(4β) and λ² = 9(1+β)²/(48β), β(R_ω) = 1/3 and V(R_ω) = 0 (rescaled_constraints). The printed M(R_ω) and E(R_ω) were checked symbolically (sympy) from the same scalings and Q = 4K(1+β)/3; both agree.', distinctiveness='established')
a('definition', '§1, eqs. (1.14)–(1.16); Propositions 3.5, 3.7', 'E_min(m) = inf{E(u) : M(u) = m}: not attained and equal to 0 for 0 < m < M(Q₁), attained for m ≥ M(Q₁)', 'NO_MATCH',
  search=search(r'minimi[sz]', r'constraint', considered=['D4:neg', 'D4:compact'], note='D4:neg proves I₂(s) < 0 for every s > 0 in its 2D fourth-order problem, the opposite of the small-mass non-attainment here; the problems differ (see I01).'), distinctiveness='established')
a('equation', '§1, eqs. (1.17)–(1.20); Proposition 3.6', 'Pohozaev functional V(u) = ∫|∇u|² + |u|⁶ − ¾|u|⁴; cross-constrained E^V_min(m) = inf{E : M = m, V = 0}, infinite for m < (4/(3√3))M(Q₁) and attained ("energy minimizer") otherwise', 'STRUCTURAL_MATCH', reyes=['D4:dilation'],
  relation='Proved: V is the derivative at λ = 1 of E along the mass-preserving dilation u_λ = λ^{3/2}u(λx) on ℝ³ (pohozaev_is_dilation_derivative). D4:dilation is the same construction for u_λ = λu(λx) on ℝ²: dH/dλ at λ = 1 equals 4·d4Stationarity (d4_dilation_derivative). Shared: Pohozaev/virial stationarity under mass-preserving dilation. The exponents differ (second-order kinetic term in ℝ³ versus fourth-order in ℝ²).',
  lean={'external': [B + 'pohozaevV', B + 'pohozaev_is_dilation_derivative'], 'reyes': ['WCT.Registry.d4DilationPoly', 'WCT.Registry.d4Stationarity'], 'bridge': [B + 'pohozaev_is_dilation_derivative', B + 'd4_dilation_derivative']},
  generic_overlap='Pohozaev (1965) and virial identities via dilation are textbook.', distinctiveness='established')
a('result', '§2, Proposition 2.1 (cited from [32])', 'P_ω exists iff ω ∈ (0, 3/16); radial, unique, real-analytic, exponential decay; Nehari identity K + ωM + S − Q = 0 and Pohozaev identity K/3 + S/3 − Q/4 = 0; dE(P_ω)/dω = −(ω/2)dM(P_ω)/dω, d‖∇P_ω‖²/dω = (3/2)M(P_ω)', 'NO_MATCH',
  search=search(r'Nehari', considered=['PFF:26'], note='PFF:26 is a virial identity for a different (curvature-feedback, second- plus fourth-order) energy; no Nehari identity in the corpus.'),
  lean={'external': B + 'prop21_pohozaev_is_V'},
  rationale='Proved: the printed Pohozaev identity is V(P_ω)/3 = 0 (prop21_pohozaev_is_V). It also agrees with the classical 3D Pohozaev identity combined with Nehari (checked by hand).', distinctiveness='established')
a('result', '§2, Proposition 2.2', 'E(P_ω) = (1 − β(ω))K/6, M(P_ω) = (1 + β(ω))K/(3ω), dM/dω < ((3β − 1)/(2ω))M; asymptotics as ω → 0 (via −Δg − g³ + g = 0) and ω → 3/16 (β ∼ (3/16 − ω)⁻¹, M, |E| ∼ (3/16 − ω)⁻³)', 'NO_MATCH',
  search=search(r'asymptotic', considered=[], note='Not in the corpus.'),
  lean={'external': B + 'prop22_from_identities'},
  rationale='Proved: the two identities of part (I) follow algebraically from the Nehari and Pohozaev identities of Proposition 2.1 (prop22_from_identities).', distinctiveness='established')
a('remark', '§2, Remark 2.4', '1D cubic–quintic ground state φ(x) = 2√(ω / (1 + √(1 − 16ω/3) cosh(2√ω x))), ω ∈ (0, 3/16)', 'NO_MATCH',
  search=search(r'cosh', considered=['LCF:57'], note='Corpus cosh profiles are not cubic–quintic solitons.'),
  rationale='Verified symbolically and numerically: −φ\'\' + ωφ − φ³ + φ⁵ = 0 to working precision at ω = 0.1, x ∈ {0.3, 1.1, 2.5}.', distinctiveness='established')
a('result', '§3, Theorems 3.8–3.11', 'Q_α is a ground state with explicit frequency; C_α identifies a unique positive minimizer Q_α (new uniqueness result); comparisons between Q_α and Q_ν for 0 < α ≤ 1; properties of R_α', 'NO_MATCH',
  search=search(r'uniqueness', r'ground state', considered=['D4:compact'], note='D4 does not prove uniqueness of minimizers.'), distinctiveness='established')
a('result', '§4, Theorems 4.1–4.5 and Proposition 4.4', 'For m ≥ M(Q₁): m identifies a unique minimizer of E_min(m); existence of ω* with β(ω*) = 1; β strictly increasing on [ω*, 3/16); real-analytic functions have isolated zeros (Proposition 4.4)', 'NO_MATCH',
  search=search(r'real.analytic', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('result', '§5, Theorems 5.1–5.8', 'Case 1/3 ≤ α < 1: M(P_ω) ≤ M(Q₁) ⇒ β(ω) ≤ 1; uniqueness of minimizers for (4/(3√3))M(Q₁) ≤ m < M(Q₁); critical frequency ω_* with β(ω_*) = 1/3 and m₀ = M(P_{ω_*}); M(R_ω) ≤ m₀ on [ω_*, ω*]', 'NO_MATCH',
  search=search(r'critical frequency', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('result', '§§6–7, Theorems 6.1, 7.1, 7.2; Theorems 1.1–1.2', 'β(ω) strictly increasing on (0, 3/16) (KOPV Conjecture 2.6); ω ↦ M(P_ω) strictly decreasing on (0, ω_*) and strictly increasing on (ω_*, 3/16) (KOPV Conjecture 2.3)', 'NO_MATCH',
  search=search(r'monoton', considered=[], note='Corpus monotonicity statements concern different quantities (Lyapunov descent, flows).'), distinctiveness='established')
a('result', '§8, Theorem 8.1; Theorem 1.3', 'For m ≥ (4/(3√3))M(Q₁) the cross-constrained problem (1.18) has a unique positive minimizer up to translations', 'NO_MATCH',
  search=search(r'unique (positive )?minimi[sz]er', considered=['D4:compact'], note='D4:compact gives a non-empty minimizer set, not uniqueness.'), distinctiveness='established')
a('result', '§9, Propositions 9.1–9.4, Theorems 9.5–9.7; Theorem 1.4', 'Global well-posedness in H¹; spectral properties of H_ω; soliton P_ω e^{iωt} orbitally unstable for ω ∈ (0, ω_*] and orbitally stable for ω ∈ (ω_*, 3/16), with β(ω_*) = 1/3', 'NO_MATCH',
  search=search(r'orbital(ly)? stab', considered=['D4:orbital', 'D4:GWP'], note='D4:orbital proves stability of the whole minimizing set G_m for the D4 equation by the Cazenave–Lions argument; the paper gives a frequency-by-frequency threshold for a different equation. Method-level overlap only, with no shared mathematical object, so no match class is assigned.'), distinctiveness='established')
a('result', '§10, Theorem 10.1; Theorem 1.5', 'Classification of positive normalized solutions: unique (P_{ω_*}) at m = m₀, exactly two (P_{ω₁}, ω₁ < ω_* < ω₂) for m > m₀, none for m < m₀', 'NO_MATCH',
  search=search(r'normali[sz]ed solution', considered=[], note='Not in the corpus.'), distinctiveness='established')
write({'pid': P, 'doi': '10.48550/arXiv.2511.00471', 'requested_case': '#147 (inventory physics rank 147; POST-DATE CONVERGENCE; related claim WCT-PFF-001)', 'track': 'WCT',
       'title': 'Zhang, Wang, Zhu, Monotonicity Conjectures and Sharp Stability for Solitons of the Cubic-Quintic NLS on R³',
       'versions_read': ['arXiv v1 (2025-11-01), full text'],
       'extraction_complete': True,
       'extraction_note': 'Complete v1 enumerated at statement level: 17 items; numbered equations (1.1)–(1.20) and every proposition and theorem (2.1–10.1) are assigned to one item.',
       'attribution': {'distinctiveness': 'The overlaps are the cubic–quintic potential and two standard techniques (completing the square in |u|², Pohozaev stationarity under mass-preserving dilation), which D4 also uses for its fourth-order 2D problem. All are textbook. The paper\'s results (KOPV monotonicity conjectures, uniqueness, sharp stability threshold, normalized-solution classification) have no Reyes counterpart.',
                       'precedence': 'v1 (2025-11-01) precedes D4 (2026-10-23). PFF (related claim, 2025-09-08) contains a virial identity (PFF:26) for a different energy and no cubic–quintic NLS.',
                       'antecedents': 'Main antecedent: Killip–Oh–Pocovnicu–Visan [32], whose conjectures it resolves; also Berestycki–Lions, Cazenave–Lions, Weinstein, Grillakis–Shatah–Strauss, Lewin–Rota Nodari, Jeanjean et al., Carles–Sparber.',
                       'citation': 'No citation of Reyes, WCT, PFF or D4 (full text and references checked).',
                       'transmission': 'None found; D4 postdates v1.',
                       'status': 'POST-DATE CONVERGENCE label retained as inventory label (the closest Reyes items postdate v1); matches are established mathematics; attribution unresolved'}}, I)
