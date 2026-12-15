import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'arXiv:2607.29623'
B = 'Bridges.Correspondence.HelicalRibbon.'
T = 'Bridges.Correspondence.TorsionWaveguide.'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
a('equation', '§3, eq. (1)', 'Frenet–Serret equations t_s = κn, n_s = −κt + τb, b_s = −τn; κ = |t_s|, τ = t·(t_s × t_ss)/κ²', 'EXACT_MATCH', reyes=['SOL:FS'],
  relation='Same system as SOL App. B eqs. (4)–(7). The matrix form is proved equivalent to WCT.Registry.frenetSerret in the TorsionWaveguide bridge (frenet_matrix_iff); the system is identical here.',
  lean={'reyes': 'WCT.Registry.frenetSerret', 'bridge': T + 'frenet_matrix_iff'}, generic_overlap='Textbook differential geometry (Frenet 1847, Serret 1851).', distinctiveness='established')
a('construction', '§3, text before and after eq. (2)', 'Circular helix of radius R₀ and pitch P₀: κ₀ = 4π²R₀/(4π²R₀² + P₀²), τ₀ = 2πP₀/(4π²R₀² + P₀²); R(s) = (1/α²)[κ₀cos αs, κ₀sin αs, τ₀αs], α² = κ₀² + τ₀²', 'EXACT_MATCH', reyes=['SOL:helix'],
  relation='Proved: with b = P₀/2π, κ₀ and τ₀ are the SOL helix values r/(r²+b²), b/(r²+b²) (base_helix_is_sol), and α² = κ₀² + τ₀² = 1/(r² + b²) (sol_alpha_sq).',
  lean={'external': [B + 'baseCurv', B + 'baseTors'], 'reyes': ['WCT.Registry.helixKappa', 'WCT.Registry.helixTau'], 'bridge': [B + 'base_helix_is_sol', B + 'sol_alpha_sq']},
  generic_overlap='Textbook helix curvature and torsion.', distinctiveness='established')
a('construction', '§3, eqs. (3)–(4)', 'Ribbon width vector d = n cos ζ₀ + b sin ζ₀; ribbon surface X(s, ξ, ζ₀) = R(s) + ξd, s ∈ [0, L], ξ ∈ [−d, d]; ζ₀ = π normal ribbon, ζ₀ = π/2 binormal ribbon', 'NO_MATCH',
  search=search(r'ribbon', considered=['SOL:E.Tw'], note='SOL App. E uses a framed ribbon only for Călugăreanu–White–Fuller linking (Tw + Wr); no ribbon surface with fundamental forms.'), distinctiveness='established')
a('result', '§4, eqs. (5)–(7)', 'E = (1 − κ₀cos ζ₀ ξ)² + τ₀²ξ², F = 0, G = 1; e = −κ₀sin ζ₀√E, f = τ₀/√E, g = 0; K = −τ₀²/E², M = −κ₀sin ζ₀/(2√E); the normal ribbon (ζ₀ = π) is minimal', 'NO_MATCH',
  search=search(r'Gaussian curvature', r'mean curvature', considered=['RE:GammaS'], note='RE:GammaS uses the Gaussian and geodesic curvature of a surface patch for spin holonomy (Gauss–Bonnet), not ribbon fundamental forms.'),
  lean={'external': [B + 'metricE', B + 'ribbon_curvatures', B + 'ribbon_M_sq_sub_K_nonneg']},
  rationale='E, F, G, e, f, g verified symbolically (sympy, explicit helix and Frenet frame, including signs at a sample point); K and M then follow (ribbon_curvatures).', distinctiveness='established')
a('result', '§4, eq. (8)', 'Principal curvatures k₁,₂ = M ± √(M² − K), roots of k² − 2Mk + K = 0; reality needs M² − K ≥ 0', 'NO_MATCH',
  search=search(r'principal curvature', considered=[], note='Not in the corpus.'), lean={'external': B + 'principal_roots'}, distinctiveness='established')
a('equation', '§5, Canham and Helfrich models; eqs. (9)–(10)', 'E_C = ½D_B∫(k₁² + k₂²), E_H = ½D_B∫(k₁ + k₂ − c₀)²; anisotropic E_Y = ½∫(D₁k₁² + D₂k₂²) = ½∫[(D₁+D₂)(2M² − K) + |D₁ − D₂|·2M√(M² − K)]', 'NO_MATCH',
  search=search(r'Canham', r'Helfrich', r'bending (energy|rigidity)', considered=[], note='No bending energy in the corpus texts. A Reyes thin-shell Koide revision (P06, 2026-09-10, cited in geometry_of_resonance docs) uses a torus Willmore functional; its text is not in the corpus.'),
  lean={'external': [B + 'anisotropic_canham', B + 'eq10_abs_counterexample']},
  rationale='Proved: with k₁ = M + √(M² − K) the identity holds with (D₁ − D₂), not |D₁ − D₂|; the printed absolute value is wrong when (D₁ − D₂)M < 0 (counterexample D₁ = 1, D₂ = 2, M = 1, K = 0 gives 2 versus 4). The paper later sets D₁ ≈ D₂, so the main results are unaffected.', distinctiveness='established')
a('result', '§5, eqs. (11)–(15)', 'For D₁ ≈ D₂: E_elastic = D₁∫(2M² − K)dS; for the ribbon LdD₁∫dξ̄ U_elastic with 2M² − K = κ₀²sin²ζ₀/(2E) + τ₀²/E²; U_elastic = LdD₁[κ₀²sin²ζ₀/(2E^{1/2}) + τ₀²/E^{3/2}] > 0 with a single maximum at ξ̄_max = κ₀cos ζ₀/(d(κ₀²cos²ζ₀ + τ₀²))', 'NO_MATCH',
  search=search(r'elastic potential', considered=[], note='Not in the corpus.'),
  lean={'external': [B + 'two_M_sq_sub_K', B + 'elasticU', B + 'metricE_complete_square', B + 'elasticU_antitone']}, distinctiveness='established')
a('equation', '§6, da Costa equation and eq. (16)', 'Schrödinger equation on a surface with orthogonal coordinates, −(ħ²/2m)(1/h₁h₂)[∂_s(h₂/h₁ ∂_sχ) + ∂_ξ(h₁/h₂ ∂_ξχ)] − (ħ²/2m)(M² − K)χ = Eχ; for the ribbon h₁ = √E, h₂ = 1', 'NO_MATCH',
  search=search(r'da Costa', r'geometric potential', considered=['SOL:D3', 'RE:I.1'], note='No da Costa confinement potential in the corpus; SOL:D3 is a frame holonomy, RE:I.1 a ring winding energy.'),
  generic_overlap='da Costa (1981); Jensen–Koppe (1971).', distinctiveness='established')
a('result', '§6, eqs. (17)–(18)', 'χ = Φ/E^{1/4}, Φ = u(s)w(ξ); −(ħ²/2m)u\'\' = E₀u; −(ħ²/2m)w\'\' + [V_eff + E₀/E]w = Ew with V_eff = −(ħ²/2m)[3E_ξ²/(16E²) − E_ξξ/(4E) + (M² − K)]', 'NO_MATCH',
  search=search(r'Lam[eé] coefficient', considered=[], note='Not in the corpus.'),
  rationale='Verified symbolically: (1/√E)∂_ξ(√E∂_ξ(E^{−1/4}Φ)) = E^{−1/4}[Φ\'\' + (3E_ξ²/(16E²) − E_ξξ/(4E))Φ], which gives the printed V_eff.', distinctiveness='established')
a('result', '§6, eq. (19)', 'u(0) = u(L) = 0 with L(q) = 2πq/√(κ₀² + τ₀²) (q full turns) gives k_{n,q} = nπ/L(q) = (n/2q)√(κ₀² + τ₀²), E₀ = ħ²k²/2m', 'EXACT_MATCH', reyes=['SOL:helix'],
  relation='Proved: L(q) is q times the SOL turn length 2π√(r² + b²) (ribbon_length_is_sol_turns, using SOL √(κ²+τ²) = 2π/L_turn).',
  lean={'external': B + 'wavenumber', 'reyes': 'WCT.Registry.helixTurnLength', 'bridge': B + 'ribbon_length_is_sol_turns'},
  generic_overlap='Arc length of one helix turn (textbook).', distinctiveness='established')
a('result', '§6, eqs. (20)–(26)', 'Quantum geometric potential U_Q = −(ħ²/2m)[3E_ξ²/(16E²) − E_ξξ/(4E) + κ₀²sin²ζ₀/(4E) + τ₀²/E² − k²/E] (21), reduced to −(ħ²/8m)[(κ₀²+τ₀²)(1 − n²/q²)/E + τ₀²/E²] (23); dimensionless form (24)–(25); single negative minimum at ξ̄_min = ξ̄_max (26)', 'NO_MATCH',
  search=search(r'quantum geometric', considered=[], note='Not in the corpus.'),
  lean={'external': [B + 'eq23_from_eq21', B + 'quantumU', B + 'quantumU_monotone', B + 'common_extremum']},
  rationale='Proved: (21) reduces to (23) exactly (the "very lengthy calculation"); the coincidence of the elastic maximum and the quantum minimum holds because both potentials are monotone in E, which is minimised at ξ* (common_extremum, for n ≤ q).', distinctiveness='established')
a('result', '§7, eqs. (27)–(32)', 'Total potential U_total = U_Q + U_elastic (29); U_total = D₁Ld(κ₀²+τ₀²)U(ξ) with U(ξ) given by (31) and R_H = ħ²/(8mLdD₁) (32), dimensionless', 'NO_MATCH',
  search=search(r'R_H|R H', considered=[], note='Not in the corpus.'), lean={'external': B + 'total_potential_normalisation'}, distinctiveness='established')
a('result', '§8, Figs. 1–3', 'With κ₀ = τ₀ = 1, n = 1, q = 5: for R_H < 0.3 the binormal ribbon has the lowest positive maximum, reversed at R_H ≈ 0.3; no localized states; from R_H = 0.5 all conformations have a single negative minimum, deepest for the normal ribbon; the electron localizes toward the inner edge (Hall-like effect without a magnetic field)', 'NO_MATCH',
  search=search(r'Hall', considered=[], note='Corpus Hall mentions are the ordinary or quantum Hall effect, not curvature-induced localization.'), distinctiveness='established')
a('remark', '§9, Discussion', 'D₁ ≈ D₂ for graphene, Sn, Ge, Si, BN (graphene 1.49/1.50 eV); ħ²/8mLd ≈ 0.01 eV for nanometre L, d, so R_H ≈ 0.01 for D₁ ≈ 1 eV and R_H ≈ 0.5 for graphene oxide (D₁ ≈ k_BT); consistency with the dynamical stability of binormal strips', 'NO_MATCH',
  search=search(r'graphene oxide', considered=[], note='Not in the corpus.'), distinctiveness='established')
write({'pid': P, 'doi': '10.48550/arXiv.2607.29623', 'requested_case': '#30 (inventory physics rank 30; POST-DATE CONVERGENCE; related claim WCT-CORE-001)', 'track': 'WCT',
       'title': 'Balakrishnan, Dandoloff, Saxena, Quantum geometric potential induced conformational transitions in elastic helical nanoribbons',
       'versions_read': ['arXiv v1 (2026-07-31), full text'],
       'extraction_complete': True,
       'extraction_note': 'Complete v1 enumerated at statement level: 14 items; numbered equations (1)–(32) are each assigned to one item.',
       'attribution': {'distinctiveness': 'All overlaps (Frenet–Serret, helix curvature/torsion, turn length) are textbook differential geometry. The paper\'s substance (ribbon fundamental forms, da Costa potential, Canham–Helfrich elasticity) has no Reyes counterpart.',
                       'precedence': 'SOL (original release 2025-10-27; repository history from 2025-05-05) precedes v1 (2026-07-31). Precedence is not evidence of transmission.',
                       'antecedents': 'Cited: da Costa, Canham, Helfrich, Yang, the authors\' own PRB 112, 165419 (2025) on normal and binormal ribbons, ab initio bending rigidities.',
                       'citation': 'No citation of Reyes, WCT or SOL (full text and references checked).',
                       'transmission': 'None found.',
                       'status': 'POST-DATE CONVERGENCE label retained as inventory label; matches are established mathematics; attribution unresolved'}}, I)
