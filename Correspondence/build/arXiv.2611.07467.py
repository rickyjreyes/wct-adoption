import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'arXiv:2611.07467'
X = 'External.Solitons.EvenOrderDispersion.'
B = 'Bridges.Correspondence.QuarticScaling.'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
a('equation', '§2, eqs. (1) and (4)', 'Parametrically driven damped NLS with pure even-order dispersion: iψ_t − iVψ_τ − (−1)^{m/2}∂_τ^m ψ − |ψ|²ψ + ψ = hψ* − iγψ, m = 2, 4, 6, 8, 10', 'STRUCTURAL_MATCH', reyes=['PFF:14', 'HUB:B'],
  relation='Both sides use a dispersion symbol of even order with a quartic term. PFF eq. (14) is a real dissipative Swift–Hohenberg reduction with symbol μ − (k² − k⋆²)², which needs a k² term (a > 0) to select a finite wavenumber. The external model is a complex, parametrically driven, conservative-plus-loss NLS with a pure k^m term and no finite-k selection (pure_quartic_no_finite_k, finite_k_needs_a). Their shared content is the dilation power count d − m (quartic_scaling_bridge).',
  lean={'external': X + 'cw_modulus', 'bridge': [B + 'quartic_scaling_bridge', B + 'exponent_coincidence'], 'obstruction': [B + 'pure_quartic_no_finite_k', B + 'finite_k_needs_a']}, distinctiveness='established')
a('result', '§3.1, eq. (15)', 'Uniform (CW) states exist iff h² ≥ γ²; A±² = 1 ∓ √(h² − γ²)', 'NO_MATCH',
  lean={'external': [X + 'cw_modulus', X + 'cw_amplitudes_iff']},
  search=search(r'parametric', r'drive', considered=['PFF:14'], note='The corpus has no parametrically driven (ψ*) term.'), distinctiveness='established')
a('result', '§3.1, eqs. (17)–(18)', 'CW perturbation growth δ = −γ + iVk ± i√Z with Z(k); ψ+ (A²<1) always unstable, ψ− (A²>1) stable, for every even m', 'NO_MATCH',
  lean={'external': [X + 'growth_pos_iff', X + 'cw_unstable_iff', X + 'cw_unstable_iff_even', X + 'plus_unstable_minus_stable']},
  search=search(r'modulational', considered=['PFF:14'], note='No CW modulational analysis of a parametric NLS in the corpus. Lean shows the verdict does not depend on m.'), distinctiveness='established')
a('equation', '§3.1, eqs. (19) and (23)', 'Tail characteristic polynomial; at V = 0 it factorises as [λ^m − 2(−1)^{m/2+1}(1+√(h²−γ²))][λ^m − 2(−1)^{m/2+1}√(h²−γ²)] = 0', 'NO_MATCH',
  lean={'external': [X + 'cos_two_theta_minus', X + 'eq19_constant_on_minus', X + 'eq23_factorisation']},
  search=search(r'characteristic', r'tail', considered=['PFF:26'], note='Eq. (23) is derived in Lean from eq. (19); the corpus has no tail-eigenvalue analysis.'), distinctiveness='established')
a('result', '§3.1, eq. (24) and Fig. 1', 'For m = 4 the tails are oscillatory (complex λ); for m = 2 they are monotone', 'NO_MATCH',
  lean={'external': [X + 'm4_no_real_tail', X + 'm2_real_tail']},
  search=search(r'oscillatory', r'tail', considered=['PFF:26'], note='Not in the corpus.'), distinctiveness='established')
a('result', '§3.1, eqs. (20)–(21)', 'Exact m = 2 dissipative dark soliton ψ = A₋ tanh(√… τ) e^{iΘ₋}', 'NO_MATCH',
  lean={'external': [X + 'eq20_residual_zero', X + 'eq21_phase', X + 'eq21_amplitude']},
  search=search(r'dark soliton', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('definition', '§3.1, eq. (22)', 'Complementary power N = ∫(|ψ_CW|² − |ψ|²)dτ', 'NO_MATCH',
  search=search(r'complementary power', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('result', '§3.1, normalisation T₀ = [|β_m|/(m!|Δ|)]^{1/m}', 'Dimensional scale of an order-m dispersion; under dilation, order-m energy scales as τ^{1−m}', 'STRUCTURAL_MATCH', reyes=['HUB:B'],
  relation='The Hard Upper Bound §4 dilation count λ^{4−n} at n = 1 and the external order-4 scaling τ^{1−4} are the same exponent (exponent_coincidence). Both are Derrick-type power counting, which is classical.',
  lean={'external': [X + 'scaled_profile', X + 'power_scaling'], 'reyes': B + 'reyes_dilation_quartic_1d', 'bridge': B + 'quartic_scaling_bridge'}, distinctiveness='established')
a('result', '§3.1, Figs. 1–3', 'All DTS solutions are linearly stable for m = 2,…,10 (Fourier-collocation spectra, propagation tests)', 'UNRESOLVED',
  rationale='A numerical stability claim. No analytic statement to formalise.', distinctiveness='established')
a('result', '§3.2, eq. (25)', 'Conservative m = 2 moving dark soliton, existing for 0 < h < 1/3', 'NO_MATCH',
  search=search(r'moving', r'soliton', considered=[], note='Classical (Barashenkov et al.); not in the corpus.'), distinctiveness='established')
a('result', '§3.2, eq. (26), Fig. 4, Table 1', 'MTS families P(V) with critical velocities V_cr1, V_cr2 for m = 4,…,10', 'UNRESOLVED',
  rationale='Numerical families. No analytic statement.', distinctiveness='established')
a('result', '§3.2, Figs. 6–7', 'MTSs are stable; collisions are inelastic (rebound or fusion, with radiation)', 'UNRESOLVED',
  rationale='Numerical simulation results.', distinctiveness='established')
write({'pid': P, 'doi': '10.48550/arXiv.2611.07467', 'requested_case': 'Priority investigation 1 (fourth-order dispersion; pure-quartic solitons)', 'track': 'WCT',
       'title': 'Sun, Wang, Mihalache, Laroze, Malomed, Li, Stable dissipative topological solitons in media with even-order dispersion',
       'versions_read': ['arXiv v1 (2026-11-05) PDF via export.arxiv.org, full text'],
       'extraction_complete': True,
       'extraction_note': 'Every numbered equation and every stated result in §§2–4 is itemised; the numerical claims are UNRESOLVED (not formalisable).',
       'attribution': {'distinctiveness': 'Parametric NLS, pure-high-order dispersion solitons and Derrick scaling are all classical.',
                       'precedence': 'PFF and Hard Upper Bound (2025) precede v1 (2026-11-05); Swift–Hohenberg (1977) and pure-quartic solitons (Blanco-Redondo et al. 2016) precede both.',
                       'antecedents': 'Barashenkov et al. (1991); Blanco-Redondo et al. (2016); Derrick (1964).',
                       'citation': 'No citation of Reyes, WCT or PFF in v1 (full text searched).',
                       'transmission': 'None found.',
                       'status': 'STRUCTURAL (shared power counting); historical CLASSICAL_ANTECEDENT'}}, I)
