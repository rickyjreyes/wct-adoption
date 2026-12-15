import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'arXiv:2611.03459'
X = 'External.Adoption.LightBulletAberration.'
B = 'Bridges.Correspondence.LightBullet.'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
a('equation', 'eq. (1), §II', 'Generalized LLE ∂_tE = Y − (1+iθ)E + iE|E|² + i d₂∂_z²E + d₃∂_z³E + iBΔ⊥E + iSΔ⊥²E (self-focusing, normalized)',
  'PARTIAL_MATCH', reyes=['WCT:E13', 'WCT:M7'],
  relation='Proved: eq. (1) = Y + i d₂∂_z²E + d₃∂_z³E + E13(r = −(1+iθ), a = −iB, b = −iS, β = −i). The shared part is the E13/M7 complex Ginzburg–Landau–Swift–Hohenberg operator with Kerr cubic term. Differences: E13 has real coefficients with a, b > 0 (via E12), while those of (1) are imaginary. The injection Y and the anisotropic longitudinal dispersion (including the third-order d₃∂_z³) have no E13 or M7 counterpart. M7 likewise requires c₂ > 0, so (1) is not an admissible M7 instance.',
  assumptions=['complexified E13 coefficients', 'pointwise values of the derivatives'],
  lean={'external': B + 'lleRhs', 'reyes': 'WCT.Registry.e13Rhs', 'bridge': B + 'lle_is_complex_e13'},
  distinctiveness='established')
a('result', '§II, after eq. (1)', 'Transverse plane wave: phase rate −i(Bk² − Sk⁴)',
  'PARTIAL_MATCH', reyes=['WCT:E12'],
  relation='Proved: the symbol equals −i·λ_E12(k) with r = 0, a = B, b = S. The polynomial is E12\'s. Its role is not: E12 is a real growth rate (band-pass), here the rate is a pure phase. Obstruction proved: no transverse mode of (1) grows, while E12 band modes do.',
  assumptions=['r = 0', 'a = B, b = S'],
  lean={'external': X + 'transverse_symbol', 'reyes': 'WCT.Registry.e12Rate', 'bridge': B + 'transverse_symbol_is_e12',
        'obstruction': [B + 'e12_band_growth_absent', X + 'no_transverse_band_growth']},
  distinctiveness='established')
a('result', '§II and §III (B < 0 discussion)', 'For S < 0 the aberration raises the effective diffraction at large k and arrests collapse; for B < 0, S < 0 the phase rate is positive when k² > B/S, so confinement is due to the fourth-order term', 'NO_MATCH',
  search=search(r'aberration', considered=['WCT:E12', 'WCT:M3'], note='Under a = B, b = S the confinement regime S < 0 violates E12\'s b > 0, where the quartic term damps. Here it disperses with the opposite sign.'),
  generic_overlap='Fourth-order regularisation of collapse (Karpman 1996; Fibich–Ilan–Papanicolaou 2002).',
  lean={'external': [X + 'aberration_phase_positive', B + 'confinement_regime_violates_e12_sign']}, distinctiveness='established')
a('result', '§II (1D background, cited)', 'Normal GVD (d₂ < 0): dark LSs from locked fronts between bistable CW states, collapsed snaking to the Maxwell point; TOD d₃ ≠ 0 gives moving bright LSs', 'NO_MATCH',
  search=search(r'snaking', considered=['WCT:E3', 'WCT:E4'], note='Corpus "locking" is phase/curvature locking, not front interlocking.'),
  distinctiveness='established')
a('equation', '§III, "analytically calculated CW branch"', 'Homogeneous stationary states: |Y|² = I(1 + (θ − I)²), I = |E|²', 'NO_MATCH',
  search=search(r'Lugiato', considered=[], note='No LLE in the corpus.'), generic_overlap='Lugiato–Lefever (1987).',
  lean={'external': X + 'cw_intensity'}, distinctiveness='established')
a('construction', '§III and §IV (numerical method)', 'Periodic BCs on Ω = [−30,30]×[−50,50] (2D), [−30,30]²×[−50,50] (3D); split-step Fourier on 256² grid with small noise', 'NO_MATCH',
  search=search(r'split-step', considered=['PFF:WZ'], note='PFF App. O evolves SH on a torus from noise, but not with a split-step scheme for an LLE.'),
  generic_overlap='The exactness of the linear transverse step (unitary multiplier) is ' + X + 'transverse_flow_unitary.',
  lean={'external': X + 'transverse_flow_unitary'}, distinctiveness='established')
a('result', '§III, Figs. 2–3 (numerical)', 'S = 0, 2D: only tilted two- and three-peak LSs are stable, drifting longitudinally and transversely; saddle-node ends suggested', 'NO_MATCH',
  search=search(r'tilted', considered=[], note='No multidimensional LS numerics in the corpus.'), distinctiveness='established')
a('result', '§III, Figs. 4–5 (numerical)', 'S = −0.5, 2D: multistable straight, tilted, oscillating multi-peak LSs and a seven-LS bound state, stable over wide Y and B including B < 0', 'NO_MATCH',
  search=search(r'multistab', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('result', '§III, Fig. 6', 'Supercritical Andronov–Hopf at B_H ≃ −0.9 with amplitude O(√(B − B_H))', 'NO_MATCH',
  search=search(r'Hopf', considered=['WCT:E13', 'WCT:M3'], note='Corpus amplitude equations are not used for Hopf bifurcations of localized states.'),
  generic_overlap='Landau/Hopf normal form; formalised as ' + B + 'hopf_amplitude.', lean={'external': B + 'hopf_amplitude'}, distinctiveness='established')
a('result', '§III, Fig. 6', 'Homoclinic transition at B_c ≃ −0.22: period scales logarithmically in |B − B_c|; hysteresis down to B_h ≃ −0.415', 'NO_MATCH',
  search=search(r'homoclinic', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('result', '§III, Fig. 7', 'As |S| → 0: transverse velocity → 0, excess intensity scales as |S|^{1/4}; transverse scale set by fourth-order diffraction', 'NO_MATCH',
  search=search(r'fourth.order diffraction', considered=['WCT:E12'], note='E12 sets k⋆ = √(a/2b); no |S|^{1/4} intensity law.'), distinctiveness='established')
a('result', '§IV, Figs. 8–10 (numerical)', '3D: stable straight two-/three-peak, tilted three-peak and oscillating three-peak LBs, narrower stability in B; none at S = 0', 'NO_MATCH',
  search=search(r'light bullet', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('result', '§IV', 'Tilted 3D LBs form a continuous family parametrized by the tilt direction in the (x,y) plane', 'NO_MATCH',
  search=search(r'tilt', r'family', considered=[], note='Not in the corpus.'),
  generic_overlap='Rotational invariance of the transverse operator; formalised as ' + B + 'transverse_symbol_rotation_invariant.',
  lean={'external': B + 'transverse_symbol_rotation_invariant'}, distinctiveness='established')
write({'pid': P, 'doi': '10.48550/arXiv.2611.03459', 'requested_case': '#100 (DIRECT ADOPTION label)', 'track': 'WCT',
       'title': 'Fleck, Seidel, Yelo-Sarrión, Javaloyes, Gurevich, Aberration stabilized light bullets in normal dispersion injected Kerr resonators',
       'versions_read': ['arXiv v1 (2026-11-02), the only version (arXiv API checked 2026-12-15)'],
       'extraction_complete': True,
       'extraction_note': 'Complete v1 text enumerated: 13 items. The paper is mainly numerical; numerical findings are recorded as result items. The ABCD/Huygens–Fresnel derivation of the aberration operator is in ref. [44] and not in this paper. Supplementary videos contain no mathematics.',
       'attribution': {'distinctiveness': 'Every shared object is established: the complex Swift–Hohenberg/LLE operator with fourth-order term (Lugiato–Lefever 1987; Lega–Moloney–Newell 1994; Tlidi et al. for higher-order LLE) and the biharmonic diffraction (Karpman 1996).',
                       'precedence': 'PFF (WCT-PFF-001, 2025-09-08; verified copy 2025-11-14) precedes v1 (2026-11-02).',
                       'antecedents': 'The aberration operator is the authors\' own ref. [44]; LLE with TOD from refs. [28, 29, 47, 48, 54].',
                       'citation': 'No citation of Reyes, WCT or PFF (full text and references checked).',
                       'transmission': 'None found. The only shared mathematics is the E12/E13 polynomial structure with imaginary coefficients; the mechanism (dispersive confinement) differs and a growth obstruction is proved.',
                       'status': 'DIRECT ADOPTION label retained as inventory label; mathematical evidence does not establish adoption; attribution unresolved'}}, I)
