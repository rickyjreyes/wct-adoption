import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'doi:10.1140/epjd/s10053-026-01252-6'
X = 'External.Adoption.RingSuperfluidKinetic.'
B = 'Bridges.Correspondence.RingSuperfluid.'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
a('equation', 'eq. (1), §II', 'Ring Gross–Pitaevskii equation iħ∂_tψ = −(ħ²/2mR²)∂_θ²ψ + g|ψ|²ψ, g = 4πħ²a/m',
  'PARTIAL_MATCH', reyes=['WCT:M7'],
  relation='Dividing by iħ gives the M7 linear-plus-cubic sector: c₁(Δ + σ²)ψ with c₁ = iħ/(2mR²), σ = 0, and the cubic term g|ψ|²ψ with M7 coupling −ig/ħ. All other M7 terms vanish. M7 requires c₂ > 0, so GP is the c₂ = 0 boundary of M7, not an admissible instance; the match is the shared sector only.',
  assumptions=['ħ ≠ 0', 'complex M7 coefficients'],
  lean={'reyes': 'WCT.Registry.m7Rhs', 'bridge': B + 'gp_is_m7_linear_cubic_sector'})
a('result', 'eq. (2), §II; periodic BC ψ(θ+2π) = ψ(θ)', 'Stationary states ψ = √n₀ e^{i(ℓθ − μt/ħ)}; periodicity forces ℓ ∈ ℤ',
  'SPECIALIZATION', reyes=['WCT:E11'],
  relation='E11 with the phase ℓθ around the ring: the state is single-valued iff the winding ℓ is an integer.',
  lean={'external': X + 'ring_winding_quantized', 'reyes': 'WCT.Registry.e11_winding_integer', 'bridge': B + 'ring_state_single_valued_iff'})
a('result', 'eq. (3)', 'Chemical potential μ = ħ²ℓ²/(2mR²) + gn₀', 'NO_MATCH',
  search=search(r'chemical potential', considered=['RE:I.1'], note='Only corpus hit (Cymatics) is a passing analogy; no GP chemical potential.'),
  generic_overlap='Kinetic part (ħℓ/R)²/(2m) has the Newtonian p²/2m form of RE eq. (I.2).')
a('result', 'eq. (4); eq. (29)', 'Quantised flow velocity v_ℓ = ħℓ/(mR); spacing Δv = ħ/(mR)',
  'SPECIALIZATION', reyes=['RE:I.1'],
  relation='The momentum m v_ℓ = ħℓ/R is the RE locked momentum P = ħ k_eff = ħθ/R at holonomy index θ = ℓ (Φ = Γ_s = 0). The winding spacing ħ/R is the momentum quantum behind the RE spacing ΔE = ħc/R (eq. (I.3)). The velocity conversion v = P/m uses the external particle mass, which RE does not use.',
  assumptions=['m ≠ 0, R ≠ 0', 'zero flux and spin holonomy'],
  lean={'reyes': ['WCT.Registry.reMomentum', 'WCT.Registry.holonomyIndex'], 'bridge': B + 'flow_momentum_is_re_momentum'})
a('construction', 'eq. (5)', 'Co-moving transformation ψ = e^{iℓ₀θ} φ', 'NO_MATCH',
  search=search(r'co-?moving|Galilean', considered=['RE:3.9'], note='RE shifts windings by flux/spin holonomy, not by a Galilean boost of a GP field.'))
a('definition', 'eq. (6)', 'Angular Wigner function W(ℓ,θ,t) = ∫dσ e^{iℓσ} ψ*(θ−σ/2)ψ(θ+σ/2); W(−ℓ) = W*(ℓ)', 'NO_MATCH',
  search=search(r'Wigner', considered=[], note='Only corpus hit is a C9 paper mention of Wigner (not a Wigner function).'))
a('identity', 'eq. (7)', 'Density n(θ,t) = Σ_ℓ W(ℓ,θ,t)', 'NO_MATCH',
  search=search(r'Wigner function', considered=[], note='No phase-space marginals in the corpus.'))
a('equation', 'eq. (8); validity qξ ≪ 1, ξ = ħ/√(2mgn₀)', 'Vlasov-type equation ∂_tW + v_ℓ∂_θW − (∂_θV)Δ_ℓW = 0', 'NO_MATCH',
  search=search(r'Vlasov|kinetic equation', considered=[], note='No kinetic/Vlasov equation in the corpus.'))
a('definition', 'eqs. (9)–(11)', 'Mean field V = gn = gΣW; Δ_ℓW = [W(ℓ+1) − W(ℓ−1)]/2; force F = −∂_θV', 'NO_MATCH',
  search=search(r'mean.field', r'finite.difference', considered=[], note='No discrete-momentum finite-difference operator in the corpus.'))
a('derivation', 'eqs. (12)–(16)', 'Linearisation W = n₀δ_{ℓ,ℓ₀} + δW; ∂_tδW + v_ℓ∂_θδW − g(∂_θδn)Δ_ℓW₀ = 0', 'NO_MATCH',
  search=search(r'Vlasov|Wigner', considered=[], note='No kinetic linearisation in the corpus.'))
a('derivation', 'eqs. (17)–(19)', 'Plane waves δW ∝ e^{i(qθ−ωt)}: (−ω + qv_ℓ)δW = qgδnΔ_ℓW₀, Δ_ℓW₀ = (n₀/2)(δ_{ℓ₀+1} − δ_{ℓ₀−1})', 'NO_MATCH',
  search=search(r'Vlasov|Wigner', considered=[], note='No kinetic plane-wave analysis in the corpus.'))
a('equation', 'eqs. (20)–(21)', 'Discrete dispersion relation 1 − (gqn₀/2)[1/(ω − qv_{ℓ₀+1}) − 1/(ω − qv_{ℓ₀−1})] = 0', 'NO_MATCH',
  search=search(r'dispersion relation', r'neighbo', considered=['WCT:E12', 'WCT:E49'], note='Corpus dispersion relations (E12 growth rail, E49 mass gap) are different laws.'),
  generic_overlap='External closed form and reality of roots: ' + X + 'discrete_dispersion_closed_form, ' + X + 'discrete_modes_real.')
a('result', 'eqs. (22)–(25)', 'Smooth limit: (ω − qv_{ℓ₀})² = c_s²q², c_s² = gn₀/m (Bogoliubov, long wavelength)',
  'PARTIAL_MATCH', reyes=['WCT:CM5'],
  relation='At zero flow the relation is the homogeneous CM5 oscillator dispersion ω² = c_s²k² (Φ = 0). The Doppler term qv_{ℓ₀} and the value c_s² = gn₀/m have no CM5 counterpart (CM6 gives a curvature-based c_s). External defect: the smooth limit drops the δ² term of the exact discrete relation.',
  assumptions=['v_{ℓ₀} = 0', 'Φ = 0 in CM5'],
  lean={'external': X + 'smooth_limit_drops_free_term', 'reyes': 'WCT.Registry.cm5Symbol', 'bridge': B + 'bogoliubov_at_rest_is_cm5'})
a('result', 'eqs. (26)–(28), §V', 'Resonance ω = qv_ℓ; with (27) resonant states satisfy v_ℓ = v_{ℓ₀} ± c_s; Landau criterion as absence of resonant trajectories for v_{ℓ₀} < c_s', 'NO_MATCH',
  search=search(r'Landau', r'resonan', considered=[], note='No Landau criterion in the corpus.'),
  generic_overlap='External defect: ' + X + 'resonance_independent_of_flow (eq. (28) alone does not give the threshold).')
a('result', '§VI', 'Discreteness of v_ℓ suppresses Landau damping in finite rings', 'NO_MATCH',
  search=search(r'Landau damping|damping', r'discrete', considered=['RE:I.1'], note='No kinetic-damping suppression argument in the corpus.'))
a('result', 'eqs. (30)–(32), §VII', 'Continuum limit: 1 − gq∫dℓ ∂_ℓW₀/(ω − qv_ℓ) = 0; Plemelj 1/(ω−qv) → P − iπδ; γ ∝ −∂_ℓW₀(ℓ*); slope sign controls damping vs instability', 'NO_MATCH',
  search=search(r'principal value|Plemelj', considered=[], note='No Landau contour analysis in the corpus.'))
a('result', 'eq. (33), §VIII', 'Depleted distribution W₀ ≃ n₀δ_{ℓ,ℓ₀} + δW_dep; for v_{ℓ₀} < c_s the slope at ℓ* is negligible and the flow is stable', 'NO_MATCH',
  search=search(r'depletion', considered=[], note='No Bogoliubov depletion in the corpus.'))
write({'pid': P, 'doi': '10.1140/epjd/s10053-026-01252-6', 'requested_case': '#20',
       'title': 'Pires, Phase-space origin of superfluid stability in ring Bose–Einstein condensates',
       'versions_read': ['arXiv 2604.12030 v1 (same author and title, matched via Crossref); journal version not reachable'],
       'extraction_complete': False,
       'inaccessible_components': [{'component': 'published EPJ D version of record', 'reason': 'publisher site not reachable; differences from the preprint unknown'}],
       'extraction_note': 'Preprint fully enumerated (17 items). The §IX "unified interpretation" is a verbal summary and is excluded. Eq. (29) is merged into I04 and the slope-sign statement into I16. N is a lower bound until the version of record is compared.',
       'attribution': {'cites_reyes': False, 'note': 'See Papers/AdoptionBatch1-Corrected.md.'}}, I)
