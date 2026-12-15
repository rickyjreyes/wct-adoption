import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'arXiv:2605.19183'
X = 'External.Adoption.SurfaceNematicMass.'
B = 'Bridges.Correspondence.SurfaceNematic.'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
a('equation', 'eq. (1), p.1', 'Projected splay and twist of a tangent director: ∇·η = ∇_a η^a, η·∇×η = K_ab η^a η⊥^b',
  'NO_MATCH', search=search(r'\bsplay\b|\btwist\b.*director|director.*\btwist\b', considered=['E1A', 'E1B', 'RE:3.8'],
  note='No Frank-elastic splay/twist decomposition anywhere in the corpus; WCT torsion τ is a curve invariant, not nematic twist.'))
a('equation', 'eq. (2), p.1', 'Bend decomposition: (η·∇)η = (η^a∇_a η^b) e_b − K_ab η^a η^b n',
  'NO_MATCH', search=search(r'\bbend\b', r'normal curvature|second fundamental', considered=['E1A'],
  note='No in-surface/normal bend split in the corpus.'))
a('identity', 'eq. (6), p.2 (also abstract; flat limit m² = 0 for K_ab = 0, p.3)', 'Geometric mass m² = K_ab K^ab = K² − 2K_G (K = trace of shape operator; flat limit m² = 0)',
  'STRUCTURAL_MATCH', reyes=['WCT:E1B', 'WCT:E6'],
  relation='Both theories set mass² equal to the sum of squares of two geometric rates: WCT (m c/ħ)² = κ² + τ² (E1B with E6, k_eff = σ); external m² = k₁² + k₂². Same quadratic form under the formal substitution (κ, τ) ↦ (k₁, k₂); the objects differ (Frenet invariants of a curve vs principal curvatures of a surface), and the sphere benchmark breaks every circle-to-surface matching.',
  assumptions=['ħ ≠ 0, c ≠ 0', 'trace convention K = k₁ + k₂ (required for eq. (6); see External mass_identity_fails_for_average)'],
  lean={'external': [X + 'mass_identity_trace', X + 'mass_identity_fails_for_average'], 'reyes': ['WCT.Registry.sigma', 'WCT.Registry.restMass'],
        'bridge': B + 'mass_sq_same_quadratic_form', 'obstruction': B + 'sphere_breaks_circle_matching'})
a('identity', 'p.1, operator-level statement', 'Spin-connection curvature equals Gaussian curvature: ε^{ab}∇_a Ω_b = K_G',
  'UNRESOLVED', reyes=['RE:GammaS'],
  rationale='Candidate correspondence: RE §9 defines the spin holonomy Γ_s = (1/2π)∮ω_s ds = (1/2π)(∫_D K dA + ∮κ_g ds), an integrated (Gauss–Bonnet/Stokes) form of the same connection-curvature relation. A Lean bridge needs surface differential geometry (connection 1-forms, Stokes on surfaces) that Mathlib v4.19 does not provide; no reduced model has been formalized. Kept open; this is not evidence for or against the correspondence.')
a('definition', 'p.2, director in orthonormal frame', 'η = cos Θ e₁ + sin Θ e₂ (in-surface orientation angle)',
  'NO_MATCH', search=search(r'cos\s*\\?Theta|orientation angle', considered=['WCT:E9', 'RE:3.8'],
  note='WCT represents phases of a complex field (E9 S = u∇θ) and frame rotation φ ↦ φ + sθ (RE invariance check); no unit tangent director parametrisation.'),
  generic_overlap='Angle-valued phase variable (E9, E11).')
a('functional', 'eq. (3), p.2', 'H_grad = (κ/2)∫dA g^{ab}(∂_aΘ − Ω_a)(∂_bΘ − Ω_b)',
  'PARTIAL_MATCH', reyes=['RE:3.11', 'RE:3.8'],
  relation='In an orthonormal frame the integrand equals the sum of two RE covariant line densities w(D_sφ − σ)², one along each frame direction, with w = κ/2, q = 0, s = 1, σ = 0. RE is a 1-D loop action with a curvature target σ and a winding multiplier, and it has no surface integral. The external functional has no σ target. The match covers the covariant-gradient integrand only.',
  assumptions=['orthonormal frame (g^{ab} = δ^{ab})', 'q = 0, s = 1, σ = 0, w = κ/2'],
  lean={'reyes': ['WCT.Registry.covDensity', 'WCT.Registry.covDeriv'], 'bridge': B + 'gradient_energy_is_two_covariant_line_densities'})
a('equation', 'p.2, after eq. (3)', 'Equilibrium: ∇^a D_aΘ = 0, D_aΘ = ∂_aΘ − Ω_a (divergence-free covariant current)',
  'PARTIAL_MATCH', reyes=['RE:3.12', 'RE:F.1'],
  relation='RE covariant stationarity ∂_s[2w(D_sφ − σ)] + Λ = 0 with minimiser D_sφ = σ + α/w. At σ = 0 the current w D_sφ is constant along the loop, which is the 1-D form of a divergence-free covariant current. Proved in the discrete loop model: w_i(g_i − Ω_i) is the same on every cell. The 2-D statement on a surface has no RE counterpart.',
  assumptions=['1-D reduction along a closed curve', 'w_i > 0', 'σ = 0, s = 1, q = 0'],
  lean={'reyes': ['WCT.Registry.covLockedGradient', 'WCT.Formalized.LoopLocking.locking_attained'], 'bridge': B + 'covariant_current_constant'})
a('construction', 'eq. (4), p.2', 'Auxiliary closure ∇Θ − Ω = ∇×χ, χ = χ^a e_a + χ_n n',
  'NO_MATCH', search=search(r'\bcurl\b|∇\s*×', considered=['WCT:E9', 'WCT:E51'],
  note='Single corpus hit for "curl" (GoR) is an unrelated vector identity; no Hodge/curl closure of a covariant current.'))
a('equation', 'eq. (5), p.2', 'Central field equation (−∇² + m²(x)) χ_n = ρ (screened Helmholtz / static massive Klein–Gordon)',
  'STRUCTURAL_MATCH', reyes=['WCT:E49', 'WCT:E19'],
  relation='E49 identifies the mass from a gapped Klein–Gordon dispersion, and E19 sets the gap from curvature, Δ ∼ σ². Evaluating the E49 symbol (ħ = c = 1) with mass σ(k₁, k₂) gives exactly the external symbol |k|² + m², m² = k₁² + k₂². The shared mechanism is a curvature-squared mass gap in a Klein–Gordon/Helmholtz operator. Obstruction recorded: the M6A/M7 linear term c₁(Δ + σ²) has the opposite (oscillatory) sign and cannot be proportional to −Δ + m² unless σ = m = 0.',
  assumptions=['ħ = c = 1', 'E19 proportionality constant set to 1 (E19 is CONDITIONAL in the registry)'],
  lean={'external': X + 'yukawa_solves', 'reyes': ['WCT.Registry.kgOmegaSq', 'WCT.Registry.e49_mass_gap'],
        'bridge': B + 'helmholtz_symbol_is_kg_symbol', 'obstruction': B + 'm6a_not_screened'})
a('equation', 'eq. (7), p.2 (repeated p.3)', 'Source ρ = 2π Σ q_i δ_S(x, x_i) − K_G(x) (defects plus Gaussian-curvature background charge)',
  'NO_MATCH', search=search(r'Gaussian curvature', considered=['RE:GammaS'],
  note='Only corpus hit is a single Lean comment in wct-lean CoverageExpansion; no curvature-as-charge source.'))
a('condition', 'p.2', 'Adiabatic validity regime |∇K| ≪ |K|²',
  'NO_MATCH', search=search(r'adiabatic', r'curvature gradient', considered=['WCT:E51'], note='No weak-curvature-gradient validity condition in the corpus.'))
a('equation', 'eq. (8), p.3', 'Defect winding ∇×∇Θ = 2π Σ q_i δ_S(x, x_i)',
  'STRUCTURAL_MATCH', reyes=['WCT:E11'],
  relation='Integrated over a loop, eq. (8) gives ∮∇Θ = 2π Σ q_i. E11 states the phase winding (1/2π)∮∇θ ∈ ℤ for a single-valued phase. For the director angle Θ, closure of η = cosΘ e₁ + sinΘ e₂ is equivalent to integer charge, which is E11 applied to Θ. Half-integer nematic charges (headless director) are outside E11.',
  assumptions=['continuous lift of Θ along the loop', 'vector (not headless) director'],
  lean={'reyes': 'WCT.Registry.e11_winding_integer', 'bridge': B + 'director_closes_iff_integer_charge'})
a('definition', 'eq. (9), p.3', 'Green function (−∇² + m²) G(x, x′) = δ_S(x, x′)',
  'NO_MATCH', search=search(r"Green'?s? (function|kernel)", considered=['WCT:E58'],
  note='Corpus Green kernels are E58 band kernels only.'),
  generic_overlap='E58 is also a Fourier Green kernel. It cannot specialise to 1/(|k|² + m²): proved in ' + B + 'e58_does_not_specialise_to_yukawa.')
a('equation', 'eq. (10), p.3', 'χ_n(x) = ∫ dA′ G(x, x′) ρ(x′)', 'NO_MATCH',
  search=search(r'convolution|∫\s*G', considered=['WCT:E58'], note='Green-function superposition does not appear in the corpus.'))
a('functional', 'eq. (11), p.3', 'On-shell energy F_χ = (κ/2)∫ dA χ_n ρ', 'NO_MATCH',
  search=search(r'on-shell', considered=['WCT:E14', 'WCT:E18'], note='No source-field on-shell energy in the corpus.'))
a('decomposition', 'eqs. (12)–(15), p.3', 'F_χ = F_dd + F_dK + F_KK with F_dd = 2π²κ Σ q_i q_j G(x_i,x_j), F_dK = −2πκ Σ q_i ∫ G K_G, F_KK = (κ/2)∫∫ K_G G K_G',
  'NO_MATCH', search=search(r'defect.defect|defect.curvature', considered=[], note='No defect interaction channels in the corpus.'))
a('expansion', 'eq. (16), p.3', 'Born series G ≃ G₀ − G₀ m² G₀ + G₀ m² G₀ m² G₀ − ⋯', 'NO_MATCH',
  search=search(r'Born series|Neumann series|Dyson', considered=[], note='No resolvent expansion in the corpus.'))
a('result', 'eq. (17), p.3 (sign claim deferred to SI §IX)', 'F_χ = F⁽⁰⁾ + δF⁽¹⁾ + δF⁽²⁾ + ⋯, leading correction negative definite (screening)',
  'NO_MATCH', search=search(r'screen(ed|ing)', considered=[], note='Corpus hits for "screening" are data-screening usages (B0 paper, constants paper, SECTOR_ENERGY doc).'))
a('result', 'eq. (18), p.3', 'Cylinder: K_G = 0, m²_cyl = K_ab K^ab = 1/R² (interaction length ℓ_m = R)',
  'STRUCTURAL_MATCH', reyes=['WCT:E1B', 'WCT:CLE9'],
  relation='m²_cyl equals σ² for the circular cross-section of the cylinder (κ = 1/R, τ = 0, E1B). The interaction length ℓ_m = 1/m = R equals the CLE9 locking radius R = 1/σ of that circle.',
  assumptions=['R > 0', 'matching cylinder ↦ its circular directrix'],
  lean={'external': X + 'cylinder_mass', 'reyes': ['WCT.Registry.sigma', 'WCT.Registry.lockRadius'], 'bridge': B + 'cylinder_mass_is_directrix_rate'})
a('result', 'eq. (19), p.3', 'Cylinder propagator G_cyl ∼ (1/4π) e^{−|s−s′|/R} at large axial separation (Yukawa)',
  'NO_MATCH', search=search(r'Yukawa', considered=['WCT:CLE9'], note='Corpus "Yukawa" hits are Yukawa couplings (GoR §19, eq. (280)), not a Yukawa propagator.'),
  generic_overlap='External prefactor verified in ' + X + 'cylinder_propagator_prefactor.')
a('result', 'eq. (20), p.3', 'Sphere: K_G = 1/R², m²_sph = 2/R²', 'NO_MATCH',
  search=search(r'sphere', r'2\s*/\s*R', considered=['WCT:E1B', 'WCT:CLE9'],
  note='No curve rate σ reproduces 2/R² under the circle matching that fits the cylinder.'),
  generic_overlap='Obstruction: ' + B + 'sphere_breaks_circle_matching.')
a('equation', 'eqs. (21)–(22), p.3', 'Sphere field equation (−∇² + m²_sph) χ_n = ρ, ρ = 2π Σ q_i δ − 1/R²', 'NO_MATCH',
  search=search(r'sphere', r'source', considered=['WCT:E49'], note='No spherical source problem in the corpus.'))
a('fact', 'eq. (23), p.4', '−∇² Y_ℓm = ℓ(ℓ+1)/R² Y_ℓm', 'NO_MATCH',
  search=search(r'spherical harmonic', considered=['WCT:CLE5', 'WCT:CLE7'], note='Corpus eigenmode families are torus/circle modes (CLE5–CLE7).'),
  generic_overlap='Laplacian eigenmode families on compact surfaces (CLE7 circle modes).')
a('result', 'eq. (24), p.4', 'G_sph(Ω,Ω′) = Σ_ℓm Y_ℓm(Ω)Y*_ℓm(Ω′)/(ℓ(ℓ+1)/R² + m²_sph)', 'NO_MATCH',
  search=search(r'spherical harmonic|Y_\{?l', considered=['WCT:E58'], note='No spectral Green sum in the corpus.'))
a('result', 'eq. (25), p.4', 'G_sph(γ) = (1/4π) Σ_ℓ (2ℓ+1) P_ℓ(cos γ)/(ℓ(ℓ+1)/R² + m²_sph)', 'NO_MATCH',
  search=search(r'Legendre polynomial|P_\\?ell|P_l\(cos', considered=[], note='Corpus "Legendre" hits are Legendre transforms (Ostrogradsky files).'))
a('result', 'p.4, after eq. (25); Conclusion', 'Spectral gap: the mass removes the Laplacian zero mode and gaps the kernel, lowest denominator m²_sph = 2/R²',
  'SPECIALIZATION', reyes=['WCT:E49'],
  relation='The external kernel denominators ℓ(ℓ+1)/R² + m² are exactly the E49 hypothesis ω_j² = c²λ_j + Δ⋆_ω, with c = 1, λ_ℓ the Laplacian eigenvalues and Δ⋆_ω = m². E49 applied with ħ = c = 1 to the gap 2/R² returns the external sphere mass m² = k₁² + k₂² = 2/R². The external gap statement is therefore an instance of E49.',
  assumptions=['ħ = c = 1'],
  lean={'external': X + 'sphere_mass', 'reyes': 'WCT.Registry.e49_mass_gap',
        'bridge': [B + 'sphere_denominator_is_gap_law', B + 'sphere_e49_mass_is_external_mass']})
write({'pid': P, 'doi': '10.48550/arXiv.2605.19183', 'requested_case': '#28',
       'title': 'Santiago & Monroy, Mass Generation from Embedding Geometry in Surface Nematics',
       'versions_read': ['v1 PDF (4 pp.)', 'v1 arXiv source (MAIN_TEXT.tex, References.bib)'],
       'extraction_complete': False,
       'inaccessible_components': [{'component': 'Supplementary Information, Secs. I–X (cited for all derivations)',
                                    'reason': 'not part of the arXiv PDF or source; journal SI not reachable from this environment'}],
       'extraction_note': 'Main text fully enumerated; the flat limit is merged into I03, interpretive analogies (Anderson–Higgs) excluded as non-mathematical. SI derivations are unenumerated, so N is a lower bound.',
       'attribution': {'cites_reyes': False, 'note': 'Citation, priority and adoption are recorded in Papers/AdoptionBatch1-Corrected.md; they do not affect this record.'}}, I)
