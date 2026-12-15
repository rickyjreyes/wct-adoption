import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'arXiv:2610.24261'
X = 'External.Adoption.GrossPitaevskiiBranch.'
B = 'Bridges.Correspondence.GPBranch.'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
D4 = ['D4:GWP', 'D4:orbital', 'D4:H']
a('equation', 'eqs. (1.1)–(1.2)', 'Coupled defocusing GP system iψ_t = ψ_xx + ψ(1 − |ψ|² − α|ϕ|²), iϕ_t = ϕ_xx + ϕ(1 − α|ψ|² − β|ϕ|²); α, β ≥ 0',
  'PARTIAL_MATCH', reyes=['WCT:M7'],
  relation='On the slice ϕ = 0 the first equation is the M7 linear–cubic sector with c₁ = −i, σ = 1, g = i (proved). M7 requires c₂ > 0; here c₂ = 0, so the GP equation is the boundary of M7, not an admissible instance. The cross-coupling and second component have no M7 counterpart.',
  assumptions=['ϕ = 0 slice', 'complex M7 coefficients'],
  lean={'reyes': 'WCT.Registry.m7Rhs', 'bridge': B + 'gp_component_is_m7_sector'}, distinctiveness='established')
a('construction', '§1, display after (1.2)', 'GP soliton branch U_c(x) = γ_c tanh(γ_c x/√2) − ic/√2, γ_c = √(1 − c²/2), |c| < √2 (c = 0 black soliton)', 'NO_MATCH',
  search=search(r'tanh', r'soliton', considered=['WCT:M7'], note='Corpus tanh occurrences are a tanh² Lagrangian term (GoR) and a curvature-damping term (Constants); no GP dark soliton.'),
  generic_overlap='Tsuzuki (1971) dark soliton.', lean={'external': [X + 'gp_branch_real', X + 'gp_branch_imag', X + 'branch_parameters_exist']}, distinctiveness='established')
a('definition', '§1.1, eq. (1.3)', 'Energy space E = {u ∈ H¹_loc: u_x ∈ L², 1 − |u|² ∈ L²}, X = E × H¹; complete metric d_X', 'NO_MATCH',
  search=search(r'energy space', considered=['D4:GWP'], note='D4 works in H²(ℝ²;ℂ) without background.'), distinctiveness='established')
a('functional', 'eqs. (1.4)–(1.5)', 'Conserved energy H = ½∫(|ψ_x|²+|ϕ_x|²) + ¼∫(1−|ψ|²)² + ½∫(α|ψ|²−1)|ϕ|² + (β/4)∫|ϕ|⁴; bright mass M = ½∫|ϕ|²', 'NO_MATCH',
  search=search(r'Ginzburg', considered=['WCT:E14', 'D4:H'], note='E14 and D4:H are band-pass (Δ+k²)² energies with focusing quartic terms; this is a Ginzburg–Landau energy with nonzero background.'),
  generic_overlap='Ginzburg–Landau/GP energy.', distinctiveness='established')
a('definition', 'eqs. (1.6)–(1.7)', 'Q_c = 1 − |U_c|² = γ_c² sech²(γ_c x/√2); weighted space H¹_c; distances d_c, d_c^orb (inf over translations and phases)', 'NO_MATCH',
  search=search(r'weighted', r'orbit', considered=['D4:orbital'], note='D4 uses the H² distance to the minimizing set.'),
  lean={'external': B + 'qc_identity'}, distinctiveness='established')
a('result', '§1.1, comparison paragraph', 'd_c^orb ≤ d_c ≤ C_c d_X; the converse fails (counterexample ψ_n = e^{iχ(x/n)}U_c with d_c → 0, d_X ≥ 2, even after optimising translations and phase)', 'NO_MATCH',
  search=search(r'slowly varying phase', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('result', 'Theorem 1.1', 'Orbital stability of (U_c, 0) for |c| < √2, α, β ≥ 0, against two-component perturbations: sup_t d^orb ≤ C_c δ; for c ≠ 0, inf |ψ| ≥ |c|/(2√2)', 'NO_MATCH',
  search=search(r'orbital stab', considered=D4, note='D4:orbital (2026-10-23, after this v1 of 2026-10-16) proves stability of a minimizing set for a different equation, a 2D fourth-order cubic–quintic NLS, by Cazenave–Lions compactness. Here it is a 1D defocusing GP branch with nonzero background, by energy–momentum coercivity.'),
  generic_overlap='Orbital-stability method (Cazenave–Lions 1982; Grillakis–Shatah–Strauss 1987; Lin 2002; Béthuel–Gravejat–Saut–Smets 2008).', distinctiveness='established')
a('result', 'eqs. (2.1)–(2.3)', 'Λ(U); ‖u‖_∞ ≤ C(1 + ‖u_x‖₂^{1/3}‖1−|u|²‖₂^{1/3}); |u| → 1 at infinity; E + H¹ ⊂ E; completeness of (X, d_X)', 'NO_MATCH',
  search=search(r'Gagliardo|interpolation inequality', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('construction', 'eqs. (2.4)–(2.6)', 'Extended free group S_E(t)u = u + A_tu, multiplier (e^{itξ²}−1)/(iξ); group law; |e^{itξ²}−1|/|ξ| ≤ min{|t||ξ|, 2/|ξ|} ≤ √(2|t|)', 'NO_MATCH',
  search=search(r'free Schr', considered=['D4:GWP'], note='D4 uses the unitary group on H² only.'),
  lean={'external': B + 'multiplier_bound'}, distinctiveness='established')
a('result', 'Theorem 2.1; Remark 2.2', 'Global energy-space flow: unique global mild solution in C(ℝ; X), continuous dependence, conservation of H and M; nonnegativity of α, β used only in (2.10)', 'NO_MATCH',
  search=search(r'well-posed', considered=D4, note='D4:GWP is H² well-posedness for the fourth-order equation without background (after this v1).'),
  generic_overlap='Gallo (2004, 2008); Gérard (2006).', distinctiveness='established')
a('result', 'eqs. (3.1)–(3.2)', 'Energy expansion H(U_c+ϵ, ω) − H(U_c, 0) = c∫R_c′ϵ₂ + ½q_c(ϵ₁) + ½q_c(ϵ₂) + ½m_c(ω) + ¼∫η² + (α/2)∫ηζ + (β/4)∫ζ²; constraint slice', 'NO_MATCH',
  search=search(r'second variation|Hessian', considered=['D4:dilation'], note='Not the D4 expansion.'), distinctiveness='established')
a('result', 'Lemma 3.1', 'Weighted spectral estimate q_c(u) ≥ 2(∫Q_cu² − |⟨u,e₁⟩_c|²) via y = tanh(γx/√2) and Legendre polynomials', 'NO_MATCH',
  search=search(r'Legendre', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('result', 'Lemma 3.2', 'Dark-component estimate on compact speed intervals', 'NO_MATCH',
  search=search(r'dark', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('result', 'Proposition 3.3', 'Mass-augmented coercivity H + ρ(...)M bounds the distance squared on the slice', 'NO_MATCH',
  search=search(r'coerciv', considered=['D4:lower'], note='D4:lower is the bound H ≥ T − CM, a lower bound, not orbit coercivity.'), distinctiveness='established')
a('result', 'Lemma 3.4', 'Modulus and density defects define locally equivalent complete distances', 'NO_MATCH',
  search=search(r'density defect', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('result', 'Proposition 3.5', 'Sharp threshold: unaugmented coercivity iff α > f(γ_c), f(γ) = 2(s+5)/(s+1)², s = √(9−8γ²), f(0) = 1, f(1) = 3, f′ > 0; ground state sech^{p_α}, p_α = (√(1+8α)−1)/2, λ₀ = α − 1 − γ²p_α²/2', 'NO_MATCH',
  search=search(r'sech', r'ground state', considered=[], note='Corpus sech profiles (GoR initial data, Constants metric) are unrelated.'),
  lean={'external': [B + 'thresholdF_endpoints', B + 'p_alpha_root']}, distinctiveness='established')
a('definition', 'eq. (4.1); Proposition 4.1', 'Total untwisted momentum [P] ∈ ℝ/πZ via exterior phases; continuity and conservation; affine variation formula', 'NO_MATCH',
  search=search(r'momentum', r'mod', considered=['RE:I.1', 'WCT:E11'], note='RE momentum is ħk_eff on a closed loop; no untwisted momentum on the line.'),
  generic_overlap='Béthuel–Gravejat–Saut–Smets untwisted momentum.', distinctiveness='established')
a('result', 'Lemma 5.1', 'Comparison of hydrodynamic and centered complex distances near the orbit (c ≠ 0)', 'NO_MATCH',
  search=search(r'hydrodynamic', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('functional', 'eqs. (5.2)–(5.3) and §5.2', 'Hydrodynamic functionals H(r,v,z), P(r,v,z), M(z); S_c = ½∫r_x² + ∫W_c(r) + ½∫r²(v − f_c(r))², f_c = (c/2)(r⁻²−1), W_c = ¼(r²−1)² − (c²/8)(r²−2+r⁻²); profile −r″ + W_c′(r) = 0', 'NO_MATCH',
  search=search(r'Madelung', considered=[], note='Not in the corpus.'),
  lean={'external': B + 'stationary_action_square'}, distinctiveness='established')
a('result', 'eq. (5.4); Lemma 5.2', 'Second variation q_{d,c} with V_c = 3r_c² − 1 − c²/4 − 3c²/(4r_c⁴); constrained coercivity under ℓ_c = F_c = 0', 'NO_MATCH',
  search=search(r'constrained', r'coerciv', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('result', '§5.3', 'Bright-mass-corrected Lyapunov functional and global stability at c ≠ 0', 'NO_MATCH',
  search=search(r'Lyapunov functional', considered=['WCT:E14'], note='E14 is a gradient-flow Lyapunov functional, not a conserved Hamiltonian functional augmented by mass.'), distinctiveness='established')
a('result', 'Lemma 6.1; §6.3', 'Zero speed: static modulation near the black orbit, weighted coercivity, local real lift of momentum, absorption via momentum slope', 'NO_MATCH',
  search=search(r'black', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('construction', 'eqs. (7.1)–(7.4)', 'Explicit dark–bright family for α > 1, β > α²: c_DB² = 2(β−α²)/(β−α), b = ½√(c_DB² − c²), A₁ = 2b/c_DB, B₁ = −c/c_DB, A₂ = b√(2(α−1)/(β−α²)), ν* = α − 1 − c_DB²/4; U = A₁tanh(bx) + iB₁, V = e^{−icx/2}A₂sech(bx)', 'NO_MATCH',
  search=search(r'dark.bright', considered=[], note='Not in the corpus.'),
  lean={'external': [B + 'dark_bright_amplitudes', B + 'dark_bright_background']}, distinctiveness='established')
a('result', '§7.2', 'Conserved action for the dark–bright family; precise open stability problem', 'NO_MATCH',
  search=search(r'conserved action', considered=[], note='Not in the corpus.'), distinctiveness='established')
write({'pid': P, 'doi': '10.48550/arXiv.2610.24261', 'requested_case': '#208 (DIRECT ADOPTION label)', 'track': 'WCT',
       'title': 'Kowalczyk, Mederski, Miranda, Global well-posedness and orbital stability of the Gross–Pitaevskii branch in a coupled defocusing Schrödinger system',
       'versions_read': ['arXiv v1 (2026-10-16), the only version (arXiv API checked 2026-12-15)'],
       'extraction_complete': True,
       'extraction_note': 'Complete v1 enumerated at statement level: 24 items (every theorem, proposition, lemma, numbered definition and displayed construction). Proof-internal estimates are merged into the item they serve. Remark 1.2 (open problem) is folded into I24.',
       'attribution': {'distinctiveness': 'All objects are established (Tsuzuki dark soliton; Gallo/Gérard Cauchy theory; Lin, Béthuel–Gravejat–Smets, Chiron, Gravejat–Smets stability). The only Reyes overlap is the GP linear–cubic sector inside M7 (c₂ = 0 boundary).',
                       'precedence': 'WCT-CORE-001 (2025-04-22) and M7 precede v1 (2026-10-16). The Reyes D4 orbital-stability documents (2026-10-23/29) postdate v1.',
                       'antecedents': 'Explicitly cited: Gallo [5,6], Gérard [7], Lin [9], Béthuel–Gravejat–Smets [2,3], Chiron [4], Béthuel–Gravejat–Saut–Smets [1], Gravejat–Smets [8], López-Martínez [10].',
                       'citation': 'No citation of Reyes or WCT (full text and references checked).',
                       'transmission': 'None found.',
                       'status': 'DIRECT ADOPTION label retained as inventory label; no mathematical evidence of adoption; attribution unresolved'}}, I)
