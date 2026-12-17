import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'arXiv:2606.03725'
X = 'External.Adoption.TorsionGaugeWaveguide.'
B = 'Bridges.Correspondence.TorsionWaveguide.'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
a('equation', 'eq. (1), §II; repeated as eq. (45), §V.B', 'Frenet–Serret equations d/ds(T,N,B) = [[0,κ,0],[−κ,0,τ],[0,−τ,0]](T,N,B)',
  'EXACT_MATCH', reyes=['SOL:FS'],
  relation='SOL App. B eqs. (5)–(7) state the same three equations in component form. Proved: the matrix form is equivalent to the component form for any frame of vector functions.',
  lean={'external': B + 'frenetMatrixForm', 'reyes': 'WCT.Registry.frenetSerret', 'bridge': B + 'frenet_matrix_iff'},
  distinctiveness='established')
a('definition', '§II, after eq. (1)', 'Torsion τ = (ṙ×r̈)·r⃛/|ṙ×r̈|²', 'NO_MATCH',
  search=search(r'r̈|triple product', considered=['SOL:helix', 'SOL:FS'], note='SOL states the helix torsion and the FS frame but not the triple-product formula.'),
  generic_overlap='Textbook. Formalised: the formula applied to the helix yields SOL\'s τ = b/(r²+b²) (' + B + 'torsion_formula_on_helix).',
  lean={'external': B + 'torsion_formula_on_helix'}, distinctiveness='established')
a('construction', 'eqs. (2)–(7), §II; eqs. (46)–(48), §V.B', 'Normal-bundle connection ∇⊥ξ = (ξ₁′ − τξ₂)N + (ξ₂′ + τξ₁)B; matrix −iτσ_y; ω = −iτσ_y ds; rod covariant derivative D_s = ∂_s + Γ_s, Γ_s = −τiσ_y',
  'PARTIAL_MATCH', reyes=['RE:3.8'],
  relation='On unit sections ξ = (cos φ, sin φ), ∇⊥ξ = (D_sφ)(−sin φ, cos φ), where D_sφ = ∂_sφ − sΩ·t is the RE covariant phase derivative with q = 0, s = 1 and Ω·t = −τ. Parallel ⇔ D_sφ = 0, the RE locking condition. The match covers the phase sector; RE does not state the vector-bundle connection or the identification of its spin connection with the Frenet twist.',
  assumptions=['RE spin connection pulled back to Γ identified with −τ', 'unit-modulus sections'],
  lean={'external': B + 'normalConn', 'reyes': 'WCT.Registry.covDeriv', 'bridge': [B + 'normal_connection_unit_section', B + 'unit_section_parallel_iff']},
  distinctiveness='established')
a('result', 'eq. (8)', 'Curvature two-form of ω vanishes on a curve (flat connection)', 'NO_MATCH',
  search=search(r'flat connection|curvature two-form', considered=['PFF:WZ'], note='PFF defines F = dA + A∧A for its WZ connection but never states the 1-D flatness.'),
  generic_overlap='Any connection on a 1-dimensional base is flat.', distinctiveness='established')
a('result', 'eq. (9); eqs. (51)–(52), §V.C', 'Holonomy U⊥ = exp(−iσ_y∮τ ds); polarization rotation Δθ = ∮τ ds',
  'EQUIVALENT_MATCH', reyes=['SOL:12'],
  relation='Proved: solutions of ∇⊥ξ = 0 are ξ(s) = R(−Θ(s))ξ(0) with Θ′ = τ, and for continuous τ, Θ is SOL\'s twist angle Θ(s) = ∫₀ˢ τ (SOL eq. (12)). The rotation angle of parallel transport relative to the Frenet frame equals SOL\'s Frenet twist angle. Orientation: the components rotate by −Θ; the paper\'s eqs. (9) and (40) use opposite sign conventions.',
  assumptions=['τ continuous (for Θ = ∫τ)'],
  lean={'external': B + 'parallel_transport_rotates_by_twist', 'reyes': ['WCT.Registry.twistAngle', 'WCT.Registry.twistAngle_hasDerivAt'], 'bridge': B + 'parallel_transport_rotates_by_reyes_twist'},
  distinctiveness='established')
a('equation', 'eq. (10), §III.A', 'H = −(ħ²/2m)∇² + V⊥(u,v), V⊥ = ½mω²(u²+v²); thin-layer conditions κℓ⊥, τℓ⊥ ≪ 1, ħ²k²/2m ≪ ħω', 'NO_MATCH',
  search=search(r'thin-layer|confining potential', considered=['WCT:M7'], note='No constrained-quantum-particle Hamiltonian in the corpus.'),
  distinctiveness='established')
a('construction', 'eqs. (11)–(14)', 'Tube coordinates r = r₀ + uN + vB; ∂_s r = (1−κu)T + τuB − τvN; metric g_ij (13); √g = 1 − κu + O(u²,v²)', 'NO_MATCH',
  search=search(r'tub(e|ular) coordinates', considered=['SOL:FS'], note='Not in the corpus.'),
  generic_overlap='Formalised: det g = (1 − κu)² exactly (' + B + 'tube_metric_det), sharpening eq. (14).',
  lean={'external': B + 'tube_metric_det'}, distinctiveness='established')
a('result', 'eqs. (15)–(16); App. A (A1)–(A14)', 'Scalar thin-layer reduction H_eff = −(ħ²/2m)d²/ds² − ħ²κ²/8m; torsion absent', 'NO_MATCH',
  search=search(r'kappa\^2 ?/ ?8|κ2 ?/ ?8|κ\^2/8|curvature-induced potential', considered=['SOL:helix', 'WCT:E1B'], note='The corpus has no thin-layer geometric potential. SOL/RE assign the scalar loop wavenumber √(κ²+τ²), which includes τ; the external scalar ground state carries no τ. The relation is recorded in External.Adoption.TorsionGaugeWaveguide.locked_wavenumber_is_torsion.'),
  generic_overlap='da Costa (1981).', lean={'external': X + 'branch_minimum'}, distinctiveness='established')
a('construction', 'eqs. (17)–(19)', 'Degenerate transverse doublet χ₁₀ ∝ u e^{−mω(u²+v²)/2ħ}, χ₀₁ ∝ v e^{…}, co-rotating with (N,B); expansion Ψ = Σ_a ψ_a(s,t)χ_a(u,v;s)',
  'PARTIAL_MATCH', reyes=['PFF:WZ'],
  relation='The expansion Ψ = Σψ_aχ_a over a degenerate mode family with slowly varying amplitudes is PFF App. N\'s ψ = Σ a_a(X)u_a(x) with X = s. The harmonic-oscillator doublet and its parity are not in PFF. Bridge: the projection theorem applies to exactly this expansion.',
  assumptions=['orthonormal modes'],
  lean={'bridge': B + 'projection_gives_covariant_derivative'}, distinctiveness='established')
a('derivation', 'eqs. (20)–(24)', 'Projected matrix elements (H_eff)_ab = ⟨χ_a|H|χ_b⟩; ⟨χ_a|Δ_∥|χ_b⟩ = δ_ab∂² + 2⟨χ_a|∂χ_b⟩∂ + ⟨χ_a|∂²χ_b⟩', 'NO_MATCH',
  search=search(r'projected|projection', r'degenera', considered=['PFF:WZ', 'PFF:35'], note='PFF states the result of the projection (eq. (35)) without these intermediate matrix elements; I28 records the shared mechanism.'),
  generic_overlap='Product rule.', distinctiveness='established')
a('definition', 'eq. (25); eq. (B5)', 'Wilczek–Zee connection (A_s)_ab = iħ⟨χ_a|∂_sχ_b⟩_⊥',
  'EQUIVALENT_MATCH', reyes=['PFF:WZ'],
  relation='PFF App. N defines A_ab(X) = i∫ū_a∂_X u_b dx. The external connection is ħ times PFF\'s with X = s and the transverse inner product. Proved for any inner product and mode family.',
  lean={'external': B + 'wzExternal', 'reyes': 'WCT.Registry.wzConnection', 'bridge': B + 'wz_external_eq_hbar_pff'},
  distinctiveness='established')
a('result', 'eqs. (26)–(28)', 'Co-rotating doublet ∂_s(χ₁,χ₂) = τ[[0,1],[−1,0]](χ₁,χ₂) ⇒ ⟨χ₁|∂χ₂⟩ = −τ, ⟨χ₂|∂χ₁⟩ = τ ⇒ A_s = ħτσ_y; Abelian ([A_s(s),A_s(s′)] = 0)',
  'PARTIAL_MATCH', reyes=['PFF:WZ', 'SOL:FS'],
  relation='Combination of two Reyes items: the PFF Wilczek–Zee definition evaluated on a doublet rotating by the Frenet normal-plane rate τ (SOL eq. (6), N′ = −κT + τB, projected to the normal plane). Proved: the entries are (0, −τ; τ, 0) and iħ times them is ħτσ_y. Reyes never evaluates this connection for a waveguide doublet.',
  assumptions=['orthonormal doublet', 'adiabatic projection (Q_ab neglected)'],
  lean={'external': B + 'corotating_entries', 'bridge': [B + 'corotating_entries', B + 'corotating_connection_is_sigmaY']},
  distinctiveness='reyes_combination')
a('equation', 'eqs. (29)–(32); (B10), (B18), (B20)', 'H_eff = (1/2m)(−iħ∂_s − A_s)² − ħ²κ²/8m and its expansion (32)',
  'PARTIAL_MATCH', reyes=['PFF:35'],
  relation='The kinetic operator is the quantisation of PFF eq. (35)\'s covariant gradient |(∇_X − iA)a|². Proved at symbol level: with A = τσ_y, the PFF covariant symbol acts on the σ_y eigenchannels as i(k ∓ τ). The curvature potential −ħ²κ²/8m is absent from PFF, and PFF\'s Yang–Mills term is absent here.',
  assumptions=['plane-wave (symbol) level', 'constant τ'],
  lean={'external': B + 'sigmaY', 'reyes': 'WCT.Registry.pffCovSymbol', 'bridge': [B + 'pff_symbol_helicity_channels', B + 'sigmaY_vPlus', B + 'sigmaY_vMinus']},
  distinctiveness='established')
a('construction', 'eqs. (33)–(34); §V.D', 'Helix r(s) = (R cos(s/ρ), R sin(s/ρ), Ps/(2πρ)), ρ = √(R²+(P/2π)²), κ = R/ρ², τ = (P/2π)/ρ²',
  'EXACT_MATCH', reyes=['SOL:helix'],
  relation='SOL App. A.1: κ = r/(r²+b²), τ = b/(r²+b²) with b = p/2π. Identical under R = r, P/2π = b. Proved, using ρ² = R²+(P/2π)². SOL also derives √(κ²+τ²) = 1/ρ (External ' + X + 'helix_sigma).',
  lean={'external': [X + 'helix_unit_speed', X + 'helix_sigma'], 'reyes': ['WCT.Registry.helixKappa', 'WCT.Registry.helixTau'], 'bridge': [B + 'helix_curvature_torsion_match', B + 'torsion_formula_on_helix']},
  distinctiveness='established')
a('result', 'eqs. (35)–(37)', 'Helix spectrum H(k) = (ħ²/2m)(k − τσ_y)² − ħ²κ²/8m, E_±(k) = (ħ²/2m)(k ∓ τ)² − ħ²κ²/8m',
  'PARTIAL_MATCH', reyes=['RE:F.1', 'RE:I.1'],
  relation='The kinetic part is P²/2m with RE\'s locked momentum P = ħk_eff (I.1) and k_eff = k − sτ, the RE covariant wavenumber with q = 0, spin s = ±1 and Ω·t = τ (F.1: σ ↦ σ + sω_s). Obstruction: RE\'s locked value adds the intrinsic σ = √(κ²+τ²), giving σ + sτ, while the external band minimum is at k = sτ. These agree only when κ = 0 (and σ is dropped): External ' + X + 'locked_wavenumber_is_torsion. The curvature offset is not in RE.',
  assumptions=['RE spin connection along Γ identified with τ', 'σ term of RE F.1 omitted'],
  lean={'external': [B + 'helixBand', X + 'branch_minimum'], 'reyes': ['WCT.Registry.reMomentum', 'WCT.Registry.covDeriv'], 'bridge': B + 'helix_band_is_re_momentum', 'obstruction': X + 'locked_wavenumber_is_torsion'},
  distinctiveness='established')
a('result', 'eq. (38) and text', 'Group velocity v_± = (ħ/m)(k ∓ τ); v_±(0) = ∓ħτ/m; zero crossings at k = ±τ; helicity–direction correlation',
  'PARTIAL_MATCH', reyes=['RE:I.1'],
  relation='Proved: v = (1/ħ)dE/dk = P/m with RE\'s P = ħk_eff. RE does not state group velocities.',
  assumptions=['m ≠ 0 for the physical reading (the identity holds with Lean division conventions)'],
  lean={'external': B + 'helix_group_velocity', 'bridge': B + 'helix_group_velocity'}, distinctiveness='established')
a('result', 'eq. (39)', 'Numerical estimates for R = 20 nm, P = 125 nm: ρ ≈ 28.2 nm, τ ≈ 2.5×10⁻² nm⁻¹, ħ²τ²/2m_e ≈ 2.4×10⁻⁵ eV ≈ 0.28 K, L_2π ≈ 0.25 µm, γ = τL ≈ 25 at L = 1 µm', 'NO_MATCH',
  search=search(r'nanowire', considered=['SOL:helix'], note='SOL\'s numerical examples concern loop masses, not nanowire torsion scales.'),
  distinctiveness='established')
a('result', 'eqs. (40)–(41)', 'Closed-curve holonomy U(L) = P exp((i/ħ)∮A_s) = exp(iτLσ_y) = cos(τL)I + i sin(τL)σ_y; |+⟩_y acquires e^{iτL}',
  'SPECIALIZATION', reyes=['RE:3.9', 'SOL:12'],
  relation='Proved: U multiplies |±⟩_y by e^{±iτL}. The channel phase sτL equals RE\'s holonomy shift 2π·sΓ_s (eq. (3.9)) with Γ_s = SOL\'s twist number τL/2π, i.e. the holonomy index with ℓ = 0 and Φ = 0. RE leaves the spin connection unspecified; here it is the Frenet twist.',
  assumptions=['constant τ', 'q = 0', 'spin labels s = ±1'],
  lean={'external': [B + 'holonomyU', B + 'holonomy_on_channels'], 'reyes': ['WCT.Registry.holonomyIndex', 'WCT.Registry.twistNumber'], 'bridge': [B + 'channel_phase_is_re_holonomy', B + 'twistNumber_const']},
  distinctiveness='reyes_combination')
a('definition', 'eq. (42) and Fig. 3 discussion', 'Geometric winding number ν = τL/2π; U = I for integer ν; constructive interference at integer ν, destructive at half-integer ν',
  'EXACT_MATCH', reyes=['SOL:E.Tw'],
  relation='For constant τ, SOL\'s ribbon twist Tw = (1/2π)∫τ ds equals τL/2π = ν (proved). Also proved: U = I ⇔ ν ∈ ℤ. Under SOL\'s half-twist closure (eq. (13)), ν ∈ ℤ + 1/2 and U = −I, which is the external destructive-interference point.',
  lean={'external': B + 'holonomy_trivial_iff', 'reyes': 'WCT.Registry.twistNumber', 'bridge': [B + 'twistNumber_const', B + 'holonomy_trivial_iff', B + 'half_twist_holonomy']},
  distinctiveness='established')
a('result', 'eqs. (43)–(44), §V.A', 'Acoustic duct: (∂_s² + κ²/4)φ = c⁻²∂_t²φ; ∂_s²φ + (ω²/c² + κ²/4)φ = 0; torsion absent',
  'PARTIAL_MATCH', reyes=['WCT:E49'],
  relation='For φ ∝ e^{iks}, ω² = c²k² − c²κ²/4, the E49 gap law ω² = c²λ + Δ with λ = k² and Δ = −c²κ²/4 (proved). Obstruction: Δ < 0 for κ ≠ 0, so E49 assigns no real effective mass (proved). The form matches; the sign of the gap does not.',
  assumptions=['κ constant (plane-wave level)'],
  lean={'reyes': ['WCT.Registry.gapOmegaSq', 'WCT.Registry.e49_mass_gap'], 'bridge': B + 'acoustic_duct_is_gap_law', 'obstruction': B + 'acoustic_gap_has_no_e49_mass'},
  distinctiveness='established')
a('equation', 'eq. (49); eq. (C1)', 'Proposed covariant Euler–Bernoulli equation ρA∂_t²ψ + EI D_s⁴ψ = 0', 'NO_MATCH',
  search=search(r'Euler.Bernoulli', considered=['WCT:E12', 'WCT:M6A'], note='The corpus fourth-order operators are Swift–Hohenberg band-pass terms (real growth, first order in time), not elastic bending dynamics.'),
  generic_overlap='Fourth-order spatial operator (shared with SH, generic).', lean={'external': B + 'rod_channel_symbol'}, distinctiveness='established')
a('result', 'eq. (50); App. C (C2)–(C9)', 'WKB: D_s acts as i(k ∓ τ) on e_± = (N ± iB)/√2; ω_±(k) = √(EI/ρA)(k ∓ τ)²',
  'PARTIAL_MATCH', reyes=['RE:F.1'],
  relation='The momentum shift k → k − sτ is the RE covariant wavenumber (F.1 with q = 0, ω_s = τ). Proved: [i(k − sτ)]⁴ = (k − sτ)⁴, and ω = √(EI/ρA)(k − sτ)² for ω ≥ 0. The Euler–Bernoulli dispersion law is not in RE.',
  assumptions=['locally constant τ (WKB principal symbol)'],
  lean={'external': B + 'rod_dispersion', 'reyes': 'WCT.Registry.covDeriv', 'bridge': [B + 'rod_channel_symbol', B + 'rod_dispersion']},
  distinctiveness='established')
a('result', '§V.C, after eq. (52)', '∮τ ds is a real number, not a topological invariant, even with ribbon framing and Călugăreanu Lk = Tw + Wr',
  'PARTIAL_MATCH', reyes=['SOL:E.Tw'],
  relation='Both texts use Călugăreanu–White–Fuller with Tw = (1/2π)∫τ. SOL asserts integrality only for Sl = Tw + Wr, consistent with the external claim. Proved: the one-turn helix r = √3, b = 1 has Tw = 1/2 ∉ ℤ. SOL Cor. D.3 adds a dynamical selection of discrete twist classes, which the external paper does not consider.',
  lean={'reyes': 'WCT.Registry.twistNumber', 'bridge': [B + 'helix_twist_half', B + 'half_not_integer']},
  distinctiveness='established')
a('result', 'eqs. (53)–(54), §V.D', 'Helix rotation per turn Δθ_turn = τs_turn = 2πp/√(R²+p²) = 2π cos α; N turns: 2πN cos α',
  'SPECIALIZATION', reyes=['SOL:12', 'SOL:helix'],
  relation='SOL eq. (12), Θ = ∫τ, evaluated over one turn of SOL\'s helix (τ = b/(r²+b²), L_turn = 2π√(r²+b²)) gives 2πb/√(r²+b²) (proved).',
  lean={'reyes': ['WCT.Registry.helixTau', 'WCT.Registry.helixTurnLength'], 'bridge': B + 'helix_turn_twist'},
  distinctiveness='established')
a('result', 'eq. (55)', 'Resolvability criterion ε ≲ O(τ/k₀) against elliptic splitting δω/ω = O(ε)', 'NO_MATCH',
  search=search(r'ellipticity', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('result', 'eq. (56)', 'Euler–Bernoulli group velocity v_g = 2√(EI/ρA)k; steel estimate v_g ∼ 10 m/s; damping length vs Q', 'NO_MATCH',
  search=search(r'group velocity', r'bending', considered=[], note='Not in the corpus.'),
  lean={'external': B + 'rod_group_velocity'}, distinctiveness='established')
a('derivation', 'App. A (A1)–(A14), incl. (A8) Φ = (1−κu)^{1/2}Ψ', 'Scalar thin-layer derivation: rescaling, transverse integration, why torsion drops out', 'NO_MATCH',
  search=search(r'rescal', r'thin', considered=[], note='Not in the corpus.'), generic_overlap='da Costa (1981).', distinctiveness='established')
a('derivation', 'App. B (B6)–(B10), (B19)', 'Projection ⟨χ_a|∂_sΨ⟩ = ∂_sψ_a + Γ_abψ_b gives D_s = ∂_s + Γ_s = ∂_s − (i/ħ)A_s and −ħ²D_s² = (−iħ∂_s − A_s)²; nonadiabatic Q_ab = ⟨∂χ_a|(1−P)|∂χ_b⟩ neglected',
  'STRUCTURAL_MATCH', reyes=['PFF:35', 'PFF:WZ'],
  relation='Same mechanism as PFF App. N: projecting the gradient of a degenerate-mode expansion onto the modes produces a covariant derivative whose connection is the Wilczek–Zee connection, (∇ − iA)a with A = iΓ. Proved: the projection identity ⟨χ₁, ∂Ψ⟩ = ∂ψ₁ + ψ₁Γ₁₁ + ψ₂Γ₁₂ for orthonormal χ. PFF does not state the Q_ab correction.',
  assumptions=['orthonormal modes at s'],
  lean={'external': B + 'projection_gives_covariant_derivative', 'bridge': B + 'projection_gives_covariant_derivative'},
  distinctiveness='established')
ANT = ('Torsion-induced geometric phase of a transverse doublet in a twisted or helical waveguide: polarisation rotation by ∫τ ds '
       '(Rytov 1938; Vladimirskii 1941; Ross 1984; Tomita–Chiao 1986; Takagi–Tanzawa 1992; Clark–Bracken 1996). The 2×2 rotation is generated by σ_y, '
       'so the Wilczek–Zee connection on a Frenet-rotating doublet (I12) and its holonomy exp(iτLσ_y) (I18) are in the antecedent.')
for it in I:
    if it['id'].endswith(('#I12', '#I18')):
        it['antecedent'] = ANT
        it['antecedent_complete'] = True
write({'pid': P, 'doi': '10.1103/sr2d-dlh6 (journal); 10.48550/arXiv.2606.03725', 'requested_case': '#11',
       'permanent_id': '10.48550/arXiv.2606.03725',
       'title': 'Hou, Gao, Guo, Torsion-induced gauge structure in curved quantum waveguides',
       'versions_read': ['arXiv v1 (2026-06-02)', 'arXiv v2 (2026-09-02)'],
       'extraction_complete': False,
       'inaccessible_components': [{'component': 'Phys. Rev. A 114, 022216 version of record', 'reason': 'publisher site not reachable'}],
       'extraction_note': 'v2 fully enumerated: 28 items. Restatements are merged: (45) into I01; (46)–(48) into I03; (51)–(52) into I05; Appendix C into I22. The classical point-particle remark (L = mṡ²/2) and the qualitative §V.E/§VI discussion are excluded as non-mathematical.',
       'attribution': {'distinctiveness': 'Every matched object is established differential geometry or quantum mechanics (Frenet 1847/Serret 1851; Wilczek–Zee 1984; da Costa 1981; Călugăreanu 1959). Two items (I12, I18) match a combination of Reyes items (WZ connection with Frenet twist; RE holonomy shift with Frenet twist).',
                       'precedence': 'SOL 2025-10-27 (first commit 2025-05-05), PFF 2025-09-08/11-11 and RE 2025-11-11 precede v1 (2026-06-02).',
                       'antecedents': 'Takagi–Tanzawa (1992) and Clark–Bracken (1996) torsion-induced phases in twisted waveguides; Wilczek–Zee (1984); the paper cites da Costa and WZ.',
                       'citation': 'No citation of Reyes or WCT in v1 or v2 (full-text search).',
                       'transmission': 'None found.', 'status': 'attribution unresolved; no evidence of adoption beyond postdating'}}, I)
