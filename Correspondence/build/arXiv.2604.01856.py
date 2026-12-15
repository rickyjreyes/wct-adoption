import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
from record import item, search, write
P = 'arXiv:2604.01856'
B = 'Bridges.Correspondence.CurvedWire.'
S = 'External.Curvature.QuantumWiresSource.'
I = []
a = lambda *x, **k: I.append(item(P, len(I) + 1, *x, **k))
a('definition', '§II, Definition (Parametrized differentiable submanifold of Euclidean space)', 'M ⊂ ℝⁿ is a C^r m-manifold if every point has a C^r chart X: Q ⊂ ℝ^m → U ∩ M that is a homeomorphism onto its image with injective differential', 'NO_MATCH',
  search=search(r'submanifold', r'embedd', considered=['SOL:FS'], note='SOL treats smooth space curves only; no general submanifold definition.'), generic_overlap='Textbook definition.', distinctiveness='established')
a('definition', '§II, Definition (Degenerate submanifold, CPA) and degeneracy classes (i)–(iii)', 'Degenerate locus Ξ_{r,k}(M): points where the chart fails to be C^r or the differential loses rank; classes by type of failure (divergent curvature, kinks, rank loss)', 'NO_MATCH',
  search=search(r'degenerate (curve|submanifold)', r'singular curvature', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('equation', '§III.A, arc length s(q) = s₀ + ∫‖t‖ and eq. (Frenet-Serret)', 'Plane Frenet–Serret system d/ds(t, n) = [[0, κ], [−κ, 0]](t, n) in arc-length parametrisation; fundamental theorem: κ ∈ C⁰ determines the curve up to rigid motion', 'SPECIALIZATION', reyes=['SOL:FS'],
  relation='Proved: the plane system is exactly the SOL Frenet–Serret system with τ ≡ 0 and a constant binormal (plane_frenet_is_sol, an iff).',
  lean={'external': B + 'planeFrenet', 'reyes': 'WCT.Registry.frenetSerret', 'bridge': B + 'plane_frenet_is_sol'},
  generic_overlap='Textbook differential geometry (Frenet 1847, Serret 1851).', distinctiveness='established')
a('equation', '§III.A, γ(s) = γ₀ + ∫κ and eq. (turn_of_curve)', 'Tangent angle as integral curvature; turn of the curve γ(M) = ∫_J κ ds (Alexandrov)', 'STRUCTURAL_MATCH', reyes=['WCT:E11'],
  relation='Proved: the tangent direction e^{iγ} returns to its initial value over [a, b] iff ∫κ ∈ 2πℤ (turning_closure, from E11 via the fundamental theorem of calculus). Shared structure: integer quantisation of an accumulated angle. The paper never imposes closure; its example has turn π − π/8, which is not in 2πℤ (example_turn_not_closed).',
  assumptions=['γ differentiable with γ\' = κ on [a, b]', 'κ interval integrable'],
  lean={'external': B + 'example_turn_not_closed', 'reyes': 'WCT.Registry.e11_winding_integer', 'bridge': B + 'turning_closure'},
  generic_overlap='Hopf Umlaufsatz / rotation index of plane curves (textbook).', distinctiveness='established')
a('equation', '§III.A, normal neighbourhood Y(s, y) = X(s) + y n(s) and eq. (TangentialGleichung)', 'CPA reduction: iħ∂ₜχ = −(ħ²/2m)[∂ₛ² + κ²/4]χ; geometric potential V_geo = −ħ²κ²/(8m)', 'NO_MATCH',
  search=search(r'da Costa', r'geometric potential', r'confinement potential', considered=['SOL:helix', 'RE:I.1'], note='No da Costa potential in the corpus. SOL assigns a positive rest energy ħc⟨√(κ²+τ²)⟩, of opposite sign and different scaling (1/R versus −1/R²).'),
  lean={'external': S + 'eq15_units'}, generic_overlap='Jensen–Koppe (1971), da Costa (1981).', distinctiveness='established')
a('construction', '§III.B, eqs. (singularCurve)–(SingularTangent)', 'Curve regular except at q₀ = 0; κ ∈ L¹(J), |κ(s)| → ∞ as s → 0; V_geo ∈ H⁻¹(J) with primitive U_geo ∈ L²(J), U\' = V in the distributional sense', 'NO_MATCH',
  search=search(r'H\^\{?-1', r'distributional potential', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('definition', '§III.B (i)–(ii) and Appendix Definition (Admissible Regularization)', 'Pre-admissible: X_ε → X and κ_ε → κ pointwise off the degenerate locus; admissible: additionally the classical antiderivatives u_ε of v_ε = −κ_ε²/4 converge to u in L²(J)', 'NO_MATCH',
  search=search(r'regulari[sz]ation', r'L\^?2', considered=['D4:compact'], note='Corpus regularisations (D4 compactness, mollified fields) concern different functionals.'), distinctiveness='established')
a('result', '§III.B, sufficient condition', 'Bounded continuous κ_ε with ‖κ_ε − κ‖_{L¹} → 0 give a pre-admissible regularization (proved in Appendix A.1)', 'NO_MATCH',
  search=search(r'L\^?1', r'curvature', considered=['SOL:FS'], note='SOL has no convergence-of-curves statement.'), distinctiveness='established')
a('result', '§III.B, eq. (DesingularizedTangent) and domains', 'For each ε: self-adjoint H_ε on {φ ∈ H²(J): U₁φ = U₂φ = 0}, discrete spectrum, inf E_ε > −(ħ²/8m) sup κ_ε²', 'NO_MATCH',
  search=search(r'self-adjoint', r'Sturm', considered=['D4:lower'], note='D4:lower is a lower bound for a different (nonlinear) functional.'), distinctiveness='established')
a('result', '§III.B, quasi-derivative and operator L̂', 'χ^{[1]} = χ\' − u_geo χ, u_geo = (2m/ħ²)U_geo; L̂ = −(χ^{[1]})\' − u χ^{[1]} − u²χ = (2m/ħ²)Ĥ; singular self-adjoint domain with φ, φ^{[1]} ∈ W^{1,1} (Savchuk–Shkalikov)', 'NO_MATCH',
  search=search(r'quasi-derivative', considered=[], note='Not in the corpus.'),
  lean={'external': [B + 'quasi_derivative_form', B + 'quasi_potential_units']},
  rationale='Proved pointwise for twice differentiable χ and differentiable u: L̂χ = −χ\'\' + u\'χ, and u\' = −κ²/4 in the stated units, so L̂ is the operator of eq. (TangentialGleichung).', distinctiveness='established')
a('result', '§III.B, spectral convergence; Appendix Theorem (ConvergenceEigenfunctions)', 'If ‖u_ε − u‖_{L²} → 0: norm-resolvent convergence, |λ_ε^{l_n} − λ^n| ≤ C(n)‖u_ε − u‖_{L²}, eigenspace inclusion; at most two-fold degeneracy splitting', 'NO_MATCH',
  search=search(r'resolvent', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('result', 'Appendix A.1, Theorem (convergence of curves)', 'L¹ convergence of κ_ε with matched initial data at s = a gives pointwise convergence of the curves (Grönwall on the Frenet system)', 'NO_MATCH',
  search=search(r'Gr[oö]nwall', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('result', 'Appendix A.3, Theorem (pre-admissible but not admissible)', 'For a pre-admissible family, u_ε ↛ u in L² iff κ_ε² = κ̃_ε² + Δ_ε with κ̃ admissible and Δ_ε → 0 pointwise but ‖∫Δ_ε‖_{L²} ↛ 0', 'NO_MATCH',
  search=search(r'admissible', considered=[], note='Not in the corpus.'), distinctiveness='established')
a('construction', '§IV, example κ = K|s|^{−α}, α ∈ (0, 3/4), and eq. (25)', 'Arc length measured from the singular point in both directions; K = (1−α)(π−θ)/(|a|^{1−α} + |b|^{1−α}) fixed by the turn γ(M) = π − θ', 'NO_MATCH',
  search=search(r'opening angle', considered=['WCT:E11'], note='The turn π − θ is not quantised; no Reyes analogue of the power-law curvature.'),
  lean={'external': [S + 'totalTurning_eq', S + 'eq25_iff_total_turning', B + 'primitive_sq_exponent', B + 'example_turn_not_closed']},
  rationale='Proved: eq. (25) is equivalent to ∫κ = π − θ (eq25_iff_total_turning). The upper bound 3/4 is exactly square integrability of the primitive |s|^{1−2α} (primitive_sq_exponent).', distinctiveness='established')
a('result', '§IV, eq. (26), α = 1/2', 'V_geo = −(ħ²K²/8m)|s|^{−1} (attractive 1D Coulomb-like), U_geo = −(ħ²K²/8m) sgn(s) ln|s| + C; V_geo ∉ L¹(J)', 'NO_MATCH',
  search=search(r'Coulomb', r'ln', considered=[], note='Corpus Coulomb terms are 3D electrostatics, not a curvature-induced 1D potential.'),
  lean={'external': [S + 'Ugeo', S + 'Ugeo_odd_part', B + 'Vgeo_not_integrable']},
  rationale='Proved: c|s|^{−1} with c ≠ 0 is not interval integrable on (0, 5) (Vgeo_not_integrable). The printed U_geo has an h² where the potential has ħ² (typographical; the units of eq. (26) require ħ).', distinctiveness='established')
a('result', '§IV, eqs. (27)–(28) and the admissibility claim', 'κ_ε = K(|s| + ε)^{−α}; for α = 1/2, V_ε = −(ħ²K²/8m)(|s| + ε)^{−1}, U_ε = −(ħ²K²/8m) sgn(s) ln(|s| + ε) + C_ε; "It is easily verified that this is an admissible regularization"', 'NO_MATCH',
  search=search(r'regulari[sz]ation', considered=[], note='Not in the corpus.'),
  lean={'external': [S + 'printedU', S + 'printed_Ueps_not_continuous', S + 'antiderivative_odd_part', S + 'odd_part_gap_diverges']},
  rationale='Counterexample to the claim as stated: the printed U_ε is discontinuous at 0 for ε ≠ 1, so it is not a classical antiderivative (printed_Ueps_not_continuous); every classical antiderivative of V_ε has an odd part whose gap to the odd part of U_geo diverges at every s > 0 as ε → 0 (odd_part_gap_diverges), which rules out L² convergence (via a.e.-convergent subsequences; that measure-theoretic step is not formalised). Recorded as an observation about the source, not as evidence about any Reyes object.',
  distinctiveness='established')
a('result', '§IV, Figs. 1–5 (numerics)', 'm = m_e, J = (−5, 5) nm, θ = π/8, Dirichlet conditions: only the ground state becomes negative, extrapolated E₀ ≈ −4.59 meV; ground-state energy increases with opening angle and becomes positive', 'NO_MATCH',
  search=search(r'bound state', r'bend', considered=['D4:binding'], note='D4:binding concerns a nonlinear soliton binding energy, not a bend-induced linear bound state.'), distinctiveness='established')
a('remark', '§IV and §V, interpretation', 'For J = ℝ the negative state is a geometrically induced bound state (Exner–Šeba, Goldstone–Jaffe for regular bends); scattering continuum for E > 0; extension to correlated 1D systems left open', 'NO_MATCH',
  search=search(r'bound state', r'quantum wire', considered=[], note='Not in the corpus.'), generic_overlap='Exner–Šeba (1989), Goldstone–Jaffe (1992).', distinctiveness='established')
write({'pid': P, 'permanent_id': '10.1103/rt1z-yf5j', 'doi': '10.1103/rt1z-yf5j', 'preprint': 'arXiv:2604.01856v1', 'requested_case': '#8 (inventory physics rank 8; supplied label "Post-date convergence; potential adoption (unverified)"; related claim WCT-CORE-001)', 'track': 'WCT',
       'title': 'Bergmann, Schwager, Berakdar, Curvature-induced bound states in quantum wires',
       'versions_read': ['arXiv v1 TeX source (main.tex, 971 lines) and bibliography'],
       'version_note': 'The published Phys. Rev. version (doi:10.1103/rt1z-yf5j) could not be retrieved; it was not compared.',
       'extraction_complete': True,
       'extraction_note': 'Complete v1 enumerated at statement level: 18 items covering both definitions, every labelled equation, the three appendix theorems, the admissibility definition, and the numerics.',
       'attribution': {'distinctiveness': 'The only overlaps are textbook: plane Frenet–Serret (a special case of SOL) and the integer quantisation of an accumulated angle (E11 shape). The paper\'s substance (CPA geometric potential, singular Sturm–Liouville theory, admissible regularisations) has no Reyes counterpart; SOL\'s curvature energy has the opposite sign and a different scaling.',
                       'precedence': 'SOL (original release 2025-10-27) and WCT E11 precede v1 (April 2026). Precedence is not evidence of transmission.',
                       'antecedents': 'Cited: Jensen–Koppe, da Costa, Maraner, Schuster–Jaffe, Exner–Šeba, Goldstone–Jaffe, Savchuk–Shkalikov, Alexandrov.',
                       'citation': 'No citation of Reyes, WCT or SOL (TeX source and bibliography, 10 entries, checked).',
                       'transmission': 'None found.',
                       'status': 'Supplied "potential adoption (unverified)" label retained as inventory label; matches are established mathematics; attribution unresolved'}}, I)
