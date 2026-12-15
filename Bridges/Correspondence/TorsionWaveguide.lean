import Mathlib
import WCT.Registry
import External.Adoption.TorsionGaugeWaveguide

/-! # Correspondence bridges: Hou, Gao, Guo, arXiv 2606.03725 v2 (Phys. Rev. A 114, 022216)

"Torsion-induced gauge structure in curved quantum waveguides". Item record:
`Correspondence/papers/arXiv.2606.03725.json`.

The external objects are defined here in the paper's own variables (eq. numbers of v2). The
Reyes objects are the transcriptions in `WCT.Registry`:
* SOL, "Emergence of Effective Mass: Solenoidal Topology of Vibrational Energy" (2025-10-27);
* PFF, "Phase-Flux Field" (2025-11-11);
* RE, "Rest Energy from Density-Weighted Loop Curvature" (2025-11-11).

Each bridge theorem relates an independently defined external object to a Reyes object. -/

noncomputable section

namespace Bridges.Correspondence.TorsionWaveguide

open WCT.Registry

/-! ## Frenet–Serret (item I01) -/

/-- Ext. eq. (1): the Frenet–Serret coefficient matrix acting on `(T, N, B)`. -/
def frenetMatrix (k t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![0, k, 0; -k, 0, t; 0, -t, 0]

/-- Ext. eq. (1) in matrix form: `d/ds F_i = Σ_j M_ij F_j`. -/
def frenetMatrixForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Fin 3 → ℝ → E) (κ τ : ℝ → ℝ) : Prop :=
  ∀ s (i : Fin 3), HasDerivAt (F i) (∑ j, frenetMatrix (κ s) (τ s) i j • F j s) s

/-- I01, EXACT_MATCH with SOL eqs. (4)–(7): the matrix form (1) is the component form. -/
theorem frenet_matrix_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T N B : ℝ → E) (κ τ : ℝ → ℝ) :
    frenetMatrixForm ![T, N, B] κ τ ↔ frenetSerret T N B κ τ := by
  constructor
  · intro h s
    refine ⟨?_, ?_, ?_⟩
    · simpa [Fin.sum_univ_three, frenetMatrix] using h s 0
    · simpa [Fin.sum_univ_three, frenetMatrix] using h s 1
    · simpa [Fin.sum_univ_three, frenetMatrix] using h s 2
  · intro h s i
    obtain ⟨h0, h1, h2⟩ := h s
    fin_cases i
    · simpa [Fin.sum_univ_three, frenetMatrix] using h0
    · simpa [Fin.sum_univ_three, frenetMatrix] using h1
    · simpa [Fin.sum_univ_three, frenetMatrix] using h2

/-! ## Torsion formula on the helix (item I02, external formalisation; I14 support) -/

/-- Ext. §II: `τ = (ṙ × r̈)·r⃛ / |ṙ × r̈|²`, written out in Cartesian components. -/
noncomputable def torsionFormula (r1 r2 r3 a1 a2 a3 j1 j2 j3 : ℝ) : ℝ :=
  ((r2 * a3 - r3 * a2) * j1 + (r3 * a1 - r1 * a3) * j2 + (r1 * a2 - r2 * a1) * j3) /
    ((r2 * a3 - r3 * a2) ^ 2 + (r3 * a1 - r1 * a3) ^ 2 + (r1 * a2 - r2 * a1) ^ 2)

/-- The torsion formula on the helix `(R cos φ, R sin φ, bφ)` (any parameter) gives SOL's
`τ = b/(R² + b²)`, for `R ≠ 0`. -/
theorem torsion_formula_on_helix (R b φ : ℝ) (hR : R ≠ 0) :
    torsionFormula (-R * Real.sin φ) (R * Real.cos φ) b (-R * Real.cos φ) (-R * Real.sin φ) 0
      (R * Real.sin φ) (-R * Real.cos φ) 0 = helixTau R b := by
  unfold torsionFormula helixTau
  have hs := Real.sin_sq_add_cos_sq φ
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
  have key : ∀ Nm D : ℝ, Nm = b * R ^ 2 → D = R ^ 2 * (R ^ 2 + b ^ 2) →
      Nm / D = b / (R ^ 2 + b ^ 2) := by
    intro Nm D h1 h2
    rw [h1, h2, mul_comm (R ^ 2) (R ^ 2 + b ^ 2)]
    exact mul_div_mul_right b (R ^ 2 + b ^ 2) hR2
  apply key
  · linear_combination b * R ^ 2 * hs
  · linear_combination (b ^ 2 * R ^ 2 + R ^ 4 * (Real.sin φ ^ 2 + Real.cos φ ^ 2 + 1)) * hs

/-! ## Normal-bundle connection (items I03, I05) -/

/-- Ext. eqs. (4)–(5), and (47)–(48) for the rod: components of `∇⊥_s ξ` in `(N, B)`. -/
def normalConn (τ ξ1 ξ2 dξ1 dξ2 : ℝ) : ℝ × ℝ := (dξ1 - τ * ξ2, dξ2 + τ * ξ1)

/-- I03, PARTIAL_MATCH with RE eq. (3.8). On the unit section `ξ = (cos φ, sin φ)`, the normal
connection (4) is the RE covariant phase derivative with `q = 0`, spin `s = 1` and pulled-back
connection `Ω·t = −τ`: `∇⊥ξ = (D_sφ)(−sin φ, cos φ)`. -/
theorem normal_connection_unit_section (τ φ dφ hbar : ℝ) :
    normalConn τ (Real.cos φ) (Real.sin φ) (-(Real.sin φ) * dφ) (Real.cos φ * dφ) =
      (covDeriv 0 hbar 0 1 (-τ) dφ * -(Real.sin φ), covDeriv 0 hbar 0 1 (-τ) dφ * Real.cos φ) := by
  unfold normalConn covDeriv
  rw [Prod.mk.injEq]
  constructor <;> ring

/-- I03: the unit section is parallel iff the RE covariant derivative vanishes. -/
theorem unit_section_parallel_iff (τ φ dφ hbar : ℝ) :
    normalConn τ (Real.cos φ) (Real.sin φ) (-(Real.sin φ) * dφ) (Real.cos φ * dφ) = (0, 0) ↔
      covDeriv 0 hbar 0 1 (-τ) dφ = 0 := by
  rw [normal_connection_unit_section, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have hs := Real.sin_sq_add_cos_sq φ
    linear_combination (-(Real.sin φ)) * h1 + Real.cos φ * h2 -
      covDeriv 0 hbar 0 1 (-τ) dφ * hs
  · intro h
    rw [h]
    exact ⟨by ring, by ring⟩

/-- I05: parallel transport for (4) rotates the components by the twist angle `Θ` (`Θ' = τ`):
`ξ(s) = R(−Θ(s)) ξ(0)` solves `∇⊥ξ = 0`. -/
theorem parallel_transport_rotates_by_twist (τ Θ : ℝ → ℝ) (hΘ : ∀ s, HasDerivAt Θ (τ s) s)
    (c1 c2 s : ℝ) :
    HasDerivAt (fun s => c1 * Real.cos (Θ s) + c2 * Real.sin (Θ s))
        (τ s * (-c1 * Real.sin (Θ s) + c2 * Real.cos (Θ s))) s ∧
      HasDerivAt (fun s => -c1 * Real.sin (Θ s) + c2 * Real.cos (Θ s))
        (τ s * (-c1 * Real.cos (Θ s) - c2 * Real.sin (Θ s))) s ∧
      normalConn (τ s) (c1 * Real.cos (Θ s) + c2 * Real.sin (Θ s))
        (-c1 * Real.sin (Θ s) + c2 * Real.cos (Θ s))
        (τ s * (-c1 * Real.sin (Θ s) + c2 * Real.cos (Θ s)))
        (τ s * (-c1 * Real.cos (Θ s) - c2 * Real.sin (Θ s))) = (0, 0) := by
  have hc := (hΘ s).cos
  have hs := (hΘ s).sin
  refine ⟨?_, ?_, ?_⟩
  · exact ((hc.const_mul c1).add (hs.const_mul c2)).congr_deriv (by ring)
  · exact ((hs.const_mul (-c1)).add (hc.const_mul c2)).congr_deriv (by ring)
  · unfold normalConn
    rw [Prod.mk.injEq]
    constructor <;> ring

/-- I05, EQUIVALENT_MATCH with SOL eq. (12): the rotation angle of parallel transport is
SOL's Frenet twist angle `Θ(s) = ∫₀ˢ τ`. -/
theorem parallel_transport_rotates_by_reyes_twist (τ : ℝ → ℝ) (hτ : Continuous τ)
    (c1 c2 s : ℝ) :
    normalConn (τ s) (c1 * Real.cos (twistAngle τ s) + c2 * Real.sin (twistAngle τ s))
        (-c1 * Real.sin (twistAngle τ s) + c2 * Real.cos (twistAngle τ s))
        (τ s * (-c1 * Real.sin (twistAngle τ s) + c2 * Real.cos (twistAngle τ s)))
        (τ s * (-c1 * Real.cos (twistAngle τ s) - c2 * Real.sin (twistAngle τ s))) = (0, 0) ∧
      HasDerivAt (fun s => c1 * Real.cos (twistAngle τ s) + c2 * Real.sin (twistAngle τ s))
        (τ s * (-c1 * Real.sin (twistAngle τ s) + c2 * Real.cos (twistAngle τ s))) s := by
  obtain ⟨h1, -, h3⟩ :=
    parallel_transport_rotates_by_twist τ (twistAngle τ) (twistAngle_hasDerivAt τ hτ) c1 c2 s
  exact ⟨h3, h1⟩

/-! ## Tube metric (item I07, external formalisation) -/

/-- Ext. eq. (13): the metric of the tube coordinates `(s, u, v)`. -/
def tubeMetric (κ τ u v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(1 - κ * u) ^ 2 + τ ^ 2 * (u ^ 2 + v ^ 2), -τ * v, τ * u; -τ * v, 1, 0; τ * u, 0, 1]

/-- Eq. (14) is exact: `det g = (1 − κu)²`, so `√g = |1 − κu|` with no `O(u², v²)` remainder. -/
theorem tube_metric_det (κ τ u v : ℝ) : (tubeMetric κ τ u v).det = (1 - κ * u) ^ 2 := by
  rw [Matrix.det_fin_three]
  simp [tubeMetric]
  ring

/-! ## Wilczek–Zee connection (items I09, I11, I12, I28) -/

/-- Ext. eq. (25): `(A_s)_ab = iħ⟨χ_a|∂_sχ_b⟩_⊥`. -/
def wzExternal {V : Type*} (hbar : ℝ) (ip : V → V → ℂ) (χ dχ : Fin 2 → ℝ → V)
    (a b : Fin 2) (s : ℝ) : ℂ :=
  Complex.I * hbar * ip (χ a s) (dχ b s)

/-- I11, EQUIVALENT_MATCH with PFF App. N: eq. (25) is `ħ` times PFF's Wilczek–Zee connection
with slow variable `X = s` and the transverse inner product. -/
theorem wz_external_eq_hbar_pff {V : Type*} (hbar : ℝ) (ip : V → V → ℂ) (χ dχ : Fin 2 → ℝ → V)
    (a b : Fin 2) (s : ℝ) :
    wzExternal hbar ip χ dχ a b s = hbar * wzConnection ip χ dχ a b s := by
  unfold wzExternal wzConnection
  ring

/-- Ext. eq. (28): Pauli `σ_y`. -/
def sigmaY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- I12, eqs. (26)–(27): an orthonormal doublet co-rotating at rate `τ`
(`χ₁' = τχ₂`, `χ₂' = −τχ₁`) has connection entries `⟨χ₁|χ₂'⟩ = −τ`, `⟨χ₂|χ₁'⟩ = τ` and zero
diagonal. -/
theorem corotating_entries {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (χ1 χ2 : V) (τ : ℝ) (h11 : (inner χ1 (χ1) : ℝ) = 1) (h22 : (inner χ2 (χ2) : ℝ) = 1) (h12 : (inner χ1 (χ2) : ℝ) = 0) :
    (inner χ1 (τ • χ2) : ℝ) = 0 ∧ (inner χ1 ((-τ) • χ1) : ℝ) = -τ ∧ (inner χ2 (τ • χ2) : ℝ) = τ ∧
      (inner χ2 ((-τ) • χ1) : ℝ) = 0 := by
  have h21 : (inner χ2 (χ1) : ℝ) = 0 := by rw [real_inner_comm]; exact h12
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [inner_smul_right, h11, h22, h12, h21]

/-- I12, eq. (28): with those entries the connection (25) is `A_s = ħτσ_y` entrywise
(`iħ·⟨χ_a|∂_sχ_b⟩ = ħτ (σ_y)_ab`). The order `(a, b)` is `(1,1), (1,2), (2,1), (2,2)`. -/
theorem corotating_connection_is_sigmaY (hbar τ : ℝ) :
    Complex.I * hbar * ((0 : ℝ) : ℂ) = hbar * τ * sigmaY 0 0 ∧
      Complex.I * hbar * ((-τ : ℝ) : ℂ) = hbar * τ * sigmaY 0 1 ∧
      Complex.I * hbar * ((τ : ℝ) : ℂ) = hbar * τ * sigmaY 1 0 ∧
      Complex.I * hbar * ((0 : ℝ) : ℂ) = hbar * τ * sigmaY 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [sigmaY] <;> ring

/-- I28 (and I09), STRUCTURAL_MATCH with PFF eq. (35): projecting `∂_s` of the degenerate-mode
expansion `Ψ = ψ₁χ₁ + ψ₂χ₂` (eq. (19)) onto `χ₁` gives the covariant derivative
`∂_sψ₁ + Σ_b Γ_{1b} ψ_b` with `Γ_ab = ⟨χ_a|∂_sχ_b⟩` (eqs. (B6)–(B7)). -/
theorem projection_gives_covariant_derivative {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (ψ1 ψ2 : ℝ → ℝ) (χ1 χ2 : ℝ → V) (s dψ1 dψ2 : ℝ) (dχ1 dχ2 : V)
    (hψ1 : HasDerivAt ψ1 dψ1 s) (hψ2 : HasDerivAt ψ2 dψ2 s) (hχ1 : HasDerivAt χ1 dχ1 s)
    (hχ2 : HasDerivAt χ2 dχ2 s) (h11 : (inner (χ1 s) (χ1 s) : ℝ) = 1) (h12 : (inner (χ1 s) (χ2 s) : ℝ) = 0) :
    ∃ D, HasDerivAt (fun t => ψ1 t • χ1 t + ψ2 t • χ2 t) D s ∧
      (inner (χ1 s) (D) : ℝ) = dψ1 + ψ1 s * (inner (χ1 s) (dχ1) : ℝ) + ψ2 s * (inner (χ1 s) (dχ2) : ℝ) := by
  refine ⟨_, (hψ1.smul hχ1).add (hψ2.smul hχ2), ?_⟩
  simp only [inner_add_right, inner_smul_right, h11, h12]
  ring

/-! ## Helix spectrum (items I13–I16) -/

/-- `σ_y` eigenvector `|+⟩_y = (1, i)`. -/
def vPlus : Fin 2 → ℂ := ![1, Complex.I]

/-- `σ_y` eigenvector `|−⟩_y = (1, −i)`. -/
def vMinus : Fin 2 → ℂ := ![1, -Complex.I]

theorem sigmaY_vPlus : sigmaY.mulVec vPlus = vPlus := by
  funext i
  fin_cases i <;> simp [sigmaY, vPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem sigmaY_vMinus : sigmaY.mulVec vMinus = -vMinus := by
  funext i
  fin_cases i <;> simp [sigmaY, vMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- I13, PARTIAL_MATCH with PFF eq. (35): the PFF covariant symbol with `A = τσ_y` (eq. (36),
`A_s/ħ`) acts on the helicity channels as `i(k ∓ τ)`. -/
theorem pff_symbol_helicity_channels (k τ : ℂ) :
    pffCovSymbol (τ • sigmaY) k vPlus = (Complex.I * (k - τ)) • vPlus ∧
      pffCovSymbol (τ • sigmaY) k vMinus = (Complex.I * (k + τ)) • vMinus := by
  constructor
  · funext i
    have h := congrFun sigmaY_vPlus i
    simp only [pffCovSymbol, Matrix.smul_mulVec_assoc, Pi.smul_apply, smul_eq_mul, h]
    ring
  · funext i
    have h := congrFun sigmaY_vMinus i
    simp only [pffCovSymbol, Matrix.smul_mulVec_assoc, Pi.smul_apply, smul_eq_mul, h,
      Pi.neg_apply]
    ring

/-- Ext. eq. (37): `E_s(k) = (ħ²/2m)(k − sτ)² − ħ²κ²/(8m)`, `s = ±1` the helicity. -/
noncomputable def helixBand (hbar m κ τ s k : ℝ) : ℝ :=
  hbar ^ 2 / (2 * m) * (k - s * τ) ^ 2 - hbar ^ 2 * κ ^ 2 / (8 * m)

/-- I15, PARTIAL_MATCH with RE (F.1), (I.1): the kinetic part of (37) is `P²/2m` with RE's
`P = ħk_eff` and `k_eff` the RE covariant wavenumber `k − sτ` (`q = 0`, `Ω·t = τ`). -/
theorem helix_band_is_re_momentum (hbar m κ τ s k : ℝ) :
    helixBand hbar m κ τ s k =
      (reMomentum hbar (covDeriv 0 1 0 s τ k) 1) ^ 2 / (2 * m) - hbar ^ 2 * κ ^ 2 / (8 * m) := by
  unfold helixBand reMomentum covDeriv
  ring

/-- I16, eq. (38): `v_s = (1/ħ) dE_s/dk = P/m` with RE's `P`. -/
theorem helix_group_velocity (hbar m κ τ s k : ℝ) :
    HasDerivAt (fun k => helixBand hbar m κ τ s k)
      (hbar * (reMomentum hbar (covDeriv 0 1 0 s τ k) 1 / m)) k := by
  have hf : (fun k => helixBand hbar m κ τ s k) =
      fun x => hbar ^ 2 / (2 * m) * (x - s * τ) ^ 2 - hbar ^ 2 * κ ^ 2 / (8 * m) := rfl
  rw [hf]
  have h := ((((hasDerivAt_id k).sub_const (s * τ)).pow 2).const_mul (hbar ^ 2 / (2 * m))).sub_const
    (hbar ^ 2 * κ ^ 2 / (8 * m))
  refine h.congr_deriv ?_
  unfold reMomentum covDeriv
  simp only [id, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-! ## Holonomy and winding (items I18, I19, I23, I24) -/

/-- Ext. eq. (41): `U(L) = cos(τL) I + i sin(τL) σ_y`, as a function of `θ = τL`. -/
noncomputable def holonomyU (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos θ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Complex.I * Real.sin θ) • sigmaY

/-- I18: `U` multiplies `|±⟩_y` by `e^{±iθ}`. -/
theorem holonomy_on_channels (θ : ℝ) :
    (holonomyU θ).mulVec vPlus = Complex.exp (θ * Complex.I) • vPlus ∧
      (holonomyU θ).mulVec vMinus = Complex.exp (-θ * Complex.I) • vMinus := by
  constructor
  · rw [holonomyU, Matrix.add_mulVec, Matrix.smul_mulVec_assoc, Matrix.smul_mulVec_assoc,
      Matrix.one_mulVec, sigmaY_vPlus, ← add_smul, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    congr 1
    ring
  · rw [holonomyU, Matrix.add_mulVec, Matrix.smul_mulVec_assoc, Matrix.smul_mulVec_assoc,
      Matrix.one_mulVec, sigmaY_vMinus, smul_neg, ← sub_eq_add_neg, ← sub_smul,
      Complex.exp_mul_I, ← Complex.ofReal_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    congr 1
    push_cast
    ring

/-- SOL twist number for constant torsion: `Tw = τL/(2π)`, the external `ν` of eq. (42). -/
theorem twistNumber_const (τ L : ℝ) : twistNumber (fun _ => τ) L = τ * L / (2 * Real.pi) := by
  unfold twistNumber twistAngle
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- I18, SPECIALIZATION of RE eq. (3.9): the channel phase `sτL` is RE's holonomy shift
`2π·sΓ_s` with `Γ_s = Tw = τL/2π` (the holonomy index with `ℓ = 0`, `Φ = 0`). -/
theorem channel_phase_is_re_holonomy (τ L s : ℝ) :
    s * (τ * L) = 2 * Real.pi * holonomyIndex 0 0 1 s (twistNumber (fun _ => τ) L) := by
  rw [twistNumber_const]
  unfold holonomyIndex
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  first | (field_simp; done) | (field_simp; ring)

/-- I19, eq. (42): `U = I` (`cos 2πν = 1`, `sin 2πν = 0`) iff `ν ∈ ℤ`. -/
theorem holonomy_trivial_iff (ν : ℝ) :
    (Real.cos (2 * Real.pi * ν) = 1 ∧ Real.sin (2 * Real.pi * ν) = 0) ↔ ∃ n : ℤ, ν = n := by
  constructor
  · rintro ⟨hc, -⟩
    obtain ⟨n, hn⟩ := Real.cos_eq_one_iff _ |>.mp hc
    refine ⟨n, ?_⟩
    have hp : 2 * Real.pi ≠ 0 := by positivity
    have : (2 * Real.pi) * (ν - n) = 0 := by linear_combination -hn
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hp
    · linarith
  · rintro ⟨n, rfl⟩
    constructor
    · rw [show 2 * Real.pi * (n : ℝ) = (n : ℝ) * (2 * Real.pi) by ring]
      exact Real.cos_int_mul_two_pi n
    · rw [show 2 * Real.pi * (n : ℝ) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi _

/-- I19 with SOL eq. (13): under SOL's half-twist closure `∮τ = π (mod 2π)`, i.e.
`ν = n + 1/2`, the external holonomy is `U = −I`. -/
theorem half_twist_holonomy (n : ℤ) :
    Real.cos (2 * Real.pi * (n + 1 / 2)) = -1 ∧ Real.sin (2 * Real.pi * (n + 1 / 2)) = 0 := by
  have e : 2 * Real.pi * ((n : ℝ) + 1 / 2) = (n : ℝ) * (2 * Real.pi) + Real.pi := by ring
  rw [e, Real.cos_add_pi, Real.sin_add_pi, Real.cos_int_mul_two_pi]
  refine ⟨rfl, ?_⟩
  rw [show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_int_mul_pi]
  simp

/-- I24, SPECIALIZATION of SOL eq. (12) on SOL's helix: the twist per turn is
`τ L_turn = 2πb/√(r² + b²)` (eq. (53), `= 2π cos α`). -/
theorem helix_turn_twist (r b : ℝ) (hr : 0 < r ^ 2 + b ^ 2) :
    helixTau r b * helixTurnLength r b = 2 * Real.pi * b / Real.sqrt (r ^ 2 + b ^ 2) := by
  unfold helixTau helixTurnLength
  have hq : Real.sqrt (r ^ 2 + b ^ 2) ^ 2 = r ^ 2 + b ^ 2 := Real.sq_sqrt hr.le
  have hq0 : Real.sqrt (r ^ 2 + b ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hne : r ^ 2 + b ^ 2 ≠ 0 := hr.ne'
  rw [eq_div_iff hq0]
  calc b / (r ^ 2 + b ^ 2) * (2 * Real.pi * Real.sqrt (r ^ 2 + b ^ 2)) * Real.sqrt (r ^ 2 + b ^ 2)
      = b / (r ^ 2 + b ^ 2) * (2 * Real.pi) * Real.sqrt (r ^ 2 + b ^ 2) ^ 2 := by ring
    _ = 2 * Real.pi * b := by rw [hq]; field_simp; ring

/-- I23: the twist number of a helix is not quantised. The one-turn helix `r = √3`, `b = 1`
has `Tw = ν = 1/2`. -/
theorem helix_twist_half :
    twistNumber (fun _ => helixTau (Real.sqrt 3) 1) (helixTurnLength (Real.sqrt 3) 1) = 1 / 2 := by
  rw [twistNumber_const]
  unfold helixTau helixTurnLength
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : Real.sqrt (3 + 1 ^ 2) = 2 := by
    rw [show (3 : ℝ) + 1 ^ 2 = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h3, h4]
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  first | (field_simp; done) | (field_simp; ring)

/-- I23: `1/2` is not an integer, so the twist number is not a topological integer. -/
theorem half_not_integer : ¬ ∃ n : ℤ, (1 / 2 : ℝ) = n := by
  rintro ⟨n, hn⟩
  have h : ((2 * n : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h' : (2 * n : ℤ) = 1 := by exact_mod_cast h
  omega

/-! ## Helix curvature and torsion (item I14) -/

/-- I14, EXACT_MATCH with SOL App. A.1: eq. (34) `κ = R/ρ²`, `τ = (P/2π)/ρ²` with
`ρ = √(R² + (P/2π)²)` is SOL's `κ = r/(r²+b²)`, `τ = b/(r²+b²)` under `r = R`, `b = P/2π`. -/
theorem helix_curvature_torsion_match (R c : ℝ) :
    R / Real.sqrt (R ^ 2 + c ^ 2) ^ 2 = helixKappa R c ∧
      c / Real.sqrt (R ^ 2 + c ^ 2) ^ 2 = helixTau R c := by
  have h : Real.sqrt (R ^ 2 + c ^ 2) ^ 2 = R ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  rw [helixKappa, helixTau, h]
  exact ⟨rfl, rfl⟩

/-! ## Classical-wave analogues (items I20, I21, I22, I26) -/

/-- I20, PARTIAL_MATCH with E49: eq. (44) for `φ ∝ e^{iks}`, `ω² = c²k² − c²κ²/4`, is the E49
gap law with `λ = k²` and `Δ⋆_ω = −c²κ²/4`. -/
theorem acoustic_duct_is_gap_law (c k κ : ℝ) :
    c ^ 2 * k ^ 2 - c ^ 2 * κ ^ 2 / 4 = gapOmegaSq c (k ^ 2) (-(c ^ 2 * κ ^ 2 / 4)) := by
  unfold gapOmegaSq
  ring

/-- I20, obstruction: the duct gap is negative, so E49 assigns no real effective mass when the
duct bends (`κ ≠ 0`). -/
theorem acoustic_gap_has_no_e49_mass (hbar c κ : ℝ) (hh : hbar ≠ 0) (hc : c ≠ 0) (hκ : κ ≠ 0) :
    ¬ ∃ m : ℝ, ∀ lam, gapOmegaSq c lam (-(c ^ 2 * κ ^ 2 / 4)) = kgOmegaSq hbar c lam m := by
  rintro ⟨m, hm⟩
  have h := (e49_mass_gap hbar c _ m hh hc).mp hm
  have hb : 0 < hbar ^ 2 := lt_of_le_of_ne (sq_nonneg hbar) (Ne.symm (pow_ne_zero 2 hh))
  have hc4 : 0 < c ^ 4 := lt_of_le_of_ne (by positivity) (Ne.symm (pow_ne_zero 4 hc))
  have hc2 : 0 < c ^ 2 := lt_of_le_of_ne (sq_nonneg c) (Ne.symm (pow_ne_zero 2 hc))
  have hk2 : 0 < κ ^ 2 := lt_of_le_of_ne (sq_nonneg κ) (Ne.symm (pow_ne_zero 2 hκ))
  have h1 : 0 < hbar ^ 2 / c ^ 4 := div_pos hb hc4
  have h2 : 0 < c ^ 2 * κ ^ 2 / 4 := div_pos (mul_pos hc2 hk2) (by norm_num)
  have h3 : hbar ^ 2 / c ^ 4 * -(c ^ 2 * κ ^ 2 / 4) < 0 := mul_neg_of_pos_of_neg h1 (by linarith)
  nlinarith [sq_nonneg m]

/-- I22 (with App. C), PARTIAL_MATCH with RE (F.1): on a helicity channel `D_s` acts as
`i(k − sτ)`, with `k − sτ` RE's covariant wavenumber, and `[i(k − sτ)]⁴ = (k − sτ)⁴`
(eq. (C7)–(C8)). -/
theorem rod_channel_symbol (k τ s : ℝ) :
    (Complex.I * ((covDeriv 0 1 0 s τ k : ℝ) : ℂ)) ^ 4 = (((k - s * τ) ^ 4 : ℝ) : ℂ) := by
  have hI : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]
    norm_num
  rw [mul_pow, hI, one_mul]
  unfold covDeriv
  push_cast
  ring

/-- I22, eq. (50)/(C9): `ρAω² = EI(k − sτ)⁴` with `ω ≥ 0` gives `ω = √(EI/ρA)(k − sτ)²`. -/
theorem rod_dispersion (a ω x : ℝ) (ha : 0 ≤ a) (hω : 0 ≤ ω) (h : ω ^ 2 = a * x ^ 4) :
    ω = Real.sqrt a * x ^ 2 := by
  rw [← Real.sqrt_sq hω, h, Real.sqrt_mul ha, show x ^ 4 = (x ^ 2) ^ 2 by ring,
    Real.sqrt_sq (sq_nonneg x)]

/-- I26, eq. (56): group velocity of `ω = √a k²` is `2√a k`. -/
theorem rod_group_velocity (a k : ℝ) :
    HasDerivAt (fun k => Real.sqrt a * k ^ 2) (2 * Real.sqrt a * k) k := by
  have h := ((hasDerivAt_id k).pow 2).const_mul (Real.sqrt a)
  refine h.congr_deriv ?_
  simp only [id, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

end Bridges.Correspondence.TorsionWaveguide

end
