import Mathlib

/-! # Swift–Hohenberg-family publications (priority investigation 1, batch 4)

* Hilder, Jansen, arXiv 2604.09530 v1 (2026-04-10): eq. (1.1)
  `∂ₜu = −(1+Δ)²u + μu + N(u, …)` on `ℝ²`; Turing instability at `μ = 0` with `k_c = 1`; hexagonal
  lattice resonance `k₁ + k₂ + k₃ = 0`, `|kⱼ| = 1`, `|kⱼ + kₗ| = 1` (Assumption B).
* Xie, Wu, Xie, arXiv 2612.04282 v1 (2026-12-02): eq. (1.2)
  `F(u, μ) = −(1+Δ)²u − μu + (8/5)u² − u³`; "a Fourier mode grows at rate `r − (1−|ξ|²)²`".
* van den Berg, Blanco, arXiv 2611.12826 v1 (2026-11-09): eq. (1.1)
  `∂ₜu = −F(u)`, `F(u) = (I+Δ)²u + μu − γu² + u³`, the `L²` gradient of the energy (1.2), whose
  local density is `½((I+Δ)u)² + (μ/2)u² − (γ/3)u³ + (1/4)u⁴`; translation zero modes.
* Vladimirov, arXiv 2611.05305 v1 (2026-11-03): coupled Lugiato–Lefever equations (1)–(2) with
  third-order dispersion `d ∂ξξξ A`; TOD breaks the reflection symmetry.

Reyes counterparts are bridged in `Bridges.Correspondence.SwiftHohenbergFamilyBridge`. -/

namespace External.Patterns.SwiftHohenbergFamily


/-! ## 2604.09530 / 2612.04282: linear growth rate and Turing onset -/

/-- Linear growth rate of `−(1+Δ)² + μ` on `e^{ik·x}`, written in `|k|`. -/
noncomputable def turingGrowth (μ k : ℝ) : ℝ := μ - (1 - k ^ 2) ^ 2

/-- Turing onset: some mode grows iff `μ > 0`. -/
theorem turing_onset (μ : ℝ) : (∃ k : ℝ, 0 < turingGrowth μ k) ↔ 0 < μ := by
  unfold turingGrowth
  constructor
  · rintro ⟨k, hk⟩; nlinarith [sq_nonneg (1 - k ^ 2)]
  · intro h; exact ⟨1, by norm_num [h]⟩

/-- At onset `μ = 0` the neutral modes are exactly `|k| = k_c = 1`. -/
theorem critical_wavenumber (k : ℝ) : turingGrowth 0 k ≤ 0 ∧ (turingGrowth 0 k = 0 ↔ k ^ 2 = 1) := by
  unfold turingGrowth
  refine ⟨by nlinarith [sq_nonneg (1 - k ^ 2)], ?_⟩
  constructor
  · intro h
    have : (1 - k ^ 2) ^ 2 = 0 := by linarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  · intro h; rw [h]; ring

/-- Hexagonal critical modes `k₁ = (1,0)`, `k₂ = (−1/2, √3/2)`, `k₃ = (−1/2, −√3/2)`. -/
noncomputable def k1 : ℝ × ℝ := (1, 0)
noncomputable def k2 : ℝ × ℝ := (-1 / 2, Real.sqrt 3 / 2)
noncomputable def k3 : ℝ × ℝ := (-1 / 2, -(Real.sqrt 3 / 2))

noncomputable def nsq (v : ℝ × ℝ) : ℝ := v.1 ^ 2 + v.2 ^ 2

/-- §1.1: the hexagonal lattice is resonant: `k₁ + k₂ + k₃ = 0`, `|kⱼ| = 1`, and `|kⱼ + kₗ| = 1`
for `j ≠ l` (so quadratic interactions of critical modes land on critical modes, which
Assumption B controls). -/
theorem hex_resonance :
    k1 + k2 + k3 = 0 ∧ nsq k1 = 1 ∧ nsq k2 = 1 ∧ nsq k3 = 1 ∧
      nsq (k1 + k2) = 1 ∧ nsq (k1 + k3) = 1 ∧ nsq (k2 + k3) = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [k1, k2, k3, Prod.mk_add_mk]
    ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> ring
  all_goals simp only [nsq, k1, k2, k3, Prod.fst_add, Prod.snd_add]
  all_goals nlinarith [h3]

/-! ## 2611.12826: gradient structure and zero modes -/

/-- 2611.12826 eq. (1.2): the local part of `F` is the derivative of the local energy density
`(μ/2)u² − (γ/3)u³ + (1/4)u⁴`. -/
theorem local_gradient (μ γ u : ℝ) :
    HasDerivAt (fun v : ℝ => μ / 2 * v ^ 2 - γ / 3 * v ^ 3 + 1 / 4 * v ^ 4)
      (μ * u - γ * u ^ 2 + u ^ 3) u := by
  have h := ((((hasDerivAt_pow 2 u).const_mul (μ / 2)).sub ((hasDerivAt_pow 3 u).const_mul (γ / 3))).add
    ((hasDerivAt_pow 4 u).const_mul (1 / 4)))
  convert h using 1 <;> first | rfl | (norm_num; done) | (norm_num; ring) | ring

/-- 2611.12826 §1: translation zero modes. If every point `γ s` of a differentiable orbit is a
zero of `F`, then `DF(γ 0)` annihilates the orbit tangent `γ'(0)` (for the SH energy:
`DF(ũ)∂ᵢũ = 0`). -/
theorem orbit_tangent_in_kernel {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E → F) (G' : E →L[ℝ] F) (γ : ℝ → E) (v : E)
    (hG : HasFDerivAt G G' (γ 0)) (hγ : HasDerivAt γ v 0) (hzero : ∀ s, G (γ s) = 0) :
    G' v = 0 := by
  have h1 : HasDerivAt (fun s => G (γ s)) (G' v) 0 := hG.comp_hasDerivAt 0 hγ
  have h2 : HasDerivAt (fun s => G (γ s)) 0 0 := by
    simp only [hzero]; exact hasDerivAt_const 0 (0 : F)
  exact h1.unique h2

/-- 2611.12826 §2.1: along the gradient flow `u' = −∇E`, the energy decreases at rate `‖∇E‖²`. -/
theorem gradient_flow_dissipation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (E : H → ℝ) (g : H) (u : ℝ → H) (t : ℝ) (hE : HasGradientAt E g (u t))
    (hu : HasDerivAt u (-g) t) : HasDerivAt (fun s => E (u s)) (-‖g‖ ^ 2) t := by
  have h := hE.hasFDerivAt.comp_hasDerivAt t hu
  convert h using 1
  simp [InnerProductSpace.toDual_apply, inner_neg_right, real_inner_self_eq_norm_sq]

/-! ## 2611.05305: third-order dispersion breaks reflection symmetry -/

/-- Pointwise single-cavity linear part `−A' + i b A'' + d A'''` (derivatives `a1, a2, a3`). -/
noncomputable def linTOD (b d : ℝ) (a1 a2 a3 : ℂ) : ℂ := -a1 + Complex.I * b * a2 + d * a3

/-- Reflection `ξ ↦ −ξ` flips the odd derivatives: the reflected field obeys the equation with
`(V, d) ↦ (−V, −d)` (here the group-velocity term and `d` flip together). -/
theorem reflection_flips_tod (b d : ℝ) (a1 a2 a3 : ℂ) :
    linTOD b d (-a1) a2 (-a3) = a1 + Complex.I * b * a2 + ((-d : ℝ) : ℂ) * a3 := by
  unfold linTOD; push_cast; ring

/-- With the group-velocity term removed, the dispersion part is reflection-invariant iff
`d = 0`. -/
theorem parity_iff_no_tod (b d : ℝ) :
    (∀ a2 a3 : ℂ, linTOD b d 0 a2 (-a3) = linTOD b d 0 a2 a3) ↔ d = 0 := by
  constructor
  · intro h
    have := h 0 1
    simp only [linTOD] at this
    have h2 : (d : ℂ) = 0 := by linear_combination (-1 / 2 : ℂ) * this
    exact_mod_cast h2
  · rintro rfl a2 a3; simp [linTOD]

end External.Patterns.SwiftHohenbergFamily
