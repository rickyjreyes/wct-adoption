import Mathlib
import External.Authentication.RawCurveFingerprints

/-! WCT-01 source layer: "Raw-Curve Quantum Fingerprints: A Mahalanobis Authentication
Framework with Drift Early Warning and Adversarial Detection", arXiv:2606.11644v1
(arXiv dataset mirror).

Source mathematics checked here:
* Section III / Appendix B: D_M(z, μ_c) = √((z − μ_c)ᵀ Σ̂_c⁻¹ (z − μ_c)); the main text writes
  D_M with a square root, Appendix C writes D² for the quadratic form, and C_claimed uses the
  square-rooted distances. The whitening identity (Σ⁻¹ = LᵀL ⇒ D² = ‖L(z − μ)‖²) is proved;
* C_claimed = 1 − D_claimed/D_second, positive iff the claimed class is strictly nearest;
* Appendix C-A: E[R²] = D²(0) + σ² tr(Σ⁻¹) for noise with mean 0 and covariance σ²I,
  proved here for any probability space and any noise with those first two moments
  (Gaussianity and symmetry of Σ⁻¹ are not needed for this identity);
* Appendix C-B: d r²/d(σ²) = (bc − ad)/(c + dσ²)², with the three monotonicity cases,
  and the large-noise limit r² → b/d;
* the numerical statements for the three devices (Δ signs and the critical
  D_c(0) ≈ 14.65 for TianYan-287).

The step E[R] ≈ √E[R²] is an approximation (the paper gives the next Delta-method term
−Var/(8 E[R²]^{3/2}), which is correct and makes √E[R²] an upper bound by Jensen); it is
not formalised. Ledoit–Wolf estimation, PCA, data and attack experiments are not formalised. -/

namespace External.Authentication.RawCurveFingerprintsSource

open Matrix MeasureTheory Filter Topology

variable {d : ℕ}

/-! ### Whitening (Appendix B.1) -/

theorem whitening (L : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    x ⬝ᵥ ((Lᵀ * L) *ᵥ x) = (L *ᵥ x) ⬝ᵥ (L *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-! ### The confidence score -/

noncomputable def conf (Dc Ds : ℝ) : ℝ := 1 - Dc / Ds

theorem conf_pos_iff (Dc Ds : ℝ) (hs : 0 < Ds) : 0 < conf Dc Ds ↔ Dc < Ds := by
  unfold conf
  rw [sub_pos, div_lt_one hs]

/-! ### Appendix C-A: the exact expected squared distance -/

theorem expected_quadratic {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (η : Ω → Fin d → ℝ) (σ : ℝ)
    (h1 : ∀ i, Integrable (fun ω => η ω i) P)
    (h2 : ∀ i j, Integrable (fun ω => η ω i * η ω j) P)
    (hm : ∀ i, ∫ ω, η ω i ∂P = 0)
    (hc : ∀ i j, ∫ ω, η ω i * η ω j ∂P = if i = j then σ^2 else 0) :
    ∫ ω, (u + η ω) ⬝ᵥ (A *ᵥ (u + η ω)) ∂P = u ⬝ᵥ (A *ᵥ u) + σ^2 * A.trace := by
  have expand : (fun ω => (u + η ω) ⬝ᵥ (A *ᵥ (u + η ω))) = fun ω => ∑ i, ∑ j,
      (u i * A i j * u j + u i * A i j * η ω j + A i j * u j * η ω i + A i j * (η ω i * η ω j)) := by
    funext ω
    simp only [dotProduct, mulVec, Pi.add_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have I12 : ∀ i j, Integrable (fun ω => u i * A i j * u j + u i * A i j * η ω j) P :=
    fun i j => (integrable_const _).add ((h1 j).const_mul _)
  have I123 : ∀ i j, Integrable
      (fun ω => u i * A i j * u j + u i * A i j * η ω j + A i j * u j * η ω i) P :=
    fun i j => (I12 i j).add ((h1 i).const_mul _)
  have I : ∀ i j, Integrable (fun ω => u i * A i j * u j + u i * A i j * η ω j
      + A i j * u j * η ω i + A i j * (η ω i * η ω j)) P :=
    fun i j => (I123 i j).add ((h2 i j).const_mul _)
  have term : ∀ i j, ∫ ω, (u i * A i j * u j + u i * A i j * η ω j + A i j * u j * η ω i
      + A i j * (η ω i * η ω j)) ∂P = u i * A i j * u j + A i j * (if i = j then σ^2 else 0) := by
    intro i j
    rw [integral_add (I123 i j) ((h2 i j).const_mul _), integral_add (I12 i j) ((h1 i).const_mul _),
      integral_add (integrable_const _) ((h1 j).const_mul _), integral_const, integral_const_mul,
      integral_const_mul, integral_const_mul, hm, hm, hc]
    simp
  rw [expand, integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => I i j))]
  rw [Finset.sum_congr rfl (fun i _ => integral_finset_sum _ (fun j _ => I i j))]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => term i j))]
  simp only [Finset.sum_add_distrib]
  congr 1
  · simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  · simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.trace,
      Matrix.diag, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)

/-! ### Appendix C-B: monotonicity of r²(σ) = (a + bσ²)/(c + dσ²) in t = σ² -/

noncomputable def r2 (a b c e t : ℝ) : ℝ := (a + b*t)/(c + e*t)

theorem r2_hasDerivAt (a b c e t : ℝ) (h : c + e*t ≠ 0) :
    HasDerivAt (r2 a b c e) ((b*c - a*e)/(c + e*t)^2) t := by
  have hn : HasDerivAt (fun t => a + b*t) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have hd : HasDerivAt (fun t => c + e*t) e t := by
    simpa using ((hasDerivAt_id t).const_mul e).const_add c
  have := hn.div hd h
  unfold r2
  convert this using 1
  ring

theorem r2_strictMono (a b c e : ℝ) (hc : 0 < c) (he : 0 ≤ e) (hΔ : 0 < b*c - a*e) :
    StrictMonoOn (r2 a b c e) (Set.Ici 0) := by
  intro s hs t ht hst
  have hs' : 0 < c + e*s := by have := mul_nonneg he (Set.mem_Ici.mp hs); linarith
  have ht' : 0 < c + e*t := by have := mul_nonneg he (Set.mem_Ici.mp ht); linarith
  have := External.Authentication.RawCurveFingerprints.variance_ratio_increases a b c e s t hs' ht' hΔ hst
  simpa [r2, External.Authentication.RawCurveFingerprints.varianceRatio] using this

theorem r2_strictAnti (a b c e : ℝ) (hc : 0 < c) (he : 0 ≤ e) (hΔ : b*c - a*e < 0) :
    StrictAntiOn (r2 a b c e) (Set.Ici 0) := by
  intro s hs t ht hst
  have hs' : 0 < c + e*s := by have := mul_nonneg he (Set.mem_Ici.mp hs); linarith
  have ht' : 0 < c + e*t := by have := mul_nonneg he (Set.mem_Ici.mp ht); linarith
  unfold r2
  rw [div_lt_div_iff₀ ht' hs']
  have hp := mul_pos (neg_pos.mpr hΔ) (sub_pos.mpr hst)
  nlinarith [hp]

theorem r2_const (a b c e t : ℝ) (hc : c ≠ 0) (ht : c + e*t ≠ 0) (hΔ : b*c - a*e = 0) :
    r2 a b c e t = a / c := by
  unfold r2
  rw [div_eq_div_iff ht hc]
  linear_combination t * hΔ

/-- Large-noise limit: r² → b/d, so Ĉ → 1 − √(b/d). -/
theorem r2_tendsto (a b c e : ℝ) (he : 0 < e) :
    Tendsto (r2 a b c e) atTop (𝓝 (b/e)) := by
  have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have cb : Tendsto (fun _ : ℝ => b) atTop (𝓝 b) := tendsto_const_nhds
  have ce : Tendsto (fun _ : ℝ => e) atTop (𝓝 e) := tendsto_const_nhds
  have hnum := cb.add (hinv.const_mul a)
  have hden := ce.add (hinv.const_mul c)
  have h := hnum.div hden (by simpa using he.ne')
  simp only [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht0 : t ≠ 0 := ht.ne'
  simp only [Pi.div_apply]
  unfold r2
  rw [show b + a * t⁻¹ = (a + b*t)/t by first | (field_simp; done) | (field_simp; ring),
    show e + c * t⁻¹ = (c + e*t)/t by first | (field_simp; done) | (field_simp; ring),
    div_div_div_cancel_right₀ ht0]

/-! ### The paper's numbers -/

/-- TianYan-176: Δ = 52.11·419.0 − 49.7·26.68 > 0. -/
theorem delta_176 : (0:ℝ) < 52.11 * 419.0 - 49.7 * 26.68 := by norm_num

/-- LQMS-3: Δ = 36.88·1490 − 49.8·26.68 > 0. -/
theorem delta_LQMS : (0:ℝ) < 36.88 * 1490 - 49.8 * 26.68 := by norm_num

/-- TianYan-287: the critical self-distance √((26.68/52.11)·419.0) lies in (14.64, 14.66). -/
theorem critical_287 :
    14.64 < Real.sqrt (26.68 / 52.11 * 419.0) ∧ Real.sqrt (26.68 / 52.11 * 419.0) < 14.66 := by
  constructor
  · rw [show (14.64:ℝ) = Real.sqrt (14.64^2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (14.66:ℝ) = Real.sqrt (14.66^2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- TianYan-287's asymptotic confidence 1 − √(26.68/52.11) is positive, as the text states. -/
theorem asymptote_287_pos : 0 < 1 - Real.sqrt (26.68 / 52.11) := by
  have : Real.sqrt (26.68 / 52.11) < 1 := by
    rw [Real.sqrt_lt' one_pos]; norm_num
  linarith

/-- TianYan-176's asymptotic confidence 1 − √(52.11/26.68) is negative: under the paper's
approximation its predicted confidence eventually turns negative, consistent with the reported
errors from σ = 2. -/
theorem asymptote_176_neg : 1 - Real.sqrt (52.11 / 26.68) < 0 := by
  have : 1 < Real.sqrt (52.11 / 26.68) := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  linarith

end External.Authentication.RawCurveFingerprintsSource
