import Mathlib
import WCT.Pinned.PVNPSideband
import WCT.Pinned.WCTLeanCore
import WCT.Pinned.RCADriftDetectors
import Bridges.Correspondence.CrossRepoPVNP
import Bridges.Correspondence.DriftDetection

/-! # Premise audit for the cross-repository modules (E10 candidates)

This file covers the E10 ("unmentioned premise") candidates in the cross-repository bridges and
the pinned Reyes excerpts. Each one is settled in one of three ways.

* **Necessary.** A compiled counterexample shows that the statement is false without the
  premise.
* **Unnecessary, own code.** The premise was removed: `uniform_weight_centre` (`S ≠ 0`).
* **Unnecessary, pinned Reyes code.** The pinned statement is left verbatim, and the premise-free
  version is proved here. This is a fidelity observation about the Reyes statement, not a defect:
  each pinned theorem remains true.
  - PVNP `stable_sideband_bound`: `0 < h` and `0 < h + 2g` are not needed for the stated
    inequality (`stable_sideband_bound_unconditional`). Outside the positive-definite regime the
    left side is nonpositive, so the inequality bounds nothing (`indefinite_regime_lhs_nonpos`).
    The premises are a semantic restriction to the regime where the statement is informative.
  - math `mul_exp_neg_le_one`: `0 ≤ x` is not needed (`mul_exp_neg_le_one_all`).
  - wct-lean `dilation_unique_positive`: `0 < P` is not needed
    (`dilation_unique_positive_any_P`). For `P ≤ 0` both sides are false. -/

namespace Counterexamples.CrossRepoPremises

/-! ### AuthenticationBand (all four premises necessary) -/

/-- Without `hε` in `band_no_false_negative`. -/
theorem band_fn_needs_noise : ¬ ∀ (m t b ε θ : ℝ), θ + ε ≤ dist t b → θ ≤ dist m b := by
  intro h
  have := h 0 10 0 0 1 (by norm_num [Real.dist_eq])
  norm_num [Real.dist_eq] at this

/-- Without `htrue` in `band_no_false_negative`. -/
theorem band_fn_needs_margin : ¬ ∀ (m t b ε θ : ℝ), dist m t ≤ ε → θ ≤ dist m b := by
  intro h
  have := h 0 0 0 0 1 (by norm_num)
  norm_num at this

/-- Without `hε` in `band_no_false_positive`. -/
theorem band_fp_needs_noise : ¬ ∀ (m t b ε θ : ℝ), dist t b + ε < θ → dist m b < θ := by
  intro h
  have := h 10 0 0 0 1 (by norm_num)
  norm_num [Real.dist_eq] at this

/-- Without `htrue` in `band_no_false_positive`. -/
theorem band_fp_needs_margin : ¬ ∀ (m t b ε θ : ℝ), dist m t ≤ ε → dist m b < θ := by
  intro h
  have := h 10 10 0 0 1 (by norm_num)
  norm_num [Real.dist_eq] at this

/-! ### CrossRepoWinding, CrossRepoPVNP, DriftDetection -/

/-- `uniform_weight_centre` needs `w₀ ≠ 0`. -/
theorem centre_needs_weight :
    (4 * Real.pi * 0 * 1) / (2 * (4 * Real.pi ^ 2 * 0 / 1)) ≠ 1 * 1 / (2 * Real.pi) := by
  rw [show (4 * Real.pi * 0 * 1) / (2 * (4 * Real.pi ^ 2 * 0 / 1)) = 0 by simp]
  exact ne_of_lt (by positivity)

/-- `bound_regimes_disjoint` needs `0 ≤ p`: at `(p, r) = (−1, −1)` the image is in the PVNP regime. -/
theorem disjoint_needs_sign :
    0 < (Bridges.Correspondence.CrossRepoPVNP.toSideband (-1) (-1)).1 ∧
      0 < (Bridges.Correspondence.CrossRepoPVNP.toSideband (-1) (-1)).1 +
        2 * (Bridges.Correspondence.CrossRepoPVNP.toSideband (-1) (-1)).2 := by
  simp only [Bridges.Correspondence.CrossRepoPVNP.toSideband]; norm_num

/-- `ramp_step_evaded_rath_fires` needs `ε < θ`: at `θ = ε` the step detector fires. -/
theorem ramp_needs_strict (ε : ℝ) (hε : 0 < ε) :
    Bridges.Correspondence.DriftDetection.stepFires ε (fun s => 1 - ε * s) 0 := by
  simp only [Bridges.Correspondence.DriftDetection.stepFires]
  norm_num [abs_of_pos hε]

/-! ### Pinned Wavelock drift metrics (all necessary) -/

/-- `step_detector_evaded` needs `2 ≤ θ`: with `θ = 1` the step detector fires on the ramp. -/
theorem step_evasion_needs_two : WaveLockProofs.RCA.stepDetects 1 (WaveLockProofs.RCA.ramp 1) = true := by
  decide

/-- `measured_dev_bounds` needs the noise bound. -/
theorem measured_needs_noise :
    ¬ WaveLockProofs.RCA.l1 [5] [0] ≤ WaveLockProofs.RCA.l1 [0] [0] + 0 := by decide

/-- `no_false_negative_outside_band` needs `θ + ε ≤ l1 t b`. -/
theorem fn_band_needs_margin : ¬ (1 ≤ WaveLockProofs.RCA.l1 [0] [0]) := by decide

/-- `no_false_positive_outside_band` needs `l1 t b + ε < θ`. -/
theorem fp_band_needs_margin : ¬ (WaveLockProofs.RCA.l1 [5] [0] < 1) := by decide

/-! ### Pinned wct-lean D4 -/

/-- `dilation_lower_bound` needs `0 < P`. -/
theorem lower_bound_needs_P :
    ¬ (0 - 0 ^ 2 / (4 * (-1)) ≤ WCTLean.D4.dilationEnergy (-1) 0 0 2) := by
  unfold WCTLean.D4.dilationEnergy; norm_num

/-- `dilation_unique_positive` needs `0 < lam`: `−√(B/(2P))` also attains the minimum. -/
theorem unique_needs_positive_lam :
    WCTLean.D4.dilationEnergy 1 2 0 (-1) = 0 - 2 ^ 2 / (4 * 1) ∧ (-1 : ℝ) ≠ Real.sqrt (2 / (2 * 1)) := by
  refine ⟨by unfold WCTLean.D4.dilationEnergy; norm_num, ?_⟩
  have := Real.sqrt_nonneg (2 / (2 * 1))
  intro h; linarith

/-- `dilation_unique_positive` holds without `0 < P`. -/
theorem dilation_unique_positive_any_P (P B C lam : ℝ) (hB : 0 < B) (hlam : 0 < lam) :
    WCTLean.D4.dilationEnergy P B C lam = C - B ^ 2 / (4 * P) ↔ lam = Real.sqrt (B / (2 * P)) := by
  rcases lt_or_le 0 P with hP | hP
  · exact WCTLean.D4.dilation_unique_positive P B C lam hP hB hlam
  · have hs : Real.sqrt (B / (2 * P)) = 0 :=
      Real.sqrt_eq_zero'.mpr (div_nonpos_of_nonneg_of_nonpos hB.le (by linarith))
    rw [hs]
    constructor
    · intro he
      exfalso
      rcases hP.lt_or_eq with hP' | hP'
      · have hg := WCTLean.D4.dilation_gap P B C lam hP'.ne
        rw [he, sub_self] at hg
        have h0 : (lam ^ 2 - B / (2 * P)) ^ 2 = 0 :=
          (mul_eq_zero.mp hg.symm).resolve_left hP'.ne
        have h1 : lam ^ 2 = B / (2 * P) := by linarith [sq_eq_zero_iff.mp h0]
        have h2 : B / (2 * P) < 0 := by
          first
          | exact div_neg_of_pos_of_neg hB (by linarith)
          | exact div_neg_iff.mpr (Or.inl ⟨hB, by linarith⟩)
        linarith [sq_nonneg lam]
      · subst hP'
        unfold WCTLean.D4.dilationEnergy at he
        rw [mul_zero, div_zero, sub_zero] at he
        have hz : B * lam ^ 2 = 0 := by linarith
        have := mul_pos hB (pow_pos hlam 2)
        linarith
    · intro h; linarith

/-! ### Pinned PVNP and math: premises stronger than needed -/

theorem stable_sideband_bound_unconditional {h g : ℝ} {x y : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (h * y t) t)
    (hy : ∀ t, HasDerivAt y (-(h + 2 * g) * x t) t) (t : ℝ) :
    min h (h + 2 * g) * ((x t) ^ 2 + (y t) ^ 2) ≤ max h (h + 2 * g) * ((x 0) ^ 2 + (y 0) ^ 2) := by
  calc
    _ ≤ (h + 2 * g) * (x t) ^ 2 + h * (y t) ^ 2 := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    _ = (h + 2 * g) * (x 0) ^ 2 + h * (y 0) ^ 2 :=
        PVNP.SidebandAmplification.sideband_energy_conserved hx hy t
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

/-- Outside the positive-definite regime the left side of the bound is nonpositive. -/
theorem indefinite_regime_lhs_nonpos (h g X Y : ℝ) (hreg : ¬ (0 < h ∧ 0 < h + 2 * g)) :
    min h (h + 2 * g) * (X ^ 2 + Y ^ 2) ≤ 0 := by
  have hm : min h (h + 2 * g) ≤ 0 := by
    by_contra hc
    push_neg at hc
    exact hreg ⟨lt_of_lt_of_le hc (min_le_left _ _), lt_of_lt_of_le hc (min_le_right _ _)⟩
  exact mul_nonpos_of_nonpos_of_nonneg hm (by positivity)

theorem mul_exp_neg_le_one_all (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  have h := Real.add_one_le_exp x
  have hp := Real.exp_pos x
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one hp]
  linarith

end Counterexamples.CrossRepoPremises
