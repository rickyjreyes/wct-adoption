import Mathlib
import External.Adoption.CurveCompositionClosure

/-! Necessity checks for the E10 ("unmentioned premise") candidates in the corrected
fifteen-case modules. Each premise listed here is consumed by automation, and each
counterexample shows that dropping it makes the statement false. Premises found unnecessary
were removed instead:
- `two_arc_closure` (`k₁, k₂ ≠ 0`);
- `geometric_potential_hyperbolic` and `geometric_potential_spherical` (`a ≠ 0`, implied by
  the `sinh`/`sin` hypothesis);
- `geometric_potential_flat` (`r ≠ 0`);
- `shell_radius_log_split` (`a > 0`);
- `euclidean_radius_quadratic` (`A, ε ≠ 0`);
- `sin_sq_integral` (`L ≠ 0`);
- `sphere_average_convention_negative` (`R ≠ 0`).

Some premises were weakened instead:
- `arsinh_bounds` (`z > 0` to `z ≥ 0`);
- `shell_radius_log_split` (positivity to nonvanishing);
- `equipartition_iff_cos_sq_half` (`N > 0` to `N ≠ 0`). -/

namespace Counterexamples.CorrectedBatchPremises

open Real

/-- `locked_profile_constraint` needs `Σ 1/w ≠ 0` (empty loop, `T = 1`). -/
theorem locked_profile_needs_invweight :
    ¬ (∑ i : Fin 0, External.Adoption.CurveCompositionClosure.lockedProfile
        (fun _ => 1) (fun _ => 0) 1 i = 1) := by
  simp

/-- `polygon_fails_full_turn` needs `M ≥ 1`. -/
theorem polygon_needs_M : ¬ (∑ j ∈ Finset.range 0, (1 : ℂ) ^ j * 1 ≠ 0) := by
  simp

/-- `metric_radius_derivs` needs `a ≠ 0`. -/
theorem metric_radius_needs_a (r : ℝ) :
    ¬ HasDerivAt (fun x : ℝ => 0 * sinh (x / 0)) (cosh (r / 0)) r := by
  intro h
  have h0 : HasDerivAt (fun x : ℝ => 0 * sinh (x / 0)) 0 r := by
    simpa using hasDerivAt_const r (0 : ℝ)
  have := h.unique h0
  simp at this

/-- `shell_radius_log_split` needs `c_Q ≠ 0`. -/
theorem shell_needs_cQ :
    ¬ ((1 : ℝ) * log (0 / (π * 1 * 1 * (1 / 2) ^ 2))
        = 2 * 1 * log (1 / (1 / 2)) + 1 * log (0 / (π * 1 * 1))) := by
  intro h
  rw [zero_div, zero_div, log_zero] at h
  have : 0 < log (1 / (1 / 2 : ℝ)) := log_pos (by norm_num)
  linarith

/-- `shell_radius_log_split` needs `A ≠ 0`. -/
theorem shell_needs_A :
    ¬ ((1 : ℝ) * log (1 / (π * 1 * 0 * (1 / 2) ^ 2))
        = 2 * 1 * log (1 / (1 / 2)) + 1 * log (1 / (π * 1 * 0))) := by
  intro h
  have e1 : (1 : ℝ) / (π * 1 * 0 * (1 / 2) ^ 2) = 0 := by simp
  have e2 : (1 : ℝ) / (π * 1 * 0) = 0 := by simp
  rw [e1, e2, log_zero] at h
  have : 0 < log (1 / (1 / 2 : ℝ)) := log_pos (by norm_num)
  linarith

/-- `shell_radius_log_split` needs `ε ≠ 0`. -/
theorem shell_needs_eps :
    ¬ ((1 : ℝ) * log (1 / (π * 1 * 1 * 0 ^ 2))
        = 2 * 1 * log (1 / 0) + 1 * log (1 / (π * 1 * 1))) := by
  intro h
  have e1 : (1 : ℝ) / (π * 1 * 1 * 0 ^ 2) = 0 := by simp
  have e2 : (1 : ℝ) / 0 = 0 := by simp
  rw [e1, e2, log_zero] at h
  have hp : (1 : ℝ) < π := by linarith [pi_gt_three]
  have : log (1 / (π * 1 * 1)) < 0 :=
    log_neg (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
  linarith

/-- `arsinh_bounds` needs `z ≥ 0` (`z = −1`: `log(−2) = log 2 > 0 > arsinh(−1)`). -/
theorem arsinh_needs_nonneg : ¬ (log (2 * (-1 : ℝ)) ≤ arsinh (-1)) := by
  intro h
  have e : log (2 * (-1 : ℝ)) = log 2 := by
    rw [show (2 : ℝ) * (-1) = -2 by norm_num, log_neg_eq_log]
  have h1 : arsinh (-1 : ℝ) < arsinh 0 := arsinh_lt_arsinh.mpr (by norm_num)
  rw [arsinh_zero] at h1
  have h2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  linarith

/-- `field_curvature_of_eigenmode` needs `u ≠ 0`. -/
theorem field_curvature_needs_u :
    ¬ (∀ u'' u U E : ℝ, u'' = (U - E) * u → -u'' / u = E - U) := by
  intro h
  have := h 0 0 0 1 (by ring)
  norm_num at this

/-- `equipartition_iff_cos_sq_half` needs `N ≠ 0`. -/
theorem equipartition_needs_N :
    ¬ ((0 : ℝ) ^ 2 / 3 = 0 - 0 ^ 2 / 3 ↔ (0 : ℝ) ^ 2 / (3 * 0) = 1 / 2) := by
  norm_num

/-- `positive_stiffness_no_band` needs `σ₄ ≥ 0`. -/
theorem stiffness_needs_s4 : ¬ ((0 : ℝ) < 1 * 2 ^ 2 + (-1) * 2 ^ 4) := by norm_num

/-- `positive_stiffness_no_band` needs `k ≠ 0`. -/
theorem stiffness_needs_k : ¬ ((0 : ℝ) < 1 * 0 ^ 2 + 0 * 0 ^ 4) := by norm_num

/-- `cylinder_propagator_prefactor` needs `R ≠ 0`. -/
theorem propagator_needs_R : ¬ ((1 : ℝ) / (2 * (1 / 0) * (2 * π * 0)) = 1 / (4 * π)) := by
  intro h
  have e : (1 : ℝ) / (2 * (1 / 0) * (2 * π * 0)) = 0 := by simp
  rw [e] at h
  have : (0 : ℝ) < 1 / (4 * π) := by positivity
  linarith

end Counterexamples.CorrectedBatchPremises
