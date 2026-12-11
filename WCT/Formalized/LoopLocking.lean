import Mathlib

/-! # Reyes WCT E3–E8 (loop-locking action), discrete closed-loop formalization

Source text: `EQUATIONS.md`, entries E3, E4, E5, E8, rickyjreyes/wct-lean
a1e3ab515589332b5a1fb62a77f0faddef5f4378 (2026-11-25). The source states the
equations in continuum form without proofs. Here the loop is discretised into
`N` unit cells; `w i > 0` is the density weight, `σ i` the local curvature and
`g i` the phase gradient on cell `i`; `∑ g = 2πn` is the winding constraint.

Results:
* `locking_lower_bound` / `locking_attained`: E4 is the exact constrained
  minimiser of E3 and the minimum equals `α² ∑ 1/w`.
* `e5_requires_quantised_curvature`: the E5 identity `2πn = ∑σ` holds for the
  E4 minimiser only when `α = 0`; `e5_counterexample` refutes it in general.
* `e8_true_identity` and `e8_counterexample`: the correct density-weighted
  identity is `∑ w g = ∑ w σ + α N`; the stated E8 (`… + 2π α N / ∑ 1/w`) is
  false in general. These are findings about the Reyes text, formalised in a
  discrete model; they do not depend on any external publication. -/

namespace WCT.Formalized.LoopLocking

open BigOperators

variable {N : ℕ}

/-- E3 locking action (without the multiplier term). -/
noncomputable def action (w σ g : Fin N → ℝ) : ℝ := ∑ i, w i * (g i - σ i)^2

/-- `∑ 1/w`, the discrete `∮ ds / w`. -/
noncomputable def invWeight (w : Fin N → ℝ) : ℝ := ∑ i, 1 / w i

/-- E4 multiplier `α = (2πn - ∮σ)/∮(ds/w)`. -/
noncomputable def alpha (w σ : Fin N → ℝ) (n : ℤ) : ℝ :=
  (2*Real.pi*n - ∑ i, σ i) / invWeight w

/-- E4 phase gradient `σ + α/w`. -/
noncomputable def lockedGradient (w σ : Fin N → ℝ) (n : ℤ) (i : Fin N) : ℝ :=
  σ i + alpha w σ n / w i

theorem invWeight_pos [NeZero N] (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) : 0 < invWeight w := by
  unfold invWeight
  exact Finset.sum_pos (fun i _ => one_div_pos.mpr (hw i)) Finset.univ_nonempty

theorem locked_winding [NeZero N] (w σ : Fin N → ℝ) (hw : ∀ i, 0 < w i) (n : ℤ) :
    ∑ i, lockedGradient w σ n i = 2*Real.pi*n := by
  have hW := invWeight_pos w hw
  unfold lockedGradient alpha
  rw [Finset.sum_add_distrib]
  have : ∑ i, (2*Real.pi*n - ∑ j, σ j) / invWeight w / w i =
      (2*Real.pi*n - ∑ j, σ j) / invWeight w * invWeight w := by
    unfold invWeight
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [div_eq_mul_one_div _ (w i)]
  rw [this, div_mul_cancel₀ _ hW.ne']
  ring

/-- Exact decomposition: action = α² W + ∑ w (g - E4)² for admissible `g`. -/
theorem action_decomposition [NeZero N] (w σ g : Fin N → ℝ) (hw : ∀ i, 0 < w i) (n : ℤ)
    (hg : ∑ i, g i = 2*Real.pi*n) :
    action w σ g = (alpha w σ n)^2 * invWeight w +
      ∑ i, w i * (g i - lockedGradient w σ n i)^2 := by
  have hW := invWeight_pos w hw
  set α := alpha w σ n with hα
  have hsum : ∑ i, (g i - σ i) = α * invWeight w := by
    rw [Finset.sum_sub_distrib, hg, hα, alpha, div_mul_cancel₀ _ hW.ne']
  have expand : ∀ i, w i * (g i - lockedGradient w σ n i)^2 =
      w i * (g i - σ i)^2 - 2*α*(g i - σ i) + α^2 * (1 / w i) := by
    intro i
    have := (hw i).ne'
    unfold lockedGradient
    rw [← hα]
    field_simp
    ring
  rw [Finset.sum_congr rfl (fun i _ => expand i), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
  unfold action invWeight
  ring

theorem locking_lower_bound [NeZero N] (w σ g : Fin N → ℝ) (hw : ∀ i, 0 < w i) (n : ℤ)
    (hg : ∑ i, g i = 2*Real.pi*n) :
    (alpha w σ n)^2 * invWeight w ≤ action w σ g := by
  rw [action_decomposition w σ g hw n hg]
  have : 0 ≤ ∑ i, w i * (g i - lockedGradient w σ n i)^2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
  linarith

theorem locking_attained [NeZero N] (w σ : Fin N → ℝ) (hw : ∀ i, 0 < w i) (n : ℤ) :
    action w σ (lockedGradient w σ n) = (alpha w σ n)^2 * invWeight w := by
  rw [action_decomposition w σ _ hw n (locked_winding w σ hw n)]
  simp

/-- Uniqueness: an admissible gradient attains the minimum iff it is E4. -/
theorem locking_minimiser_unique [NeZero N] (w σ g : Fin N → ℝ) (hw : ∀ i, 0 < w i) (n : ℤ)
    (hg : ∑ i, g i = 2*Real.pi*n) (hmin : action w σ g = (alpha w σ n)^2 * invWeight w) :
    g = lockedGradient w σ n := by
  rw [action_decomposition w σ g hw n hg] at hmin
  have hz : ∑ i, w i * (g i - lockedGradient w σ n i)^2 = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))] at hz
  funext i
  have := hz i (Finset.mem_univ i)
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (hw i).ne'
  · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
    linarith

/-- Minimum over the winding-`n` sector as an explicit quadratic in `n`. -/
theorem sector_minimum_quadratic [NeZero N] (w σ : Fin N → ℝ) (hw : ∀ i, 0 < w i) (n : ℤ) :
    (alpha w σ n)^2 * invWeight w =
      (4*Real.pi^2/invWeight w) * (n : ℝ)^2 - (4*Real.pi*(∑ i, σ i)/invWeight w) * n +
        (∑ i, σ i)^2/invWeight w := by
  have hW := (invWeight_pos w hw).ne'
  unfold alpha
  field_simp
  ring

/-- E5 (`2πn = ∮σ`) holds for the E4 minimiser exactly when `α = 0`. -/
theorem e5_requires_quantised_curvature [NeZero N] (w σ : Fin N → ℝ) (hw : ∀ i, 0 < w i)
    (n : ℤ) : 2*Real.pi*n = ∑ i, σ i ↔ alpha w σ n = 0 := by
  have hW := (invWeight_pos w hw).ne'
  unfold alpha
  rw [div_eq_zero_iff, or_iff_left hW, sub_eq_zero]

/-- E5 is not a consequence of E3–E4: one cell, unit weight, zero curvature,
winding 1. -/
theorem e5_counterexample :
    ¬ (2*Real.pi*((1:ℤ):ℝ) = ∑ i : Fin 1, (fun _ => (0:ℝ)) i) := by
  simp [Real.pi_ne_zero]

/-- Correct density-weighted lock identity for the E4 minimiser. -/
theorem e8_true_identity (w σ : Fin N → ℝ) (hw : ∀ i, 0 < w i) (n : ℤ) :
    ∑ i, w i * lockedGradient w σ n i = ∑ i, w i * σ i + alpha w σ n * N := by
  unfold lockedGradient
  have : ∀ i, w i * (σ i + alpha w σ n / w i) = w i * σ i + alpha w σ n := by
    intro i; have := (hw i).ne'; field_simp; ring
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib]
  simp [mul_comm]

/-- The E8 formula as printed: `∮ w φ' = ∮ w σ + 2π α ∮ds / ∮ ds/w`. -/
noncomputable def e8Stated (w σ : Fin N → ℝ) (n : ℤ) : ℝ :=
  ∑ i, w i * σ i + 2*Real.pi*alpha w σ n * N / invWeight w

/-- The printed E8 fails for the E4 minimiser (one cell, `w = 1`, `σ = 0`, `n = 1`):
the true value is `2π`, the printed formula gives `4π²`. -/
theorem e8_counterexample :
    ∑ i : Fin 1, (1:ℝ) * lockedGradient (N := 1) (fun _ => 1) (fun _ => 0) 1 i ≠
      e8Stated (N := 1) (fun _ => 1) (fun _ => 0) 1 := by
  have hα : alpha (N := 1) (fun _ => 1) (fun _ => 0) 1 = 2*Real.pi := by
    simp [alpha, invWeight]
  have hW : invWeight (N := 1) (fun _ => 1) = 1 := by simp [invWeight]
  have hL : ∑ i : Fin 1, (1:ℝ) * lockedGradient (N := 1) (fun _ => 1) (fun _ => 0) 1 i =
      2*Real.pi := by
    simp [lockedGradient, hα]
  have hR : e8Stated (N := 1) (fun _ => 1) (fun _ => 0) 1 = 2*Real.pi*(2*Real.pi) := by
    simp only [e8Stated, hα, hW]; simp
  rw [hL, hR]
  intro h
  nlinarith [Real.pi_gt_three]

end WCT.Formalized.LoopLocking
