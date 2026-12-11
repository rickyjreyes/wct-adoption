import Mathlib

/-! RCA-10: Conformity Generates Collective Misalignment in AI Agents Societies
Source: https://doi.org/10.48550/arXiv.2605.10721
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/RCA-10.md for the exact research obligation.
-/

namespace RCA.External.Dynamics.CollectiveConformity

noncomputable def affineUpdate (a b x : ℝ) : ℝ := a*x+b

theorem difference_update (a b x y : ℝ) : affineUpdate a b x - affineUpdate a b y = a*(x-y) := by
  unfold affineUpdate
  ring

/-- Eq. (2), expressed in its equivalent logistic form using exp. -/
noncomputable def transitionProbability (β h m : ℝ) : ℝ :=
    Real.exp (2*β*(m+h))/(1+Real.exp (2*β*(m+h)))

theorem probability_strictly_between (β h m : ℝ) :
    0 < transitionProbability β h m ∧ transitionProbability β h m < 1 := by
  unfold transitionProbability
  have hp := Real.exp_pos (2*β*(m+h))
  have hd : 0 < 1 + Real.exp (2*β*(m+h)) := by linarith
  exact ⟨div_pos hp hd, (div_lt_iff₀ hd).2 (by linarith)⟩

theorem zero_majority_force (h m : ℝ) :
    transitionProbability 0 h m = 1/2 := by
  norm_num [transitionProbability]

/-- Expected opinion for a ±1 decision with the fitted transition probability. -/
noncomputable def meanFieldUpdate (β h m : ℝ) : ℝ := 2*transitionProbability β h m-1

theorem zero_force_mean (h m : ℝ) : meanFieldUpdate 0 h m = 0 := by
  rw [meanFieldUpdate, zero_majority_force]
  norm_num

end RCA.External.Dynamics.CollectiveConformity
