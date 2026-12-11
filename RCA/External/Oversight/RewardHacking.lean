import Mathlib

/-! RCA-04: Reward Hacking Challenges Oversight of Autonomous Research Agents
Source: https://doi.org/10.48550/arXiv.2609.28614
Illustrative starter mathematics, NOT a source-faithful formalization or evidence of adoption.
See Papers/RCA-04.md for the exact research obligation.
-/

namespace RCA.External.Oversight.RewardHacking

noncomputable def rewardMismatch (score threshold : ℝ) (goal : Prop) : Prop := threshold ≤ score ∧ ¬goal

/-- Counterexample to the claim that threshold attainment alone implies an independent goal. -/
theorem threshold_not_sufficient : ∃ score threshold : ℝ, rewardMismatch score threshold False := by
  exact ⟨1, 0, by norm_num [rewardMismatch]⟩

end RCA.External.Oversight.RewardHacking
