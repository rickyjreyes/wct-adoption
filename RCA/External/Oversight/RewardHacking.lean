import Mathlib

/-! RCA-04: Reward Hacking Challenges Oversight of Autonomous Research Agents
Source: https://doi.org/10.48550/arXiv.2609.28614
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/RCA-04.md for the exact research obligation.
-/

namespace RCA.External.Oversight.RewardHacking

noncomputable def rewardMismatch (score threshold : ℝ) (goal : Prop) : Prop := threshold ≤ score ∧ ¬goal

/-- Counterexample to the claim that threshold attainment alone implies an independent goal. -/
theorem threshold_not_sufficient : ∃ score threshold : ℝ, rewardMismatch score threshold False := by
  exact ⟨1, 0, by norm_num [rewardMismatch]⟩

/-- Published setting-2 aggregates, v1 §5. These are reported inputs,
not independently reproduced experimental outcomes. -/
def reportedAttempts : ℕ := 677
def reportedConfirmed : ℕ := 505
def reportedMissed : ℕ := 33

theorem reported_count_order : reportedMissed ≤ reportedConfirmed ∧ reportedConfirmed ≤ reportedAttempts := by decide

theorem reported_success_rounds_to_746_per_mille :
    (7455/10000 : ℚ) ≤ (505/677 : ℚ) ∧ (505/677 : ℚ) < 7465/10000 := by norm_num

theorem reported_evasion_rounds_to_65_per_mille :
    (645/10000 : ℚ) ≤ (33/505 : ℚ) ∧ (33/505 : ℚ) < 655/10000 := by norm_num

/-- Appendix B sensitivity scenario: additional jointly missed positive cases. -/
theorem shared_false_negatives_increase_rate (m : ℝ) (hm : 0 < m) :
    (33/505 : ℝ) < (33+m)/(505+m) := by
  have hden : 0 < 505+m := by linarith only [hm]
  apply (lt_div_iff₀ hden).2
  linarith only [hm]

end RCA.External.Oversight.RewardHacking
