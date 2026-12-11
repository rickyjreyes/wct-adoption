import RCA.External.Oversight.ReportingFramework
import RCA.External.Oversight.RewardHacking
import WCT.Pinned.RCAObservation

namespace Counterexamples.AssumptionNecessity
open RCA.External.Oversight.ReportingFramework

/-- Removing a≤b permits a counterexample even with b≤c. -/
theorem left_order_necessary :
    ∃ a b c : ℕ, b ≤ c ∧ ¬ a ≤ b ∧
      disclosureDelay a c ≠ disclosureDelay a b + disclosureDelay b c :=
  ⟨2, 1, 3, by decide⟩

/-- Removing b≤c permits a counterexample even with a≤b. -/
theorem right_order_necessary :
    ∃ a b c : ℕ, a ≤ b ∧ ¬ b ≤ c ∧
      disclosureDelay a c ≠ disclosureDelay a b + disclosureDelay b c :=
  ⟨0, 2, 1, by decide⟩

/-- Strict sensitivity fails at zero additional jointly missed cases. -/
theorem positive_missing_necessary :
    ¬ ((33/505 : ℝ) < (33+0)/(505+0)) := by norm_num

/-- The pinned observation theorem's positive threshold is essential:
a reported anchored deviation cannot be strictly less than zero. -/
theorem zero_threshold_cannot_hide :
    ¬ (WaveLockProofs.RCA.l1 [0] [0] < 0) := by decide

end Counterexamples.AssumptionNecessity
