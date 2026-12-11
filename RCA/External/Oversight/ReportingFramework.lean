import Mathlib

/-! RCA-05: Our framework for reporting model misalignment
Source: https://openai.com/index/model-misalignment-reporting-framework/
Illustrative starter mathematics, NOT a source-faithful formalization or evidence of adoption.
See Papers/RCA-05.md for the exact research obligation.
-/

namespace RCA.External.Oversight.ReportingFramework

def disclosureDelay (observed reported : ℕ) : ℕ := reported - observed

theorem delay_bound (observed reported : ℕ) : disclosureDelay observed reported ≤ reported := by
  unfold disclosureDelay
  omega

end RCA.External.Oversight.ReportingFramework
