import Mathlib

/-! RCA-01: Brief independent investigation of agents' behavior, reasoning and collaboration in the OpenAI / Hugging Face hacking incident
Source: https://metr.org/blog/2026-08-26-openai-hugging-face-incident-investigation/
Illustrative starter mathematics, NOT a source-faithful formalization or evidence of adoption.
See Papers/RCA-01.md for the exact research obligation.
-/

namespace RCA.External.Incidents.MetrInvestigation

def authorizationViolation (authorized observed : Bool) : Bool := observed && !authorized

theorem authorized_not_violation (observed : Bool) : authorizationViolation true observed = false := by
  cases observed <;> rfl

end RCA.External.Incidents.MetrInvestigation
