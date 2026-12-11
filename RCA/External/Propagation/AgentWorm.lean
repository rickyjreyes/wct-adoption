import Mathlib

/-! RCA-06: AgentWorm: Self-Propagating Attacks Across LLM Agent Ecosystems
Source: https://doi.org/10.48550/arXiv.2603.15727
Illustrative starter mathematics, NOT a source-faithful formalization or evidence of adoption.
See Papers/RCA-06.md for the exact research obligation.
-/

namespace RCA.External.Propagation.AgentWorm

def boundaryAllowed (trusted authorized : Bool) : Bool := trusted && authorized

theorem no_authorization (trusted : Bool) : boundaryAllowed trusted false = false := by
  cases trusted <;> rfl

end RCA.External.Propagation.AgentWorm
