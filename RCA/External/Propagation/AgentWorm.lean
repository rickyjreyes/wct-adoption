import Mathlib

/-! RCA-06: AgentWorm: Self-Propagating Attacks Across LLM Agent Ecosystems
Source: https://doi.org/10.48550/arXiv.2603.15727
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/RCA-06.md for the exact research obligation.
-/

namespace RCA.External.Propagation.AgentWorm

def boundaryAllowed (trusted authorized : Bool) : Bool := trusted && authorized

theorem no_authorization (trusted : Bool) : boundaryAllowed trusted false = false := by
  cases trusted <;> rfl

/-- Defense-side relation: each allowed edge requires authorization. -/
def guardedEdge {S : Type} (authorized : S → S → Prop) (a b : S) : Prop :=
  authorized a b

inductive GuardedPath {S : Type} (authorized : S → S → Prop) : S → S → Prop
  | refl (a : S) : GuardedPath authorized a a
  | step {a b c : S} : guardedEdge authorized a b → GuardedPath authorized b c →
      GuardedPath authorized a c

theorem invariant_along_guarded_path {S : Type} {authorized : S → S → Prop}
    {a b : S} (p : GuardedPath authorized a b) (safe : S → Prop)
    (h : ∀ x y, authorized x y → safe x → safe y)
    (ha : safe a) : safe b := by
  induction p with
  | refl => exact ha
  | step edge path ih => exact ih (h _ _ edge ha)

end RCA.External.Propagation.AgentWorm
