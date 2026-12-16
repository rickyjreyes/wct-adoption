import Mathlib
import WCT.Pinned.RCAKernel
import RCA.External.Governance.AuditedGate
import RCA.External.Governance.ProcedureFSM

/-! # Gated agent control: the Reyes/Wavelock RCA kernel versus external governance layers

Reyes: Wavelock `RCAKernel` (pinned verbatim). Memory records are admitted one at a time by
`admissible`; an inadmissible record makes the whole `fold` fail (`none`), and `execute k`
requires `View.authorizes`, which is "not locked and not prohibited".

External:
* arXiv 2605.10481, Algorithm 1: per-action gate `ā = a` iff all checks pass, else `⊥`; hash
  audit chain;
* arXiv 2611.10884, eq. (2): guarded FSM transitions; a rejected request leaves the state
  unchanged.

Results:
* `gatedStep`, a common abstraction. `kernel_fold_cons` shows the Reyes fold is a chain of
  gated steps, and `fsm_is_gated_with_stay` shows the external FSM is a gated step that defaults
  to staying.
* Rejection semantics differ. The Reyes kernel is fail-closed and absorbing
  (`kernel_rejection_absorbing`: one inadmissible record voids every continuation). The
  external FSM is total: `run` returns a state for every request list, and a rejection means
  stay. The external gate rejects per action and
  continues.
* Lock-out: the Reyes `execute` guard is false whenever the view is locked
  (`kernel_locked_blocks_execute`). Neither external system has a persistent latch.

Classification: STRUCTURAL for both. Both are instances of guarded transition systems, an
architecture with classical antecedents (reference monitors, Anderson 1972; guarded commands,
Dijkstra 1975). The rejection semantics are provably different.
-/

namespace Bridges.Correspondence.AgentGovernance

open WaveLockProofs.RCA

/-- One gated step: apply `step` only if admitted. -/
def gatedStep {S A : Type*} (adm : S → A → Bool) (step : S → A → S) (s : S) (a : A) :
    Option S :=
  if adm s a then some (step s a) else none

theorem kernel_fold_cons (vf : CredOK) (pre : List Rec) (v : View) (r : Rec) (rs : List Rec) :
    fold vf pre v (r :: rs) =
      (gatedStep (admissible vf pre) next v r).bind (fun v' => fold vf (pre ++ [r]) v' rs) := by
  by_cases h : admissible vf pre v r = true <;> simp [fold, gatedStep, h]

theorem kernel_rejection_absorbing (vf : CredOK) (pre : List Rec) (v : View) (r : Rec)
    (h : admissible vf pre v r = false) (rs : List Rec) : fold vf pre v (r :: rs) = none := by
  simp [fold, h]

theorem kernel_locked_blocks_execute (v : View) (k : ℕ) (h : v.locked = true) :
    v.authorizes k = false := by
  simp [View.authorizes, h]

theorem fsm_is_gated_with_stay {S H : Type*} (guard : S → S → H → Bool) (s t : S) (h : H) :
    RCA.External.Governance.ProcedureFSM.step guard s t h =
      (gatedStep (fun s' (p : S × H) => guard s' p.1 p.2) (fun _ p => p.1) s (t, h)).getD s := by
  by_cases hg : guard s t h = true <;>
    simp [RCA.External.Governance.ProcedureFSM.step, gatedStep, hg]

/-- The external gate and the Reyes execute guard agree on what is realised: an action is
realised iff its single check `View.authorizes` passes. -/
theorem gate_matches_execute_guard (v : View) (k : ℕ) :
    RCA.External.Governance.AuditedGate.gate [v.authorizes k] k = some k ↔
      v.authorizes k = true := by
  rw [RCA.External.Governance.AuditedGate.gate_realised_iff]
  simp

end Bridges.Correspondence.AgentGovernance
