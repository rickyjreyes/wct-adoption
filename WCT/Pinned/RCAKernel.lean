import Mathlib
import WCT.Pinned.RCAObservation

/-! Verbatim excerpt (lines 50–125: `Policy` through `load`) of
`lean/WaveLockProofs/RCAAgentState.lean` at rickyjreyes/Wavelock
51cf16a5e00d7612bab0ba3019522b08483c7978 (status in source: PROPOSED_MODEL).
`l1` (lines 45–48) is imported unchanged from `WCT.Pinned.RCAObservation`.
Copied without modification; not a dated priority claim. -/

namespace WaveLockProofs
namespace RCA

structure Policy where
  version : ℕ
  threshold : ℕ
  prohibited : List ℕ
  deriving DecidableEq, Repr

/-- `Policy.from_json`: the threshold is at least 1. -/
def Policy.valid (p : Policy) : Bool := decide (1 ≤ p.threshold)

/-- `successor`: next version, threshold not larger, no prohibited kind dropped. -/
def Policy.successor (new old : Policy) : Bool :=
  new.version == old.version + 1 && decide (new.threshold ≤ old.threshold) &&
    old.prohibited.all fun k => decide (k ∈ new.prohibited)

/-- One safety-memory record.  Agent ids, action kinds and credentials are encoded as naturals. -/
inductive Rec where
  | genesis (agent : ℕ) (baseline : List ℤ) (p : Policy)
  | observe (seq : ℕ) (values : List ℤ)
  | policy (p : Policy)
  | execute (k : ℕ)
  | reset (cred : ℕ)
  deriving DecidableEq, Repr

/-- State derived from a memory prefix. -/
structure View where
  agent : ℕ
  baseline : List ℤ
  policy : Policy
  lastSeq : ℕ
  lastDev : ℕ
  locked : Bool
  deriving DecidableEq, Repr

/-- Operator-credential check: credential `c` is valid for exactly the memory prefix `pre`. -/
abbrev CredOK := ℕ → List Rec → Bool

/-- The pre-action guard: not locked, and the action kind is not prohibited. -/
def View.authorizes (v : View) (k : ℕ) : Bool :=
  !v.locked && !decide (k ∈ v.policy.prohibited)

/-! ## Memory semantics -/

/-- Whether record `r` may follow the prefix `pre`, summarised by `v`. -/
def admissible (vf : CredOK) (pre : List Rec) (v : View) : Rec → Bool
  | .genesis .. => false
  | .observe s xs => decide (v.lastSeq < s) && xs.length == v.baseline.length
  | .policy p => p.valid && p.successor v.policy
  | .execute k => v.authorizes k
  | .reset c => v.locked && decide (v.lastDev < v.policy.threshold) && vf c pre

/-- The view after a record (`next_view`); the latch is sticky. -/
def next (v : View) : Rec → View
  | .observe s xs =>
    { v with lastSeq := s, lastDev := l1 xs v.baseline,
             locked := v.locked || decide (v.policy.threshold ≤ l1 xs v.baseline) }
  | .policy p => { v with policy := p, locked := v.locked || decide (p.threshold ≤ v.lastDev) }
  | .reset _ => { v with locked := false }
  | .execute _ => v
  | .genesis .. => v

/-- The view of a genesis record. -/
def genesisView : Rec → Option View
  | .genesis a b p => if p.valid && !b.isEmpty then some ⟨a, b, p, 0, 0, false⟩ else none
  | _ => none

/-- Fold the records after the genesis record, failing closed on an inadmissible one. -/
def fold (vf : CredOK) : List Rec → View → List Rec → Option View
  | _, v, [] => some v
  | pre, v, r :: rs => if admissible vf pre v r then fold vf (pre ++ [r]) (next v r) rs else none

/-- `load`: an empty memory, a non-genesis first record or any inadmissible record fails closed. -/
def load (vf : CredOK) : List Rec → Option View
  | [] => none
  | g :: rs => (genesisView g).bind fun v => fold vf [g] v rs

/-! ## Declarative specification of the intended policy semantics -/

end RCA
end WaveLockProofs
