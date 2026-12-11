import Mathlib

/-! RCA-02: Autonomous LLM Agent Worms: Cross-Platform Propagation, Automated Discovery and Temporal Re-Entry Defense
Source: https://doi.org/10.48550/arXiv.2605.02812
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/RCA-02.md for the exact research obligation.
-/

namespace RCA.External.Propagation.AutonomousWorms

def safeStep (trusted authorized : Bool) : Bool := trusted && authorized

theorem unsafe_input_denied (authorized : Bool) : safeStep false authorized = false := by
  cases authorized <;> rfl

/-- Defensive reduced temporal model: reading untrusted material latches a
taint bit; subsequent steps do not clear it. Not the full RTW-A theorem. -/
def taintStep (tainted untrustedRead : Bool) : Bool := tainted || untrustedRead
def highRiskAllowed (tainted authorized : Bool) : Bool := !tainted && authorized

theorem taint_persists (read : Bool) : taintStep true read = true := by cases read <;> rfl

theorem high_risk_denied_after_untrusted_read (prior authorized : Bool) :
    highRiskAllowed (taintStep prior true) authorized = false := by
  cases prior <;> cases authorized <;> rfl

def accumulateTaint : Bool → List Bool → Bool
  | b, [] => b
  | b, e :: es => accumulateTaint (taintStep b e) es

theorem taint_survives_trace (events : List Bool) : accumulateTaint true events = true := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simpa [accumulateTaint, taintStep] using ih

/-- Per-carrier projected trace alphabet, v1 Definition 6. -/
inductive CarrierEvent where
  | exposedRead
  | write
  deriving DecidableEq

/-- A two-state automaton for the regular language R*W*.
The Boolean records whether any write has already occurred. -/
def rtwAccept : Bool → List CarrierEvent → Prop
  | _, [] => True
  | written, .exposedRead :: rest => written = false ∧ rtwAccept written rest
  | _, .write :: rest => rtwAccept true rest

theorem no_exposed_read_after_write (events : List CarrierEvent)
    (h : rtwAccept true events) : CarrierEvent.exposedRead ∉ events := by
  induction events with
  | nil => simp
  | cons e es ih =>
    cases e with
    | exposedRead => simp [rtwAccept] at h
    | write =>
      have hh : rtwAccept true es := h
      simp [ih hh]

theorem rtw_allows_benign_trace :
    rtwAccept false [.exposedRead, .exposedRead, .write, .write] := by
  simp [rtwAccept]

theorem rtw_rejects_write_read :
    ¬ rtwAccept false [.write, .exposedRead] := by
  simp [rtwAccept]

end RCA.External.Propagation.AutonomousWorms
