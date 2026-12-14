import Mathlib

/-! RCA-02: Autonomous LLM Agent Worms: Cross-Platform Propagation, Automated Discovery and Temporal Re-Entry Defense
Source: https://doi.org/10.48550/arXiv.2605.02812
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/RCA-02.md for the exact research obligation.
Fourth pass (source-verified, arXiv 2605.02812v1 Sec. 5): the RTW-A runtime monitor, Theorem 1 and its counterexamples are in `AutonomousWormsSource`.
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


/-! ## Exact language of the re-entry monitor

`rtwAccept false` accepts precisely the traces `Rⁿ Wᵏ`, and `rtwAccept true`
precisely `Wᵏ`. Equivalently, it rejects a trace iff some write is followed
(not necessarily immediately) by an exposed read. -/

theorem rtwAccept_true_iff (es : List CarrierEvent) :
    rtwAccept true es ↔ ∃ k, es = List.replicate k .write := by
  induction es with
  | nil => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => trivial⟩
  | cons e es ih =>
    cases e with
    | exposedRead =>
      simp only [rtwAccept]
      constructor
      · rintro ⟨h, _⟩; exact absurd h (by decide)
      · rintro ⟨k, hk⟩
        cases k <;> simp [List.replicate_succ] at hk
    | write =>
      simp only [rtwAccept]
      rw [ih]
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨k+1, by simp [List.replicate_succ]⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk
        | succ k => exact ⟨k, by simpa [List.replicate_succ] using hk⟩

theorem rtwAccept_false_iff (es : List CarrierEvent) :
    rtwAccept false es ↔
      ∃ n k, es = List.replicate n .exposedRead ++ List.replicate k .write := by
  induction es with
  | nil => exact ⟨fun _ => ⟨0, 0, rfl⟩, fun _ => trivial⟩
  | cons e es ih =>
    cases e with
    | exposedRead =>
      simp only [rtwAccept, true_and]
      rw [ih]
      constructor
      · rintro ⟨n, k, rfl⟩; exact ⟨n+1, k, by simp [List.replicate_succ]⟩
      · rintro ⟨n, k, hk⟩
        cases n with
        | zero =>
          cases k <;> simp [List.replicate_succ] at hk
        | succ n => exact ⟨n, k, by simpa [List.replicate_succ] using hk⟩
    | write =>
      simp only [rtwAccept]
      rw [rtwAccept_true_iff]
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨0, k+1, by simp [List.replicate_succ]⟩
      · rintro ⟨n, k, hk⟩
        cases n with
        | succ n => simp [List.replicate_succ] at hk
        | zero =>
          cases k with
          | zero => simp at hk
          | succ k => exact ⟨k, by simpa [List.replicate_succ] using hk⟩

/-- Rejection characterisation: the monitor rejects exactly the traces that
contain a write strictly before an exposed read. -/
theorem rtw_rejects_iff_write_before_read (es : List CarrierEvent) :
    ¬ rtwAccept false es ↔ ∃ p q, es = p ++ [.write] ++ q ∧ .exposedRead ∈ q := by
  induction es with
  | nil => simp [rtwAccept]
  | cons e es ih =>
    cases e with
    | exposedRead =>
      simp only [rtwAccept, true_and]
      rw [ih]
      constructor
      · rintro ⟨p, q, rfl, hq⟩; exact ⟨.exposedRead :: p, q, by simp, hq⟩
      · rintro ⟨p, q, hpq, hq⟩
        cases p with
        | nil => simp at hpq
        | cons a p =>
          simp only [List.cons_append, List.cons.injEq] at hpq
          exact ⟨p, q, hpq.2, hq⟩
    | write =>
      simp only [rtwAccept]
      constructor
      · intro h
        have hmem : CarrierEvent.exposedRead ∈ es := by
          by_contra hn
          apply h
          rw [rtwAccept_true_iff]
          refine ⟨es.length, List.eq_replicate_iff.2 ⟨rfl, ?_⟩⟩
          intro b hb
          cases b
          · exact absurd hb hn
          · rfl
        exact ⟨[], es, by simp, hmem⟩
      · rintro ⟨p, q, hpq, hq⟩ hacc
        have hno := no_exposed_read_after_write es hacc
        apply hno
        cases p with
        | nil =>
          simp only [List.nil_append, List.singleton_append, List.cons.injEq] at hpq
          rw [hpq.2]; exact hq
        | cons a p =>
          simp only [List.cons_append, List.cons.injEq] at hpq
          rw [hpq.2]; simp [hq]

end RCA.External.Propagation.AutonomousWorms
