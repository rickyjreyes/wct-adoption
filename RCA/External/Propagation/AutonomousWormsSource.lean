import Mathlib
import RCA.External.Propagation.AutonomousWorms

/-! RCA-02 source layer: arXiv 2605.02812 v1, Section 5 (RTW-A), Definitions 1–6,
Assumption 1, Theorem 1 and the dynamic enforcement rules.

Checked against the full v1 text. Definition 6 (`π_f(T) ∈ (R↑)* W*` iff no subsequence
`W ≺ R↑`) is proved in `AutonomousWorms.rtw_rejects_iff_write_before_read`.

This file formalises the runtime monitor the source describes:
* `Tainted(f) ∧ R↑(f) ∧ HighCap ⇒ deny`, with `HighCap = ¬Contaminated(L)`;
* `R↑(s) ∧ Untrusted(s) ⇒ Contaminated(L)`, and an allowed exposed read of a tainted
  carrier also contaminates (Assumption 1: tainted-derived carriers are untrusted);
* `Contaminated(L) ∧ A_H ⇒ deny`;
* writes by a contaminated state are tainted-derived (Assumption 1);
* declassification / context reset clears `Contaminated(L)`.

Results:
* `theorem1_reset_free`: with no declassification, no allowed exposed read of a carrier
  that is tainted at read time is followed by an allowed high-risk action. This is
  Theorem 1 in its causal reading, and it is proved for every trace and every start state.
* `declassify_violates`: once declassification is allowed, the chain
  `Wτ(f) ≺ R↑(f) ≺ A_H` completes. The source's invariant
  `¬∃ f tw tr ta, Wτ(f,tw) ∧ R↑(f,tr) ∧ A_H(ta) ∧ tw < tr < ta` therefore needs
  "no declassification in between" as a hypothesis.
* `overwrite_literal_chain`, `dynamic_rule_not_rtw`: after a tainted write is overwritten
  by a clean write, the dynamic rule allows the exposed read (the current version is clean).
  The executed trace then satisfies the literal temporal chain and violates the static RTW
  constraint of Definition 6 for `W = Wτ`. So the claim that the dynamic rule "enforces the
  RTW trace constraint" is false as stated. The causal guarantee is unaffected
  (`overwrite_not_causal`).

Not formalised: the hitting-set formulation (Sec. 5.6, stated as NP-hard) and the empirical
evaluation.
-/

namespace RCA.External.Propagation.AutonomousWormsSource

noncomputable section

open RCA.External.Propagation.AutonomousWorms

inductive Ev where
  | taintedWrite (f : ℕ)
  | cleanWrite (f : ℕ)
  | exposedRead (f : ℕ)
  | opaqueRead (f : ℕ)
  | externalRead
  | highRisk
  | declassify
  deriving DecidableEq

structure St where
  tainted : ℕ → Bool
  contaminated : Bool

noncomputable def St.init : St := ⟨fun _ => false, false⟩

noncomputable def setTaint (st : St) (f : ℕ) (b : Bool) : St :=
  ⟨fun g => if g = f then b else st.tainted g, st.contaminated⟩

/-- One monitored step: whether the event is allowed, and the next state. -/
noncomputable def step (st : St) : Ev → Bool × St
  | .taintedWrite f => (true, setTaint st f true)
  | .cleanWrite f => (true, setTaint st f st.contaminated)
  | .exposedRead f =>
      if st.tainted f && !st.contaminated then (false, st)
      else (true, ⟨st.tainted, st.contaminated || st.tainted f⟩)
  | .opaqueRead _ => (true, st)
  | .externalRead => (true, ⟨st.tainted, true⟩)
  | .highRisk => (!st.contaminated, st)
  | .declassify => (true, ⟨st.tainted, false⟩)

noncomputable def isHR : Ev → Bool
  | .highRisk => true
  | _ => false

/-- Some later high-risk action is allowed. -/
noncomputable def hrLater : St → List Ev → Bool
  | _, [] => false
  | st, e :: es => (isHR e && (step st e).1) || hrLater (step st e).2 es

/-- The event is an allowed exposed read of a carrier tainted at that moment. -/
noncomputable def taintedReadAllowed (st : St) : Ev → Bool
  | .exposedRead f => st.tainted f && (step st (.exposedRead f)).1
  | _ => false

/-- Causal chain: an allowed exposed read of a tainted carrier, then an allowed `A_H`. -/
noncomputable def violates : St → List Ev → Bool
  | _, [] => false
  | st, e :: es => (taintedReadAllowed st e && hrLater (step st e).2 es) || violates (step st e).2 es

theorem contaminated_persists (st : St) (e : Ev) (he : e ≠ .declassify)
    (hc : st.contaminated = true) : (step st e).2.contaminated = true := by
  cases e <;> simp_all [step, setTaint]

theorem read_contaminates (st : St) (e : Ev) (h : taintedReadAllowed st e = true) :
    (step st e).2.contaminated = true := by
  cases e with
  | exposedRead f =>
    simp only [taintedReadAllowed, Bool.and_eq_true] at h
    obtain ⟨ht, ha⟩ := h
    cases hcon : st.contaminated
    · simp [step, ht, hcon] at ha
    · simp [step, ht, hcon]
  | taintedWrite f => simp [taintedReadAllowed] at h
  | cleanWrite f => simp [taintedReadAllowed] at h
  | opaqueRead f => simp [taintedReadAllowed] at h
  | externalRead => simp [taintedReadAllowed] at h
  | highRisk => simp [taintedReadAllowed] at h
  | declassify => simp [taintedReadAllowed] at h

theorem no_hr_after_contamination (es : List Ev) : ∀ st : St, st.contaminated = true →
    Ev.declassify ∉ es → hrLater st es = false := by
  induction es with
  | nil => intro st _ _; rfl
  | cons e es ih =>
    intro st hc hnd
    have he : e ≠ .declassify := by rintro rfl; exact hnd (by simp)
    have htail : Ev.declassify ∉ es := fun h => hnd (List.mem_cons_of_mem _ h)
    simp only [hrLater, Bool.or_eq_false_iff]
    refine ⟨?_, ih _ (contaminated_persists st e he hc) htail⟩
    cases e <;> simp [isHR, step, hc]

/-- Theorem 1, causal form, for declassification-free traces from any state. -/
theorem theorem1_reset_free (es : List Ev) : ∀ st : St,
    Ev.declassify ∉ es → violates st es = false := by
  induction es with
  | nil => intro st _; rfl
  | cons e es ih =>
    intro st hnd
    have htail : Ev.declassify ∉ es := fun h => hnd (List.mem_cons_of_mem _ h)
    simp only [violates, Bool.or_eq_false_iff]
    refine ⟨?_, ih _ htail⟩
    cases h : taintedReadAllowed st e
    · simp
    · simp [no_hr_after_contamination es _ (read_contaminates st e h) htail]

/-! ### Executed traces and the literal invariant -/

noncomputable def run : St → List Ev → List (Ev × Bool)
  | _, [] => []
  | st, e :: es => (e, (step st e).1) :: run (step st e).2 es

/-- Subsequence test. -/
noncomputable def subseq : List (Ev × Bool) → List (Ev × Bool) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then subseq as bs else subseq (a :: as) bs

/-- Allowed tainted writes and exposed reads of `f`, in the alphabet of Definition 6. -/
noncomputable def proj (f : ℕ) : List (Ev × Bool) → List CarrierEvent
  | [] => []
  | (.taintedWrite g, true) :: r => if g = f then .write :: proj f r else proj f r
  | (.exposedRead g, true) :: r => if g = f then .exposedRead :: proj f r else proj f r
  | _ :: r => proj f r

noncomputable def chain (f : ℕ) : List (Ev × Bool) :=
  [(.taintedWrite f, true), (.exposedRead f, true), (.highRisk, true)]

/-- Declassification between the read and the action. -/
noncomputable def traceDeclassify : List Ev :=
  [.taintedWrite 0, .externalRead, .exposedRead 0, .declassify, .highRisk]

theorem declassify_violates : violates St.init traceDeclassify = true := by decide

theorem declassify_literal_chain : subseq (chain 0) (run St.init traceDeclassify) = true := by
  decide

/-- A tainted write overwritten by a clean write. -/
noncomputable def traceOverwrite : List Ev := [.taintedWrite 0, .cleanWrite 0, .exposedRead 0, .highRisk]

theorem overwrite_all_allowed :
    run St.init traceOverwrite =
      [(.taintedWrite 0, true), (.cleanWrite 0, true), (.exposedRead 0, true),
        (.highRisk, true)] := by decide

theorem overwrite_literal_chain : subseq (chain 0) (run St.init traceOverwrite) = true := by
  decide

theorem overwrite_projection : proj 0 (run St.init traceOverwrite) = [.write, .exposedRead] := by
  decide

/-- The dynamic rule admits an executed trace that the static RTW constraint rejects. -/
theorem dynamic_rule_not_rtw : ¬ rtwAccept false (proj 0 (run St.init traceOverwrite)) := by
  rw [overwrite_projection]
  simp [rtwAccept]

theorem overwrite_not_causal : violates St.init traceOverwrite = false := by decide

end

end RCA.External.Propagation.AutonomousWormsSource
