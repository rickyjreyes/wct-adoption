import RCA.External.Propagation.AutonomousWorms
import WCT.Pinned.RCAKernel

/-! # RCA-02 ↔ pinned Wavelock RCA latch kernel

Exact language correspondence between the external projected re-entry
monitor (R*W*, `rtwAccept`) and the pinned RCA reference kernel `fold`,
restricted to a two-letter alphabet without policy updates or resets:

* external `write`        ↦ kernel `observe` of a vector at deviation `θ`
* external `exposedRead`  ↦ kernel `execute 0` (pre-action guard)

On this fragment the kernel accepts a trace iff the external monitor does
(`kernel_fragment_iff_rtw`). On the full kernel alphabet the correspondence
is strict: a credential-bound reset lets the kernel accept an execute after a
hazard, which the external monitor can never accept (`kernel_reset_escapes_rtw`).
This is a mathematical correspondence of two automata, not evidence of
adoption or of equivalent empirical behaviour. -/

namespace Bridges.LatchRTW

open RCA.External.Propagation.AutonomousWorms WaveLockProofs.RCA

/-- Encoding of an external carrier trace into kernel records;
`n` is the last used sequence number and `θ` the latch threshold. -/
def encode (θ : ℕ) : ℕ → List CarrierEvent → List Rec
  | _, [] => []
  | n, .exposedRead :: es => .execute 0 :: encode θ n es
  | n, .write :: es => .observe (n+1) [(θ : ℤ)] :: encode θ (n+1) es

/-- Views in the fragment: baseline `[0]`, threshold `θ ≥ 1`, nothing prohibited. -/
def FragmentView (θ n : ℕ) (v : View) : Prop :=
  v.baseline = [0] ∧ v.policy.threshold = θ ∧ v.policy.prohibited = [] ∧ v.lastSeq ≤ n

theorem kernel_fragment_iff_rtw (vf : CredOK) (θ : ℕ) :
    ∀ (es : List CarrierEvent) (n : ℕ) (pre : List Rec) (v : View),
      FragmentView θ n v →
      ((fold vf pre v (encode θ n es)).isSome = true ↔ rtwAccept v.locked es) := by
  intro es
  induction es with
  | nil => intro n pre v _; simp [encode, fold, rtwAccept]
  | cons e es ih =>
    intro n pre v hv
    obtain ⟨hb, ht, hp, hs⟩ := hv
    cases e with
    | exposedRead =>
      cases hl : v.locked with
      | true =>
        simp [encode, fold, admissible, View.authorizes, hl, rtwAccept]
      | false =>
        have hadm : admissible vf pre v (.execute 0) = true := by
          simp [admissible, View.authorizes, hl, hp]
        simp only [encode, fold, hadm, if_true, next, rtwAccept, true_and]
        have := ih n (pre ++ [.execute 0]) v ⟨hb, ht, hp, hs⟩
        rw [hl] at this
        exact this
    | write =>
      have hadm : admissible vf pre v (.observe (n+1) [(θ : ℤ)]) = true := by
        simp [admissible, hb]; omega
      simp only [encode, fold, hadm, if_true, rtwAccept]
      have hv' : FragmentView θ (n+1) (next v (.observe (n+1) [(θ : ℤ)])) := by
        simp [FragmentView, next, hb, ht, hp]
      have := ih (n+1) (pre ++ [.observe (n+1) [(θ : ℤ)]]) _ hv'
      have hlock : (next v (.observe (n+1) [(θ : ℤ)])).locked = true := by
        simp [next, hb, ht, l1]
      rw [hlock] at this
      exact this

/-- Combined with the external language theorem: from an unlocked fragment
view, the kernel accepts an encoded trace iff it has the form `Rⁿ Wᵏ`. -/
theorem kernel_fragment_language (vf : CredOK) (θ n : ℕ) (pre : List Rec) (v : View)
    (hv : FragmentView θ n v) (hl : v.locked = false) (es : List CarrierEvent) :
    (fold vf pre v (encode θ n es)).isSome = true ↔
      ∃ a b, es = List.replicate a .exposedRead ++ List.replicate b .write := by
  rw [kernel_fragment_iff_rtw vf θ es n pre v hv, hl, rtwAccept_false_iff]

/-- Strictness: with a credential that is valid, the full kernel accepts
hazard → below-threshold observation → reset → execute; the projected external
pattern (write, then exposed read) is rejected by the external monitor. -/
theorem kernel_reset_escapes_rtw :
    let v : View := ⟨0, [0], ⟨0, 1, []⟩, 0, 0, false⟩
    let trace : List Rec := [.observe 1 [1], .observe 2 [0], .reset 0, .execute 0]
    (fold (fun _ _ => true) [] v trace).isSome = true ∧
      ¬ rtwAccept false [.write, .exposedRead] := by
  refine ⟨by decide, rtw_rejects_write_read⟩

/-- Without a valid credential the same trace fails closed, so the escape in
`kernel_reset_escapes_rtw` depends exactly on the credential oracle. -/
theorem kernel_reset_needs_credential :
    let v : View := ⟨0, [0], ⟨0, 1, []⟩, 0, 0, false⟩
    let trace : List Rec := [.observe 1 [1], .observe 2 [0], .reset 0, .execute 0]
    (fold (fun _ _ => false) [] v trace).isSome = false := by
  decide

end Bridges.LatchRTW
