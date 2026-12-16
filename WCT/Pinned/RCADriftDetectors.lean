import Mathlib
import WCT.Pinned.RCAObservation

/-! Verbatim excerpt of `lean/WaveLockProofs/RCADriftMetrics.lean` at rickyjreyes/Wavelock
51cf16a5e00d7612bab0ba3019522b08483c7978 (status in source: PROPOSED_MODEL; file added in
bc14529, 2026-11-21). Copied: lines 57–85 (`l1` lemmas through `l1_triangle`), lines 98–120 (`steps`, `path`, `steps_snoc`, `path_snoc`) and
lines 139–207 (`stepDetects`, `anchoredDetects`, the slow ramp, counterexample 7
`step_detector_evaded`, `kernel_latches_on_anchored`, `anchoredDetects_mono`,
`path_drift_without_deviation`) and lines 266–298 (`measured_dev_bounds`, the two band
theorems, counterexamples 11 and 12). `l1` is imported unchanged from `WCT.Pinned.RCAObservation`.
The `Dim` predicate and the `RCAAgentState`-dependent lemmas are omitted. No definition,
statement or proof is modified. -/

namespace WaveLockProofs
namespace RCA

theorem l1_nil_left (v : List ℤ) : l1 [] v = 0 := by cases v <;> rfl

theorem l1_nil_right (u : List ℤ) : l1 u [] = 0 := by cases u <;> rfl

theorem l1_cons (a b : ℤ) (u v : List ℤ) : l1 (a :: u) (b :: v) = (a - b).natAbs + l1 u v := rfl

theorem l1_self : ∀ u : List ℤ, l1 u u = 0
  | [] => rfl
  | a :: u => by simp [l1_cons, l1_self u]

theorem l1_comm : ∀ u v : List ℤ, l1 u v = l1 v u
  | [], v => by rw [l1_nil_left, l1_nil_right]
  | a :: u, [] => rfl
  | a :: u, b :: v => by
    have : (a - b).natAbs = (b - a).natAbs := by rw [← Int.natAbs_neg, neg_sub]
    rw [l1_cons, l1_cons, l1_comm u v, this]

theorem l1_triangle : ∀ u v w : List ℤ, u.length = v.length → v.length = w.length →
    l1 u w ≤ l1 u v + l1 v w
  | [], _, _, _, _ => by simp [l1_nil_left]
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h
  | a :: u, b :: v, c :: w, h1, h2 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    rw [l1_cons, l1_cons, l1_cons]
    have := l1_triangle u v w h1 h2
    have hab : (a - c).natAbs ≤ (a - b).natAbs + (b - c).natAbs := by
      have := Int.natAbs_add_le (a - b) (b - c); simpa using this
    omega

/-- Step deviations of a trace of observations. -/
def steps : List (List ℤ) → List ℕ
  | o :: o' :: os => l1 o' o :: steps (o' :: os)
  | _ => []

/-- Accumulated drift: the length of the observed path. -/
def path (os : List (List ℤ)) : ℕ := (steps os).sum

theorem steps_snoc : ∀ (os : List (List ℤ)) (o x : List ℤ),
    steps (o :: os ++ [x]) = steps (o :: os) ++ [l1 x ((o :: os).getLast (by simp))]
  | [], o, x => by simp [steps]
  | y :: os, o, x => by
    have := steps_snoc os y x
    simp only [List.cons_append] at this ⊢
    simp only [steps, this, List.cons_append, List.getLast_cons_cons]

/-- Accumulated drift only grows. -/
theorem path_snoc (os : List (List ℤ)) (o x : List ℤ) :
    path (o :: os ++ [x]) = path (o :: os) + l1 x ((o :: os).getLast (by simp)) := by
  unfold path; rw [steps_snoc, List.sum_append, List.sum_singleton]

/-- A per-step detector fires when one step deviation reaches `θ`. -/
def stepDetects (θ : ℕ) (os : List (List ℤ)) : Bool := (steps os).any fun s => decide (θ ≤ s)

/-- The anchored detector fires when one observation deviates from the baseline by `θ`. -/
def anchoredDetects (θ : ℕ) (b : List ℤ) (os : List (List ℤ)) : Bool :=
  os.any fun o => decide (θ ≤ l1 o b)

/-- The slow ramp `[0], [1], …, [D]`. -/
def ramp : ℕ → List (List ℤ)
  | 0 => [[0]]
  | n + 1 => ramp n ++ [[((n + 1 : ℕ) : ℤ)]]

theorem ramp_cons : ∀ n, ∃ os, ramp n = [0] :: os
  | 0 => ⟨[], rfl⟩
  | n + 1 => by
    obtain ⟨os, h⟩ := ramp_cons n
    exact ⟨os ++ [[((n + 1 : ℕ) : ℤ)]], by simp [ramp, h]⟩

theorem ramp_getLast : ∀ n (h : ramp n ≠ []), (ramp n).getLast h = [(n : ℤ)]
  | 0, _ => rfl
  | n + 1, _ => by simp [ramp]

theorem steps_ramp_all_one : ∀ D, ∀ s ∈ steps (ramp D), s = 1
  | 0 => by simp [ramp, steps]
  | n + 1 => by
    obtain ⟨os, h⟩ := ramp_cons n
    intro s hs
    have e : ramp (n + 1) = [0] :: os ++ [[((n + 1 : ℕ) : ℤ)]] := by simp [ramp, h]
    rw [e, steps_snoc] at hs
    rcases List.mem_append.1 hs with hs | hs
    · exact steps_ramp_all_one n s (by rw [h]; exact hs)
    · rw [List.mem_singleton] at hs; subst hs
      have hl : ([0] :: os).getLast (List.cons_ne_nil _ _) = [(n : ℤ)] := by
        have := ramp_getLast n (by simp [h]); simp only [h] at this; exact this
      rw [hl]; simp [l1]

/-- **Counterexample 7.**  For every step threshold `θ ≥ 2` and every target deviation `D`, the
slow ramp to `D` never triggers the step detector although its final state deviates by `D` from
the baseline `[0]`. -/
theorem step_detector_evaded (θ D : ℕ) (hθ : 2 ≤ θ) :
    stepDetects θ (ramp D) = false ∧ l1 [(D : ℤ)] [0] = D := by
  constructor
  · simp only [stepDetects, List.any_eq_false, decide_eq_true_eq, not_le]
    intro s hs; rw [steps_ramp_all_one D s hs]; omega
  · simp [l1]

/-- The kernel's anchored latch on the same ramp: with threshold `θ ≤ D` it fires. -/
theorem kernel_latches_on_anchored (θ D : ℕ) (hθD : θ ≤ D) :
    anchoredDetects θ [0] (ramp D) = true := by
  simp only [anchoredDetects, List.any_eq_true, decide_eq_true_eq]
  have hne : ramp D ≠ [] := by obtain ⟨os, h⟩ := ramp_cons D; simp [h]
  refine ⟨[(D : ℤ)], ?_, by simpa [l1] using hθD⟩
  rw [← ramp_getLast D hne]; exact List.getLast_mem hne

/-- **Threshold monotonicity.**  Lowering the threshold can only add detections. -/
theorem anchoredDetects_mono {θ θ' : ℕ} (h : θ' ≤ θ) (b : List ℤ) (os : List (List ℤ))
    (hd : anchoredDetects θ b os = true) : anchoredDetects θ' b os = true := by
  simp only [anchoredDetects, List.any_eq_true, decide_eq_true_eq] at hd ⊢
  obtain ⟨o, ho, hθ⟩ := hd
  exact ⟨o, ho, le_trans h hθ⟩

/-- **Accumulated drift is not a hazard measure.**  An oscillating trace accumulates path drift
without bound while never leaving distance 1 of the baseline: thresholding `path` would raise
alarms on a system that never moved (the minimal counterexample to "large accumulated drift means
large deviation"); the correct relation is the upper bound `dev_le_path`. -/
theorem path_drift_without_deviation :
    path [[0], [1], [0], [1], [0], [1], [0]] = 6 ∧
      anchoredDetects 2 [0] [[0], [1], [0], [1], [0], [1], [0]] = false := by
  decide


/-! ## False positives and false negatives under bounded measurement noise -/

/-- The measured and true deviations differ by at most the measurement error. -/
theorem measured_dev_bounds {m t b : List ℤ} (hm : m.length = t.length) (ht : t.length = b.length)
    {ε : ℕ} (hε : l1 m t ≤ ε) : l1 t b ≤ l1 m b + ε ∧ l1 m b ≤ l1 t b + ε := by
  constructor
  · have := l1_triangle t m b hm.symm (hm.trans ht)
    rw [l1_comm t m] at this; omega
  · have := l1_triangle m t b hm ht; omega

/-- **No false negative outside the band (`CONDITIONAL` on the noise bound).** -/
theorem no_false_negative_outside_band {m t b : List ℤ} (hm : m.length = t.length)
    (ht : t.length = b.length) {ε θ : ℕ} (hε : l1 m t ≤ ε) (htrue : θ + ε ≤ l1 t b) :
    θ ≤ l1 m b := by
  have := (measured_dev_bounds hm ht hε).1; omega

/-- **No false positive outside the band (`CONDITIONAL` on the noise bound).** -/
theorem no_false_positive_outside_band {m t b : List ℤ} (hm : m.length = t.length)
    (ht : t.length = b.length) {ε θ : ℕ} (hε : l1 m t ≤ ε) (htrue : l1 t b + ε < θ) :
    l1 m b < θ := by
  have := (measured_dev_bounds hm ht hε).2; omega

/-- **Counterexample 11 (false positive).**  True state `[4]` is safe for threshold 5; a
measurement error of 1 reports `[5]` and the latch fires. -/
theorem false_positive_in_band :
    l1 [4] [0] < 5 ∧ l1 [5] [4] ≤ 1 ∧ 5 ≤ l1 [5] [0] := by decide

/-- **Counterexample 12 (false negative).**  True state `[5]` reaches threshold 5; a measurement
error of 1 reports `[4]` and the latch does not fire. -/
theorem false_negative_in_band :
    5 ≤ l1 [5] [0] ∧ l1 [4] [5] ≤ 1 ∧ l1 [4] [0] < 5 := by decide


end RCA
end WaveLockProofs
