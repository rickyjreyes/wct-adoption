import Mathlib
import WCT.Pinned.RCAObservation

/-! Verbatim excerpt of `lean/WaveLockProofs/RCADriftMetrics.lean` at rickyjreyes/Wavelock
51cf16a5e00d7612bab0ba3019522b08483c7978 (status in source: PROPOSED_MODEL; file added in
bc14529, 2026-11-21). Copied: lines 98–120 (`steps`, `path`, `steps_snoc`, `path_snoc`) and
lines 139–207 (`stepDetects`, `anchoredDetects`, the slow ramp, counterexample 7
`step_detector_evaded`, `kernel_latches_on_anchored`, `anchoredDetects_mono`,
`path_drift_without_deviation`). `l1` is imported unchanged from `WCT.Pinned.RCAObservation`.
The `Dim` predicate and the `RCAAgentState`-dependent lemmas are omitted. No definition,
statement or proof is modified. -/

namespace WaveLockProofs
namespace RCA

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

end RCA
end WaveLockProofs
