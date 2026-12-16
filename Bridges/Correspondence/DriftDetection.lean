import Mathlib
import WCT.Pinned.RCADriftDetectors
import Bridges.Correspondence.AgentDrift

/-! # RCA #66 (arXiv 2601.04170, Rath): drift detection rule vs Wavelock RCA drift metrics

**External (I07).** The Agent Stability Index `ASI_t` is computed over rolling windows against
a behavioural baseline (the first 20 interactions). Drift is declared when `ASI < τ = 0.75` holds
for three consecutive windows. Here `rathFires τ a t` says the windows `t, t+1, t+2` all lie below
`τ`.

**Reyes.** Wavelock `RCADriftMetrics` (file bc14529, 2026-11-21; pinned verbatim in
`WCT.Pinned.RCADriftDetectors`). It separates an *anchored* latch, which compares each
observation with the committed baseline, from a *step* detector, which compares consecutive
observations. It proves that step detectors are evaded by slow ramps (counterexample 7,
`step_detector_evaded`) while the anchored latch fires (`kernel_latches_on_anchored`).

What is proved:

1. `rath_imp_anchored`. Rath's rule is an anchored rule with persistence. Under the
   deviation `1 − ASI` and threshold `1 − τ`, a Rath detection implies that the anchored latch
   fires at each of the three windows. In particular it fires at least two windows earlier
   (`anchored_two_windows_earlier`).
2. `transient_counterexample`. The converse fails: a one-window collapse to `ASI = 0` fires the
   anchored latch and never fires Rath's rule. Persistence trades sensitivity for robustness.
3. `ramp_step_evaded_rath_fires`. On the real slow ramp `ASI_t = 1 − εt`, every step detector
   with threshold `> ε` is silent, and Rath's rule fires. This is the real-valued analogue of
   Wavelock counterexample 7. The rule escapes it because, like the Wavelock latch, it is anchored.
4. `wavelock_ce7`. The pinned Wavelock counterexample 7 and the anchored latch, restated for the
   matrix.
5. `category_masking`. An obstruction internal to the external index: total collapse of the
   behavioural-boundary category (all three components `0`, all others `1`) leaves
   `ASI = 0.80 > 0.75`, so the I07 rule never fires on a whole-category failure. This parallels,
   without being the same statement as, Wavelock's `manipulated_reports_hide_any_deviation`:
   in both cases a detector that sees only an aggregate or report cannot see what the
   aggregate hides.

Classification: PARTIAL_MATCH for I07. The detection-rule component corresponds; the composite
weights have no Reyes counterpart. Anchored threshold detection with a persistence rule is a
statistical-process-control idea (Shewhart and run rules) and predates both sides. The Reyes
technical note cites Rath; that citation is recorded, but it is not evidence of adoption and does
not enter any score. -/

namespace Bridges.Correspondence.DriftDetection

/-- Rath I07: windows `t, t+1, t+2` all have `ASI < τ`. -/
def rathFires (τ : ℝ) (a : ℕ → ℝ) (t : ℕ) : Prop := a t < τ ∧ a (t + 1) < τ ∧ a (t + 2) < τ

/-- Anchored latch on a real deviation series, as in Wavelock `anchoredDetects`
(`θ ≤ deviation from the baseline`). -/
def anchoredFires (θ : ℝ) (dev : ℕ → ℝ) (t : ℕ) : Prop := θ ≤ dev t

/-- Step detector on a real series, as in Wavelock `stepDetects`
(`θ ≤ |difference of consecutive observations|`). -/
def stepFires (θ : ℝ) (a : ℕ → ℝ) (t : ℕ) : Prop := θ ≤ |a (t + 1) - a t|

theorem rath_imp_anchored (τ : ℝ) (a : ℕ → ℝ) (t : ℕ) (h : rathFires τ a t) :
    anchoredFires (1 - τ) (fun s => 1 - a s) t ∧
      anchoredFires (1 - τ) (fun s => 1 - a s) (t + 1) ∧
      anchoredFires (1 - τ) (fun s => 1 - a s) (t + 2) := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> simp only [anchoredFires] <;> linarith

/-- A Rath detection is declared at window `t + 2`; the anchored latch has fired by window `t`. -/
theorem anchored_two_windows_earlier (τ : ℝ) (a : ℕ → ℝ) (T : ℕ)
    (h : ∃ t, t + 2 = T ∧ rathFires τ a t) :
    ∃ t, t + 2 ≤ T ∧ anchoredFires (1 - τ) (fun s => 1 - a s) t := by
  obtain ⟨t, rfl, ht⟩ := h
  exact ⟨t, le_rfl, (rath_imp_anchored τ a t ht).1⟩

/-- A one-window collapse of the index to `0`. -/
def dip (t : ℕ) : ℝ := if t = 0 then 0 else 1

/-- One-window collapse: the anchored latch fires, Rath's rule never does. -/
theorem transient_counterexample :
    anchoredFires (1 - 0.75) (fun s => 1 - dip s) 0 ∧ ∀ t, ¬ rathFires 0.75 dip t := by
  refine ⟨?_, ?_⟩
  · norm_num [anchoredFires, dip]
  · rintro t ⟨-, h1, -⟩
    norm_num [dip] at h1

/-- Slow ramp `ASI_t = 1 − εt`: every step detector with threshold `θ > ε` is silent forever,
and Rath's rule fires at some window. -/
theorem ramp_step_evaded_rath_fires (ε θ τ : ℝ) (hε : 0 < ε) (hθ : ε < θ) :
    (∀ t, ¬ stepFires θ (fun s => 1 - ε * s) t) ∧ ∃ t, rathFires τ (fun s => 1 - ε * s) t := by
  refine ⟨?_, ?_⟩
  · intro t h
    have e : (1 - ε * ((t + 1 : ℕ) : ℝ)) - (1 - ε * (t : ℝ)) = -ε := by push_cast; ring
    simp only [stepFires, e, abs_neg, abs_of_pos hε] at h
    linarith
  · obtain ⟨n, hn⟩ := exists_nat_gt ((1 - τ) / ε)
    have h := (div_lt_iff₀ hε).1 hn
    refine ⟨n, ?_, ?_, ?_⟩ <;> (dsimp only; (try push_cast); nlinarith)

/-- The pinned Wavelock counterexample 7 and the anchored latch on the same ramp. -/
theorem wavelock_ce7 (θ D : ℕ) (hθ : 2 ≤ θ) (hθD : θ ≤ D) :
    WaveLockProofs.RCA.stepDetects θ (WaveLockProofs.RCA.ramp D) = false ∧
      WaveLockProofs.RCA.anchoredDetects θ [0] (WaveLockProofs.RCA.ramp D) = true :=
  ⟨(WaveLockProofs.RCA.step_detector_evaded θ D hθ).1,
    WaveLockProofs.RCA.kernel_latches_on_anchored θ D hθD⟩

/-- Whole-category collapse is invisible to the I07 rule: behavioural boundaries all `0`,
everything else `1`, gives `ASI = 0.8`, which is not below `0.75`. -/
theorem category_masking :
    AgentDrift.asi (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 0) = 0.8 ∧
      ¬ AgentDrift.asi (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 0) < 0.75 := by
  have h : AgentDrift.asi (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 0) = 0.8 := by
    simp only [AgentDrift.asi]; norm_num
  exact ⟨h, by rw [h]; norm_num⟩

/-- Hence a constant series of such windows never fires Rath's rule. -/
theorem category_masking_never_fires (t : ℕ) :
    ¬ rathFires 0.75
      (fun _ => AgentDrift.asi (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 0)) t := by
  rintro ⟨h, -, -⟩
  exact category_masking.2 h

/-- Nonvacuity of `rathFires`: a series constantly at `0.5` fires at every window. -/
theorem rath_nonvacuous (t : ℕ) : rathFires 0.75 (fun _ => 0.5) t := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

end Bridges.Correspondence.DriftDetection
