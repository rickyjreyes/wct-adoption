import WCT.Pinned.RCAObservation
import RCA.External.Oversight.RewardHacking

namespace Bridges.ObservationRCA
open WaveLockProofs.RCA

/-- A reporting channel with no fidelity constraint cannot support an exact
threshold detector even on singleton observations. This derives a model-level
limit consistent with the external reward-hacking study, not empirical equivalence. -/
def exactReportDetector (θ : ℕ) (d : List ℤ → Bool) : Prop :=
  ∀ truth reported : List ℤ, truth.length = 1 → reported.length = 1 →
    d reported = decide (θ ≤ l1 truth [0])

theorem no_exact_unconstrained_report_detector (θ : ℕ) (hθ : 0 < θ) :
    ¬ ∃ d : List ℤ → Bool, exactReportDetector θ d := by
  rintro ⟨d, hd⟩
  have ha : d [0] = false := by
    simpa [l1, not_le.mpr hθ] using hd [0] [0] (by simp) (by simp)
  have hb : d [0] = true := by
    simpa [l1] using hd [(θ : ℤ)] [0] (by simp) (by simp)
  rw [ha] at hb
  contradiction

end Bridges.ObservationRCA
