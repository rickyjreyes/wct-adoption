import Mathlib

/-! Verbatim two definitions/results extracted from the pinned Wavelock RCA
proposed model (see WCT/Pinned/README.md). Not an independently validated detector. -/
namespace WaveLockProofs.RCA

def l1 : List ℤ → List ℤ → ℕ
  | a :: u, b :: v => (a - b).natAbs + l1 u v
  | _, _ => 0

theorem manipulated_reports_hide_any_deviation (θ D : ℕ) (hθ : 1 ≤ θ) :
    let truth : List ℤ := [(D : ℤ)]
    let reported : List ℤ := [0]
    D ≤ l1 truth [0] ∧ l1 reported [0] < θ := by
  simp [l1]; omega

end WaveLockProofs.RCA
