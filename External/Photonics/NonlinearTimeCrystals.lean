import Mathlib

/-! WCT-09: Nonlinear wave dynamics in photonic time crystals
Source: https://doi.org/10.48550/arXiv.2608.13743
Illustrative starter mathematics, NOT a source-faithful formalization or evidence of adoption.
See Papers/WCT-09.md for the exact research obligation.
-/

namespace External.Photonics.NonlinearTimeCrystals

noncomputable def cubicRestoring (a b x : ℝ) : ℝ := a*x + b*x^3

theorem odd_restoring (a b x : ℝ) : cubicRestoring a b (-x) = -cubicRestoring a b x := by
  unfold cubicRestoring
  ring

end External.Photonics.NonlinearTimeCrystals
