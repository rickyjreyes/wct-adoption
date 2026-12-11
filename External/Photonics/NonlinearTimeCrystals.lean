import Mathlib

/-! WCT-09: Nonlinear wave dynamics in photonic time crystals
Source: https://doi.org/10.48550/arXiv.2608.13743
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-09.md for the exact research obligation.
-/

namespace External.Photonics.NonlinearTimeCrystals

noncomputable def cubicRestoring (a b x : ℝ) : ℝ := a*x + b*x^3

theorem odd_restoring (a b x : ℝ) : cubicRestoring a b (-x) = -cubicRestoring a b x := by
  unfold cubicRestoring
  ring

/-- Nonlinear Mathieu restoring coefficient, with modulation imposed externally.
Parameterization is a conventional reduced form, pending exact source normalization. -/
noncomputable def mathieuRestoring (a q b t x : ℝ) : ℝ :=
    (a-2*q*Real.cos (2*t))*x+b*x^3

theorem unmodulated_restoring (a b t x : ℝ) :
    mathieuRestoring a 0 b t x = cubicRestoring a b x := by
  simp [mathieuRestoring, cubicRestoring]

theorem mathieu_odd (a q b t x : ℝ) :
    mathieuRestoring a q b t (-x) = -mathieuRestoring a q b t x := by
  unfold mathieuRestoring
  ring

end External.Photonics.NonlinearTimeCrystals
