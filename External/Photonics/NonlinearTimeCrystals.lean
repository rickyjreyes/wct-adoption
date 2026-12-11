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

/-- First-tongue discriminant of the conventional Mathieu rotating-wave
reduction with the reported constraint q=a*δ/2. The source normalization
and its relation to the full Maxwell system still require review. -/
noncomputable def gainDiscriminant (δ a : ℝ) : ℝ :=
    (a*δ/2)^2-(a-1)^2

noncomputable def gainCenter (δ : ℝ) : ℝ := 4/(4-δ^2)

/-- Completing the square recovers the reported exact reduced-model center. -/
theorem gain_gap (δ a : ℝ) (hd : 4-δ^2 ≠ 0) :
    gainDiscriminant δ (gainCenter δ) - gainDiscriminant δ a =
      (1-δ^2/4)*(a-gainCenter δ)^2 := by
  unfold gainDiscriminant gainCenter
  field_simp [hd]
  <;> ring

theorem gain_center_max (δ a : ℝ) (h : δ^2 < 4) :
    gainDiscriminant δ a ≤ gainDiscriminant δ (gainCenter δ) := by
  have hd : 4-δ^2 ≠ 0 := by linarith only [h]
  have hg := gain_gap δ a hd
  have hp : 0 ≤ (1-δ^2/4)*(a-gainCenter δ)^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

theorem gain_center_unique (δ a : ℝ) (h : δ^2 < 4)
    (ha : a ≠ gainCenter δ) :
    gainDiscriminant δ a < gainDiscriminant δ (gainCenter δ) := by
  have hd : 4-δ^2 ≠ 0 := by linarith only [h]
  have hg := gain_gap δ a hd
  have hp : 0 < (1-δ^2/4)*(a-gainCenter δ)^2 :=
    mul_pos (by linarith) (sq_pos_of_ne_zero (sub_ne_zero.mpr ha))
  linarith

end External.Photonics.NonlinearTimeCrystals
