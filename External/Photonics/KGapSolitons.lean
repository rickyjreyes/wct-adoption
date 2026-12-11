import Mathlib

/-! WCT-10: Time domain Stokes mechanism of pair correlated k gap solitons in nonlinear photonic time crystal slabs
Source: https://doi.org/10.48550/arXiv.2607.07340
Illustrative starter mathematics, NOT a source-faithful formalization or evidence of adoption.
See Papers/WCT-10.md for the exact research obligation.
-/

namespace External.Photonics.KGapSolitons

noncomputable def pairMismatch (k₁ k₂ : ℝ) : ℝ := k₁+k₂

theorem opposite_pair (k : ℝ) : pairMismatch k (-k) = 0 := by
  simp [pairMismatch]

end External.Photonics.KGapSolitons
