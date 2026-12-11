import Mathlib

/-! WCT-08: Curvature-induced bound states in quantum wires
Source: https://doi.org/10.1103/rt1z-yf5j
Illustrative starter mathematics, NOT a source-faithful formalization or evidence of adoption.
See Papers/WCT-08.md for the exact research obligation.
-/

namespace External.Curvature.QuantumWires

noncomputable def smoothProxy (κ : ℝ) : ℝ := -(κ^2)/4

theorem proxy_nonpositive (κ : ℝ) : smoothProxy κ ≤ 0 := by
  unfold smoothProxy
  nlinarith [sq_nonneg κ]

end External.Curvature.QuantumWires
