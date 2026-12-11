import Mathlib

/-! WCT-08: Curvature-induced bound states in quantum wires
Source: https://doi.org/10.1103/rt1z-yf5j
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-08.md for the exact research obligation.
-/

namespace External.Curvature.QuantumWires

noncomputable def smoothProxy (κ : ℝ) : ℝ := -(κ^2)/4

theorem proxy_nonpositive (κ : ℝ) : smoothProxy κ ≤ 0 := by
  unfold smoothProxy
  nlinarith [sq_nonneg κ]

/-- Smooth curvature proxy only. Singular distributional potentials in the
paper require a separate self-adjoint operator domain. -/
theorem curvature_proxy_strict (κ : ℝ) (hκ : κ ≠ 0) : smoothProxy κ < 0 := by
  unfold smoothProxy
  have hp : 0 < κ^2 := sq_pos_of_ne_zero hκ
  linarith

theorem curvature_proxy_even (κ : ℝ) : smoothProxy (-κ) = smoothProxy κ := by
  unfold smoothProxy
  ring

end External.Curvature.QuantumWires
