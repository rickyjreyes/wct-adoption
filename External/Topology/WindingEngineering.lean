import Mathlib

/-! WCT-06: Engineering the winding number of a toroidal Bose condensate by accelerating dark solitons
Source: https://doi.org/10.1103/l9b2-pt7r
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-06.md for the exact research obligation.
Fourth pass (source arXiv 2412.07101v2, probable match by content): `grayJump u = 2 arccos u` agrees with the source phase jump only modulo 2π, and `acceleration_changes_winding` gets the right net count by a mechanism the source does not use. See `WindingEngineeringSource`.
-/

namespace External.Topology.WindingEngineering

def phaseSlip (w slip : ℤ) : ℤ := w + slip

theorem compose_slips (w a b : ℤ) : phaseSlip (phaseSlip w a) b = phaseSlip w (a+b) := by
  simp [phaseSlip, add_assoc]

theorem reversed_slip_restores (w d : ℤ) :
    phaseSlip (phaseSlip w d) (-d) = w := by
  simp [phaseSlip, add_assoc]

theorem change_requires_nonzero_slip (w d : ℤ) :
    phaseSlip w d ≠ w ↔ d ≠ 0 := by
  unfold phaseSlip
  omega


/-! ## Gray-soliton phase jump and the unit winding change

For the 1D defocusing NLS gray soliton with velocity `u` (in units of the
sound speed, `|u| ≤ 1`), the phase jump across the soliton is
`Δ(u) = 2 arccos u` (standard closed form; source normalisation unverified).
On a ring the total phase `Δ + background = 2π w`. Accelerating the soliton
from `u = 1` (no jump) through the black soliton `u = 0` (jump `π`) to
`u = -1` changes `Δ` by exactly `2π`, so with the background phase restored
the winding number changes by exactly one. -/

noncomputable def grayJump (u : ℝ) : ℝ := 2 * Real.arccos u

theorem grayJump_endpoints : grayJump 1 = 0 ∧ grayJump 0 = Real.pi ∧ grayJump (-1) = 2*Real.pi := by
  refine ⟨by simp [grayJump], by simp [grayJump]; ring, by simp [grayJump]⟩

theorem grayJump_strictAnti : StrictAntiOn grayJump (Set.Icc (-1) 1) := by
  intro x hx y hy hxy
  unfold grayJump
  have := Real.strictAntiOn_arccos hx hy hxy
  linarith

theorem grayJump_range (u : ℝ) : 0 ≤ grayJump u ∧ grayJump u ≤ 2*Real.pi := by
  unfold grayJump
  constructor
  · linarith [Real.arccos_nonneg u]
  · linarith [Real.arccos_le_pi u]

/-- Winding bookkeeping: if `Δ(u) + B = 2π w` before and after, the background
phase `B` is restored, and the soliton is driven from `u = 1` to `u = -1`, then
the winding increases by exactly one. -/
theorem acceleration_changes_winding (B : ℝ) (w₀ w₁ : ℤ)
    (h₀ : grayJump 1 + B = 2*Real.pi*w₀) (h₁ : grayJump (-1) + B = 2*Real.pi*w₁) :
    w₁ = w₀ + 1 := by
  obtain ⟨e1, -, e3⟩ := grayJump_endpoints
  rw [e1] at h₀; rw [e3] at h₁
  have hp := Real.pi_pos
  have : (w₁ : ℝ) = w₀ + 1 := by
    have := mul_left_cancel₀ (by positivity : (2*Real.pi) ≠ 0)
      (show 2*Real.pi*(w₁:ℝ) = 2*Real.pi*((w₀:ℝ)+1) by linarith)
    exact this
  exact_mod_cast this

end External.Topology.WindingEngineering
