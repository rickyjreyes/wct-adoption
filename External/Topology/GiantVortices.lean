import Mathlib

/-! WCT-02: Emergence of giant vortices under nonlinear rotation with attractive interactions in a toroidal condensate
Source: https://doi.org/10.48550/arXiv.2607.19840
Illustrative starter mathematics, NOT a source-faithful formalization or evidence of adoption.
See Papers/WCT-02.md for the exact research obligation.
-/

namespace External.Topology.GiantVortices

noncomputable def sectorEnergy (a b : ℝ) (w : ℤ) : ℝ := a * (w : ℝ)^2 - b * (w : ℝ)

theorem zero_sector (a b : ℝ) : sectorEnergy a b 0 = 0 := by
  simp [sectorEnergy]

end External.Topology.GiantVortices
