import Mathlib

/-! WCT-02: Emergence of giant vortices under nonlinear rotation with attractive interactions in a toroidal condensate
Source: https://doi.org/10.48550/arXiv.2607.19840
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-02.md for the exact research obligation.
-/

namespace External.Topology.GiantVortices

noncomputable def sectorEnergy (a b : ℝ) (w : ℤ) : ℝ := a * (w : ℝ)^2 - b * (w : ℝ)

theorem zero_sector (a b : ℝ) : sectorEnergy a b 0 = 0 := by
  simp [sectorEnergy]

/-- Exact comparison in a reduced quadratic winding-sector energy, not the
nonlinear Gross–Pitaevskii model of the source. -/
theorem adjacent_energy_difference (a b : ℝ) (w : ℤ) :
    sectorEnergy a b (w+1) - sectorEnergy a b w = a*(2*(w : ℝ)+1)-b := by
  simp only [sectorEnergy, Int.cast_add, Int.cast_one]
  ring

theorem adjacent_preferred (a b : ℝ) (w : ℤ)
    (h : a*(2*(w : ℝ)+1) < b) :
    sectorEnergy a b (w+1) < sectorEnergy a b w := by
  have hd := adjacent_energy_difference a b w
  linarith

end External.Topology.GiantVortices
