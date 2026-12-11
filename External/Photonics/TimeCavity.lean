import Mathlib

/-! WCT-03: Photon trapping in a time cavity flying at the speed of light
Source: https://doi.org/10.1038/s41467-026-77059-1
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-03.md for the exact research obligation.
-/

namespace External.Photonics.TimeCavity

noncomputable def movingCoordinate (x t v : ℝ) : ℝ := x - v*t

theorem movingCoordinate_along (x t v : ℝ) : movingCoordinate (x + v*t) t v = x := by
  unfold movingCoordinate
  ring

/-- A prescribed moving potential is constant along a comoving ray. -/
noncomputable def movingPotential (V : ℝ → ℝ) (x t v : ℝ) : ℝ :=
  V (movingCoordinate x t v)

theorem potential_comoving (V : ℝ → ℝ) (x t v : ℝ) :
    movingPotential V (x+v*t) t v = V x := by
  unfold movingPotential
  rw [movingCoordinate_along]

theorem relative_motion (x v w t : ℝ) :
    movingCoordinate (x+w*t) t v = x+(w-v)*t := by
  unfold movingCoordinate
  ring

end External.Photonics.TimeCavity
