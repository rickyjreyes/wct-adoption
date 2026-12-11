import Mathlib

/-! WCT-03: Photon trapping in a time cavity flying at the speed of light
Source: https://doi.org/10.1038/s41467-026-77059-1
Illustrative starter mathematics, NOT a source-faithful formalization or evidence of adoption.
See Papers/WCT-03.md for the exact research obligation.
-/

namespace External.Photonics.TimeCavity

noncomputable def movingCoordinate (x t v : ℝ) : ℝ := x - v*t

theorem movingCoordinate_along (x t v : ℝ) : movingCoordinate (x + v*t) t v = x := by
  unfold movingCoordinate
  ring

end External.Photonics.TimeCavity
