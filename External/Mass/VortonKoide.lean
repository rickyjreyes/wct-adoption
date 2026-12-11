import Mathlib

/-! WCT-04: The Geometric Origin of the Koide Relation in the DSM-861 Vorton Manifold: The Lepton Mass Ratio as an Exact 45° Topological Inclination
Source: https://doi.org/10.5281/zenodo.21195612
Illustrative starter mathematics, NOT a source-faithful formalization or evidence of adoption.
See Papers/WCT-04.md for the exact research obligation.
-/

namespace External.Mass.VortonKoide

noncomputable def coneConstraint (x y z : ℝ) : Prop := (x+y+z)^2 = 3*(x^2+y^2+z^2)/2

theorem scaled_cone (x y z c : ℝ) (h : coneConstraint x y z) : coneConstraint (c*x) (c*y) (c*z) := by
  unfold coneConstraint at *
  calc
    (c*x + c*y + c*z)^2 = c^2 * (x+y+z)^2 := by ring
    _ = c^2 * (3*(x^2+y^2+z^2)/2) := by rw [h]
    _ = 3*((c*x)^2+(c*y)^2+(c*z)^2)/2 := by ring

end External.Mass.VortonKoide
