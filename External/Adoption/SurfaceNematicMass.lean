import Mathlib

/-! # J. A. Santiago and F. Monroy, "Mass Generation from Embedding Geometry in Surface
Nematics", arXiv 2605.19183 v1 (18 May 2026)

Identity: permanent identifier `10.48550/arXiv.2605.19183`; inventory internal id 29;
displayed physics ledger rank 28 (requested case #28 of the original fifteen). Inventory
related claim: MASS-002. No adoption conclusion is drawn in this module.

Source equations (full v1 text read): eq. (5) `(−∇² + m²(x)) χₙ = ρ`; eq. (6)
`m² = K² − 2K_G = K_ab K^ab` "where K and K_G are the local mean and Gaussian curvatures";
eq. (7) `ρ = 2π Σ qᵢ δ_S − K_G`; eq. (18) cylinder `m² = 1/R²`; eq. (19) cylinder propagator
`G ∼ e^{−|s−s′|/R}/(4π)`; eq. (20) sphere `K_G = 1/R²`, `m² = 2/R²`.

Results:
* `mass_identity_trace`: with `K = k₁ + k₂` (trace of the shape operator) eq. (6) holds:
  `K² − 2K_G = k₁² + k₂²`.
* `mass_identity_fails_for_average` (convention error): with the averaged mean curvature
  `H = (k₁ + k₂)/2` the identity is false (cylinder `R = 1`). Eq. (6) therefore needs the trace
  convention; the paper's words "mean curvature" are inconsistent with (6), (18) and (20) unless
  "mean" means trace. The sphere under the average convention would give `m² = −1/R² < 0`
  (`sphere_average_convention_negative`).
* `cylinder_mass`, `sphere_mass`: eqs. (18) and (20).
* `yukawa_solves`: `e^{−m s}` solves `f'' = m² f`, the homogeneous 1-D form of (5).
* `cylinder_propagator_prefactor`: the zero-angular-mode Green function on a cylinder of
  circumference `2πR` is `e^{−m|s|}/(2m · 2πR)`; with `m = 1/R` its prefactor is `1/(4π)`,
  confirming eq. (19).

Comparison with WCT (MASS-002, Reyes 2025-11-14, eqs. (3.2)–(3.3), (11.2)): the WCT
geometric scalar of a curve is `σ = √(κ² + τ²)` (Frenet curvature and torsion) and the rest
energy is `E = ħc⟨σ⟩_w`, linear in `σ`. The external mass is `m = √(k₁² + k₂²)` built from
the two principal curvatures of a surface.
Both are root sums of squares of two geometric invariants; that is a shared algebraic form,
nothing more (not stated as a theorem because it carries no content beyond the definitions).
* `no_universal_constant_relating_sigma_and_mass`: the matching that sends a circle of radius
  `R` (`κ = 1/R, τ = 0`) to the cylinder of the same radius gives `m² = σ²`, but the sphere
  (`m² = 2/R²`) has no curve counterpart with the same ratio. No single constant `c` satisfies
  `m² = c σ²` on both benchmark geometries under the matching circle ↦ cylinder, circle ↦ sphere.
-/

namespace External.Adoption.SurfaceNematicMass

/-- Eq. (6) with the trace convention `K = k₁ + k₂`, `K_G = k₁ k₂`. -/
theorem mass_identity_trace (k1 k2 : ℝ) :
    (k1 + k2) ^ 2 - 2 * (k1 * k2) = k1 ^ 2 + k2 ^ 2 := by ring

/-- With the averaged mean curvature `(k₁ + k₂)/2`, eq. (6) fails (cylinder, `R = 1`). -/
theorem mass_identity_fails_for_average :
    ∃ k1 k2 : ℝ, ((k1 + k2) / 2) ^ 2 - 2 * (k1 * k2) ≠ k1 ^ 2 + k2 ^ 2 :=
  ⟨1, 0, by norm_num⟩

/-- Under the averaged convention the sphere's "mass squared" is negative. -/
theorem sphere_average_convention_negative (R : ℝ) (hR : R ≠ 0) :
    ((1 / R + 1 / R) / 2) ^ 2 - 2 * (1 / R * (1 / R)) = -(1 / R ^ 2) := by
  field_simp; ring

/-- Eq. (18): cylinder, principal curvatures `1/R` and `0`. -/
theorem cylinder_mass (R : ℝ) : (1 / R) ^ 2 + 0 ^ 2 = 1 / R ^ 2 := by ring

/-- Eq. (20): sphere, principal curvatures `1/R`, `1/R`. -/
theorem sphere_mass (R : ℝ) :
    (1 / R) * (1 / R) = 1 / R ^ 2 ∧ (1 / R) ^ 2 + (1 / R) ^ 2 = 2 / R ^ 2 := by
  constructor <;> ring

/-- `e^{−m s}` solves the homogeneous one-dimensional form of eq. (5). -/
theorem yukawa_solves (m s : ℝ) :
    HasDerivAt (fun x => -m * Real.exp (-m * x)) (m ^ 2 * Real.exp (-m * s)) s ∧
    HasDerivAt (fun x => Real.exp (-m * x)) (-m * Real.exp (-m * s)) s := by
  have h1 : HasDerivAt (fun x => -m * x) (-m) s := by
    simpa using (hasDerivAt_id s).const_mul (-m)
  have h2 := h1.exp
  refine ⟨?_, ?_⟩
  · have h3 := h2.const_mul (-m)
    convert h3 using 1; ring
  · convert h2 using 1; ring

/-- Eq. (19): the zero-mode Green function prefactor `1/(2m · 2πR)` at `m = 1/R` is `1/(4π)`. -/
theorem cylinder_propagator_prefactor (R : ℝ) (hR : R ≠ 0) :
    1 / (2 * (1 / R) * (2 * Real.pi * R)) = 1 / (4 * Real.pi) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- No constant `c` makes `m² = c σ²` hold for both the cylinder and the sphere of radius
`R ≠ 0`, when each is matched with the circle of radius `R` (`σ² = 1/R²`). -/
theorem no_universal_constant_relating_sigma_and_mass (R : ℝ) (hR : R ≠ 0) :
    ¬ ∃ c : ℝ, 1 / R ^ 2 = c * (1 / R ^ 2) ∧ 2 / R ^ 2 = c * (1 / R ^ 2) := by
  rintro ⟨c, h1, h2⟩
  have hR2 : (0 : ℝ) < R ^ 2 := lt_of_le_of_ne (sq_nonneg R) (Ne.symm (pow_ne_zero 2 hR))
  have hpos : (0 : ℝ) < 1 / R ^ 2 := one_div_pos.mpr hR2
  have h3 : (2 : ℝ) / R ^ 2 = 2 * (1 / R ^ 2) := by ring
  linarith

end External.Adoption.SurfaceNematicMass
