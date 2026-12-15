import Mathlib

/-! # H. Shima, "Curvature-Amplified Angular Localization of Radially Localized States",
arXiv 2607.29174 v1 (31 Jul 2026)

Identity: permanent identifier `10.48550/arXiv.2607.29174`; inventory internal id 63;
displayed physics ledger rank 56 (requested case #56 of the original fifteen; anchor
confirmed by the user). Inventory related claim: WCT-CORE-001. No adoption conclusion is
drawn in this module.

Source equations (full v1 text read; eq. (12) checked on the rendered page):
eq. (1)–(2) `ds² = dr² + S_K(r)² dθ²`, `S_K = a sinh(r/a), r, a sin(r/a)` for
`K = −a⁻², 0, +a⁻²`; eq. (5) `H = −(ħ²/2M)Δ_K + V_r + εV_⊥`; eq. (11)
`U_{m,K} = (ħ²/2M)[m²/S² + S''/(2S) − S'²/(4S²)]`; eq. (12)
`U_{m,−} = (ħ²/2Ma²)[1/4 + (m² − 1/4)/sinh²(r/a)]`, "shifted by the curvature energy
ħ²/(8Ma²)"; eq. (15)–(16) Born exponent `C̃_r(2k)/(8k²) = W²ℓ sinc²(kℓ)/(96k²)`;
eqs. (41), (44), (46), (47) the shell-breaking radius `r* = a arsinh z`, `z = c_Q ξ_θ/(2πa)`,
`r* ≃ a ln(2z)` for `z ≫ 1`, and with `ξ_θ = (Aε²)⁻¹`,
`r* = 2a ln(1/ε) + a ln(c_Q/(πaA)) + O(ε²)`.

Results (all on the external side, checking the paper's own derivations):
* `geometric_potential_hyperbolic`: eq. (11) with `S = a sinh(r/a)` gives eq. (12) exactly,
  using the actual derivatives `S' = cosh(r/a)`, `S'' = sinh(r/a)/a`.
* `geometric_potential_flat`, `geometric_potential_spherical`: the `K = 0` and `K = +a⁻²`
  analogues; the sphere's constant term is `−1/4`, so the shift reverses sign.
* `born_exponent`: eq. (16) from eq. (15).
* `shell_radius_log_split`: eq. (47) from (46) is an exact logarithm identity.
* `arsinh_bounds`: `ln(2z) ≤ arsinh z ≤ ln(2z + 1/(2z))` for `z ≥ 0` (Lean: `log 0 = 0`, `1/0 = 0`), which justifies
  eq. (46) with an explicit error.
* `euclidean_radius_quadratic`: eq. (42) with `ξ_θ = (Aε²)⁻¹` quadruples when `ε` halves
  (`r* ∝ ε⁻²`), against the logarithmic law on the hyperbolic plane.

Comparison with WCT CORE-001 (The Geometry of Resonance, 2025-04-23 commit 2551290):
GoR defines the field curvature `W_ψ = −∇²ψ/ψ` (with `W_ψ = k²` for Helmholtz modes). The
external paper uses the Gaussian curvature of the base surface, not a field curvature.
* `field_curvature_of_eigenmode`: on any channel eigenfunction of eq. (10)
  (`u'' = (U − E)u` in units `ħ²/2M = 1`), the GoR ratio `−u''/u` equals `E − U` wherever
  `u ≠ 0`. GoR's scalar therefore carries no information about the base curvature beyond what
  the Schrödinger equation already supplies; the identification is generic, not specific to
  this paper.
-/

namespace External.Adoption.HyperbolicAngularLocalization

open Real

/-- Derivatives of the hyperbolic metric radius `S(r) = a sinh(r/a)`. -/
theorem metric_radius_derivs (a r : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun x => a * sinh (x / a)) (cosh (r / a)) r ∧
    HasDerivAt (fun x => cosh (x / a)) (sinh (r / a) / a) r := by
  have hd : HasDerivAt (fun x : ℝ => x / a) (1 / a) r := by
    simpa using (hasDerivAt_id r).div_const a
  refine ⟨?_, ?_⟩
  · have := (hd.sinh).const_mul a
    convert this using 1; field_simp
  · have := hd.cosh
    convert this using 1; ring

/-- Eq. (11) ⇒ eq. (12) for `K = −a⁻²` (`ħ²/2M` factored out). -/
theorem geometric_potential_hyperbolic (a r m : ℝ) (hs : sinh (r / a) ≠ 0) :
    m ^ 2 / (a * sinh (r / a)) ^ 2 + (sinh (r / a) / a) / (2 * (a * sinh (r / a)))
      - cosh (r / a) ^ 2 / (4 * (a * sinh (r / a)) ^ 2)
      = (1 / a ^ 2) * (1 / 4 + (m ^ 2 - 1 / 4) / sinh (r / a) ^ 2) := by
  have ha : a ≠ 0 := by
    rintro rfl; simp at hs
  have hc : cosh (r / a) ^ 2 = 1 + sinh (r / a) ^ 2 := by
    have := cosh_sq (r / a); linarith
  rw [hc]
  field_simp
  ring

/-- Flat case `S = r` (`S' = 1`, `S'' = 0`): `U = (m² − 1/4)/r²`, no constant shift. -/
theorem geometric_potential_flat (r m : ℝ) :
    m ^ 2 / r ^ 2 + 0 / (2 * r) - 1 ^ 2 / (4 * r ^ 2) = (m ^ 2 - 1 / 4) / r ^ 2 := by
  ring

/-- Spherical case `S = a sin(r/a)` (`S' = cos`, `S'' = −sin/a`): the constant term is
`−1/(4a²)`, the opposite sign of the hyperbolic shift. -/
theorem geometric_potential_spherical (a r m : ℝ) (hs : sin (r / a) ≠ 0) :
    m ^ 2 / (a * sin (r / a)) ^ 2 + (-sin (r / a) / a) / (2 * (a * sin (r / a)))
      - cos (r / a) ^ 2 / (4 * (a * sin (r / a)) ^ 2)
      = (1 / a ^ 2) * (-(1 / 4) + (m ^ 2 - 1 / 4) / sin (r / a) ^ 2) := by
  have ha : a ≠ 0 := by
    rintro rfl; simp at hs
  have hc : cos (r / a) ^ 2 = 1 - sin (r / a) ^ 2 := by
    have := sin_sq_add_cos_sq (r / a); linarith
  rw [hc]
  field_simp
  ring

/-- The constant part of eq. (12), restored to units, is `ħ²/(8Ma²)`. -/
theorem curvature_energy (hbar M a : ℝ) :
    hbar ^ 2 / (2 * M) * (1 / a ^ 2 * (1 / 4)) = hbar ^ 2 / (8 * M * a ^ 2) := by
  ring

/-- Eq. (16) from eq. (15): `C̃_r(2k)/(8k²) = W²ℓ sinc²(kℓ)/(96k²)`. -/
theorem born_exponent (W l k s : ℝ) :
    (W ^ 2 * l / 12 * s) / (8 * k ^ 2) = W ^ 2 * l * s / (96 * k ^ 2) := by
  ring

/-- Eq. (47) from eq. (46): with `2z = c_Q/(π a A ε²)`,
`a ln(2z) = 2a ln(1/ε) + a ln(c_Q/(πaA))`. -/
theorem shell_radius_log_split (a cQ A eps : ℝ) (hc : cQ ≠ 0) (hA : A ≠ 0)
    (he : eps ≠ 0) :
    a * log (cQ / (π * a * A * eps ^ 2))
      = 2 * a * log (1 / eps) + a * log (cQ / (π * a * A)) := by
  by_cases ha : a = 0
  · subst ha; simp
  have hp : π * a * A ≠ 0 := mul_ne_zero (mul_ne_zero pi_ne_zero ha) hA
  have h1 : cQ / (π * a * A * eps ^ 2) = cQ / (π * a * A) * (1 / eps) ^ 2 := by
    field_simp
  rw [h1, log_mul (div_ne_zero hc hp) (pow_ne_zero 2 (one_div_ne_zero he)), log_pow]
  push_cast; ring

/-- Two-sided bound behind eq. (46): `ln(2z) ≤ arsinh z ≤ ln(2z + 1/(2z))` for `z ≥ 0`. -/
theorem arsinh_bounds (z : ℝ) (hz0 : 0 ≤ z) :
    log (2 * z) ≤ arsinh z ∧ arsinh z ≤ log (2 * z + 1 / (2 * z)) := by
  rcases hz0.lt_or_eq with hz | hz
  swap
  · subst hz; simp
  have hlow : z ≤ √(1 + z ^ 2) := by
    calc z = √(z ^ 2) := (sqrt_sq hz.le).symm
      _ ≤ √(1 + z ^ 2) := sqrt_le_sqrt (by linarith)
  have hup : √(1 + z ^ 2) ≤ z + 1 / (2 * z) := by
    have hpos : 0 ≤ z + 1 / (2 * z) := by positivity
    calc √(1 + z ^ 2) ≤ √((z + 1 / (2 * z)) ^ 2) := by
          apply sqrt_le_sqrt
          have : (z + 1 / (2 * z)) ^ 2 = 1 + z ^ 2 + 1 / (4 * z ^ 2) := by
            field_simp; ring
          rw [this]
          have : 0 ≤ 1 / (4 * z ^ 2) := by positivity
          linarith
      _ = z + 1 / (2 * z) := sqrt_sq hpos
  unfold arsinh
  constructor
  · apply log_le_log (by positivity); linarith
  · apply log_le_log (by positivity); linarith

/-- Eq. (42) with `ξ_θ = (Aε²)⁻¹`: halving `ε` multiplies the Euclidean radius by four. -/
theorem euclidean_radius_quadratic (cQ A eps : ℝ) :
    cQ * (1 / (A * (eps / 2) ^ 2)) / (2 * π) = 4 * (cQ * (1 / (A * eps ^ 2)) / (2 * π)) := by
  ring

/-- GoR's field curvature `−u''/u` on a channel eigenfunction of eq. (10) equals `E − U`. -/
theorem field_curvature_of_eigenmode (u'' u U E : ℝ) (hu : u ≠ 0) (heq : u'' = (U - E) * u) :
    -u'' / u = E - U := by
  rw [heq]; field_simp; ring

end External.Adoption.HyperbolicAngularLocalization
