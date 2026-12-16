import Mathlib
import WCT.Publications.ReyesManuscripts
import External.Curvature.QuantumWires
import Bridges.Correspondence.HelicalRibbon

/-! # Curvature-induced confinement: da Costa potential versus the Reyes geometric wavenumber

External: WCT-08 (doi 10.1103/rt1z-yf5j, arXiv 2604.01856), eq. (15), the smooth curvature
potential `V = −κ²/4` (units `ħ²/2m = 1`), `External.Curvature.QuantumWires.smoothProxy`.
Classical antecedent of the complete construction: Jensen–Koppe (1971); da Costa (1981).

Reyes: [SOL] (2025-10-27) eq. (37) and [REW] (2025-11-11) Def. 1.2: the local geometric
wavenumber `k_geom = √(κ² + τ²)` sets the loop mass `m = (ħ/c)⟨k_geom⟩` (`ReyesPub.kgeom`,
`ReyesPub.curvatureMass`). No Reyes Lean repository contains either object.

Results:
* `projection_identity`: for every `(κ, τ)`, `V = −cos²α · k_geom²/4` with
  `cos²α = κ²/(κ² + τ²)` (the Frenet pitch factor). This is the exact transformation between the
  two quantities.
* `planar_exact`: on planar curves (`τ = 0`), `V = −k_geom²/4`, and `planar_mass_form`:
  `V = −(c m/ħ)²/4`, written in the Reyes loop mass.
* `helix_proxy`: on a helix of radius `r` and pitch parameter `b`,
  `V = −(r²/(r² + b²)) k_geom²/4` with `k_geom² = 1/(r² + b²)`.
* Obstructions, both directions: `V` is not a function of `k_geom` (`not_function_of_kgeom`),
  and `k_geom` is not a function of `V` (`kgeom_not_function_of_proxy`). The external potential
  is torsion-blind and the Reyes wavenumber is not.

Classification: PARTIAL. The planar specialisation is EXACT as a functional relation. In 3D the
external potential is the `cos²α`-projection of the Reyes quantity. The roles differ: an attractive
potential energy on one side, a rest-energy wavenumber on the other.
-/

namespace Bridges.Correspondence.CurvatureConfinement

open External.Curvature.QuantumWires (smoothProxy)
open WCT.Registry (helixKappa helixTau)

theorem projection_identity (κ τ : ℝ) :
    smoothProxy κ = -(κ ^ 2 / (κ ^ 2 + τ ^ 2)) * ReyesPub.kgeom κ τ ^ 2 / 4 := by
  unfold smoothProxy ReyesPub.kgeom
  rcases eq_or_ne (κ ^ 2 + τ ^ 2) 0 with h0 | h0
  · have hk : κ ^ 2 = 0 := by nlinarith [sq_nonneg κ, sq_nonneg τ]
    rw [h0, hk]
    simp
  · rw [Real.sq_sqrt (by positivity)]
    field_simp
    ring

theorem planar_exact (κ : ℝ) : smoothProxy κ = -(ReyesPub.kgeom κ 0) ^ 2 / 4 := by
  unfold smoothProxy ReyesPub.kgeom
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem planar_mass_form (hbar c κ : ℝ) (hh : hbar ≠ 0) (hc : c ≠ 0) :
    smoothProxy κ = -(c * ReyesPub.curvatureMass hbar c κ 0 / hbar) ^ 2 / 4 := by
  have e : c * ReyesPub.curvatureMass hbar c κ 0 / hbar = ReyesPub.kgeom κ 0 := by
    unfold ReyesPub.curvatureMass
    field_simp
  rw [e]
  exact planar_exact κ

theorem helix_kgeom_sq (r b : ℝ) :
    ReyesPub.kgeom (helixKappa r b) (helixTau r b) ^ 2 = (r ^ 2 + b ^ 2)⁻¹ := by
  unfold ReyesPub.kgeom
  rw [Real.sq_sqrt (by positivity)]
  exact Bridges.Correspondence.HelicalRibbon.sol_alpha_sq r b

theorem helix_proxy (r b : ℝ) :
    smoothProxy (helixKappa r b) =
      -(r ^ 2 / (r ^ 2 + b ^ 2)) * ReyesPub.kgeom (helixKappa r b) (helixTau r b) ^ 2 / 4 := by
  rw [helix_kgeom_sq]
  unfold smoothProxy helixKappa
  rcases eq_or_ne (r ^ 2 + b ^ 2) 0 with h0 | h0
  · rw [h0]; simp
  · field_simp
    ring_nf
    simp

/-- The external potential is not a function of the Reyes wavenumber: `(1, 0)` and `(0, 1)`
have the same `k_geom = 1` but potentials `−1/4` and `0`. -/
theorem not_function_of_kgeom :
    ¬ ∃ F : ℝ → ℝ, ∀ κ τ, smoothProxy κ = F (ReyesPub.kgeom κ τ) := by
  rintro ⟨F, hF⟩
  have h1 := hF 1 0
  have h2 := hF 0 1
  have e : ReyesPub.kgeom 1 0 = ReyesPub.kgeom 0 1 := by unfold ReyesPub.kgeom; norm_num
  rw [e] at h1
  rw [← h1] at h2
  unfold smoothProxy at h2
  norm_num at h2

/-- The Reyes wavenumber is not a function of the external potential: `(0, 0)` and `(0, 1)`
have the same potential `0` but `k_geom = 0` and `1`. -/
theorem kgeom_not_function_of_proxy :
    ¬ ∃ G : ℝ → ℝ, ∀ κ τ, ReyesPub.kgeom κ τ = G (smoothProxy κ) := by
  rintro ⟨G, hG⟩
  have h1 := hG 0 0
  have h2 := hG 0 1
  rw [← h1] at h2
  unfold ReyesPub.kgeom at h2
  norm_num at h2

end Bridges.Correspondence.CurvatureConfinement
