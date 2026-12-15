import Mathlib

/-! # H. Zhao, Q. Zheng, P. Yan, "Curvature-Induced Magnon Frequency Combs",
Phys. Rev. Lett. (2026), doi 10.1103/v6pf-rgv8; arXiv 2512.14283 (v1 16 Dec, v2 17 Dec 2025)

Identity (reconciled 2026-12-15): permanent identifier `10.1103/v6pf-rgv8`; inventory
internal id 23; displayed physics ledger rank 22. The fifth pass filed this paper as
requested case #23; that was an identity error (requested #23 is a different paper; see
`Papers/IdentityReconciliation.md`). The mathematics below is valid for this paper; no
adoption conclusion is drawn in this module.

Source equations (full v1/v2 text read): eq. (3) membrane profile
`z(r) = 2R` (`r ≤ r₁`), `R(1 + cos(π(r − r₁)/r₂))` (`r₁ < r ≤ r₁ + r₂`), `0` (`r > r₁ + r₂`),
described as a "smooth transition", with curvatures `κ₁ = z_{r′}`, `κ₂ = z_r` built from
derivatives of `z`; later the text cites an "abrupt curvature gradient `κ = π²R/r₂²`".

Results (on the cosine piece `zc r = R(1 + cos(c(r − r₁)))`, `c = π/r₂`):
* `zc_left`, `zc_right`: it matches the plateau `2R` and the exterior `0` (continuity).
* `zc_deriv`: `zc' = −Rc sin(c(r − r₁))`, which vanishes at both junctions (`C¹`).
* `zc_second_deriv`: `zc'' = −Rc² cos(c(r − r₁))`, equal to `−Rc²` at `r₁` and `+Rc²` at
  `r₁ + r₂`, whereas the plateau and exterior have `z'' = 0`. For `R ≠ 0` the profile is
  `C¹` but not `C²` (`second_derivative_jump`): the jump `±π²R/r₂²` is exactly the paper's
  "abrupt curvature gradient". Curvature-derived potentials therefore contain jump
  discontinuities, consistent with the paper's own later remark but not with "smooth".
* Prior art: curvilinear magnetism (Gaididei, Kravchuk, Sheka, PRL 112, 257203 (2014));
  geometric potentials (da Costa, PRA 23, 1982 (1981)). No WCT functional is used.
-/

namespace External.Adoption.CurvedMagnonProfile

open Real

noncomputable def zc (R c r1 r : ℝ) : ℝ := R * (1 + cos (c * (r - r1)))

theorem zc_left (R c r1 : ℝ) : zc R c r1 r1 = 2 * R := by
  unfold zc; rw [sub_self, mul_zero, cos_zero]; ring

theorem zc_right (R r1 r2 : ℝ) (h : r2 ≠ 0) : zc R (π / r2) r1 (r1 + r2) = 0 := by
  unfold zc
  have : π / r2 * (r1 + r2 - r1) = π := by rw [add_sub_cancel_left, div_mul_cancel₀ _ h]
  rw [this, cos_pi]; ring

theorem hasDerivAt_zc (R c r1 r : ℝ) :
    HasDerivAt (zc R c r1) (-(R * c) * sin (c * (r - r1))) r := by
  have h := (((hasDerivAt_id r).sub_const r1).const_mul c).cos.const_add 1 |>.const_mul R
  convert h using 1 <;> first | rfl | (simp only [id, mul_one]; ring)

theorem zc_deriv (R c r1 : ℝ) :
    deriv (zc R c r1) = fun r => -(R * c) * sin (c * (r - r1)) :=
  funext fun r => (hasDerivAt_zc R c r1 r).deriv

theorem zc_second_deriv (R c r1 r : ℝ) :
    deriv (deriv (zc R c r1)) r = -(R * c ^ 2) * cos (c * (r - r1)) := by
  rw [zc_deriv]
  have h := ((((hasDerivAt_id r).sub_const r1).const_mul c).sin).const_mul (-(R * c))
  convert h.deriv using 1 <;> first | rfl | (simp only [id, mul_one]; ring)

theorem first_derivative_matches (R r1 r2 : ℝ) (h : r2 ≠ 0) :
    deriv (zc R (π / r2) r1) r1 = 0 ∧ deriv (zc R (π / r2) r1) (r1 + r2) = 0 := by
  rw [zc_deriv]
  have : π / r2 * (r1 + r2 - r1) = π := by rw [add_sub_cancel_left, div_mul_cancel₀ _ h]
  refine ⟨by simp, ?_⟩
  simp only [this, sin_pi, mul_zero]

theorem second_derivative_jump (R r1 r2 : ℝ) (h : r2 ≠ 0) (hR : R ≠ 0) :
    deriv (deriv (zc R (π / r2) r1)) r1 = -(R * (π / r2) ^ 2) ∧
    deriv (deriv (zc R (π / r2) r1)) (r1 + r2) = R * (π / r2) ^ 2 ∧
    R * (π / r2) ^ 2 ≠ 0 := by
  have hpi : π / r2 * (r1 + r2 - r1) = π := by rw [add_sub_cancel_left, div_mul_cancel₀ _ h]
  refine ⟨?_, ?_, ?_⟩
  · rw [zc_second_deriv]; simp
  · rw [zc_second_deriv, hpi, cos_pi]; ring
  · exact mul_ne_zero hR (pow_ne_zero 2 (div_ne_zero pi_ne_zero h))

end External.Adoption.CurvedMagnonProfile
