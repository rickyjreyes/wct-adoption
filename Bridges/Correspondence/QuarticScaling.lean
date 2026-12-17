import Mathlib
import WCT.Formalized.PhaseFluxField
import External.Solitons.EvenOrderDispersion

/-! # Fourth-order dispersion: Reyes PFF and Hard Upper Bound vs arXiv:2611.07467

Reyes sources:
* "Hard Upper Bound on Spatial Dimensionality in Wave Confinement Theory" (2025), §4, the
  dilation law `‖∇²ψ_λ‖²_{L²(ℝⁿ)} = λ^{4−n} ‖∇²ψ‖²`;
* PFF (original release 2025-09-08), eq. (8), `∂ₜA = (r − aΔ − bΔ²)A − β|A|²A`, symbol
  `σ = r + a k² − b k⁴` (`WCT.Formalized.PhaseFluxField.sigma`).

External: arXiv:2611.07467 (2026-11-05), pure-even-order dispersion `−(−1)^{m/2}∂^m`, soliton
energy scaling `E ∝ τ₀^{1−m}` (`External.Solitons.EvenOrderDispersion.power_scaling`).

Results:
* `reyes_dilation_quartic_1d`: the Reyes dilation law in `n = 1`, proved from the integral
  (not assumed): `∫ ((ψ(l·))'')² = l³ ∫ (ψ'')²`;
* `exponent_coincidence` and `quartic_scaling_bridge`: with `l = 1/τ` and `m = 4` the Reyes factor
  `l^{4−1}` equals the external factor `τ^{1−4}`. Both are the power-counting exponent `d − m`
  of a dilation, applied to different functionals: Reyes to the fourth-order energy term at fixed
  amplitude, the external paper to the soliton power at the amplitude `a² = τ^{−m}` fixed by the
  dispersion–Kerr balance (`EvenOrderDispersion.scaled_profile`). STRUCTURAL, not EQUIVALENT;
* `pure_quartic_no_finite_k`, `finite_k_needs_a`: the PFF finite-wavenumber band needs the
  second-order coefficient `a > 0`. A pure fourth-order symbol (`a = 0`) peaks at `k = 0`, so the
  PFF selection mechanism is absent in the external pure-quartic model (obstruction).
-/

namespace Bridges.Correspondence.QuarticScaling

open WCT.Formalized.PhaseFluxField

/-- Hard Upper Bound §4, `n = 1`: `∫ ((ψ(l·))'')² = l³ ∫ (ψ'')²` for `l > 0`. -/
theorem reyes_dilation_quartic_1d (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (2 : ℕ) ψ) (l : ℝ) (hl : 0 < l) :
    ∫ x, (iteratedDeriv 2 (fun y => ψ (l * y)) x) ^ 2 =
      l ^ 3 * ∫ y, (iteratedDeriv 2 ψ y) ^ 2 := by
  have hl0 : l ≠ 0 := hl.ne'
  rw [iteratedDeriv_comp_const_mul hψ l]
  simp_rw [mul_pow]
  rw [MeasureTheory.integral_const_mul]
  have hc := MeasureTheory.Measure.integral_comp_mul_left (fun y => (iteratedDeriv 2 ψ y) ^ 2) l
  try simp only at hc
  rw [hc, abs_of_pos (inv_pos.mpr hl), smul_eq_mul]
  generalize (∫ y, iteratedDeriv 2 ψ y ^ 2) = X
  rw [show (l ^ 2) ^ 2 * (l⁻¹ * X) = l ^ 3 * (l * l⁻¹) * X by ring, mul_inv_cancel₀ hl0, mul_one]

/-- `(1/τ)^{4−1} = τ^{1−4}`. -/
theorem exponent_coincidence (τ : ℝ) (hτ : 0 < τ) : τ⁻¹ ^ 3 = τ ^ (1 - ((4 : ℕ) : ℝ)) := by
  rw [show (1 - ((4 : ℕ) : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hτ.le,
    Real.rpow_natCast, inv_pow]

/-- Both scaling laws, side by side, with a common factor `τ^{−3}`:
the Reyes fourth-order energy of the dilation by `1/τ`, and the external power of the balanced
pure-quartic profile of width `τ`. -/
theorem quartic_scaling_bridge (ψ f : ℝ → ℝ) (hψ : ContDiff ℝ (2 : ℕ) ψ) (τ : ℝ) (hτ : 0 < τ) :
    ∫ x, (iteratedDeriv 2 (fun y => ψ (τ⁻¹ * y)) x) ^ 2 =
        τ ^ (1 - ((4 : ℕ) : ℝ)) * ∫ y, (iteratedDeriv 2 ψ y) ^ 2 ∧
      ∫ x, (τ ^ (-((4 : ℕ) : ℝ) / 2) * f (x / τ)) ^ 2 =
        τ ^ (1 - ((4 : ℕ) : ℝ)) * ∫ y, f y ^ 2 := by
  refine ⟨?_, External.Solitons.EvenOrderDispersion.power_scaling f 4 τ hτ⟩
  rw [reyes_dilation_quartic_1d ψ hψ τ⁻¹ (inv_pos.mpr hτ), exponent_coincidence τ hτ]

/-- A pure fourth-order symbol (`a = 0`, `b ≥ 0`) is maximal at `k = 0`. -/
theorem pure_quartic_no_finite_k (r b y : ℝ) (hb : 0 ≤ b) : sigma r 0 b y ≤ sigma r 0 b 0 := by
  unfold sigma; nlinarith [mul_nonneg hb (sq_nonneg y)]

/-- With `a ≤ 0` no positive `k²` beats `k = 0`; with `a > 0` the PFF peak `k*² = a/(2b)` is
strictly above `k = 0`. -/
theorem finite_k_needs_a (r a b : ℝ) (hb : 0 < b) :
    (a ≤ 0 → ∀ y, 0 ≤ y → sigma r a b y ≤ sigma r a b 0) ∧
      (0 < a → sigma r a b 0 < sigma r a b (a / (2 * b))) := by
  constructor
  · intro ha y hy
    unfold sigma; nlinarith [mul_nonneg hb.le (sq_nonneg y), mul_nonpos_of_nonpos_of_nonneg ha hy]
  · intro ha
    have hb0 : b ≠ 0 := hb.ne'
    have e : sigma r a b (a / (2 * b)) = r + a ^ 2 / (4 * b) := by
      unfold sigma; first | (field_simp; done) | (field_simp; ring)
    rw [e]; unfold sigma
    have : 0 < a ^ 2 / (4 * b) := by positivity
    linarith

end Bridges.Correspondence.QuarticScaling
