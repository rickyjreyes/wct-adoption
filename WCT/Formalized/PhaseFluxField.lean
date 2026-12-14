import Mathlib

/-! # Reyes PFF (WCT-PFF-001) and Geometry of Resonance (WCT-CORE-001): source layer

Sources (both from `rickyjreyes/geometry_of_resonance`; Zenodo was not reachable):
* PFF: "Phase–Flux Field (PFF): Axiomatic Substrate for Wave Confinement Theory",
  dated "November 11, 2025, Original Release: September 8, 2025", Zenodo DOI
  10.5281/zenodo.17578766. The text of the 2025-11-14 commit d707295 (`Papers/Phase Flux.pdf`)
  is identical to the 2026-06-03 copy. Eq. (8): `∂ₜA = (r − aΔ − bΔ²)A − β|A|²A`,
  symbol `σ(k) = r + a k² − b k⁴`; eq. (10) band design; eq. (13) "CGL" and eq. (14)
  Swift–Hohenberg reductions.
* GoR: "The Geometry of Resonance", Zenodo 10.5281/zenodo.15644222 (first release
  2025-04-22; the copy read is dated June 11, 2025), §13.10 eqs. (86)–(88).

Results:
* `pff_band_roots`, `pff_band_peak`, `pff_band_ratio`: eq. (10) is correct.
* `pff_unstable_iff`: "a finite ring of modes is unstable iff r > −a²/(4b)" is correct.
* `pff_symbol_is_swift_hohenberg`: the PFF linear symbol is exactly the Swift–Hohenberg
  symbol `μ − b(k² − k*²)²` (Swift & Hohenberg 1977) with `μ = r + a²/(4b)`,
  `k*² = a/(2b)`. The finite-k band-pass is therefore pre-existing mathematics.
* `pff_plane_wave_frequency_zero`: every plane wave `c·e^{i(k·x − ωt)}` of the PFF rail
  has `ω = 0` and `|c|² = σ(k)/β`. With real coefficients the rail has no oscillating
  (limit-cycle or time-crystal) plane waves; the "CGL" reduction (13) has real
  coefficients as printed and is the real Ginzburg–Landau equation for a complex field.
* `gor_eq88_not_euler_lagrange`: GoR eq. (88) is not the Euler–Lagrange equation of
  Lagrangian (87). For the static profile `ψ = cosh x` the printed curvature-feedback
  term vanishes at `x = 0`, while the exact variational term equals `−4α`. The printed
  form drops the product-rule terms of `∇²(∇²ψ/ψ²)`.
-/

namespace WCT.Formalized.PhaseFluxField

open Real

/-- PFF linear growth symbol, eq. (8), written in `y = k²`. -/
noncomputable def sigma (r a b y : ℝ) : ℝ := r + a * y - b * y ^ 2

/-- Eq. (10): with `a = 2b k*²`, `r = −4b k*⁴ Q²/(Q²+1)²` the band edges are
`k±² = k*²(1 ± δ)`, `δ = (Q²−1)/(Q²+1)`. -/
theorem pff_band_roots (b ks Q : ℝ) :
    sigma (-4 * b * ks ^ 4 * Q ^ 2 / (Q ^ 2 + 1) ^ 2) (2 * b * ks ^ 2) b
        (ks ^ 2 * (1 + (Q ^ 2 - 1) / (Q ^ 2 + 1))) = 0 ∧
    sigma (-4 * b * ks ^ 4 * Q ^ 2 / (Q ^ 2 + 1) ^ 2) (2 * b * ks ^ 2) b
        (ks ^ 2 * (1 - (Q ^ 2 - 1) / (Q ^ 2 + 1))) = 0 := by
  have hQ : Q ^ 2 + 1 ≠ 0 := by positivity
  unfold sigma
  constructor <;> first | (field_simp; done) | (field_simp; ring)

/-- Eq. (10): peak growth `σ* = r + a²/(4b) = b k*⁴ (Q²−1)²/(Q²+1)²`. -/
theorem pff_band_peak (b ks Q : ℝ) (hb : b ≠ 0) :
    -4 * b * ks ^ 4 * Q ^ 2 / (Q ^ 2 + 1) ^ 2 + (2 * b * ks ^ 2) ^ 2 / (4 * b)
      = b * ks ^ 4 * (Q ^ 2 - 1) ^ 2 / (Q ^ 2 + 1) ^ 2 := by
  have hQ : Q ^ 2 + 1 ≠ 0 := by positivity
  first | (field_simp; done) | (field_simp; ring)

/-- Eq. (10): the width ratio is recovered, `k+²/k−² = Q²`. -/
theorem pff_band_ratio (Q : ℝ) :
    (1 + (Q ^ 2 - 1) / (Q ^ 2 + 1)) / (1 - (Q ^ 2 - 1) / (Q ^ 2 + 1)) = Q ^ 2 := by
  have h1 : Q ^ 2 + 1 ≠ 0 := by positivity
  rw [one_add_div h1, one_sub_div h1, div_div_div_cancel_right₀ h1,
    show Q ^ 2 + 1 + (Q ^ 2 - 1) = 2 * Q ^ 2 by ring, show Q ^ 2 + 1 - (Q ^ 2 - 1) = 2 by ring]
  ring

/-- §4: some mode grows iff `r > −a²/(4b)` (for `a, b > 0`). -/
theorem pff_unstable_iff (r a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∃ y : ℝ, 0 ≤ y ∧ 0 < sigma r a b y) ↔ 0 < r + a ^ 2 / (4 * b) := by
  have hb0 : b ≠ 0 := hb.ne'
  unfold sigma
  constructor
  · rintro ⟨y, -, hy⟩
    have key : r + a * y - b * y ^ 2 ≤ r + a ^ 2 / (4 * b) := by
      have h := mul_nonneg hb.le (sq_nonneg (y - a / (2 * b)))
      have e : b * (y - a / (2 * b)) ^ 2 = b * y ^ 2 - a * y + a ^ 2 / (4 * b) := by
        first | (field_simp; done) | (field_simp; ring)
      linarith
    linarith
  · intro h
    refine ⟨a / (2 * b), by positivity, ?_⟩
    have e : r + a * (a / (2 * b)) - b * (a / (2 * b)) ^ 2 = r + a ^ 2 / (4 * b) := by
      first | (field_simp; done) | (field_simp; ring)
    linarith

/-- The PFF symbol is the Swift–Hohenberg symbol `μ − b(k² − k*²)²`. -/
theorem pff_symbol_is_swift_hohenberg (r a b y : ℝ) (hb : b ≠ 0) :
    sigma r a b y = (r + a ^ 2 / (4 * b)) - b * (y - a / (2 * b)) ^ 2 := by
  unfold sigma; first | (field_simp; done) | (field_simp; ring)

/-- Plane waves of the PFF rail (8): `−iω c = (σ(k) − β|c|²) c`, `c ≠ 0`, forces `ω = 0`
and `σ(k) = β|c|²`. -/
theorem pff_plane_wave_frequency_zero (s β ω : ℝ) (c : ℂ) (hc : c ≠ 0)
    (h : -(ω : ℂ) * Complex.I * c = ((s - β * Complex.normSq c : ℝ) : ℂ) * c) :
    ω = 0 ∧ s = β * Complex.normSq c := by
  have h' : -(ω : ℂ) * Complex.I = ((s - β * Complex.normSq c : ℝ) : ℂ) :=
    mul_right_cancel₀ hc h
  have hre := congrArg Complex.re h'
  have him := congrArg Complex.im h'
  simp at hre him
  constructor <;> linarith

/-- No nonzero rotation frequency: a "rotating-phase" amplitude `c e^{−iωt}` with `ω ≠ 0`
never solves the rail. -/
theorem pff_no_rotating_plane_wave (s β ω : ℝ) (hω : ω ≠ 0) (c : ℂ) (hc : c ≠ 0) :
    -(ω : ℂ) * Complex.I * c ≠ ((s - β * Complex.normSq c : ℝ) : ℂ) * c := fun h =>
  hω (pff_plane_wave_frequency_zero s β ω c hc h).1

/-! ### GoR eq. (88) versus Lagrangian (87)

For a static profile `ψ(x)`, the curvature term `α(∇²ψ)²/ψ²` of (87) contributes
`−2α(ψ'')²/ψ³ + (2αψ''/ψ²)''` to the Euler–Lagrange expression. The printed (88) has
`α(2ψ''''/ψ² − 2(ψ'')²/ψ³)`. For `ψ = cosh`, `ψ'' = ψ'''' = cosh`, so the printed term is
`0` everywhere, while `ψ''/ψ² = sech` and `sech'' = sech − 2 sech³`. -/

theorem hasDerivAt_sech (x : ℝ) :
    HasDerivAt (fun x => (cosh x)⁻¹) (-sinh x / (cosh x * cosh x)) x := by
  have h := (hasDerivAt_cosh x).inv (cosh_pos x).ne'
  convert h using 1
  rw [sq]

theorem hasDerivAt_sech' (x : ℝ) :
    HasDerivAt (fun x => -sinh x / (cosh x * cosh x)) ((cosh x ^ 2 - 2) / cosh x ^ 3) x := by
  have hc : cosh x ≠ 0 := (cosh_pos x).ne'
  have h := ((hasDerivAt_sinh x).neg).div ((hasDerivAt_cosh x).mul (hasDerivAt_cosh x))
    (mul_ne_zero hc hc)
  convert h using 1
  rw [div_eq_div_iff (pow_ne_zero 3 hc) (pow_ne_zero 2 (mul_ne_zero hc hc))]
  linear_combination (2 * cosh x ^ 4) * (cosh_sq_sub_sinh_sq x)

theorem deriv_sech : deriv (fun x => (cosh x)⁻¹) = fun x => -sinh x / (cosh x * cosh x) :=
  funext fun x => (hasDerivAt_sech x).deriv

theorem second_deriv_sech (x : ℝ) :
    deriv (deriv (fun x => (cosh x)⁻¹)) x = (cosh x ^ 2 - 2) / cosh x ^ 3 := by
  rw [deriv_sech]; exact (hasDerivAt_sech' x).deriv

/-- Exact static Euler–Lagrange contribution of `α(ψ'')²/ψ²` for `ψ = cosh` at `x`. -/
noncomputable def exactTerm (α x : ℝ) : ℝ :=
  -2 * α * cosh x ^ 2 / cosh x ^ 3 + 2 * α * deriv (deriv (fun x => (cosh x)⁻¹)) x

/-- Printed GoR (88) curvature term for `ψ = cosh` (`ψ'' = ψ'''' = cosh`). -/
noncomputable def printedTerm (α x : ℝ) : ℝ :=
  α * (2 * cosh x / cosh x ^ 2 - 2 * cosh x ^ 2 / cosh x ^ 3)

theorem printedTerm_zero (α x : ℝ) : printedTerm α x = 0 := by
  have hc : cosh x ≠ 0 := (cosh_pos x).ne'
  unfold printedTerm
  rw [show 2 * cosh x / cosh x ^ 2 - 2 * cosh x ^ 2 / cosh x ^ 3 = 0 by
    first | (field_simp; done) | (field_simp; ring)]
  ring

theorem exactTerm_zero_point (α : ℝ) : exactTerm α 0 = -4 * α := by
  unfold exactTerm; rw [second_deriv_sech, Real.cosh_zero]; ring

/-- GoR (88) is not the Euler–Lagrange equation of (87): for `α ≠ 0` the two curvature
terms differ at `ψ = cosh`, `x = 0`. -/
theorem gor_eq88_not_euler_lagrange (α : ℝ) (hα : α ≠ 0) :
    exactTerm α 0 ≠ printedTerm α 0 := by
  rw [exactTerm_zero_point, printedTerm_zero]
  intro h; exact hα (by linarith)

end WCT.Formalized.PhaseFluxField
