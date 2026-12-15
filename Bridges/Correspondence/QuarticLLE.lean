import Mathlib
import WCT.Registry
import RCA.Registry
import External.Adoption.QuarticLugiatoLefever

/-! # Correspondence bridges: Decker, Demirkaya, de Sterke, Kevrekidis, Lustri, Runge,
Silvestri, Tsolias, arXiv 2612.12574 v1, "Soliton Interactions and Bound States in the Quartic
Lugiato–Lefever Equation" (inventory: physics rank 68)

Item record: `Correspondence/papers/arXiv.2612.12574.json`.

External objects are defined here from the paper's displayed equations, independently of the
Reyes registries (`WCT.Registry`, `RCA.Registry`); the bridge theorems relate the two.
The earlier first-protocol module `External.Adoption.QuarticLugiatoLefever` (eqs. (3), (6)–(8))
is reused, not duplicated. -/

noncomputable section

namespace Bridges.Correspondence.QuarticLLE

open WCT.Registry Complex

/-! ## Eq. (1)/(17): the model -/

/-- Eq. (1)/(17), pointwise right-hand side `N[u] = −(1+iΔ)u + i|u|²u + σ i ∂ₓ⁴u + S`;
`bilap` is the value of `∂ₓ⁴u` at the point (`lap`, the value of `∂ₓ²u`, does not occur). -/
def lleRhs (Δ σ : ℝ) (S u bilap : ℂ) : ℂ :=
  -(1 + I * Δ) * u + I * (normSq u : ℂ) * u + σ * I * bilap + S

/-- I01, PARTIAL with E13: eq. (1) is the E13 right-hand side with the complex coefficients
`r = −(1+iΔ)`, `a = 0`, `b = −σi`, `β = −i` (in one dimension, `Δ² = ∂ₓ⁴`), plus the pump `S`,
which E13 lacks. -/
theorem quartic_lle_is_complex_e13 (Δ σ : ℝ) (S u lap bilap : ℂ) :
    lleRhs Δ σ S u bilap = S + e13Rhs (-(1 + I * Δ)) 0 (-(σ * I)) (-I) u lap bilap := by
  unfold lleRhs e13Rhs
  ring

/-- I01, obstruction: no E13 instance with real coefficients `r, a, b, β` (the registry's
setting) reproduces eq. (1) unless `σ = 0`, i.e. unless the quartic term is absent. -/
theorem no_real_e13_instance (Δ σ : ℝ) (S : ℂ) (r a b β : ℝ)
    (h : ∀ u lap bilap : ℂ, lleRhs Δ σ S u bilap = S + e13Rhs r a b β u lap bilap) :
    σ = 0 := by
  have h1 := congrArg Complex.im (h 0 0 1)
  simp [lleRhs, e13Rhs] at h1
  linarith

/-! ## Appendix A, eqs. (52)–(57): tail eigenvalues for dispersive order κ -/

/-- Determinant of system (54): `(σiᵏL + α + i)(σ(−i)ᵏL + α − i) − u₀²u₀*²`, `L = λᵏ`,
`α = 2ρ² − Δ`. -/
def tailDet (κ : ℕ) (σ Δ ρ : ℝ) (u0 L : ℂ) : ℂ :=
  (σ * I ^ κ * L + (2 * ρ ^ 2 - Δ) + I) * (σ * (-I) ^ κ * L + (2 * ρ ^ 2 - Δ) - I) -
    u0 ^ 2 * (starRingEnd ℂ u0) ^ 2

/-- Eqs. (55)–(56), even `κ = 2m`: the determinant is
`L² + 2σ(−1)^m α L + 3ρ⁴ − 4Δρ² + Δ² + 1` (`σ² = 1`, `|u₀|² = ρ²`). -/
theorem appendixA_even (m : ℕ) (σ Δ ρ : ℝ) (hσ : σ ^ 2 = 1) (u0 L : ℂ)
    (hu : normSq u0 = ρ ^ 2) :
    tailDet (2 * m) σ Δ ρ u0 L =
      L ^ 2 + 2 * σ * (-1) ^ m * (2 * ρ ^ 2 - Δ) * L + (3 * ρ ^ 4 - 4 * Δ * ρ ^ 2 + Δ ^ 2 + 1) := by
  have h1 : I ^ (2 * m) = (-1) ^ m := by rw [pow_mul, I_sq]
  have h2 : (-I) ^ (2 * m) = (-1) ^ m := by rw [pow_mul, neg_sq, I_sq]
  have he : ((-1 : ℂ) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hm : u0 ^ 2 * (starRingEnd ℂ u0) ^ 2 = ((ρ : ℂ) ^ 2) ^ 2 := by
    rw [← mul_pow, mul_conj, hu]; push_cast; ring
  have hσ' : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  unfold tailDet
  rw [h1, h2, hm]
  linear_combination (L ^ 2 * (σ : ℂ) ^ 2) * he + L ^ 2 * hσ' - I_sq

/-- Eqs. (55), (57), odd `κ = 2m + 1`: the determinant is
`L² − 2σ(−1)^{(κ+1)/2} L + 3ρ⁴ − 4Δρ² + Δ² + 1`, with `(κ+1)/2 = m + 1`. -/
theorem appendixA_odd (m : ℕ) (σ Δ ρ : ℝ) (hσ : σ ^ 2 = 1) (u0 L : ℂ)
    (hu : normSq u0 = ρ ^ 2) :
    tailDet (2 * m + 1) σ Δ ρ u0 L =
      L ^ 2 + (-2 * σ * (-1) ^ (m + 1)) * L + (3 * ρ ^ 4 - 4 * Δ * ρ ^ 2 + Δ ^ 2 + 1) := by
  have h1 : I ^ (2 * m + 1) = (-1) ^ m * I := by rw [pow_succ, pow_mul, I_sq]
  have h2 : (-I) ^ (2 * m + 1) = (-1) ^ m * (-I) := by rw [pow_succ, pow_mul, neg_sq, I_sq]
  have h3 : ((-1 : ℂ)) ^ (m + 1) = -(-1) ^ m := by rw [pow_succ]; ring
  have he : ((-1 : ℂ) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hm : u0 ^ 2 * (starRingEnd ℂ u0) ^ 2 = ((ρ : ℂ) ^ 2) ^ 2 := by
    rw [← mul_pow, mul_conj, hu]; push_cast; ring
  have hσ' : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  unfold tailDet
  rw [h1, h2, hm, h3]
  linear_combination
    (-(σ : ℂ) ^ 2 * ((-1 : ℂ) ^ m) ^ 2 * L ^ 2 - 2 * σ * (-1) ^ m * L - 1) * I_sq +
      ((σ : ℂ) ^ 2 * L ^ 2) * he + L ^ 2 * hσ'

/-- Appendix A, `κ = 4`: `λ⁴ = −σα + i s` with `s² = 1 − ρ⁴` (either sign of `s`) is a root of
(55) with `B₄ = 2σα`. -/
theorem kappa4_root (σ Δ ρ s : ℝ) (hσ : σ ^ 2 = 1) (hs : s ^ 2 = 1 - ρ ^ 4) :
    ((-σ * (2 * ρ ^ 2 - Δ) : ℂ) + I * s) ^ 2 +
        2 * σ * (2 * ρ ^ 2 - Δ) * ((-σ * (2 * ρ ^ 2 - Δ) : ℂ) + I * s) +
        (3 * ρ ^ 4 - 4 * Δ * ρ ^ 2 + Δ ^ 2 + 1) = 0 := by
  have hσ' : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have hs' : (s : ℂ) ^ 2 = 1 - (ρ : ℂ) ^ 4 := by exact_mod_cast hs
  linear_combination (-(2 * (ρ : ℂ) ^ 2 - Δ) ^ 2) * hσ' + (s : ℂ) ^ 2 * I_sq - hs'

/-- Appendix A ↔ eq. (7): `[(Δ − 2ρ²) + i s]/σ = −σα + i(σs)` for `σ² = 1`, so eq. (7)
coincides with `kappa4_root` (with `s ↦ σs`, and `(σs)² = s²`). -/
theorem eq7_is_kappa4 (σ Δ ρ s : ℝ) (hσ : σ ^ 2 = 1) :
    ((Δ - 2 * ρ ^ 2 : ℂ) + I * s) / σ = -σ * (2 * ρ ^ 2 - Δ) + I * ((σ * s : ℝ) : ℂ) ∧
      (σ * s) ^ 2 = s ^ 2 := by
  have hσ0 : (σ : ℂ) ≠ 0 := by
    intro h0; have : σ = 0 := by exact_mod_cast h0
    rw [this] at hσ; norm_num at hσ
  have hσ' : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  refine ⟨?_, ?_⟩
  · rw [div_eq_iff hσ0]; push_cast
    linear_combination ((2 * (ρ : ℂ) ^ 2 - Δ) - I * s) * hσ'
  · rw [mul_pow, hσ, one_mul]

/-- Appendix A: the coefficients of (55) are real, so its discriminant decides real vs.
conjugate roots; for `κ = 4` the discriminant is `4(ρ⁴ − 1)`, negative when `ρ < 1`
(Fig. 2: a complex-conjugate pair). -/
theorem kappa4_discriminant (σ Δ ρ : ℝ) (hσ : σ ^ 2 = 1) :
    (2 * σ * (2 * ρ ^ 2 - Δ)) ^ 2 - 4 * (3 * ρ ^ 4 - 4 * Δ * ρ ^ 2 + Δ ^ 2 + 1) =
      4 * (ρ ^ 4 - 1) := by
  linear_combination (4 * (2 * ρ ^ 2 - Δ) ^ 2) * hσ

/-! ## Fig. 1 and eqs. (9)–(10): eigenvalue geometry -/

/-- Fig. 1: `|u₀| = 1`, `σ = −1` gives the double root `λ⁴ = −(Δ − 2)` (the `κ = 4` root with
`s = 0`). -/
theorem fig1_double_root (Δ : ℝ) :
    -((-1 : ℝ) : ℂ) * (2 * (1 : ℝ) ^ 2 - Δ) + I * ((0 : ℝ) : ℂ) = -((Δ : ℂ) - 2) := by
  push_cast; ring

/-- Fig. 1: the four points `a(±1 ± i)` on the diagonals all have `λ⁴ = −4a⁴`; with
`4a⁴ = Δ − 2` these are the roots of `λ⁴ = −(Δ − 2)`. -/
theorem fig1_diagonals (a ε1 ε2 : ℝ) (h1 : ε1 ^ 2 = 1) (h2 : ε2 ^ 2 = 1) :
    ((a : ℂ) * (ε1 + ε2 * I)) ^ 4 = -4 * (a : ℂ) ^ 4 := by
  have h1' : (ε1 : ℂ) ^ 2 = 1 := by exact_mod_cast h1
  have h2' : (ε2 : ℂ) ^ 2 = 1 := by exact_mod_cast h2
  have hsq : ((ε1 : ℂ) + ε2 * I) ^ 2 = 2 * ε1 * ε2 * I := by
    linear_combination h1' + (ε2 : ℂ) ^ 2 * I_sq - h2'
  rw [show ((a : ℂ) * (ε1 + ε2 * I)) ^ 4 = (a : ℂ) ^ 4 * (((ε1 : ℂ) + ε2 * I) ^ 2) ^ 2 by ring,
    hsq]
  linear_combination (4 * (a : ℂ) ^ 4 * (ε1 : ℂ) ^ 2 * (ε2 : ℂ) ^ 2) * I_sq -
    (4 * (a : ℂ) ^ 4 * (ε1 : ℂ) ^ 2) * h2' - (4 * (a : ℂ) ^ 4) * h1'

/-- Eq. (7) quartet: `λ` and `iλ` have the same `λ⁴`. -/
theorem quartet_rotation (l : ℂ) : (I * l) ^ 4 = l ^ 4 := by
  linear_combination l ^ 4 * (I ^ 2 - 1) * I_sq

/-- Eqs. (9)–(10): the second-mode exponent `−k − ir` is `i` times the first, `−r + ik`. -/
theorem mode_exponents_rotate (r k : ℝ) : I * (-(r : ℂ) + I * k) = -(k : ℂ) - I * r := by
  linear_combination (k : ℂ) * I_sq

/-- After eq. (10): the amplitude ratio `(1 + √(1 − |u₀|⁴))/|u₀|²` at `|u₀|² = 0.0906` lies in
`(22.02, 22.04)` (paper: `22.03`). -/
theorem amplitude_ratio_value :
    22.02 < (1 + Real.sqrt (1 - 0.0906 ^ 2)) / 0.0906 ∧
      (1 + Real.sqrt (1 - 0.0906 ^ 2)) / 0.0906 < 22.04 := by
  have hs1 : (0.9958 : ℝ) < Real.sqrt (1 - 0.0906 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : Real.sqrt (1 - 0.0906 ^ 2) < 0.9959 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-! ## Eqs. (11)–(13): momentum density and its balance -/

/-- Eq. (11): the momentum density `p = Im(u* uₓ)`; `ux` is the value of `∂ₓu`. -/
def momentumDensity (u ux : ℂ) : ℝ := (starRingEnd ℂ u * ux).im

/-- I11, EXACT (established): the LLE momentum density (11) and the RCA current
`J = Im(ψ*∇ψ)` (RCA §2, one-dimensional component) are the same expression. The RCA reads it as
a probability current of a Schrödinger-type flow; the paper as field momentum of a damped,
driven equation. -/
theorem momentum_is_rca_current (u ux : ℂ) :
    momentumDensity u ux = RCA.Registry.rcaCurrent u ux := rfl

/-- Eq. (13), integration-by-parts step: `Im(uₓ* u_t) = −Im(u_t* uₓ)`, so
`∫ Im(u* u_{xt}) = [Im(u* u_t)] + ∫ Im(u_t* uₓ)`. -/
theorem eq13_swap (ux ut : ℂ) :
    (starRingEnd ℂ ux * ut).im = -(starRingEnd ℂ ut * ux).im := by
  simp only [mul_im, conj_re, conj_im]; ring

/-! ## Eqs. (19)–(25): the two-soliton time derivative and the boundary term -/

/-- Eqs. (19)–(20): with `a = u₀`, `b = ζ_L`, `c = ζ_R`, the cubic remainder
`|a+b+c|²(a+b+c) − |a+b|²(a+b) − |a+c|²(a+c) + |a|²a` equals the bracket of (20). -/
def cub (w : ℂ) : ℂ := w * starRingEnd ℂ w * w

theorem cubic_remainder (a b c : ℂ) :
    cub (a + b + c) - cub (a + b) - cub (a + c) + cub a =
      2 * a * (starRingEnd ℂ b * c + b * starRingEnd ℂ c) + 2 * starRingEnd ℂ a * b * c +
        c ^ 2 * starRingEnd ℂ b + 2 * (c * starRingEnd ℂ c) * b + b ^ 2 * starRingEnd ℂ c +
        2 * (b * starRingEnd ℂ b) * c := by
  simp only [cub, map_add]
  ring

/-- Eq. (23): at the midpoint, `ζ_L = ζ_R = z := ζ(x_c)`, the bracket of (20) is
`4u₀|z|² + 2u₀*z² + 6|z|²z`. -/
theorem midpoint_bracket (u0 z : ℂ) :
    2 * u0 * (starRingEnd ℂ z * z + z * starRingEnd ℂ z) + 2 * starRingEnd ℂ u0 * z * z +
        z ^ 2 * starRingEnd ℂ z + 2 * (z * starRingEnd ℂ z) * z + z ^ 2 * starRingEnd ℂ z +
        2 * (z * starRingEnd ℂ z) * z =
      4 * u0 * (z * starRingEnd ℂ z) + 2 * starRingEnd ℂ u0 * z ^ 2 +
        6 * (z * starRingEnd ℂ z) * z := by
  ring

/-- Eq. (24): `u* u_t` at `x = 0`, with `u(0) = u₀ + 2z`. -/
theorem eq24 (u0 z : ℂ) :
    starRingEnd ℂ (u0 + 2 * z) *
        (I * (4 * u0 * (z * starRingEnd ℂ z) + 2 * starRingEnd ℂ u0 * z ^ 2 +
          6 * (z * starRingEnd ℂ z) * z)) =
      I * (4 * (u0 * starRingEnd ℂ u0) * (z * starRingEnd ℂ z) +
        2 * starRingEnd ℂ u0 ^ 2 * z ^ 2 +
        10 * starRingEnd ℂ u0 * (z * starRingEnd ℂ z) * z +
        8 * u0 * (z * starRingEnd ℂ z) * starRingEnd ℂ z + 12 * (z * starRingEnd ℂ z) ^ 2) := by
  have h2 : starRingEnd ℂ (2 : ℂ) = 2 := map_ofNat _ 2
  rw [map_add, map_mul, h2]
  ring

/-- The identity used after (25): `4(Re w)² = 2 Re(w²) + 2|w|²`. -/
theorem re_sq_identity (w : ℂ) : 4 * w.re ^ 2 = 2 * (w ^ 2).re + 2 * normSq w := by
  simp only [sq, mul_re, normSq_apply]; ring

/-- Eq. (25), quadratic part: `−Im(i(4|u₀|²|z|² + 2u₀*²z²)) = −2|u₀|²|z|² − 4(Re(u₀* z))²`. -/
theorem eq25 (u0 z : ℂ) :
    -(I * (4 * ((normSq u0 * normSq z : ℝ) : ℂ) + 2 * starRingEnd ℂ u0 ^ 2 * z ^ 2)).im =
      -2 * (normSq u0 * normSq z) - 4 * (starRingEnd ℂ u0 * z).re ^ 2 := by
  have e1 : 2 * starRingEnd ℂ u0 ^ 2 * z ^ 2 = 2 * (starRingEnd ℂ u0 * z) ^ 2 := by ring
  have e2 : normSq u0 * normSq z = normSq (starRingEnd ℂ u0 * z) := by
    rw [normSq_mul, normSq_conj]
  rw [e1, e2]
  generalize starRingEnd ℂ u0 * z = w
  have hre : (I * (4 * ((normSq w : ℝ) : ℂ) + 2 * w ^ 2)).im = 4 * normSq w + 2 * (w ^ 2).re := by
    simp only [mul_im, I_re, I_im, zero_mul, one_mul, zero_add, add_re, mul_re, ofReal_re,
      ofReal_im, mul_zero, sub_zero]
    norm_num
  rw [hre]
  linarith [re_sq_identity w]

/-! ## Linear stability about the homogeneous state -/

/-- Section IV (spectrum symmetric about `Re λ = −1`), homogeneous instance: on a mode `e^{iqx}`
the linearization of (1) about `u₀` acts on `(η, η*)` by
`[[−1 + iβ, iu₀²], [−iu₀*², −1 − iβ]]`, `β = 2ρ² − Δ + σq⁴`; its characteristic polynomial is
`(λ+1)² − (ρ⁴ − β²)`, even in `λ + 1`. -/
theorem homogeneous_charpoly (u0 l : ℂ) (ρ β : ℝ) (hu : normSq u0 = ρ ^ 2) :
    (-1 + I * β - l) * (-1 - I * β - l) - (I * u0 ^ 2) * (-I * starRingEnd ℂ u0 ^ 2) =
      (l + 1) ^ 2 - ((ρ : ℂ) ^ 4 - (β : ℂ) ^ 2) := by
  have hm : u0 ^ 2 * (starRingEnd ℂ u0) ^ 2 = ((ρ : ℂ) ^ 2) ^ 2 := by
    rw [← mul_pow, mul_conj, hu]; push_cast; ring
  linear_combination (u0 ^ 2 * starRingEnd ℂ u0 ^ 2 - (β : ℂ) ^ 2) * I_sq - hm

end Bridges.Correspondence.QuarticLLE
