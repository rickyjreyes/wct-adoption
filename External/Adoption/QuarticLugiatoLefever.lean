import Mathlib

/-! # R. J. Decker, A. Demirkaya, C. M. de Sterke, P. G. Kevrekidis, C. J. Lustri,
A. F. J. Runge, C. Silvestri, G. A. Tsolias, "Soliton Interactions and Bound States in the
Quartic Lugiato–Lefever Equation", arXiv 2612.12574 v1 (8 Dec 2026)

Identity: permanent identifier `10.48550/arXiv.2612.12574`; inventory internal id 76;
displayed physics ledger rank 68 (requested case #68 of the original fifteen). Inventory
related claim: WCT-PFF-001. No adoption conclusion is drawn in this module.

Source equations (full v1 text read): eq. (1) `u_t = −(1+iΔ)u + i|u|²u + σ i ∂ₓ⁴u + S`,
`σ = −1`; eq. (3) homogeneous state `0 = −(1+iΔ)u₀ + i|u₀|²u₀ + S`; eq. (4) tail
linearization `σ η'''' + (i − Δ + 2|u₀|²)η + u₀² η* = 0`; eq. (6) the 2×2 system;
eq. (7) `λ⁴ = [(Δ − 2|u₀|²) ± i√(1 − |u₀|⁴)]/σ`; the amplitudes `A = i u₀² C`,
`B = (1 ± √(1 − |u₀|⁴)) C` before eq. (8).

Results:
* `homogeneous_intensity`: eq. (3) gives `|S|² = I(1 + (Δ − I)²)` with `I = |u₀|²`;
  `fig1_condition` recovers the Fig. 1 statement `|u₀| = 1 ⇔ |S|² = 1 + (Δ − 1)²`.
* `tail_determinant_zero`: with `X = σλ⁴ − Δ + 2|u₀|² = ± i s`, `s² = 1 − |u₀|⁴`, the
  determinant of system (6) vanishes, which is eq. (7).
* `tail_amplitudes_solve`: `A = i u₀² C`, `B = (1 + s) C` solve both rows of (6).
* `intensity_value`: the quoted `|u₀|² ≈ 0.0906` at `Δ = 20, S = 6` satisfies (3) to
  within `0.01` in `|S|²`.
The decay rates `r = 1.51104`, `k = 1.47357` quoted after eq. (10) were reproduced
numerically from eq. (7) (see `Papers/AdoptionBatch1-Corrected.md`); they are not a Lean
statement here.

Comparison with WCT PFF-001 (PFF eq. (8), symbol `σ_PFF(k) = r + a k² − b k⁴`):
* `lle_linear_damping_uniform`: the linear part of eq. (1) about `u = 0` has real part `−1`
  for every wavenumber; the quartic term is dispersive (imaginary), not a growth term.
* `pff_symbol_not_uniform`: the PFF growth symbol equals the constant `−1` for all `k²`
  only if `a = b = 0`, `r = −1`. A PFF rail with a finite-k band (`b ≠ 0`) therefore does not
  have the LLE's linear operator: the shared feature is a fourth-order spatial derivative, with
  the opposite role (dissipative band selection versus dispersion).
-/

namespace External.Adoption.QuarticLugiatoLefever

open Complex

/-- Eq. (3) ⇒ `|S|² = I(1 + (Δ − I)²)`, `I = |u₀|²`. -/
theorem homogeneous_intensity (Δ : ℝ) (u0 S : ℂ)
    (h : -(1 + I * Δ) * u0 + I * (normSq u0 : ℂ) * u0 + S = 0) :
    normSq S = normSq u0 * (1 + (Δ - normSq u0) ^ 2) := by
  have hS : S = (1 + I * ((Δ - normSq u0 : ℝ) : ℂ)) * u0 := by
    push_cast; linear_combination h
  rw [hS, normSq_mul]
  have : normSq (1 + I * ((Δ - normSq u0 : ℝ) : ℂ)) = 1 + (Δ - normSq u0) ^ 2 := by
    rw [normSq_apply]
    simp only [add_re, one_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, add_im, one_im,
      mul_im]
    ring
  rw [this]; ring

/-- Fig. 1 (forward direction): on a solution of eq. (3) with `|u₀| = 1`,
`|S|² = 1 + (Δ − 1)²`. -/
theorem fig1_condition (Δ : ℝ) (u0 S : ℂ)
    (h : -(1 + I * Δ) * u0 + I * (normSq u0 : ℂ) * u0 + S = 0) (hu : normSq u0 = 1) :
    normSq S = 1 + (Δ - 1) ^ 2 := by
  rw [homogeneous_intensity Δ u0 S h, hu]; ring

/-- Eq. (7): the determinant of system (6) vanishes for `X = I s`, `s² = 1 − |u₀|⁴`. -/
theorem tail_determinant_zero (u0 : ℂ) (s : ℝ) (hs : s ^ 2 = 1 - normSq u0 ^ 2) :
    (I * s + I) * (I * s - I) - u0 ^ 2 * (starRingEnd ℂ u0) ^ 2 = 0 := by
  have hm : u0 ^ 2 * (starRingEnd ℂ u0) ^ 2 = ((normSq u0 : ℝ) : ℂ) ^ 2 := by
    rw [← mul_pow, mul_conj]
  rw [hm]
  have hs' : ((s : ℂ)) ^ 2 = 1 - ((normSq u0 : ℝ) : ℂ) ^ 2 := by exact_mod_cast hs
  linear_combination ((s : ℂ) ^ 2 - 1) * I_sq - hs'

/-- The amplitudes `A = i u₀² C`, `B = (1 + s) C` solve both rows of system (6). -/
theorem tail_amplitudes_solve (u0 C : ℂ) (s : ℝ) (hs : s ^ 2 = 1 - normSq u0 ^ 2) :
    (I * s + I) * (I * u0 ^ 2 * C) + u0 ^ 2 * ((1 + s) * C) = 0 ∧
    (starRingEnd ℂ u0) ^ 2 * (I * u0 ^ 2 * C) + (I * s - I) * ((1 + s) * C) = 0 := by
  have hs' : ((s : ℂ)) ^ 2 = 1 - ((normSq u0 : ℝ) : ℂ) ^ 2 := by exact_mod_cast hs
  have hm : (starRingEnd ℂ u0) ^ 2 * u0 ^ 2 = ((normSq u0 : ℝ) : ℂ) ^ 2 := by
    rw [← mul_pow, mul_comm, mul_conj]
  constructor
  · linear_combination (u0 ^ 2 * C * (1 + (s : ℂ))) * I_sq
  · linear_combination (I * C) * hm + (I * C) * hs'

/-- `|u₀|² = 0.0906` satisfies eq. (3)'s intensity relation at `Δ = 20`, `|S|² = 36`
to within `0.01`. -/
theorem intensity_value :
    |(0.0906 : ℝ) * (1 + (20 - 0.0906) ^ 2) - 36| < 0.01 := by
  norm_num [abs_lt]

/-- The linear part of eq. (1) about `u = 0`, on `e^{ikx}`, has real part `−1` for all `k`
(`y = k⁴`, any real `y`). -/
theorem lle_linear_damping_uniform (Δ y : ℝ) (σ : ℝ) :
    (-(1 + I * Δ) + σ * I * (y : ℂ)).re = -1 := by
  simp

/-- The PFF growth symbol `r + a y − b y²` (`y = k²`) is the constant `−1` only for
`a = b = 0`, `r = −1`. -/
theorem pff_symbol_not_uniform (r a b : ℝ) (h : ∀ y : ℝ, r + a * y - b * y ^ 2 = -1) :
    a = 0 ∧ b = 0 ∧ r = -1 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  norm_num at h0 h1 h2
  refine ⟨by linarith, by linarith, by linarith⟩

end External.Adoption.QuarticLugiatoLefever
