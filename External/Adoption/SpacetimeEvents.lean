import Mathlib
import WCT.Formalized.PhaseFluxField

/-! # Y. Pan, G. Chen, "Generation and manipulation of multipole and vortex
events in (1+1)-dimensional spacetime", arXiv 2608.00618 v1 (Aug 2026)

Identity (reconciled 2026-12-15): permanent identifier `10.48550/arXiv.2608.00618`;
inventory internal id 19; displayed physics ledger rank 18. The fifth pass filed this paper
as requested case #19; that was an identity error (requested #19 is a different paper; see
`Papers/IdentityReconciliation.md`). The mathematics below is valid for this paper; no
adoption conclusion is drawn in this module.

Source equations (full v1 text read): eq. (1) `(1 − ∂ₜₜ)(1 − ∂ₓₓ)ψ − 4|ψ|²ψ = 0`;
eq. (2) `λ(kₓ,kₜ) = (1 + kₓ²)(1 + kₜ²) ≥ 1`; eq. (3)
`S[ψ] = ∫(|ψ|² + |ψₓ|² + |ψₜ|² + |ψₓₜ|² − 2|ψ|⁴)`; fundamental solution `sech x · sech t`.

Results:
* `one_minus_dxx_sech`: `(1 − ∂ₓₓ) sech = 2 sech³`. Since the operator is a product of a
  pure-`x` and a pure-`t` factor, `sech_product_solves` gives `4 (sech x sech t)³`, so
  `ψ = sech x sech t` solves eq. (1) (the paper's statement is correct).
* `symbol_ge_one`: eq. (2).
* `reduced_action`: for `ψ = A φ` with `L = ∫(…quadratic…)`, `N = ∫|φ|⁴`, the reduced
  action `sL − 2s²N` (`s = A²`) is stationary at `s = L/(4N)`.
* `not_swift_hohenberg_symbol`: the PFF/Swift–Hohenberg symbol
  `c(−r − a|k|² + b|k|⁴)` (`|k|² = kₓ² + kₜ²`) never equals eq. (2): the mixed term
  `kₓ²kₜ²` is not a function of `|k|²`. Structural overlap is limited to the generic
  "gapped linear operator + Kerr term" pattern.
-/

namespace External.Adoption.SpacetimeEvents

open Real WCT.Formalized.PhaseFluxField

theorem one_minus_dxx_sech (x : ℝ) :
    (cosh x)⁻¹ - deriv (deriv (fun x => (cosh x)⁻¹)) x = 2 * ((cosh x)⁻¹) ^ 3 := by
  rw [second_deriv_sech]
  have hc : cosh x ≠ 0 := (cosh_pos x).ne'
  field_simp
  ring

theorem sech_product_solves (x t : ℝ) :
    ((cosh t)⁻¹ - deriv (deriv (fun x => (cosh x)⁻¹)) t) *
      ((cosh x)⁻¹ - deriv (deriv (fun x => (cosh x)⁻¹)) x)
      = 4 * ((cosh x)⁻¹ * (cosh t)⁻¹) ^ 3 := by
  rw [one_minus_dxx_sech, one_minus_dxx_sech]; ring

theorem symbol_ge_one (kx kt : ℝ) : 1 ≤ (1 + kx ^ 2) * (1 + kt ^ 2) := by
  nlinarith [sq_nonneg kx, sq_nonneg kt, mul_nonneg (sq_nonneg kx) (sq_nonneg kt)]

theorem reduced_action (L N : ℝ) (hN : N ≠ 0) :
    deriv (fun s : ℝ => s * L - 2 * (s * s) * N) (L / (4 * N)) = 0 := by
  have h1 := (hasDerivAt_id (L / (4 * N))).mul_const L
  have h2 := (((hasDerivAt_id (L / (4 * N))).mul (hasDerivAt_id (L / (4 * N)))).const_mul
    (2 : ℝ)).mul_const N
  have h := h1.sub h2
  simp only [id] at h
  rw [h.deriv]
  first | (field_simp; done) | (field_simp; ring)

theorem not_swift_hohenberg_symbol :
    ¬ ∃ r a b c : ℝ, ∀ kx kt : ℝ,
      c * (-r - a * (kx ^ 2 + kt ^ 2) + b * (kx ^ 2 + kt ^ 2) ^ 2)
        = (1 + kx ^ 2) * (1 + kt ^ 2) := by
  rintro ⟨r, a, b, c, h⟩
  have h00 := h 0 0
  have h10 := h 1 0
  have h11 := h 1 1
  have h20 := h 2 0
  ring_nf at h00 h10 h11 h20
  linarith

end External.Adoption.SpacetimeEvents
