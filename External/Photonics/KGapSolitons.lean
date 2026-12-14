import Mathlib

/-! WCT-10: Time domain Stokes mechanism of pair correlated k gap solitons in nonlinear photonic time crystal slabs
Source: https://doi.org/10.48550/arXiv.2607.07340
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-10.md for the exact research obligation.
Fourth pass (source-verified, arXiv 2607.07340v1): the pair model here is exactly the centre quadrature of Methods M14–M15 at Δ = 0 (`KGapSolitonsSource.reduced_model_is_centre_quadrature`). The source's eqs. (2)–(8) and M13–M22 are checked in `KGapSolitonsSource`.
-/

namespace External.Photonics.KGapSolitons

noncomputable def pairMismatch (k₁ k₂ : ℝ) : ℝ := k₁+k₂

theorem opposite_pair (k : ℝ) : pairMismatch k (-k) = 0 := by
  simp [pairMismatch]

/-- Momentum balance is a kinematic restriction, not proof of a Stokes mechanism. -/
theorem zero_mismatch_iff (k₁ k₂ : ℝ) :
    pairMismatch k₁ k₂ = 0 ↔ k₂ = -k₁ := by
  unfold pairMismatch
  constructor <;> intro h <;> linarith


/-! ## Pair amplification inside a momentum gap (reduced parametric model)

Inside a k-gap the modes `k` and `-k` are coupled parametrically; with real
quadrature amplitudes the reduced linear dynamics is `a' = g b`, `b' = g a`
(standard degenerate-pair amplifier; not transcribed from the source). Proved:
the Manley–Rowe invariant `a² - b²` is conserved by every solution, the explicit
`cosh/sinh` solution grows exponentially, and from a single seeded mode the two
populations grow together with their difference fixed — the pair-correlation
signature. -/

theorem manley_rowe (g : ℝ) (a b : ℝ → ℝ)
    (ha : ∀ t, HasDerivAt a (g * b t) t) (hb : ∀ t, HasDerivAt b (g * a t) t) (t : ℝ) :
    a t ^ 2 - b t ^ 2 = a 0 ^ 2 - b 0 ^ 2 := by
  have hE : ∀ s, HasDerivAt (fun s => a s ^ 2 - b s ^ 2) 0 s := by
    intro s
    convert ((ha s).pow 2).sub ((hb s).pow 2) using 1
    push_cast; ring
  exact is_const_of_deriv_eq_zero (fun s => (hE s).differentiableAt) (fun s => (hE s).deriv) t 0

theorem pair_solution (g a0 b0 : ℝ) (t : ℝ) :
    HasDerivAt (fun t => a0 * Real.cosh (g*t) + b0 * Real.sinh (g*t))
      (g * (b0 * Real.cosh (g*t) + a0 * Real.sinh (g*t))) t ∧
    HasDerivAt (fun t => b0 * Real.cosh (g*t) + a0 * Real.sinh (g*t))
      (g * (a0 * Real.cosh (g*t) + b0 * Real.sinh (g*t))) t := by
  have hc : HasDerivAt (fun t => Real.cosh (g*t)) (Real.sinh (g*t) * g) t := by
    simpa using ((hasDerivAt_id t).const_mul g).cosh
  have hs : HasDerivAt (fun t => Real.sinh (g*t)) (Real.cosh (g*t) * g) t := by
    simpa using ((hasDerivAt_id t).const_mul g).sinh
  constructor
  · convert (hc.const_mul a0).add (hs.const_mul b0) using 1; ring
  · convert (hc.const_mul b0).add (hs.const_mul a0) using 1; ring

/-- Seeded single mode: signal `cosh² (g t)` and idler `sinh² (g t)` differ by
exactly one quantum-normalised unit at all times, while the idler grows without
bound for `g ≠ 0`. -/
theorem seeded_pair_correlation (g t : ℝ) :
    Real.cosh (g*t) ^ 2 - Real.sinh (g*t) ^ 2 = 1 := by
  rw [Real.cosh_sq]; ring

theorem idler_unbounded (g : ℝ) (hg : g ≠ 0) (M : ℝ) :
    ∃ t : ℝ, M < Real.sinh (g*t) := by
  obtain ⟨y, hy⟩ : ∃ y, M < Real.sinh y := by
    have hsurj := Real.sinh_surjective (M+1)
    obtain ⟨y, hy⟩ := hsurj
    exact ⟨y, by linarith⟩
  exact ⟨y/g, by rw [mul_div_cancel₀ y hg]; exact hy⟩

/-- `g ≠ 0` is necessary: with `g = 0` the idler stays at `0`. -/
theorem idler_bounded_at_zero (t : ℝ) : Real.sinh (0*t) = 0 := by simp

end External.Photonics.KGapSolitons
