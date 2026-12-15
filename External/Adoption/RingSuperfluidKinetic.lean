import Mathlib

/-! # M. O. C. Pires, "Phase-space origin of superfluid stability in ring Bose–Einstein
condensates", arXiv 2604.12030 v1 (13 Apr 2026); published Eur. Phys. J. D (online
2026-09-18), doi 10.1140/epjd/s10053-026-01252-6

Identity: the inventory record's permanent identifier is the journal DOI
`10.1140/epjd/s10053-026-01252-6` (inventory internal id 21; displayed physics ledger rank 20;
requested case #20 of the original fifteen). The journal text is not reachable from this
environment; the arXiv preprint 2604.12030 v1 (same author and title, matched via Crossref) was
read in full. Statements below are about the preprint. Inventory related claim:
WCT-CORE-001. No adoption conclusion is drawn in this module.

Source equations (preprint v1): eq. (1) ring GP equation; eq. (4) `v_ℓ = ħℓ/(mR)`;
eq. (8) Vlasov form `∂_t W + v_ℓ ∂_θ W − (∂_θ V) Δ_ℓ W = 0`; eq. (10)
`Δ_ℓ W = [W(ℓ+1) − W(ℓ−1)]/2`; eq. (21)
`1 − (gqn₀/2)[1/(ω − qv_{ℓ₀+1}) − 1/(ω − qv_{ℓ₀−1})] = 0`; eqs. (22)–(25) smooth limit
`(ω − qv_{ℓ₀})² = c_s²q²`, `c_s² = gn₀/m`; eq. (28) resonance `v_ℓ = v_{ℓ₀} ± c_s`.

Results (write `Ω = ω − qv_{ℓ₀}`, `δ = qΔv`, `Δv = ħ/(mR)`, `G = gqn₀`):
* `discrete_dispersion_closed_form`: eq. (21) is equivalent to `Ω² = δ² + Gδ`. It is solvable
  in closed form, and the paper does not solve it.
* `discrete_modes_real`: for `δ > 0`, `G ≥ 0` both roots are real; no complex (damped) root
  exists in the discrete ring. This is a sharper form of the paper's suppression claim.
* `smooth_limit_drops_free_term`: the closed form differs from the smooth-limit result
  `Ω² = Gδ` by the term `δ²`, which vanishes only for `δ = 0`. In units `ħ = m = R = 1`,
  `Gδ = gn₀q² = c_s²q²`. Outside those units, eq. (8) is dimensionally inconsistent, since
  `v_ℓ ∂_θ` has units of velocity, not frequency. The paper states `c_s² = gn₀/m` with
  dimensions but does not state the units in which (8) and (24) hold.
* `resonance_independent_of_flow`: if `c_s = NΔv` for an integer `N`, eq. (28) has the integer
  solution `ℓ = ℓ₀ + N` for every flow `ℓ₀`. The threshold `v_{ℓ₀} < c_s` is therefore not a
  consequence of (28) alone; it needs the support of `W₀`, as the paper says in words
  ("physically accessible region").

Comparison with WCT CORE-001 (GoR 2025-04-23, "Confinement and Quantization": box modes
`k_n = nπ/L`). Both quantizations are textbook boundary-condition statements:
* `ring_winding_quantized`: single-valuedness on a ring, `e^{2πiℓ} = 1 ⇔ ℓ ∈ ℤ`.
* `box_quantization`: Dirichlet box, `sin(kL) = 0 ⇔ kL ∈ πℤ`.
Neither is specific to WCT or to the external paper.
-/

namespace External.Adoption.RingSuperfluidKinetic

/-- Eq. (21) ⇔ `Ω² = δ² + Gδ` (away from the poles `Ω = ±δ`). -/
theorem discrete_dispersion_closed_form (G Ω δ : ℝ) (h1 : Ω - δ ≠ 0) (h2 : Ω + δ ≠ 0) :
    1 - G / 2 * (1 / (Ω - δ) - 1 / (Ω + δ)) = 0 ↔ Ω ^ 2 = δ ^ 2 + G * δ := by
  have key : 1 - G / 2 * (1 / (Ω - δ) - 1 / (Ω + δ))
      = (Ω ^ 2 - (δ ^ 2 + G * δ)) / ((Ω - δ) * (Ω + δ)) := by
    field_simp; ring
  rw [key, div_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (mul_ne_zero h1 h2)
  · intro h; exact Or.inl h

/-- For `δ > 0`, `G ≥ 0`, `Ω² = δ² + Gδ > 0`: both roots are real and nonzero. -/
theorem discrete_modes_real (G δ : ℝ) (hδ : 0 < δ) (hG : 0 ≤ G) : 0 < δ ^ 2 + G * δ := by
  have : 0 ≤ G * δ := mul_nonneg hG hδ.le
  nlinarith [sq_pos_of_pos hδ]

/-- The discrete and smooth-limit dispersions agree only for `δ = 0`. -/
theorem smooth_limit_drops_free_term (G δ : ℝ) : δ ^ 2 + G * δ = G * δ ↔ δ = 0 := by
  constructor
  · intro h
    have : δ ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  · rintro rfl; ring

/-- If `c_s = N Δv`, eq. (28) (`+` branch) has the integer solution `ℓ = ℓ₀ + N` for every
flow `ℓ₀`. -/
theorem resonance_independent_of_flow (dv : ℝ) (N : ℤ) (ℓ0 : ℤ) :
    ∃ ℓ : ℤ, (ℓ : ℝ) * dv = (ℓ0 : ℝ) * dv + (N : ℝ) * dv :=
  ⟨ℓ0 + N, by push_cast; ring⟩

/-- Single-valuedness on the ring: `e^{2πiℓ} = 1 ⇔ ℓ ∈ ℤ`. -/
theorem ring_winding_quantized (ℓ : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * ℓ) = 1 ↔ ∃ n : ℤ, ℓ = n := by
  rw [Complex.exp_eq_one_iff]
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have : (ℓ : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ hne
      rw [hn]; ring
    exact_mod_cast this
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

/-- Dirichlet box (GoR "Confinement and Quantization"): `sin(kL) = 0 ⇔ kL ∈ πℤ`. -/
theorem box_quantization (k L : ℝ) :
    Real.sin (k * L) = 0 ↔ ∃ n : ℤ, (n : ℝ) * Real.pi = k * L :=
  Real.sin_eq_zero_iff

end External.Adoption.RingSuperfluidKinetic
