import Mathlib

/-! # K. Mukherjee and H. Saito, "Self-Organized Stabilization of Straight Dark Solitons in
Stripe Supersolids", arXiv 2606.25687 v1 (24 Jun 2026)

Identity: permanent identifier `10.48550/arXiv.2606.25687`; inventory internal id 18;
displayed physics ledger rank 17 (requested case #17 of the original fifteen). Inventory
related claim: WCT-PFF-001. No adoption conclusion is drawn in this module.

Source equations (full v1 text read, including the Supplemental Material appended to it):
eq. (1) bending energy `ΔE = A² L_x Γ(k)` for the displacement `u(x) = A sin(kx)`;
eq. (2) `Γ(k) = σ₂k² + σ₄k⁴ + O(k⁶)`; SM eq. (12) `δn = −u ∂_y n₀ + (u²/2) ∂²_y n₀`;
SM eq. (14) `∫_{−L/2}^{L/2} u² dx = (A²L/2)(1 − sin(kL)/(kL))`; SM eqs. (26)–(29) contact
bending cost `ΔE_c = 0`; SM eqs. (30)–(34) LHY bending cost `ΔE_LHY = 0`.

Results:
* `sin_sq_integral`: SM eq. (14) is correct.
* `local_energy_shift_invariant`: for any local energy density `F(n)`, the `y`-integral of a
  rigidly shifted profile `n₀(y − u)` equals that of `n₀`. The contact and LHY bending costs
  therefore vanish exactly at every order in `u` (for a rigid local shift on the whole line),
  which confirms SM eqs. (29) and (34) and shows that the second-order cancellations found
  there are consequences of translation invariance.
* `positive_stiffness_no_band`: with `σ₂ > 0` and `σ₄ ≥ 0`, `Γ(k) > 0` for every `k ≠ 0`.

Comparison with WCT PFF-001 (PFF eq. (8), growth symbol `r + a k² − b k⁴`): writing
`−Γ(k) = −σ₂k² − σ₄k⁴` as a PFF symbol gives `r = 0`, `a = −σ₂ < 0`, `b = σ₄`. PFF's band
requires `a > 0` (`WCT.Formalized.PhaseFluxField.pff_unstable_iff`). The paper's stability
result is the absence of any positive-growth band, the opposite regime to the PFF band design.
The finite-k stripe order of dipolar condensates (roton softening, Santos, Shlyapnikov,
Lewenstein 2003) predates WCT and is cited by the paper's references [34–38].
-/

namespace External.Adoption.StripeSolitonBending

open Real

/-- SM eq. (14): `∫_{−L/2}^{L/2} (A sin(kx))² dx = (A²L/2)(1 − sin(kL)/(kL))`. -/
theorem sin_sq_integral (A k L : ℝ) (hk : k ≠ 0) :
    ∫ x in (-L / 2)..(L / 2), (A * sin (k * x)) ^ 2
      = A ^ 2 * L / 2 * (1 - sin (k * L) / (k * L)) := by
  by_cases hL : L = 0
  · subst hL; simp
  have h1 := intervalIntegral.integral_comp_mul_left (f := fun x => sin x ^ 2)
    (a := -L / 2) (b := L / 2) hk
  beta_reduce at h1
  have hm : k * (-L / 2) = -(k * (L / 2)) := by ring
  have hs : sin (k * L) = 2 * sin (k * (L / 2)) * cos (k * (L / 2)) := by
    rw [← sin_two_mul]; ring_nf
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_const_mul, h1, smul_eq_mul, integral_sin_sq, hm, sin_neg,
    cos_neg, hs]
  field_simp
  ring

/-- Any local energy `∫ F(n(y)) dy` is unchanged by a rigid shift `n₀(y) ↦ n₀(y − u)`. -/
theorem local_energy_shift_invariant (F n0 : ℝ → ℝ) (u : ℝ) :
    ∫ y, F (n0 (y - u)) = ∫ y, F (n0 y) :=
  MeasureTheory.integral_sub_right_eq_self (fun y => F (n0 y)) u

/-- Eq. (2) with `σ₂ > 0`, `σ₄ ≥ 0`: the bending cost is positive for every `k ≠ 0`. -/
theorem positive_stiffness_no_band (s2 s4 k : ℝ) (h2 : 0 < s2) (h4 : 0 ≤ s4) (hk : k ≠ 0) :
    0 < s2 * k ^ 2 + s4 * k ^ 4 := by
  have hk2 : 0 < k ^ 2 := by positivity
  have : 0 ≤ s4 * k ^ 4 := by positivity
  nlinarith [mul_pos h2 hk2]

end External.Adoption.StripeSolitonBending
