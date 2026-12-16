import Mathlib
import WCT.Publications.ReyesManuscripts

/-! # Counter-propagating populations and rest mass ([SOL], 2025-10-27)

Reyes claim ([SOL], proof of Theorem D.2): "Equal counter-propagating populations cancel net
linear momentum while retaining energy, so `E_n/c²` behaves as a rest mass."

Results:
* `pair_mass_sq`: two massless populations moving in opposite directions have
  `M²c⁴ = 4E₁E₂`.
* `balanced_iff`: `M c² = E₁ + E₂` (the full energy acts as rest energy) **iff** `E₁ = E₂`. The
  manuscript's "equal populations" condition is therefore exactly necessary and sufficient. No
  sign or positivity premise is needed.
* `rest_energy_balanced`: balanced pair, `√(M²c⁴) = 2E`.
* `unbalanced_deficit`: any imbalance gives `M²c⁴ < (E₁ + E₂)²`.
* `single_population_massless`: one population alone has `M = 0`.

Classical antecedent containing the complete construction: the invariant mass of a two-photon
system (Einstein 1905–06; standard special relativity). Classification of the claim: verified,
classical. External correspondence: the WCT-09/10 counter-propagating sideband pair `(±k)` is
already EQUIVALENT at the level of its conservation law (`CrossRepoPVNP`). The invariant-mass
reading has no external counterpart in the inventory (UNRESOLVED / none found).
-/

namespace Bridges.Correspondence.CounterpropagatingMass

theorem pair_mass_sq (c E₁ E₂ : ℝ) (hc : c ≠ 0) :
    ReyesPub.pairInvariantMassSqC4 c E₁ E₂ = 4 * E₁ * E₂ := by
  unfold ReyesPub.pairInvariantMassSqC4
  have e : (E₁ / c - E₂ / c) ^ 2 * c ^ 2 = (E₁ - E₂) ^ 2 := by
    rw [← sub_div, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hc)]
  rw [e]
  ring

theorem balanced_iff (c E₁ E₂ : ℝ) (hc : c ≠ 0) :
    ReyesPub.pairInvariantMassSqC4 c E₁ E₂ = (E₁ + E₂) ^ 2 ↔ E₁ = E₂ := by
  rw [pair_mass_sq c E₁ E₂ hc]
  constructor
  · intro h
    have hsq : (E₁ - E₂) ^ 2 = 0 := by nlinarith
    have := (pow_eq_zero_iff two_ne_zero).mp hsq
    linarith
  · rintro rfl
    ring

theorem rest_energy_balanced (c E : ℝ) (hc : c ≠ 0) (hE : 0 ≤ E) :
    Real.sqrt (ReyesPub.pairInvariantMassSqC4 c E E) = 2 * E := by
  rw [pair_mass_sq c E E hc]
  have e : 4 * E * E = (2 * E) ^ 2 := by ring
  rw [e, Real.sqrt_sq (by linarith)]

theorem unbalanced_deficit (c E₁ E₂ : ℝ) (hc : c ≠ 0) (hne : E₁ ≠ E₂) :
    ReyesPub.pairInvariantMassSqC4 c E₁ E₂ < (E₁ + E₂) ^ 2 := by
  rw [pair_mass_sq c E₁ E₂ hc]
  have := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  nlinarith

theorem single_population_massless (c E : ℝ) (hc : c ≠ 0) :
    ReyesPub.pairInvariantMassSqC4 c E 0 = 0 := by
  rw [pair_mass_sq c E 0 hc]
  ring

/-- Necessity of `E ≥ 0` in `rest_energy_balanced`: for `E = −1` the square root is `2 ≠ −2`. -/
theorem rest_energy_needs_sign :
    Real.sqrt (ReyesPub.pairInvariantMassSqC4 1 (-1) (-1)) ≠ 2 * (-1) := by
  rw [pair_mass_sq 1 (-1) (-1) one_ne_zero]
  have : (0 : ℝ) ≤ Real.sqrt (4 * -1 * -1) := Real.sqrt_nonneg _
  intro h
  linarith

end Bridges.Correspondence.CounterpropagatingMass
