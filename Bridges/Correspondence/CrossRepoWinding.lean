import Mathlib
import WCT.Pinned.PhaseLockingNearest
import External.Topology.GiantVortices

/-! # Cross-repository bridge: winding-sector selection

The two sides are:

* **External, reduced.** `External.Topology.GiantVortices.sectorEnergy a b w = a w² − b w`.
  This is a reduced winding-selection model for WCT-02 (arXiv 2607.19840). It is not an equation
  of the source, so this bridge does not move the WCT-02 item percentages.
* **Reyes.** F07 `sector_selection` in `math/lean/MathProofs/PhaseLockingContinuous.lean`
  (a82926d, 2026-10-26). It says the least-energy winding sectors are
  `{n | ∀ n', |n − ζ| ≤ |n' − ζ|}`. The measure-free lemmas `nearest_integers_unique` and
  `nearest_integers_tie` are pinned verbatim in `WCT.Pinned.PhaseLockingNearest`.

What is proved:

1. `ground_set_eq_nearest`: the ground windings of the external energy form exactly the Reyes
   nearest-integer set, with centre `ζ = b/(2a)`.
2. `ground_unique_off_half` and `ground_degenerate_at_half`: the two Reyes lemmas then give
   uniqueness (`round ζ`) away from half-integers and a two-fold degeneracy `{k, k+1}` at
   `ζ = k + 1/2`.
3. `reyes_tie_from_external`: Reyes's `nearest_integers_tie` is re-derived from the external
   characterisation `nearest_integer_iff`, by a route that does not use the Reyes proof.
4. `uniform_weight_transform`: the Reyes uniform-weight sector minimum `w₀/S·(2πn − Sσ₀)²`
   equals the external energy under `a = 4π²w₀/S`, `b = 4πw₀σ₀`, up to an `n`-independent
   constant. The centres agree: `ζ = b/(2a) = Sσ₀/(2π)`.
5. `half_integer_witness`: nonvacuity of the degenerate case.

The selection rule itself (integer minimisers of a parabola) is classical persistent-current
physics and predates both sides. It is recorded as a generic equivalence, not as adoption. -/

namespace Bridges.Correspondence.CrossRepoWinding

open External.Topology.GiantVortices

/-- The `|·|` form of the external nearest-integer characterisation. -/
theorem nearest_set_iff (t : ℝ) (n : ℤ) :
    (∀ n' : ℤ, |(n : ℝ) - t| ≤ |(n' : ℝ) - t|) ↔ |(n : ℝ) - t| ≤ 1 / 2 := by
  rw [← nearest_integer_iff]
  exact forall_congr' fun m => sq_le_sq.symm

/-- The ground windings of the external sector energy, written in the set form of
Reyes `sector_selection`, with centre `b/(2a)`. -/
theorem ground_set_eq_nearest (a b : ℝ) (ha : 0 < a) :
    {w : ℤ | ∀ m : ℤ, sectorEnergy a b w ≤ sectorEnergy a b m} =
      {n : ℤ | ∀ n' : ℤ, |(n : ℝ) - b / (2 * a)| ≤ |(n' : ℝ) - b / (2 * a)|} := by
  ext w
  simp only [Set.mem_setOf_eq]
  rw [ground_winding_iff a b ha w, nearest_set_iff]

/-- Away from half-integers the ground winding is unique (via Reyes `nearest_integers_unique`). -/
theorem ground_unique_off_half (a b : ℝ) (ha : 0 < a)
    (hζ : ∀ k : ℤ, b / (2 * a) ≠ k + 1 / 2) :
    {w : ℤ | ∀ m : ℤ, sectorEnergy a b w ≤ sectorEnergy a b m} = {round (b / (2 * a))} := by
  rw [ground_set_eq_nearest a b ha]
  exact ReyesMath.nearest_integers_unique _ hζ

/-- At a half-integer centre the ground winding is two-fold degenerate
(via Reyes `nearest_integers_tie`). -/
theorem ground_degenerate_at_half (a b : ℝ) (ha : 0 < a) (k : ℤ)
    (hk : b / (2 * a) = k + 1 / 2) :
    {w : ℤ | ∀ m : ℤ, sectorEnergy a b w ≤ sectorEnergy a b m} = {k, k + 1} := by
  rw [ground_set_eq_nearest a b ha, hk]
  exact ReyesMath.nearest_integers_tie k

/-- Reyes's `nearest_integers_tie`, re-derived from the external `nearest_integer_iff`. -/
theorem reyes_tie_from_external (k : ℤ) :
    {n : ℤ | ∀ n' : ℤ, |(n : ℝ) - (k + 1 / 2)| ≤ |(n' : ℝ) - (k + 1 / 2)|} = {k, k + 1} := by
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [nearest_set_iff, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : k ≤ n := by
      have : (k : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have h2' : n ≤ k + 1 := by
      have : (n : ℝ) ≤ k + 1 := by linarith
      exact_mod_cast this
    omega
  · rintro (rfl | rfl)
    · constructor <;> linarith
    · push_cast
      constructor <;> linarith

/-- The Reyes uniform-weight sector minimum is the external energy up to an `n`-independent
shift, with `a = 4π²w₀/S` and `b = 4πw₀σ₀`. -/
theorem uniform_weight_transform (S w₀ σ₀ : ℝ) (hS : S ≠ 0) (n : ℤ) :
    sectorEnergy (4 * Real.pi ^ 2 * w₀ / S) (4 * Real.pi * w₀ * σ₀) n =
      w₀ / S * (2 * Real.pi * n - S * σ₀) ^ 2 - w₀ * S * σ₀ ^ 2 := by
  unfold sectorEnergy
  field_simp [hS]
  ring

/-- The two centres agree: `b/(2a) = Sσ₀/(2π)`. -/
theorem uniform_weight_centre (S w₀ σ₀ : ℝ) (hw : w₀ ≠ 0) :
    (4 * Real.pi * w₀ * σ₀) / (2 * (4 * Real.pi ^ 2 * w₀ / S)) = S * σ₀ / (2 * Real.pi) := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  rcases eq_or_ne S 0 with rfl | hS
  · simp
  · field_simp
    ring

/-- Nonvacuity: with `a = b = 1` the centre is `1/2` and the ground windings are `{0, 1}`. -/
theorem half_integer_witness :
    {w : ℤ | ∀ m : ℤ, sectorEnergy 1 1 w ≤ sectorEnergy 1 1 m} = {0, 1} := by
  have := ground_degenerate_at_half 1 1 one_pos 0 (by norm_num)
  simpa using this

/-- Nonvacuity: with `a = 1, b = 0` the unique ground winding is `0`. -/
theorem unique_witness :
    {w : ℤ | ∀ m : ℤ, sectorEnergy 1 0 w ≤ sectorEnergy 1 0 m} = {0} := by
  have h := ground_unique_off_half 1 0 one_pos (by
    intro k hk
    have : (k : ℝ) = -(1 / 2) := by
      have : (0 : ℝ) / (2 * 1) = 0 := by norm_num
      linarith
    have h2 : (2 * k : ℤ) = -1 := by
      have : ((2 * k : ℤ) : ℝ) = -1 := by push_cast; linarith
      exact_mod_cast this
    omega)
  simpa using h

end Bridges.Correspondence.CrossRepoWinding
