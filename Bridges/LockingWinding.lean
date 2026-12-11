import External.Topology.GiantVortices
import WCT.Formalized.LoopLocking

/-! # WCT-02 ↔ Reyes loop-locking action (E3–E4)

The minimum of the discrete E3 action in the winding-`n` sector is a
quadratic sector energy of exactly the external reduced form
`a n² - b n` plus a constant, with `a = 4π²/∑(1/w)` and
`b = 4π ∑σ / ∑(1/w)`. Consequently the WCT locking functional selects the
winding nearest to `∑σ / 2π` (total curvature over 2π), and every external
reduced pair `(a > 0, b)` is realised by a one-cell locking model.

Classification: equivalence of the *reduced quadratic selection rules*
under the parameter identification `∑σ = π b / a`. The identification is an
assumption: WCT supplies no derivation of the external rotation parameter
`b`, and neither model here is the nonlinear Gross–Pitaevskii dynamics of the
source. -/

namespace Bridges.LockingWinding

open External.Topology.GiantVortices WCT.Formalized.LoopLocking

theorem locking_sector_is_sectorEnergy {N : ℕ} [NeZero N] (w σ : Fin N → ℝ)
    (hw : ∀ i, 0 < w i) (n : ℤ) :
    (alpha w σ n)^2 * invWeight w =
      sectorEnergy (4*Real.pi^2/invWeight w) (4*Real.pi*(∑ i, σ i)/invWeight w) n +
        (∑ i, σ i)^2/invWeight w := by
  rw [sector_minimum_quadratic w σ hw n]
  unfold sectorEnergy
  ring

/-- The locking functional selects the winding nearest to `∑σ/(2π)`. -/
theorem locking_selects_nearest {N : ℕ} [NeZero N] (w σ : Fin N → ℝ)
    (hw : ∀ i, 0 < w i) (n : ℤ) :
    (∀ m : ℤ, (alpha w σ n)^2 * invWeight w ≤ (alpha w σ m)^2 * invWeight w) ↔
      |(n:ℝ) - (∑ i, σ i)/(2*Real.pi)| ≤ 1/2 := by
  have hW := invWeight_pos w hw
  have ha : 0 < 4*Real.pi^2/invWeight w := by positivity
  have hiff := ground_winding_iff (4*Real.pi^2/invWeight w)
    (4*Real.pi*(∑ i, σ i)/invWeight w) ha n
  have hratio : 4*Real.pi*(∑ i, σ i)/invWeight w / (2*(4*Real.pi^2/invWeight w)) =
      (∑ i, σ i)/(2*Real.pi) := by
    have := Real.pi_pos.ne'
    field_simp
    ring
  rw [hratio] at hiff
  rw [← hiff]
  simp only [locking_sector_is_sectorEnergy w σ hw]
  constructor
  · intro h m; have := h m; linarith
  · intro h m; have := h m; linarith

/-- Surjectivity onto the external reduced family: every `(a > 0, b)` is the
sector energy of a one-cell locking model, up to an additive constant. -/
theorem every_reduced_pair_realised (a b : ℝ) (ha : 0 < a) :
    ∃ (w σ : Fin 1 → ℝ), (∀ i, 0 < w i) ∧ ∃ c : ℝ, ∀ n : ℤ,
      (alpha w σ n)^2 * invWeight w = sectorEnergy a b n + c := by
  have hp := Real.pi_pos
  refine ⟨fun _ => a/(4*Real.pi^2), fun _ => Real.pi*b/a, fun _ => by positivity, ?_⟩
  refine ⟨(Real.pi*b/a)^2 * (a/(4*Real.pi^2)), fun n => ?_⟩
  rw [locking_sector_is_sectorEnergy _ _ (fun _ => by positivity) n]
  simp only [invWeight, Finset.univ_unique, Finset.sum_singleton]
  unfold sectorEnergy
  have ha' := ha.ne'
  have hp' := hp.ne'
  field_simp
  ring

end Bridges.LockingWinding
