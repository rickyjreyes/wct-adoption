import Mathlib
import WCT.Pinned.PVNPSideband
import External.Photonics.NonlinearTimeCrystals
import External.Photonics.KGapSolitonsSource
import Bridges.Correspondence.BiharmonicBlowup

/-! # Cross-repository bridges found by the full-corpus screen (PVNP and math repositories)

Screen: `Correspondence/tools/crossrepo.py`; adjudication: `Correspondence/crossrepo/adjudication.json`.
Reyes declarations are pinned verbatim in `WCT.Pinned.PVNPSideband` (PVNP commit 6e90865,
math commit b59519c). External declarations are the existing, independently written modules
`External.Photonics.NonlinearTimeCrystals` (WCT-09, arXiv 2608.13743 v1, Aug 2026),
`External.Photonics.KGapSolitonsSource` (WCT-10) and `Bridges.Correspondence.BiharmonicBlowup`
(arXiv 2610.24244). Each bridge derives one side's statement from the other side's theorem
through an explicit change of parameters; no external object is defined as a Reyes object.

## The two-mode linear systems

* External (WCT-09, averaged tongue, outside the gain band): `A' = −p B`, `B' = r A`, with the
  conserved quantity `r A² + p B²`.
* Reyes (PVNP sideband linearisation of the constant cubic–quintic plane wave):
  `x' = h y`, `y' = −(h + 2g) x`, with the conserved quantity `(h + 2g) x² + h y²`.

The coefficient map `h = −p`, `g = (p − r)/2` (inverse `p = −h`, `r = −(h + 2g)`) is a bijection
of `ℝ²` that carries one system onto the other and the external invariant onto the negative of
the Reyes invariant. Both conservation laws are instances of the textbook invariant of a planar
linear system with zero trace; the overlap is generic. -/

namespace Bridges.Correspondence.CrossRepoPVNP

open PVNP.SidebandAmplification

/-- The coefficient map and its inverse. -/
noncomputable def toSideband (p r : ℝ) : ℝ × ℝ := (-p, (p - r) / 2)
def toTimeCrystal (h g : ℝ) : ℝ × ℝ := (-h, -(h + 2 * g))

theorem toSideband_toTimeCrystal (h g : ℝ) :
    toSideband (toTimeCrystal h g).1 (toTimeCrystal h g).2 = (h, g) := by
  simp only [toSideband, toTimeCrystal, Prod.mk.injEq]; constructor <;> ring

theorem toTimeCrystal_toSideband (p r : ℝ) :
    toTimeCrystal (toSideband p r).1 (toSideband p r).2 = (p, r) := by
  simp only [toSideband, toTimeCrystal, Prod.mk.injEq]; constructor <;> ring

/-- Under the map the invariants agree up to sign. -/
theorem invariant_map (p r a b : ℝ) :
    r * a ^ 2 + p * b ^ 2 =
      -(((toSideband p r).1 + 2 * (toSideband p r).2) * a ^ 2 + (toSideband p r).1 * b ^ 2) := by
  simp only [toSideband]; ring

/-- Reyes ⇒ external: the WCT-09 conservation law follows from PVNP
`sideband_energy_conserved` applied with `h = −p`, `g = (p − r)/2`. -/
theorem timeCrystal_conservation_from_sideband (p r : ℝ) (A B : ℝ → ℝ)
    (hA : ∀ t, HasDerivAt A (-p * B t) t) (hB : ∀ t, HasDerivAt B (r * A t) t) (t : ℝ) :
    r * A t ^ 2 + p * B t ^ 2 = r * A 0 ^ 2 + p * B 0 ^ 2 := by
  have hx : ∀ t, HasDerivAt A ((-p) * B t) t := hA
  have hy : ∀ t, HasDerivAt B (-((-p) + 2 * ((p - r) / 2)) * A t) t := by
    intro t; convert hB t using 1; ring
  have := sideband_energy_conserved (h := -p) (g := (p - r) / 2) hx hy t
  linear_combination (-1 : ℝ) * this

/-- External ⇒ Reyes: PVNP `sideband_energy_conserved` follows from the WCT-09
`outside_conserved` applied with `p = −h`, `r = −(h + 2g)`. -/
theorem sideband_conservation_from_timeCrystal {h g : ℝ} {x y : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (h * y t) t) (hy : ∀ t, HasDerivAt y (-(h + 2 * g) * x t) t)
    (t : ℝ) :
    (h + 2 * g) * (x t) ^ 2 + h * (y t) ^ 2 = (h + 2 * g) * (x 0) ^ 2 + h * (y 0) ^ 2 := by
  have hA : ∀ t, HasDerivAt x (-(-h) * y t) t := by intro t; convert hx t using 1; ring
  have := External.Photonics.NonlinearTimeCrystals.outside_conserved (-h) (-(h + 2 * g)) x y hA hy t
  linear_combination (-1 : ℝ) * this

/-- Instability criterion, derived from both sides: for `h > 0` the PVNP sideband system has a
nontrivial exponentially growing real mode `(x, y) = e^{μt}(A, B)`, `μ > 0`, iff `h + 2g < 0`.
The eigenvalue condition is WCT-10 `averaged_flow_iff` (`p = h`, `q = h + 2g`); the sign
criterion and the rate are PVNP `unstable_sideband_iff` and `growing_rate`. -/
theorem sideband_growing_mode_iff {h g : ℝ} (hh : 0 < h) :
    (∃ μ : ℝ, 0 < μ ∧ ∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧ μ * A = h * B ∧ μ * B = -(h + 2 * g) * A) ↔
      h + 2 * g < 0 := by
  constructor
  · rintro ⟨μ, hμ, hAB⟩
    have hsq := (External.Photonics.KGapSolitonsSource.averaged_flow_iff h (h + 2 * g) μ).1 hAB
    have hpos : 0 < -h * (h + 2 * g) := by nlinarith [sq_pos_of_pos hμ]
    exact (unstable_sideband_iff hh).1 hpos
  · intro hneg
    obtain ⟨μ, hμ, hsq⟩ := growing_rate ((unstable_sideband_iff (g := g) hh).2 hneg)
    refine ⟨μ, hμ, ?_⟩
    exact (External.Photonics.KGapSolitonsSource.averaged_flow_iff h (h + 2 * g) μ).2
      (by rw [hsq]; ring)

/-- The bounded regimes of the two bound theorems are disjoint under the coefficient map:
WCT-09 `outside_bounded` assumes `p ≥ 0, r > 0`, which maps to `h ≤ 0, h + 2g < 0`
(negative-definite Reyes energy), while PVNP `stable_sideband_bound` assumes `h > 0, h + 2g > 0`.
Already `p ≥ 0` excludes `h > 0`, so neither bound theorem is an instance of the other.
The premise audit (`Counterexamples.CrossRepoPremises`) shows the PVNP sign premises are not
needed for the inequality itself (`stable_sideband_bound_unconditional`). Outside the
positive-definite regime, however, its left side is nonpositive (`indefinite_regime_lhs_nonpos`)
and it bounds nothing. The disjointness is therefore a disjointness of the *informative* regimes:
the WCT-09 upper bound is not a consequence of the PVNP theorem in either form. -/
theorem bound_regimes_disjoint (p r : ℝ) (hp : 0 ≤ p) :
    ¬ (0 < (toSideband p r).1 ∧ 0 < (toSideband p r).1 + 2 * (toSideband p r).2) := by
  simp only [toSideband]; intro h; linarith [h.1]

/-- Distinguishing instance: `(p, r) = (1, 1)` is covered by `outside_bounded`, and its image
`(h, g) = (−1, 0)` is outside the hypotheses of `stable_sideband_bound`. -/
theorem bound_regimes_witness :
    (0 ≤ (1 : ℝ) ∧ (0 : ℝ) < 1) ∧ toSideband 1 1 = (-1, 0) ∧ ¬ (0 < (-1 : ℝ)) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, by norm_num⟩
  simp only [toSideband, Prod.mk.injEq]; norm_num

/-! ## Elementary exponential bounds (supporting lemmas; not counted as substantive matches) -/

/-- PVNP `one_sub_exp_neg_le_sqrt` follows from the arXiv 2610.24244 bound
`1 − e^{−x} ≤ min(x, 1)` (`defect_upper`) and `min(x, 1) ≤ √x`. -/
theorem pvnp_sqrt_bound_from_defect (x : ℝ) (hx : 0 ≤ x) : 1 - Real.exp (-x) ≤ Real.sqrt x := by
  have hd := Bridges.Correspondence.BiharmonicBlowup.defect_upper x
  have hm : min x 1 ≤ Real.sqrt x := by
    rcases le_total x 1 with h1 | h1
    · rw [min_eq_left h1]
      have hs := Real.sq_sqrt hx
      have hs0 := Real.sqrt_nonneg x
      have hs1 : Real.sqrt x ≤ 1 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h1
      nlinarith
    · rw [min_eq_right h1]
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h1
  exact hd.trans hm

/-- The external bound is strictly sharper than the PVNP one at `x = 1/4`. -/
theorem defect_strictly_sharper : min (1 / 4 : ℝ) 1 < Real.sqrt (1 / 4) := by
  have : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [this, min_eq_left (by norm_num : (1 / 4 : ℝ) ≤ 1)]; norm_num

/-- math `E57Cert.mul_exp_neg_le_one` follows from the arXiv 2610.24244 inequality
`x e^{−x} ≤ 1 − e^{−x}` (`xexp_le_defect`), which holds for every real `x`. -/
theorem e57_bound_from_xexp (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  have h := Bridges.Correspondence.BiharmonicBlowup.xexp_le_defect x
  have he := Real.exp_pos (-x)
  linarith

/-- Consistency with the pinned Reyes statements. -/
theorem pinned_consistency (x : ℝ) (hx : 0 ≤ x) :
    1 - Real.exp (-x) ≤ Real.sqrt x ∧ x * Real.exp (-x) ≤ 1 :=
  ⟨PVNP.AnalyticAlmostConservation.one_sub_exp_neg_le_sqrt hx,
    ReyesMath.E57Cert.mul_exp_neg_le_one hx⟩

end Bridges.Correspondence.CrossRepoPVNP
