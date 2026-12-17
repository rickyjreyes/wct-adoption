import Mathlib
import WCT.Pinned.WCTLeanCore
import WCT.Pinned.R14Koide
import External.Topology.GiantVortices
import Bridges.Correspondence.DriftDetection

/-! # Strictness audit of the three REYES_STRONGER publication classifications

A REYES_STRONGER label needs (i) the Reyes result to imply the external one (already proved in
the PB bridges) and (ii) a strictness witness: an instance decided by the Reyes result and
outside the scope of the external result.

* PB-01 (Koide): `koide_strictness_witness`. At the root vector `(1, 0, 0)` the external
  hypothesis (equipartition) fails, so the external theorem says nothing, while the Reyes
  identity `Q = 1/(3cos²θ)` still determines `Q = 1`. **Kept.**
* PB-02 (winding): no witness exists. A general-weight Reyes sector problem (discrete weights
  `wᵢ > 0`) has minimum `(2πn − Σσ)²/H`, `H = Σ 1/wᵢ` (`weighted_sector_lower_bound`,
  `weighted_sector_attained`). That is the external parabola `a n² − b n` plus a constant
  (`weighted_min_is_external_parabola`), and every external parabola with `a > 0` arises from a
  uniform weight (`external_parabola_is_weighted`). **Reclassified EQUIVALENT.**
* PB-06 (drift): `drift_strictness_witness` restates `DriftDetection.transient_counterexample`:
  the anchored latch fires on a transient dip on which Rath's rule never fires. **Kept.**
-/

namespace Bridges.Correspondence.StrictnessAudit

open ReleaseProofs.R14

/-! ## PB-01 -/

theorem koide_strictness_witness :
    ¬ ((1 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = 2 / 3 * (1 + 0 + 0) ^ 2) ∧
      koideFromRoots 1 0 0 = 1 ∧
      WCTLean.geometricKoide (angleCosSquared 1 0 0) = koideFromRoots 1 0 0 := by
  refine ⟨by norm_num, by norm_num [koideFromRoots], ?_⟩
  norm_num [WCTLean.geometricKoide, angleCosSquared, koideFromRoots]

/-- The Reyes identity decides `Q` on every root vector with nonzero sum and norm. -/
theorem reyes_identity_everywhere (x y z : ℝ) (hs : x + y + z ≠ 0)
    (hn : x ^ 2 + y ^ 2 + z ^ 2 ≠ 0) :
    koideFromRoots x y z = WCTLean.geometricKoide (angleCosSquared x y z) := by
  unfold WCTLean.geometricKoide koideFromRoots angleCosSquared
  field_simp
  ring

/-! ## PB-02 -/

theorem weighted_sector_lower_bound {N : ℕ} (w x : Fin N → ℝ) (hw : ∀ i, 0 < w i) (D : ℝ)
    (hx : ∑ i, x i = D) :
    D ^ 2 / (∑ i, 1 / w i) ≤ ∑ i, w i * x i ^ 2 := by
  have hH : 0 ≤ ∑ i, 1 / w i := Finset.sum_nonneg (fun i _ => (one_div_pos.mpr (hw i)).le)
  have hR : 0 ≤ ∑ i, w i * x i ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
  rcases hH.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact hR
  · have key : 0 ≤ ∑ i, w i * (x i - D / (∑ j, 1 / w j) / w i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
    have expand : ∑ i, w i * (x i - D / (∑ j, 1 / w j) / w i) ^ 2 =
        ∑ i, w i * x i ^ 2 - 2 * (D / (∑ j, 1 / w j)) * ∑ i, x i +
          (D / (∑ j, 1 / w j)) ^ 2 * ∑ i, 1 / w i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have := (hw i).ne'
      first | (field_simp; done) | (field_simp; ring)
    rw [expand, hx] at key
    have hne : (∑ j, 1 / w j) ≠ 0 := hpos.ne'
    have e : (D / (∑ j, 1 / w j)) ^ 2 * ∑ i, 1 / w i - 2 * (D / (∑ j, 1 / w j)) * D =
        -(D ^ 2 / (∑ j, 1 / w j)) := by
      first | (field_simp; done) | (field_simp; ring)
    linarith

theorem weighted_sector_attained {N : ℕ} (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) (D : ℝ)
    (hpos : 0 < ∑ i, 1 / w i) :
    let x := fun i => D / (∑ j, 1 / w j) / w i
    ∑ i, x i = D ∧ ∑ i, w i * x i ^ 2 = D ^ 2 / (∑ i, 1 / w i) := by
  intro x
  have hne : (∑ j, 1 / w j) ≠ 0 := hpos.ne'
  constructor
  · simp only [x]
    rw [show (∑ i, D / (∑ j, 1 / w j) / w i) = D / (∑ j, 1 / w j) * ∑ i, 1 / w i by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring]
    field_simp
  · simp only [x]
    rw [show (∑ i, w i * (D / (∑ j, 1 / w j) / w i) ^ 2) =
        (D / (∑ j, 1 / w j)) ^ 2 * ∑ i, 1 / w i by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      have := (hw i).ne'
      first | (field_simp; done) | (field_simp; ring)]
    first | (field_simp; done) | (field_simp; ring)

/-- The weighted sector minimum is the external parabola with `a = 4π²/H`, `b = 4π Sσ/H`. -/
theorem weighted_min_is_external_parabola (H Sσ : ℝ) (hH : H ≠ 0) (n : ℤ) :
    (2 * Real.pi * (n : ℝ) - Sσ) ^ 2 / H =
      External.Topology.GiantVortices.sectorEnergy (4 * Real.pi ^ 2 / H)
        (4 * Real.pi * Sσ / H) n + Sσ ^ 2 / H := by
  unfold External.Topology.GiantVortices.sectorEnergy
  first | (field_simp; done) | (field_simp; ring)

/-- Every external parabola with `a > 0` is a weighted sector minimum, with
`H = 4π²/a` and `Sσ = πb/a`. -/
theorem external_parabola_is_weighted (a b : ℝ) (n : ℤ) (ha : 0 < a) :
    External.Topology.GiantVortices.sectorEnergy a b n =
      (2 * Real.pi * (n : ℝ) - Real.pi * b / a) ^ 2 / (4 * Real.pi ^ 2 / a) -
        (Real.pi * b / a) ^ 2 / (4 * Real.pi ^ 2 / a) := by
  have ha0 : a ≠ 0 := ha.ne'
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold External.Topology.GiantVortices.sectorEnergy
  first | (field_simp; done) | (field_simp; ring)

/-! ## PB-06 -/

theorem drift_strictness_witness :
    Bridges.Correspondence.DriftDetection.anchoredFires (1 - 0.75)
        (fun s => 1 - Bridges.Correspondence.DriftDetection.dip s) 0 ∧
      ∀ t, ¬ Bridges.Correspondence.DriftDetection.rathFires 0.75
        Bridges.Correspondence.DriftDetection.dip t :=
  Bridges.Correspondence.DriftDetection.transient_counterexample

end Bridges.Correspondence.StrictnessAudit
