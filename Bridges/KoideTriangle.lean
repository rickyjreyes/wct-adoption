import External.Mass.VortonKoide
import External.Mass.CompactCycleKoide
import WCT.Pinned.R14Koide

/-! # WCT-04 ↔ WCT-07 ↔ Reyes R14: one scalar condition

* WCT-04's 45° cone constraint, WCT-07's equal singlet/doublet norms, and
  R14's `koideFromRoots = 2/3` / `angleCosSquared = 1/2` are the same
  condition on a real triple (with the stated nondegeneracy).
* By `External.Mass.CompactCycleKoide.equal_norms_iff_coherent`, the WCT-07
  determinant condition is that same condition in Fourier coordinates.
* `koide_underdetermines_ratios`: the condition does not fix mass ratios;
  it is a single equation on a 3-dimensional space, so any claimed numerical
  prediction requires additional input (e.g. a phase), which neither external
  source nor R14 supplies in the formalised material.

Classification: mathematical equivalence of the three scalar statements.
No physical mechanism, mass prediction, or adoption follows. -/

namespace Bridges.KoideTriangle

open External.Mass.VortonKoide External.Mass.CompactCycleKoide ReleaseProofs.R14

theorem cone_iff_equal_norms (x y z : ℝ) : coneConstraint x y z ↔ equalNorms x y z := by
  unfold coneConstraint equalNorms
  constructor <;> intro h <;> linarith

theorem cone_iff_r14_ratio (x y z : ℝ) (hs : x+y+z ≠ 0) :
    coneConstraint x y z ↔ koideFromRoots x y z = 2/3 := by
  unfold coneConstraint koideFromRoots
  rw [div_eq_iff (pow_ne_zero 2 hs)]
  constructor <;> intro h <;> linarith

/-- 45° inclination to `(1,1,1)`: `cos² = 1/2` iff the cone constraint. -/
theorem cone_iff_45_degrees (x y z : ℝ) (hn : x^2+y^2+z^2 ≠ 0) :
    coneConstraint x y z ↔ angleCosSquared x y z = 1/2 := by
  unfold coneConstraint angleCosSquared
  have h3 : 3*(x^2+y^2+z^2) ≠ 0 := mul_ne_zero (by norm_num) hn
  rw [div_eq_iff h3]
  constructor <;> intro h <;> linarith

/-- WCT-04 cone ⇔ WCT-07 coherent C3 sector (exact classification). -/
theorem cone_iff_coherent (x y z : ℝ) :
    coneConstraint x y z ↔
      ∃ s u v : ℝ, coherentDet s u v = 0 ∧
        sample0 s u = x ∧ sample1 s u v = y ∧ sample2 s u v = z := by
  rw [cone_iff_equal_norms, equal_norms_iff_coherent]

/-- Underdetermination: two strictly positive cone triples, one with a repeated
entry and one with three distinct entries; the 45° condition alone does not
determine the ratios. -/
theorem koide_underdetermines_ratios :
    coneConstraint 1 1 (4 + 3*Real.sqrt 2) ∧ coneConstraint 1 2 (6 + Real.sqrt 39) ∧
      (0:ℝ) < 4 + 3*Real.sqrt 2 ∧ (0:ℝ) < 6 + Real.sqrt 39 ∧
      (1:ℝ) ≠ 2 ∧ (2:ℝ) ≠ 6 + Real.sqrt 39 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h39 : Real.sqrt 39 ^ 2 = 39 := Real.sq_sqrt (by norm_num)
  have p2 := Real.sqrt_nonneg 2
  have p39 := Real.sqrt_nonneg 39
  refine ⟨?_, ?_, by positivity, by positivity, by norm_num, by linarith⟩
  · unfold coneConstraint; linear_combination (-9/2) * h2
  · unfold coneConstraint; linear_combination (-1/2) * h39

end Bridges.KoideTriangle
