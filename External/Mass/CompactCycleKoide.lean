import Mathlib

/-! WCT-07: Charged-Lepton Koide Geometry from a Green-Dressed Compact Family Cycle
Source: https://doi.org/10.48550/arXiv.2605.10245
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-07.md for the exact research obligation.
-/

namespace External.Mass.CompactCycleKoide

noncomputable def equalNorms (x y z : ℝ) : Prop := (x+y+z)^2/3 = (x^2+y^2+z^2) - (x+y+z)^2/3

theorem koide_from_equal_norms (x y z : ℝ) (h : equalNorms x y z) : 2*(x+y+z)^2 = 3*(x^2+y^2+z^2) := by
  unfold equalNorms at h
  linarith

/-- Cartesian form of the real three-point C3 samples in v1, eqs. (23), (27).
u and v are the real and imaginary parts of the complex doublet coefficient. -/
noncomputable def sample0 (s u : ℝ) : ℝ := s+2*u
noncomputable def sample1 (s u v : ℝ) : ℝ := s-u-Real.sqrt 3*v
noncomputable def sample2 (s u v : ℝ) : ℝ := s-u+Real.sqrt 3*v

/-- Determinant of the branch-real symmetric coefficient matrix, v1 eq. (18). -/
noncomputable def coherentDet (s u v : ℝ) : ℝ := u^2+v^2-s^2/2

theorem sample_sum (s u v : ℝ) :
    sample0 s u + sample1 s u v + sample2 s u v = 3*s := by
  unfold sample0 sample1 sample2
  ring

theorem sample_squared_sum (s u v : ℝ) :
    (sample0 s u)^2+(sample1 s u v)^2+(sample2 s u v)^2 =
      3*s^2+6*(u^2+v^2) := by
  unfold sample0 sample1 sample2
  calc
    (s+2*u)^2+(s-u-Real.sqrt 3*v)^2+(s-u+Real.sqrt 3*v)^2 =
      3*s^2+6*u^2+2*(Real.sqrt 3)^2*v^2 := by ring
    _ = 3*s^2+6*(u^2+v^2) := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring

/-- Eq. (18) implies the sampled equal-norm relation; no fitted mass input. -/
theorem coherent_samples_equal_norms (s u v : ℝ) (h : coherentDet s u v = 0) :
    equalNorms (sample0 s u) (sample1 s u v) (sample2 s u v) := by
  unfold equalNorms
  simp only [sample_sum, sample_squared_sum]
  unfold coherentDet at h
  nlinarith

/-- A nonzero coherent sample has signed-root Koide quotient 2/3 (v1 eq. 31).
Positive physical masses require a separate positive-root branch condition. -/
theorem coherent_koide_ratio (s u v : ℝ) (hs : s ≠ 0)
    (h : coherentDet s u v = 0) :
    ((sample0 s u)^2+(sample1 s u v)^2+(sample2 s u v)^2) /
      (sample0 s u+sample1 s u v+sample2 s u v)^2 = 2/3 := by
  simp only [sample_sum, sample_squared_sum]
  have hden : (3*s)^2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (by norm_num) hs)
  apply (div_eq_iff hden).2
  unfold coherentDet at h
  nlinarith

theorem coherent_sector_nonempty : ∃ s u v : ℝ, s ≠ 0 ∧ coherentDet s u v = 0 := by
  refine ⟨2, 1, 1, by norm_num, ?_⟩
  norm_num [coherentDet]

/-- Physical positive-root branch witness, independent of any measured
charged-lepton masses. -/
theorem positive_coherent_sector_nonempty :
    ∃ s u v : ℝ, s ≠ 0 ∧ coherentDet s u v = 0 ∧
      0 < sample0 s u ∧ 0 < sample1 s u v ∧ 0 < sample2 s u v := by
  have hs2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 1 < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2]
  refine ⟨Real.sqrt 2, 1, 0, by linarith, ?_, ?_, ?_, ?_⟩
  · unfold coherentDet
    nlinarith
  · unfold sample0
    linarith
  · unfold sample1
    simp
    linarith
  · unfold sample2
    simp
    linarith

/-- The physical mass quotient uses principal square roots, not signed roots.
This transfers the algebraic identity on the explicitly positive branch. -/
noncomputable def physicalMassRatio (x y z : ℝ) : ℝ :=
    (x^2+y^2+z^2)/(Real.sqrt (x^2)+Real.sqrt (y^2)+Real.sqrt (z^2))^2

theorem coherent_positive_physical_ratio (s u v : ℝ) (hs : s ≠ 0)
    (hdet : coherentDet s u v = 0)
    (hx : 0 < sample0 s u) (hy : 0 < sample1 s u v) (hz : 0 < sample2 s u v) :
    physicalMassRatio (sample0 s u) (sample1 s u v) (sample2 s u v) = 2/3 := by
  unfold physicalMassRatio
  rw [Real.sqrt_sq hx.le, Real.sqrt_sq hy.le, Real.sqrt_sq hz.le]
  exact coherent_koide_ratio s u v hs hdet

end External.Mass.CompactCycleKoide
