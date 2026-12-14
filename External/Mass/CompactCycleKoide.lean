import Mathlib

/-! WCT-07: Charged-Lepton Koide Geometry from a Green-Dressed Compact Family Cycle
Source: https://doi.org/10.48550/arXiv.2605.10245
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-07.md for the exact research obligation.
Fourth pass (source-verified, arXiv 2605.10245v2): Secs. VI–IX (Green sum, determinant anisotropy, angle selection, τ test) are in `CompactCycleKoideSource`.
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

/-- Assumption-eliminated form: nonnegative samples suffice (strict positivity
is not needed); `s ≠ 0` is still required for a nonzero denominator. -/
theorem coherent_nonneg_physical_ratio (s u v : ℝ) (hs : s ≠ 0)
    (hdet : coherentDet s u v = 0)
    (hx : 0 ≤ sample0 s u) (hy : 0 ≤ sample1 s u v) (hz : 0 ≤ sample2 s u v) :
    physicalMassRatio (sample0 s u) (sample1 s u v) (sample2 s u v) = 2/3 := by
  unfold physicalMassRatio
  rw [Real.sqrt_sq hx, Real.sqrt_sq hy, Real.sqrt_sq hz]
  exact coherent_koide_ratio s u v hs hdet

theorem coherent_positive_physical_ratio (s u v : ℝ) (hs : s ≠ 0)
    (hdet : coherentDet s u v = 0)
    (hx : 0 < sample0 s u) (hy : 0 < sample1 s u v) (hz : 0 < sample2 s u v) :
    physicalMassRatio (sample0 s u) (sample1 s u v) (sample2 s u v) = 2/3 :=
  coherent_nonneg_physical_ratio s u v hs hdet hx.le hy.le hz.le

/-- The sign condition cannot be dropped entirely: a coherent triple with a
negative sample has physical (principal-root) ratio different from `2/3`. -/
theorem physical_ratio_needs_sign :
    coherentDet 1 (-(Real.sqrt 2)/2) 0 = 0 ∧ sample0 1 (-(Real.sqrt 2)/2) < 0 ∧
      physicalMassRatio (sample0 1 (-(Real.sqrt 2)/2)) (sample1 1 (-(Real.sqrt 2)/2) 0)
        (sample2 1 (-(Real.sqrt 2)/2) 0) ≠ 2/3 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hle : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  refine ⟨?_, ?_, ?_⟩
  · unfold coherentDet; linear_combination (1/4) * h2
  · unfold sample0; linarith
  · unfold physicalMassRatio sample0 sample1 sample2
    simp only [mul_zero, sub_zero, add_zero]
    have e0 : Real.sqrt ((1 + 2*(-(Real.sqrt 2)/2))^2) = Real.sqrt 2 - 1 := by
      rw [Real.sqrt_sq_eq_abs, abs_of_neg (by linarith)]; ring
    have e1 : Real.sqrt ((1 - -(Real.sqrt 2)/2)^2) = 1 + Real.sqrt 2/2 := by
      rw [Real.sqrt_sq (by linarith)]; ring
    rw [e0, e1]
    intro h
    have hpos : 0 < Real.sqrt 2 - 1 + (1 + Real.sqrt 2/2) + (1 + Real.sqrt 2/2) := by linarith
    have hden : (Real.sqrt 2 - 1 + (1 + Real.sqrt 2/2) + (1 + Real.sqrt 2/2))^2 ≠ 0 :=
      pow_ne_zero 2 hpos.ne'
    rw [div_eq_iff hden] at h
    nlinarith [h2, hlt]

/-! ## Exact classification of the coherent sector

The determinant condition (18) does not select a sub-family of the Koide
cone: it *is* the Koide cone written in C3 Fourier coordinates. Hence the
coherent-sector construction is a reparametrisation of the Koide relation and
contains no additional numerical prediction. -/

/-- Inverse C3 Fourier coordinates of an arbitrary real triple. -/
noncomputable def fourierS (x y z : ℝ) : ℝ := (x+y+z)/3
noncomputable def fourierU (x y z : ℝ) : ℝ := (2*x-y-z)/6
noncomputable def fourierV (y z : ℝ) : ℝ := (z-y)/(2*Real.sqrt 3)

theorem fourier_reconstructs (x y z : ℝ) :
    sample0 (fourierS x y z) (fourierU x y z) = x ∧
    sample1 (fourierS x y z) (fourierU x y z) (fourierV y z) = y ∧
    sample2 (fourierS x y z) (fourierU x y z) (fourierV y z) = z := by
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  unfold sample0 sample1 sample2 fourierS fourierU fourierV
  refine ⟨by ring, ?_, ?_⟩ <;> field_simp <;> ring

/-- Every real triple is uniquely a C3 sample triple. -/
theorem samples_injective (s u v s' u' v' : ℝ)
    (h0 : sample0 s u = sample0 s' u') (h1 : sample1 s u v = sample1 s' u' v')
    (h2 : sample2 s u v = sample2 s' u' v') : s = s' ∧ u = u' ∧ v = v' := by
  unfold sample0 sample1 sample2 at *
  have h3 : 0 < Real.sqrt 3 := by positivity
  have hv : Real.sqrt 3 * v = Real.sqrt 3 * v' := by linarith
  have hv' : v = v' := mul_left_cancel₀ h3.ne' hv
  refine ⟨by linarith, by linarith, hv'⟩

/-- Coherence is equivalent to equal singlet/doublet norms. -/
theorem coherent_iff_equal_norms (s u v : ℝ) :
    coherentDet s u v = 0 ↔
      equalNorms (sample0 s u) (sample1 s u v) (sample2 s u v) := by
  constructor
  · exact coherent_samples_equal_norms s u v
  · intro h
    unfold equalNorms at h
    rw [sample_sum, sample_squared_sum] at h
    unfold coherentDet
    nlinarith

/-- Classification: a real triple satisfies the equal-norm (Koide) relation
iff it is the sample triple of a coherent (det = 0) C3 configuration. -/
theorem equal_norms_iff_coherent (x y z : ℝ) :
    equalNorms x y z ↔
      ∃ s u v : ℝ, coherentDet s u v = 0 ∧
        sample0 s u = x ∧ sample1 s u v = y ∧ sample2 s u v = z := by
  constructor
  · intro h
    obtain ⟨h0, h1, h2⟩ := fourier_reconstructs x y z
    refine ⟨fourierS x y z, fourierU x y z, fourierV y z, ?_, h0, h1, h2⟩
    rw [coherent_iff_equal_norms, h0, h1, h2]
    exact h
  · rintro ⟨s, u, v, hdet, rfl, rfl, rfl⟩
    exact coherent_samples_equal_norms s u v hdet

/-- Trigonometric (Brannen-type) square-root mass form
`√m_k = s (1 + √2 cos (θ + 2πk/3))`. -/
noncomputable def trigRoot (s θ : ℝ) (k : ℕ) : ℝ :=
  s * (1 + Real.sqrt 2 * Real.cos (θ + 2*Real.pi*k/3))

theorem trig_is_coherent (s θ : ℝ) :
    coherentDet s (s*Real.sqrt 2/2 * Real.cos θ) (s*Real.sqrt 2/2 * Real.sin θ) = 0 ∧
      sample0 s (s*Real.sqrt 2/2 * Real.cos θ) = trigRoot s θ 0 ∧
      sample1 s (s*Real.sqrt 2/2 * Real.cos θ) (s*Real.sqrt 2/2 * Real.sin θ) = trigRoot s θ 1 ∧
      sample2 s (s*Real.sqrt 2/2 * Real.cos θ) (s*Real.sqrt 2/2 * Real.sin θ) = trigRoot s θ 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpy := Real.sin_sq_add_cos_sq θ
  have hc0 : Real.cos (θ + 2*Real.pi*((0:ℕ):ℝ)/3) = Real.cos θ := by simp
  have hc1 : Real.cos (θ + 2*Real.pi*((1:ℕ):ℝ)/3) =
      -(1/2)*Real.cos θ - Real.sqrt 3/2*Real.sin θ := by
    have : θ + 2*Real.pi*((1:ℕ):ℝ)/3 = θ + (Real.pi - Real.pi/3) := by push_cast; ring
    rw [this, Real.cos_add, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
      Real.sin_pi_div_three]; ring
  have hc2 : Real.cos (θ + 2*Real.pi*((2:ℕ):ℝ)/3) =
      -(1/2)*Real.cos θ + Real.sqrt 3/2*Real.sin θ := by
    have : θ + 2*Real.pi*((2:ℕ):ℝ)/3 = (θ + Real.pi/3) + Real.pi := by push_cast; ring
    rw [this, Real.cos_add_pi, Real.cos_add, Real.cos_pi_div_three,
      Real.sin_pi_div_three]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold coherentDet
    linear_combination (s^2/4*(Real.cos θ^2+Real.sin θ^2)) * h2 + (s^2/2) * hpy
  · unfold sample0 trigRoot; rw [hc0]; ring
  · unfold sample1 trigRoot; rw [hc1]; ring
  · unfold sample2 trigRoot; rw [hc2]; ring

/-- Completeness of the trigonometric form: every Koide triple with nonzero
sum is a trigonometric root triple for some phase θ. -/
theorem equal_norms_trig_complete (x y z : ℝ) (hs : x+y+z ≠ 0)
    (h : equalNorms x y z) :
    ∃ s θ : ℝ, s ≠ 0 ∧ trigRoot s θ 0 = x ∧ trigRoot s θ 1 = y ∧ trigRoot s θ 2 = z := by
  obtain ⟨s, u, v, hdet, hx, hy, hz⟩ := (equal_norms_iff_coherent x y z).1 h
  have hs0 : s ≠ 0 := by
    intro h0; apply hs
    rw [← hx, ← hy, ← hz, sample_sum, h0]; ring
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2p : 0 < Real.sqrt 2 := by positivity
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = s*Real.sqrt 2/2 := ⟨_, rfl⟩
  have hr0 : r ≠ 0 := by rw [hr]; positivity
  have hr2 : r^2 = s^2/2 := by rw [hr]; linear_combination (s^2/4) * h2
  have hnorm : (u/r)^2 + (v/r)^2 = 1 := by
    unfold coherentDet at hdet
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hr0), hr2]
    linarith
  have habs : ‖(⟨u/r, v/r⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp only
    rw [hnorm, Real.sqrt_one]
  have hw0 : (⟨u/r, v/r⟩ : ℂ) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at habs; exact zero_ne_one habs
  have hcos : Real.cos (Complex.arg ⟨u/r, v/r⟩) = u/r := by
    rw [Complex.cos_arg hw0, habs, div_one]
  have hsin : Real.sin (Complex.arg ⟨u/r, v/r⟩) = v/r := by
    rw [Complex.sin_arg, habs, div_one]
  obtain ⟨_, h0, h1, h2'⟩ := trig_is_coherent s (Complex.arg ⟨u/r, v/r⟩)
  have hu : s*Real.sqrt 2/2 * Real.cos (Complex.arg ⟨u/r, v/r⟩) = u := by
    rw [← hr, hcos]; field_simp
  have hv : s*Real.sqrt 2/2 * Real.sin (Complex.arg ⟨u/r, v/r⟩) = v := by
    rw [← hr, hsin]; field_simp
  rw [hu] at h0 h1 h2'
  rw [hv] at h1 h2'
  exact ⟨s, Complex.arg ⟨u/r, v/r⟩, hs0, h0.symm.trans hx, h1.symm.trans hy, h2'.symm.trans hz⟩


/-- Explicit statement: for nonzero sum, the Koide relation
`2(x+y+z)² = 3(x²+y²+z²)` holds iff the triple has the trigonometric form
`s(1+√2 cos(θ + 2πk/3))`, `k = 0,1,2`. -/
theorem koide_iff_trig (x y z : ℝ) (hs : x+y+z ≠ 0) :
    2*(x+y+z)^2 = 3*(x^2+y^2+z^2) ↔
      ∃ s θ : ℝ, s ≠ 0 ∧ x = s*(1+Real.sqrt 2*Real.cos θ) ∧
        y = s*(1+Real.sqrt 2*Real.cos (θ+2*Real.pi/3)) ∧
        z = s*(1+Real.sqrt 2*Real.cos (θ+4*Real.pi/3)) := by
  have e0 : ∀ θ : ℝ, trigRoot 1 θ 0 = 1 + Real.sqrt 2*Real.cos θ := by
    intro θ; simp [trigRoot]
  have e1 : ∀ s θ : ℝ, trigRoot s θ 1 = s*(1+Real.sqrt 2*Real.cos (θ+2*Real.pi/3)) := by
    intro s θ; unfold trigRoot; congr 3; push_cast; ring
  have e2 : ∀ s θ : ℝ, trigRoot s θ 2 = s*(1+Real.sqrt 2*Real.cos (θ+4*Real.pi/3)) := by
    intro s θ; unfold trigRoot; congr 3; push_cast; ring
  have e0' : ∀ s θ : ℝ, trigRoot s θ 0 = s*(1+Real.sqrt 2*Real.cos θ) := by
    intro s θ; simp [trigRoot]
  constructor
  · intro h
    have hn : equalNorms x y z := by unfold equalNorms; linarith
    obtain ⟨s, θ, hs0, hx, hy, hz⟩ := equal_norms_trig_complete x y z hs hn
    exact ⟨s, θ, hs0, by rw [← hx, e0'], by rw [← hy, e1], by rw [← hz, e2]⟩
  · rintro ⟨s, θ, _, hx, hy, hz⟩
    obtain ⟨hd, h0, h1, h2⟩ := trig_is_coherent s θ
    have hn := coherent_samples_equal_norms _ _ _ hd
    rw [h0, h1, h2, e0', e1, e2, ← hx, ← hy, ← hz] at hn
    exact koide_from_equal_norms x y z hn

end External.Mass.CompactCycleKoide
