import Mathlib
import WCT.Registry
import WCT.Pinned.R14Koide
import External.Adoption.KoideEquipartition
import Bridges.KoideTriangle

/-! # Correspondence bridges: Rousselle, arXiv 2608.19277 v3, and the Reyes corpus

Item record: `Correspondence/papers/arXiv.2608.19277.json`.

Reyes items used:
- KO: "Wave Confinement Theory Predicts the Koide Mass Relation" (2025-12-10), formalised as
  `ReleaseProofs.R14`.
- LCF: "Logarithmic Curvature Flow, Filament Localization, and the Geometric Origin of the
  Lepton Mass Spectrum" (2026-03-10), §§8.5–9.4, transcribed in `WCT.Registry`.

External definitions follow eqs. (1), (12), (16) and (19) of the paper. -/

namespace Bridges.Correspondence.KoideFlavon

open WCT.Registry ReleaseProofs.R14

/-- External eq. (1): Koide ratio of a mass triplet. -/
noncomputable def koideQ (m1 m2 m3 : ℝ) : ℝ :=
  (m1 + m2 + m3) / (Real.sqrt m1 + Real.sqrt m2 + Real.sqrt m3) ^ 2

/-- External eq. (12): `λ_k = a₀ + 2a₈ cos(θ_F + 2kπ/3)`, `k = 1, 2, 3`. -/
noncomputable def flavonEigen (a0 a8 θ : ℝ) (k : ℕ) : ℝ :=
  a0 + 2 * a8 * Real.cos (θ + 2 * k * Real.pi / 3)

theorem cos_add_two_pi_div_three (θ : ℝ) :
    Real.cos (θ + 2 * Real.pi / 3) = -(1 / 2) * Real.cos θ - Real.sqrt 3 / 2 * Real.sin θ := by
  have h1 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have h2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [Real.cos_add, h1, h2]; ring

theorem cos_add_four_pi_div_three (θ : ℝ) :
    Real.cos (θ + 4 * Real.pi / 3) = -(1 / 2) * Real.cos θ + Real.sqrt 3 / 2 * Real.sin θ := by
  have h1 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
  have h2 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
  rw [Real.cos_add, h1, h2]; ring

theorem flavonEigen_one (a0 a8 θ : ℝ) :
    flavonEigen a0 a8 θ 1 = a0 + 2 * a8 * (-(1 / 2) * Real.cos θ - Real.sqrt 3 / 2 * Real.sin θ) := by
  unfold flavonEigen
  rw [show θ + 2 * ((1 : ℕ) : ℝ) * Real.pi / 3 = θ + 2 * Real.pi / 3 by push_cast; ring,
    cos_add_two_pi_div_three]

theorem flavonEigen_two (a0 a8 θ : ℝ) :
    flavonEigen a0 a8 θ 2 = a0 + 2 * a8 * (-(1 / 2) * Real.cos θ + Real.sqrt 3 / 2 * Real.sin θ) := by
  unfold flavonEigen
  rw [show θ + 2 * ((2 : ℕ) : ℝ) * Real.pi / 3 = θ + 4 * Real.pi / 3 by push_cast; ring,
    cos_add_four_pi_div_three]

theorem flavonEigen_three (a0 a8 θ : ℝ) :
    flavonEigen a0 a8 θ 3 = a0 + 2 * a8 * Real.cos θ := by
  unfold flavonEigen
  rw [show θ + 2 * ((3 : ℕ) : ℝ) * Real.pi / 3 = θ + 2 * Real.pi by push_cast; ring,
    Real.cos_add_two_pi]

/-- Item I01, EXACT_MATCH with KO eq. (1). For nonnegative masses the external Koide ratio is
`koideFromRoots` of the square-root masses. -/
theorem koideQ_eq_r14 (m1 m2 m3 : ℝ) (h1 : 0 ≤ m1) (h2 : 0 ≤ m2) (h3 : 0 ≤ m3) :
    koideQ m1 m2 m3 = koideFromRoots (Real.sqrt m1) (Real.sqrt m2) (Real.sqrt m3) := by
  unfold koideQ koideFromRoots
  rw [Real.sq_sqrt h1, Real.sq_sqrt h2, Real.sq_sqrt h3]

/-- Item I14, EXACT_MATCH with LCF eq. (60). The external eigenvalue `λ_k` is the LCF sampled
profile with `a = a₀`, `b = 2a₈`, `δ = θ_F`. The index `k = 3` coincides with `j = 0`. -/
theorem flavonEigen_is_sampled_profile (a0 a8 θ : ℝ) :
    flavonEigen a0 a8 θ 1 = sampledProfile a0 (2 * a8) θ 1 ∧
    flavonEigen a0 a8 θ 2 = sampledProfile a0 (2 * a8) θ 2 ∧
    flavonEigen a0 a8 θ 3 = sampledProfile a0 (2 * a8) θ 0 := by
  unfold flavonEigen sampledProfile
  refine ⟨?_, ?_, ?_⟩
  · rw [show θ + 2 * ((1 : ℕ) : ℝ) * Real.pi / 3 = θ + 2 * Real.pi * ((1 : ℕ) : ℝ) / 3 by ring]
    ring
  · rw [show θ + 2 * ((2 : ℕ) : ℝ) * Real.pi / 3 = θ + 2 * Real.pi * ((2 : ℕ) : ℝ) / 3 by ring]
    ring
  · rw [show θ + 2 * ((3 : ℕ) : ℝ) * Real.pi / 3 = θ + 2 * Real.pi by push_cast; ring,
      Real.cos_add_two_pi]
    push_cast
    rw [show θ + 2 * Real.pi * 0 / 3 = θ by ring]
    ring

/-- Polar coordinates in the plane, used for completeness of the parametrisation. -/
theorem polar (P R : ℝ) : ∃ r θ : ℝ, 0 ≤ r ∧ r * Real.cos θ = P ∧ r * Real.sin θ = R := by
  by_cases h : P ^ 2 + R ^ 2 = 0
  · have hP : P = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith [sq_nonneg P, sq_nonneg R])
    have hR : R = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith [sq_nonneg P, sq_nonneg R])
    exact ⟨0, 0, le_rfl, by simp [hP], by simp [hR]⟩
  · have hpos : 0 < P ^ 2 + R ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    set r := Real.sqrt (P ^ 2 + R ^ 2) with hrdef
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    have hr2 : r ^ 2 = P ^ 2 + R ^ 2 := Real.sq_sqrt hpos.le
    set x := P / r with hxdef
    have hsum : x ^ 2 + (R / r) ^ 2 = 1 := by
      rw [hxdef, div_pow, div_pow, ← add_div, ← hr2]
      exact div_self (pow_ne_zero 2 hr.ne')
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg (R / r)]
    have hxl : -1 ≤ x := by nlinarith
    have hxu : x ≤ 1 := by nlinarith
    have h1x : 1 - x ^ 2 = (R / r) ^ 2 := by linarith
    have hsq : Real.sqrt (1 - x ^ 2) = |R| / r := by
      rw [h1x, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hr]
    have hr0 : r ≠ 0 := hr.ne'
    have hrc : r * x = P := by
      rw [hxdef]; first | (field_simp; done) | (field_simp; ring)
    have hra : r * (|R| / r) = |R| := by
      first | (field_simp; done) | (field_simp; ring)
    by_cases hR : 0 ≤ R
    · refine ⟨r, Real.arccos x, hr.le, ?_, ?_⟩
      · rw [Real.cos_arccos hxl hxu, hrc]
      · rw [Real.sin_arccos, hsq, hra, abs_of_nonneg hR]
    · refine ⟨r, -Real.arccos x, hr.le, ?_, ?_⟩
      · rw [Real.cos_neg, Real.cos_arccos hxl hxu, hrc]
      · rw [Real.sin_neg, Real.sin_arccos, hsq, mul_neg, hra, abs_of_neg (not_le.mp hR), neg_neg]

/-- Item I14, the external completeness claim, corrected: every real triple is
`(λ₁, λ₂, λ₃)` for some `a₀`, `a₈ ≥ 0`, `θ_F`. This is the content of LCF eqs. (70)–(77):
decomposition along the democratic axis plus polar coordinates in the orthogonal plane. -/
theorem flavon_parametrization_complete (x1 x2 x3 : ℝ) :
    ∃ a0 a8 θ : ℝ, 0 ≤ a8 ∧ flavonEigen a0 a8 θ 1 = x1 ∧ flavonEigen a0 a8 θ 2 = x2 ∧
      flavonEigen a0 a8 θ 3 = x3 := by
  obtain ⟨r, θ, hr, hc, hs⟩ := polar (x3 - (x1 + x2 + x3) / 3) ((x2 - x1) / Real.sqrt 3)
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hR : Real.sqrt 3 * ((x2 - x1) / Real.sqrt 3) = x2 - x1 := by
    first | (field_simp; done) | (field_simp; ring)
  refine ⟨(x1 + x2 + x3) / 3, r / 2, θ, by linarith, ?_, ?_, ?_⟩
  · rw [flavonEigen_one]
    linear_combination (-1 / 2) * hc + (-(Real.sqrt 3) / 2) * hs + (-1 / 2) * hR
  · rw [flavonEigen_two]
    linear_combination (-1 / 2) * hc + (Real.sqrt 3 / 2) * hs + (1 / 2) * hR
  · rw [flavonEigen_three]
    linear_combination hc

/-- External defect: the paper's eq. (12) claims every triple is parametrised with `a₀ > 0` and
`a₈ > 0`. The degenerate triple `(1, 1, 1)` admits no parametrisation with `a₈ > 0`. -/
theorem strict_a8_fails_degenerate :
    ¬ ∃ a0 a8 θ : ℝ, 0 < a8 ∧ flavonEigen a0 a8 θ 1 = 1 ∧ flavonEigen a0 a8 θ 2 = 1 ∧
      flavonEigen a0 a8 θ 3 = 1 := by
  rintro ⟨a0, a8, θ, ha8, h1, h2, h3⟩
  rw [flavonEigen_one] at h1
  rw [flavonEigen_two] at h2
  rw [flavonEigen_three] at h3
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have e1 : (a8 * Real.sqrt 3) * Real.sin θ = 0 := by linear_combination (h2 - h1) / 2
  have hsin : Real.sin θ = 0 :=
    (mul_eq_zero.mp e1).resolve_left (mul_pos ha8 hs3).ne'
  have e2 : a8 * Real.cos θ = 0 := by
    rw [hsin] at h1
    linear_combination (h3 - h1) / 3
  have hcos : Real.cos θ = 0 := (mul_eq_zero.mp e2).resolve_left ha8.ne'
  have := Real.sin_sq_add_cos_sq θ
  rw [hsin, hcos] at this
  norm_num at this

/-- The eigenvalue sum is `3a₀`. -/
theorem flavonEigen_sum (a0 a8 θ : ℝ) :
    flavonEigen a0 a8 θ 1 + flavonEigen a0 a8 θ 2 + flavonEigen a0 a8 θ 3 = 3 * a0 := by
  rw [flavonEigen_one, flavonEigen_two, flavonEigen_three]; ring

/-- External defect: a triple with negative sum, e.g. `(−1, −1, −1)`, admits no
parametrisation with `a₀ > 0`. -/
theorem positive_a0_fails_negative_sum :
    ¬ ∃ a0 a8 θ : ℝ, 0 < a0 ∧ flavonEigen a0 a8 θ 1 = -1 ∧ flavonEigen a0 a8 θ 2 = -1 ∧
      flavonEigen a0 a8 θ 3 = -1 := by
  rintro ⟨a0, a8, θ, ha0, h1, h2, h3⟩
  have := flavonEigen_sum a0 a8 θ
  rw [h1, h2, h3] at this
  linarith

/-- Item I15, EQUIVALENT_MATCH with LCF eqs. (70)–(72). The normalisation sum
`Σλ_k² = 3a₀² + 6a₈²` is the LCF Pythagorean split `|y|² = a² + b²` along the democratic axis,
with `a = √3 a₀` and `b = √6 a₈`. -/
theorem flavonEigen_norm (a0 a8 θ : ℝ) :
    flavonEigen a0 a8 θ 1 ^ 2 + flavonEigen a0 a8 θ 2 ^ 2 + flavonEigen a0 a8 θ 3 ^ 2 =
      (Real.sqrt 3 * a0) ^ 2 + (Real.sqrt 6 * a8) ^ 2 := by
  rw [flavonEigen_one, flavonEigen_two, flavonEigen_three]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hcs := Real.sin_sq_add_cos_sq θ
  linear_combination (2 * a8 ^ 2 * Real.sin θ ^ 2 - a0 ^ 2) * h3 + 6 * a8 ^ 2 * hcs - a8 ^ 2 * h6

/-- Item I07, PARTIAL_MATCH with LCF eq. (70). For the diagonal VEV the external octet invariant
`I₈ = Σλ² − (Σλ)²/3` is the squared length of the component orthogonal to the democratic
axis, `|y − (y·e₀)e₀|² = Σ(λ_k − S/3)²`. The singlet invariant is `(S/√3)² = a²`. -/
theorem octet_is_orthogonal_component (l1 l2 l3 : ℝ) :
    (l1 ^ 2 + l2 ^ 2 + l3 ^ 2) - (l1 + l2 + l3) ^ 2 / 3 =
      (l1 - (l1 + l2 + l3) / 3) ^ 2 + (l2 - (l1 + l2 + l3) / 3) ^ 2 + (l3 - (l1 + l2 + l3) / 3) ^ 2 := by
  ring

/-- Item I16, EQUIVALENT_MATCH with LCF eqs. (72)–(73) (`a = b`, i.e. `θ = π/4`). The
external eq. (13) sum rule `Σλ² = (2/3)(Σλ)²` holds iff `(√3a₀)² = (√6a₈)²`, the LCF
condition `a² = b²` in LCF coordinates. -/
theorem sum_rule_iff_lcf_a_eq_b (a0 a8 θ : ℝ) :
    (flavonEigen a0 a8 θ 1 ^ 2 + flavonEigen a0 a8 θ 2 ^ 2 + flavonEigen a0 a8 θ 3 ^ 2 =
        2 / 3 * (flavonEigen a0 a8 θ 1 + flavonEigen a0 a8 θ 2 + flavonEigen a0 a8 θ 3) ^ 2) ↔
      (Real.sqrt 3 * a0) ^ 2 = (Real.sqrt 6 * a8) ^ 2 := by
  rw [flavonEigen_norm, flavonEigen_sum]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  simp only [mul_pow, h3, h6]
  constructor <;> intro h <;> linear_combination -h

/-- Item I16, continued: on nonnegative amplitudes the LCF condition `a = b` is the external
`a₀ = √2 a₈`. -/
theorem lcf_a_eq_b_iff_a0_eq (a0 a8 : ℝ) (h0 : 0 ≤ a0) (h8 : 0 ≤ a8) :
    Real.sqrt 3 * a0 = Real.sqrt 6 * a8 ↔ a0 = Real.sqrt 2 * a8 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have p3 : 0 < Real.sqrt 3 := by positivity
  have p6 : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
  have p2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → (u = v ↔ u ^ 2 = v ^ 2) := by
    intro u v hu hv
    constructor
    · intro h; rw [h]
    · intro h
      nlinarith [sq_nonneg (u - v), sq_nonneg (u + v)]
  rw [key (Real.sqrt 3 * a0) (Real.sqrt 6 * a8) (mul_nonneg p3.le h0) (mul_nonneg p6 h8),
    key a0 (Real.sqrt 2 * a8) h0 (mul_nonneg p2 h8)]
  simp only [mul_pow, h3, h6, h2]
  constructor <;> intro h <;> linarith

/-- Item I18, EQUIVALENT_MATCH with LCF eqs. (57)–(59). The external masses
`m_k = C λ_k²` (eq. (16)) are the LCF masses `m_j = μ σ_j` with `σ_j = (a + b cos ϕ_j)²`, under
`μ = C`, `a = a₀`, `b = 2a₈`, `δ = θ_F`. -/
theorem flavon_masses_are_lcf_masses (C a0 a8 θ : ℝ) :
    C * flavonEigen a0 a8 θ 1 ^ 2 = C * sampledProfile a0 (2 * a8) θ 1 ^ 2 ∧
    C * flavonEigen a0 a8 θ 2 ^ 2 = C * sampledProfile a0 (2 * a8) θ 2 ^ 2 ∧
    C * flavonEigen a0 a8 θ 3 ^ 2 = C * sampledProfile a0 (2 * a8) θ 0 ^ 2 := by
  obtain ⟨e1, e2, e3⟩ := flavonEigen_is_sampled_profile a0 a8 θ
  exact ⟨by rw [e1], by rw [e2], by rw [e3]⟩

/-- Item I20, EQUIVALENT_MATCH with KO eq. (29) at `s = 1/2` and LCF Theorem 9.4. For
`C > 0` and nonnegative `λ_k`, the external Koide ratio of `m_k = C λ_k²` equals the KO
ratio `koideFromRoots λ`. So `Q = 2/3` iff the R14 condition holds, iff the sum rule (13). -/
theorem flavon_koide_is_r14 (C l1 l2 l3 : ℝ) (hC : 0 < C) (h1 : 0 ≤ l1) (h2 : 0 ≤ l2)
    (h3 : 0 ≤ l3) (hS : l1 + l2 + l3 ≠ 0) :
    koideQ (C * l1 ^ 2) (C * l2 ^ 2) (C * l3 ^ 2) = koideFromRoots l1 l2 l3 := by
  unfold koideQ koideFromRoots
  have hs : ∀ l : ℝ, 0 ≤ l → Real.sqrt (C * l ^ 2) = Real.sqrt C * l := by
    intro l hl
    rw [Real.sqrt_mul hC.le, Real.sqrt_sq hl]
  rw [hs l1 h1, hs l2 h2, hs l3 h3]
  have hc : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC.le
  have hc0 : Real.sqrt C ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
  rw [show Real.sqrt C * l1 + Real.sqrt C * l2 + Real.sqrt C * l3 =
      Real.sqrt C * (l1 + l2 + l3) by ring, mul_pow, hc]
  have hC0 : C ≠ 0 := hC.ne'
  have hS2 : (l1 + l2 + l3) ^ 2 ≠ 0 := pow_ne_zero 2 hS
  first | (field_simp; done) | (field_simp; ring)

/-- Item I22, EXACT_MATCH with LCF eqs. (78)/(83). With the external amplitudes fixed by
`a₀ = √2 a₈` and `3a₀² + 6a₈² = 1`, eq. (16) becomes eq. (19):
`m_k = (C/6)(1 + √2 cos(θ_F + 2kπ/3))²`. This is the LCF family `μ(1 + √2 cos(δ + 2πj/3))²`
with `μ = C/6` and `δ = θ_F`. -/
theorem flavon_spectrum_is_koide_circle (C a0 a8 θ : ℝ) (heq : a0 = Real.sqrt 2 * a8)
    (hnorm : 3 * a0 ^ 2 + 6 * a8 ^ 2 = 1) :
    C * flavonEigen a0 a8 θ 1 ^ 2 = koideCircleMass (C / 6) θ 1 ∧
    C * flavonEigen a0 a8 θ 2 ^ 2 = koideCircleMass (C / 6) θ 2 ∧
    C * flavonEigen a0 a8 θ 3 ^ 2 = koideCircleMass (C / 6) θ 0 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha0sq : a0 ^ 2 = 1 / 6 := by
    have : a8 ^ 2 = a0 ^ 2 / 2 := by rw [heq, mul_pow, h2]; ring
    rw [this] at hnorm; linarith
  -- `2a₈ = √2 a₀`
  have h2a8 : 2 * a8 = Real.sqrt 2 * a0 := by rw [heq, ← mul_assoc, ← sq, h2]
  obtain ⟨e1, e2, e3⟩ := flavonEigen_is_sampled_profile a0 a8 θ
  unfold koideCircleMass
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; unfold sampledProfile; rw [h2a8]
    linear_combination (C * (1 + Real.sqrt 2 * Real.cos (θ + 2 * Real.pi * ((1 : ℕ) : ℝ) / 3)) ^ 2) * ha0sq
  · rw [e2]; unfold sampledProfile; rw [h2a8]
    linear_combination (C * (1 + Real.sqrt 2 * Real.cos (θ + 2 * Real.pi * ((2 : ℕ) : ℝ) / 3)) ^ 2) * ha0sq
  · rw [e3]; unfold sampledProfile; rw [h2a8]
    linear_combination (C * (1 + Real.sqrt 2 * Real.cos (θ + 2 * Real.pi * ((0 : ℕ) : ℝ) / 3)) ^ 2) * ha0sq

end Bridges.Correspondence.KoideFlavon
