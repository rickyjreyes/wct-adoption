import Mathlib

/-! # R. Willcox, F. R. N. Schneider, E. Laplace, Ph. Podsiadlowski, K. Maltsev,
I. Mandel et al., "New gravitational-wave data support a bimodal black-hole mass
distribution", arXiv 2508.20787 v1 (28 Aug 2025)

Identity (reconciled 2026-12-15): permanent identifier `10.48550/arXiv.2508.20787`;
inventory internal id 37; not shown in the ledger (label ALTERNATIVE EXPLANATION). The fifth
pass filed this paper as requested case #37; that was an identity error (requested #37 is a
different paper; see `Papers/IdentityReconciliation.md`). The mathematics below is valid for
this paper; no adoption conclusion is drawn in this module.

Source equation (full v1 text read): chirp mass `𝓜 = M₁^{3/5} M₂^{3/5} (M₁ + M₂)^{−1/5}`;
empirical result: a peak near `10 M⊙` compared with COMPAS population synthesis.

Results:
* `chirp_pow_five`: `𝓜⁵ = (M₁M₂)³/(M₁ + M₂)` (Peters–Mathews / Cutler–Flanagan definition,
  pre-WCT).
* `equal_mass_chirp_pow_five`: `𝓜(m, m)⁵ = m⁵/2`; `ten_solar_equal_mass`: the equal-mass
  `10 M⊙` binary has `8.70 < 𝓜 < 8.71`.
* `mixed_between`: for `0 < a < b`, `𝓜(a,a) < 𝓜(a,b) < 𝓜(b,b)` (fifth powers).
* The paper predates WCT-SPEC-001 (16 Sep 2025) and the Reyes GWTC log-periodicity paper;
  the result is empirical and its only formula is the standard chirp mass.
-/

namespace External.Adoption.ChirpMass

open Real

noncomputable def chirp (a b : ℝ) : ℝ := (a * b) ^ ((3 : ℝ) / 5) * (a + b) ^ (-(1 : ℝ) / 5)

theorem chirp_pow_five (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    chirp a b ^ 5 = (a * b) ^ 3 / (a + b) := by
  unfold chirp
  have hp : 0 ≤ a * b := by positivity
  have hs : 0 ≤ a + b := by positivity
  have h1 : ((a * b) ^ ((3 : ℝ) / 5)) ^ 5 = (a * b) ^ 3 := by
    rw [← rpow_natCast, ← rpow_mul hp,
      show (3 : ℝ) / 5 * ((5 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have h2 : ((a + b) ^ (-(1 : ℝ) / 5)) ^ 5 = (a + b)⁻¹ := by
    rw [← rpow_natCast, ← rpow_mul hs,
      show -(1 : ℝ) / 5 * ((5 : ℕ) : ℝ) = -1 by norm_num, rpow_neg_one]
  rw [mul_pow ((a * b) ^ ((3 : ℝ) / 5)) ((a + b) ^ (-(1 : ℝ) / 5)) 5, h1, h2, div_eq_mul_inv]

noncomputable def chirp5 (a b : ℝ) : ℝ := (a * b) ^ 3 / (a + b)

theorem equal_mass_chirp_pow_five (m : ℝ) : chirp5 m m = m ^ 5 / 2 := by
  unfold chirp5
  by_cases hm : m = 0
  · subst hm; simp
  · have : m + m ≠ 0 := by
      intro h; apply hm; linarith
    first | (field_simp; done) | (field_simp; ring)

theorem ten_solar_equal_mass :
    (8.70 : ℝ) ^ 5 < chirp5 10 10 ∧ chirp5 10 10 < (8.71 : ℝ) ^ 5 := by
  unfold chirp5; norm_num

theorem mixed_between (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    chirp5 a a < chirp5 a b ∧ chirp5 a b < chirp5 b b := by
  have hb : 0 < b := ha.trans hab
  have hd : 0 < b - a := sub_pos.2 hab
  unfold chirp5
  constructor
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : 0 < a ^ 4 * (b - a) * (2 * b ^ 2 + 2 * a * b + a ^ 2) :=
      mul_pos (mul_pos (pow_pos ha 4) hd) (by positivity)
    nlinarith [this]
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : 0 < b ^ 4 * (b - a) * (b ^ 2 + 2 * a * b + 2 * a ^ 2) :=
      mul_pos (mul_pos (pow_pos hb 4) hd) (by positivity)
    nlinarith [this]

end External.Adoption.ChirpMass
