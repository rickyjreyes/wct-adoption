import Mathlib

/-! Verbatim excerpts (definitions, statements and proofs unchanged) of wct-lean at commit
a1e3ab515589332b5a1fb62a77f0faddef5f4378:

* [WCTLean/Models/BandPass.lean](https://github.com/rickyjreyes/wct-lean/blob/a1e3ab515589332b5a1fb62a77f0faddef5f4378/WCTLean/Models/BandPass.lean):
  E12 `quarticGrowthSymbol`, its completed square, `selectedWavenumberSq`. The file entered the
  repository in 1294d1f (2026-06-29).
* [WCTLean/Models/FormalUpgrades.lean](https://github.com/rickyjreyes/wct-lean/blob/a1e3ab515589332b5a1fb62a77f0faddef5f4378/WCTLean/Models/FormalUpgrades.lean):
  `finiteBandGrowth` and its maximum theorems, `helixCurvature`, `helixTorsion`,
  `helixCurvatureSq_add_torsionSq`. The file entered in 863d850 (2026-09-11).
* [WCTLean/Models/D4Binding.lean](https://github.com/rickyjreyes/wct-lean/blob/a1e3ab515589332b5a1fb62a77f0faddef5f4378/WCTLean/Models/D4Binding.lean):
  `dilationEnergy`, `dilation_polynomial`, `dilation_gap`, `dilation_lower_bound`,
  `dilation_unique_positive` (namespace `WCTLean.D4`). The file entered in b97c54e (2026-10-24).
* [WCTLean/Koide.lean](https://github.com/rickyjreyes/wct-lean/blob/a1e3ab515589332b5a1fb62a77f0faddef5f4378/WCTLean/Koide.lean):
  `koide` (file 6657132, 2026-05-25), and
  [WCTLean/Models/KoideDerivation.lean](https://github.com/rickyjreyes/wct-lean/blob/a1e3ab515589332b5a1fb62a77f0faddef5f4378/WCTLean/Models/KoideDerivation.lean):
  `curvatureHarmonicSq`, `spinKoide`, `spinKoide_identity`, `spinKoide_half`, `geometricKoide`,
  `geometricKoide_of_curvature_harmonic` (file 82b8d90, 2026-06-27).
* [WCTLean/DerivedAudit.lean](https://github.com/rickyjreyes/wct-lean/blob/a1e3ab515589332b5a1fb62a77f0faddef5f4378/WCTLean/DerivedAudit.lean):
  E58 `bandGreenDenominator`, `bandGreenKernel`, `bandGreenDenominator_pos`. The file entered in
  d4d9e75 (2026-06-27).

One proof is adjusted for the Lean/Mathlib version used here (v4.19; the source uses v4.23):
`helixCurvatureSq_add_torsionSq` needs a closing `ring` after `field_simp [hden]`. Its statement
is unchanged. Every other definition, statement and proof is verbatim.

The dates are those of the files, not of the individual declarations. They are used here only as
upper bounds. -/
namespace WCTLean

def quarticGrowthSymbol (r a b k : ℝ) : ℝ :=
  r + a * k ^ 2 - b * k ^ 4

/-- E12/E64 completed square. -/
theorem quarticGrowthSymbol_completedSquare
    (r a b k : ℝ) (hb : b ≠ 0) :
    quarticGrowthSymbol r a b k =
      (r + a ^ 2 / (4 * b)) - b * (k ^ 2 - a / (2 * b)) ^ 2 := by
  unfold quarticGrowthSymbol
  field_simp [hb]
  ring

noncomputable def selectedWavenumberSq (a b : ℝ) : ℝ :=
  a / (2 * b)

def finiteBandGrowth (R q k : ℝ) : ℝ :=
  R * k ^ 2 - q * k ^ 4

theorem finiteBandGrowth_completedSquare
    (R q k : ℝ) (hq : q ≠ 0) :
    finiteBandGrowth R q k =
      R ^ 2 / (4 * q) - q * (k ^ 2 - R / (2 * q)) ^ 2 := by
  unfold finiteBandGrowth
  field_simp [hq]
  ring

theorem finiteBandGrowth_le_max
    (R q k : ℝ) (hq : 0 < q) :
    finiteBandGrowth R q k ≤ R ^ 2 / (4 * q) := by
  rw [finiteBandGrowth_completedSquare R q k (ne_of_gt hq)]
  have hnonneg :
      0 ≤ q * (k ^ 2 - R / (2 * q)) ^ 2 :=
    mul_nonneg (le_of_lt hq) (sq_nonneg _)
  linarith

theorem finiteBandGrowth_eq_max_iff
    (R q k : ℝ) (hq : 0 < q) :
    finiteBandGrowth R q k = R ^ 2 / (4 * q) ↔
      k ^ 2 = R / (2 * q) := by
  rw [finiteBandGrowth_completedSquare R q k (ne_of_gt hq)]
  constructor
  · intro h
    have hzero : q * (k ^ 2 - R / (2 * q)) ^ 2 = 0 := by
      linarith
    have hsquare : (k ^ 2 - R / (2 * q)) ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hq)
    nlinarith
  · intro hk
    rw [hk]
    ring

noncomputable def helixCurvature (R p : ℝ) : ℝ :=
  R / (R ^ 2 + p ^ 2)

noncomputable def helixTorsion (R p : ℝ) : ℝ :=
  p / (R ^ 2 + p ^ 2)

theorem helixCurvatureSq_add_torsionSq
    (R p : ℝ) (hden : R ^ 2 + p ^ 2 ≠ 0) :
    helixCurvature R p ^ 2 + helixTorsion R p ^ 2 =
      1 / (R ^ 2 + p ^ 2) := by
  unfold helixCurvature helixTorsion
  field_simp [hden]
  ring

def bandGreenDenominator (r a k kStar : ℝ) : ℝ :=
  r + a * (k ^ 2 - kStar ^ 2) ^ 2

noncomputable def bandGreenKernel (r a k kStar : ℝ) : ℝ :=
  1 / bandGreenDenominator r a k kStar

theorem bandGreenDenominator_pos
    (r a k kStar : ℝ) (hr : 0 < r) (ha : 0 ≤ a) :
    0 < bandGreenDenominator r a k kStar := by
  unfold bandGreenDenominator
  exact add_pos_of_pos_of_nonneg hr (mul_nonneg ha (sq_nonneg _))

/-- The Koide expression
    `K(me, mμ, mτ) = (me + mμ + mτ) / (√me + √mμ + √mτ)²`. -/
noncomputable def koide (me mmu mtau : ℝ) : ℝ :=
  (me + mmu + mtau) / (Real.sqrt me + Real.sqrt mmu + Real.sqrt mtau) ^ 2

noncomputable def curvatureHarmonicSq (spin : ℝ) : ℝ := 2 * spin / (2 * spin + 1)

noncomputable def spinKoide (spin : ℝ) : ℝ := (2 * spin + 1) / (6 * spin)

theorem spinKoide_identity (spin : ℝ) (hs : spin ≠ 0) :
    3 * spinKoide spin - 1 = 1 / (2 * spin) := by
  unfold spinKoide
  field_simp [hs]
  ring

theorem spinKoide_half : spinKoide (1 / 2 : ℝ) = 2 / 3 := by
  norm_num [spinKoide]

noncomputable def geometricKoide (cosThetaSq : ℝ) : ℝ := 1 / (3 * cosThetaSq)

theorem geometricKoide_of_curvature_harmonic
    (spin : ℝ) (hs : spin ≠ 0) (hden : 2 * spin + 1 ≠ 0) :
    geometricKoide (curvatureHarmonicSq spin) = spinKoide spin := by
  unfold geometricKoide curvatureHarmonicSq spinKoide
  field_simp [hs, hden]
  ring

namespace D4

def dilationEnergy (P B C lam : ℝ) : ℝ := P*lam^4-B*lam^2+C

theorem dilation_polynomial (D K Q S M k β γ lam : ℝ) :
    lam^4*D-2*k^2*lam^2*K+k^4*M-β/2*lam^2*Q+γ/3*lam^4*S =
    dilationEnergy (D+γ*S/3) (2*k^2*K+β*Q/2) (k^4*M) lam := by
  unfold dilationEnergy
  ring

theorem dilation_gap (P B C lam : ℝ) (hP : P ≠ 0) :
    dilationEnergy P B C lam-(C-B^2/(4*P)) = P*(lam^2-B/(2*P))^2 := by
  unfold dilationEnergy
  field_simp [hP]
  ring

theorem dilation_lower_bound (P B C lam : ℝ) (hP : 0 < P) :
    C-B^2/(4*P) ≤ dilationEnergy P B C lam := by
  have h := mul_nonneg hP.le (sq_nonneg (lam^2-B/(2*P)))
  rw [← dilation_gap P B C lam hP.ne'] at h
  linarith

theorem dilation_unique_positive (P B C lam : ℝ) (hP : 0 < P) (hB : 0 < B)
    (hlam : 0 < lam) :
    dilationEnergy P B C lam = C-B^2/(4*P) ↔ lam = Real.sqrt (B/(2*P)) := by
  have hz : 0 < B/(2*P) := div_pos hB (by positivity)
  have hs := Real.sq_sqrt hz.le
  have hsp := Real.sqrt_pos.2 hz
  constructor
  · intro he
    have hg := dilation_gap P B C lam hP.ne'
    rw [he, sub_self] at hg
    have hzero : (lam^2-B/(2*P))^2 = 0 := (mul_eq_zero.mp hg.symm).resolve_left hP.ne'
    have heq := sq_eq_zero_iff.mp hzero
    nlinarith
  · intro he
    subst lam
    have hg := dilation_gap P B C (Real.sqrt (B/(2*P))) hP.ne'
    rw [hs] at hg
    nlinarith

end D4

end WCTLean

/-! Verbatim excerpt of math/lean/MathProofs/PhaseLockingContinuous.lean at
b59519cbaa8936bee3f3184973503e2cf151aff9 (file entered a82926d, 2026-10-26): F07 covariant gradient. -/
namespace ReyesMath

/-- The covariant phase gradient `q = χ' − mΩ`, with `χ'` the actual a.e. derivative. -/
noncomputable def covariantGradient (Ω : ℝ → ℝ) (m : ℤ) (χ : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv χ s - m * Ω s

end ReyesMath
