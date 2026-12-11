import Mathlib

/-! WCT-01: Raw-Curve Quantum Fingerprints: A Mahalanobis Authentication Framework with Drift Early Warning and Adversarial Detection
Source: https://doi.org/10.48550/arXiv.2606.11644
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-01.md for the exact research obligation.
-/

namespace External.Authentication.RawCurveFingerprints

noncomputable def scalarScore (x μ precision : ℝ) : ℝ := precision * (x - μ)^2

theorem scalarScore_nonneg (x μ p : ℝ) (hp : 0 ≤ p) : 0 ≤ scalarScore x μ p := by
  unfold scalarScore
  exact mul_nonneg hp (sq_nonneg _)

open BigOperators

/-- Diagonal precision-matrix specialization of squared Mahalanobis distance. -/
noncomputable def diagonalDistance {n : ℕ} (x μ p : Fin n → ℝ) : ℝ :=
  ∑ i, p i * (x i - μ i)^2

theorem diagonal_nonnegative {n : ℕ} (x μ p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) : 0 ≤ diagonalDistance x μ p := by
  unfold diagonalDistance
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (sq_nonneg _))

theorem scalar_translation_invariant (x μ p c : ℝ) :
    scalarScore (x+c) (μ+c) p = scalarScore x μ p := by
  unfold scalarScore
  ring

/-- Squared-distance ratio with affine noise variance, as in the
paper's trace-of-inverse-covariance sensitivity analysis. This is the
algebra of the approximation, not an identity for expected square roots. -/
noncomputable def varianceRatio (a b c d t : ℝ) : ℝ := (a+b*t)/(c+d*t)

theorem variance_ratio_increases (a b c d t u : ℝ)
    (ht : 0 < c+d*t) (hu : 0 < c+d*u)
    (hdet : 0 < b*c-a*d) (htu : t < u) :
    varianceRatio a b c d t < varianceRatio a b c d u := by
  unfold varianceRatio
  apply (div_lt_div_iff₀ ht hu).2
  have hp := mul_pos hdet (sub_pos.mpr htu)
  nlinarith only [hp]

end External.Authentication.RawCurveFingerprints
