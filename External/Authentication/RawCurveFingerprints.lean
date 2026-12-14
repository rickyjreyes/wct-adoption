import Mathlib

/-! WCT-01: Raw-Curve Quantum Fingerprints: A Mahalanobis Authentication Framework with Drift Early Warning and Adversarial Detection
Source: https://doi.org/10.48550/arXiv.2606.11644
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-01.md for the exact research obligation.
Fourth pass (source-verified, arXiv 2606.11644v1): these are reduced statistics (scalar and full-covariance Mahalanobis). The source's own formulas (whitening, confidence score, App. C-A expectation, App. C-B monotonicity and device numbers) are in `RawCurveFingerprintsSource`.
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


/-! ## Full-covariance squared Mahalanobis distance

`d²(x; μ, C) = (x-μ)ᵀ C⁻¹ (x-μ)`. Proved: affine equivariance under any
invertible change of measurement coordinates (`y = A x + c`, `C ↦ A C Aᵀ`),
positivity and identifiability for positive-definite `C`, and reduction to the
diagonal score. These are the exact algebraic facts underlying a Mahalanobis
authentication score; the chi-square law of `d²` under a Gaussian model and
the paper's thresholds/datasets are not formalised. -/

open Matrix

variable {n : ℕ}

noncomputable def mahalanobisSq (C : Matrix (Fin n) (Fin n) ℝ) (μ x : Fin n → ℝ) : ℝ :=
  (x - μ) ⬝ᵥ (C⁻¹ *ᵥ (x - μ))

/-- Affine equivariance: the score is unchanged by any invertible affine
recalibration of the raw curve features. -/
theorem mahalanobis_affine_invariant (A C : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsUnit A.det) (c μ x : Fin n → ℝ) :
    mahalanobisSq (A * C * Aᵀ) (A *ᵥ μ + c) (A *ᵥ x + c) = mahalanobisSq C μ x := by
  unfold mahalanobisSq
  have hd : A *ᵥ x + c - (A *ᵥ μ + c) = A *ᵥ (x - μ) := by
    rw [mulVec_sub]; abel
  have hAt : IsUnit Aᵀ.det := by rw [det_transpose]; exact hA
  rw [hd]
  have hinv : (A * C * Aᵀ)⁻¹ = Aᵀ⁻¹ * (C⁻¹ * A⁻¹) := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  have hstep : (Aᵀ⁻¹ * (C⁻¹ * A⁻¹)) *ᵥ (A *ᵥ (x - μ)) = Aᵀ⁻¹ *ᵥ (C⁻¹ *ᵥ (x - μ)) := by
    rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hA,
      Matrix.mul_one, ← mulVec_mulVec]
  rw [hinv, hstep]
  calc (A *ᵥ (x - μ)) ⬝ᵥ (Aᵀ⁻¹ *ᵥ (C⁻¹ *ᵥ (x - μ)))
      = (((x - μ) ᵥ* Aᵀ) ᵥ* Aᵀ⁻¹) ⬝ᵥ (C⁻¹ *ᵥ (x - μ)) := by
        rw [dotProduct_mulVec, vecMul_transpose]
    _ = (x - μ) ⬝ᵥ (C⁻¹ *ᵥ (x - μ)) := by
        rw [vecMul_vecMul, mul_nonsing_inv _ hAt, vecMul_one]

theorem mahalanobis_translation_invariant (C : Matrix (Fin n) (Fin n) ℝ) (c μ x : Fin n → ℝ) :
    mahalanobisSq C (μ + c) (x + c) = mahalanobisSq C μ x := by
  unfold mahalanobisSq
  rw [show x + c - (μ + c) = x - μ by abel]

/-- Positivity and identifiability for a positive-definite covariance. -/
theorem mahalanobis_pos (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) (μ x : Fin n → ℝ)
    (hx : x ≠ μ) : 0 < mahalanobisSq C μ x := by
  have hinv := hC.inv
  have hne : x - μ ≠ 0 := sub_ne_zero.mpr hx
  have := hinv.2 (x - μ) hne
  simpa [mahalanobisSq, star_trivial] using this

theorem mahalanobis_self (C : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) :
    mahalanobisSq C μ μ = 0 := by
  simp [mahalanobisSq]

theorem mahalanobis_eq_zero_iff (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef)
    (μ x : Fin n → ℝ) : mahalanobisSq C μ x = 0 ↔ x = μ := by
  constructor
  · intro h
    by_contra hx
    exact (mahalanobis_pos C hC μ x hx).ne' h
  · intro h; rw [h]; exact mahalanobis_self C μ

/-- The diagonal score is the special case `C = diag (1/p)`. -/
theorem mahalanobis_diagonal (p μ x : Fin n → ℝ) (hp : ∀ i, p i ≠ 0) :
    mahalanobisSq (diagonal (fun i => 1 / p i)) μ x = diagonalDistance x μ p := by
  have hinv : (diagonal (fun i => 1 / p i))⁻¹ = diagonal p := by
    apply Matrix.inv_eq_left_inv
    have hfun : (fun i => p i * (1 / p i)) = fun _ => (1:ℝ) := by
      funext i; field_simp [hp i]
    rw [diagonal_mul_diagonal, hfun, diagonal_one]
  unfold mahalanobisSq diagonalDistance
  rw [hinv]
  simp only [dotProduct, mulVec_diagonal, Pi.sub_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

end External.Authentication.RawCurveFingerprints
