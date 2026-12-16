import Mathlib
import WCT.Pinned.RCADriftDetectors
import External.Authentication.RawCurveFingerprintsSource

/-! # Mahalanobis authentication (WCT-01) vs Wavelock RCA noise bands

The two sides are:

* **External, WCT-01 (arXiv 2606.11644).** A device is accepted or flagged by thresholding its
  Mahalanobis distance from the enrolled mean, `R² = (x − μ)ᵀ Σ⁻¹ (x − μ)`. With `Σ⁻¹ = LᵀL`
  (Appendix B.1 whitening, `RawCurveFingerprintsSource.whitening`), `R` is a Euclidean distance
  after the map `x ↦ Lx` (`whitened_dist_sq`).
* **Reyes, Wavelock RCA (file bc14529, 2026-11-21; pinned).** For the anchored `l1` latch,
  `no_false_negative_outside_band` and `no_false_positive_outside_band` show that a measurement
  within `ε` of the true state gives the correct decision whenever the true deviation is outside
  `[θ − ε, θ + ε)`. Counterexamples 11 and 12 show that both errors occur inside the band.

What is proved:

1. `band_no_false_negative` and `band_no_false_positive`: the two Wavelock band theorems hold in
   every pseudometric space, by the triangle inequality alone.
2. `wavelock_band_is_instance`: the pinned Wavelock statements are the `l1` case, restated.
3. `mahalanobis_band`: transferred to WCT-01. If the measurement noise has whitened size at most
   `ε`, the Mahalanobis decision on the measurement agrees with the decision on the true
   features outside the band.
4. `band_errors_real`: both in-band errors occur on `ℝ`, using the Wavelock numbers (4, 5, 1).

Classification: STRUCTURAL. Both sides threshold a distance from a committed baseline, and the
noise-band guarantee is the triangle inequality. It is recorded as a supporting bridge between
elementary facts. It is not a substantive match: WCT-01 states no band theorem, and Wavelock
does not use a covariance. -/

namespace Bridges.Correspondence.AuthenticationBand

open Matrix

theorem band_no_false_negative {X : Type*} [PseudoMetricSpace X] (m t b : X) {ε θ : ℝ}
    (hε : dist m t ≤ ε) (htrue : θ + ε ≤ dist t b) : θ ≤ dist m b := by
  have := dist_triangle t m b
  rw [dist_comm t m] at this
  linarith

theorem band_no_false_positive {X : Type*} [PseudoMetricSpace X] (m t b : X) {ε θ : ℝ}
    (hε : dist m t ≤ ε) (htrue : dist t b + ε < θ) : dist m b < θ := by
  have := dist_triangle m t b
  linarith

/-- The pinned Wavelock band theorems (the `l1` case). -/
theorem wavelock_band_is_instance {m t b : List ℤ} (hm : m.length = t.length)
    (ht : t.length = b.length) {ε θ : ℕ} (hε : WaveLockProofs.RCA.l1 m t ≤ ε) :
    (θ + ε ≤ WaveLockProofs.RCA.l1 t b → θ ≤ WaveLockProofs.RCA.l1 m b) ∧
      (WaveLockProofs.RCA.l1 t b + ε < θ → WaveLockProofs.RCA.l1 m b < θ) :=
  ⟨fun h => WaveLockProofs.RCA.no_false_negative_outside_band hm ht hε h,
   fun h => WaveLockProofs.RCA.no_false_positive_outside_band hm ht hε h⟩

/-- Whitened features as a point of Euclidean space. -/
noncomputable def whiten {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (L *ᵥ x)

/-- With `Σ⁻¹ = LᵀL`, the squared Euclidean distance of whitened features is the
Mahalanobis quadratic form. -/
theorem whitened_dist_sq {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (x μ : Fin d → ℝ) :
    dist (whiten L x) (whiten L μ) ^ 2 = (x - μ) ⬝ᵥ ((Lᵀ * L) *ᵥ (x - μ)) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    External.Authentication.RawCurveFingerprintsSource.whitening, mulVec_sub]
  simp [whiten, dotProduct, Real.dist_eq, sq_abs, sq]

/-- Transfer to WCT-01: noise of whitened size `≤ ε` cannot flip the Mahalanobis threshold
decision outside the band. -/
theorem mahalanobis_band {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ) (m t μ : Fin d → ℝ) {ε θ : ℝ}
    (hε : dist (whiten L m) (whiten L t) ≤ ε) :
    (θ + ε ≤ dist (whiten L t) (whiten L μ) → θ ≤ dist (whiten L m) (whiten L μ)) ∧
      (dist (whiten L t) (whiten L μ) + ε < θ → dist (whiten L m) (whiten L μ) < θ) :=
  ⟨band_no_false_negative _ _ _ hε, band_no_false_positive _ _ _ hε⟩

/-- Both in-band errors occur on `ℝ` with threshold 5 and noise 1: true 4 measured 5 (false
alarm), true 5 measured 4 (missed). -/
theorem band_errors_real :
    (dist (4 : ℝ) 0 < 5 ∧ dist (5 : ℝ) 4 ≤ 1 ∧ 5 ≤ dist (5 : ℝ) 0) ∧
      (5 ≤ dist (5 : ℝ) 0 ∧ dist (4 : ℝ) 5 ≤ 1 ∧ dist (4 : ℝ) 0 < 5) := by
  simp only [Real.dist_eq]
  norm_num [abs_of_pos]

end Bridges.Correspondence.AuthenticationBand
