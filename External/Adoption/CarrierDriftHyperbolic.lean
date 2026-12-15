import Mathlib

/-! # E. E. Narimanov, D. Shapiro, "Carrier drift modulation and hyperbolic
time crystals", npj Metamaterials (2026), doi 10.1038/s44455-026-00043-8;
arXiv 2601.00547 v1 (2 Jan 2026)

Identity (reconciled 2026-12-15): permanent identifier `10.1038/s44455-026-00043-8`;
inventory internal id 16; displayed physics ledger rank 15. The fifth pass filed this paper
as requested case #16; that was an identity error (requested #16 is a different paper; see
`Papers/IdentityReconciliation.md`). The mathematics below is valid for this paper; no
adoption conclusion is drawn in this module.

Source equations (full v1 text read): eq. (45)
`ε_{∥,⊥} = ε_∞ (1 − (ω_p² − Ω²_{∥,⊥}) / ω²)`; eq. (46) hyperbolic band
`√(ω_p² − Ω∥²) < ω < √(ω_p² − Ω⊥²)`; eqs. (83), (84), (97): `Ω∥²/Ω⊥² = 3` in the drift limit.

Results:
* `eps_pos_iff`: for `ε_∞ > 0`, `ω ≠ 0`, eq. (45) is positive iff `ω² > ω_p² − Ω²`.
* `hyperbolic_iff`: `ε∥ > 0 > ε⊥` iff `ω_p² − Ω∥² < ω² < ω_p² − Ω⊥²`, i.e. eq. (46) (squared).
* `band_nonempty_iff`: the band is nonempty iff `Ω⊥² < Ω∥²`; with the drift ratio 3
  (`band_nonempty_ratio_three`) it is nonempty whenever `Ω⊥ ≠ 0`.
* No WCT functional enters; the mechanism is anisotropic Drude response under
  nonparabolic carrier drift.
-/

namespace External.Adoption.CarrierDriftHyperbolic

/-- Eq. (45). -/
noncomputable def eps (epsInf ωp Ω ω : ℝ) : ℝ := epsInf * (1 - (ωp ^ 2 - Ω ^ 2) / ω ^ 2)

theorem eps_pos_iff (epsInf ωp Ω ω : ℝ) (he : 0 < epsInf) (hω : ω ≠ 0) :
    0 < eps epsInf ωp Ω ω ↔ ωp ^ 2 - Ω ^ 2 < ω ^ 2 := by
  have hw : 0 < ω ^ 2 := by positivity
  unfold eps
  rw [mul_pos_iff_of_pos_left he, sub_pos, div_lt_one hw]

theorem eps_neg_iff (epsInf ωp Ω ω : ℝ) (he : 0 < epsInf) (hω : ω ≠ 0) :
    eps epsInf ωp Ω ω < 0 ↔ ω ^ 2 < ωp ^ 2 - Ω ^ 2 := by
  have hw : 0 < ω ^ 2 := by positivity
  unfold eps
  constructor
  · intro h
    have h1 : 1 - (ωp ^ 2 - Ω ^ 2) / ω ^ 2 < 0 := by
      by_contra hc; push_neg at hc; nlinarith [mul_nonneg he.le hc]
    rw [sub_neg, one_lt_div hw] at h1; exact h1
  · intro h
    have h1 : 1 - (ωp ^ 2 - Ω ^ 2) / ω ^ 2 < 0 := by
      rw [sub_neg, one_lt_div hw]; exact h
    exact mul_neg_of_pos_of_neg he h1

/-- Eq. (46), squared form: hyperbolic response `ε∥ > 0 > ε⊥`. -/
theorem hyperbolic_iff (epsInf ωp Ωpar Ωperp ω : ℝ) (he : 0 < epsInf) (hω : ω ≠ 0) :
    (0 < eps epsInf ωp Ωpar ω ∧ eps epsInf ωp Ωperp ω < 0) ↔
      (ωp ^ 2 - Ωpar ^ 2 < ω ^ 2 ∧ ω ^ 2 < ωp ^ 2 - Ωperp ^ 2) := by
  rw [eps_pos_iff _ _ _ _ he hω, eps_neg_iff _ _ _ _ he hω]

theorem band_nonempty_iff (ωp Ωpar Ωperp : ℝ) :
    (∃ w : ℝ, ωp ^ 2 - Ωpar ^ 2 < w ∧ w < ωp ^ 2 - Ωperp ^ 2) ↔ Ωperp ^ 2 < Ωpar ^ 2 := by
  constructor
  · rintro ⟨w, h1, h2⟩; linarith
  · intro h
    exact ⟨ωp ^ 2 - (Ωpar ^ 2 + Ωperp ^ 2) / 2, by linarith, by linarith⟩

theorem band_nonempty_ratio_three (ωp Ωpar Ωperp : ℝ) (hr : Ωpar ^ 2 = 3 * Ωperp ^ 2)
    (h0 : Ωperp ≠ 0) :
    ∃ w : ℝ, ωp ^ 2 - Ωpar ^ 2 < w ∧ w < ωp ^ 2 - Ωperp ^ 2 := by
  rw [band_nonempty_iff]
  have : 0 < Ωperp ^ 2 := by positivity
  linarith

end External.Adoption.CarrierDriftHyperbolic
