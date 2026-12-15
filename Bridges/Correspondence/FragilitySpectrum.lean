import Mathlib

/-! # External transcription checks: Liu, Han, arXiv 2609.11149 v1, "A Fragility Spectrum for
Recursive Language-Model Training" (inventory: RCA rank 18)

Item record: `Correspondence/papers/arXiv.2609.11149.json`. The paper is empirical; this file
formalises its one metric (u4, Appendix D) and checks the arithmetic of the summary claims
against the printed tables (§4.1, Appendix A.1, Appendix E). No Reyes object is involved: no
item of this paper is matched. -/

namespace Bridges.Correspondence.FragilitySpectrum

/-- Appendix D: u4 is the fraction of distinct 4-grams among all 4-grams of the slice. -/
def uniqueFraction {α : Type*} [DecidableEq α] (grams : List α) : ℚ :=
  (grams.dedup.length : ℚ) / grams.length

/-- u4 lies in `[0, 1]`. -/
theorem uniqueFraction_le_one {α : Type*} [DecidableEq α] (grams : List α) :
    uniqueFraction grams ≤ 1 := by
  unfold uniqueFraction
  rcases Nat.eq_zero_or_pos grams.length with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (List.dedup_sublist grams).length_le

/-- u4 = 1 exactly when no 4-gram repeats. -/
theorem uniqueFraction_eq_one_of_nodup {α : Type*} [DecidableEq α] (grams : List α)
    (hn : grams.Nodup) (hl : grams ≠ []) : uniqueFraction grams = 1 := by
  unfold uniqueFraction
  rw [List.dedup_eq_self.mpr hn]
  have : (grams.length : ℚ) ≠ 0 := by
    exact_mod_cast (List.length_pos_of_ne_nil hl).ne'
  exact div_self this

/-- §4.1 / Appendix A.1: the gen-5 endpoints 0.187 and 0.940 differ by a factor in (5, 5.1). -/
theorem five_fold_spread : (5 : ℚ) < 0.940 / 0.187 ∧ (0.940 : ℚ) / 0.187 < 5.1 := by
  norm_num

/-- Appendix E: the top-p 1.0 and full-distribution orderings of six checkpoints differ by one
adjacent swap (Σd² = 2), so Spearman's ρ = 1 − 6·2/(6·35) = 33/35 ≈ 0.943. -/
theorem grid_spearman : (1 : ℚ) - 6 * 2 / (6 * (6 ^ 2 - 1)) = 33 / 35 ∧
    (0.9425 : ℚ) < 33 / 35 ∧ (33 : ℚ) / 35 < 0.9435 := by
  norm_num

/-- Appendix E: the robust-minus-fragile gaps 0.558, 0.453, 0.145 recomputed from the table. -/
theorem grid_gaps : (0.628 : ℚ) - 0.070 = 0.558 ∧ (0.477 : ℚ) - 0.024 = 0.453 ∧
    (0.150 : ℚ) - 0.005 = 0.145 := by
  norm_num

end Bridges.Correspondence.FragilitySpectrum
