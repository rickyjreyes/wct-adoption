import Mathlib

/-! Verbatim excerpt (statements and proofs unchanged) of
[math/lean/MathProofs/PhaseLockingContinuous.lean](https://github.com/rickyjreyes/math/blob/b59519cbaa8936bee3f3184973503e2cf151aff9/lean/MathProofs/PhaseLockingContinuous.lean)
at commit b59519cbaa8936bee3f3184973503e2cf151aff9. Only the two measure-free integer lemmas closing the F07 sector
proposition are copied: `nearest_integers_unique` and `nearest_integers_tie`. The
proposition `sector_selection` itself needs `PhaseLockingData` (an `H¹` phase,
`L²` data, a.e. weight bounds) and is not reproduced; its conclusion is that the
winding sectors of least energy are exactly
`{n | ∀ n', |n − ζ| ≤ |n' − ζ|}`, with `ζ = windingCenter S Ω σ m`.
The upstream uniform-weight example gives the sector minimum `w₀/S·(2πn − Sσ₀)²`.
The file entered the repository in a82926d (2026-10-26). -/
namespace ReyesMath

theorem nearest_integers_unique (ζ : ℝ) (hζ : ∀ k : ℤ, ζ ≠ k + 1 / 2) :
    {n : ℤ | ∀ n' : ℤ, |(n : ℝ) - ζ| ≤ |(n' : ℝ) - ζ|} = {round ζ} := by
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro hn
    by_contra hne
    have h1 := hn (round ζ)
    have h2 : |ζ - round ζ| ≤ 1 / 2 := abs_sub_round ζ
    have h3 : (1 : ℝ) ≤ |(n : ℝ) - round ζ| := by
      have : n - round ζ ≠ 0 := sub_ne_zero.2 hne
      have h := Int.one_le_abs this
      exact_mod_cast h
    have h4 : |(n : ℝ) - round ζ| ≤ |(n : ℝ) - ζ| + |ζ - round ζ| := abs_sub_le _ _ _
    rw [abs_sub_comm ((round ζ : ℤ) : ℝ) ζ] at h1
    have h5 : |(n : ℝ) - ζ| = 1 / 2 := by linarith
    rcases abs_eq (by norm_num : (0:ℝ) ≤ 1 / 2) |>.1 h5 with h | h
    · exact hζ (n - 1) (by push_cast; linarith)
    · exact hζ n (by linarith)
  · rintro rfl n'
    rw [abs_sub_comm, abs_sub_comm (n' : ℝ)]
    exact round_le ζ n'

theorem nearest_integers_tie (k : ℤ) :
    {n : ℤ | ∀ n' : ℤ, |(n : ℝ) - (k + 1 / 2)| ≤ |(n' : ℝ) - (k + 1 / 2)|} = {k, k + 1} := by
  have key : ∀ j : ℤ, (1 / 2 : ℝ) ≤ |(j : ℝ) - (k + 1 / 2)| := by
    intro j
    rcases le_or_gt j k with h | h
    · have : (j : ℝ) ≤ k := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]
      linarith
    · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]
      linarith
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hn
    have h := hn k
    have hk : |(k : ℝ) - (k + 1 / 2)| = 1 / 2 := by
      rw [show (k : ℝ) - (k + 1 / 2) = -(1 / 2) by ring, abs_neg, abs_of_pos (by norm_num)]
    rw [hk, abs_le] at h
    have h1 : (k : ℝ) ≤ n := by linarith [h.1]
    have h2 : (n : ℝ) ≤ k + 1 := by linarith [h.2]
    have h1' : k ≤ n := by exact_mod_cast h1
    have h2' : n ≤ k + 1 := by exact_mod_cast h2
    omega
  · rintro (rfl | rfl) n'
    · have hk : |(n : ℝ) - (n + 1 / 2)| = 1 / 2 := by
        rw [show (n : ℝ) - (n + 1 / 2) = -(1 / 2) by ring, abs_neg, abs_of_pos (by norm_num)]
      rw [hk]
      exact key n'
    · have hk : |((k + 1 : ℤ) : ℝ) - (k + 1 / 2)| = 1 / 2 := by
        push_cast
        rw [show (k : ℝ) + 1 - (k + 1 / 2) = 1 / 2 by ring, abs_of_pos (by norm_num)]
      rw [hk]
      exact key n'

end ReyesMath
