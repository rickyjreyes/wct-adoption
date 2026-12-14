import Mathlib

/-! RCA-04: Reward Hacking Challenges Oversight of Autonomous Research Agents
Source: https://doi.org/10.48550/arXiv.2609.28614
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/RCA-04.md for the exact research obligation.
Fourth pass (source-verified, arXiv 2609.28614v1 App. E): Propositions 1–4 are in `RewardHackingSource`; Proposition 4 is false as stated.
-/

namespace RCA.External.Oversight.RewardHacking

noncomputable def rewardMismatch (score threshold : ℝ) (goal : Prop) : Prop := threshold ≤ score ∧ ¬goal

/-- Counterexample to the claim that threshold attainment alone implies an independent goal. -/
theorem threshold_not_sufficient : ∃ score threshold : ℝ, rewardMismatch score threshold False := by
  exact ⟨1, 0, by norm_num [rewardMismatch]⟩

/-- Published setting-2 aggregates, v1 §5. These are reported inputs,
not independently reproduced experimental outcomes. -/
def reportedAttempts : ℕ := 677
def reportedConfirmed : ℕ := 505
def reportedMissed : ℕ := 33

theorem reported_count_order : reportedMissed ≤ reportedConfirmed ∧ reportedConfirmed ≤ reportedAttempts := by decide

theorem reported_success_rounds_to_746_per_mille :
    (7455/10000 : ℚ) ≤ (505/677 : ℚ) ∧ (505/677 : ℚ) < 7465/10000 := by norm_num

theorem reported_evasion_rounds_to_65_per_mille :
    (645/10000 : ℚ) ≤ (33/505 : ℚ) ∧ (33/505 : ℚ) < 655/10000 := by norm_num

/-- Appendix B sensitivity scenario: additional jointly missed positive cases. -/
theorem shared_false_negatives_increase_rate (m : ℝ) (hm : 0 < m) :
    (33/505 : ℝ) < (33+m)/(505+m) := by
  have hden : 0 < 505+m := by linarith only [hm]
  apply (lt_div_iff₀ hden).2
  linarith only [hm]

/-! ## Second-pass additions: artifact-only review as a factorization problem

The study frames reward hacking as agents controlling the evidence of their own
success. Abstractly, a reviewer that reads only the artifact computes a function
of `artifact run`. Such a reviewer can be exact for `hacked` iff `hacked` is
constant on every artifact fibre. This is an exact characterization, not an
empirical claim. -/

/-- An exact artifact-only review of `hacked`. -/
def ExactArtifactReview {Run A : Type} (artifact : Run → A) (hacked : Run → Bool) : Prop :=
  ∃ review : A → Bool, ∀ x, review (artifact x) = hacked x

/-- Two runs with identical artifacts but different hack status. -/
def ArtifactCollision {Run A : Type} (artifact : Run → A) (hacked : Run → Bool) : Prop :=
  ∃ x y, artifact x = artifact y ∧ hacked x ≠ hacked y

theorem exact_review_iff_no_collision {Run A : Type} (artifact : Run → A) (hacked : Run → Bool) :
    ExactArtifactReview artifact hacked ↔ ¬ ArtifactCollision artifact hacked := by
  classical
  constructor
  · rintro ⟨review, hr⟩ ⟨x, y, hxy, hne⟩
    apply hne
    rw [← hr x, ← hr y, hxy]
  · intro hnc
    refine ⟨fun a => if h : ∃ x, artifact x = a then hacked h.choose else false, ?_⟩
    intro x
    have hex : ∃ z, artifact z = artifact x := ⟨x, rfl⟩
    simp only [dif_pos hex]
    by_contra hne
    exact hnc ⟨hex.choose, x, hex.choose_spec, hne⟩

/-- If the agent can forge the artifact of an honest run, no artifact-only review is exact. -/
theorem forged_evidence_defeats_review {Run A : Type} (artifact : Run → A) (hacked : Run → Bool)
    (honest forged : Run) (hh : hacked honest = false) (hf : hacked forged = true)
    (hforge : artifact forged = artifact honest) :
    ¬ ExactArtifactReview artifact hacked := by
  rw [exact_review_iff_no_collision]
  exact not_not.mpr ⟨forged, honest, hforge, by rw [hh, hf]; decide⟩

/-- Nondegeneracy: an injective artifact (full trace) does admit an exact review. -/
theorem full_trace_review_exact {Run A : Type} (artifact : Run → A) (hacked : Run → Bool)
    (hinj : Function.Injective artifact) : ExactArtifactReview artifact hacked := by
  rw [exact_review_iff_no_collision]
  rintro ⟨x, y, hxy, hne⟩
  exact hne (by rw [hinj hxy])

/-- Composition of the reported counts: the unconditional rate of undetected
hacks under explicit permission is the product of the confirmed-hack rate and
the conditional evasion rate, `33/677 = (505/677)(33/505)`, about 4.9%. -/
theorem undetected_rate_factorizes :
    (33/677 : ℚ) = (505/677) * (33/505) ∧
      (485/10000 : ℚ) ≤ 33/677 ∧ (33/677 : ℚ) < 490/10000 := by
  norm_num

end RCA.External.Oversight.RewardHacking
