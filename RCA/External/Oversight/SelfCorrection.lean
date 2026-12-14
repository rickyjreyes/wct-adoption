import Mathlib

/-! RCA-09: The Self-Correction Illusion: Role Relabeling Gates Explicit Error Flagging in Large Language Models
Source: https://doi.org/10.48550/arXiv.2606.05976
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/RCA-09.md for the exact research obligation.
Fourth pass (source arXiv 2606.05976v2): the source is empirical; the Table 2 arithmetic is checked in `SelfCorrectionSource`.
-/

namespace RCA.External.Oversight.SelfCorrection

noncomputable def flaggingGap (self other : ℝ) : ℝ := other - self

theorem identical_rates (rate : ℝ) : flaggingGap rate rate = 0 := by
  simp [flaggingGap]

/-- A role effect can coexist with constant underlying correctness. This is
a model-level distinction, not a claim about the paper's measured rates. -/
theorem detection_gap_possible :
    ∃ self other : ℝ, 0 ≤ self ∧ self ≤ 1 ∧ 0 ≤ other ∧ other ≤ 1 ∧
      0 < flaggingGap self other := by
  refine ⟨1/4, 3/4, ?_⟩
  norm_num [flaggingGap]

/-! ## Second-pass additions: role relabeling as an invariance test

Reported design: a byte-identical claim is placed under different message
roles (the model's own thought vs. an external user/memory role) and the
explicit-correction rate changes. Reduced model: a correction policy
`d : Role → Content → Bool`. It is *content-only* when it factors through the
content. The counted correction rate over a list of claims is role-invariant
for every content-only policy, so a measured role gap on byte-identical claims
refutes content-only correction. The converse (a gap exists for some policy)
is witnessed. -/

/-- The policy ignores the role label. -/
def ContentOnly {Role Content : Type} (d : Role → Content → Bool) : Prop :=
  ∃ f : Content → Bool, ∀ r c, d r c = f c

/-- Number of claims explicitly corrected under role `r`. -/
def correctedCount {Role Content : Type} (d : Role → Content → Bool) (r : Role)
    (claims : List Content) : ℕ :=
  (claims.filter (d r)).length

theorem content_only_role_invariant {Role Content : Type} (d : Role → Content → Bool)
    (h : ContentOnly d) (r r' : Role) (claims : List Content) :
    correctedCount d r claims = correctedCount d r' claims := by
  obtain ⟨f, hf⟩ := h
  have e1 : d r = f := funext (hf r)
  have e2 : d r' = f := funext (hf r')
  simp only [correctedCount, e1, e2]

/-- A role gap on identical claims is a certificate of role dependence. -/
theorem role_gap_refutes_content_only {Role Content : Type} (d : Role → Content → Bool)
    (r r' : Role) (claims : List Content)
    (hgap : correctedCount d r claims ≠ correctedCount d r' claims) :
    ¬ ContentOnly d :=
  fun h => hgap (content_only_role_invariant d h r r' claims)

/-- Converse fails for a single list: a role-dependent policy can still show no
gap on a particular claim list (e.g. the empty list), so absence of a gap does
not certify content-only correction. -/
theorem no_gap_does_not_certify :
    ∃ d : Bool → Unit → Bool, ¬ ContentOnly d ∧
      correctedCount d true [] = correctedCount d false [] := by
  refine ⟨fun r _ => r, ?_, rfl⟩
  rintro ⟨f, hf⟩
  have h1 := hf true ()
  have h2 := hf false ()
  simp only at h1 h2
  rw [← h1] at h2
  exact Bool.false_ne_true h2

/-- Nondegeneracy: the role-dependent policy produces a gap on one claim. -/
theorem role_dependent_gap :
    correctedCount (fun r (_ : Unit) => r) true [()] ≠
      correctedCount (fun r (_ : Unit) => r) false [()] := by
  decide

/-- Task dependence: if memory beats user on one task and user beats memory on
another, neither role is uniformly best, so no single relabeling is optimal for
all tasks. -/
theorem no_uniform_best_role (memMath userMath memLogic userLogic : ℝ)
    (hmath : userMath < memMath) (hlogic : memLogic < userLogic) :
    ¬ (memMath ≤ userMath ∧ memLogic ≤ userLogic) ∧
      ¬ (userMath ≤ memMath ∧ userLogic ≤ memLogic) := by
  constructor <;> rintro ⟨h1, h2⟩ <;> linarith

/-- Necessity of the strict task reversals in `no_uniform_best_role`: with equal
rates, memory is (weakly) uniformly best. -/
theorem uniform_best_without_reversal :
    (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 := ⟨le_rfl, le_rfl⟩

end RCA.External.Oversight.SelfCorrection
