import Mathlib

/-! # Y. Sun, H. Li, M. Chen, G. Li, Z. Wang, S. Qin, J. Yin, "Keeping LLM Agents on Procedure:
Executable Finite-State Control for Long-Horizon Instruction Fidelity", arXiv 2611.10884 v1
(2026-11-07). Inventory internal id 343, display rank 43.

Source objects (v1 full text, §3):
* workflow `W = (S, s₀, s_exit, P, Δ)`;
* guarded transition, eq. (2): `s_{t+1} = s' ⟺ τ_t = s' ∧ g_{s_t→s'}(h_t)`, otherwise the
  state is unchanged;
* end of turn, eq. (3): `s_t = ⊥ ∨ s_t ∈ S_pause`.

Formalised here:
* the transition is total, and a rejected request leaves the state unchanged (`step_rejected`);
* every reachable state is the start or a guard-approved target (`reachable_cases`).
-/

namespace RCA.External.Governance.ProcedureFSM

/-- Eq. (2): move to the requested target iff its guard holds on the history; else stay. -/
def step {S H : Type*} (guard : S → S → H → Bool) (s target : S) (h : H) : S :=
  if guard s target h then target else s

theorem step_rejected {S H : Type*} (guard : S → S → H → Bool) (s target : S) (h : H)
    (hg : guard s target h = false) : step guard s target h = s := by
  simp [step, hg]

theorem step_accepted {S H : Type*} (guard : S → S → H → Bool) (s target : S) (h : H)
    (hg : guard s target h = true) : step guard s target h = target := by
  simp [step, hg]

/-- Run over a list of (target, history) requests. -/
def run {S H : Type*} (guard : S → S → H → Bool) : S → List (S × H) → S
  | s, [] => s
  | s, (t, h) :: rs => run guard (step guard s t h) rs

/-- Every reachable state is the start state or a target whose guard approved it. -/
theorem reachable_cases {S H : Type*} (guard : S → S → H → Bool) :
    ∀ (s : S) (rs : List (S × H)),
      run guard s rs = s ∨ ∃ p ∈ rs, ∃ s', guard s' p.1 p.2 = true ∧ run guard s rs = p.1
  | s, [] => Or.inl rfl
  | s, (t, h) :: rs => by
    rcases reachable_cases guard (step guard s t h) rs with hr | ⟨p, hp, s', hg, hr⟩
    · by_cases hg : guard s t h = true
      · right
        refine ⟨(t, h), by simp, s, hg, ?_⟩
        simp only [run]
        rw [hr, step_accepted guard s t h hg]
      · left
        simp only [run]
        rw [hr, step_rejected guard s t h (by simpa using hg)]
    · right
      exact ⟨p, by simp [hp], s', hg, by simpa only [run] using hr⟩

end RCA.External.Governance.ProcedureFSM
