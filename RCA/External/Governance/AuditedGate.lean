import Mathlib

/-! # T. Li, Y. Ma, H. Wen, Z. Huang, Q. Zhou, Z. Fu, G. Cheng, "Safe Multi-Agent Behavior Must
Be Maintained, Not Merely Asserted: Constraint Drift in LLM-Based Multi-Agent Systems",
arXiv 2605.10481 v1 (2026-05-11). Inventory internal id 356, display rank 56.

Source objects (v1 full text, §3):
* Algorithm 1 gate: the realised action is `ā = a` if every check passes (`χ = 1`), else `⊥`;
* audit chain `r_{t+1} = H(r_t ∥ H(e_t))` (eq. (2) and the proof sketch of Prop. 1);
* admissible trajectories `T_adm(B₀) = {τ : m_j(τ) ≥ ϵ_j ∀ j}` (eq. (4)).

Formalised here:
* the gate is fail-closed per action (`gate_realised_iff`);
* the audit chain is tamper-evident under collision-freeness, with events listed newest first
  (`root_injective`);
* without collision-freeness tampering can go unnoticed (`collision_breaks_evidence`).
-/

namespace RCA.External.Governance.AuditedGate

/-- Algorithm 1: realise the proposal only when the conjunction of checks holds. -/
def gate {A : Type*} (checks : List Bool) (a : A) : Option A :=
  if checks.all id then some a else none

theorem gate_realised_iff {A : Type*} (checks : List Bool) (a : A) :
    gate checks a = some a ↔ ∀ c ∈ checks, c = true := by
  unfold gate
  split <;> simp_all [List.all_eq_true]

/-- Audit root, events newest first: `root (e :: l) = H(root l, H_e e)`. -/
def root {R B E : Type*} (H : R × B → R) (He : E → B) (r₀ : R) : List E → R
  | [] => r₀
  | e :: l => H (root H He r₀ l, He e)

/-- Tamper evidence: with injective `H` and `H_e`, the root determines the event log of a given
length. -/
theorem root_injective {R B E : Type*} (H : R × B → R) (He : E → B) (r₀ : R)
    (hH : Function.Injective H) (hE : Function.Injective He) :
    ∀ l₁ l₂ : List E, l₁.length = l₂.length → root H He r₀ l₁ = root H He r₀ l₂ → l₁ = l₂
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | e₁ :: l₁, e₂ :: l₂, hl, h => by
    have hp := hH h
    simp only [Prod.mk.injEq] at hp
    have hl' : l₁.length = l₂.length := by simpa using hl
    rw [hE hp.2, root_injective H He r₀ hH hE l₁ l₂ hl' hp.1]

/-- Necessity of collision-freeness: a constant `H` gives every log the same root. -/
theorem collision_breaks_evidence :
    root (fun _ : ℕ × ℕ => (0 : ℕ)) id 0 [1] = root (fun _ : ℕ × ℕ => (0 : ℕ)) id 0 [2] ∧
      ([1] : List ℕ) ≠ [2] := by
  refine ⟨rfl, by decide⟩

end RCA.External.Governance.AuditedGate
