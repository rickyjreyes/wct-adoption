import Mathlib

/-! RCA-08: Evolutionary Safety of Recursive Self-Improving AI: Taxonomy, Risk Discovery, and Evaluation
Source: https://doi.org/10.48550/arXiv.2609.31186
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/RCA-08.md for the exact research obligation.
-/

namespace RCA.External.Dynamics.EvolutionarySafety

def trajectory {S : Type} (T : S → S) (s : S) : ℕ → S
  | 0 => s
  | n+1 => T (trajectory T s n)

theorem invariant {S : Type} (T : S → S) (s : S) (P : S → Prop) (h0 : P s) (hstep : ∀ x, P x → P (T x)) (n : ℕ) : P (trajectory T s n) := by
  induction n with
  | zero => exact h0
  | succ n ih => exact hstep _ ih

/-- If a safety property is lost at some successor despite holding initially,
one-step preservation cannot hold along all states. -/
theorem loss_refutes_global_preservation {S : Type} (T : S → S) (s : S)
    (P : S → Prop) (h0 : P s) (n : ℕ)
    (hloss : ¬ P (trajectory T s n)) :
    ¬ (∀ x, P x → P (T x)) := by
  intro hstep
  exact hloss (invariant T s P h0 hstep n)

end RCA.External.Dynamics.EvolutionarySafety
