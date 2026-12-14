import Mathlib

/-! RCA-06: ClawWorm: Self-Propagating Attacks Across LLM Agent Ecosystems
(namespace name `AgentWorm` kept for stability)
Source: https://doi.org/10.48550/arXiv.2603.15727
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/RCA-06.md for the exact research obligation.
Fourth pass (source arXiv 2603.15727v2, titled ClawWorm): the source has no equations. The reachability model here is Algorithm 1, Phase III, idealised with certain per-hop success, whereas the source reports a 64.5 % aggregate ASR. Reduced model.
-/

namespace RCA.External.Propagation.AgentWorm

def boundaryAllowed (trusted authorized : Bool) : Bool := trusted && authorized

theorem no_authorization (trusted : Bool) : boundaryAllowed trusted false = false := by
  cases trusted <;> rfl

/-- Defense-side relation: each allowed edge requires authorization. -/
def guardedEdge {S : Type} (authorized : S → S → Prop) (a b : S) : Prop :=
  authorized a b

inductive GuardedPath {S : Type} (authorized : S → S → Prop) : S → S → Prop
  | refl (a : S) : GuardedPath authorized a a
  | step {a b c : S} : guardedEdge authorized a b → GuardedPath authorized b c →
      GuardedPath authorized a c

theorem invariant_along_guarded_path {S : Type} {authorized : S → S → Prop}
    {a b : S} (p : GuardedPath authorized a b) (safe : S → Prop)
    (h : ∀ x y, authorized x y → safe x → safe y)
    (ha : safe a) : safe b := by
  induction p with
  | refl => exact ha
  | step edge path ih => exact ih (h _ _ edge ha)

/-! ## Second-pass additions: persistence plus propagation (reduced model)

Reported mechanism: one message plants a payload in an agent's persistent
configuration, the payload fires on every session restart, and the firing agent
forwards the message to its peers. Reduced model: an infection set grows along
an edge relation `E` (peer messaging that is not blocked). Restarts either keep
the configuration (`persistent`) or wipe it (`volatile`). -/

variable {S : Type}

/-- One round: every infected agent restarts, re-fires and messages its peers. -/
def spread (E : S → S → Prop) (I : S → Prop) : S → Prop :=
  fun v => I v ∨ ∃ u, I u ∧ E u v

def infectedAfter (E : S → S → Prop) (I : S → Prop) : ℕ → S → Prop
  | 0 => I
  | n+1 => spread E (infectedAfter E I n)

/-- Persistence: an infected configuration stays infected in every later round. -/
theorem infection_persists (E : S → S → Prop) (I : S → Prop) (n m : ℕ) (v : S)
    (h : infectedAfter E I n v) : infectedAfter E I (n+m) v := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    show spread E (infectedAfter E I (n+m)) v
    exact Or.inl ih

/-- Exact reach: eventually infected iff reachable from a seed along `E`. -/
theorem eventually_infected_iff_reachable (E : S → S → Prop) (I : S → Prop) (v : S) :
    (∃ n, infectedAfter E I n v) ↔ ∃ u, I u ∧ Relation.ReflTransGen E u v := by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing v with
    | zero => exact ⟨v, hn, Relation.ReflTransGen.refl⟩
    | succ n ih =>
      unfold infectedAfter spread at hn
      rcases hn with h | ⟨w, hw, hwv⟩
      · exact ih v h
      · obtain ⟨u, hu, hr⟩ := ih w hw
        exact ⟨u, hu, hr.tail hwv⟩
  · rintro ⟨u, hu, hr⟩
    induction hr with
    | refl => exact ⟨0, hu⟩
    | tail _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n+1, Or.inr ⟨_, hn, hbc⟩⟩

/-- A single seed on a complete peer graph infects everyone after one round. -/
theorem one_message_complete_graph (seed v : S) :
    infectedAfter (fun _ _ => True) (fun x => x = seed) 1 v := by
  show spread _ _ v
  exact Or.inr ⟨seed, rfl, trivial⟩

/-- Containment: a region closed under unblocked edges and containing the seeds
contains every infected agent, in every round. -/
theorem contained_in_closed_region (E : S → S → Prop) (I C : S → Prop)
    (hseed : ∀ u, I u → C u) (hclosed : ∀ u v, C u → E u v → C v) :
    ∀ n v, infectedAfter E I n v → C v := by
  intro n
  induction n with
  | zero => exact hseed
  | succ n ih =>
    intro v hv
    unfold infectedAfter spread at hv
    rcases hv with h | ⟨u, hu, huv⟩
    · exact ih v h
    · exact hclosed u v (ih u hu) huv

/-- Guarded messaging (edges require authorization that preserves safety) never
infects a safe agent from safe seeds: specialization of `invariant_along_guarded_path`. -/
theorem guarded_messaging_contains (authorized : S → S → Prop) (I safe : S → Prop)
    (hpres : ∀ x y, authorized x y → safe x → safe y) (hseed : ∀ u, I u → safe u) :
    ∀ n v, infectedAfter authorized I n v → safe v :=
  contained_in_closed_region authorized I safe hseed (fun u v hu huv => hpres u v huv hu)

/-- Restart semantics for the stored payload. -/
def restart (persistentConfig : Bool) (I : S → Prop) : S → Prop :=
  fun v => persistentConfig = true ∧ I v

/-- Counterexample: if the payload lives only in volatile session state, a
restart clears it and the worm does not re-fire. Persistence is a necessary
ingredient of the reported attack. -/
theorem volatile_restart_clears (I : S → Prop) (v : S) : ¬ restart false I v := by
  simp [restart]

theorem persistent_restart_refires (I : S → Prop) (v : S) (h : I v) : restart true I v :=
  ⟨rfl, h⟩

/-- Reported totals: 3 vectors × 3 payloads × 4 backends = 36 cells; 1,800
trials is 50 per cell; ASR 0.85 corresponds to 1,530 successes. -/
theorem reported_trial_arithmetic :
    3*3*4*50 = 1800 ∧ (1530 : ℚ)/1800 = 85/100 := by
  norm_num

end RCA.External.Propagation.AgentWorm
