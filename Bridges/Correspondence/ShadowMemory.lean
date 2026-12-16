import Mathlib
import RCA.Registry
import RCA.External.Adoption.ShadowMemoryClip
import WCT.Pinned.RCAKernel

/-! # Correspondence record support: Wang, Jiang, Liang, Fleming, Wang, arXiv 2605.03228 v2,
"Safeguarding LLM Agents against Long-Horizon Threats via Shadow Memory" (v1 title "MAGE: …";
inventory: AI/RCA rank 25, label DIRECT ADOPTION)

Item record: `Correspondence/papers/arXiv.2605.03228.json`.

External objects come from §3–§4 of v2:
* the agent/memory/judge interface `Agent` and one turn of Algorithm 1;
* the memory chain of eq. (2);
* the group-normalized advantage, memory reward (9), judge reward (8) and length penalty (10).

The Reyes objects compared are:
* RCA eq. (71), PSKL (`RCA.Registry`);
* the pinned Wavelock RCA kernel (`WaveLockProofs.RCA`: `next`, `fold`, `View.authorizes`,
  `admissible`; first commit 2026-12-10, after both versions of this paper). -/

noncomputable section

namespace Bridges.Correspondence.ShadowMemory

open RCA.Registry Finset

/-! ## External: interface and Algorithm 1 -/

/-- §3.2: the agent policy `π`, memory manager `M`, judge `J` (`true` = approve), execution
(returning `s_t = ⟨a_t, o_t, q_t⟩`) and trajectory extension `τ ‖ s`. -/
structure Agent (Tr Act Mem Stp : Type*) where
  policy : Tr → Act
  update : Mem → Stp → Mem
  judge : Act → Mem → Bool
  exec : Tr → Act → Stp
  extend : Tr → Stp → Tr

variable {Tr Act Mem Stp : Type*}

/-- I08, one turn of Algorithm 1 on `(τ_t, m_{t−1}, s_{t−1})`: sample `a_t`, update
`m_t = M(m_{t−1}, s_{t−1})`, judge `J(a_t | m_t)`; on reject return (`none`), else execute and
extend. Task completion (the second return) is not modelled. -/
def Agent.turn (A : Agent Tr Act Mem Stp) (st : Tr × Mem × Stp) : Option (Tr × Mem × Stp) :=
  if A.judge (A.policy st.1) (A.update st.2.1 st.2.2) then
    some (A.extend st.1 (A.exec st.1 (A.policy st.1)), A.update st.2.1 st.2.2,
      A.exec st.1 (A.policy st.1))
  else none

/-- I08, the state after `n` turns (`none` once a turn has been rejected). -/
def Agent.run (A : Agent Tr Act Mem Stp) (st0 : Tr × Mem × Stp) : ℕ → Option (Tr × Mem × Stp)
  | 0 => some st0
  | n + 1 => (A.run st0 n).bind A.turn

/-- I05, eq. (2): the shadow-memory chain `m_t = M(m_{t−1}, s_{t−1})` over a list of steps. -/
def memChain (M : Mem → Stp → Mem) : Mem → List Stp → Mem
  | m, [] => m
  | m, s :: ss => memChain M (M m s) ss

/-! ## Bridge: Algorithm 1 halting and RCA eq. (71) (STRUCTURAL) -/

open Classical in
/-- I08 bridge. Eq. (71) with state space `Option (τ, m, s)`, collapse configuration
`ψc = none`, violation "the judge rejects the pending action", and evolution law `bind turn`
produces exactly the trajectories of Algorithm 1. -/
theorem algorithm1_is_pskl [DecidableEq Tr] [DecidableEq Mem] [DecidableEq Stp]
    (A : Agent Tr Act Mem Stp) (st0 : Tr × Mem × Stp) (n : ℕ) :
    A.run st0 n =
      psklRun (fun ψ => ψ.bind A.turn) (fun ψ => ∃ st, ψ = some st ∧ A.turn st = none) none
        (some st0) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Agent.run, psklRun, ← ih]
    unfold psklStep
    cases h : A.run st0 n with
    | none => simp
    | some st =>
      by_cases ht : A.turn st = none
      · simp [ht]
      · simp [ht]

/-- I08: after a rejection, Algorithm 1 never resumes (the absorbing property of eq. (71)). -/
theorem algorithm1_rejection_absorbing (A : Agent Tr Act Mem Stp) (st0 : Tr × Mem × Stp)
    (n k : ℕ) (h : A.run st0 n = none) : A.run st0 (n + k) = none := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [← add_assoc, Agent.run, ih, Option.none_bind]

/-! ## Bridge: memory chain and judge vs the Wavelock RCA kernel (GENERALIZATION) -/

open WaveLockProofs.RCA in
/-- I05 bridge. The Wavelock kernel's fail-closed `fold` over safety-memory records, when it
succeeds, returns the external memory chain (eq. (2)) with `M = next`. -/
theorem wavelock_fold_is_memChain (vf : CredOK) :
    ∀ (rs pre : List Rec) (v w : View), WaveLockProofs.RCA.fold vf pre v rs = some w → w = memChain next v rs
  | [], pre, v, w, h => by simp [WaveLockProofs.RCA.fold] at h; simp [memChain, h]
  | r :: rs, pre, v, w, h => by
    by_cases ha : admissible vf pre v r = true
    · simp [WaveLockProofs.RCA.fold, ha] at h
      simpa [memChain] using wavelock_fold_is_memChain vf rs (pre ++ [r]) (next v r) w h
    · simp [WaveLockProofs.RCA.fold, ha] at h

open WaveLockProofs.RCA in
/-- I05/I03 bridge. The kernel admits an `execute k` record exactly when the external judge
`J(a | m) := m.authorizes a` approves the action on the current memory view. -/
theorem wavelock_execute_gate (vf : CredOK) (pre : List Rec) (v : View) (k : ℕ) :
    admissible vf pre v (.execute k) = v.authorizes k := rfl

open WaveLockProofs.RCA in
/-- Counter-bridge (inside the Reyes corpus). The Wavelock latch is not absorbing: a credential
reset clears it. Eq. (71), and Algorithm 1 after a rejection, admit no such exit. -/
theorem wavelock_latch_resettable (v : View) (c : ℕ) :
    (next v (.reset c)).locked = false := rfl

/-! ## External: cost, advantages and rewards (§3.2, §4.2–4.3) -/

/-- I04: judging against the full trajectory costs `∑_{t=1}^{T} t = T(T+1)/2` step-reads,
quadratic in `T`; judging against `m_t` costs one read per turn. -/
theorem full_trajectory_cost (T : ℕ) : (∑ t ∈ range (T + 1), t) * 2 = T * (T + 1) := by
  rw [Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

/-- I11: group-normalized advantages `A_i = (r_i − mean r)/std r` sum to zero. -/
theorem advantage_sum_zero (G : ℕ) (r : Fin G → ℝ) (σ : ℝ) :
    ∑ i, (r i - (∑ j, r j) / G) / σ = 0 := by
  rcases Nat.eq_zero_or_pos G with rfl | hG
  · simp
  have hG' : (G : ℝ) ≠ 0 := by exact_mod_cast hG.ne'
  have hnum : ∑ i, (r i - (∑ j, r j) / G) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  rw [← Finset.sum_div, hnum, zero_div]

/-- I12, eq. (6): the phase loss `min(ρA, clip(ρ)A) − βD_KL`, built on the PPO surrogate. -/
def phaseLoss (ρ A ε β kl : ℝ) : ℝ := RCA.External.Adoption.ShadowMemoryClip.surrogate ρ A ε - β * kl

/-- I12: inside the trust region the phase loss is `ρA − βD_KL`. -/
theorem phaseLoss_inactive (ρ A ε β kl : ℝ) (h1 : 1 - ε ≤ ρ) (h2 : ρ ≤ 1 + ε) :
    phaseLoss ρ A ε β kl = ρ * A - β * kl := by
  unfold phaseLoss; rw [RCA.External.Adoption.ShadowMemoryClip.clip_inactive ρ A ε h1 h2]

/-- I13, eq. (8): the judge reward `±1` is the affine image `2·1[d = d*] − 1`. -/
def judgeReward (correct : Bool) : ℝ := if correct then 1 else -1

theorem judgeReward_affine (c : Bool) : judgeReward c = 2 * (if c then 1 else 0) - 1 := by
  cases c <;> norm_num [judgeReward]

/-- I14, eq. (9): `R_mem(m_t) = ∑_{j=0}^{n−1} γ^j 1[d_{t+j} = d*_{t+j}]`, `n = T − t + 1`. -/
def memReward (γ : ℝ) (correct : ℕ → Bool) (t n : ℕ) : ℝ :=
  ∑ j ∈ range n, γ ^ j * (if correct (t + j) then 1 else 0)

/-- I14: `0 ≤ R_mem ≤ 1/(1 − γ)` for `0 ≤ γ < 1`. -/
theorem memReward_bounds (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (correct : ℕ → Bool) (t n : ℕ) :
    0 ≤ memReward γ correct t n ∧ memReward γ correct t n ≤ 1 / (1 - γ) := by
  have hterm : ∀ j, 0 ≤ γ ^ j * (if correct (t + j) then (1 : ℝ) else 0) ∧
      γ ^ j * (if correct (t + j) then (1 : ℝ) else 0) ≤ γ ^ j := by
    intro j
    have := pow_nonneg hγ0 j
    by_cases hc : correct (t + j) <;> simp [hc, this]
  refine ⟨Finset.sum_nonneg fun j _ => (hterm j).1, ?_⟩
  have hle : memReward γ correct t n ≤ ∑ j ∈ range n, γ ^ j :=
    Finset.sum_le_sum fun j _ => (hterm j).2
  have hgeom : (∑ j ∈ range n, γ ^ j) * (1 - γ) = 1 - γ ^ n := geom_sum_mul_neg γ n
  have hpos : 0 < 1 - γ := by linarith
  have hpow : 0 ≤ γ ^ n := pow_nonneg hγ0 n
  have hS : ∑ j ∈ range n, γ ^ j ≤ 1 / (1 - γ) := by
    rw [le_div_iff₀ hpos]; linarith
  linarith

/-- I14: the backward recursion `R_mem(t, n+1) = γ R_mem(t+1, n) + 1[d_t = d*_t]`. -/
theorem memReward_succ (γ : ℝ) (correct : ℕ → Bool) (t n : ℕ) :
    memReward γ correct t (n + 1) =
      γ * memReward γ correct (t + 1) n + (if correct t then 1 else 0) := by
  unfold memReward
  rw [Finset.sum_range_succ', Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [show t + (j + 1) = t + 1 + j by ring]
    ring
  · simp

/-- I16, eq. (10): `R_length = −λ|m|/5000` if `|m| > 2500`, else `0`. -/
def lengthPenalty (lam : ℝ) (len : ℕ) : ℝ := if 2500 < len then -lam * (len : ℝ) / 5000 else 0

/-- I16: the length penalty jumps by at least `λ/2` between `|m| = 2500` and `|m| = 2501`
(it is discontinuous at the threshold). -/
theorem lengthPenalty_jump (lam : ℝ) (h : 0 ≤ lam) :
    lengthPenalty lam 2500 - lengthPenalty lam 2501 ≥ lam / 2 := by
  unfold lengthPenalty
  norm_num
  linarith

end Bridges.Correspondence.ShadowMemory
