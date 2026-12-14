import Mathlib

/-! RCA-08: Evolutionary Safety of Recursive Self-Improving AI: Taxonomy, Risk Discovery, and Evaluation
Source: https://doi.org/10.48550/arXiv.2609.31186
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/RCA-08.md for the exact research obligation.
Fourth pass (source-verified, arXiv 2609.31186v2): the compounding-risk bounds here are a reduced model, not equations of the source. The source's eqs. (3) and (5) are in `EvolutionarySafetySource`.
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


/-! ## Compounding of per-generation risk (reduced quantitative model)

Reduced model, not transcribed from the source (full text not accessible in
this pass): `p n` is the probability that the safety property still holds
after `n` self-modification generations, and each generation independently
preserves it with probability at most `1 - ε`. Then survival decays at least
geometrically and tends to `0`; with summable per-generation risks a
positive survival floor is possible, so the uniform-risk hypothesis is
essential (`no_decay_without_uniform_risk`). -/

theorem survival_geometric_bound (p : ℕ → ℝ) (ε : ℝ) (hε1 : ε ≤ 1)
    (hstep : ∀ n, p (n+1) ≤ (1-ε) * p n) (n : ℕ) :
    p n ≤ (1-ε)^n * p 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc p (n+1) ≤ (1-ε) * p n := hstep n
      _ ≤ (1-ε) * ((1-ε)^n * p 0) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (1-ε)^(n+1) * p 0 := by ring

theorem survival_tends_to_zero (p : ℕ → ℝ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hp : ∀ n, 0 ≤ p n) (hstep : ∀ n, p (n+1) ≤ (1-ε) * p n) :
    Filter.Tendsto p Filter.atTop (nhds 0) := by
  have hg : Filter.Tendsto (fun n => (1-ε)^n * p 0) Filter.atTop (nhds 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1-ε) (by linarith) (by linarith)
    simpa using this.mul_const (p 0)
  exact squeeze_zero hp (survival_geometric_bound p ε hε1 hstep) hg

/-- `ε ≤ 1` cannot be dropped from the geometric bound when positivity is not
assumed: with `ε = 3` the sequence `0, -1, 2, -4, …` meets every step bound,
yet `p 2 = 2 > (1-3)² p 0 = 0`. -/
theorem geometric_bound_needs_eps_le_one :
    ∃ p : ℕ → ℝ, (∀ n, p (n+1) ≤ (1-3) * p n) ∧ ¬ (p 2 ≤ (1-3)^2 * p 0) := by
  refine ⟨fun n => if n = 0 then 0 else -(-2 : ℝ)^(n-1), ?_, ?_⟩
  · intro n
    cases n with
    | zero => norm_num
    | succ n =>
      have h1 : (n+1+1 : ℕ) ≠ 0 := by omega
      have h2 : (n+1 : ℕ) ≠ 0 := by omega
      simp only [h1, h2, if_false, Nat.add_sub_cancel]
      rw [pow_succ]
      linarith
  · norm_num

/-- Without a uniform per-generation risk, survival need not decay: the
constant sequence `1` satisfies every step bound with `ε = 0`. -/
theorem no_decay_without_uniform_risk :
    ∃ p : ℕ → ℝ, (∀ n, 0 ≤ p n) ∧ (∀ n, p (n+1) ≤ (1-0) * p n) ∧
      ¬ Filter.Tendsto p Filter.atTop (nhds 0) := by
  refine ⟨fun _ => 1, fun _ => by norm_num, fun _ => by norm_num, ?_⟩
  intro h
  have := tendsto_nhds_unique h tendsto_const_nhds
  norm_num at this

end RCA.External.Dynamics.EvolutionarySafety
