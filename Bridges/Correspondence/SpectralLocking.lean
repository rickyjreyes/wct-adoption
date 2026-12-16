import Mathlib
import RCA.Registry

/-! # Correspondence bridges: Pramanik, Maliha, Jha, Jha, arXiv 2611.04315 v1, "Drift No More:
Spectral Locking for Long-Horizon Open-Weight Multi-Agent AI" (EMNLP 2026; inventory: RCA
rank 31)

Item record: `Correspondence/papers/arXiv.2611.04315.json`. External objects are written from
§3 (eqs. (1)–(13)) and Appendix A8.4–A8.6. Spectral statements are stated in an orthonormal
eigenbasis of the PSD kernel `K`: eigenvalues `lam i ≥ 0` and weights `p i = (vᵢ·h)²/‖h‖²`
(or unnormalised squared coefficients; the ratios are scale invariant). Reyes objects:
RCA §4.2/§5.1 CCS (`RCA.Registry.ccs`) and the RCA §2 recursion `A_{t+1} = R_ψ A_t`
(`RCA.Registry.rcaAmplitude`). -/

noncomputable section

namespace Bridges.Correspondence.SpectralLocking

open RCA.Registry

/-! ## §3.4: coherence score (Rayleigh quotient), eqs. (5)–(7) -/

/-- Eq. (5): `C(h) = hᵀKh / ‖h‖²`. -/
def coherence {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) : ℝ :=
  dotProduct h (K.mulVec h) / dotProduct h h

/-- Eq. (6) in the eigenbasis: `C = Σ λⱼ pⱼ / Σ pⱼ`. -/
def eigenCoherence {ι : Type*} (s : Finset ι) (lam p : ι → ℝ) : ℝ :=
  (∑ i ∈ s, lam i * p i) / ∑ i ∈ s, p i

/-- Eq. (7) in the eigenbasis: `V = Σ λⱼ² pⱼ / Σ pⱼ − C²`. -/
def eigenVariance {ι : Type*} (s : Finset ι) (lam p : ι → ℝ) : ℝ :=
  (∑ i ∈ s, lam i ^ 2 * p i) / (∑ i ∈ s, p i) - eigenCoherence s lam p ^ 2

/-- Double-sum form of a weighted covariance:
`ΣᵢΣⱼ wᵢwⱼ(xᵢ − xⱼ)(yᵢ − yⱼ) = 2[(Σxyw)(Σw) − (Σxw)(Σyw)]`. -/
theorem cov_double_sum {ι : Type*} (s : Finset ι) (w x y : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, w i * w j * ((x i - x j) * (y i - y j)) =
      2 * ((∑ i ∈ s, x i * y i * w i) * (∑ j ∈ s, w j) -
        (∑ i ∈ s, x i * w i) * (∑ j ∈ s, y j * w j)) := by
  have h1 : ∑ i ∈ s, ∑ j ∈ s, w i * w j * ((x i - x j) * (y i - y j)) =
      ∑ i ∈ s, ∑ j ∈ s, ((x i * y i * w i) * w j - (x i * w i) * (y j * w j) -
        (y i * w i) * (x j * w j) + w i * (x j * y j * w j)) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h1]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul_sum]
  ring

/-- Appendix A8.4, Theorem (continuous coherence monotonicity), second half: the spectral
variance is nonnegative (it is the variance of the eigenvalues under `p`). -/
theorem eigenVariance_nonneg {ι : Type*} (s : Finset ι) (lam p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hP : 0 < ∑ i ∈ s, p i) : 0 ≤ eigenVariance s lam p := by
  unfold eigenVariance eigenCoherence
  have hd := cov_double_sum s p lam lam
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, p i * p j * ((lam i - lam j) * (lam i - lam j)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hp i) (hp j)) (mul_self_nonneg _)
  have key : (∑ i ∈ s, lam i * p i) ^ 2 ≤ (∑ i ∈ s, lam i ^ 2 * p i) * ∑ i ∈ s, p i := by
    have e1 : ∑ i ∈ s, lam i * lam i * p i = ∑ i ∈ s, lam i ^ 2 * p i :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [e1] at hd
    nlinarith
  rw [div_pow, sub_nonneg, div_le_div_iff (pow_pos hP 2) hP]
  nlinarith

/-- Steering gain of eq. (8) on an eigendirection: `(1 + aλ)²`. -/
def steerGain (a l : ℝ) : ℝ := (1 + a * l) ^ 2

/-- Appendix A8.4, Theorem (discrete coherence monotonicity): for a PSD kernel and `a ≥ 0`,
`C((I + aK)h) ≥ C(h)`; in the eigenbasis the steered weights are `(1 + aλⱼ)²pⱼ`. -/
theorem discrete_monotone {ι : Type*} (s : Finset ι) (lam p : ι → ℝ) (a : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hp : ∀ i, 0 ≤ p i) (ha : 0 ≤ a) (hP : 0 < ∑ i ∈ s, p i) :
    eigenCoherence s lam p ≤ eigenCoherence s lam (fun i => steerGain a (lam i) * p i) := by
  unfold eigenCoherence
  have hg1 : ∀ i, 1 ≤ steerGain a (lam i) := by
    intro i; unfold steerGain; nlinarith [mul_nonneg ha (hlam i)]
  have hG : 0 < ∑ i ∈ s, steerGain a (lam i) * p i := by
    have : ∑ i ∈ s, p i ≤ ∑ i ∈ s, steerGain a (lam i) * p i :=
      Finset.sum_le_sum fun i _ => by nlinarith [hg1 i, hp i]
    linarith
  have hd := cov_double_sum s p lam (fun i => steerGain a (lam i))
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s,
      p i * p j * ((lam i - lam j) * (steerGain a (lam i) - steerGain a (lam j))) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have e : (lam i - lam j) * (steerGain a (lam i) - steerGain a (lam j)) =
        a * (lam i - lam j) ^ 2 * (2 + a * (lam i + lam j)) := by unfold steerGain; ring
    rw [e]
    have := hlam i
    have := hlam j
    exact mul_nonneg (mul_nonneg (hp i) (hp j)) (by positivity)
  have e1 : ∑ i ∈ s, lam i * (steerGain a (lam i) * p i) =
      ∑ i ∈ s, lam i * steerGain a (lam i) * p i :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [div_le_div_iff hP hG, e1]
  nlinarith

/-! ## §3.6 and Appendix A8.5–A8.6: adaptive state memory -/

/-- Eq. (9) iterated without enrichment: a stored state importance after `t` turns. -/
def decayedImportance (γ σ : ℝ) : ℕ → ℝ
  | 0 => σ
  | t + 1 => γ * decayedImportance γ σ t

/-- The decay step is the RCA §2 recursion `A_{t+1} = R_ψ A_t` with `R_ψ = γ`, `A₀ = σ`. -/
theorem decay_is_rca_recursion (γ σ : ℝ) (t : ℕ) :
    decayedImportance γ σ t = rcaAmplitude γ σ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [decayedImportance, rcaAmplitude, ih]

/-- Closed form `A_t = R^t A₀` of the RCA recursion. -/
theorem rcaAmplitude_eq_pow (R A0 : ℝ) (t : ℕ) : rcaAmplitude R A0 t = R ^ t * A0 := by
  induction t with
  | zero => simp [rcaAmplitude]
  | succ t ih => rw [rcaAmplitude, ih, pow_succ]; ring

/-- Appendix A8.5: with `γ = 0.95` a direction loses half its importance in about 14 turns:
`0.95¹⁴ < 1/2 < 0.95¹³` (subcritical in the RCA sense, `R_ψ = γ < 1`). -/
theorem half_life_14 : (0.95 : ℝ) ^ 14 < 1 / 2 ∧ (1 / 2 : ℝ) < 0.95 ^ 13 := by
  norm_num

/-- Appendix A8.6, Theorem (bounded spectral shift), trace part: enrichment adds
`w_S β₀ m̂m̂ᵀ` with `‖m̂‖ = 1`, which raises the trace by exactly `w_S β₀`. -/
theorem enrichment_trace {n : ℕ} (c : ℝ) (m : Fin n → ℝ) (hm : dotProduct m m = 1) :
    Matrix.trace (c • Matrix.vecMulVec m m) = c := by
  rw [Matrix.trace_smul]
  have : Matrix.trace (Matrix.vecMulVec m m) = dotProduct m m := by
    simp [Matrix.trace, Matrix.vecMulVec, dotProduct]
  rw [this, hm, smul_eq_mul, mul_one]

/-! ## Bridge: rank-one coherence is the squared RCA CCS -/

theorem rank_one_mulVec {n : ℕ} (u h : Fin n → ℝ) :
    (Matrix.vecMulVec u u).mulVec h = fun i => u i * dotProduct u h := by
  funext i
  simp only [Matrix.mulVec, Matrix.vecMulVec, Matrix.of_apply, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- For a single unit anchor `u` (`K = uuᵀ`), the ATLAS coherence of eq. (5) is the square of
the RCA cosine coherence score between the anchor and the hidden state. -/
theorem rank_one_coherence_is_ccs_sq {n : ℕ} (u h : Fin n → ℝ) (hu : dotProduct u u = 1) :
    coherence (Matrix.vecMulVec u u) h = ccs u h ^ 2 := by
  have hh : 0 ≤ dotProduct h h := by
    simp only [dotProduct]
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (h i))
  unfold coherence ccs
  rw [rank_one_mulVec, hu, Real.sqrt_one, one_mul, div_pow, Real.sq_sqrt hh]
  have e : dotProduct h (fun i => u i * dotProduct u h) = dotProduct u h ^ 2 := by
    simp only [dotProduct]
    rw [sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [e]

end Bridges.Correspondence.SpectralLocking
