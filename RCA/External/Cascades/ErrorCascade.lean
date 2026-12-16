import Mathlib

/-! # Y. Xie, C. Zhu, X. Zhang, T. Zhu, D. Ye, M. Qi, H. Chen, W. Zhou, "From Spark to Fire:
Modeling and Mitigating Error Cascades in LLM-Based Multi-Agent Collaboration",
arXiv 2603.04474 v1 (2026-03-04). Inventory internal id 319, display rank 19.

Source equations (v1 full text, §II.B):
* one-step evolution `sᵢ(t+1) = (1 − δ) sᵢ(t) + (1 − sᵢ(t)) fᵢ`;
* product-form infection `fᵢ^prod = 1 − ∏_{j∈N(i)} (1 − β aᵢⱼ sⱼ)`;
* linearisation `1 − ∏(1 − β aᵢⱼ sⱼ) ≈ β Σ aᵢⱼ sⱼ`, so `s(t+1) ≈ ((1 − δ) I + β A) s(t)`;
* growth factor `(1 − δ) + β ρ(A)`; amplification iff `β ρ(A) > δ`; risk `R ≈ β ρ(A)/δ`.

This module proves what the source states as an approximation:
* the linearisation is a one-sided bound, `f^prod ≤ β Σ aᵢⱼ sⱼ` (`one_sub_prod_le_sum`);
* the nonlinear state stays in `[0, 1]` (`update_mem_unit`);
* the eigenmode growth law of the linear system holds exactly (`linearStep_iterate_eigen`);
* the two forms of the amplification criterion are equivalent (`amplification_iff`).
-/

namespace RCA.External.Cascades.ErrorCascade

open Finset Matrix

/-- Product-form infection on a finite in-neighbourhood, with `xⱼ = β aᵢⱼ sⱼ`. -/
noncomputable def fprod {ι : Type*} (s : Finset ι) (x : ι → ℝ) : ℝ := 1 - ∏ j ∈ s, (1 - x j)

/-- One-step evolution of agent `i`. -/
noncomputable def update (δ si f : ℝ) : ℝ := (1 - δ) * si + (1 - si) * f

/-- The linearisation is an upper bound: `1 − ∏(1 − xⱼ) ≤ Σ xⱼ` for `xⱼ ∈ [0, 1]`. -/
theorem one_sub_prod_le_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ 1) : fprod s x ≤ ∑ i ∈ s, x i := by
  classical
  unfold fprod
  revert h0 h1
  induction s using Finset.induction_on with
  | empty => intro _ _; simp
  | @insert a t ha ih =>
    intro h0 h1
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have h0t : ∀ i ∈ t, 0 ≤ x i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have h1t : ∀ i ∈ t, x i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hP0 : 0 ≤ ∏ i ∈ t, (1 - x i) :=
      Finset.prod_nonneg (fun i hi => by linarith [h1t i hi])
    have hP1 : ∏ i ∈ t, (1 - x i) ≤ 1 :=
      Finset.prod_le_one (fun i hi => by linarith [h1t i hi]) (fun i hi => by linarith [h0t i hi])
    have hih := ih h0t h1t
    have ha0 := h0 a (Finset.mem_insert_self a t)
    nlinarith

/-- Product-form infection is a probability: `0 ≤ f^prod ≤ 1` for `xⱼ ∈ [0, 1]`. -/
theorem fprod_mem_unit {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ 1) : 0 ≤ fprod s x ∧ fprod s x ≤ 1 := by
  unfold fprod
  have hP0 : 0 ≤ ∏ i ∈ s, (1 - x i) := Finset.prod_nonneg (fun i hi => by linarith [h1 i hi])
  have hP1 : ∏ i ∈ s, (1 - x i) ≤ 1 :=
    Finset.prod_le_one (fun i hi => by linarith [h1 i hi]) (fun i hi => by linarith [h0 i hi])
  constructor <;> linarith

/-- Saturation: the nonlinear state stays in `[0, 1]`. -/
theorem update_mem_unit (δ si f : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hs0 : 0 ≤ si) (hs1 : si ≤ 1)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) : 0 ≤ update δ si f ∧ update δ si f ≤ 1 := by
  unfold update
  constructor
  · have : 0 ≤ (1 - δ) * si := mul_nonneg (by linarith) hs0
    have : 0 ≤ (1 - si) * f := mul_nonneg (by linarith) hf0
    linarith
  · nlinarith [mul_nonneg hδ0 hs0, mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hf1)]

/-- The nonlinear step is bounded by the linearised step. -/
theorem update_le_linear (δ si f lin : ℝ) (hs0 : 0 ≤ si) (hf0 : 0 ≤ f)
    (hlin : f ≤ lin) : update δ si f ≤ (1 - δ) * si + lin := by
  unfold update
  nlinarith [mul_nonneg hs0 hf0]

/-- Linearised step `s ↦ (1 − δ) s + β A s`. -/
noncomputable def linearStep {n : ℕ} (δ β : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) : Fin n → ℝ :=
  (1 - δ) • s + β • (A *ᵥ s)

theorem linearStep_smul {n : ℕ} (δ β c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    linearStep δ β A (c • s) = c • linearStep δ β A s := by
  ext i
  simp only [linearStep, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- On an eigenvector `A v = λ v` the linear step multiplies by `(1 − δ) + βλ`. -/
theorem linearStep_eigen {n : ℕ} (δ β lam : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (hv : A *ᵥ v = lam • v) : linearStep δ β A v = ((1 - δ) + β * lam) • v := by
  unfold linearStep
  rw [hv, smul_smul, ← add_smul]

/-- Exact growth law of the linear system along an eigenmode: `L^t v = ((1 − δ) + βλ)^t v`. -/
theorem linearStep_iterate_eigen {n : ℕ} (δ β lam : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (hv : A *ᵥ v = lam • v) (t : ℕ) :
    (linearStep δ β A)^[t] v = ((1 - δ) + β * lam) ^ t • v := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, linearStep_smul, linearStep_eigen δ β lam A v hv,
      smul_smul, pow_succ]

/-- The two forms of the amplification criterion: growth factor `> 1` iff `βλ > δ` iff
`βλ/δ > 1` (for `δ > 0`). -/
theorem amplification_iff (δ β lam : ℝ) (hδ : 0 < δ) :
    (1 < (1 - δ) + β * lam ↔ δ < β * lam) ∧ (δ < β * lam ↔ 1 < β * lam / δ) := by
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, ?_⟩
  rw [one_lt_div hδ]

/-- Nonvacuity: a two-agent mutual graph has eigenvector `(1, 1)` with eigenvalue `1`. -/
theorem mutual_pair_eigen :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 1] = (1 : ℝ) • ![1, 1] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

end RCA.External.Cascades.ErrorCascade
