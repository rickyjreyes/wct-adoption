import Mathlib

/-! # R. Castagna, "Local Sources of Phase Curvature and Rigidity in Finite
Quantum Matter", arXiv 2512.21940 v1 (26 Dec 2025)

Identity (reconciled 2026-12-15): permanent identifier `10.48550/arXiv.2512.21940`;
inventory internal id 56; displayed physics ledger rank 49. The fifth pass filed this paper
as requested case #56; that was an identity error (requested #56 is a different paper; see
`Papers/IdentityReconciliation.md`). This paper is the correct record for requested rank
#49. The mathematics below is valid for this paper; no adoption conclusion is drawn in this
module.

Source equations (full v1 text read): eq. (4) `ΔE ≃ ½ Σ δ_i K_ij δ_j`; eq. (5)
`K_ij = K δ_ij − α²t₀² χ_ij`; eq. (7) `R ≡ K_jj = K − α²t₀² χ_loc`; eq. (8)
`χ_loc ≃ −[E₀(+ϵ) + E₀(−ϵ) − 2E₀(0)]/(t₀ϵ)²`; Fig. 1 caption `χ_loc ≡ −∂²_δ E₀|_{δ=0}`
with `t_j = t₀(1+δ)`.

Results:
* `second_difference_exact`: the finite difference (8) returns `−2c/t₀²` for a quadratic
  `E₀(ϵ) = e + bϵ + cϵ²`, i.e. `−∂²E₀/∂t_j²`. Fig. 1's `−∂²_δE₀` equals `t₀² χ_loc`, so the
  caption and eq. (8) differ by the factor `t₀²`; in units `t₀ = 1` they agree.
* `diagonal_rigidity_not_stability`: the paper reads `R → 0` as the onset of
  nonuniform distortion. A positive diagonal stiffness `R = K_jj > 0` does not make the
  quadratic form (4) positive. The instability criterion is the lowest eigenvalue of `K`,
  which is `≤ R` (`min_le_diagonal`).
-/

namespace External.Adoption.PhaseRigidity

open BigOperators

theorem second_difference_exact (e b c t0 eps : ℝ) (he : eps ≠ 0) :
    -(((e + b * eps + c * eps ^ 2) + (e + b * (-eps) + c * (-eps) ^ 2) - 2 * e) / (t0 * eps) ^ 2)
      = -2 * c / t0 ^ 2 := by
  by_cases ht : t0 = 0
  · subst ht; simp
  · field_simp; ring

/-- A symmetric stiffness kernel with positive diagonal (`R = 1`) but an unstable
direction (uniform distortion `δ = (1,1)`). -/
theorem diagonal_rigidity_not_stability :
    ∃ (K : Fin 2 → Fin 2 → ℝ) (δ : Fin 2 → ℝ),
      (∀ i, 0 < K i i) ∧ (∀ i j, K i j = K j i) ∧ ∑ i, ∑ j, δ i * K i j * δ j < 0 := by
  refine ⟨fun i j => if i = j then 1 else -2, fun _ => 1, ?_, ?_, ?_⟩
  · intro i; simp
  · intro i j
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]
  · norm_num [Fin.sum_univ_two]

/-- The quadratic form along a unit coordinate direction is the diagonal entry, so the
infimum over unit directions is at most `R`. -/
theorem min_le_diagonal {n : ℕ} (K : Fin n → Fin n → ℝ) (j : Fin n) :
    ∑ i, ∑ k, (Pi.single j (1:ℝ) : Fin n → ℝ) i * K i k * (Pi.single j (1:ℝ) : Fin n → ℝ) k
      = K j j := by
  simp [Pi.single_apply]

end External.Adoption.PhaseRigidity
