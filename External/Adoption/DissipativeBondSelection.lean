import Mathlib

/-! # Tao, Wang, Li, Hou, Jiang, Pan, "Dissipation-tunable extended and
localized steady states in a non-disordered lattice", arXiv 2608.19694 v1 (20 Aug 2026)

Identity (reconciled 2026-12-15): permanent identifier `10.48550/arXiv.2608.19694`;
inventory internal id 49; displayed physics ledger rank 43. The fifth pass filed this paper
as requested case #49; that was an identity error (requested #49 is a different paper; see
`Papers/IdentityReconciliation.md`). The mathematics below is valid for this paper; no
adoption conclusion is drawn in this module.

Source equations (full v1 text read):
* eq. (2) hopping `t_j = t` (`j ≠ κN`), `t_{κN} = ((κ+1)/κ)^β t`; eq. (3)
  `E ψ_j = t_j ψ_{j+1} + t_{j−1} ψ_{j−1}`; surface BIC `ψ_j = A_j sin(j k_σ)`,
  `k_σ = πσ/N`, `A_j = 𝒩 κ^{−β}` on block `κ`, with `E_σ = −2t cos k_σ`;
* eq. (8) jump operator `O_j = (c†_j + e^{iα} c†_{j+l})(c_j − e^{iα} c_{j+l})`.

Results:
* `bic_block_matching`: the block amplitudes `κ^{−β}` satisfy eq. (3) at every modulated
  site. The BIC construction is correct.
* `bulk_eigenvalue` and `printed_energy_sign_counterexample`: `sin(jk)` has eigenvalue
  `+2t cos k` for eq. (3); the printed `E_σ = −2t cos k_σ` pairs the amplitude with the wrong
  sign. The energy *set* is unaffected (`k ↦ π − k`).
* `alpha0_antisymmetric_not_annihilated`, `alpha0_symmetric_annihilated`: the source states
  that for `α = 0` "the annihilation factor `(c_j − c_{j+l})` vanishes on the antisymmetric
  mode". It vanishes on the symmetric mode, which is why the symmetric mode is dark.
* `target_dark_iff`: the creation profile `(1, e^{iα})` is dark iff `α ∈ πℤ`. For other
  `α` the single-bond dark state is `(e^{iα}, 1)` (`dark_state`), with relative phase `−α`.
  So "the phase α selects the target coherence pattern" holds only for `α ∈ {0, π}`,
  the values the paper computes.
-/

namespace External.Adoption.DissipativeBondSelection

open Complex

/-- Annihilation factor `c_j − e^{iα} c_{j+l}` on a single-particle pair `(ψ_j, ψ_{j+l})`. -/
noncomputable def ann (α : ℝ) (ψ : ℂ × ℂ) : ℂ := ψ.1 - exp (α * I) * ψ.2

/-- Creation profile `c†_j + e^{iα} c†_{j+l}`. -/
noncomputable def target (α : ℝ) : ℂ × ℂ := (1, exp (α * I))

/-- Single-particle action of the jump operator (8). -/
noncomputable def jump (α : ℝ) (ψ : ℂ × ℂ) : ℂ × ℂ := (ann α ψ * 1, ann α ψ * exp (α * I))

theorem jump_eq_zero_iff (α : ℝ) (ψ : ℂ × ℂ) : jump α ψ = 0 ↔ ann α ψ = 0 := by
  constructor
  · intro h
    have := congrArg Prod.fst h
    simpa [jump] using this
  · intro h
    simp [jump, h]

theorem alpha0_antisymmetric_not_annihilated : ann 0 (1, -1) = 2 := by
  norm_num [ann]

theorem alpha0_symmetric_annihilated : ann 0 (1, 1) = 0 := by
  simp [ann]

theorem dark_state (α : ℝ) : ann α (exp (α * I), 1) = 0 := by
  simp [ann]

theorem target_ann (α : ℝ) : ann α (target α) = 1 - exp (α * I) ^ 2 := by
  show (1 : ℂ) - exp (α * I) * exp (α * I) = _
  ring

theorem sq_exp_eq_one_iff (α : ℝ) : exp (α * I) ^ 2 = 1 ↔ ∃ n : ℤ, α = n * Real.pi := by
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    push_cast at hn
    have h2 : ((α : ℂ) - n * Real.pi) * (2 * I) = 0 := by linear_combination hn
    rcases mul_eq_zero.mp h2 with h | h
    · have h3 : (α : ℂ) = ((n * Real.pi : ℝ) : ℂ) := by
        push_cast; exact sub_eq_zero.mp h
      exact_mod_cast h3
    · simp at h
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

theorem target_dark_iff (α : ℝ) : ann α (target α) = 0 ↔ ∃ n : ℤ, α = n * Real.pi := by
  rw [target_ann, ← sq_exp_eq_one_iff]
  constructor
  · intro h; linear_combination -h
  · intro h; linear_combination -h

/-- Generic phases: the creation profile is not dark (e.g. `α = π/2`). -/
theorem target_not_dark_half_pi : ann (Real.pi / 2) (target (Real.pi / 2)) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (target_dark_iff _).mp h
  have h1 : ((2 * n - 1 : ℤ) : ℝ) * Real.pi = 0 := by push_cast; linarith
  rcases mul_eq_zero.mp h1 with h2 | h2
  · have h3 : (2 * n - 1 : ℤ) = 0 := by exact_mod_cast h2
    omega
  · exact Real.pi_ne_zero h2

/-- Eq. (3) in the uniform region: `sin(jk)` has eigenvalue `2t cos k`. -/
theorem bulk_eigenvalue (t k x : ℝ) :
    t * Real.sin (x + k) + t * Real.sin (x - k) = 2 * t * Real.cos k * Real.sin x := by
  rw [Real.sin_add, Real.sin_sub]; ring

/-- The printed energy `−2t cos k` does not satisfy eq. (3) for `ψ_j = sin(jk)`
(`t = 1`, `k = π/2`, `j = 1`: the printed value is `0`, eq. (3) gives `t sin π + t sin 0 = 0`
— so use `k = π/3`: `E ψ₁ = −sin(π/3)` but the right side is `sin(2π/3) + sin 0`). -/
theorem printed_energy_sign_counterexample :
    (-2 * 1 * Real.cos (Real.pi / 3)) * Real.sin (Real.pi / 3)
      ≠ 1 * Real.sin (Real.pi / 3 + Real.pi / 3) + 1 * Real.sin (Real.pi / 3 - Real.pi / 3) := by
  rw [bulk_eigenvalue 1 (Real.pi / 3) (Real.pi / 3)]
  have hs : 0 < Real.sin (Real.pi / 3) := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_pos]
  rw [Real.cos_pi_div_three]
  intro h; nlinarith

/-- Block matching at a modulated site `j = κN`: with `ψ_{κN} = 0` (`sin x = 0`), eq. (3)
reads `t_{κN} ψ_{κN+1} + t ψ_{κN−1} = 0`, and the amplitudes `κ^{−β}` satisfy it. -/
theorem bic_block_matching (t β κ k x : ℝ) (hκ : 0 < κ) (hx : Real.sin x = 0) :
    ((κ + 1) / κ) ^ β * t * ((κ + 1) ^ (-β) * Real.sin (x + k))
      + t * (κ ^ (-β) * Real.sin (x - k)) = 0 := by
  have hκ1 : 0 < κ + 1 := by linarith
  have key : ((κ + 1) / κ) ^ β * (κ + 1) ^ (-β) = κ ^ (-β) := by
    rw [Real.div_rpow hκ1.le hκ.le, Real.rpow_neg hκ1.le, Real.rpow_neg hκ.le]
    have h1 : (κ + 1) ^ β ≠ 0 := (Real.rpow_pos_of_pos hκ1 β).ne'
    have h2 : κ ^ β ≠ 0 := (Real.rpow_pos_of_pos hκ β).ne'
    first | (field_simp; done) | (field_simp; ring)
  rw [Real.sin_add, Real.sin_sub, hx]
  have e : ((κ + 1) / κ) ^ β * t * ((κ + 1) ^ (-β) * (0 * Real.cos k + Real.cos x * Real.sin k))
      = t * (((κ + 1) / κ) ^ β * (κ + 1) ^ (-β)) * (Real.cos x * Real.sin k) := by ring
  rw [e, key]; ring

end External.Adoption.DissipativeBondSelection
