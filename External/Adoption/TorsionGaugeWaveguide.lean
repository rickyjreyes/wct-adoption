import Mathlib

/-! # X.-Y. Hou, X. Gao, H. Guo, "Torsion-induced gauge structure in curved quantum
waveguides", arXiv 2606.03725 v1 (2 Jun 2026), v2 (2 Sep 2026); Phys. Rev. A 114, 022216,
doi 10.1103/sr2d-dlh6

Identity: permanent identifier `10.48550/arXiv.2606.03725` (journal version
`10.1103/sr2d-dlh6`); inventory internal id 12; displayed physics ledger rank 11 (requested case
#11 of the original fifteen). Inventory related claim: WCT-MASS-002. No adoption conclusion is
drawn in this module.

Source equations (full v1 and v2 text read; the equations below are the same in both):
eq. (1) Frenet–Serret; eq. (7) normal-bundle connection `ω = −iτσ_y ds`; eq. (16) scalar
thin-layer Hamiltonian `−(ħ²/2m)∂²_s − ħ²κ²/(8m)` (da Costa); eq. (28) `A_s = ħτσ_y`;
eq. (31) `H_eff = (1/2m)(−iħ∂_s − A_s)² − ħ²κ²/(8m)`; eqs. (33)–(34) the helix
`r(s) = (R cos(s/ρ), R sin(s/ρ), Ps/(2πρ))`, `ρ = √(R² + (P/2π)²)`, `κ = R/ρ²`,
`τ = (P/2π)/ρ²`; eq. (37) `E_±(k) = (ħ²/2m)(k ∓ τ)² − ħ²κ²/(8m)`.

Results (units `ħ²/2m = 1`, so `ħ²κ²/8m = κ²/4`):
* `helix_unit_speed`, `helix_sigma`: the helix (33) is unit speed, and
  `κ² + τ² = 1/ρ²`.
* `branch_minimum`: `E_+(k) = (k − τ)² − κ²/4` is minimized at `k = τ`, with value `−κ²/4`.

Comparison with WCT MASS-002 (Reyes, "Rest Energy from Density-Weighted Loop Curvature",
2025-11-14, eqs. (3.2)–(3.3), (11.2)): the WCT scalar of a curve is `σ = √(κ² + τ²)` and under
lock the phase gradient is `∂_sφ = σ + α/w`, giving `k_eff = ⟨σ⟩_w`. For the helix, `σ = 1/ρ`.
* `ground_energy_not_function_of_sigma`: the minimal branch energy `−κ²/4` is not a function of
  `σ`; two curves with equal `σ` (`(κ,τ) = (1,0)` and `(0,1)`) have different minima.
* `locked_wavenumber_is_torsion`: the external minimizing wavenumber is `τ`; it equals WCT's
  `σ = √(κ²+τ²)` (for `τ ≥ 0`) iff `κ = 0`. The two frameworks assign different geometric
  wavenumbers to the same curve whenever it bends.
Both papers build on the Frenet pair `(κ, τ)`, which is pre-WCT differential geometry
(Frenet 1847, Serret 1851); the thin-layer potential is da Costa (1981), cited by the paper.
-/

namespace External.Adoption.TorsionGaugeWaveguide

/-- Eq. (33) is unit speed: `(R/ρ)² + (c/ρ)² = 1` with `c = P/2π`, `ρ² = R² + c²`. -/
theorem helix_unit_speed (R c ρ : ℝ) (hρ : ρ ≠ 0) (h : ρ ^ 2 = R ^ 2 + c ^ 2) :
    (R / ρ) ^ 2 + (c / ρ) ^ 2 = 1 := by
  rw [div_pow, div_pow, ← add_div, ← h]
  exact div_self (pow_ne_zero 2 hρ)

/-- Eq. (34): `κ² + τ² = 1/ρ²` for the helix. -/
theorem helix_sigma (R c ρ : ℝ) (hρ : ρ ≠ 0) (h : ρ ^ 2 = R ^ 2 + c ^ 2) :
    (R / ρ ^ 2) ^ 2 + (c / ρ ^ 2) ^ 2 = 1 / ρ ^ 2 := by
  have h2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
  rw [div_pow, div_pow, ← add_div, ← h]
  field_simp
  ring

/-- Eq. (37), upper branch: `(k − τ)² − κ²/4 ≥ −κ²/4`, with equality at `k = τ`. -/
theorem branch_minimum (κ τ k : ℝ) :
    (τ - τ) ^ 2 - κ ^ 2 / 4 = -(κ ^ 2 / 4) ∧ -(κ ^ 2 / 4) ≤ (k - τ) ^ 2 - κ ^ 2 / 4 := by
  constructor
  · ring
  · nlinarith [sq_nonneg (k - τ)]

/-- The minimal branch energy is not a function of `σ² = κ² + τ²`. -/
theorem ground_energy_not_function_of_sigma :
    ∃ κ₁ τ₁ κ₂ τ₂ : ℝ, κ₁ ^ 2 + τ₁ ^ 2 = κ₂ ^ 2 + τ₂ ^ 2 ∧
      -(κ₁ ^ 2 / 4) ≠ -(κ₂ ^ 2 / 4) :=
  ⟨1, 0, 0, 1, by norm_num, by norm_num⟩

/-- The external locked wavenumber `τ` equals WCT's `σ = √(κ² + τ²)` iff `κ = 0`
(for `τ ≥ 0`). -/
theorem locked_wavenumber_is_torsion (κ τ : ℝ) (hτ : 0 ≤ τ) :
    τ = Real.sqrt (κ ^ 2 + τ ^ 2) ↔ κ = 0 := by
  constructor
  · intro h
    have h2 : τ ^ 2 = κ ^ 2 + τ ^ 2 := by
      conv_lhs => rw [h]
      exact Real.sq_sqrt (by positivity)
    have : κ ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  · rintro rfl
    simp [Real.sqrt_sq hτ, abs_of_nonneg hτ]

end External.Adoption.TorsionGaugeWaveguide
