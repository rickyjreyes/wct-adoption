import Mathlib
import WCT.Registry

/-! # Correspondence bridges: Balakrishnan, Dandoloff, Saxena, arXiv 2607.29623 v1,
"Quantum geometric potential induced conformational transitions in elastic helical nanoribbons"
(inventory: physics rank 30)

Item record: `Correspondence/papers/arXiv.2607.29623.json`. External objects are defined from
the paper's equations; the Reyes objects are SOL (`WCT.Registry.helixKappa`, `helixTau`,
`helixTurnLength`). -/

noncomputable section

namespace Bridges.Correspondence.HelicalRibbon

open WCT.Registry

/-! ## §3: the base helix -/

/-- §3: `κ₀ = 4π²R₀/(4π²R₀² + P₀²)` for radius `R₀`, pitch `P₀`. -/
def baseCurv (R0 P0 : ℝ) : ℝ := 4 * Real.pi ^ 2 * R0 / (4 * Real.pi ^ 2 * R0 ^ 2 + P0 ^ 2)

/-- §3: `τ₀ = 2πP₀/(4π²R₀² + P₀²)`. -/
def baseTors (R0 P0 : ℝ) : ℝ := 2 * Real.pi * P0 / (4 * Real.pi ^ 2 * R0 ^ 2 + P0 ^ 2)

/-- I02 bridge (EXACT with SOL helix): with `b = P₀/2π` the external `κ₀, τ₀` are the SOL
`κ = r/(r²+b²)`, `τ = b/(r²+b²)`. -/
theorem base_helix_is_sol (R0 P0 : ℝ) :
    baseCurv R0 P0 = helixKappa R0 (P0 / (2 * Real.pi)) ∧
      baseTors R0 P0 = helixTau R0 (P0 / (2 * Real.pi)) := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have key : R0 ^ 2 + (P0 / (2 * Real.pi)) ^ 2 = (4 * Real.pi ^ 2 * R0 ^ 2 + P0 ^ 2) / (4 * Real.pi ^ 2) := by
    field_simp; ring
  have e2 : P0 / (2 * Real.pi) * (4 * Real.pi ^ 2) = 2 * Real.pi * P0 := by
    field_simp; ring
  unfold baseCurv baseTors helixKappa helixTau
  rw [key]
  simp only [div_div_eq_mul_div]
  refine ⟨by ring, ?_⟩
  rw [e2]

/-- §3 and eq. (19): `κ² + τ² = 1/(r² + b²)`, the SOL identity `√(κ²+τ²) = 2π/L_turn`. -/
theorem sol_alpha_sq (r b : ℝ) :
    helixKappa r b ^ 2 + helixTau r b ^ 2 = (r ^ 2 + b ^ 2)⁻¹ := by
  unfold helixKappa helixTau
  rcases eq_or_ne (r ^ 2 + b ^ 2) 0 with h0 | h0
  · simp [h0]
  · field_simp
    ring

/-- Eq. (19), I13 bridge (EXACT with SOL helix): the ribbon length `L(q) = 2πq/√(κ₀²+τ₀²)` of
`q` full turns is `q` times the SOL turn length `2π√(r²+b²)`. -/
theorem ribbon_length_is_sol_turns (r b q : ℝ) (h : 0 < r ^ 2 + b ^ 2) :
    2 * Real.pi * q / Real.sqrt (helixKappa r b ^ 2 + helixTau r b ^ 2) =
      q * helixTurnLength r b := by
  rw [sol_alpha_sq r b, Real.sqrt_inv, div_inv_eq_mul]
  unfold helixTurnLength
  ring

/-- Eq. (19): `k_{n,q} = nπ/L(q) = (n/2q)√(κ₀² + τ₀²)`. -/
theorem wavenumber (n q α : ℝ) :
    n * Real.pi / (2 * Real.pi * q / α) = n / (2 * q) * α := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-! ## §4: fundamental forms and curvatures of the ribbon, eqs. (5)–(8) -/

/-- Eq. (5): `E(ξ, ζ₀) = (1 − κ₀ cos ζ₀ ξ)² + τ₀² ξ²` (with `F = 0`, `G = 1`). -/
def metricE (κ τ ζ ξ : ℝ) : ℝ := (1 - κ * Real.cos ζ * ξ) ^ 2 + τ ^ 2 * ξ ^ 2

/-- Eqs. (6)–(7): with `e = −κ₀ sin ζ₀ √E`, `f = τ₀/√E`, `g = 0`, `F = 0`, `G = 1`:
`K = (eg − f²)/(EG − F²) = −τ₀²/E²` and `M = (gE − 2fF + eG)/(2(EG − F²)) = −κ₀ sin ζ₀/(2√E)`. -/
theorem ribbon_curvatures (κ τ ζ E : ℝ) (hE : 0 < E) :
    ((-κ * Real.sin ζ * Real.sqrt E) * 0 - (τ / Real.sqrt E) ^ 2) / (E * 1 - 0 ^ 2) =
        -τ ^ 2 / E ^ 2 ∧
      (0 * E - 2 * (τ / Real.sqrt E) * 0 + (-κ * Real.sin ζ * Real.sqrt E) * 1) /
          (2 * (E * 1 - 0 ^ 2)) = -κ * Real.sin ζ / (2 * Real.sqrt E) := by
  have hs : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE.le
  have hs0 : Real.sqrt E ≠ 0 := (Real.sqrt_pos.mpr hE).ne'
  have hE0 : E ≠ 0 := hE.ne'
  have hf : (τ / Real.sqrt E) ^ 2 = τ ^ 2 / E := by rw [div_pow, hs]
  constructor
  · rw [hf]
    have h1 : E * 1 - (0:ℝ) ^ 2 ≠ 0 := by simp [hE0]
    have h2 : E ^ 2 ≠ 0 := pow_ne_zero 2 hE0
    rw [div_eq_div_iff h1 h2]
    have key : τ ^ 2 / E * E ^ 2 = τ ^ 2 * E := by
      rw [sq E, ← mul_assoc, div_mul_cancel₀ _ hE0]
    linear_combination (-1 : ℝ) * key
  · rw [show (0 * E - 2 * (τ / Real.sqrt E) * 0 + (-κ * Real.sin ζ * Real.sqrt E) * 1) =
        -κ * Real.sin ζ * Real.sqrt E by ring]
    have h1 : 2 * (E * 1 - 0 ^ 2) ≠ 0 := by simp [hE0]
    have h2 : 2 * Real.sqrt E ≠ 0 := mul_ne_zero two_ne_zero hs0
    rw [div_eq_div_iff h1 h2]
    linear_combination (-2 * κ * Real.sin ζ) * hs

/-- Text after (13): `2M² − K = κ₀² sin²ζ₀/(2E) + τ₀²/E²`. -/
theorem two_M_sq_sub_K (κ τ ζ E : ℝ) (hE : 0 ≤ E) :
    2 * (-κ * Real.sin ζ / (2 * Real.sqrt E)) ^ 2 - (-τ ^ 2 / E ^ 2) =
      κ ^ 2 * Real.sin ζ ^ 2 / (2 * E) + τ ^ 2 / E ^ 2 := by
  rcases eq_or_lt_of_le hE with h0 | hE'
  · rw [← h0]; simp
  have hs : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE
  simp only [div_pow, mul_pow, hs]
  have hE0 : E ≠ 0 := hE'.ne'
  field_simp
  ring

/-- Eq. (8): `k₁,₂ = M ± √(M² − K)` are the roots of `k² − 2Mk + K = 0`. -/
theorem principal_roots (M K : ℝ) (h : 0 ≤ M ^ 2 - K) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    (M + σ * Real.sqrt (M ^ 2 - K)) ^ 2 - 2 * M * (M + σ * Real.sqrt (M ^ 2 - K)) + K = 0 := by
  have hs : Real.sqrt (M ^ 2 - K) ^ 2 = M ^ 2 - K := Real.sq_sqrt h
  linear_combination (Real.sqrt (M ^ 2 - K)) ^ 2 * hσ + hs

/-- Eq. (7), remark: the ribbon is real-curved (`M² − K ≥ 0`) since `K = −τ₀²/E² ≤ 0`. -/
theorem ribbon_M_sq_sub_K_nonneg (M τ E : ℝ) : 0 ≤ M ^ 2 - (-τ ^ 2 / E ^ 2) := by
  have : 0 ≤ τ ^ 2 / E ^ 2 := by positivity
  rw [neg_div]
  nlinarith [sq_nonneg M]

/-! ## §5: anisotropic Canham energy, eqs. (9)–(10) -/

/-- Eq. (9)→(10) with `k₁ = M + √(M²−K)`, `k₂ = M − √(M²−K)`:
`½(D₁k₁² + D₂k₂²) = ½[(D₁+D₂)(2M² − K) + (D₁ − D₂)·2M√(M² − K)]`. -/
theorem anisotropic_canham (D1 D2 M K : ℝ) (h : 0 ≤ M ^ 2 - K) :
    (1 / 2) * (D1 * (M + Real.sqrt (M ^ 2 - K)) ^ 2 + D2 * (M - Real.sqrt (M ^ 2 - K)) ^ 2) =
      (1 / 2) * ((D1 + D2) * (2 * M ^ 2 - K) +
        (D1 - D2) * (2 * M * Real.sqrt (M ^ 2 - K))) := by
  have hs : Real.sqrt (M ^ 2 - K) ^ 2 = M ^ 2 - K := Real.sq_sqrt h
  linear_combination (1 / 2) * (D1 + D2) * hs

/-- Eq. (10) as printed has `|D₁ − D₂|` in place of `D₁ − D₂`; this differs from (9) whenever
`(D₁ − D₂)M√(M²−K) < 0`. Counterexample `D₁ = 1`, `D₂ = 2`, `M = 1`, `K = 0`: (9) gives `2`,
the printed (10) gives `4`. -/
theorem eq10_abs_counterexample :
    (1 / 2 : ℝ) * (1 * (1 + Real.sqrt (1 ^ 2 - 0)) ^ 2 + 2 * (1 - Real.sqrt (1 ^ 2 - 0)) ^ 2) ≠
      (1 / 2) * ((1 + 2) * (2 * 1 ^ 2 - 0) + |(1 : ℝ) - 2| * (2 * 1 * Real.sqrt (1 ^ 2 - 0))) := by
  norm_num

/-! ## §5–6: location of the extrema, eqs. (14)–(15), (25)–(26) -/

/-- `E` is a quadratic in `ξ` minimised at `ξ* = κ₀cos ζ₀/(κ₀²cos²ζ₀ + τ₀²)`:
`E(ξ) = E(ξ*) + (κ₀²cos²ζ₀ + τ₀²)(ξ − ξ*)²`. -/
theorem metricE_complete_square (κ τ ζ ξ : ℝ) :
    metricE κ τ ζ ξ =
      metricE κ τ ζ (κ * Real.cos ζ / (κ ^ 2 * Real.cos ζ ^ 2 + τ ^ 2)) +
        (κ ^ 2 * Real.cos ζ ^ 2 + τ ^ 2) *
          (ξ - κ * Real.cos ζ / (κ ^ 2 * Real.cos ζ ^ 2 + τ ^ 2)) ^ 2 := by
  rcases eq_or_ne (κ ^ 2 * Real.cos ζ ^ 2 + τ ^ 2) 0 with h0 | hA
  · have h1 : (κ * Real.cos ζ) ^ 2 = 0 := by nlinarith [sq_nonneg (κ * Real.cos ζ), sq_nonneg τ]
    have h2 : τ ^ 2 = 0 := by nlinarith [sq_nonneg (κ * Real.cos ζ), sq_nonneg τ]
    have hc : κ * Real.cos ζ = 0 := pow_eq_zero_iff two_ne_zero |>.mp h1
    have ht : τ = 0 := pow_eq_zero_iff two_ne_zero |>.mp h2
    unfold metricE
    rw [h0, hc, ht]
    first | ring | simp
  · unfold metricE
    field_simp
    ring

/-- Eq. (14): local elastic potential `κ₀² sin²ζ₀/(2E^{1/2}) + τ₀²/E^{3/2}` (up to `LdD₁`). -/
def elasticU (κ τ ζ E : ℝ) : ℝ :=
  κ ^ 2 * Real.sin ζ ^ 2 / (2 * Real.sqrt E) + τ ^ 2 / (E * Real.sqrt E)

/-- Eq. (25) bracket: `−[(1 − n²/q²)/E + (τ₀²/(κ₀²+τ₀²))/E²]` (up to `ħ²(κ₀²+τ₀²)/8m`). -/
def quantumU (a b E : ℝ) : ℝ := -(a / E + b / E ^ 2)

/-- The elastic potential decreases with `E`. -/
theorem elasticU_antitone (κ τ ζ E1 E2 : ℝ) (h1 : 0 < E1) (h12 : E1 ≤ E2) :
    elasticU κ τ ζ E2 ≤ elasticU κ τ ζ E1 := by
  unfold elasticU
  have s1 : 0 < Real.sqrt E1 := Real.sqrt_pos.mpr h1
  have s12 : Real.sqrt E1 ≤ Real.sqrt E2 := Real.sqrt_le_sqrt h12
  have p1 : 0 < E1 * Real.sqrt E1 := mul_pos h1 s1
  have p12 : E1 * Real.sqrt E1 ≤ E2 * Real.sqrt E2 :=
    mul_le_mul h12 s12 s1.le (by linarith)
  have hA : 0 ≤ κ ^ 2 * Real.sin ζ ^ 2 := by positivity
  have hB : 0 ≤ τ ^ 2 := by positivity
  have t1 : κ ^ 2 * Real.sin ζ ^ 2 / (2 * Real.sqrt E2) ≤ κ ^ 2 * Real.sin ζ ^ 2 / (2 * Real.sqrt E1) :=
    div_le_div_of_nonneg_left hA (by linarith) (by linarith)
  have t2 : τ ^ 2 / (E2 * Real.sqrt E2) ≤ τ ^ 2 / (E1 * Real.sqrt E1) :=
    div_le_div_of_nonneg_left hB p1 p12
  linarith

/-- For `n ≤ q` (`a = 1 − n²/q² ≥ 0`) the quantum geometric potential increases with `E`. -/
theorem quantumU_monotone (a b E1 E2 : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : 0 < E1)
    (h12 : E1 ≤ E2) : quantumU a b E1 ≤ quantumU a b E2 := by
  unfold quantumU
  have t1 : a / E2 ≤ a / E1 := div_le_div_of_nonneg_left ha h1 h12
  have t2 : b / E2 ^ 2 ≤ b / E1 ^ 2 :=
    div_le_div_of_nonneg_left hb (pow_pos h1 2) (by nlinarith)
  linarith

/-- Eqs. (15) and (26): at `ξ* = κ₀cos ζ₀/(κ₀²cos²ζ₀ + τ₀²)` the elastic potential is
maximal and (for `n ≤ q`) the quantum geometric potential is minimal, the same point for every
conformation `ζ₀` (the paper's "intriguing" coincidence follows because both are monotone
functions of `E` alone). -/
theorem common_extremum (κ τ ζ a b ξ : ℝ) (hτ : τ ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    elasticU κ τ ζ (metricE κ τ ζ ξ) ≤
        elasticU κ τ ζ (metricE κ τ ζ (κ * Real.cos ζ / (κ ^ 2 * Real.cos ζ ^ 2 + τ ^ 2))) ∧
      quantumU a b (metricE κ τ ζ (κ * Real.cos ζ / (κ ^ 2 * Real.cos ζ ^ 2 + τ ^ 2))) ≤
        quantumU a b (metricE κ τ ζ ξ) := by
  have hA : 0 < κ ^ 2 * Real.cos ζ ^ 2 + τ ^ 2 := by positivity
  have hsq := metricE_complete_square κ τ ζ ξ
  generalize κ * Real.cos ζ / (κ ^ 2 * Real.cos ζ ^ 2 + τ ^ 2) = ξs at hsq ⊢
  have hle : metricE κ τ ζ ξs ≤ metricE κ τ ζ ξ := by
    rw [hsq]; have := mul_nonneg hA.le (sq_nonneg (ξ - ξs)); linarith
  have hpos : 0 < metricE κ τ ζ ξs := by
    unfold metricE
    by_cases hξ : ξs = 0
    · rw [hξ]; norm_num
    · have : 0 < τ ^ 2 * ξs ^ 2 := by positivity
      nlinarith [sq_nonneg (1 - κ * Real.cos ζ * ξs)]
  exact ⟨elasticU_antitone κ τ ζ _ _ hpos hle, quantumU_monotone a b _ _ ha hb hpos hle⟩

/-! ## §6: the quantum geometric potential, eqs. (18), (21) → (23) -/

/-- Eqs. (21) → (23): with `E = 1 − 2cξ + Aξ²` (`c = κ₀cos ζ₀`, `A = c² + τ₀²`),
`E_ξ = 2Aξ − 2c`, `E_ξξ = 2A` and `k² = (n²/4q²)(κ₀²+τ₀²)`, the bracket of (21) equals
`¼[(κ₀²+τ₀²)(1 − n²/q²)/E + τ₀²/E²]`, so (21) reduces to (23) exactly. -/
theorem eq23_from_eq21 (κ τ ζ ξ n q c A E Ex Exx k2 : ℝ)
    (hc : c = κ * Real.cos ζ) (hA : A = c ^ 2 + τ ^ 2) (hEd : E = (1 - c * ξ) ^ 2 + τ ^ 2 * ξ ^ 2)
    (hEx : Ex = 2 * A * ξ - 2 * c) (hExx : Exx = 2 * A)
    (hk : k2 = n ^ 2 / (4 * q ^ 2) * (κ ^ 2 + τ ^ 2)) :
    3 * Ex ^ 2 / (16 * E ^ 2) - Exx / (4 * E) + κ ^ 2 * Real.sin ζ ^ 2 / (4 * E) + τ ^ 2 / E ^ 2
        - k2 / E =
      (1 / 4) * ((κ ^ 2 + τ ^ 2) * (1 - n ^ 2 / q ^ 2) / E + τ ^ 2 / E ^ 2) := by
  have hsc : Real.sin ζ ^ 2 = 1 - Real.cos ζ ^ 2 := by rw [← Real.sin_sq_add_cos_sq ζ]; ring
  have hk' : k2 = n ^ 2 / q ^ 2 / 4 * (κ ^ 2 + τ ^ 2) := by rw [hk]; ring
  generalize n ^ 2 / q ^ 2 = t at hk' ⊢
  subst hEx hExx hk'
  rw [hsc]
  rcases eq_or_ne E 0 with h0 | hE
  · rw [h0]; simp
  · field_simp
    rw [hEd, hA, hc]
    ring

/-! ## §7: total potential, eqs. (29)–(32) -/

/-- Eqs. (29)–(32): dividing (29) by `D₁Ld(κ₀²+τ₀²)` gives (31) with
`R_H = ħ²/(8mLdD₁)`. -/
theorem total_potential_normalisation (hbar m L d D1 κ τ ζ E a : ℝ) (hm : m ≠ 0) (hL : L ≠ 0)
    (hd : d ≠ 0) (hD : D1 ≠ 0) (hα : κ ^ 2 + τ ^ 2 ≠ 0) (hE : 0 < E) :
    (-(hbar ^ 2 * (κ ^ 2 + τ ^ 2) / (8 * m)) * (a / E + (τ ^ 2 / (κ ^ 2 + τ ^ 2)) / E ^ 2) +
        D1 * L * d * elasticU κ τ ζ E) =
      D1 * L * d * (κ ^ 2 + τ ^ 2) *
        ((κ ^ 2 * Real.sin ζ ^ 2 / (κ ^ 2 + τ ^ 2)) / (2 * Real.sqrt E) +
          (τ ^ 2 / (κ ^ 2 + τ ^ 2)) / (E * Real.sqrt E) -
          hbar ^ 2 / (8 * m * L * d * D1) * (a / E + (τ ^ 2 / (κ ^ 2 + τ ^ 2)) / E ^ 2)) := by
  unfold elasticU
  have hs : Real.sqrt E ≠ 0 := (Real.sqrt_pos.mpr hE).ne'
  have hE0 : E ≠ 0 := hE.ne'
  field_simp
  ring

end Bridges.Correspondence.HelicalRibbon
