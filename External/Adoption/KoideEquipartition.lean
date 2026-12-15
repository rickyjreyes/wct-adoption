import Mathlib

/-! # O. Rousselle, "Effective flavor interaction for the charged-lepton mass hierarchy and the
Koide relation", arXiv 2608.19277 v1 (18 Aug 2026, titled "On the Flavor Yukawa coupling for
the Lepton Mass Hierarchy and the Koide Relation"), v2 (10 Sep 2026), v3 (26 Oct 2026)

Identity: permanent identifier `10.48550/arXiv.2608.19277`; inventory internal id 24;
displayed physics ledger rank 23 (requested case #23 of the original fifteen). The inventory
record has **no related WCT claim** (`related_claim: null`). The comparison below uses
WCT-KOIDE-001 (Reyes, "Wave Confinement Theory Predicts the Koide Mass Relation", dated
2025-12-10, zenodo 10.5281/zenodo.17887562; text read from `geometry_of_resonance` commit
f925c77). That claim is the one the inventory attaches to other Koide records. Its use here is
an inference of this audit, not an inventory assignment. No adoption conclusion is drawn.

Source equations (v3 read in full; v1, v2 read for the history): eq. (6)
`I₍₀₎ = Tr Φ₍₀₎²`, `I₍₈₎ = Tr Φ₍₈₎²`; eqs. (8)–(10) stationarity
`−μ² + κ(I₀ + I₈) ± κ'(I₀ − I₈) = 0` ⇒ `I₀ = I₈ = μ²/(2κ)`; eq. (13)
`Σλ_k² = (2/3)(Σλ_k)²`; eq. (16) `m_k ∝ λ_k²`; eq. (18) `Q = Σm_k/(Σ√m_k)² = 2/3`.
v1 additionally fixed `θ_F = −2/9` by a "topological action phase". v3 calls `θ_F ≈ 2/9`
phenomenological and drops the claim to derive it.

Results:
* `stationary_equipartition`: eqs. (8)–(9) ⇒ eq. (10).
* `equipartition_iff_sum_rule`: `I₀ = I₈` (for the diagonal VEV, `I₀ = (Σλ)²/3`,
  `I₈ = Σλ² − (Σλ)²/3`) ⇔ eq. (13).
* `sum_rule_gives_koide`: eq. (13) with `λ_k ≥ 0` and `√m_k = λ_k` gives `Q = 2/3`.
* `sign_condition_needed` (gap in eq. (18)): eq. (13) does **not** give `Q = 2/3` when some
  `λ_k < 0`, because `√m_k = |λ_k|`. The paper's parametrization (12) admits negative `λ_k`
  (`1 + √2 cos φ < 0` for `cos φ < −1/√2`). The fitted lepton phases happen to give positive
  values, but "automatically leads to the Koide relation" needs the sign condition.

Comparison with WCT-KOIDE-001: WCT eq. (2) `Q = 1/(3cos²θ)` (θ the angle between
`(√m_k)` and `(1,1,1)`), curvature harmonic `K(s)² = 2s/(2s+1)`, identification
`cos θ = K(s)`, `Q(s) = (2s+1)/(6s)`.
* `wct_spin_half`: `K(1/2)² = 1/2` and `Q(1/2) = 2/3`.
* `equipartition_iff_cos_sq_half`: with `cos²θ = (Σλ)²/(3Σλ²)`, the external equipartition
  `I₀ = I₈` is equivalent to `cos²θ = 1/2 = K(1/2)²`. The two papers' final conditions are
  mathematically the same statement. The statement predates both: the 45° form is
  R. Foot (1994), and singlet–octet equality from a U(3) family potential is Y. Koide's own
  model (cited by the paper as ref. [4]).
-/

namespace External.Adoption.KoideEquipartition

/-- Eqs. (8)–(9) ⇒ eq. (10). -/
theorem stationary_equipartition (μ2 κ κ' I0 I8 : ℝ) (hκ : κ ≠ 0) (hκ' : κ' ≠ 0)
    (h8 : -μ2 + κ * (I0 + I8) + κ' * (I0 - I8) = 0)
    (h9 : -μ2 + κ * (I0 + I8) - κ' * (I0 - I8) = 0) :
    I0 = I8 ∧ I0 = μ2 / (2 * κ) := by
  have hd : κ' * (I0 - I8) = 0 := by linarith
  have he : I0 = I8 := by
    have := (mul_eq_zero.mp hd).resolve_left hκ'
    linarith
  refine ⟨he, ?_⟩
  subst he
  rw [eq_div_iff (mul_ne_zero two_ne_zero hκ)]
  linear_combination h8

/-- `I₀ = I₈` ⇔ eq. (13), with `S = Σλ`, `N = Σλ²`. -/
theorem equipartition_iff_sum_rule (S N : ℝ) :
    S ^ 2 / 3 = N - S ^ 2 / 3 ↔ N = 2 / 3 * S ^ 2 := by
  constructor <;> intro h <;> linarith

/-- Eq. (13) with nonnegative `λ_k = √m_k` gives `Q = 2/3`. -/
theorem sum_rule_gives_koide (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hS : a + b + c ≠ 0) (h : a ^ 2 + b ^ 2 + c ^ 2 = 2 / 3 * (a + b + c) ^ 2) :
    (a ^ 2 + b ^ 2 + c ^ 2) / (|a| + |b| + |c|) ^ 2 = 2 / 3 := by
  rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hc, h]
  have : (a + b + c) ^ 2 ≠ 0 := pow_ne_zero 2 hS
  field_simp
  ring

/-- Eq. (13) holds for `λ = (1 − √2, 1 + √2/2, 1 + √2/2)` but `Q ≠ 2/3`. -/
theorem sign_condition_needed :
    ∃ a b c : ℝ, a < 0 ∧ a ^ 2 + b ^ 2 + c ^ 2 = 2 / 3 * (a + b + c) ^ 2 ∧
      (a ^ 2 + b ^ 2 + c ^ 2) / (|a| + |b| + |c|) ^ 2 ≠ 2 / 3 := by
  set s := Real.sqrt 2 with hsdef
  have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg 2
  have hs1 : 1 < s := by nlinarith
  refine ⟨1 - s, 1 + s / 2, 1 + s / 2, by linarith, ?_, ?_⟩
  · linear_combination (3 / 2 : ℝ) * hs
  · rw [abs_of_neg (by linarith : 1 - s < 0), abs_of_pos (by linarith : 0 < 1 + s / 2)]
    have hden : (-(1 - s) + (1 + s / 2) + (1 + s / 2)) ^ 2 ≠ 0 := by
      have : 0 < -(1 - s) + (1 + s / 2) + (1 + s / 2) := by linarith
      positivity
    intro h
    rw [div_eq_iff hden] at h
    nlinarith

/-- WCT-KOIDE-001 at `s = 1/2`: `K² = 2s/(2s+1) = 1/2` and `Q(s) = (2s+1)/(6s) = 2/3`. -/
theorem wct_spin_half :
    2 * (1 / 2 : ℝ) / (2 * (1 / 2) + 1) = 1 / 2 ∧
    (2 * (1 / 2 : ℝ) + 1) / (6 * (1 / 2)) = 2 / 3 := by
  constructor <;> norm_num

/-- With `cos²θ = S²/(3N)`, `I₀ = I₈` ⇔ `cos²θ = 1/2` (`N ≠ 0`). -/
theorem equipartition_iff_cos_sq_half (S N : ℝ) (hN : N ≠ 0) :
    S ^ 2 / 3 = N - S ^ 2 / 3 ↔ S ^ 2 / (3 * N) = 1 / 2 := by
  have h3N : 3 * N ≠ 0 := mul_ne_zero three_ne_zero hN
  rw [div_eq_iff h3N]
  constructor <;> intro h <;> linarith

end External.Adoption.KoideEquipartition
