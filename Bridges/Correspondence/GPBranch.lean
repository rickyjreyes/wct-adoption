import Mathlib
import WCT.Registry
import External.Adoption.GrossPitaevskiiBranch

/-! # Correspondence record support: Kowalczyk, Mederski, Miranda, arXiv 2610.24261 v1,
"Global well-posedness and orbital stability of the Gross–Pitaevskii branch in a coupled
defocusing Schrödinger system" (inventory: physics rank 208, label DIRECT ADOPTION)

Item record: `Correspondence/papers/arXiv.2610.24261.json`. External objects are stated in
the paper's variables; the one bridge (I01) compares with registry item M7. -/

noncomputable section

namespace Bridges.Correspondence.GPBranch

open WCT.Registry Complex
open External.Adoption.GrossPitaevskiiBranch (T hasDerivAt_T two_kappa_sq)

/-- I01, PARTIAL_MATCH with M7. The first equation of (1.1) on the slice `ϕ = 0`,
`iψ_t = ψ_xx + ψ(1 − |ψ|²)`, is `iħ`-times (with `ħ = 1`) the M7 right-hand side with
`c₁ = −i`, `σ = 1`, cubic coupling `g = i`, and all other M7 terms zero. M7 requires `c₂ > 0`;
here `c₂ = 0`, so this is the M7 linear–cubic sector, not an admissible M7 instance. The
cross-coupling `−α|ϕ|²ψ` and the second component have no M7 counterpart. -/
theorem gp_component_is_m7_sector (ψ lap m rterm ξ shOp : ℂ) :
    I * m7Rhs 0 I (-I) 0 0 0 1 m rterm 0 ξ ψ lap shOp = lap + ψ * (1 - (normSq ψ : ℂ)) := by
  unfold m7Rhs
  have hI : I * I = -1 := I_mul_I
  linear_combination ((normSq ψ : ℂ) * ψ - lap - ψ) * hI

/-- I06: `Q_c = 1 − |U_c|² = γ² − R_c² = √2 R_c'` on the GP branch (`R_c = γ T`, `κ√2 = γ`,
`γ² = 1 − c²/2`, `I_c = −c/√2`). -/
theorem qc_identity (c γ κ x : ℝ) (hγ : γ ^ 2 = 1 - c ^ 2 / 2) (hκ : κ * Real.sqrt 2 = γ) :
    1 - ((γ * T κ x) ^ 2 + (c / Real.sqrt 2) ^ 2) = γ ^ 2 - (γ * T κ x) ^ 2 ∧
      γ ^ 2 - (γ * T κ x) ^ 2 = Real.sqrt 2 * (γ * (κ * (1 - T κ x * T κ x))) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  constructor
  · rw [div_pow, h2]; linarith
  · rw [← hκ]
    ring

/-- I13, eq. (2.6) step: `min(|t||ξ|, 2/|ξ|) ≤ √(2|t|)` for `ξ ≠ 0`. -/
theorem multiplier_bound (t ξ : ℝ) (hξ : ξ ≠ 0) :
    min (|t| * |ξ|) (2 / |ξ|) ≤ Real.sqrt (2 * |t|) := by
  have hξ' : 0 < |ξ| := abs_pos.mpr hξ
  set m := min (|t| * |ξ|) (2 / |ξ|) with hm
  have hm0 : 0 ≤ m := le_min (by positivity) (by positivity)
  have h1 : m ≤ |t| * |ξ| := min_le_left _ _
  have h2 : m ≤ 2 / |ξ| := min_le_right _ _
  have hprod : (|t| * |ξ|) * (2 / |ξ|) = 2 * |t| := by
    first | (field_simp; done) | (field_simp; ring)
  have hsq : m ^ 2 ≤ 2 * |t| := by
    rw [← hprod, sq]
    exact mul_le_mul h1 h2 hm0 (by positivity)
  calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm0).symm
    _ ≤ Real.sqrt (2 * |t|) := Real.sqrt_le_sqrt hsq

/-- I22: the threshold function `f(γ) = 2(s + 5)/(s + 1)²`, `s = √(9 − 8γ²)`. -/
noncomputable def thresholdF (γ : ℝ) : ℝ :=
  2 * (Real.sqrt (9 - 8 * γ ^ 2) + 5) / (Real.sqrt (9 - 8 * γ ^ 2) + 1) ^ 2

/-- I22: `f(0) = 1` and `f(1) = 3`. -/
theorem thresholdF_endpoints : thresholdF 0 = 1 ∧ thresholdF 1 = 3 := by
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  constructor
  · unfold thresholdF
    rw [show (9 : ℝ) - 8 * 0 ^ 2 = 9 by norm_num, h9]; norm_num
  · unfold thresholdF
    rw [show (9 : ℝ) - 8 * 1 ^ 2 = 1 by norm_num, Real.sqrt_one]; norm_num

/-- I22: `p_α = (√(1 + 8α) − 1)/2` solves `p(p + 1) = 2α`, the exponent of the ground state
`sech^{p_α}` of `−∂² + α − 1 − αQ_c`. -/
theorem p_alpha_root (α : ℝ) (hα : -1 / 8 ≤ α) :
    (Real.sqrt (1 + 8 * α) - 1) / 2 * ((Real.sqrt (1 + 8 * α) - 1) / 2 + 1) = 2 * α := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + 8 * α by linarith)
  linear_combination h / 4

/-- I26: completing the square in the stationary action `S_c = E + cP_d` (§5.2):
`½r²v² + ¼(1 − r²)² + (c/2)(r² − 1)v = ½r²(v − f_c(r))² + W_c(r)`,
`f_c = (c/2)(r⁻² − 1)`, `W_c = ¼(r² − 1)² − (c²/8)(r² − 2 + r⁻²)`. -/
theorem stationary_action_square (c r v : ℝ) (hr : r ≠ 0) :
    1 / 2 * (r ^ 2 * v ^ 2) + 1 / 4 * (1 - r ^ 2) ^ 2 + c / 2 * (r ^ 2 - 1) * v =
      1 / 2 * r ^ 2 * (v - c / 2 * (r⁻¹ ^ 2 - 1)) ^ 2 +
        (1 / 4 * (r ^ 2 - 1) ^ 2 - c ^ 2 / 8 * (r ^ 2 - 2 + r⁻¹ ^ 2)) := by
  first | (field_simp; done) | (field_simp; ring)

/-- I31: the dark–bright amplitudes (7.1) satisfy the reduced system (7.4):
`A₁² − αA₂² = 2b²` and `αA₁² − βA₂² = 2b²` for
`A₁² = 2b²(β − α)/(β − α²)`, `A₂² = 2b²(α − 1)/(β − α²)`, `β ≠ α²`. -/
theorem dark_bright_amplitudes (α β b : ℝ) (h : β - α ^ 2 ≠ 0) :
    2 * b ^ 2 * (β - α) / (β - α ^ 2) - α * (2 * b ^ 2 * (α - 1) / (β - α ^ 2)) = 2 * b ^ 2 ∧
      α * (2 * b ^ 2 * (β - α) / (β - α ^ 2)) - β * (2 * b ^ 2 * (α - 1) / (β - α ^ 2)) =
        2 * b ^ 2 := by
  constructor <;> first | (field_simp; done) | (field_simp; ring)

/-- I31: with `A₁ = 2b/c_DB`, `B₁ = −c/c_DB` and `4b² = c_DB² − c²`, the background
condition `A₁² + B₁² = 1` holds, and `2bB₁ + cA₁ = 0`. -/
theorem dark_bright_background (b c cDB : ℝ) (hc : cDB ≠ 0) (hb : 4 * b ^ 2 = cDB ^ 2 - c ^ 2) :
    (2 * b / cDB) ^ 2 + (-c / cDB) ^ 2 = 1 ∧ 2 * b * (-c / cDB) + c * (2 * b / cDB) = 0 := by
  constructor
  · rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hc)]
    linear_combination hb
  · ring

end Bridges.Correspondence.GPBranch

end
