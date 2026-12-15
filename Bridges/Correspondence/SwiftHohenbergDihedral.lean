import Mathlib
import WCT.Registry

/-! # Correspondence bridges: Blanco, Cadiot, arXiv 2509.10375 v1, "Proving symmetry of
localized solutions and application to dihedral patterns in the planar Swift-Hohenberg PDE"
(inventory: physics rank 47)

Item record: `Correspondence/papers/arXiv.2509.10375.json`. External objects are written from
eqs. (2), (27), Assumption 1 and Theorem 3.1. Reyes objects: PFF eq. (14) (`WCT.Registry.pffSHRhs`), E12 (`WCT.Registry.e12Rate`),
E13 (`WCT.Registry.e13Rhs`), D4:eq (`WCT.Registry.d4ELResidual`, `d4Symbol`). Pointwise values
`lap`, `bilap` stand for `Δu`, `Δ²u` at the point. -/

noncomputable section

namespace Bridges.Correspondence.SwiftHohenbergDihedral

open WCT.Registry

/-- Eq. (27): stationary residual `F(u) = (Id + Δ)²u + μu + ν₁u² + ν₂u³`, pointwise, with
`(Id + Δ)²u = u + 2Δu + Δ²u`. -/
def shResidual (μ ν1 ν2 u lap bilap : ℝ) : ℝ :=
  u + 2 * lap + bilap + μ * u + ν1 * u ^ 2 + ν2 * u ^ 3

/-- Eq. (2): `u_t = −((Id + Δ)²u + μu + ν₁u² + ν₂u³)`. -/
def shRhs (μ ν1 ν2 u lap bilap : ℝ) : ℝ := -shResidual μ ν1 ν2 u lap bilap

/-- Assumption 1 for eq. (27): symbol of `L = (Id + Δ)² + μ` at angular wavenumber `k`
(`k = 2π|ξ|` in the paper's Fourier convention). -/
def shSymbol (μ k : ℝ) : ℝ := (1 - k ^ 2) ^ 2 + μ

/-- Assumption 1: `|l(ξ)| > 0` for all `ξ` when `μ > 0`. -/
theorem sh_symbol_pos (μ k : ℝ) (hμ : 0 < μ) : 0 < shSymbol μ k := by
  unfold shSymbol; positivity

/-- The linearisation of eq. (2) at `u = 0` has growth rate `−l(k)`, which is the E12 rate with
`r = −1 − μ`, `a = 2`, `b = 1` (registry conditions `a, b > 0` hold). -/
theorem sh_linear_is_e12 (μ k : ℝ) : -shSymbol μ k = e12Rate (-1 - μ) 2 1 k := by
  unfold shSymbol e12Rate; ring

/-- E12 completed square for these coefficients: `λ(k) = −μ − (k² − 1)²`, so the E12 band
centre is `k⋆ = 1` and the E12 peak value is `r + a²/4b = −μ`. -/
theorem sh_e12_square (μ k : ℝ) : e12Rate (-1 - μ) 2 1 k = -μ - (k ^ 2 - 1) ^ 2 := by
  unfold e12Rate; ring

/-- The sign condition `μ > 0` that the paper calls essential is exactly the absence of any
growing E12 mode: the localized patterns live where the E12 band is strictly damped. -/
theorem sh_no_growing_band (μ : ℝ) (hμ : 0 < μ) (k : ℝ) : e12Rate (-1 - μ) 2 1 k < 0 := by
  rw [sh_e12_square]; nlinarith [sq_nonneg (k ^ 2 - 1)]

/-- E12 / E64 values for `a = 2`, `b = 1`: `k⋆ = √(a/2b) = 1`, `λ⋆ = 2π√(2b/a) = 2π`. -/
theorem sh_selected_wavenumber :
    Real.sqrt (2 / (2 * 1)) = 1 ∧ 2 * Real.pi * Real.sqrt (2 * 1 / 2) = 2 * Real.pi := by
  norm_num

/-- Eq. (2) against PFF eq. (14): the paper's equation is PFF (14) with `μ_PFF = −μ`, `k⋆ = 1`,
`γ₃ = ν₂`, minus the quadratic term `ν₁u²`. -/
theorem sh_rhs_eq_pff (μ ν1 ν2 u lap bilap : ℝ) :
    shRhs μ ν1 ν2 u lap bilap = pffSHRhs (-μ) 1 ν2 u lap bilap - ν1 * u ^ 2 := by
  unfold shRhs shResidual pffSHRhs; ring

/-- Obstruction: no PFF (14) parameters reproduce eq. (2) unless `ν₁ = 0` (PFF (14) is odd). -/
theorem no_pff_instance (μ ν1 ν2 μ' k γ3 : ℝ)
    (h : ∀ u : ℝ, shRhs μ ν1 ν2 u 0 0 = pffSHRhs μ' k γ3 u 0 0) : ν1 = 0 := by
  have h1 := h 1
  have h2 := h (-1)
  simp only [shRhs, shResidual, pffSHRhs] at h1 h2
  norm_num at h1 h2
  linarith

/-- Eq. (2) against E13: for real `u`, the SH right-hand side equals the E13 right-hand side with
`r = −1 − μ`, `a = 2`, `b = 1`, `β = ν₂`, minus the quadratic term `ν₁u²`. -/
theorem sh_rhs_eq_e13 (μ ν1 ν2 u lap bilap : ℝ) :
    ((shRhs μ ν1 ν2 u lap bilap : ℝ) : ℂ) =
      e13Rhs ((-1 - μ : ℝ) : ℂ) 2 1 (ν2 : ℂ) (u : ℂ) (lap : ℂ) (bilap : ℂ) - (ν1 : ℂ) * (u : ℂ) ^ 2 := by
  unfold shRhs shResidual e13Rhs
  rw [Complex.normSq_ofReal]
  push_cast
  ring

theorem e13_odd (r a b β : ℂ) :
    e13Rhs r a b β ((1 : ℝ) : ℂ) 0 0 + e13Rhs r a b β ((-1 : ℝ) : ℂ) 0 0 = 0 := by
  simp only [e13Rhs, Complex.normSq_ofReal]
  push_cast
  ring

/-- Obstruction: no choice of (even complex) E13 coefficients reproduces eq. (2) unless
`ν₁ = 0`. The E13 right-hand side is odd in `A`; the SH quadratic term is even. -/
theorem no_e13_instance (μ ν1 ν2 : ℝ) (r a b β : ℂ)
    (h : ∀ u : ℝ, ((shRhs μ ν1 ν2 u 0 0 : ℝ) : ℂ) = e13Rhs r a b β (u : ℂ) 0 0) : ν1 = 0 := by
  have h3 : ((shRhs μ ν1 ν2 1 0 0 + shRhs μ ν1 ν2 (-1) 0 0 : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_add, h 1, h (-1)]
    exact e13_odd r a b β
  have h4 : shRhs μ ν1 ν2 1 0 0 + shRhs μ ν1 ν2 (-1) 0 0 = 0 := by exact_mod_cast h3
  simp only [shRhs, shResidual] at h4
  norm_num at h4
  linarith

/-- Eq. (27) against D4:eq: for real `u`, the stationary SH residual equals the D4
Euler–Lagrange residual with `k = 1`, `β = −ν₂`, `γ = 0`, `ω = −μ`, plus `ν₁u²`. (D4 needs
`γ > 0` for its lower bound, so `γ = 0` lies outside the D4 parameter range.) -/
theorem sh_residual_eq_d4 (μ ν1 ν2 u lap bilap : ℝ) :
    ((shResidual μ ν1 ν2 u lap bilap : ℝ) : ℂ) =
      d4ELResidual 1 (-ν2) 0 (-μ) (u : ℂ) (lap : ℂ) (bilap : ℂ) + (ν1 : ℂ) * (u : ℂ) ^ 2 := by
  unfold shResidual d4ELResidual
  rw [Complex.normSq_ofReal]
  push_cast
  ring

/-- Assumption 1 in D4 terms: `l(k) = d4Symbol 1 k² − ω` with `ω = −μ`; invertibility of `L`
is the condition that `ω` lies below the spectrum `[0, ∞)` of `(Δ + 1)²` (D4:EL has `ω < 0`). -/
theorem sh_symbol_is_d4 (μ k : ℝ) : shSymbol μ k = d4Symbol 1 (k ^ 2) - (-μ) := by
  unfold shSymbol d4Symbol; ring

theorem d4_odd (k β γ ω : ℝ) :
    d4ELResidual k β γ ω ((1 : ℝ) : ℂ) 0 0 + d4ELResidual k β γ ω ((-1 : ℝ) : ℂ) 0 0 = 0 := by
  simp only [d4ELResidual, Complex.normSq_ofReal]
  push_cast
  ring

/-- Obstruction: no D4 parameters reproduce eq. (27) unless `ν₁ = 0` (D4 residual is odd). -/
theorem no_d4_instance (μ ν1 ν2 k β γ ω : ℝ)
    (h : ∀ u : ℝ, ((shResidual μ ν1 ν2 u 0 0 : ℝ) : ℂ) = d4ELResidual k β γ ω (u : ℂ) 0 0) :
    ν1 = 0 := by
  have h3 : ((shResidual μ ν1 ν2 1 0 0 + shResidual μ ν1 ν2 (-1) 0 0 : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_add, h 1, h (-1)]
    exact d4_odd k β γ ω
  have h4 : shResidual μ ν1 ν2 1 0 0 + shResidual μ ν1 ν2 (-1) 0 0 = 0 := by exact_mod_cast h3
  simp only [shResidual] at h4
  norm_num at h4
  linarith

/-- Theorem 3.1 (radii polynomial), scalar consequence: with `Y₀, Z₂ ≥ 0` and `r > 0`,
`½Z₂r² − (1 − Z₁)r + Y₀ < 0` forces `Z₁ < 1`. -/
theorem radii_forces_Z1 (Y0 Z1 Z2 r : ℝ) (hY : 0 ≤ Y0) (hZ2 : 0 ≤ Z2) (hr : 0 < r)
    (hp : Z2 * r ^ 2 / 2 - (1 - Z1) * r + Y0 < 0) : Z1 < 1 := by
  by_contra hc
  push_neg at hc
  have h1 : 0 ≤ (Z1 - 1) * r := mul_nonneg (by linarith) hr.le
  have h2 : 0 ≤ Z2 * r ^ 2 := mul_nonneg hZ2 (sq_nonneg r)
  nlinarith

end Bridges.Correspondence.SwiftHohenbergDihedral
