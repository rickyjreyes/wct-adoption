import Mathlib
import WCT.Registry
import External.Curvature.QuantumWiresSource

/-! # Correspondence bridges: Bergmann, Schwager, Berakdar, arXiv 2604.01856 v1,
"Curvature-induced bound states in quantum wires" (inventory: physics rank 8,
published as doi:10.1103/rt1z-yf5j; the published version was not compared)

Item record: `Correspondence/papers/arXiv.2604.01856.json`. External objects are written
from the paper's equations (§III–IV, Appendix). The source layer
`External.Curvature.QuantumWiresSource` already covers eqs. (15), (25), (26)–(28); this file
adds the plane Frenet–Serret system, the turn of a curve, the quasi-derivative reformulation,
and the non-integrability of the α = 1/2 geometric potential. The Reyes objects are SOL
(`WCT.Registry.frenetSerret`) and E11 (`WCT.Registry.e11_winding_integer`). -/

noncomputable section

namespace Bridges.Correspondence.CurvedWire

open WCT.Registry

/-! ## §III.A: plane Frenet–Serret system, eq. (Frenet-Serret) -/

/-- Eq. (Frenet-Serret): `d/ds (t, n) = [[0, κ], [−κ, 0]] (t, n)`. -/
def planeFrenet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T N : ℝ → E) (κ : ℝ → ℝ) : Prop :=
  ∀ s, HasDerivAt T (κ s • N s) s ∧ HasDerivAt N ((-κ s) • T s) s

/-- The plane system is the SOL Frenet–Serret system with zero torsion and a constant
binormal: SPECIALIZATION of SOL App. B eqs. (4)–(7). -/
theorem plane_frenet_is_sol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T N : ℝ → E) (κ : ℝ → ℝ) (B0 : E) :
    planeFrenet T N κ ↔ frenetSerret T N (fun _ => B0) κ (fun _ => 0) := by
  constructor
  · intro h s
    refine ⟨(h s).1, ?_, ?_⟩
    · show HasDerivAt N ((-κ s) • T s + (0 : ℝ) • B0) s
      rw [zero_smul, add_zero]
      exact (h s).2
    · show HasDerivAt (fun _ => B0) ((-(0 : ℝ)) • N s) s
      rw [neg_zero, zero_smul]
      exact hasDerivAt_const s B0
  · intro h s
    refine ⟨(h s).1, ?_⟩
    have h2 : HasDerivAt N ((-κ s) • T s + (0 : ℝ) • B0) s := (h s).2.1
    rw [zero_smul, add_zero] at h2
    exact h2

/-! ## §III.A: angle parametrisation and turn of the curve, eq. (turn_of_curve) -/

/-- `γ(s) = γ₀ + ∫ κ` with `γ' = κ`: the tangent direction `e^{iγ}` returns to its initial
value over `[a, b]` exactly when the turn `∫ κ` is an integer multiple of `2π`. This is the E11
winding statement applied to the tangent angle (STRUCTURAL: same quantisation, different
field). -/
theorem turning_closure (γ κ : ℝ → ℝ) (a b : ℝ)
    (hγ : ∀ x ∈ Set.uIcc a b, HasDerivAt γ (κ x) x)
    (hκ : IntervalIntegrable κ MeasureTheory.volume a b) :
    Complex.exp (γ b * Complex.I) = Complex.exp (γ a * Complex.I) ↔
      ∃ n : ℤ, ∫ s in a..b, κ s = 2 * Real.pi * n := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hγ hκ]
  exact e11_winding_integer (γ a) (γ b)

/-- §IV: the example curve has turn `π − θ` with `θ = π/8`; this is not a multiple of `2π`,
so the tangent does not return to itself (the E11 integer condition fails). -/
theorem example_turn_not_closed : ¬ ∃ n : ℤ, Real.pi - Real.pi / 8 = 2 * Real.pi * n := by
  rintro ⟨n, hn⟩
  have h0 : Real.pi * (7 / 8 - 2 * n) = 0 := by linear_combination hn
  rcases mul_eq_zero.mp h0 with h | h
  · exact Real.pi_ne_zero h
  · have h16 : ((16 * n : ℤ) : ℝ) = 7 := by push_cast; linarith
    have : (16 * n : ℤ) = 7 := by exact_mod_cast h16
    omega

/-! ## §III.B: quasi-derivative reformulation (Savchuk–Shkalikov) -/

/-- With `χ^{[1]} = χ' − uχ` and `u' = v`, the operator
`L̂χ = −(χ^{[1]})' − uχ^{[1]} − u²χ` equals `−χ'' + vχ` pointwise for twice differentiable `χ`
and differentiable `u`. -/
theorem quasi_derivative_form (χ dχ u : ℝ → ℝ) (d2χ v s : ℝ)
    (h1 : HasDerivAt χ (dχ s) s) (h2 : HasDerivAt dχ d2χ s) (hu : HasDerivAt u v s) :
    HasDerivAt (fun x => dχ x - u x * χ x) (d2χ - (v * χ s + u s * dχ s)) s ∧
      -(d2χ - (v * χ s + u s * dχ s)) - u s * (dχ s - u s * χ s) - u s ^ 2 * χ s =
        -d2χ + v * χ s :=
  ⟨h2.sub (hu.mul h1), by ring⟩

/-- Units: with `u = (2m/ħ²)U` and `U' = V_geo = −ħ²κ²/(8m)`, `u' = −κ²/4`, so
`(ħ²/2m)L̂ = −(ħ²/2m)[∂² + κ²/4]` (eq. TangentialGleichung). -/
theorem quasi_potential_units (hbar m κ : ℝ) (hh : hbar ≠ 0) (hm : m ≠ 0) :
    2 * m / hbar ^ 2 * (-(hbar ^ 2 * κ ^ 2) / (8 * m)) = -κ ^ 2 / 4 := by
  first | (field_simp; done) | (field_simp; ring)

/-! ## §IV: the example κ = K|s|^{−α} -/

/-- Footnote to §IV: the primitive of `κ² ∝ |s|^{−2α}` behaves like `|s|^{1−2α}`, whose square
is integrable near 0 iff `2(1 − 2α) > −1`, i.e. `α < 3/4` (the stated range `α ∈ (0, 3/4)`). -/
theorem primitive_sq_exponent (α : ℝ) : -1 < 2 * (1 - 2 * α) ↔ α < 3 / 4 := by
  constructor <;> intro h <;> linarith

/-- §IV, after eq. (26): for `α = 1/2`, `V_geo = −c|s|^{−1}` (`c ≠ 0`) is not integrable on
`(0, 5)`, hence `V_geo ∉ L¹(J)` for `J = (−5, 5)`. -/
theorem Vgeo_not_integrable (c : ℝ) (hc : c ≠ 0) :
    ¬ IntervalIntegrable (fun s : ℝ => c * |s|⁻¹) MeasureTheory.volume 0 5 := by
  intro h
  have h2 : IntervalIntegrable (fun s : ℝ => s⁻¹) MeasureTheory.volume 0 5 := by
    have h1 := h.const_mul c⁻¹
    rw [intervalIntegrable_iff] at h1 ⊢
    refine h1.congr_fun (fun s hs => ?_) measurableSet_uIoc
    rw [Set.uIoc_of_le (by norm_num)] at hs
    show c⁻¹ * (c * |s|⁻¹) = s⁻¹
    rw [abs_of_pos hs.1, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  rw [intervalIntegrable_inv_iff] at h2
  rcases h2 with h3 | h3
  · norm_num at h3
  · exact h3 Set.left_mem_uIcc

end Bridges.Correspondence.CurvedWire
