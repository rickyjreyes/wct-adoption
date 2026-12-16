import Mathlib

/-! Verbatim excerpt (definitions, statements and proofs unchanged) of
[PVNP/lean/PVNP/SidebandAmplification.lean](https://github.com/rickyjreyes/PVNP/blob/6e90865be7aaa4ef1665a713dfbb4fbb40a2f3b5/lean/PVNP/SidebandAmplification.lean)
at commit 6e90865be7aaa4ef1665a713dfbb4fbb40a2f3b5. The file was added to the repository in commit
f56ac2d (2026-11-24); `sideband_energy_conserved` first appears in 453cd3d (2026-11-24).
Only the self-contained real two-mode part is copied; the PDE-dependent lemmas
(`rotated_fnl_deriv`, `actual_field_first_variation`, detector expansions) import the PVNP
torus library and are not reproduced. Upstream docstring: the constant plane wave of the frozen
cubic–quintic PDE gives, on a real cosine sideband, `x' = H y`, `y' = −(H + 2c) x` with
`H = q² − 2κq`, `c = a²(−β + 2γa²)`. This is a current code snapshot, not a dated priority claim
beyond the commit dates stated. -/
namespace PVNP.SidebandAmplification

def H (κ q : ℝ) : ℝ := q^2-2*κ*q
def c (a β γ : ℝ) : ℝ := a^2*(-β+2*γ*a^2)
def discriminant (κ q a β γ : ℝ) : ℝ :=
  -H κ q * (H κ q + 2*c a β γ)

theorem growing_rate {h g : ℝ} (hu : 0 < -h*(h+2*g)) :
    ∃ r : ℝ, 0 < r ∧ r^2 = -h*(h+2*g) := by
  exact ⟨Real.sqrt (-h*(h+2*g)), Real.sqrt_pos.2 hu,
    Real.sq_sqrt hu.le⟩

theorem explicit_growing_sideband :
    H 0 1 = 1 ∧ c 1 2 (1/2) = -1 ∧
    discriminant 0 1 1 2 (1/2) = 1 := by
  norm_num [H,c,discriminant]

/-- The signed quadratic invariant of each real sideband system. -/
theorem sideband_energy_deriv {h g : ℝ} {x y : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (h*y t) t)
    (hy : HasDerivAt y (-(h+2*g)*x t) t) :
    HasDerivAt (fun s => (h+2*g)*(x s)^2+h*(y s)^2) 0 t := by
  have h := ((hx.pow 2).const_mul (h+2*g)).add ((hy.pow 2).const_mul h)
  convert h using 1 <;> ring

theorem sideband_energy_conserved {h g : ℝ} {x y : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (h*y t) t)
    (hy : ∀ t, HasDerivAt y (-(h+2*g)*x t) t) (t : ℝ) :
    (h+2*g)*(x t)^2+h*(y t)^2 =
      (h+2*g)*(x 0)^2+h*(y 0)^2 := by
  exact is_const_of_deriv_eq_zero
    (fun s => (sideband_energy_deriv (hx s) (hy s)).differentiableAt)
    (fun s => (sideband_energy_deriv (hx s) (hy s)).deriv) t 0

/-- Positive definite sideband energy bounds all times without
exponential growth. Negative definite energy works after negation. -/
theorem stable_sideband_bound {h g : ℝ} {x y : ℝ → ℝ}
    (hh : 0 < h) (hg : 0 < h+2*g)
    (hx : ∀ t, HasDerivAt x (h*y t) t)
    (hy : ∀ t, HasDerivAt y (-(h+2*g)*x t) t) (t : ℝ) :
    min h (h+2*g)*((x t)^2+(y t)^2) ≤
      max h (h+2*g)*((x 0)^2+(y 0)^2) := by
  calc
    _ ≤ (h+2*g)*(x t)^2+h*(y t)^2 := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    _ = (h+2*g)*(x 0)^2+h*(y 0)^2 := sideband_energy_conserved hx hy t
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

theorem unstable_sideband_iff {h g : ℝ} (hh : 0 < h) :
    0 < -h*(h+2*g) ↔ h+2*g < 0 := by
  rw [neg_mul, neg_pos]
  constructor
  · intro hlt
    by_contra hge
    push_neg at hge
    exact absurd hlt (not_lt.2 (mul_nonneg hh.le hge))
  · intro hlt
    exact mul_neg_of_pos_of_neg hh hlt

end PVNP.SidebandAmplification

/-! Verbatim statement and proof of `one_sub_exp_neg_le_sqrt` from
[PVNP/lean/PVNP/AnalyticAlmostConservation.lean](https://github.com/rickyjreyes/PVNP/blob/6e90865be7aaa4ef1665a713dfbb4fbb40a2f3b5/lean/PVNP/AnalyticAlmostConservation.lean)
(first commit containing it: e069f12, 2026-11-27). -/
namespace PVNP.AnalyticAlmostConservation

/-- `1 − e^{−x} ≤ √x` for `x ≥ 0`. -/
theorem one_sub_exp_neg_le_sqrt {x : ℝ} (hx : 0 ≤ x) : 1 - Real.exp (-x) ≤ Real.sqrt x := by
  have h1 : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
  have h2 : 1 - Real.exp (-x) ≤ 1 := by linarith [Real.exp_pos (-x)]
  have hs := Real.sq_sqrt hx
  have hs0 := Real.sqrt_nonneg x
  rcases le_total x 1 with hx1 | hx1
  · have hs1 : Real.sqrt x ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt hx1
    nlinarith
  · have hs1 : 1 ≤ Real.sqrt x := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt hx1
    linarith

end PVNP.AnalyticAlmostConservation

/-! Verbatim statements from the Reyes `math` repository at commit
b59519c (`lean/MathProofs/E57Certification.lean`, first commit c1d7da8, 2026-10-30;
`lean/MathProofs/SpectralPhaseIdentity.lean`, first commit e333c93, 2026-10-26). The upstream
proof of `mul_exp_neg_le_one` cites a local lemma `pow_mul_exp_neg_le`; it is reproved here from
Mathlib (`Real.add_one_le_exp`), the statement being unchanged. -/
namespace ReyesMath.E57Cert

theorem mul_exp_neg_le_one {x : ℝ} (hx : 0 ≤ x) : x * Real.exp (-x) ≤ 1 := by
  have h := Real.add_one_le_exp x
  have hp := Real.exp_pos x
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one hp]
  linarith

end ReyesMath.E57Cert

namespace ReyesMath.SpectralPhase

theorem integral_ellipse_mass (a : ℝ) :
    ∫ s in (0:ℝ)..(2 * Real.pi), (Real.cos s ^ 2 + a ^ 2 * Real.sin s ^ 2) =
      Real.pi * (1 + a ^ 2) := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_cos_sq,
    integral_sin_sq]
  · simp
    ring
  · exact (Real.continuous_cos.pow 2).intervalIntegrable _ _
  · exact (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _

end ReyesMath.SpectralPhase
