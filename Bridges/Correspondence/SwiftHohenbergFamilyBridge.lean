import Mathlib
import WCT.Registry
import Bridges.Correspondence.SwiftHohenbergDihedral
import External.Patterns.SwiftHohenbergFamily

/-! # Bridges: Swift–Hohenberg-family publications (2604.09530, 2612.04282, 2611.12826) and
PFF eq. (14) / E12

* The external linear growth rate `μ − (1−k²)²` is the PFF eq. (14) linear rate at `k⋆ = 1` and
  the E12 rate with `r = μ − 1`, `a = 2`, `b = 1` (`turing_is_pff_e12`): EXACT on the linear part.
* 2612.04282 eq. (1.2) and 2611.12826 eq. (1.1) carry a quadratic term (`8/5`, `γ`), so neither
  is a PFF (14) instance (`quadratic_obstruction`). Only the cubic part matches.
* 2604.09530 allows a general nonlinearity `N`, so the PFF cubic is one admissible `N` with
  `β₂ = 0` (`pff_is_admissible_cubic`): the external equation class strictly contains PFF (14).
-/

namespace Bridges.Correspondence.SwiftHohenbergFamilyBridge

open WCT.Registry Bridges.Correspondence.SwiftHohenbergDihedral
open External.Patterns.SwiftHohenbergFamily

theorem turing_is_pff_e12 (μ k : ℝ) :
    turingGrowth μ k = e12Rate (μ - 1) 2 1 k ∧
      ∀ w, pffSHRhs μ 1 0 w (-(k ^ 2) * w) (k ^ 4 * w) = turingGrowth μ k * w := by
  refine ⟨by unfold turingGrowth e12Rate; ring, fun w => ?_⟩
  unfold pffSHRhs turingGrowth; ring

theorem hex_patch_form (μ u lap bilap : ℝ) :
    -(u + 2 * lap + bilap) - μ * u + 8 / 5 * u ^ 2 - u ^ 3 = -shResidual μ (-(8 / 5)) 1 u lap bilap := by
  unfold shResidual; ring

theorem vdbb_form (μ γ u lap bilap : ℝ) :
    (u + 2 * lap + bilap) + μ * u - γ * u ^ 2 + u ^ 3 = shResidual μ (-γ) 1 u lap bilap := by
  unfold shResidual; ring

theorem quadratic_obstruction (μ γ μ' k γ3 : ℝ) (hγ : γ ≠ 0) :
    ¬ ∀ u : ℝ, shRhs μ (-γ) 1 u 0 0 = pffSHRhs μ' k γ3 u 0 0 := by
  intro h
  exact hγ (neg_eq_zero.mp (no_pff_instance μ (-γ) 1 μ' k γ3 h))

/-- PFF eq. (14) at `k⋆ = 1` is 2604.09530 eq. (1.1) with `N(u) = −γ₃u³`: the linear part is
`−(1+Δ)²u + μu` and the remainder is cubic (no quadratic term, so `β₂ = 0`). -/
theorem pff_is_admissible_cubic (μ γ3 u lap bilap : ℝ) :
    pffSHRhs μ 1 γ3 u lap bilap = (-(u + 2 * lap + bilap) + μ * u) + (-γ3 * u ^ 3) := by
  unfold pffSHRhs; ring

end Bridges.Correspondence.SwiftHohenbergFamilyBridge
