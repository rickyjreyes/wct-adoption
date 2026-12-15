import External.Adoption.CurveCompositionClosure
import External.Adoption.KoideEquipartition
import WCT.Formalized.LoopLocking

/-! # Rank #37 (10.1063/5.0331589) and rank #23 (arXiv 2608.19277) ↔ Reyes WCT

* `closure_profile_is_wct_locking`: the external locked profile (Wang–Adhikari–Cates eq. (36)
  in discretized form, constraint total `2πm`) is the WCT E4 locked gradient
  `σ + α/w` with `α = (2πn − Σσ)/Σ(1/w)`, for the same weights, preferred profile and
  integer winding. With unit weights and preferred profile `κ₀c` it is eq. (36) itself.
* `koide_equipartition_is_wct_spin_half`: Rousselle's equipartition `I₀ = I₈` is the
  condition `cos²θ = K(1/2)² = 1/2` of WCT-KOIDE-001.

Classification: mathematical equivalence of the constrained-minimizer formulas and of the
Koide scalar conditions. Both pieces of mathematics predate WCT: Lagrange multipliers for a
linear constraint, Hopf's Umlaufsatz (1935), Foot (1994) and Koide's U(3) model. No adoption
follows from either equivalence. -/

namespace Bridges.CurveClosureLocking

open WCT.Formalized.LoopLocking External.Adoption.CurveCompositionClosure

theorem closure_profile_is_wct_locking {N : ℕ} (w σ : Fin N → ℝ) (n : ℤ) (i : Fin N) :
    lockedProfile w σ (2 * Real.pi * n) i = lockedGradient w σ n i := by
  rfl

theorem koide_equipartition_is_wct_spin_half (S N : ℝ) (hN : N ≠ 0) :
    S ^ 2 / 3 = N - S ^ 2 / 3 ↔ S ^ 2 / (3 * N) = 2 * (1 / 2 : ℝ) / (2 * (1 / 2) + 1) := by
  rw [External.Adoption.KoideEquipartition.equipartition_iff_cos_sq_half S N hN]
  norm_num

end Bridges.CurveClosureLocking
