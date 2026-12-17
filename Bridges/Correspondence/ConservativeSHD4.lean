import Mathlib
import WCT.Registry
import External.Solitons.ConservativeSH

/-! # Bridge: conservative complex Swift–Hohenberg (arXiv 2504.19947) and the Reyes D4 model

Reyes D4:eq (geometry_of_resonance docs/d4_binding, 2026-10-23):
`i u_t = (Δ+k²)²u − β|u|²u + γ|u|⁴u` on `ℝ²`, with Euler–Lagrange residual
`WCT.Registry.d4ELResidual`. External eq. (2) (v1 2025-04):
`iψ_t = −(1+∂ₓₓ)²ψ + b₃|ψ|²ψ − |ψ|⁴ψ` on `ℝ`.

* `csh_rhs_eq_neg_d4`: pointwise, the external right-hand side is minus the D4 operator at
  `k = 1`, `β = b₃`, `γ = 1`.
* `csh_conj_solves_d4`: so `ψ̄` satisfies the D4 evolution pointwise. The two equations are the
  same up to complex conjugation (time reversal).
* `stationary_eq_d4_EL`: external eq. (5) is the D4 Euler–Lagrange equation with
  `ω_D4 = −ω`.
* The D4 problem is posed on `ℝ²` and the external one on `ℝ`. A `y`-independent function has
  `Δ = ∂ₓₓ`, so every external solution gives a pointwise D4 solution, but not one in the D4
  space `H²(ℝ²)` (infinite mass). The principal D4 results (strict binding, compactness,
  orbital stability on `ℝ²`) and the external ones (1D modulational instability, VK criterion
  under a numerical hypothesis) are not comparable statements.

Chronology: the external v1 (2025-04) predates D4 (2026-10-23), and the conservative CSHE is
older still (the paper cites earlier work, its ref. [28]). -/

namespace Bridges.Correspondence.ConservativeSHD4

open External.Solitons.ConservativeSH WCT.Registry

theorem csh_rhs_eq_neg_d4 (b3 : ℝ) (ψ lap bilap : ℂ) :
    cshRhs b3 ψ lap bilap = -d4ELResidual 1 b3 1 0 ψ lap bilap := by
  unfold cshRhs d4ELResidual
  push_cast
  ring

theorem d4_conj (k β γ ω : ℝ) (u lap bilap : ℂ) :
    (starRingEnd ℂ) (d4ELResidual k β γ ω u lap bilap) =
      d4ELResidual k β γ ω ((starRingEnd ℂ) u) ((starRingEnd ℂ) lap) ((starRingEnd ℂ) bilap) := by
  unfold d4ELResidual
  simp only [map_add, map_sub, map_mul, map_pow, Complex.conj_ofReal, Complex.normSq_conj,
    map_ofNat]

/-- If `iψ_t = cshRhs(ψ)` at a point, then `i (ψ̄)_t` equals the D4 operator at `ψ̄`. -/
theorem csh_conj_solves_d4 (b3 : ℝ) (ψ ψt lap bilap : ℂ)
    (h : Complex.I * ψt = cshRhs b3 ψ lap bilap) :
    Complex.I * (starRingEnd ℂ) ψt =
      d4ELResidual 1 b3 1 0 ((starRingEnd ℂ) ψ) ((starRingEnd ℂ) lap) ((starRingEnd ℂ) bilap) := by
  rw [csh_rhs_eq_neg_d4] at h
  have h' := congrArg (starRingEnd ℂ) h
  rw [map_mul, Complex.conj_I, map_neg, d4_conj] at h'
  linear_combination (-1 : ℂ) * h'

theorem stationary_eq_d4_EL (ω b3 u lap bilap : ℝ) :
    ((stationary ω b3 u lap bilap : ℝ) : ℂ) =
      -d4ELResidual 1 b3 1 (-ω) (u : ℂ) (lap : ℂ) (bilap : ℂ) := by
  unfold stationary d4ELResidual
  rw [Complex.normSq_ofReal]
  push_cast
  ring

/- Remark: the external stationary equation is D4 with `ω_D4 = −ω`, so the external
localised branch `ω > 0` lies on the D4 side `ω_D4 < 0`, which contains the D4 ground states
(D4:EL `ωm < I(m) < 0`). -/

end Bridges.Correspondence.ConservativeSHD4
