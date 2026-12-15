import Mathlib

/-! # (inventory label: DIRECT ADOPTION) N. U. C. Nguyen, V. D. Dinh,
"Nonradial Finite-Time Blow-up for the Mass-Critical Inhomogeneous Biharmonic NLS",
arXiv 2610.24244 v1 (16 Oct 2026)

Identity (reconciled 2026-12-15): permanent identifier `10.48550/arXiv.2610.24244`;
inventory internal id 261; displayed physics ledger rank 247. The mathematics below is valid
for this paper; no adoption conclusion is drawn in this module.

Source equations (full v1 text read): (1.1)
`i∂ₜu = Δ²u − |x|^{−b}|u|^{(8−2b)/N}u`, `0 < b < min{4, N/2}`; scaling
`u_λ(t,x) = λ^{N/2}u(λ⁴t, λx)`; mass `M = ‖u‖²`; energy
`E = ½‖Δu‖² − N/(2N+8−2b)∫|x|^{−b}|u|^{(2N+8−2b)/N}`.

Results:
* `critical_exponent_equation`: with `p = (8 − 2b)/N`, the nonlinearity scales like `Δ²`
  under `u_λ` (`b + Np/2 = 4`), so `u_λ` solves (1.1) whenever `u` does.
* `critical_exponent_energy`: the potential energy scales like `‖Δu‖²`
  (`N(p+2)/2 + b − N = 4`), and `energy_power_matches`: `(2N+8−2b)/N = p + 2`.
* `mass_invariant`: `(λ^{N/2})² λ^{−N} = 1`: the scaling preserves the mass
  (mass-critical).
* `linear_flow_unitary`: the linear biharmonic flow `e^{−i|k|⁴t}` preserves each mode,
  unlike the real PFF band growth (see `LightBulletAberration.pff_band_mode_grows`).
* Prior art: Karpman (1996), Karpman–Shagalov (2000), Boulenger–Lenzmann (2017),
  Cho–Ozawa–Wang; all cited by the paper. The shared object with WCT is `Δ²` only, with an
  imaginary coefficient and a single focusing nonlinearity.
-/

namespace External.Adoption.BiharmonicBlowupScaling

open Real

theorem critical_exponent_equation (N b p : ℝ) (hN : N ≠ 0) (hp : p = (8 - 2 * b) / N) :
    b + N * p / 2 = 4 := by
  subst hp; field_simp; ring

theorem critical_exponent_energy (N b p : ℝ) (hN : N ≠ 0) (hp : p = (8 - 2 * b) / N) :
    N * (p + 2) / 2 + b - N = 4 := by
  subst hp; field_simp; ring

theorem energy_power_matches (N b p : ℝ) (hN : N ≠ 0) (hp : p = (8 - 2 * b) / N) :
    (2 * N + 8 - 2 * b) / N = p + 2 := by
  subst hp; field_simp; ring

theorem mass_invariant (N l : ℝ) (hl : 0 < l) : (l ^ (N / 2)) ^ (2 : ℕ) * l ^ (-N) = 1 := by
  rw [← rpow_natCast, ← rpow_mul hl.le, ← rpow_add hl,
    show N / 2 * ((2 : ℕ) : ℝ) + -N = 0 by push_cast; ring, rpow_zero]

theorem linear_flow_unitary (k t : ℝ) :
    ‖Complex.exp (-Complex.I * ((k ^ 4 : ℝ) : ℂ) * t)‖ = 1 := by
  have : -Complex.I * ((k ^ 4 : ℝ) : ℂ) * t = ((-(k ^ 4) * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

end External.Adoption.BiharmonicBlowupScaling
