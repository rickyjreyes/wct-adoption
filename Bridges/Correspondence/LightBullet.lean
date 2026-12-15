import Mathlib
import WCT.Registry
import External.Adoption.LightBulletAberration

/-! # Correspondence bridges: Fleck, Seidel, Yelo-Sarrión, Javaloyes, Gurevich,
arXiv 2611.03459 v1, "Aberration stabilized light bullets in normal dispersion injected Kerr
resonators" (inventory: physics rank 100, label DIRECT ADOPTION)

Item record: `Correspondence/papers/arXiv.2611.03459.json`. -/

noncomputable section

namespace Bridges.Correspondence.LightBullet

open WCT.Registry Complex

/-- Ext. eq. (1), pointwise right-hand side:
`Y − (1 + iθ)E + iE|E|² + i d₂∂²_zE + d₃∂³_zE + iBΔ⊥E + iSΔ⊥²E`. `Ezz`, `Ezzz`, `lap`, `bilap`
are the values of `∂²_zE`, `∂³_zE`, `Δ⊥E`, `Δ⊥²E` at the point. -/
def lleRhs (Y : ℂ) (θ d2 d3 B S : ℝ) (E Ezz Ezzz lap bilap : ℂ) : ℂ :=
  Y - (1 + I * θ) * E + I * E * (normSq E : ℂ) + I * d2 * Ezz + d3 * Ezzz + I * B * lap +
    I * S * bilap

/-- I01, PARTIAL_MATCH with E13: eq. (1) is the E13 right-hand side with complex coefficients
`r = −(1 + iθ)`, `a = −iB`, `b = −iS`, `β = −i`, plus the injection `Y` and the longitudinal
dispersion `i d₂∂²_z + d₃∂³_z`, which E13 lacks. E13 (via E12) has real `a, b > 0`; here the
coefficients are imaginary. -/
theorem lle_is_complex_e13 (Y : ℂ) (θ d2 d3 B S : ℝ) (E Ezz Ezzz lap bilap : ℂ) :
    lleRhs Y θ d2 d3 B S E Ezz Ezzz lap bilap =
      Y + I * d2 * Ezz + d3 * Ezzz +
        e13Rhs (-(1 + I * θ)) (-(I * B)) (-(I * S)) (-I) E lap bilap := by
  unfold lleRhs e13Rhs
  ring

/-- I02, PARTIAL_MATCH with E12: the transverse phase rate is `−i` times the E12 polynomial with
`r = 0`, `a = B`, `b = S`: `iB(−k²) + iS k⁴ = −i·λ_E12(k)`. -/
theorem transverse_symbol_is_e12 (B S k : ℝ) :
    I * B * (-(k : ℂ) ^ 2) + I * S * ((k : ℂ) ^ 2) ^ 2 = -I * e12Rate (0 : ℂ) B S k := by
  unfold e12Rate
  ring

/-- I02, obstruction (with `External…no_transverse_band_growth`): E12 band modes grow, the
transverse modes of eq. (1) do not. -/
theorem e12_band_growth_absent (B S : ℝ) :
    ¬ ∃ k t : ℝ, 1 < ‖Complex.exp (-I * ((e12Rate (0 : ℝ) B S k : ℝ) : ℂ) * t)‖ := by
  rintro ⟨k, t, h⟩
  apply External.Adoption.LightBulletAberration.no_transverse_band_growth B S
  refine ⟨k, t, ?_⟩
  have e : e12Rate (0 : ℝ) B S k = B * k ^ 2 - S * k ^ 4 := by unfold e12Rate; ring
  rwa [e] at h

/-- I03: the external confinement regime `S < 0` is the E12 sign-violating regime: with
`b = S`, E12's condition `b > 0` fails, and the quartic term then grows rather than damps. -/
theorem confinement_regime_violates_e12_sign (B S : ℝ) (hS : S < 0) :
    ¬ (0 < S) ∧ ∀ k : ℝ, k ≠ 0 → 0 < -S * k ^ 4 := by
  refine ⟨by linarith, fun k hk => ?_⟩
  have : 0 < k ^ 4 := by positivity
  nlinarith

/-- I13: the transverse symbol depends on `k_x² + k_y²` only, so it is invariant under rotation
of the transverse wavevector; this is the symmetry behind the continuous family of tilted
light bullets. -/
theorem transverse_symbol_rotation_invariant (B S kx ky c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    B * ((c * kx - s * ky) ^ 2 + (s * kx + c * ky) ^ 2) -
        S * ((c * kx - s * ky) ^ 2 + (s * kx + c * ky) ^ 2) ^ 2 =
      B * (kx ^ 2 + ky ^ 2) - S * (kx ^ 2 + ky ^ 2) ^ 2 := by
  have e : (c * kx - s * ky) ^ 2 + (s * kx + c * ky) ^ 2 = kx ^ 2 + ky ^ 2 := by
    linear_combination (kx ^ 2 + ky ^ 2) * h
  rw [e]

/-- I09: the supercritical Andronov–Hopf normal form `ṙ = μr − r³` has the nonzero equilibrium
`r = √μ` for `μ > 0`, the `O(√(B − B_H))` amplitude law. -/
theorem hopf_amplitude (μ : ℝ) (hμ : 0 < μ) :
    μ * Real.sqrt μ - Real.sqrt μ ^ 3 = 0 ∧ 0 < Real.sqrt μ := by
  refine ⟨?_, Real.sqrt_pos.mpr hμ⟩
  have h := Real.sq_sqrt hμ.le
  have : Real.sqrt μ ^ 3 = Real.sqrt μ ^ 2 * Real.sqrt μ := by ring
  rw [this, h]
  ring

end Bridges.Correspondence.LightBullet

end
