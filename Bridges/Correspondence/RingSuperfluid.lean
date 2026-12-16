import Mathlib
import WCT.Registry
import External.Adoption.RingSuperfluidKinetic

/-! # Correspondence bridges: Pires, arXiv 2604.12030 v1 (EPJ D 10.1140/epjd/s10053-026-01252-6)

Item record: `Correspondence/papers/doi.10.1140_epjd_s10053-026-01252-6.json`. -/

namespace Bridges.Correspondence.RingSuperfluid

open WCT.Registry

/-- Item I01, PARTIAL_MATCH with M7. Divide the ring GP equation (eq. (1)),
`iħ∂_tψ = −A ∂_θ²ψ + g|ψ|²ψ` with `A = ħ²/(2mR²)`, by `iħ`. The result is the M7 right-hand
side with `c₁ = iA/ħ`, M7 cubic coupling `−ig/ħ`, and `σ = 0`; the curvature term, `c₂`, `c₃`,
`c₄` and the noise vanish. Stated multiplied out:
`iħ · m7Rhs(…) = −A·lap + g|ψ|²ψ`. The registry requires `c₂ > 0`, so GP lies on the `c₂ = 0`
boundary of M7 and is not an admissible M7 instance. -/
theorem gp_is_m7_linear_cubic_sector (hb A g lap ψ m rterm ξ shOp : ℂ) (hh : hb ≠ 0) :
    Complex.I * hb *
        m7Rhs 0 (-Complex.I * g / hb) (Complex.I * A / hb) 0 0 0 0 m rterm 0 ξ ψ lap shOp =
      -A * lap + g * (Complex.normSq ψ : ℂ) * ψ := by
  unfold m7Rhs
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hd : hb / hb = 1 := div_self hh
  calc _ = (Complex.I * Complex.I) * (A * lap - g * (Complex.normSq ψ : ℂ) * ψ) * (hb / hb) := by
        ring
    _ = _ := by rw [hI, hd]; ring

/-- Item I02, SPECIALIZATION of E11. The stationary ring state `√n₀ e^{iℓθ}` (eq. (2)) is
single-valued under `θ ↦ θ + 2π` iff `ℓ ∈ ℤ`: E11 with the phase `ℓθ` around the ring. -/
theorem ring_state_single_valued_iff (l θ : ℝ) :
    Complex.exp (↑(l * (θ + 2 * Real.pi)) * Complex.I) = Complex.exp (↑(l * θ) * Complex.I) ↔
      ∃ n : ℤ, l = n := by
  rw [e11_winding_integer]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h : (2 * Real.pi) * (l - n) = 0 := by linear_combination hn
    have hp : (2 * Real.pi) ≠ 0 := by positivity
    have := (mul_eq_zero.mp h).resolve_left hp
    linarith
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [hn]; ring⟩

/-- Item I04, SPECIALIZATION of RE eq. (I.1). The external flow momentum `m v_ℓ`, with
`v_ℓ = ħℓ/(mR)` (eq. (4)), is the RE locked momentum `P = ħθ/R` at holonomy index `θ = ℓ`
(zero flux and spin). Consecutive windings are spaced by `ħ/R`; RE eq. (I.3) gives the same
spacing as `ΔE = ħc/R`. -/
theorem flow_momentum_is_re_momentum (hbar m R l Φ0 Γ : ℝ) (hm : m ≠ 0) :
    m * (hbar * l / (m * R)) = reMomentum hbar (holonomyIndex l 0 Φ0 0 Γ) R ∧
    reMomentum hbar (holonomyIndex (l + 1) 0 Φ0 0 Γ) R - reMomentum hbar (holonomyIndex l 0 Φ0 0 Γ) R
      = hbar / R := by
  unfold reMomentum holonomyIndex
  rcases eq_or_ne R 0 with rfl | hR
  · simp
  constructor
  · first | (field_simp; done) | (field_simp; ring)
  · first | (field_simp; done) | (field_simp; ring)

/-- Item I13, PARTIAL_MATCH with CM5. The Bogoliubov long-wavelength relation
`(ω − qv_{ℓ₀})² = c_s²q²` (eq. (24)) at zero flow is the homogeneous CM5 oscillator dispersion
`ω² = c_s²k²` (with `Φ = 0`). The Doppler shift `qv_{ℓ₀}` has no CM5 counterpart. -/
theorem bogoliubov_at_rest_is_cm5 (cs q ω : ℝ) :
    (ω - q * 0) ^ 2 = cs ^ 2 * q ^ 2 ↔ cm5Symbol cs q ω = 0 := by
  unfold cm5Symbol
  simp only [mul_zero, sub_zero]
  constructor <;> intro h <;> linarith

end Bridges.Correspondence.RingSuperfluid
