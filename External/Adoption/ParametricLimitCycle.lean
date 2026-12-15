import Mathlib

/-! # S. Chen, A. A. Clerk, "Quantum limit cycles with continuous symmetries
from coherent parametric driving: exact solutions and many-body extensions",
Phys. Rev. Research (2026), doi 10.1103/xb4r-9wxk; arXiv 2604.25864 v1 (28 Apr 2026), v2
(16 Oct 2026)

Identity (reconciled 2026-12-15): permanent identifier `10.1103/xb4r-9wxk`; inventory
internal id 68; displayed physics ledger rank 60. The fifth pass filed this paper as
requested case #68; that was an identity error (requested #68 is a different paper; see
`Papers/IdentityReconciliation.md`). The mathematics below is valid for this paper; no
adoption conclusion is drawn in this module.

Source equations (full v1/v2 text read): eq. (6) mean field
`∂ₜaᵢ = −2iun aᵢ + 2iD aᵢ* − (κ/2) aᵢ + h Σⱼ Jᵢⱼ aⱼ`, `n = |a₁|² + |a₂|²`, `J = −iσ_y`;
eq. (9) ring `x₁² + x₂² = (D/u)√(1 − κ²/16D²) ≡ n_ss`; eq. (11) `ϕ(t) = ht`.

Results:
* `mode_field_re`, `mode_field_im`: eq. (6) at `h = 0` in real quadratures `a = p + iq`.
* `nontrivial_fixed_point_iff`: a mode amplitude `(p, q) ≠ 0` is stationary only if
  `u²n² = D² − κ²/16`; `nss_on_ring` shows eq. (9) satisfies it. Eq. (9) is correct.
* `real_rotation_equivariant`: the `h = 0` field commutes with real rotations of the two
  modes (the weak O(2) symmetry), so the `h`-term rotates the ring of fixed points:
  the limit cycle of eq. (11).
* Comparison with WCT: the PFF rail admits only `ω = 0` plane waves
  (`WCT.Formalized.PhaseFluxField.pff_plane_wave_frequency_zero`); the limit cycle here
  needs the non-gradient `h`- and `κ`-terms.
-/

namespace External.Adoption.ParametricLimitCycle

/-- Real part of eq. (6), `h = 0`, for one mode `a = p + iq`. -/
noncomputable def fieldRe (u D κ n p q : ℝ) : ℝ := (2 * u * n + 2 * D) * q - κ / 2 * p

/-- Imaginary part of eq. (6), `h = 0`. -/
noncomputable def fieldIm (u D κ n p q : ℝ) : ℝ := (2 * D - 2 * u * n) * p - κ / 2 * q

theorem mode_field (u D κ n p q : ℝ) :
    (-2 * Complex.I * u * n * (p + q * Complex.I) + 2 * Complex.I * D * (p - q * Complex.I)
      - κ / 2 * (p + q * Complex.I))
      = (fieldRe u D κ n p q : ℂ) + (fieldIm u D κ n p q : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [fieldRe, fieldIm] <;> ring

/-- A nonzero stationary amplitude requires `u²n² = D² − κ²/16`. -/
theorem nontrivial_fixed_point_iff (u D κ n p q : ℝ) (hpq : (p, q) ≠ (0, 0))
    (h1 : fieldRe u D κ n p q = 0) (h2 : fieldIm u D κ n p q = 0) :
    u ^ 2 * n ^ 2 = D ^ 2 - κ ^ 2 / 16 := by
  unfold fieldRe at h1; unfold fieldIm at h2
  by_contra hne
  have hdet : κ ^ 2 / 4 - (2 * u * n + 2 * D) * (2 * D - 2 * u * n) ≠ 0 := by
    intro h; apply hne; linear_combination h / 4
  apply hpq
  have hp : p = 0 := by
    have : (κ ^ 2 / 4 - (2 * u * n + 2 * D) * (2 * D - 2 * u * n)) * p = 0 := by
      linear_combination (-(2 * u * n + 2 * D)) * h2 - (κ / 2) * h1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hdet
    · exact h
  have hq : q = 0 := by
    have : (κ ^ 2 / 4 - (2 * u * n + 2 * D) * (2 * D - 2 * u * n)) * q = 0 := by
      linear_combination (-(κ / 2)) * h2 - (2 * D - 2 * u * n) * h1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hdet
    · exact h
  simp [hp, hq]

/-- Eq. (9) solves the fixed-point condition. -/
theorem nss_on_ring (u D κ : ℝ) (hu : u ≠ 0) (hD : D ≠ 0) (hκ : κ ^ 2 ≤ 16 * D ^ 2) :
    u ^ 2 * (D / u * Real.sqrt (1 - κ ^ 2 / (16 * D ^ 2))) ^ 2 = D ^ 2 - κ ^ 2 / 16 := by
  have h0 : 0 ≤ 1 - κ ^ 2 / (16 * D ^ 2) := by
    rw [sub_nonneg, div_le_one (by positivity)]; exact hκ
  rw [mul_pow, Real.sq_sqrt h0, div_pow]
  field_simp
  ring

/-- `h = 0` field on two modes, written for real-linear mode mixing. -/
noncomputable def field (u D κ : ℝ) (a : Fin 2 → ℂ) (i : Fin 2) : ℂ :=
  -2 * Complex.I * u * (Complex.normSq (a 0) + Complex.normSq (a 1)) * a i
    + 2 * Complex.I * D * (starRingEnd ℂ) (a i) - κ / 2 * a i

/-- Real rotation by angle `φ` in mode space. -/
noncomputable def rot (φ : ℝ) (a : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![Real.cos φ * a 0 - Real.sin φ * a 1, Real.sin φ * a 0 + Real.cos φ * a 1]

theorem normSq_rot (φ : ℝ) (a : Fin 2 → ℂ) :
    Complex.normSq (rot φ a 0) + Complex.normSq (rot φ a 1)
      = Complex.normSq (a 0) + Complex.normSq (a 1) := by
  simp [rot, Complex.normSq_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  have := Real.sin_sq_add_cos_sq φ
  linear_combination ((a 0).re ^ 2 + (a 0).im ^ 2 + (a 1).re ^ 2 + (a 1).im ^ 2) * this

theorem normSq_rot_complex (φ : ℝ) (a : Fin 2 → ℂ) :
    ((Complex.normSq (rot φ a 0) : ℂ) + (Complex.normSq (rot φ a 1) : ℂ))
      = (Complex.normSq (a 0) : ℂ) + (Complex.normSq (a 1) : ℂ) := by
  exact_mod_cast normSq_rot φ a

theorem rot_equivariant_zero (u D κ φ : ℝ) (a : Fin 2 → ℂ) :
    field u D κ (rot φ a) 0 = rot φ (field u D κ a) 0 := by
  unfold field
  rw [normSq_rot_complex]
  simp only [rot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_sub,
    map_add, map_mul, Complex.conj_ofReal]
  ring

theorem rot_equivariant_one (u D κ φ : ℝ) (a : Fin 2 → ℂ) :
    field u D κ (rot φ a) 1 = rot φ (field u D κ a) 1 := by
  unfold field
  rw [normSq_rot_complex]
  simp only [rot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_sub,
    map_add, map_mul, Complex.conj_ofReal]
  ring

/-- Weak O(2) symmetry of eq. (6) at `h = 0`: the field commutes with real rotations. -/
theorem real_rotation_equivariant (u D κ φ : ℝ) (a : Fin 2 → ℂ) (i : Fin 2) :
    field u D κ (rot φ a) i = rot φ (field u D κ a) i := by
  fin_cases i
  · exact rot_equivariant_zero u D κ φ a
  · exact rot_equivariant_one u D κ φ a

end External.Adoption.ParametricLimitCycle
