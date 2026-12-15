import Mathlib
import WCT.Registry
import External.Adoption.SurfaceNematicMass

/-! # Correspondence bridges: Santiago and Monroy, arXiv 2605.19183 v1, and the Reyes corpus

Item record: `Correspondence/papers/arXiv.2605.19183.json`.

Each theorem below links one external item to the Reyes item named in its docstring. The
external side is either restated locally from the cited equation or taken from
`External.Adoption.SurfaceNematicMass`. The Reyes side is `WCT.Registry`. -/

namespace Bridges.Correspondence.SurfaceNematic

open WCT.Registry

/-- External eq. (6): `m² = K_ab K^ab = k₁² + k₂²` in principal curvatures. -/
def nematicMassSq (k1 k2 : ℝ) : ℝ := k1 ^ 2 + k2 ^ 2

/-- Item I03, STRUCTURAL_MATCH with E1B and E6. The WCT local mass `m = (ħ/c)σ` with
`σ = √(κ²+τ²)` gives `(m c/ħ)² = κ² + τ²`. Substituting the two principal curvatures for
`(κ, τ)` yields exactly the external `m² = k₁² + k₂²`.

The identification of variables is formal: one side uses the curvature and torsion of a curve,
the other the principal curvatures of a surface. `sphere_breaks_circle_matching` shows that no
geometric matching makes the two agree in general. -/
theorem mass_sq_same_quadratic_form (k1 k2 hbar c : ℝ) (hh : hbar ≠ 0) (hc : c ≠ 0) :
    (restMass hbar c (sigma k1 k2) * (c / hbar)) ^ 2 = nematicMassSq k1 k2 := by
  unfold restMass sigma nematicMassSq
  have h : hbar / c * Real.sqrt (k1 ^ 2 + k2 ^ 2) * (c / hbar) = Real.sqrt (k1 ^ 2 + k2 ^ 2) := by
    first | (field_simp; done) | (field_simp; ring)
  rw [h, Real.sq_sqrt (by positivity)]

/-- Obstruction for I03: when the circle of radius `R` is matched to both the cylinder and the
sphere of radius `R`, no constant relates the two masses. -/
theorem sphere_breaks_circle_matching (R : ℝ) (hR : R ≠ 0) :
    ¬ ∃ c : ℝ, nematicMassSq (1 / R) 0 = c * sigmaDens (1 / R) 0 ∧
      nematicMassSq (1 / R) (1 / R) = c * sigmaDens (1 / R) 0 := by
  rintro ⟨c, h1, h2⟩
  unfold nematicMassSq sigmaDens at h1 h2
  have hp : (0 : ℝ) < (1 / R) ^ 2 := by positivity
  nlinarith

/-- Item I06, PARTIAL_MATCH with RE eq. (3.11). In an orthonormal frame the external
integrand `(κ/2) g^{ab} D_aΘ D_bΘ`, with `D_aΘ = ∂_aΘ − Ω_a` (eq. (3)), is the sum of two RE
covariant line densities `w (D_sφ − σ)²`. Each density is taken along one frame direction, with
weight `w = κ/2`, charge `q = 0`, spin label `s = 1` and target rate `σ = 0`. -/
theorem gradient_energy_is_two_covariant_line_densities (κ hbar A d1 d2 Ω1 Ω2 : ℝ) :
    κ / 2 * ((d1 - Ω1) ^ 2 + (d2 - Ω2) ^ 2) =
      covDensity (κ / 2) 0 hbar A 1 Ω1 0 d1 + covDensity (κ / 2) 0 hbar A 1 Ω2 0 d2 := by
  unfold covDensity covDeriv
  ring

/-- Item I07 helper: the RE covariant minimiser (eq. (F.1)) with `σ = 0` and `s = 1` carries the
current `w_i (g_i − Ω_i) = α`. -/
theorem covariant_current_eq_alpha {N : ℕ} (w Ω : Fin N → ℝ) (hw : ∀ i, 0 < w i) (n : ℤ)
    (i : Fin N) :
    w i * (covLockedGradient w (fun _ => 0) Ω 1 n i - Ω i) =
      WCT.Formalized.LoopLocking.alpha w (fun j => 0 + 1 * Ω j) n := by
  have hwi : w i ≠ 0 := (hw i).ne'
  unfold covLockedGradient WCT.Formalized.LoopLocking.lockedGradient
  simp only [zero_add, one_mul]
  first | (field_simp; done) | (field_simp; ring)

/-- Item I07, PARTIAL_MATCH with RE eq. (3.12). External equilibrium `∇^a D_aΘ = 0` says the
covariant current is divergence-free; on a closed curve this means `w D_sΘ` is constant. The RE
covariant minimiser has exactly this property: the current `w_i (g_i − Ω_i)` takes the same
value on every cell of the discretised loop. -/
theorem covariant_current_constant {N : ℕ} (w Ω : Fin N → ℝ) (hw : ∀ i, 0 < w i) (n : ℤ)
    (i j : Fin N) :
    w i * (covLockedGradient w (fun _ => 0) Ω 1 n i - Ω i) =
      w j * (covLockedGradient w (fun _ => 0) Ω 1 n j - Ω j) := by
  rw [covariant_current_eq_alpha w Ω hw n i, covariant_current_eq_alpha w Ω hw n j]

/-- Item I09, STRUCTURAL_MATCH with E19 and E49. The Klein–Gordon symbol of E49 (`ħ = c = 1`)
is evaluated with mass equal to the WCT rate `σ(k₁, k₂)`, i.e. E19 `Δ ∼ σ²`. The result is the
symbol `|k|² + m²` of the external operator `−∇² + m²` (eq. (5)) with `m² = k₁² + k₂²`
(eq. (6)). -/
theorem helmholtz_symbol_is_kg_symbol (y k1 k2 : ℝ) :
    kgOmegaSq 1 1 y (sigma k1 k2) = y + nematicMassSq k1 k2 := by
  unfold kgOmegaSq sigma nematicMassSq
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- Obstruction recorded with I09: the M6A/M7 linear term `c₁(Δ + σ²)` is a Helmholtz operator
of the opposite (oscillatory) sign. It is proportional to the external screened operator
`−Δ + m²` with nonzero factor only in the massless case `σ = m = 0`. -/
theorem m6a_not_screened (c1 c σ m : ℝ) (hc : c ≠ 0)
    (h : ∀ y : ℝ, m6aHelmholtzSymbol c1 σ y = c * (y + m ^ 2)) : σ = 0 ∧ m = 0 := by
  unfold m6aHelmholtzSymbol at h
  have h0 := h 0
  have h1 := h 1
  have hc1 : c1 = -c := by linear_combination h0 - h1
  subst hc1
  have hs : c * (σ ^ 2 + m ^ 2) = 0 := by linear_combination -h0
  have hs' : σ ^ 2 + m ^ 2 = 0 := by
    rcases mul_eq_zero.mp hs with h' | h'
    · exact absurd h' hc
    · exact h'
  have hσ : σ ^ 2 = 0 := by linarith [sq_nonneg σ, sq_nonneg m]
  have hm : m ^ 2 = 0 := by linarith [sq_nonneg σ, sq_nonneg m]
  exact ⟨pow_eq_zero_iff two_ne_zero |>.mp hσ, pow_eq_zero_iff two_ne_zero |>.mp hm⟩

/-- Item I12, STRUCTURAL_MATCH with E11. The director `η = cos Θ e₁ + sin Θ e₂` returns to
itself around a loop exactly when the circulation `Θ₁ − Θ₀ = ∮∇Θ = 2πq` (eq. (8) integrated)
has integer charge `q`. This is E11 for the phase `Θ`. -/
theorem director_closes_iff_integer_charge (Θ0 Θ1 : ℝ) :
    (Real.cos Θ1 = Real.cos Θ0 ∧ Real.sin Θ1 = Real.sin Θ0) ↔
      ∃ n : ℤ, Θ1 - Θ0 = 2 * Real.pi * n := by
  rw [← e11_winding_integer]
  constructor
  · rintro ⟨hc, hs⟩
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, hc]
    · rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, hs]
  · intro h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at hr
    rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im] at hi
    exact ⟨hr, hi⟩

/-- Item I19, STRUCTURAL_MATCH with E1B and CLE9. The cylinder of radius `R` has mass
`m² = 1/R²` (eq. (18)). This is the square of the WCT rate `σ` of its circular cross-section
(`κ = 1/R`, `τ = 0`). The interaction length `ℓ_m = 1/m = R` equals the CLE9 locking radius
`R = 1/σ` of that circle. -/
theorem cylinder_mass_is_directrix_rate (R : ℝ) (hR : 0 < R) :
    nematicMassSq (1 / R) 0 = sigma (1 / R) 0 ^ 2 ∧ lockRadius (sigma (1 / R) 0) = R := by
  have hs : sigma (1 / R) 0 = 1 / R := by
    unfold sigma
    rw [show (1 / R) ^ 2 + (0 : ℝ) ^ 2 = (1 / R) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  refine ⟨?_, ?_⟩
  · rw [hs]; unfold nematicMassSq; ring
  · rw [hs]; unfold lockRadius; rw [one_div_one_div]

/-- Item I26, SPECIALIZATION of E49. The sphere kernel (eq. (24)) has denominators
`ℓ(ℓ+1)/R² + m²_sph`. These are the E49 gapped frequencies `ω_j² = c²λ_j + Δ⋆_ω` with
`c = 1`, Laplacian eigenvalues `λ_ℓ = ℓ(ℓ+1)/R²` and gap `Δ⋆_ω = m²_sph`. -/
theorem sphere_denominator_is_gap_law (l R : ℝ) :
    l * (l + 1) / R ^ 2 + 2 / R ^ 2 = gapOmegaSq 1 (l * (l + 1) / R ^ 2) (2 / R ^ 2) := by
  unfold gapOmegaSq; ring

/-- Item I26, continued: applied with `ħ = c = 1` to the sphere's gap `2/R²`, E49 returns
exactly the external sphere mass `m² = k₁² + k₂² = 2/R²` (eq. (20)). -/
theorem sphere_e49_mass_is_external_mass (R meff : ℝ) :
    (∀ lam : ℝ, gapOmegaSq 1 lam (2 / R ^ 2) = kgOmegaSq 1 1 lam meff) ↔
      meff ^ 2 = nematicMassSq (1 / R) (1 / R) := by
  rw [e49_mass_gap 1 1 (2 / R ^ 2) meff one_ne_zero one_ne_zero]
  have : (1 : ℝ) ^ 2 / 1 ^ 4 * (2 / R ^ 2) = nematicMassSq (1 / R) (1 / R) := by
    unfold nematicMassSq; ring
  rw [this]

/-- Generic-overlap note for I13 (classified NO_MATCH): the external Green kernel
`1/(|k|² + m²)` is not an instance of the E58 band kernel `1/(r + a(|k|² − k⋆²)²)`. Agreement at
every `y = |k|² ≥ 0` would force `a = 0`, and then the kernel cannot depend on `y`. -/
theorem e58_does_not_specialise_to_yukawa (m r a ks2 : ℝ) :
    ¬ ∀ y : ℝ, 0 ≤ y → r + a * (y - ks2) ^ 2 = y + m ^ 2 := by
  intro h
  have h0 := h 0 le_rfl
  have h1 := h 1 zero_le_one
  have h2 := h 2 zero_le_two
  have ha : a = 0 := by linear_combination (h2 - 2 * h1 + h0) / 2
  subst ha
  simp at h0 h1
  linarith

end Bridges.Correspondence.SurfaceNematic
