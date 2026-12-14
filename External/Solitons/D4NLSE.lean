import Mathlib

/-! WCT-05 source layer: P. K. Meena and K. Suthar, "Quasiparticle modes across
soliton transition with density-dependent gauge field in optical lattices",
arXiv:2607.29309v1 (31 Jul 2026), PDF sha256 prefix 3f42edbc (arXiv dataset mirror).

Source objects formalised here, with ħ = 1:
* eq. (2), the D⁴NLSE, at a three-site window (trap ε_j and U kept as parameters);
* eq. (10), its linearisation about the zero-momentum condensate Ψ_j = 1/√L (U = 0, μ = −2J);
* the Bogoliubov ansatz below eq. (10) and the resulting 2×2 BdG problem;
* eq. (12), the dispersion 2J√(1 − 4γ_I²/(J²L²))(1 − cos k), and the stated
  instability threshold γ_I > JL/2;
* eq. (11) as printed, whose σ_y coefficient (4γ_I/L) sin k is inconsistent with
  eqs. (10) and (12): the correct coefficient is (4γ_I/L)(1 − cos k).

Lattice spacing a = 1. Not formalised: the inhomogeneous BdG matrix eq. (8),
the numerical phase diagram, Bloch and breathing dynamics. -/

namespace External.Solitons.D4NLSE

open Complex ComplexConjugate

/-- Eq. (2): right-hand side of iħ dΨ_j/dt for the site `c` with neighbours `l = Ψ_{j-1}`, `r = Ψ_{j+1}`. -/
noncomputable def rhs2 (J μ U ε : ℝ) (γ : ℂ) (l c r : ℂ) : ℂ :=
  (-J + γ*(2*(c*conj c) - l*conj l))*l - γ*c^2*conj r
  + (-J - conj γ*(2*(c*conj c) - r*conj r))*r + conj γ*c^2*conj l
  + (ε - μ)*c + U*(c*conj c)*c

/-- The uniform real condensate is stationary with μ = −2J when U = ε_j = 0. -/
theorem uniform_stationary (J a : ℝ) (γ : ℂ) :
    rhs2 J (-2*J) 0 0 γ a a a = 0 := by
  simp only [rhs2, Complex.conj_ofReal]
  push_cast
  ring

/-- Eq. (10) right-hand side at one site (coefficients written with a² = 1/L). -/
noncomputable def lin10 (J : ℝ) (γ : ℂ) (a : ℝ) (dl dc dr : ℂ) : ℂ :=
  -J*(dr + dl - 2*dc) + ((2*γ.im : ℝ) : ℂ)*I*(a:ℂ)^2*(2*conj dc - conj dl - conj dr)

/-- Exact expansion: eq. (2) at Ψ = a + ε δ equals ε·(eq. 10) plus explicit
second- and third-order terms. In particular eq. (10) is the exact first-order
term, and the real part of γ cancels from it, as the paper states. -/
theorem eq10_is_linearisation (J a ε : ℝ) (γ : ℂ) (dl dc dr : ℂ) :
    rhs2 J (-2*J) 0 0 γ (a + ε*dl) (a + ε*dc) (a + ε*dr) =
      (ε:ℂ) * lin10 J γ a dl dc dr
      + (ε:ℂ)^2 * (a:ℂ) * (-dc^2*γ + dc^2*conj γ + 2*dc*conj dc*γ - 2*dc*conj dc*conj γ
          + 2*dc*dl*γ + 2*dc*conj dl*conj γ - 2*dc*dr*conj γ - 2*dc*conj dr*γ
          + 2*conj dc*dl*γ - 2*conj dc*dr*conj γ - dl^2*γ - 2*dl*conj dl*γ
          + dr^2*conj γ + 2*dr*conj dr*conj γ)
      + (ε:ℂ)^3 * (dc^2*conj dl*conj γ - dc^2*conj dr*γ + 2*dc*conj dc*dl*γ
          - 2*dc*conj dc*dr*conj γ - dl^2*conj dl*γ + dr^2*conj dr*conj γ) := by
  have hs : γ - conj γ = ((2*γ.im : ℝ) : ℂ) * I := Complex.sub_conj γ
  simp only [rhs2, lin10, map_add, map_mul, Complex.conj_ofReal]
  push_cast at hs ⊢
  linear_combination ((ε:ℂ)*(a:ℂ)^2*(2*conj dc - conj dl - conj dr)) * hs

/-! ### Bogoliubov ansatz -/

/-- Eq. (10) as an operator on lattice fields, with β = 2γ_I/L. -/
noncomputable def op10 (J β : ℝ) (δ : ℤ → ℂ) (j : ℤ) : ℂ :=
  -J*(δ (j+1) + δ (j-1) - 2*δ j) + (β:ℂ)*I*(2*conj (δ j) - conj (δ (j-1)) - conj (δ (j+1)))

/-- Plane-wave factors e^{±ik}. -/
noncomputable def pw (k : ℝ) : ℂ := Complex.exp ((k:ℂ)*I)
noncomputable def pwc (k : ℝ) : ℂ := Complex.exp (-(k:ℂ)*I)

theorem pw_mul_pwc (k : ℝ) : pw k * pwc k = 1 := by
  unfold pw pwc
  rw [← Complex.exp_add]; simp

theorem pw_ne_zero (k : ℝ) : pw k ≠ 0 := Complex.exp_ne_zero _
theorem pwc_ne_zero (k : ℝ) : pwc k ≠ 0 := Complex.exp_ne_zero _

theorem conj_pw (k : ℝ) : conj (pw k) = pwc k := by
  unfold pw pwc
  rw [← Complex.exp_conj]
  congr 1
  simp

theorem pw_add_pwc (k : ℝ) : pw k + pwc k = 2*(Real.cos k : ℂ) := by
  unfold pw pwc
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos]
  ring

theorem pw_inv (k : ℝ) : (pw k)⁻¹ = pwc k := inv_eq_of_mul_eq_one_right (pw_mul_pwc k)
theorem pwc_inv (k : ℝ) : (pwc k)⁻¹ = pw k := by
  rw [← pw_inv, inv_inv]

/-- BdG coefficients A = 2J(1 − cos k) and B = β·2(1 − cos k). -/
noncomputable def Acoef (J k : ℝ) : ℂ := ((2*J*(1 - Real.cos k) : ℝ) : ℂ)
noncomputable def Bcoef (β k : ℝ) : ℂ := ((β*(2*(1 - Real.cos k)) : ℝ) : ℂ)

/-- Bogoliubov ansatz δ_j = u e^{ikj} + w e^{-ikj}, with w = v* in the paper's notation. -/
noncomputable def ansatz (k : ℝ) (u w : ℂ) (j : ℤ) : ℂ := u * pw k ^ j + w * pwc k ^ j

/-- Fourier reduction of eq. (10): the operator maps the ansatz to the same two
plane waves with the coefficients of the BdG problem, where
A = 2J(1 − cos k) and B = β·2(1 − cos k) = 4γ_I(1 − cos k)/L. -/
theorem op10_ansatz (J β k : ℝ) (u w : ℂ) (j : ℤ) :
    op10 J β (ansatz k u w) j =
      pw k ^ j * (Acoef J k * u + I * Bcoef β k * conj w)
      + pwc k ^ j * (Acoef J k * w + I * Bcoef β k * conj u) := by
  have hp := pw_ne_zero k
  have hq := pwc_ne_zero k
  have h1 : pw k ^ (j+1) = pw k ^ j * pw k := zpow_add_one₀ hp j
  have h2 : pw k ^ (j-1) = pw k ^ j * pwc k := by rw [zpow_sub_one₀ hp, pw_inv]
  have h3 : pwc k ^ (j+1) = pwc k ^ j * pwc k := zpow_add_one₀ hq j
  have h4 : pwc k ^ (j-1) = pwc k ^ j * pw k := by rw [zpow_sub_one₀ hq, pwc_inv]
  have c1 : ∀ m : ℤ, conj (pw k ^ m) = pwc k ^ m := fun m => by rw [map_zpow₀, conj_pw]
  have c2 : ∀ m : ℤ, conj (pwc k ^ m) = pw k ^ m := fun m => by
    rw [map_zpow₀, ← conj_pw, Complex.conj_conj]
  have c3 : conj (pw k) = pwc k := conj_pw k
  have c4 : conj (pwc k) = pw k := by rw [← conj_pw, Complex.conj_conj]
  have hs := pw_add_pwc k
  simp only [op10, ansatz, Acoef, Bcoef, map_add, map_mul, c1, c2, h1, h2, h3, h4, c3, c4]
  push_cast at hs ⊢
  linear_combination (-(J:ℂ)*(u * pw k ^ j + w * pwc k ^ j)
      - (β:ℂ)*I*(conj u * pwc k ^ j + conj w * pw k ^ j)) * hs

/-- For sin k ≠ 0 the two plane waves are distinct. -/
theorem pw_ne_pwc (k : ℝ) (hk : Real.sin k ≠ 0) : pw k ≠ pwc k := by
  intro h
  apply hk
  have h' : pw k - pwc k = 2*(Real.sin k : ℂ)*I := by
    unfold pw pwc
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_sin]
    ring
  rw [h, sub_self] at h'
  have : (2*(Real.sin k : ℂ))*I = 0 := h'.symm
  have h2 : (Real.sin k : ℂ) = 0 := by
    rcases mul_eq_zero.mp this with h0 | h0
    · rcases mul_eq_zero.mp h0 with h00 | h00
      · norm_num at h00
      · exact h00
    · exact absurd h0 Complex.I_ne_zero
  exact_mod_cast h2

/-- Eq. (10) holds at every site for the ansatz with frequency ω
(time factors e^{∓iωt}, evaluated at t = 0) iff the two BdG equations hold,
provided sin k ≠ 0. Here the time derivative contributes ω u and −ω w. -/
theorem eq10_mode_iff (J β k ω : ℝ) (u w : ℂ) (hk : Real.sin k ≠ 0) :
    (∀ j : ℤ, (ω:ℂ)*(u * pw k ^ j - w * pwc k ^ j) = op10 J β (ansatz k u w) j) ↔
      ((ω:ℂ)*u = Acoef J k * u + I * Bcoef β k * conj w ∧
       -(ω:ℂ)*w = Acoef J k * w + I * Bcoef β k * conj u) := by
  constructor
  · intro h
    have e0 := h 0
    have e1 := h 1
    rw [op10_ansatz] at e0 e1
    simp only [zpow_zero, zpow_one, one_mul] at e0 e1
    have hX0 : ((ω:ℂ)*u - (Acoef J k * u + I * Bcoef β k * conj w))
        + (-(ω:ℂ)*w - (Acoef J k * w + I * Bcoef β k * conj u)) = 0 := by
      linear_combination e0
    have hX1 : pw k * ((ω:ℂ)*u - (Acoef J k * u + I * Bcoef β k * conj w))
        + pwc k * (-(ω:ℂ)*w - (Acoef J k * w + I * Bcoef β k * conj u)) = 0 := by
      linear_combination e1
    have hne : pw k - pwc k ≠ 0 := sub_ne_zero.mpr (pw_ne_pwc k hk)
    have hX : (ω:ℂ)*u - (Acoef J k * u + I * Bcoef β k * conj w) = 0 := by
      have : (pw k - pwc k) * ((ω:ℂ)*u - (Acoef J k * u + I * Bcoef β k * conj w)) = 0 := by
        linear_combination hX1 - pwc k * hX0
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hne
      · exact h0
    have hY : -(ω:ℂ)*w - (Acoef J k * w + I * Bcoef β k * conj u) = 0 := by
      linear_combination hX0 - hX
    exact ⟨by linear_combination hX, by linear_combination hY⟩
  · rintro ⟨h1, h2⟩ j
    rw [op10_ansatz]
    linear_combination pw k ^ j * h1 + pwc k ^ j * h2

/-- Generic 2×2 BdG problem ω u = A u + iB v, ω v = iB u − A v (σ_z-metric form
of a·𝟙 + B σ_y): a nontrivial mode exists iff ω² = A² − B². -/
theorem bdg_nontrivial_iff (ω A B : ℂ) :
    (∃ u v : ℂ, (u ≠ 0 ∨ v ≠ 0) ∧ ω*u = A*u + I*B*v ∧ ω*v = I*B*u - A*v) ↔
      ω^2 = A^2 - B^2 := by
  constructor
  · rintro ⟨u, v, hne, h1, h2⟩
    have hu : (ω^2 - A^2 + B^2)*u = 0 := by
      linear_combination (ω + A)*h1 + (I*B)*h2 + B^2*u*Complex.I_sq
    have hv : (ω^2 - A^2 + B^2)*v = 0 := by
      linear_combination (ω - A)*h2 + (I*B)*h1 + B^2*v*Complex.I_sq
    have : ω^2 - A^2 + B^2 = 0 := by
      rcases hne with h | h
      · rcases mul_eq_zero.mp hu with h0 | h0
        · exact h0
        · exact absurd h0 h
      · rcases mul_eq_zero.mp hv with h0 | h0
        · exact h0
        · exact absurd h0 h
    linear_combination this
  · intro h
    by_cases hc : I*B = 0 ∧ ω = A
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_, ?_⟩
      · rw [hc.2]; ring
      · have : I*B = 0 := hc.1
        linear_combination -this
    · refine ⟨I*B, ω - A, ?_, ?_, ?_⟩
      · by_contra hz
        push_neg at hz
        exact hc ⟨hz.1, sub_eq_zero.mp hz.2⟩
      · ring
      · linear_combination h - B^2*Complex.I_sq

/-- The paper's eq. (12), squared: ε(k)² = 4J²(1 − 4γ_I²/(J²L²))(1 − cos k)². -/
noncomputable def eq12Sq (J γI L k : ℝ) : ℝ :=
  4*J^2*(1 - 4*γI^2/(J^2*L^2))*(1 - Real.cos k)^2

/-- The BdG problem derived from eq. (10) (A = 2J(1−cos k), B = 4γ_I(1−cos k)/L)
has squared frequency exactly eq. (12)². -/
theorem derived_dispersion_eq12 (J γI L k : ℝ) (hJ : J ≠ 0) (hL : L ≠ 0) :
    (2*J*(1 - Real.cos k))^2 - ((2*γI/L)*(2*(1 - Real.cos k)))^2 = eq12Sq J γI L k := by
  unfold eq12Sq
  field_simp
  ring

/-- Stated threshold: all modes are real iff 4γ_I² ≤ J²L² (i.e. |γ_I| ≤ JL/2). -/
theorem derived_stability_iff (J γI L : ℝ) (hL : L ≠ 0) :
    (∀ k : ℝ, 0 ≤ (2*J*(1 - Real.cos k))^2 - ((2*γI/L)*(2*(1 - Real.cos k)))^2) ↔
      4*γI^2 ≤ J^2*L^2 := by
  have hL2 : 0 < L^2 := by positivity
  have key : ∀ k : ℝ, (2*J*(1 - Real.cos k))^2 - ((2*γI/L)*(2*(1 - Real.cos k)))^2
      = 4*(1 - Real.cos k)^2*(J^2*L^2 - 4*γI^2)/L^2 := by
    intro k; field_simp; ring
  constructor
  · intro h
    have hk := h Real.pi
    rw [key, Real.cos_pi] at hk
    have : 0 ≤ 4*(1 - -1)^2*(J^2*L^2 - 4*γI^2) := by
      have := mul_nonneg hk hL2.le
      rwa [div_mul_cancel₀ _ hL2.ne'] at this
    nlinarith
  · intro h k
    rw [key]
    apply div_nonneg _ hL2.le
    have : 0 ≤ J^2*L^2 - 4*γI^2 := by linarith
    positivity

/-- The zero-energy (Goldstone) mode at k = 0 is preserved for every γ. -/
theorem derived_zero_mode (J γI L : ℝ) :
    (2*J*(1 - Real.cos 0))^2 - ((2*γI/L)*(2*(1 - Real.cos 0)))^2 = 0 := by
  simp

/-! ### Eq. (11) as printed -/

/-- σ_y coefficient printed in eq. (11): (4γ_I/L) sin k. -/
noncomputable def printedB (γI L k : ℝ) : ℝ := 4*γI/L*Real.sin k

/-- Read in the σ_z-metric BdG form (the only reading that can produce imaginary
frequencies), the printed eq. (11) gives ω² = A² − (4γ_I sin k/L)². This
contradicts the stated threshold: for any γ_I ≠ 0 some mode is unstable, even
when 4γ_I² ≤ J²L². -/
theorem printed_eq11_unstable_below_threshold (J γI L : ℝ) (hJ : 0 < J) (hL : 0 < L)
    (hγ : γI ≠ 0) :
    ∃ k : ℝ, (2*J*(1 - Real.cos k))^2 - (printedB γI L k)^2 < 0 := by
  set r := 2*γI^2/(J^2*L^2) with hr
  have hrpos : 0 < r := by rw [hr]; positivity
  set x := max (1 - r) 0 with hx
  have hx0 : 0 ≤ x := by rw [hx]; exact le_max_right _ _
  have hx1 : x < 1 := by rw [hx]; exact max_lt (by linarith) one_pos
  have hxr : 1 - x ≤ r := by
    rcases le_total (1 - r) 0 with h | h
    · rw [hx, max_eq_right h]; linarith
    · rw [hx, max_eq_left h]; linarith
  refine ⟨Real.arccos x, ?_⟩
  rw [printedB, Real.cos_arccos (by linarith) hx1.le, Real.sin_arccos]
  have hsq : Real.sqrt (1 - x^2) ^ 2 = 1 - x^2 := Real.sq_sqrt (by nlinarith)
  have hL2 : 0 < L^2 := by positivity
  have hJ2 : 0 < J^2 := by positivity
  have h1x : 0 < 1 - x := by linarith
  have hsq2 : (4*γI/L*Real.sqrt (1 - x^2))^2 = (4*γI/L)^2*(1 - x^2) := by
    rw [mul_pow, hsq]
  have expand : (2*J*(1 - x))^2 - (4*γI/L*Real.sqrt (1 - x^2))^2
      = 4*(1 - x)*(J^2*L^2*(1 - x) - 4*γI^2*(1 + x))/L^2 := by
    rw [hsq2]; field_simp; ring
  rw [expand]
  apply div_neg_of_neg_of_pos _ hL2
  apply mul_neg_of_pos_of_neg (by linarith)
  have hγ2 : 0 < γI^2 := by positivity
  have hJL : 0 < J^2*L^2 := mul_pos hJ2 hL2
  have hrr : J^2*L^2*r = 2*γI^2 := by rw [hr]; field_simp
  have hle : J^2*L^2*(1 - x) ≤ J^2*L^2*r := mul_le_mul_of_nonneg_left hxr hJL.le
  nlinarith

/-- The derived and printed σ_y coefficients differ, e.g. at k = π. -/
theorem printed_eq11_ne_derived (γI L : ℝ) (hγ : γI ≠ 0) (hL : L ≠ 0) :
    printedB γI L Real.pi ≠ (2*γI/L)*(2*(1 - Real.cos Real.pi)) := by
  rw [printedB, Real.sin_pi, Real.cos_pi]
  intro h
  have h8 : (8:ℝ) * (γI / L) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h8 with h0 | h0
  · norm_num at h0
  · rcases div_eq_zero_iff.mp h0 with h1 | h1
    · exact hγ h1
    · exact hL h1

end External.Solitons.D4NLSE
