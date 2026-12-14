import Mathlib

/-! WCT-09 source layer: F. Biancalana, "Nonlinear wave dynamics in photonic time
crystals", arXiv:2608.13743v1 (PDF sha256 prefix ed845c9f; equations read from
the rendered pages 2–4).

Formalised source statements (reduction chain eq. (6) → (9) → (10,11) → (12,13)):
* eq. (9) with M = u + iv is equivalent to eqs. (10), (11) (`eq9_iff_eq10_11`);
* the polar form eqs. (12), (13), with cos 2θ = (u²−v²)/ρ, sin 2θ = 2uv/ρ (`polar_rho`, `polar_theta`);
* the Hamiltonian H = ρ[½(1−a) + (aΔ/4)cos 2θ] + (3/4)aρ² is conserved by
  eqs. (10), (11) (`hamiltonian_conserved`) and generates eqs. (12), (13) canonically
  (`hamiltonian_generates`);
* complete fixed-point classification inside the gap: the saddle (0,0) and the
  centres (0, ±√(((2+Δ)a−2)/(6a))) (`fixed_points_iff`);
* the eq. (7) gap edges, their width 4Δ/(4−Δ²) and centre 4/(4−Δ²), and the identity
  between the saddle growth rate and the earlier `gainDiscriminant`;
* the eq. (8) n = 2 edges as roots of the q = aΔ/2 boundary quadratics;
* the homoclinic level H = 0: ρ_max = Δ/3 + 2(a−1)/(3a) and eq. (15);
* eq. (16): HasDerivAt, ρ(0) = ρ_max, and the exact reduced ODE
  ρ̇² = (ρ²/4)[a²Δ² − (2(1−a) + 3aρ)²] on the homoclinic level.
Eqs. (18)–(20) were checked numerically only (residual ≤ 1e−10). Not formalised: the
averaging step from eq. (5) to eq. (6), and the coupled-mode spatial model. -/

namespace External.Photonics.NonlinearTimeCrystalsSource

open Complex

/-- Right-hand sides of eqs. (10), (11). -/
noncomputable def F1 (a Δ u v : ℝ) : ℝ := (1/2)*((1 + Δ/2)*a - 1)*v - (3/2)*a*(u^2 + v^2)*v
noncomputable def F2 (a Δ u v : ℝ) : ℝ := -(1/2)*((1 - Δ/2)*a - 1)*u + (3/2)*a*(u^2 + v^2)*u

theorem real_add_I_mul_eq_zero (X Y : ℝ) : (X:ℂ) + I*(Y:ℂ) = 0 ↔ X = 0 ∧ Y = 0 := by
  constructor
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

/-- Eq. (9) at one instant, with Ṁ = du + i dv, is equivalent to eqs. (10), (11). -/
theorem eq9_iff_eq10_11 (a Δ u v du dv : ℝ) :
    I*((du:ℂ) + I*(dv:ℂ)) + (1/2)*(1 - (a:ℂ))*((u:ℂ) + I*(v:ℂ))
      + (1/4)*(a:ℂ)*(Δ:ℂ)*((u:ℂ) - I*(v:ℂ))
      + (3/2)*(a:ℂ)*((u:ℂ)^2 + (v:ℂ)^2)*((u:ℂ) + I*(v:ℂ)) = 0 ↔
    (du = F1 a Δ u v ∧ dv = F2 a Δ u v) := by
  have key : I*((du:ℂ) + I*(dv:ℂ)) + (1/2)*(1 - (a:ℂ))*((u:ℂ) + I*(v:ℂ))
      + (1/4)*(a:ℂ)*(Δ:ℂ)*((u:ℂ) - I*(v:ℂ))
      + (3/2)*(a:ℂ)*((u:ℂ)^2 + (v:ℂ)^2)*((u:ℂ) + I*(v:ℂ))
      = (((-dv + (1/2)*(1-a)*u + (1/4)*a*Δ*u + (3/2)*a*(u^2+v^2)*u) : ℝ) : ℂ)
        + I*(((du + (1/2)*(1-a)*v - (1/4)*a*Δ*v + (3/2)*a*(u^2+v^2)*v) : ℝ) : ℂ) := by
    push_cast
    linear_combination (dv:ℂ) * Complex.I_sq
  rw [key, real_add_I_mul_eq_zero]
  unfold F1 F2
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Eq. (12): ρ̇ = 2(u u̇ + v v̇) = (aΔ/2) ρ sin 2θ with sin 2θ = 2uv/ρ. -/
theorem polar_rho (a Δ u v : ℝ) (h : u^2 + v^2 ≠ 0) :
    2*(u*F1 a Δ u v + v*F2 a Δ u v) = a*Δ/2 * (u^2 + v^2) * (2*u*v/(u^2 + v^2)) := by
  unfold F1 F2
  field_simp
  ring

/-- Eq. (13): ρ θ̇ = u v̇ − v u̇ = ρ[½(1 − a + (aΔ/2) cos 2θ) + (3/2) a ρ], cos 2θ = (u²−v²)/ρ. -/
theorem polar_theta (a Δ u v : ℝ) (h : u^2 + v^2 ≠ 0) :
    u*F2 a Δ u v - v*F1 a Δ u v =
      (u^2 + v^2) * ((1/2)*(1 - a + a*Δ/2*((u^2 - v^2)/(u^2 + v^2))) + (3/2)*a*(u^2 + v^2)) := by
  unfold F1 F2
  field_simp
  ring

/-- Hamiltonian in Cartesian form. -/
noncomputable def Ham (a Δ u v : ℝ) : ℝ :=
  (1/2)*(1 - a)*(u^2 + v^2) + (a*Δ/4)*(u^2 - v^2) + (3/4)*a*(u^2 + v^2)^2

/-- H is conserved along every solution of eqs. (10), (11). -/
theorem hamiltonian_conserved (a Δ : ℝ) (U V : ℝ → ℝ)
    (hU : ∀ t, HasDerivAt U (F1 a Δ (U t) (V t)) t)
    (hV : ∀ t, HasDerivAt V (F2 a Δ (U t) (V t)) t) (t : ℝ) :
    Ham a Δ (U t) (V t) = Ham a Δ (U 0) (V 0) := by
  let E : ℝ → ℝ := fun s => (1/2)*(1 - a)*(U s^2 + V s^2) + (a*Δ/4)*(U s^2 - V s^2)
    + (3/4)*a*(U s^2 + V s^2)^2
  have hE : ∀ s, HasDerivAt E 0 s := by
    intro s
    have h1 := (hU s).pow 2
    have h2 := (hV s).pow 2
    have hsum := h1.add h2
    have hdiff := h1.sub h2
    have hsq := hsum.pow 2
    have := ((hsum.const_mul ((1/2)*(1 - a))).add (hdiff.const_mul (a*Δ/4))).add
      (hsq.const_mul ((3/4)*a))
    convert this using 1
    unfold F1 F2
    push_cast
    ring
  have hc := is_const_of_deriv_eq_zero
    (fun s => (hE s).differentiableAt) (fun s => (hE s).deriv) t 0
  exact hc

/-- Polar Hamiltonian H(ρ, θ). -/
noncomputable def HamPolar (a Δ ρ θ : ℝ) : ℝ :=
  ρ*((1/2)*(1 - a) + (a*Δ/4)*Real.cos (2*θ)) + (3/4)*a*ρ^2

/-- Canonical structure: ∂H/∂ρ is the right side of eq. (13) and −∂H/∂θ that of eq. (12). -/
theorem hamiltonian_generates (a Δ ρ θ : ℝ) :
    HasDerivAt (fun r => HamPolar a Δ r θ)
      ((1/2)*(1 - a + a*Δ/2*Real.cos (2*θ)) + (3/2)*a*ρ) ρ ∧
    HasDerivAt (fun φ => HamPolar a Δ ρ φ) (-(a*Δ/2*ρ*Real.sin (2*θ))) θ := by
  constructor
  · show HasDerivAt (fun r => r*((1/2)*(1 - a) + (a*Δ/4)*Real.cos (2*θ)) + (3/4)*a*r^2) _ ρ
    have h := ((hasDerivAt_id' ρ).mul_const ((1/2)*(1 - a) + (a*Δ/4)*Real.cos (2*θ))).add
      ((hasDerivAt_pow 2 ρ).const_mul ((3/4)*a))
    convert h using 1
    push_cast
    ring
  · show HasDerivAt (fun φ => ρ*((1/2)*(1 - a) + (a*Δ/4)*Real.cos (2*φ)) + (3/4)*a*ρ^2) _ θ
    have hc : HasDerivAt (fun φ => Real.cos (2*φ)) (-Real.sin (2*θ) * 2) θ := by
      have := (Real.hasDerivAt_cos (2*θ)).comp θ ((hasDerivAt_id' θ).const_mul 2)
      simpa using this
    have h := ((hc.const_mul (a*Δ/4)).const_add ((1/2)*(1 - a))).const_mul ρ
    have h2 := h.add_const ((3/4)*a*ρ^2)
    convert h2 using 1
    ring

/-- Polar and Cartesian Hamiltonians agree: with ρ = u²+v² and cos 2θ = (u²−v²)/ρ. -/
theorem hamPolar_eq_ham (a Δ r θ : ℝ) :
    HamPolar a Δ (r^2) θ = Ham a Δ (r*Real.cos θ) (r*Real.sin θ) := by
  unfold HamPolar Ham
  have hs := Real.sin_sq_add_cos_sq (x := θ)
  rw [Real.cos_two_mul]
  have e1 : (r*Real.cos θ)^2 + (r*Real.sin θ)^2 = r^2 := by linear_combination r^2*hs
  rw [e1]
  linear_combination (a*Δ/4*r^2)*hs

/-- Complete fixed-point classification of eqs. (10), (11) strictly inside the n = 1 gap. -/
theorem fixed_points_iff (a Δ u v : ℝ) (ha : 0 < a) (hhi : (1 - Δ/2)*a < 1) :
    (F1 a Δ u v = 0 ∧ F2 a Δ u v = 0) ↔
      (u = 0 ∧ v = 0) ∨ (u = 0 ∧ v^2 = ((2 + Δ)*a - 2)/(6*a)) := by
  have ha0 : a ≠ 0 := ha.ne'
  have f1 : F1 a Δ u v = v*((1/2)*((1 + Δ/2)*a - 1) - (3/2)*a*(u^2 + v^2)) := by unfold F1; ring
  have f2 : F2 a Δ u v = u*((3/2)*a*(u^2 + v^2) - (1/2)*((1 - Δ/2)*a - 1)) := by unfold F2; ring
  rw [f1, f2]
  constructor
  · rintro ⟨h1, h2⟩
    have hu : u = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact h
      · exfalso
        have : 0 ≤ (3/2)*a*(u^2 + v^2) := by positivity
        linarith
    rcases mul_eq_zero.mp h1 with h | h
    · exact Or.inl ⟨hu, h⟩
    · right
      refine ⟨hu, ?_⟩
      rw [hu] at h
      field_simp
      linarith
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · subst hu hv; simp
    · subst hu
      refine ⟨?_, by simp⟩
      have : (1/2)*((1 + Δ/2)*a - 1) - (3/2)*a*((0:ℝ)^2 + v^2) = 0 := by
        rw [hv]; field_simp; ring
      rw [this, mul_zero]

/-- Eq. (7): with q = aΔ/2, the first Bragg gap 1 − q < a < 1 + q is
(1 + Δ/2)⁻¹ < a < (1 − Δ/2)⁻¹ for 0 < Δ < 2. -/
theorem eq7_gap_iff (a Δ : ℝ) (hΔ : 0 < Δ) (hΔ2 : Δ < 2) :
    (1 - a*Δ/2 < a ∧ a < 1 + a*Δ/2) ↔ ((1 + Δ/2)⁻¹ < a ∧ a < (1 - Δ/2)⁻¹) := by
  have hp : 0 < 1 + Δ/2 := by linarith
  have hm : 0 < 1 - Δ/2 := by linarith
  rw [inv_lt_iff_one_lt_mul₀' hp, inv_eq_one_div, lt_div_iff₀ hm]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

/-- Gap width and centre (the centre a₀ = 4/(4 − Δ²) of the text). -/
theorem eq7_width_centre (Δ : ℝ) (hΔ2 : Δ^2 < 4) :
    (1 - Δ/2)⁻¹ - (1 + Δ/2)⁻¹ = 4*Δ/(4 - Δ^2) ∧
      ((1 - Δ/2)⁻¹ + (1 + Δ/2)⁻¹)/2 = 4/(4 - Δ^2) := by
  have h1 : 1 - Δ/2 ≠ 0 := by intro h; nlinarith
  have h2 : 1 + Δ/2 ≠ 0 := by intro h; nlinarith
  have h3 : 4 - Δ^2 ≠ 0 := by intro h; linarith
  have h1' : 2 - Δ ≠ 0 := by intro h; apply h1; linarith
  have h2' : 2 + Δ ≠ 0 := by intro h; apply h2; linarith
  have e1 : (1 - Δ/2)⁻¹ = 2/(2 - Δ) := by field_simp
  have e2 : (1 + Δ/2)⁻¹ = 2/(2 + Δ) := by field_simp
  have e3 : (4:ℝ) - Δ^2 = (2 - Δ)*(2 + Δ) := by ring
  rw [e1, e2, e3]
  constructor <;> field_simp <;> ring

/-- The saddle at the origin: the linearisation u̇ = α v, v̇ = −β u has growth rate
λ² = −αβ, which equals gainDiscriminant/4 = ((aΔ/2)² − (a−1)²)/4. -/
theorem saddle_rate (a Δ : ℝ) :
    -((1/2)*((1 + Δ/2)*a - 1) * ((1/2)*((1 - Δ/2)*a - 1))) = ((a*Δ/2)^2 - (a - 1)^2)/4 := by
  ring

theorem gap_iff_positive_rate (a Δ : ℝ) (ha : 0 < a) (hΔ : 0 < Δ) :
    (1 < (1 + Δ/2)*a ∧ (1 - Δ/2)*a < 1) ↔ (a - 1)^2 < (a*Δ/2)^2 := by
  have hq : 0 < a*Δ/2 := by positivity
  constructor
  · rintro ⟨h1, h2⟩
    have : |a - 1| < a*Δ/2 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    calc (a - 1)^2 = |a - 1|^2 := (sq_abs _).symm
      _ < (a*Δ/2)^2 := by gcongr
  · intro h
    have := abs_lt_of_sq_lt_sq' h hq.le
    constructor <;> nlinarith [this.1, this.2]

/-- Eq. (8) edges solve the n = 2 boundary quadratics with q = aΔ/2:
lower edge 4 − q²/12 = a, upper edge 4 + 5q²/12 = a. -/
theorem eq8_lower_root (Δ : ℝ) (hΔ : Δ ≠ 0) :
    let L := 8*(Real.sqrt (9 + 3*Δ^2) - 3)/Δ^2
    4 - (L*Δ/2)^2/12 = L := by
  intro L
  have hs : Real.sqrt (9 + 3*Δ^2)^2 = 9 + 3*Δ^2 := Real.sq_sqrt (by positivity)
  simp only [L]
  generalize Real.sqrt (9 + 3*Δ^2) = s at hs ⊢
  have e : 4 - (8*(s - 3)/Δ^2*Δ/2)^2/12 - 8*(s - 3)/Δ^2
      = ((-4/3)*(s^2 - 9 - 3*Δ^2))/Δ^2 := by
    field_simp; ring
  have : 4 - (8*(s - 3)/Δ^2*Δ/2)^2/12 - 8*(s - 3)/Δ^2 = 0 := by rw [e, hs]; ring
  linarith

theorem eq8_upper_root (Δ : ℝ) (hΔ : Δ ≠ 0) (h15 : 15*Δ^2 ≤ 9) :
    let U := (24 - 8*Real.sqrt (9 - 15*Δ^2))/(5*Δ^2)
    4 + 5*(U*Δ/2)^2/12 = U := by
  intro U
  have hs : Real.sqrt (9 - 15*Δ^2)^2 = 9 - 15*Δ^2 := Real.sq_sqrt (by linarith)
  have e : 4 + 5*(U*Δ/2)^2/12 - U
      = (64*Real.sqrt (9 - 15*Δ^2)^2 - 576 + 960*Δ^2)/(240*Δ^2) := by
    simp only [U]; field_simp; ring
  have : 4 + 5*(U*Δ/2)^2/12 - U = 0 := by rw [e, hs]; ring
  linarith

/-- The homoclinic level H = 0 (the saddle's level) with ρ ≠ 0. -/
theorem homoclinic_level (a Δ ρ θ : ℝ) (ha : a ≠ 0) (hρ : ρ ≠ 0) :
    HamPolar a Δ ρ θ = 0 ↔ ρ = -(2*(1 - a) + a*Δ*Real.cos (2*θ))/(3*a) := by
  unfold HamPolar
  constructor
  · intro h
    have : ρ*((1/2)*(1 - a) + (a*Δ/4)*Real.cos (2*θ) + (3/4)*a*ρ) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hρ
    · field_simp; linarith
  · intro h
    rw [h]; field_simp; ring

/-- Maximum amplitude on the homoclinic orbit (text below eq. 14). -/
theorem rho_max (a Δ θ : ℝ) (ha : 0 < a) (hΔ : 0 < Δ) :
    -(2*(1 - a) + a*Δ*Real.cos (2*θ))/(3*a) ≤ Δ/3 + 2*(a - 1)/(3*a) ∧
      -(2*(1 - a) + a*Δ*(-1))/(3*a) = Δ/3 + 2*(a - 1)/(3*a) := by
  have hc := Real.neg_one_le_cos (x := 2*θ)
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have : Δ/3 + 2*(a - 1)/(3*a) = (a*Δ + 2*(a - 1))/(3*a) := by field_simp; ring
    rw [this, div_mul_cancel₀ _ (by positivity)]
    nlinarith [mul_pos ha hΔ]
  · field_simp; ring

/-- Eq. (15): ρ = 0 on the homoclinic branch iff cos 2θ = 2(a−1)/(aΔ); inside the gap
this value lies strictly in (−1, 1), so θ_i = ½ arccos(·) is well defined. -/
theorem eq15_initial_angle (a Δ θ : ℝ) (ha : 0 < a) (hΔ : 0 < Δ) :
    -(2*(1 - a) + a*Δ*Real.cos (2*θ))/(3*a) = 0 ↔ Real.cos (2*θ) = 2*(a - 1)/(a*Δ) := by
  have h1 : (3*a) ≠ 0 := by positivity
  have h2 : a*Δ ≠ 0 := by positivity
  rw [div_eq_zero_iff, eq_div_iff h2]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h h1
  · intro h; left; linarith

theorem eq15_in_range (a Δ : ℝ) (ha : 0 < a) (hΔ : 0 < Δ) (hgap : (a - 1)^2 < (a*Δ/2)^2) :
    |2*(a - 1)/(a*Δ)| < 1 := by
  have hq : 0 < a*Δ/2 := by positivity
  have h := abs_lt_of_sq_lt_sq' hgap hq.le
  rw [abs_lt]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith [h.1]
  · rw [div_lt_iff₀ (by positivity)]; linarith [h.2]

/-! ### Eq. (16) -/

noncomputable def solN (a Δ : ℝ) : ℝ := a*(8 + a*(Δ^2 - 4)) - 4
noncomputable def solC (a Δ : ℝ) : ℝ := (1/2)*a*Real.sqrt (Δ^2 - 4*(a - 1)^2/a^2)
noncomputable def solE (a Δ τ : ℝ) : ℝ := 2*(1 - a) + a*Δ*Real.cosh (solC a Δ * τ)

/-- Eq. (16). -/
noncomputable def rho16 (a Δ τ : ℝ) : ℝ := (1/(3*a)) * (solN a Δ / solE a Δ τ)

theorem solE_pos (a Δ τ : ℝ) (ha : 0 < a) (hΔ : 0 < Δ) (hgap : (a - 1)^2 < (a*Δ/2)^2) :
    0 < solE a Δ τ := by
  have hq : 0 < a*Δ/2 := by positivity
  have h := abs_lt_of_sq_lt_sq' hgap hq.le
  have hch := Real.one_le_cosh (solC a Δ * τ)
  have hB : 0 < a*Δ := by positivity
  unfold solE
  nlinarith [h.1, h.2, mul_le_mul_of_nonneg_left hch hB.le]

theorem four_solC_sq (a Δ : ℝ) (ha : 0 < a) (hgap : (a - 1)^2 < (a*Δ/2)^2) :
    4*(solC a Δ)^2 = solN a Δ := by
  have harg : 0 ≤ Δ^2 - 4*(a - 1)^2/a^2 := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith
  have ha0 : a ≠ 0 := ha.ne'
  unfold solC solN
  rw [mul_pow, mul_pow, Real.sq_sqrt harg]
  field_simp
  ring

/-- ρ(0) equals ρ_max. -/
theorem rho16_zero (a Δ : ℝ) (ha : 0 < a) (hΔ : 0 < Δ) (hgap : (a - 1)^2 < (a*Δ/2)^2) :
    rho16 a Δ 0 = Δ/3 + 2*(a - 1)/(3*a) := by
  have hE := solE_pos a Δ 0 ha hΔ hgap
  have ha0 : a ≠ 0 := ha.ne'
  unfold rho16 solN
  unfold solE at hE ⊢
  simp only [mul_zero, Real.cosh_zero, mul_one] at hE ⊢
  have hE0 := hE.ne'
  field_simp
  ring

/-- Derivative of eq. (16). -/
theorem rho16_hasDerivAt (a Δ τ : ℝ) (ha : 0 < a) (hΔ : 0 < Δ)
    (hgap : (a - 1)^2 < (a*Δ/2)^2) :
    HasDerivAt (rho16 a Δ)
      (-(1/(3*a)) * solN a Δ * (a*Δ*Real.sinh (solC a Δ * τ)*solC a Δ) / (solE a Δ τ)^2) τ := by
  have hE := solE_pos a Δ τ ha hΔ hgap
  have hch : HasDerivAt (fun t => Real.cosh (solC a Δ * t))
      (Real.sinh (solC a Δ * τ) * solC a Δ) τ := by
    have := (Real.hasDerivAt_cosh (solC a Δ * τ)).comp τ ((hasDerivAt_id τ).const_mul (solC a Δ))
    simpa using this
  have hEd : HasDerivAt (solE a Δ) (a*Δ*(Real.sinh (solC a Δ * τ) * solC a Δ)) τ := by
    have := (hch.const_mul (a*Δ)).const_add (2*(1 - a))
    exact this
  have hq := (hasDerivAt_const τ (solN a Δ)).div hEd hE.ne'
  have h := hq.const_mul (1/(3*a))
  have ha0 : a ≠ 0 := ha.ne'
  have hE0 := hE.ne'
  unfold rho16
  convert h using 1
  ring

/-- Eq. (16) satisfies the reduced homoclinic ODE ρ̇² = (ρ²/4)[a²Δ² − (2(1−a) + 3aρ)²],
the H = 0 consequence of eqs. (12)–(13). -/
theorem rho16_ode (a Δ τ : ℝ) (ha : 0 < a) (hΔ : 0 < Δ) (hgap : (a - 1)^2 < (a*Δ/2)^2) :
    (-(1/(3*a)) * solN a Δ * (a*Δ*Real.sinh (solC a Δ * τ)*solC a Δ) / (solE a Δ τ)^2)^2 =
      (rho16 a Δ τ)^2/4 * (a^2*Δ^2 - (2*(1 - a) + 3*a*rho16 a Δ τ)^2) := by
  have hE := solE_pos a Δ τ ha hΔ hgap
  have hc := four_solC_sq a Δ ha hgap
  have hS := Real.cosh_sq (x := solC a Δ * τ)
  have hEdef : solE a Δ τ = 2*(1 - a) + a*Δ*Real.cosh (solC a Δ * τ) := rfl
  have hNdef : solN a Δ = (a*Δ)^2 - (2*(1 - a))^2 := by unfold solN; ring
  set S := Real.sinh (solC a Δ * τ)
  set Ch := Real.cosh (solC a Δ * τ)
  set c := solC a Δ
  set E := solE a Δ τ
  set N := solN a Δ
  have ha0 : a ≠ 0 := ha.ne'
  have hE0 : E ≠ 0 := hE.ne'
  have key : 4*(a*Δ)^2*c^2*S^2 = (a*Δ)^2*E^2 - (2*(1 - a)*E + N)^2 := by
    rw [hEdef]
    linear_combination (a*Δ)^2*S^2*hc - N*(a*Δ)^2*hS + (N + (2*(1 - a) + a*Δ*Ch)^2)*hNdef
  have h1 : (-(1/(3*a)) * N * (a*Δ*S*c) / E^2)^2 = N^2*(a*Δ)^2*c^2*S^2/(9*a^2*E^4) := by
    field_simp; ring
  have h2 : (1/(3*a) * (N / E))^2/4 * (a^2*Δ^2 - (2*(1 - a) + 3*a*(1/(3*a) * (N / E)))^2)
      = N^2*((a*Δ)^2*E^2 - (2*(1 - a)*E + N)^2)/(36*a^2*E^4) := by
    field_simp; ring
  show (-(1/(3*a)) * N * (a*Δ*S*c) / E^2)^2 =
    (1/(3*a) * (N / E))^2/4 * (a^2*Δ^2 - (2*(1 - a) + 3*a*(1/(3*a) * (N / E)))^2)
  rw [h1, h2, ← key]
  field_simp
  ring

end External.Photonics.NonlinearTimeCrystalsSource
