import Mathlib
import External.Topology.WindingEngineering

/-! WCT-06 source layer.

Source text used: X.-L. Li, M. Gong, Y.-H. Wang, L.-C. Zhao, "Topological charges engineered
by density zeros", arXiv:2412.07101v2 (v1 title "Manipulating topological charges via
engineering zeros of wave functions"), arXiv dataset mirror, PDF sha256 prefixes 9623179f (v1),
44cb3fe0 (v2). Identification with doi:10.1103/l9b2-pt7r ("Engineering the winding number of
a toroidal Bose condensate by accelerating dark solitons") is by content only (toroidal BEC,
dark-soliton acceleration, winding number Q_w, ⁸⁷Rb parameters); the titles differ, so the
match is recorded as probable, not certain.

Formalised from the source (x = Rθ, ψ_gs = 1, g_ds = 1, background velocity v_b = 0 so v = v_r):
* eq. (2): the dark-soliton factor ψ = i v + k tanh(k x), k = √(1 − v²), solves the
  co-moving 1D Gross–Pitaevskii profile equation −i v ψ' + ψ = −½ψ'' + |ψ|²ψ (`gp_profile`);
* density |ψ|² = 1 − k² sech²(kx) with minimum v², so a density zero occurs iff v_r = 0;
* a continuous phase lift θ along the soliton, its limits at x → ±∞, and the phase jump
  Δϕ(v) = −2 arctan(√(1 − v²)/v) (`lift_pos`, `lift_neg`, `path_limits_*`, `jump_*`);
* eq. (4): Δϕ → ∓π as v_r → 0± (`eq4_right`, `eq4_left`), hence a 2π jump at each density zero;
* eq. (3): Δϕ + 2πR v_b = 2πQ_w, so a 2π jump with continuous v_b changes Q_w by exactly ±1,
  with sign fixed by the crossing direction (`winding_step`).

Comparison with the earlier reduced module `WindingEngineering`: its `grayJump u = 2 arccos u`
agrees with the source Δϕ only modulo 2π (`source_vs_grayJump_*`). Its theorem
`acceleration_changes_winding` assumes the background phase is restored and uses
grayJump(−1) = 2π at a velocity where the soliton has vanished; along the actual wave function
the phase change there is 0 (`no_soliton_at_unit_speed`), and under eq. (3) the unit winding
change is then carried entirely by the background current (`background_carries_winding`).
The reduced theorem's net count (+1) agrees with the source; its mechanism does not.

Not formalised: the 2D energy functional eq. (1), the impurity / bright-soliton coupling, the
spin-soliton oscillation, the two-soliton protocol and all numerics. -/

namespace External.Topology.WindingEngineeringSource

open Real Filter _root_.Topology

/-- k = √(1 − v²). -/
noncomputable def kk (v : ℝ) : ℝ := Real.sqrt (1 - v^2)

/-- Real part of the eq. (2) soliton factor; the imaginary part is the constant v. -/
noncomputable def reψ (v x : ℝ) : ℝ := kk v * Real.tanh (kk v * x)

theorem kk_sq (v : ℝ) (hv : v^2 ≤ 1) : kk v ^ 2 = 1 - v^2 := by
  unfold kk; rw [Real.sq_sqrt (by linarith)]

theorem continuous_kk : Continuous kk := by
  show Continuous (fun v : ℝ => Real.sqrt (1 - v^2))
  exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))

/-! ### Eq. (2) solves the co-moving GP profile equation -/

theorem tanh_profile_deriv (k x : ℝ) :
    HasDerivAt (fun x => k * Real.tanh (k*x)) (k^2 - (k * Real.tanh (k*x))^2) x := by
  have hc : HasDerivAt (fun x => Real.cosh (k*x)) (Real.sinh (k*x) * k) x := by
    simpa using ((hasDerivAt_id x).const_mul k).cosh
  have hs : HasDerivAt (fun x => Real.sinh (k*x)) (Real.cosh (k*x) * k) x := by
    simpa using ((hasDerivAt_id x).const_mul k).sinh
  have hc0 : Real.cosh (k*x) ≠ 0 := (Real.cosh_pos _).ne'
  have h := (hs.div hc hc0).const_mul k
  simp only [Real.tanh_eq_sinh_div_cosh]
  convert h using 1
  first | (field_simp; done) | (field_simp; ring)

theorem tanh_profile_deriv2 (k x : ℝ) :
    HasDerivAt (fun x => k^2 - (k * Real.tanh (k*x))^2)
      (-2 * (k^2 - (k * Real.tanh (k*x))^2) * (k * Real.tanh (k*x))) x := by
  have h := ((tanh_profile_deriv k x).pow 2).const_sub (k^2)
  convert h using 1
  first | (push_cast; ring) | (norm_num; done) | (norm_num; ring) | (simp; ring)

/-- With a = Re ψ, a' = k² − a², a'' = −2(k² − a²)a and k² = 1 − v², the complex profile
ψ = a + i v satisfies −i v ψ' + ψ = −½ ψ'' + |ψ|² ψ (the GP equation
i∂_tΨ = −½∂_x²Ψ + |Ψ|²Ψ for Ψ = ψ(x − vt) e^{−it}). -/
theorem gp_profile (v k a : ℝ) (hk : k^2 = 1 - v^2) :
    -Complex.I * v * ((k^2 - a^2 : ℝ) : ℂ) + ((a : ℂ) + Complex.I * v) =
      -(1/2) * ((-2 * (k^2 - a^2) * a : ℝ) : ℂ) + ((a^2 + v^2 : ℝ) : ℂ) * ((a : ℂ) + Complex.I * v) := by
  have hkc : (k:ℂ)^2 = 1 - (v:ℂ)^2 := by exact_mod_cast hk
  push_cast
  linear_combination (-(Complex.I * v + a)) * hkc

/-! ### Density: a zero occurs iff v_r = 0 -/

theorem density_eq (v x : ℝ) (hv : v^2 ≤ 1) :
    reψ v x ^ 2 + v^2 = 1 - kk v ^ 2 * (1 - Real.tanh (kk v * x) ^ 2) := by
  unfold reψ; rw [mul_pow, kk_sq v hv]; ring

theorem density_min (v x : ℝ) : v^2 ≤ reψ v x ^ 2 + v^2 := by nlinarith [sq_nonneg (reψ v x)]

theorem density_zero_iff (v : ℝ) : (∃ x, reψ v x ^ 2 + v^2 = 0) ↔ v = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    have : v^2 = 0 := by nlinarith [sq_nonneg (reψ v x), sq_nonneg v]
    exact (pow_eq_zero_iff two_ne_zero).mp this
  · intro hv
    refine ⟨0, ?_⟩
    simp [reψ, hv]

/-! ### Continuous phase lift and the phase jump -/

theorem lift_pos (a v : ℝ) (hv : 0 < v) :
    Real.cos (π/2 - Real.arctan (a/v)) * Real.sqrt (a^2 + v^2) = a ∧
      Real.sin (π/2 - Real.arctan (a/v)) * Real.sqrt (a^2 + v^2) = v := by
  have hv0 : v ≠ 0 := hv.ne'
  have hpos : 0 < a^2 + v^2 := add_pos_of_nonneg_of_pos (sq_nonneg a) (pow_pos hv 2)
  have hsq : 0 < Real.sqrt (a^2 + v^2) := Real.sqrt_pos.mpr hpos
  have hsq0 := hsq.ne'
  have e : 1 + (a/v)^2 = (a^2 + v^2)/v^2 := by
    first | (field_simp; done) | (field_simp; ring)
  have hs : Real.sqrt (1 + (a/v)^2) = Real.sqrt (a^2 + v^2)/v := by
    rw [e, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hv.le]
  rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.sin_arctan, Real.cos_arctan, hs]
  constructor
  · first | (field_simp; done) | (field_simp; ring)
  · first | (field_simp; done) | (field_simp; ring)

theorem lift_neg (a v : ℝ) (hv : v < 0) :
    Real.cos (-(π/2) - Real.arctan (a/v)) * Real.sqrt (a^2 + v^2) = a ∧
      Real.sin (-(π/2) - Real.arctan (a/v)) * Real.sqrt (a^2 + v^2) = v := by
  obtain ⟨h1, h2⟩ := lift_pos a (-v) (by linarith)
  have e : -(π/2) - Real.arctan (a/v) = -(π/2 - Real.arctan (a/(-v))) := by
    rw [div_neg, Real.arctan_neg]; ring
  rw [neg_sq] at h1 h2
  rw [e, Real.cos_neg, Real.sin_neg]
  exact ⟨h1, by linarith⟩

/-- Phase lift for v > 0 and for v < 0 (continuous in a, hence along x). -/
noncomputable def thetaP (v a : ℝ) : ℝ := π/2 - Real.arctan (a/v)
noncomputable def thetaN (v a : ℝ) : ℝ := -(π/2) - Real.arctan (a/v)

/-- The source phase jump across one soliton. -/
noncomputable def phaseJump (v : ℝ) : ℝ := -2 * Real.arctan (kk v / v)

theorem jump_pos (v : ℝ) : thetaP v (kk v) - thetaP v (-kk v) = phaseJump v := by
  unfold thetaP phaseJump; rw [neg_div, Real.arctan_neg]; ring

theorem jump_neg (v : ℝ) : thetaN v (kk v) - thetaN v (-kk v) = phaseJump v := by
  unfold thetaN phaseJump; rw [neg_div, Real.arctan_neg]; ring

theorem tanh_eq_exp (x : ℝ) :
    Real.tanh x = (1 - Real.exp (-x)^2)/(1 + Real.exp (-x)^2) := by
  have hx : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hb : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
  have hd : 1 + Real.exp (-x)^2 ≠ 0 := by positivity
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, div_div_div_cancel_right₀ two_ne_zero,
    div_eq_div_iff hb hd]
  linear_combination (2 * Real.exp (-x)) * hx

theorem tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have he : Tendsto (fun x : ℝ => Real.exp (-x)^2) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.pow 2
  have c1 : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := (c1.sub he).div (c1.add he) (by norm_num)
  rw [show Real.tanh = fun x => (1 - Real.exp (-x)^2)/(1 + Real.exp (-x)^2) from funext tanh_eq_exp]
  simpa using h

theorem tendsto_tanh_atBot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have h := (tendsto_tanh_atTop.comp tendsto_neg_atBot_atTop).neg
  convert h using 1
  funext x; simp [Function.comp, Real.tanh_neg]

theorem reψ_atTop (v : ℝ) : Tendsto (reψ v) atTop (𝓝 (kk v)) := by
  have hk0 : 0 ≤ kk v := Real.sqrt_nonneg _
  rcases hk0.lt_or_eq with hk | hk
  · have := (tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop hk)).const_mul (kk v)
    show Tendsto (fun x => kk v * Real.tanh (kk v * x)) atTop _
    simpa [Function.comp] using this
  · have e : reψ v = fun _ => 0 := by funext x; simp [reψ, ← hk]
    rw [e, ← hk]; exact tendsto_const_nhds

theorem reψ_atBot (v : ℝ) : Tendsto (reψ v) atBot (𝓝 (-kk v)) := by
  have hk0 : 0 ≤ kk v := Real.sqrt_nonneg _
  rcases hk0.lt_or_eq with hk | hk
  · have := (tendsto_tanh_atBot.comp (tendsto_id.const_mul_atBot hk)).const_mul (kk v)
    show Tendsto (fun x => kk v * Real.tanh (kk v * x)) atBot _
    simpa [Function.comp] using this
  · have e : reψ v = fun _ => 0 := by funext x; simp [reψ, ← hk]
    rw [e, ← hk, neg_zero]; exact tendsto_const_nhds

theorem continuous_thetaP (v : ℝ) : Continuous (thetaP v) := by
  show Continuous (fun a => π/2 - Real.arctan (a/v))
  exact continuous_const.sub (Real.continuous_arctan.comp (continuous_id.div_const v))

theorem continuous_thetaN (v : ℝ) : Continuous (thetaN v) := by
  show Continuous (fun a => -(π/2) - Real.arctan (a/v))
  exact continuous_const.sub (Real.continuous_arctan.comp (continuous_id.div_const v))

/-- The lifted phase along the soliton has limits θ(±k) at x → ±∞; their difference is Δϕ. -/
theorem path_limits_pos (v : ℝ) :
    Tendsto (fun x => thetaP v (reψ v x)) atTop (𝓝 (thetaP v (kk v))) ∧
      Tendsto (fun x => thetaP v (reψ v x)) atBot (𝓝 (thetaP v (-kk v))) :=
  ⟨((continuous_thetaP v).tendsto _).comp (reψ_atTop v),
    ((continuous_thetaP v).tendsto _).comp (reψ_atBot v)⟩

theorem path_limits_neg (v : ℝ) :
    Tendsto (fun x => thetaN v (reψ v x)) atTop (𝓝 (thetaN v (kk v))) ∧
      Tendsto (fun x => thetaN v (reψ v x)) atBot (𝓝 (thetaN v (-kk v))) :=
  ⟨((continuous_thetaN v).tendsto _).comp (reψ_atTop v),
    ((continuous_thetaN v).tendsto _).comp (reψ_atBot v)⟩

/-! ### Eq. (4): limits of the phase jump at the density zero -/

theorem kk_tendsto (l : Filter ℝ) (hl : l ≤ 𝓝 0) : Tendsto kk l (𝓝 1) := by
  have h : Tendsto kk (𝓝 0) (𝓝 (kk 0)) := continuous_kk.tendsto 0
  have h0 : kk 0 = 1 := by simp [kk]
  rw [h0] at h
  exact h.mono_left hl

theorem eq4_right : Tendsto phaseJump (𝓝[>] 0) (𝓝 (-π)) := by
  have hq : Tendsto (fun v => kk v * v⁻¹) (𝓝[>] 0) atTop :=
    Filter.Tendsto.pos_mul_atTop one_pos (kk_tendsto _ nhdsWithin_le_nhds) tendsto_inv_nhdsGT_zero
  have ha := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hq
  have h := ha.const_mul (-2)
  rw [show (-2) * (π/2) = -π by ring] at h
  show Tendsto (fun v => -2 * Real.arctan (kk v / v)) _ _
  simpa [div_eq_mul_inv, Function.comp] using h

theorem eq4_left : Tendsto phaseJump (𝓝[<] 0) (𝓝 π) := by
  have hq : Tendsto (fun v => kk v * v⁻¹) (𝓝[<] 0) atBot :=
    Filter.Tendsto.pos_mul_atBot one_pos (kk_tendsto _ nhdsWithin_le_nhds) tendsto_inv_zero_atBot
  have ha := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hq
  have h := ha.const_mul (-2)
  rw [show (-2) * (-(π/2)) = π by ring] at h
  show Tendsto (fun v => -2 * Real.arctan (kk v / v)) _ _
  simpa [div_eq_mul_inv, Function.comp] using h

/-- The two one-sided limits differ by exactly 2π. -/
theorem jump_at_zero : π - (-π) = 2*π := by ring

/-! ### Eq. (3): the winding update -/

/-- Eq. (3) before and after a crossing with continuous background velocity: a phase-jump
change of +2π (crossing v_r from + to −) raises Q_w by one; −2π lowers it by one. -/
theorem winding_step (R vb Δ1 Δ2 : ℝ) (Q1 Q2 : ℤ)
    (h1 : Δ1 + 2*π*R*vb = 2*π*Q1) (h2 : Δ2 + 2*π*R*vb = 2*π*Q2) (s : ℤ) (hj : Δ2 - Δ1 = 2*π*s) :
    Q2 = Q1 + s := by
  have hp : (2*π) ≠ 0 := by positivity
  have : (2*π)*(Q2:ℝ) = (2*π)*((Q1:ℝ) + s) := by linear_combination h1 - h2 + hj
  exact_mod_cast mul_left_cancel₀ hp this

/-! ### Comparison with the reduced module -/

open External.Topology.WindingEngineering in
theorem source_vs_grayJump_pos (v : ℝ) (h0 : 0 < v) :
    phaseJump v = grayJump (-v) - 2*π := by
  unfold phaseJump grayJump kk
  rw [← Real.arccos_eq_arctan h0, Real.arccos_neg]; ring

open External.Topology.WindingEngineering in
theorem source_vs_grayJump_neg (v : ℝ) (h0 : v < 0) :
    phaseJump v = grayJump (-v) := by
  unfold phaseJump grayJump kk
  have hv : 0 < -v := by linarith
  have e := Real.arccos_eq_arctan hv
  rw [neg_sq] at e
  rw [e, show Real.sqrt (1 - v^2) / v = -(Real.sqrt (1 - v^2) / -v) by rw [div_neg, neg_neg],
    Real.arctan_neg]
  ring

/-- At |v| = 1 the soliton has vanished: ψ ≡ i v, so the phase change across it is 0,
whereas the reduced model assigns grayJump(−1) = 2π. -/
theorem no_soliton_at_unit_speed :
    kk 1 = 0 ∧ (∀ x, reψ 1 x = 0) ∧ External.Topology.WindingEngineering.grayJump (-1) = 2*π := by
  have hk : kk 1 = 0 := by simp [kk]
  refine ⟨hk, fun x => by simp [reψ, hk], ?_⟩
  simp [External.Topology.WindingEngineering.grayJump]

/-- Eq. (3) with zero phase jump before and after (no soliton, or a soliton driven out
to |v_r| = 1) and a unit winding change: the background current changes by one quantum. -/
theorem background_carries_winding (R vb0 vb1 : ℝ) (Q0 Q1 : ℤ)
    (h0 : 0 + 2*π*R*vb0 = 2*π*Q0) (h1 : 0 + 2*π*R*vb1 = 2*π*Q1) (hQ : Q1 = Q0 + 1) :
    R*vb1 - R*vb0 = 1 := by
  have hp : (2*π) ≠ 0 := by positivity
  have hQ' : (Q1:ℝ) = Q0 + 1 := by exact_mod_cast hQ
  have : (2*π)*(R*vb1 - R*vb0) = (2*π)*1 := by linear_combination h1 - h0 + 2*π*hQ'
  exact mul_left_cancel₀ hp this

end External.Topology.WindingEngineeringSource
