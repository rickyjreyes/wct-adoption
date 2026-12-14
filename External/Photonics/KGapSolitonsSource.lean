import Mathlib

/-! WCT-10 source layer: Sun, Chen, Zhang, Pan, "Time-domain Stokes mechanism of
pair-correlated k-gap solitons in nonlinear photonic time-crystal slabs",
arXiv:2607.07340v1 (PDF sha256 prefix 008f84db, arXiv dataset mirror).

Source objects checked here:
* eq. (2) with β̃ = 0 (Mathieu form) → eq. (3): the first-tongue growth rate
  μ = ½√((δ̃/2)² − d̃²) is re-derived by first-order averaging, including the
  period averages themselves (`avg_sin`, `avg_cos`, `averaged_flow_iff`, `eq3_rate`);
* the ramp step μ²(τ) ≈ ηt between eqs. (3) and (4): with the paper's own μ the linear
  coefficient is δ̃₀γ/8, not the printed δ̃₀γ/2 (`ramp_mu_sq`, `printed_eta_factor`);
  only the sign of η matters for eq. (4), so the Airy reduction survives;
* the rescaling ζ = η^{1/3}τ of eq. (4) (`airy_rescale`, `cube_root_exists`);
* Methods M13–M16: rotating-frame Bogoliubov eigenproblem, growth rate
  Γ² = g² − (Δ/2)², the k-gap condition |Δ| < 2g, the centre solution
  u = cosh gt, v = −i sinh gt, and canonicity |u|² − |v|² = 1;
* M17: the two-mode squeezed vacuum weights, normalisation, N = sinh² r and
  ⟨n²⟩ = 2N² + N, hence eq. (8)/M20 at τ = 0 equals the M19 ratio ⟨n_s n_i⟩/⟨n_s⟩⟨n_i⟩;
* M18/eq. (7): the pair term and the Kerr term conserve Q = n_k − n_{−k} on the Fock basis;
* M21/eq. (8): V(0) = 3/4, 0 < V ≤ 3/4, V → 0. The 75 % weak-squeezing limit is
  NOT reproduced by the standard lossless-50:50, ideal-threshold-detector HOM model
  of the two-mode squeezed state (`m21_not_standard_threshold_model`);
* the main-text statement "pair number grows ∝ e^r" is false for N = sinh² r
  (`pair_number_not_O_exp_r`).

Not formalised: the Airy asymptotics eqs. (5), (6) / (M2), (M3) (Mathlib has no Airy
functions; they agree with DLMF 9.7.5, 9.7.9); the FDTD scheme (M4)–(M10); the
nonlinear soliton dynamics; the normal-ordering origin of the Kerr coefficients in
(M18) (checked by hand: :(a†+b†)²(a+b)²: restricted to momentum-conserving terms
gives n_a² − n_a + n_b² − n_b + 4 n_a n_b). -/

namespace External.Photonics.KGapSolitonsSource

open Real Filter Topology

/-! ### 1. Eq. (2), linear: averaging the Mathieu equation gives eq. (3) -/

/-- Right-hand forcing of y'' + y = −G with G = (d − δ cos 2τ) y, y = A cos τ + B sin τ.
Variation of parameters gives A' = G sin τ, B' = −G cos τ. -/
noncomputable def forcing (d δ A B τ : ℝ) : ℝ :=
  (d - δ * Real.cos (2*τ)) * (A * Real.cos τ + B * Real.sin τ)

private theorem cont_ii (f : ℝ → ℝ) (hf : Continuous f) :
    IntervalIntegrable f MeasureTheory.volume 0 (2*π) := hf.intervalIntegrable _ _

private theorem int_sc1 : ∫ x in (0)..(2*π), Real.sin x ^ 1 * Real.cos x ^ (2*0+1) = 0 := by
  rw [integral_sin_pow_mul_cos_pow_odd]; simp

private theorem int_s3c1 : ∫ x in (0)..(2*π), Real.sin x ^ 3 * Real.cos x ^ (2*0+1) = 0 := by
  rw [integral_sin_pow_mul_cos_pow_odd]; simp

private theorem int_s1c3 : ∫ x in (0)..(2*π), Real.sin x ^ 1 * Real.cos x ^ (2*1+1) = 0 := by
  rw [integral_sin_pow_mul_cos_pow_odd]; simp

private theorem int_s2 : ∫ x in (0)..(2*π), Real.sin x ^ 2 = π := by
  rw [integral_sin_sq]; first | (simp; done) | (simp; ring)

private theorem int_c2 : ∫ x in (0)..(2*π), Real.cos x ^ 2 = π := by
  rw [integral_cos_sq]; first | (simp; done) | (simp; ring)

private theorem int_s4 : ∫ x in (0)..(2*π), Real.sin x ^ 4 = 3*π/4 := by
  have h := integral_sin_pow (a := 0) (b := 2*π) (n := 2)
  rw [int_s2] at h
  simp at h
  rw [h]; ring

private theorem int_c4 : ∫ x in (0)..(2*π), Real.cos x ^ 4 = 3*π/4 := by
  have h := integral_cos_pow (a := 0) (b := 2*π) (n := 2)
  rw [int_c2] at h
  simp at h
  rw [h]; ring

/-- Period average of G sin τ: the slow equation A' = (d/2 + δ/4) B. -/
theorem avg_sin (d δ A B : ℝ) :
    (1/(2*π)) * ∫ τ in (0)..(2*π), forcing d δ A B τ * Real.sin τ = (d/2 + δ/4) * B := by
  have hpt : ∀ τ, forcing d δ A B τ * Real.sin τ =
      ((d - δ)*A) * (Real.sin τ ^ 1 * Real.cos τ ^ (2*0+1)) + ((d - δ)*B) * Real.sin τ ^ 2
      + (2*δ*A) * (Real.sin τ ^ 3 * Real.cos τ ^ (2*0+1)) + (2*δ*B) * Real.sin τ ^ 4 := by
    intro τ
    have hsc := Real.sin_sq_add_cos_sq τ
    unfold forcing
    rw [Real.cos_two_mul]
    linear_combination (-2*δ*(A*Real.cos τ*Real.sin τ + B*Real.sin τ^2)) * hsc
  have hπ : π ≠ 0 := Real.pi_ne_zero
  simp_rw [hpt]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add]
  rotate_left
  all_goals try (exact cont_ii _ (by fun_prop))
  simp only [intervalIntegral.integral_const_mul]
  rw [int_sc1, int_s2, int_s3c1, int_s4]
  first | (field_simp; done) | (field_simp; ring)

/-- Period average of G cos τ: the slow equation B' = −(d/2 − δ/4) A. -/
theorem avg_cos (d δ A B : ℝ) :
    (1/(2*π)) * ∫ τ in (0)..(2*π), forcing d δ A B τ * Real.cos τ = (d/2 - δ/4) * A := by
  have hpt : ∀ τ, forcing d δ A B τ * Real.cos τ =
      ((d + δ)*A) * Real.cos τ ^ 2 + ((d + δ)*B) * (Real.sin τ ^ 1 * Real.cos τ ^ (2*0+1))
      + (-(2*δ*A)) * Real.cos τ ^ 4 + (-(2*δ*B)) * (Real.sin τ ^ 1 * Real.cos τ ^ (2*1+1)) := by
    intro τ
    unfold forcing
    rw [Real.cos_two_mul]
    ring
  have hπ : π ≠ 0 := Real.pi_ne_zero
  simp_rw [hpt]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add]
  rotate_left
  all_goals try (exact cont_ii _ (by fun_prop))
  simp only [intervalIntegral.integral_const_mul]
  rw [int_c2, int_sc1, int_c4, int_s1c3]
  first | (field_simp; done) | (field_simp; ring)

/-- The averaged flow A' = p B, B' = −q A has a nontrivial exponential mode e^{μτ}
iff μ² = −pq. -/
theorem averaged_flow_iff (p q μ : ℝ) :
    (∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧ μ*A = p*B ∧ μ*B = -q*A) ↔ μ^2 = -(p*q) := by
  constructor
  · rintro ⟨A, B, hne, h1, h2⟩
    have hA : (μ^2 + p*q)*A = 0 := by linear_combination μ*h1 + p*h2
    have hB : (μ^2 + p*q)*B = 0 := by linear_combination μ*h2 - q*h1
    have : μ^2 + p*q = 0 := by
      rcases hne with h | h
      · exact (mul_eq_zero.mp hA).resolve_right h
      · exact (mul_eq_zero.mp hB).resolve_right h
    linarith
  · intro h
    by_cases hc : p = 0 ∧ μ = 0
    · refine ⟨0, 1, Or.inr one_ne_zero, ?_, ?_⟩
      · rw [hc.1, hc.2]; ring
      · rw [hc.2]; ring
    · refine ⟨p, μ, ?_, by ring, ?_⟩
      · by_contra hz; push_neg at hz; exact hc hz
      · linear_combination h

/-- Eq. (3): the paper's μ = ½√((δ/2)² − d²) is exactly the averaged rate,
μ² = −(d/2 + δ/4)(d/2 − δ/4). -/
theorem eq3_rate (d δ : ℝ) (h : d^2 ≤ (δ/2)^2) :
    ((1/2) * Real.sqrt ((δ/2)^2 - d^2))^2 = -((d/2 + δ/4) * (d/2 - δ/4)) := by
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  ring

/-! ### 2. The ramp step between eqs. (3) and (4) -/

/-- With the paper's μ (factor ½) and the band-edge condition (δ̃₀/2)² = d̃²,
μ²(τ) = (δ̃₀γ/8) τ + (γ²/16) τ². -/
theorem ramp_mu_sq (δ0 γ d τ : ℝ) (hedge : (δ0/2)^2 = d^2) :
    (1/4) * (((δ0 + γ*τ)/2)^2 - d^2) = δ0*γ/8 * τ + γ^2/16 * τ^2 := by
  linear_combination (1/4) * hedge

/-- The printed coefficient η = δ̃₀γ/2 agrees with the derived δ̃₀γ/8 only in the
degenerate case δ̃₀γ = 0. -/
theorem printed_eta_factor (δ0 γ : ℝ) : δ0*γ/8 = δ0*γ/2 ↔ δ0*γ = 0 := by
  constructor <;> intro h <;> linarith

/-! ### 3. Eq. (4): rescaling to the Airy equation -/

/-- If f'' = ζ f and c³ = η, then y(τ) = f(cτ) satisfies y'' = η τ y. -/
theorem airy_rescale (f f' : ℝ → ℝ) (c η : ℝ) (hc : c^3 = η)
    (hf : ∀ z, HasDerivAt f (f' z) z) (hf' : ∀ z, HasDerivAt f' (z * f z) z) (τ : ℝ) :
    HasDerivAt (fun t => f (c*t)) (c * f' (c*τ)) τ ∧
      HasDerivAt (fun t => c * f' (c*t)) (η*τ * f (c*τ)) τ := by
  have hl : HasDerivAt (fun y : ℝ => c*y) (c*1) τ := (hasDerivAt_id' τ).const_mul c
  constructor
  · have h : HasDerivAt (fun t => f (c*t)) (f' (c*τ) * (c*1)) τ := (hf (c*τ)).comp τ hl
    convert h using 1; ring
  · have h : HasDerivAt (fun t => c * f' (c*t)) (c * ((c*τ) * f (c*τ) * (c*1))) τ :=
      ((hf' (c*τ)).comp τ hl).const_mul c
    convert h using 1
    rw [← hc]; ring

theorem cube_root_exists (η : ℝ) (hη : 0 ≤ η) : (η ^ ((3:ℕ)⁻¹ : ℝ))^3 = η :=
  Real.rpow_inv_natCast_pow hη (by norm_num)

/-! ### 4. Methods M13–M16: Bogoliubov amplification -/

open Complex in
/-- Rotating-frame Heisenberg equations for (a_k, a_{−k}^†) from
H = −(Δ/2)(n_k + n_{−k}) + g(a_k^† a_{−k}^† + a_k a_{−k}) (δ = Δ/2):
ȧ = iδ a − i g b, ḃ = i g a − iδ b. A nontrivial mode e^{wt} exists iff w² = g² − δ². -/
theorem bogoliubov_char (w δ g : ℂ) :
    (∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ w*a = I*δ*a - I*g*b ∧ w*b = I*g*a - I*δ*b) ↔
      w^2 = g^2 - δ^2 := by
  constructor
  · rintro ⟨a, b, hne, h1, h2⟩
    have ha : (w^2 + δ^2 - g^2)*a = 0 := by
      linear_combination (w + I*δ)*h1 + (-I*g)*h2 + (δ^2 - g^2)*a*Complex.I_sq
    have hb : (w^2 + δ^2 - g^2)*b = 0 := by
      linear_combination (w - I*δ)*h2 + (I*g)*h1 + (δ^2 - g^2)*b*Complex.I_sq
    have : w^2 + δ^2 - g^2 = 0 := by
      rcases hne with h | h
      · exact (mul_eq_zero.mp ha).resolve_right h
      · exact (mul_eq_zero.mp hb).resolve_right h
    linear_combination this
  · intro h
    by_cases hc : g = 0 ∧ w = I*δ
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_, ?_⟩
      · rw [hc.1, hc.2]; ring
      · rw [hc.1]; ring
    · refine ⟨-I*g, w - I*δ, ?_, by ring, ?_⟩
      · by_contra hz
        push_neg at hz
        have hg : g = 0 := by simpa [Complex.I_ne_zero] using hz.1
        exact hc ⟨hg, sub_eq_zero.mp hz.2⟩
      · linear_combination h + (g^2 - δ^2)*Complex.I_sq

/-- M13: a real growth rate Γ > 0 exists iff |Δ| < 2g (the quantum k-gap). -/
theorem kgap_iff (g Δ : ℝ) (hg : 0 < g) :
    (∃ Γ : ℝ, 0 < Γ ∧ Γ^2 = g^2 - (Δ/2)^2) ↔ |Δ| < 2*g := by
  constructor
  · rintro ⟨Γ, hΓ, h⟩
    have h2 : Δ^2 < (2*g)^2 := by nlinarith
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' h2 (by linarith))
  · intro h
    have hb := abs_lt.mp h
    have hpos : 0 < g^2 - (Δ/2)^2 := by nlinarith
    exact ⟨Real.sqrt (g^2 - (Δ/2)^2), Real.sqrt_pos.mpr hpos, Real.sq_sqrt hpos.le⟩

/-- M13 combined with the eigenproblem: a real exponentially growing mode exists iff |Δ| < 2g. -/
theorem growing_mode_iff (g Δ : ℝ) (hg : 0 < g) :
    (∃ Γ : ℝ, 0 < Γ ∧ ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧
        (Γ:ℂ)*a = Complex.I*((Δ/2:ℝ):ℂ)*a - Complex.I*(g:ℂ)*b ∧
        (Γ:ℂ)*b = Complex.I*(g:ℂ)*a - Complex.I*((Δ/2:ℝ):ℂ)*b) ↔ |Δ| < 2*g := by
  rw [← kgap_iff g Δ hg]
  apply exists_congr
  intro Γ
  apply and_congr_right
  intro _
  rw [bogoliubov_char]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

open Complex in
/-- M14–M15 at the gap centre Δ = 0: u = cosh gt, v = −i sinh gt solve ȧ = −i g b, ḃ = i g a. -/
theorem bogoliubov_centre (g : ℝ) (a0 b0 : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (Real.cosh (g*t) : ℂ)*a0 - I*(Real.sinh (g*t) : ℂ)*b0)
      (-I*g*((Real.cosh (g*t) : ℂ)*b0 + I*(Real.sinh (g*t) : ℂ)*a0)) t ∧
    HasDerivAt (fun t : ℝ => (Real.cosh (g*t) : ℂ)*b0 + I*(Real.sinh (g*t) : ℂ)*a0)
      (I*g*((Real.cosh (g*t) : ℂ)*a0 - I*(Real.sinh (g*t) : ℂ)*b0)) t := by
  have hc : HasDerivAt (fun t : ℝ => ((Real.cosh (g*t) : ℝ) : ℂ)) ((Real.sinh (g*t) * g : ℝ) : ℂ) t :=
    (by simpa using ((hasDerivAt_id t).const_mul g).cosh :
      HasDerivAt (fun t => Real.cosh (g*t)) (Real.sinh (g*t) * g) t).ofReal_comp
  have hs : HasDerivAt (fun t : ℝ => ((Real.sinh (g*t) : ℝ) : ℂ)) ((Real.cosh (g*t) * g : ℝ) : ℂ) t :=
    (by simpa using ((hasDerivAt_id t).const_mul g).sinh :
      HasDerivAt (fun t => Real.sinh (g*t)) (Real.cosh (g*t) * g) t).ofReal_comp
  constructor
  · convert (hc.mul_const a0).sub ((hs.const_mul I).mul_const b0) using 1
    simp only [Complex.ofReal_mul]
    linear_combination (-(g:ℂ)*(Real.sinh (g*t) : ℂ)*a0) * Complex.I_sq
  · convert (hc.mul_const b0).add ((hs.const_mul I).mul_const a0) using 1
    simp only [Complex.ofReal_mul]
    linear_combination (-(g:ℂ)*(Real.sinh (g*t) : ℂ)*b0) * Complex.I_sq

/-- M16: the transformation is canonical, |u|² − |v|² = 1. -/
theorem canonical (r : ℝ) :
    Complex.normSq (Real.cosh r : ℂ) - Complex.normSq (-Complex.I * (Real.sinh r : ℂ)) = 1 := by
  simp only [Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_I, Complex.normSq_ofReal]
  have h := Real.cosh_sq (x := r)
  linear_combination h

open Complex in
/-- Correspondence with the existing reduced model `KGapSolitons.pair_solution`:
for any solution of the centre equations, the quadrature B = −i b obeys the real-form
system a' = g B, B' = g a. The reduced model is therefore exactly M14–M15 at Δ = 0. -/
theorem reduced_model_is_centre_quadrature (g : ℝ) (a b : ℝ → ℂ) (t : ℝ)
    (ha : HasDerivAt a (-I*g*b t) t) (hb : HasDerivAt b (I*g*a t) t) :
    HasDerivAt a (g * (-I * b t)) t ∧ HasDerivAt (fun s => -I * b s) (g * a t) t := by
  constructor
  · convert ha using 1; ring
  · convert hb.const_mul (-I) using 1
    linear_combination ((g:ℂ) * a t) * Complex.I_sq

/-! ### 5. M17, M19, M20: two-mode squeezed vacuum statistics -/

/-- Geometric (thermal) moments: normalisation, mean, second moment. -/
theorem geometric_moments (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun n : ℕ => (1 - x) * x^n) 1 ∧
      HasSum (fun n : ℕ => (1 - x) * x^n * n) (x/(1 - x)) ∧
      HasSum (fun n : ℕ => (1 - x) * x^n * (n:ℝ)^2) (x*(1 + x)/(1 - x)^2) := by
  have hx1 : 1 - x ≠ 0 := by intro h; linarith
  have hx : ‖x‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg h0]
  have hg := hasSum_geometric_of_lt_one h0 h1
  have h1s : HasSum (fun n : ℕ => (n:ℝ) * x^n) (x/(1 - x)^2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hx
  have hT : Summable (fun n : ℕ => (n:ℝ)^2 * x^n) := summable_pow_mul_geometric_of_norm_lt_one 2 hx
  set T := ∑' n : ℕ, (n:ℝ)^2 * x^n with hTdef
  have hA : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ)^2 * x^(n + 1)) T := by
    have := (hasSum_nat_add_iff' 1).mpr hT.hasSum
    simpa using this
  have hB : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ)^2 * x^(n + 1))
      (x*(T + 2*(x/(1 - x)^2) + (1 - x)⁻¹)) := by
    have := ((hT.hasSum.add (h1s.mul_left 2)).add hg).mul_left x
    convert this using 1
    funext n; push_cast; ring
  have key : T = x*(T + 2*(x/(1 - x)^2) + (1 - x)⁻¹) := hA.unique hB
  have e : T*(1 - x) = x*(2*(x/(1 - x)^2) + (1 - x)⁻¹) := by linear_combination key
  have e2 : x*(2*(x/(1 - x)^2) + (1 - x)⁻¹)*(1 - x)^2 = x*(1 + x) := by
    field_simp; ring
  have hTv : T*(1 - x)^3 = x*(1 + x) := by linear_combination (1 - x)^2 * e + e2
  have hTval : T = x*(1 + x)/(1 - x)^3 := by
    rw [eq_div_iff (pow_ne_zero 3 hx1)]; exact hTv
  refine ⟨?_, ?_, ?_⟩
  · convert hg.mul_left (1 - x) using 1; field_simp
  · convert h1s.mul_left (1 - x) using 1
    · funext n; ring
    · first | (field_simp; done) | (field_simp; ring)
  · convert hT.hasSum.mul_left (1 - x) using 1
    · funext n; ring
    · rw [← hTdef, hTval]
      first | (field_simp; done) | (field_simp; ring)

theorem tanh_sq_eq (r : ℝ) : Real.tanh r ^ 2 = Real.sinh r ^ 2 / (Real.sinh r ^ 2 + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, Real.cosh_sq]

/-- M17: |c_n|² = (1/cosh² r) tanh^{2n} r equals (1 − x) xⁿ with x = tanh² r. -/
theorem tmsv_weight (r : ℝ) (n : ℕ) :
    (1/Real.cosh r)^2 * (Real.tanh r ^ 2)^n = (1 - Real.tanh r ^ 2) * (Real.tanh r ^ 2)^n := by
  have h : (1/Real.cosh r)^2 = 1 - Real.tanh r ^ 2 := by
    rw [tanh_sq_eq, div_pow, one_pow, Real.cosh_sq]
    have : Real.sinh r ^ 2 + 1 ≠ 0 := by positivity
    first | (field_simp; done) | (field_simp; ring)
  rw [h]

/-- M17: normalisation, N = sinh² r, and ⟨n²⟩ = 2N² + N for the two-mode squeezed vacuum. -/
theorem tmsv_moments (r : ℝ) :
    HasSum (fun n : ℕ => (1/Real.cosh r)^2 * (Real.tanh r ^ 2)^n) 1 ∧
      HasSum (fun n : ℕ => (1/Real.cosh r)^2 * (Real.tanh r ^ 2)^n * n) (Real.sinh r ^ 2) ∧
      HasSum (fun n : ℕ => (1/Real.cosh r)^2 * (Real.tanh r ^ 2)^n * (n:ℝ)^2)
        (2*(Real.sinh r ^ 2)^2 + Real.sinh r ^ 2) := by
  set s := Real.sinh r ^ 2 with hs
  have s0 : 0 ≤ s := by positivity
  have hx : Real.tanh r ^ 2 = s/(s + 1) := tanh_sq_eq r
  have x0 : 0 ≤ s/(s + 1) := by positivity
  have x1 : s/(s + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  obtain ⟨m0, m1, m2⟩ := geometric_moments (s/(s + 1)) x0 x1
  have hw : ∀ n : ℕ, (1/Real.cosh r)^2 * (Real.tanh r ^ 2)^n = (1 - s/(s + 1)) * (s/(s + 1))^n := by
    intro n; rw [tmsv_weight, hx]
  have hs1 : s + 1 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · simp only [hw]; exact m0
  · simp only [hw]; convert m1 using 1; first | (field_simp; done) | (field_simp; ring)
  · simp only [hw]; convert m2 using 1; first | (field_simp; done) | (field_simp; ring)

/-- Eq. (8)/M20 HBT cross-correlation. -/
noncomputable def gHBT (r τ τc : ℝ) : ℝ := 1 + (1 + 1/Real.sinh r ^ 2) * Real.exp (-τ^2/τc^2)

/-- M20 at τ = 0 equals the M19 ratio ⟨n_s n_i⟩/(⟨n_s⟩⟨n_i⟩) of the two-mode squeezed
vacuum, which is supported on |n, n⟩ so that n_s n_i = n² and ⟨n_s⟩ = ⟨n_i⟩ = N. -/
theorem gHBT_zero_eq_m19 (r τc : ℝ) (hr : Real.sinh r ≠ 0) (M1 M2 : ℝ)
    (h1 : HasSum (fun n : ℕ => (1/Real.cosh r)^2 * (Real.tanh r ^ 2)^n * n) M1)
    (h2 : HasSum (fun n : ℕ => (1/Real.cosh r)^2 * (Real.tanh r ^ 2)^n * (n:ℝ)^2) M2) :
    gHBT r 0 τc = M2 / (M1 * M1) := by
  obtain ⟨_, m1, m2⟩ := tmsv_moments r
  rw [h1.unique m1, h2.unique m2]
  unfold gHBT
  have : Real.sinh r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, mul_one]
  first | (field_simp; done) | (field_simp; ring)

theorem gHBT_large_delay (r τc : ℝ) (hτc : τc ≠ 0) :
    Tendsto (fun τ => gHBT r τ τc) atTop (𝓝 1) := by
  unfold gHBT
  have hq : Tendsto (fun τ : ℝ => -τ^2/τc^2) atTop atBot := by
    have hp : 0 < τc^2 := by positivity
    have h2 : Tendsto (fun τ : ℝ => τ^2/τc^2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).atTop_div_const hp
    have h3 := tendsto_neg_atTop_atBot.comp h2
    convert h3 using 1
    funext τ; simp only [Function.comp]; ring
  have he := (Real.tendsto_exp_atBot.comp hq)
  have := (he.const_mul (1 + 1/Real.sinh r ^ 2)).const_add 1
  simpa using this

/-! ### 6. M21, M22: the HOM visibility -/

/-- M21. -/
noncomputable def Vis (r : ℝ) : ℝ := 1 - (Real.cosh r/(Real.cosh r + 1))^2

theorem Vis_eq (r : ℝ) :
    Vis r = (2*Real.cosh r + 1)/(Real.cosh r + 1)^2 := by
  have : Real.cosh r + 1 ≠ 0 := by have := Real.cosh_pos r; linarith
  unfold Vis; first | (field_simp; done) | (field_simp; ring)

theorem Vis_zero : Vis 0 = 3/4 := by unfold Vis; norm_num

theorem Vis_bounds (r : ℝ) : 0 < Vis r ∧ Vis r ≤ 3/4 := by
  have hC := Real.one_le_cosh r
  rw [Vis_eq]
  constructor
  · exact div_pos (by linarith) (by positivity)
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ Real.cosh r - 1) (by linarith : (0:ℝ) ≤ 3*Real.cosh r + 1)]

theorem Vis_tendsto_zero : Tendsto Vis atTop (𝓝 0) := by
  have hb : ∀ r : ℝ, Vis r ≤ 4 * Real.exp (-r) := by
    intro r
    have hC := Real.one_le_cosh r
    have hce : Real.exp r / 2 ≤ Real.cosh r := by
      rw [Real.cosh_eq]; have := Real.exp_pos (-r); linarith
    have hu : 0 < Real.exp (-r) := Real.exp_pos _
    have hue : Real.exp (-r) * Real.exp r = 1 := by rw [← Real.exp_add]; simp
    have h1 : 1/2 ≤ Real.exp (-r) * Real.cosh r := by
      nlinarith [mul_le_mul_of_nonneg_left hce hu.le]
    rw [Vis_eq, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0:ℝ) ≤ Real.cosh r + 1),
      mul_pos hu (by linarith : (0:ℝ) < Real.cosh r + 1)]
  have ht : Tendsto (fun r : ℝ => 4 * Real.exp (-r)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 4
  exact squeeze_zero (fun r => (Vis_bounds r).1.le) hb ht

/-- M22 at τ = 0: the HOM coincidence floor is (cosh r/(cosh r + 1))² ≥ 1/4. -/
theorem gHOM_zero_ge (r : ℝ) : 1/4 ≤ 1 - Vis r := by
  have := (Vis_bounds r).2; linarith

/-! ### 7. The standard threshold-detector HOM model of the two-mode squeezed vacuum

Lossless 50:50 beam splitter c = (s + i)/√2, d = (s − i)/√2, ideal threshold detectors,
coincidence probability normalised by its value for fully distinguishable (large-delay)
photons, matching the paper's "unit background" normalisation of M22.

For the pair component |n, n⟩:
* indistinguishable: (a_s†)ⁿ(a_i†)ⁿ/n! ↦ (c†² − d†²)ⁿ/(2ⁿ n!), so the output has an even
  number of photons in each port and P(all in one port) = C(2n, n)/4ⁿ; coincidence
  probability `cInd n` = 1 − 2 C(2n,n)/4ⁿ (n ≥ 1), and `cInd 1 = 0` is the HOM effect;
* distinguishable: every photon chooses a port independently, `cDist n` = 1 − 2·4⁻ⁿ. -/

/-- Two-photon HOM amplitude: the permanent of the 50:50 matrix vanishes. -/
theorem hom_two_photon_amplitude : (1/Real.sqrt 2)^2 * (1*(-1) + 1*1) = (0:ℝ) := by ring

noncomputable def cInd (n : ℕ) : ℝ := if n = 0 then 0 else 1 - 2 * (n.centralBinom : ℝ) / 4^n
noncomputable def cDist (n : ℕ) : ℝ := if n = 0 then 0 else 1 - 2 * (1/4 : ℝ)^n

theorem cInd_one : cInd 1 = 0 := by
  have : Nat.centralBinom 1 = 2 := by decide
  norm_num [cInd, this]

theorem cDist_one : cDist 1 = 1/2 := by norm_num [cDist]

theorem abs_cInd_le (n : ℕ) : |cInd n| ≤ 1 := by
  unfold cInd
  split_ifs with h
  · simp
  · have hb : (n.centralBinom : ℝ) ≤ 4^n := by
      have h1 : n.centralBinom < 2^(2*n) := by
        rw [Nat.centralBinom_eq_two_mul_choose]
        exact Nat.choose_le_two_pow _ _ (by omega)
      have h2 : (2:ℕ)^(2*n) = 4^n := by rw [pow_mul]; norm_num
      have h3 : n.centralBinom < 4^n := h2 ▸ h1
      exact_mod_cast h3.le
    have h4 : (0:ℝ) < 4^n := by positivity
    have h0 : (0:ℝ) ≤ n.centralBinom := by positivity
    rw [abs_le]
    constructor
    · have : 2 * (n.centralBinom : ℝ) / 4^n ≤ 2 := by
        rw [div_le_iff₀ h4]; linarith
      linarith
    · have : 0 ≤ 2 * (n.centralBinom : ℝ) / 4^n := by positivity
      linarith

theorem cDist_bounds (n : ℕ) : 0 ≤ cDist n ∧ cDist n ≤ 1 := by
  unfold cDist
  split_ifs with h
  · simp
  · have hle : (1/4 : ℝ)^n ≤ (1/4)^1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hpos : (0:ℝ) ≤ (1/4)^n := by positivity
    norm_num at hle
    constructor <;> linarith

/-- Coincidences at zero delay are at most x² (only pairs n ≥ 2 contribute). -/
theorem pInd_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    ∑' n : ℕ, (1 - x) * x^n * cInd n ≤ x^2 := by
  have hp := (geometric_moments x h0 h1).1
  have hx1 : 0 ≤ 1 - x := by linarith
  have hf : Summable (fun n : ℕ => (1 - x) * x^n * cInd n) := by
    refine Summable.of_norm_bounded _ hp.summable (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hx1 (pow_nonneg h0 n))]
    exact mul_le_of_le_one_right (mul_nonneg hx1 (pow_nonneg h0 n)) (abs_cInd_le n)
  rw [← hf.sum_add_tsum_nat_add 2]
  have hc0 : cInd 0 = 0 := by simp [cInd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hc0, cInd_one, mul_zero, zero_add]
  have hg : HasSum (fun n : ℕ => (1 - x) * x^(n + 2)) (x^2) := by
    have := (hasSum_geometric_of_lt_one h0 h1).mul_left ((1 - x) * x^2)
    have hx1' : 1 - x ≠ 0 := by intro h; linarith
    convert this using 1
    · funext n; ring
    · first | (field_simp; done) | (field_simp; ring)
  calc ∑' n : ℕ, (1 - x) * x^(n + 2) * cInd (n + 2)
      ≤ ∑' n : ℕ, (1 - x) * x^(n + 2) :=
        Summable.tsum_le_tsum (fun n => mul_le_of_le_one_right (mul_nonneg hx1 (pow_nonneg h0 _))
          ((abs_le.mp (abs_cInd_le (n + 2))).2)) ((summable_nat_add_iff 2).mpr hf) hg.summable
    _ = x^2 := hg.tsum_eq

/-- Coincidences at large delay are at least the single-pair contribution x(1 − x)/2. -/
theorem pDist_ge (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    (1 - x) * x / 2 ≤ ∑' n : ℕ, (1 - x) * x^n * cDist n := by
  have hp := (geometric_moments x h0 h1).1
  have hx1 : 0 ≤ 1 - x := by linarith
  have hf : Summable (fun n : ℕ => (1 - x) * x^n * cDist n) := by
    refine Summable.of_norm_bounded _ hp.summable (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hx1 (pow_nonneg h0 n)),
      abs_of_nonneg (cDist_bounds n).1]
    exact mul_le_of_le_one_right (mul_nonneg hx1 (pow_nonneg h0 n)) (cDist_bounds n).2
  have := hf.le_tsum 1 (fun j _ => mul_nonneg (mul_nonneg hx1 (pow_nonneg h0 j)) (cDist_bounds j).1)
  rw [cDist_one] at this
  linarith

/-- The standard model's normalised zero-delay coincidence is below 1/4 whenever
x = tanh² r ∈ (0, 1/9), while M22 gives 1 − V(r) ≥ 1/4 for every r. Hence M21 is not the
standard threshold-detector visibility; in the standard model V → 1 as r → 0. -/
theorem m21_not_standard_threshold_model (r : ℝ) (hs0 : 0 < Real.sinh r ^ 2)
    (hs : Real.sinh r ^ 2 < 1/8) :
    (∑' n : ℕ, (1 - Real.tanh r ^ 2) * (Real.tanh r ^ 2)^n * cInd n) /
      (∑' n : ℕ, (1 - Real.tanh r ^ 2) * (Real.tanh r ^ 2)^n * cDist n) < 1 - Vis r := by
  set s := Real.sinh r ^ 2
  have hx : Real.tanh r ^ 2 = s/(s + 1) := tanh_sq_eq r
  rw [hx]
  set x := s/(s + 1) with hxdef
  have x0 : 0 < x := div_pos hs0 (by linarith)
  have x9 : x < 1/9 := by rw [hxdef, div_lt_iff₀ (by linarith)]; linarith
  have x1 : x < 1 := by linarith
  have hI := pInd_le x x0.le x1
  have hD := pDist_ge x x0.le x1
  have hDpos : 0 < (1 - x) * x / 2 := by
    have : 0 < 1 - x := by linarith
    exact div_pos (mul_pos this x0) (by norm_num)
  have hfloor := gHOM_zero_ge r
  have hlt : x^2 < (1/4) * ((1 - x) * x / 2) := by nlinarith [mul_lt_mul_of_pos_left x9 x0]
  calc (∑' n : ℕ, (1 - x) * x^n * cInd n) / (∑' n : ℕ, (1 - x) * x^n * cDist n)
      < 1/4 := by
        rw [div_lt_iff₀ (by linarith)]
        linarith
    _ ≤ 1 - Vis r := hfloor

/-- The hypotheses of `m21_not_standard_threshold_model` are satisfiable. -/
theorem m21_witness : 0 < Real.sinh (Real.arsinh (1/3)) ^ 2 ∧
    Real.sinh (Real.arsinh (1/3)) ^ 2 < 1/8 := by
  rw [Real.sinh_arsinh]; norm_num

/-! ### 8. Main text: "the photon-pair number grows ∝ e^r" -/

/-- N(r) = sinh² r is not O(e^r): for every C some r ≥ 0 has C e^r < sinh² r. -/
theorem pair_number_not_O_exp_r (C : ℝ) : ∃ r : ℝ, 0 ≤ r ∧ C * Real.exp r < Real.sinh r ^ 2 := by
  set u := 4*|C| + 3 with hu
  have hC := abs_nonneg C
  have hu1 : 1 ≤ u := by linarith
  have hupos : 0 < u := by linarith
  refine ⟨Real.log u, Real.log_nonneg hu1, ?_⟩
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hupos]
  have hinv : u⁻¹ * u = 1 := inv_mul_cancel₀ hupos.ne'
  have hi0 : 0 ≤ u⁻¹ := inv_nonneg.mpr hupos.le
  have hi1 : u⁻¹ ≤ 1 := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ u - 1) hi0]
  have hsl : (u - 1)/2 ≤ (u - u⁻¹)/2 := by linarith
  have hs0 : 0 ≤ (u - 1)/2 := by linarith
  have hsq : ((u - 1)/2)^2 ≤ ((u - u⁻¹)/2)^2 := pow_le_pow_left₀ hs0 hsl 2
  have hCu : C * u ≤ |C| * u := mul_le_mul_of_nonneg_right (le_abs_self C) hupos.le
  have e1 : ((u - 1)/2)^2 = 4*|C|^2 + 4*|C| + 1 := by rw [hu]; ring
  have e2 : |C| * u = 4*|C|^2 + 3*|C| := by rw [hu]; ring
  calc C * u ≤ |C| * u := hCu
    _ = 4*|C|^2 + 3*|C| := e2
    _ < 4*|C|^2 + 4*|C| + 1 := by linarith
    _ = ((u - 1)/2)^2 := e1.symm
    _ ≤ ((u - u⁻¹)/2)^2 := hsq

/-- The exact identity sinh² r = (e^{2r} − 2 + e^{−2r})/4: N grows as e^{2r}/4. -/
theorem pair_number_exact (r : ℝ) :
    Real.sinh r ^ 2 = (Real.exp (2*r) - 2 + Real.exp (-(2*r)))/4 := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (2*r) = Real.exp r ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; first | (push_cast; done) | (push_cast; ring)
  have h2 : Real.exp (-(2*r)) = Real.exp (-r) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; first | (push_cast; done) | (push_cast; ring)
  have h3 : Real.exp r * Real.exp (-r) = 1 := by rw [← Real.exp_add]; simp
  rw [h1, h2]
  linear_combination (-1/2) * h3

/-! ### 9. M18 / eq. (7): conservation of Q = n_k − n_{−k} on the Fock basis -/

/-- Matrix element ⟨m', n'| H_eff |m, n⟩ of (M18) (units ħ = 1). -/
noncomputable def heff (κ U : ℝ) (m n m' n' : ℕ) : ℝ :=
  (if m' = m + 1 ∧ n' = n + 1 then κ * Real.sqrt ((m + 1) * (n + 1)) else 0)
  + (if m' + 1 = m ∧ n' + 1 = n then κ * Real.sqrt (m * n) else 0)
  + (if m' = m ∧ n' = n then U/2 * ((m:ℝ)^2 + (n:ℝ)^2 + 4*m*n - m - n) else 0)

theorem heff_conserves_Q (κ U : ℝ) (m n m' n' : ℕ) (h : heff κ U m n m' n' ≠ 0) :
    (m' : ℤ) - n' = (m : ℤ) - n := by
  unfold heff at h
  split_ifs at h with h1 h2 h3 <;> first | omega | simp at h

/-- The paired subspace {|n, n⟩} is invariant: H_eff connects |n, n⟩ only to |n', n'⟩. -/
theorem paired_subspace_invariant (κ U : ℝ) (n m' n' : ℕ) (h : heff κ U n n m' n' ≠ 0) :
    m' = n' := by
  have := heff_conserves_Q κ U n n m' n' h
  omega

end External.Photonics.KGapSolitonsSource
