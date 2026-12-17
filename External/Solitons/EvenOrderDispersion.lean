import Mathlib
import RCA.External.Dynamics.CollectiveConformitySource

/-! # Sun, Wang, Mihalache, Laroze, Malomed, Li, "Stable dissipative topological solitons in media
with even-order dispersion", arXiv:2611.07467v1 (5 Nov 2026)

Normalised model, eq. (4), with `V = 0` unless stated:
`i ψ_t − (−1)^{m/2} ∂^m_τ ψ − |ψ|²ψ + ψ = h ψ* − i γ ψ`, `m ∈ {2, 4, 6, 8, 10}`.

Formalised statements (all from the printed text, no reduced surrogate):
* eq. (15): a uniform state `ψ = c ≠ 0` has `(1 − |c|²)² + γ² = h²`
  (`cw_modulus`), hence `|c|² = 1 ∓ √(h² − γ²)` (`cw_amplitudes_iff`);
* eqs. (17)–(18): with the printed `Z`, the identity `−Z − γ² = 1 − X²`,
  `X = 1 − 2A² − k^m` (`neg_Z_sub`), and the CW state is unstable for some real `k` iff
  `A² < 1`, for every even `m ≥ 2` (`cw_unstable_iff_even`). The CW stability verdict
  therefore does not depend on the dispersion order; this is a consequence of (18) that the
  paper states only case by case;
* eq. (23) follows from eq. (19) at `V = 0` on the stable background `ψ₋`
  (`eq19_constant_on_minus`, `eq23_factorisation`), using `cos 2Θ₋ = −√(h²−γ²)/h`
  (`cos_two_theta_minus`);
* tails: for `m = 4` neither factor of (23) has a real root when `h² > γ²`, so every
  exponential tail oscillates (`m4_no_real_tail`); for `m = 2` the first factor has the real
  root `√(2(1+√(h²−γ²)))` (`m2_real_tail`);
* eqs. (20)–(21): the `m = 2` profile `ψ = i A tanh(Aτ/√2) e^{iΘ}`,
  `A² = 1 + √(h²−γ²)`, `Θ = ½ arcsin(γ/h)` solves the stationary eq. (4)
  (`tanh_hasDerivAt`, `tanh_second_derivative`, `eq20_residual_zero`, `eq21_amplitude`);
* introduction, energy scaling `E ∝ τ₀^{−(m−1)}`: if `f` solves the stationary pure-`m`
  equation `s f^{(m)} − f + f³ = 0`, then `a f(c x)` with `a² = c^m` solves it with detuning
  `c^m` (`scaled_profile`), and its power is `τ^{1−m} ∫ f²` for `c = 1/τ`
  (`power_scaling`).
-/

namespace External.Solitons.EvenOrderDispersion

open Complex

/-! ## Eq. (15): uniform (CW) states -/

/-- A nonzero uniform solution of the stationary eq. (4) has `(1 − |c|²)² + γ² = h²`. -/
theorem cw_modulus (c : ℂ) (h γ : ℝ) (hc : c ≠ 0)
    (H : ((1 - Complex.normSq c : ℝ) : ℂ) * c + (γ : ℂ) * I * c = (h : ℂ) * (starRingEnd ℂ) c) :
    (1 - Complex.normSq c) ^ 2 + γ ^ 2 = h ^ 2 := by
  have e : ((1 - Complex.normSq c : ℝ) : ℂ) * c + (γ : ℂ) * I * c =
      (((1 - Complex.normSq c : ℝ) : ℂ) + (γ : ℂ) * I) * c := by ring
  rw [e] at H
  have H2 := congrArg Complex.normSq H
  rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_add_mul_I, Complex.normSq_conj,
    Complex.normSq_ofReal] at H2
  have hn : Complex.normSq c ≠ 0 := (Complex.normSq_pos.mpr hc).ne'
  have H3 := mul_right_cancel₀ hn H2
  rw [H3]; ring

/-- Eq. (15): `A±² = 1 ∓ √(h² − γ²)` are exactly the amplitudes allowed by `cw_modulus`. -/
theorem cw_amplitudes_iff (A2 h γ : ℝ) (hγ : γ ^ 2 ≤ h ^ 2) :
    (1 - A2) ^ 2 + γ ^ 2 = h ^ 2 ↔
      A2 = 1 - Real.sqrt (h ^ 2 - γ ^ 2) ∨ A2 = 1 + Real.sqrt (h ^ 2 - γ ^ 2) := by
  have hs : Real.sqrt (h ^ 2 - γ ^ 2) ^ 2 = h ^ 2 - γ ^ 2 := Real.sq_sqrt (by linarith)
  constructor
  · intro H
    have H' : (1 - A2) ^ 2 = Real.sqrt (h ^ 2 - γ ^ 2) ^ 2 := by rw [hs]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp H' with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (h1 | h1) <;> rw [h1] <;> linear_combination hs

/-! ## Eqs. (17)–(18): CW stability -/

/-- Eq. (18): `Z = (1 − 2A² − k^m)² + A²(A² − 2) − h²`, written with `K = k^m`. -/
def Zf (A2 h K : ℝ) : ℝ := (1 - 2 * A2 - K) ^ 2 + A2 * (A2 - 2) - h ^ 2

/-- On a CW state (`h² − γ² = (1 − A²)²`), `−Z − γ² = 1 − X²` with `X = 1 − 2A² − K`. -/
theorem neg_Z_sub (A2 h γ K : ℝ) (hcw : h ^ 2 - γ ^ 2 = (1 - A2) ^ 2) :
    -Zf A2 h K - γ ^ 2 = 1 - (1 - 2 * A2 - K) ^ 2 := by
  unfold Zf; linear_combination hcw

/-- Largest growth rate from eq. (17), `Re δ = −γ + √(−Z)` (the square root of a nonnegative
`Z` contributes only to `Im δ`, and `Real.sqrt` of a negative number is `0`). -/
noncomputable def growth (γ Z : ℝ) : ℝ := -γ + Real.sqrt (-Z)

theorem growth_pos_iff (γ Z : ℝ) (hγ : 0 ≤ γ) : 0 < growth γ Z ↔ γ ^ 2 < -Z := by
  unfold growth
  rw [← Real.lt_sqrt hγ]
  constructor <;> intro h <;> linarith

/-- The CW state is unstable for some `K = k^m ≥ 0` iff `A² < 1`. -/
theorem cw_unstable_iff (A2 h γ : ℝ) (hγ : 0 ≤ γ) (hA : 0 ≤ A2)
    (hcw : h ^ 2 - γ ^ 2 = (1 - A2) ^ 2) :
    (∃ K : ℝ, 0 ≤ K ∧ 0 < growth γ (Zf A2 h K)) ↔ A2 < 1 := by
  constructor
  · rintro ⟨K, hK, hg⟩
    rw [growth_pos_iff _ _ hγ] at hg
    have e := neg_Z_sub A2 h γ K hcw
    by_contra hge
    push_neg at hge
    have hX : 1 - 2 * A2 - K ≤ -1 := by linarith
    nlinarith
  · intro hlt
    refine ⟨1 - A2, by linarith, ?_⟩
    rw [growth_pos_iff _ _ hγ]
    have e := neg_Z_sub A2 h γ (1 - A2) hcw
    nlinarith

/-- For even `m ≠ 0`, `{k^m : k ∈ ℝ} = [0, ∞)`. -/
theorem even_pow_range (m : ℕ) (hm : Even m) (hm0 : m ≠ 0) (K : ℝ) :
    (∃ k : ℝ, k ^ m = K) ↔ 0 ≤ K := by
  constructor
  · rintro ⟨k, rfl⟩; exact hm.pow_nonneg k
  · intro hK; exact ⟨K ^ ((m : ℝ)⁻¹), Real.rpow_inv_natCast_pow hK hm0⟩

/-- The CW stability verdict is the same for every even dispersion order `m`: the state is
unstable for some real wavenumber iff `A² < 1`. -/
theorem cw_unstable_iff_even (m : ℕ) (hm : Even m) (hm0 : m ≠ 0) (A2 h γ : ℝ) (hγ : 0 ≤ γ)
    (hA : 0 ≤ A2) (hcw : h ^ 2 - γ ^ 2 = (1 - A2) ^ 2) :
    (∃ k : ℝ, 0 < growth γ (Zf A2 h (k ^ m))) ↔ A2 < 1 := by
  rw [← cw_unstable_iff A2 h γ hγ hA hcw]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k ^ m, hm.pow_nonneg k, hk⟩
  · rintro ⟨K, hK, hg⟩
    obtain ⟨k, rfl⟩ := (even_pow_range m hm hm0 K).mpr hK
    exact ⟨k, hg⟩

/-- `ψ₊` (`A₊² = 1 − √(h²−γ²) < 1`) is unstable and `ψ₋` (`A₋² > 1`) is stable, for every
even `m`, when `h² > γ²`. -/
theorem plus_unstable_minus_stable (m : ℕ) (hm : Even m) (hm0 : m ≠ 0) (h γ : ℝ)
    (hγ : 0 ≤ γ) (hhγ : γ ^ 2 < h ^ 2) :
    (0 ≤ 1 - Real.sqrt (h ^ 2 - γ ^ 2) →
      ∃ k : ℝ, 0 < growth γ (Zf (1 - Real.sqrt (h ^ 2 - γ ^ 2)) h (k ^ m))) ∧
    ¬ ∃ k : ℝ, 0 < growth γ (Zf (1 + Real.sqrt (h ^ 2 - γ ^ 2)) h (k ^ m)) := by
  have hs : Real.sqrt (h ^ 2 - γ ^ 2) ^ 2 = h ^ 2 - γ ^ 2 := Real.sq_sqrt (by linarith)
  have hpos : 0 < Real.sqrt (h ^ 2 - γ ^ 2) := Real.sqrt_pos.mpr (by linarith)
  constructor
  · intro hA
    exact (cw_unstable_iff_even m hm hm0 _ h γ hγ hA (by linear_combination -hs)).mpr
      (by linarith)
  · intro H
    have := (cw_unstable_iff_even m hm hm0 _ h γ hγ (by linarith) (by linear_combination -hs)).mp H
    linarith

/-! ## Eqs. (19) and (23): tails on the stable background -/

/-- `cos 2Θ₋ = −√(h²−γ²)/h` for `Θ₋ = ½ arccos(−√(1 − γ²/h²))`, eq. (15). -/
theorem cos_two_theta_minus (h γ : ℝ) (hh : 0 < h) (hγ : γ ^ 2 ≤ h ^ 2) :
    Real.cos (2 * (1 / 2 * Real.arccos (-Real.sqrt (1 - γ ^ 2 / h ^ 2)))) =
      -(Real.sqrt (h ^ 2 - γ ^ 2) / h) := by
  have hle : Real.sqrt (1 - γ ^ 2 / h ^ 2) ≤ 1 := by
    have h0' : 0 ≤ γ ^ 2 / h ^ 2 := by positivity
    have := Real.sqrt_le_sqrt (show 1 - γ ^ 2 / h ^ 2 ≤ 1 by linarith)
    rwa [Real.sqrt_one] at this
  have h0 : 0 ≤ Real.sqrt (1 - γ ^ 2 / h ^ 2) := Real.sqrt_nonneg _
  rw [show 2 * (1 / 2 * Real.arccos (-Real.sqrt (1 - γ ^ 2 / h ^ 2))) =
      Real.arccos (-Real.sqrt (1 - γ ^ 2 / h ^ 2)) by ring,
    Real.cos_arccos (by linarith) (by linarith)]
  have hh2 : (h ^ 2 : ℝ) ≠ 0 := by positivity
  rw [show 1 - γ ^ 2 / h ^ 2 = (h ^ 2 - γ ^ 2) / h ^ 2 by rw [sub_div, div_self hh2],
    Real.sqrt_div (by linarith) (h ^ 2), Real.sqrt_sq hh.le]

/-- Constant term of eq. (19) on `ψ₋`: with `A² = 1 + s`, `s² = h² − γ²` and
`h cos 2Θ = −s`, it equals `4s(1+s)`. -/
theorem eq19_constant_on_minus (s h γ cosT : ℝ) (hs : s ^ 2 = h ^ 2 - γ ^ 2)
    (hc : h * cosT = -s) :
    3 * (1 + s) ^ 2 - 4 * (1 + s) - 2 * h * (1 + s) * cosT + 1 + γ ^ 2 - h ^ 2 =
      4 * s * (1 + s) := by
  linear_combination (-2 * (1 + s)) * hc + hs

/-- Eq. (23): at `V = 0` on `ψ₋` the polynomial of eq. (19) in `u = λ^m`, namely
`u² + 2(−1)^{m/2}(2A²−1)u + 4s(1+s)`, factors as
`(u − 2ε(1+s))(u − 2εs)` with `ε = (−1)^{m/2+1}`. -/
theorem eq23_factorisation (u s ε : ℝ) (hε : ε ^ 2 = 1) :
    u ^ 2 + 2 * (-ε) * (2 * (1 + s) - 1) * u + 4 * s * (1 + s) =
      (u - 2 * ε * (1 + s)) * (u - 2 * ε * s) := by
  linear_combination (-4 * s * (1 + s)) * hε

/-- `m = 4` (`ε = (−1)^3 = −1`): neither factor of (23) has a real root when `h² > γ²`, so
no tail decays monotonically. -/
theorem m4_no_real_tail (h γ : ℝ) (hhγ : γ ^ 2 < h ^ 2) (l : ℝ) :
    l ^ 4 - 2 * (-1) * (1 + Real.sqrt (h ^ 2 - γ ^ 2)) ≠ 0 ∧
      l ^ 4 - 2 * (-1) * Real.sqrt (h ^ 2 - γ ^ 2) ≠ 0 := by
  have hpos : 0 < Real.sqrt (h ^ 2 - γ ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have h4 : 0 ≤ l ^ 4 := by positivity
  constructor <;> intro H <;> linarith

/-- `m = 2` (`ε = (−1)^2 = 1`): the first factor has a real root, the monotone `tanh` tail. -/
theorem m2_real_tail (h γ : ℝ) :
    Real.sqrt (2 * (1 + Real.sqrt (h ^ 2 - γ ^ 2))) ^ 2 -
      2 * 1 * (1 + Real.sqrt (h ^ 2 - γ ^ 2)) = 0 := by
  have h0 : 0 ≤ Real.sqrt (h ^ 2 - γ ^ 2) := Real.sqrt_nonneg _
  rw [Real.sq_sqrt (by linarith)]; ring

/-! ## Eqs. (20)–(21): the exact `m = 2` dark soliton -/

theorem tanh_hasDerivAt (c τ : ℝ) :
    HasDerivAt (fun t => Real.tanh (c * t)) (c * (1 - Real.tanh (c * τ) * Real.tanh (c * τ))) τ := by
  have h1 := RCA.External.Dynamics.CollectiveConformitySource.hasDerivAt_tanh (c * τ)
  have h2 : HasDerivAt (fun t => c * t) c τ := by
    simpa using (hasDerivAt_id τ).const_mul c
  have h3 : HasDerivAt (fun t => Real.tanh (c * t)) ((1 - Real.tanh (c * τ) ^ 2) * c) τ :=
    h1.comp τ h2
  convert h3 using 1
  ring

/-- `T = tanh(cτ)` satisfies `T'' = −2c² T (1 − T²)`, i.e. `T'' = −A² T(1 − T²)` for
`c = A/√2`. -/
theorem tanh_second_derivative (c τ : ℝ) :
    HasDerivAt (fun t => c * (1 - Real.tanh (c * t) * Real.tanh (c * t)))
      (-2 * c ^ 2 * Real.tanh (c * τ) * (1 - Real.tanh (c * τ) * Real.tanh (c * τ))) τ := by
  have h := ((tanh_hasDerivAt c τ).mul (tanh_hasDerivAt c τ)).const_sub 1 |>.const_mul c
  convert h using 1
  ring

theorem two_c_sq (A : ℝ) : -2 * (A / Real.sqrt 2) ^ 2 = -A ^ 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; ring

/-- Residual of the stationary eq. (4), `m = 2`, `V = 0`, for `ψ = iA e^{iΘ} T` with
`ψ'' = iA e^{iΘ} T₂`, `ψ* = −iA e^{−iΘ} T`, `|ψ|² = A²T²`: it vanishes when
`T₂ = −A²T(1 − T²)` and `1 − A² + iγ + h e^{−2iΘ} = 0`. -/
theorem eq20_residual_zero (A T T2 h γ E Ec : ℂ) (hE : E * Ec = 1)
    (hT2 : T2 = -A ^ 2 * T * (1 - T ^ 2))
    (hamp : (1 - A ^ 2 + γ * I) + h * Ec ^ 2 = 0) :
    I * A * E * T2 - (A ^ 2 * T ^ 2) * (I * A * E * T) + I * A * E * T
      - h * (-(I * A * Ec * T)) + γ * I * (I * A * E * T) = 0 := by
  linear_combination (I * A * E) * hT2 + (I * A * E * T) * hamp + (-(I * A * h * Ec * T)) * hE

theorem phase_conj_mul (Θ : ℝ) :
    Complex.exp ((Θ : ℂ) * I) * Complex.exp (-(Θ : ℂ) * I) = 1 := by
  rw [← Complex.exp_add]; simp

theorem phase_conj_sq (Θ : ℝ) :
    Complex.exp (-(Θ : ℂ) * I) ^ 2 =
      ((Real.cos (2 * Θ) : ℝ) : ℂ) - ((Real.sin (2 * Θ) : ℝ) : ℂ) * I := by
  rw [sq, ← Complex.exp_add,
    show -(Θ : ℂ) * I + -(Θ : ℂ) * I = ((-(2 * Θ) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- Eq. (21): `Θ = ½ arcsin(γ/h)` gives `h cos 2Θ = √(h²−γ²)` and `h sin 2Θ = γ`. -/
theorem eq21_phase (h γ : ℝ) (hh : 0 < h) (hγ : γ ^ 2 ≤ h ^ 2) :
    h * Real.cos (2 * (1 / 2 * Real.arcsin (γ / h))) = Real.sqrt (h ^ 2 - γ ^ 2) ∧
      h * Real.sin (2 * (1 / 2 * Real.arcsin (γ / h))) = γ := by
  have habs : |γ| ≤ h := by
    rw [← Real.sqrt_sq hh.le, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hγ
  have h1 : -1 ≤ γ / h := by
    rw [le_div_iff₀ hh]; linarith [neg_abs_le γ]
  have h2 : γ / h ≤ 1 := by
    rw [div_le_one hh]; linarith [le_abs_self γ]
  rw [show 2 * (1 / 2 * Real.arcsin (γ / h)) = Real.arcsin (γ / h) by ring,
    Real.cos_arcsin, Real.sin_arcsin h1 h2]
  have hh0 : h ≠ 0 := hh.ne'
  have hh2 : (h ^ 2 : ℝ) ≠ 0 := by positivity
  constructor
  · rw [show 1 - (γ / h) ^ 2 = (h ^ 2 - γ ^ 2) / h ^ 2 by rw [div_pow, sub_div, div_self hh2],
      Real.sqrt_div (by linarith) (h ^ 2), Real.sqrt_sq hh.le, mul_comm]
    exact div_mul_cancel₀ _ hh0
  · rw [mul_comm]; exact div_mul_cancel₀ _ hh0

/-- Eq. (21) amplitude condition: with `A² = 1 + √(h²−γ²)` and `Θ = ½ arcsin(γ/h)`,
`1 − A² + iγ + h e^{−2iΘ} = 0`. -/
theorem eq21_amplitude (h γ : ℝ) (hh : 0 < h) (hγ : γ ^ 2 ≤ h ^ 2) :
    (1 - ((1 + Real.sqrt (h ^ 2 - γ ^ 2) : ℝ) : ℂ) + (γ : ℂ) * I) +
      (h : ℂ) * Complex.exp (-((1 / 2 * Real.arcsin (γ / h) : ℝ) : ℂ) * I) ^ 2 = 0 := by
  obtain ⟨hc, hs⟩ := eq21_phase h γ hh hγ
  rw [phase_conj_sq]
  generalize 2 * (1 / 2 * Real.arcsin (γ / h)) = θ at hc hs ⊢
  generalize Real.cos θ = cθ at hc ⊢
  generalize Real.sin θ = sθ at hs ⊢
  apply Complex.ext <;> simp <;> linarith

/-! ## Energy scaling `E ∝ τ₀^{−(m−1)}` -/

/-- Scaling covariance of the stationary pure-`m` equation `s f^{(m)} − μ f + f³ = 0`:
`a f(c x)` with `a² = c^m` solves it with `μ = c^m`. -/
theorem scaled_profile (m : ℕ) (s : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ m f)
    (hode : ∀ x, s * iteratedDeriv m f x - f x + f x ^ 3 = 0) (c a : ℝ) (ha : a ^ 2 = c ^ m)
    (x : ℝ) :
    s * iteratedDeriv m (fun y => a * f (c * y)) x - c ^ m * (a * f (c * x)) +
      (a * f (c * x)) ^ 3 = 0 := by
  have hcd : ContDiff ℝ m (fun y => f (c * y)) := hf.comp (contDiff_const.mul contDiff_id)
  rw [iteratedDeriv_const_mul hcd.contDiffAt a, iteratedDeriv_comp_const_mul hf c]
  beta_reduce
  have h0 := hode (c * x)
  linear_combination (a * c ^ m) * h0 + (a * f (c * x) ^ 3) * ha

/-- Power of the rescaled profile: with `a = τ^{−m/2}`, `∫ (a f(x/τ))² = τ^{1−m} ∫ f²`. -/
theorem power_scaling (f : ℝ → ℝ) (m : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    ∫ x, (τ ^ (-(m : ℝ) / 2) * f (x / τ)) ^ 2 = τ ^ (1 - (m : ℝ)) * ∫ y, f y ^ 2 := by
  have e1 : (τ ^ (-(m : ℝ) / 2)) ^ 2 = τ ^ (-(m : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; congr 1; push_cast; ring
  have e2 : τ ^ (1 - (m : ℝ)) = τ ^ (-(m : ℝ)) * τ := by
    rw [show (1 - (m : ℝ)) = -(m : ℝ) + 1 by ring, Real.rpow_add hτ, Real.rpow_one]
  have hc := MeasureTheory.Measure.integral_comp_div (fun y => f y ^ 2) τ
  try simp only at hc
  simp_rw [mul_pow]
  rw [MeasureTheory.integral_const_mul, hc, abs_of_pos hτ, smul_eq_mul, e1, e2]
  ring

end External.Solitons.EvenOrderDispersion
