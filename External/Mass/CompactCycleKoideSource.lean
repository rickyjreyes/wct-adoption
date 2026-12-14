import Mathlib
import External.Mass.CompactCycleKoide

/-! WCT-07 source layer: arXiv 2605.10245 v2, Secs. VI–IX.

Verified against the full v2 text (eqs. (38)–(44), (55), (57)–(63), (65)–(67), Table I).

What is proved here:
* eq. (39): `|1 - e^{-inΔ}|² = 2(1 - cos nΔ)` (`link_factor`);
* eq. (41): per-mode completing the square (`complete_square`), the stationary value that
  gives the Gaussian phase `γ = g_B²/(4κ_B) ⟨j,Gj⟩`;
* eq. (43): the Green sum `Σ (1 - cos(2πn/3))/n² = 2π²/9` (`green_sum`), proved from
  `ζ(2) = π²/6` by removing the multiples of three, hence `γ_C3 = 2λ_B/9` (`gammaC3_eq`);
* eq. (58): the determinant of the shift-space amplitude
  `det(s1 + dU + d*U†) = s³ - 3s|d|² + e^{iδ}d³ + e^{-iδ}d*³` with `U = e^{iγ}P` and `δ = 3γ`
  (`det_Z_shift`), and in polar form `= s³ - 3sr² + 2r³cos(3θ+δ)` (`det_Z_polar`);
* eqs. (61)–(62): the orientation potential is minimised exactly when `3θ + δ ∈ 2πℤ`
  (`orientation_min_iff`); the minimum is three-fold degenerate (`orientation_min_degenerate`),
  so the "physical chamber" in eq. (63) is an additional selection;
* eq. (63): `θ = -δ_f/3 = -2λ_B/9` (`selected_angle`);
* the coefficient `λ_B = π² g_B²/κ_B` is not fixed: every angle is reached by some `λ_B`
  (`lambda_reaches_every_angle`), and different `λ_B` give different angles
  (`angle_injective_in_lambda`). The value `-2/9` is the benchmark `λ_B = 1`, as v2 states;
* the τ-mass test of Table I ("cone from m_e, m_μ") uses only the Koide relation:
  it is the larger root of the Koide quadratic (`koide_quadratic_iff`, `koide_cone_root`)
  and holds for every orientation θ (`trig_masses_on_cone`), so it carries no information
  about `λ_B` or the determinant selection.

Numerics recorded in Papers/WCT-07.md (mpmath, 30 digits) reproduce Table I:
`θ_eμ = -0.22222204707…`, `θ_eμ + 2/9 = 1.7515×10⁻⁷`, cone `m_τ = 1776.96903 MeV`,
`λ_B=1` normalised to `m_μ`: `m_τ = 1776.96750 MeV`. They are not Lean theorems.
-/

namespace External.Mass.CompactCycleKoideSource

open Real ComplexConjugate

/-! ### Eq. (39): the link factor -/

theorem link_factor (x : ℝ) :
    Complex.normSq (1 - Complex.exp (((-x : ℝ) : ℂ) * Complex.I)) = 2 * (1 - Real.cos x) := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  linear_combination Real.sin_sq_add_cos_sq x

/-! ### Eq. (41): completing the square mode by mode -/

theorem complete_square (κ k g j a : ℝ) (hκ : κ ≠ 0) (hk : k ≠ 0) :
    -κ*k*a^2 + g*j*a = -κ*k*(a - g*j/(2*κ*k))^2 + g^2*j^2/(4*κ*k) := by
  first | (field_simp; done) | (field_simp; ring)

/-- The stationary value of a mode with stiffness `κk` and source `g j` is `g²j²/(4κk)`;
the sum over modes with `k_n = n²`, `j_n² = 2(1-cos nΔ)` (both signs of `n`) is eq. (41)–(42). -/
theorem stationary_value (κ k g j : ℝ) (hκ : κ ≠ 0) (hk : k ≠ 0) :
    -κ*k*(g*j/(2*κ*k))^2 + g*j*(g*j/(2*κ*k)) = g^2*j^2/(4*κ*k) := by
  rw [complete_square κ k g j _ hκ hk]
  ring

/-! ### Eq. (43): the C3 Green sum -/

private lemma cos_two_pi_div_three : Real.cos (2*π/3) = -1/2 := by
  rw [show 2*π/3 = π - π/3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num

private lemma cos_four_pi_div_three : Real.cos (4*π/3) = -1/2 := by
  rw [show 4*π/3 = π/3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]; norm_num

/-- Harmonics divisible by three do not see the C3 step; the others see `3/2`. -/
theorem one_sub_cos_third (n : ℕ) :
    1 - Real.cos (2*π*n/3) = if 3 ∣ n then 0 else 3/2 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 3 ∧ n = r + 3*q :=
    ⟨n/3, n%3, Nat.mod_lt _ (by norm_num), by omega⟩
  have harg : 2*π*((r + 3*q : ℕ) : ℝ)/3 = 2*π*(r : ℝ)/3 + (q : ℝ)*(2*π) := by
    push_cast; ring
  rw [harg, Real.cos_add_nat_mul_two_pi]
  split_ifs with h
  · have h0 : r = 0 := by omega
    subst h0
    simp
  · have h12 : r = 1 ∨ r = 2 := by omega
    rcases h12 with rfl | rfl
    · rw [show 2*π*((1:ℕ):ℝ)/3 = 2*π/3 by push_cast; ring, cos_two_pi_div_three]; norm_num
    · rw [show 2*π*((2:ℕ):ℝ)/3 = 4*π/3 by push_cast; ring, cos_four_pi_div_three]; norm_num

theorem multiples_of_three_sum :
    HasSum (fun n : ℕ => if 3 ∣ n then (1:ℝ)/(n:ℝ)^2 else 0) (π^2/54) := by
  have hinj : Function.Injective (fun m : ℕ => 3*m) := fun a b h => by
    have h' : 3*a = 3*b := h
    omega
  have hf : ∀ x, x ∉ Set.range (fun m : ℕ => 3*m) →
      (fun n : ℕ => if 3 ∣ n then (1:ℝ)/(n:ℝ)^2 else 0) x = 0 := by
    intro x hx
    show (if 3 ∣ x then (1:ℝ)/(x:ℝ)^2 else 0) = 0
    rw [if_neg]
    rintro ⟨k, rfl⟩
    exact hx ⟨k, rfl⟩
  refine (hinj.hasSum_iff hf).mp ?_
  have hcomp : (fun n : ℕ => if 3 ∣ n then (1:ℝ)/(n:ℝ)^2 else 0) ∘ (fun m : ℕ => 3*m) =
      fun m : ℕ => (1/9 : ℝ) * ((1:ℝ)/(m:ℝ)^2) := by
    funext m
    simp only [Function.comp_apply]
    rw [if_pos (dvd_mul_right 3 m)]
    push_cast
    ring
  rw [hcomp]
  have h := hasSum_zeta_two.mul_left (1/9 : ℝ)
  convert h using 1
  ring

/-- The summand of eq. (43). -/
noncomputable def greenTerm (n : ℕ) : ℝ := (1 - Real.cos (2*π*n/3)) / (n:ℝ)^2

theorem greenTerm_eq (n : ℕ) :
    greenTerm n = (3/2) * ((1:ℝ)/(n:ℝ)^2 - if 3 ∣ n then (1:ℝ)/(n:ℝ)^2 else 0) := by
  unfold greenTerm
  rw [one_sub_cos_third]
  split_ifs <;> ring

/-- Eq. (43): `Σ_{n≥1} (1 - cos(2πn/3))/n² = 2π²/9` (the `n = 0` term is `0`). -/
theorem green_sum : HasSum greenTerm (2*π^2/9) := by
  have h := (hasSum_zeta_two.sub multiples_of_three_sum).mul_left (3/2 : ℝ)
  have e : (3/2 : ℝ) * (π^2/6 - π^2/54) = 2*π^2/9 := by ring
  rw [e] at h
  convert h using 1
  funext n
  exact greenTerm_eq n

/-- Eq. (42) at `Δ = 2π/3`: `γ_C3 = (λ_B/π²) Σ (1-cos(2πn/3))/n²`. -/
noncomputable def gammaC3 (lamB : ℝ) : ℝ := lamB / π^2 * (2*π^2/9)

theorem gammaC3_eq (lamB : ℝ) : gammaC3 lamB = 2*lamB/9 := by
  unfold gammaC3
  have : π^2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  first | (field_simp; done) | (field_simp; ring)

theorem gammaC3_is_green (lamB : ℝ) :
    HasSum (fun n => lamB / π^2 * greenTerm n) (gammaC3 lamB) :=
  green_sum.mul_left _

/-! ### Eq. (58): the shift-space determinant -/

theorem circulant_det {R : Type*} [CommRing R] (s a b : R) :
    Matrix.det !![s, a, b; b, s, a; a, b, s] = s^3 + a^3 + b^3 - 3*s*a*b := by
  simp [Matrix.det_fin_three]
  ring

/-- `Z = s1 + dU + d*U†` with `U = e^{iγ}P`, `P` the cyclic shift. With `δ = 3γ` this is eq. (58). -/
theorem det_Z_shift (s d : ℂ) (γ : ℝ) :
    Matrix.det !![s, d * Complex.exp (γ*Complex.I), conj d * Complex.exp (-(γ*Complex.I));
        conj d * Complex.exp (-(γ*Complex.I)), s, d * Complex.exp (γ*Complex.I);
        d * Complex.exp (γ*Complex.I), conj d * Complex.exp (-(γ*Complex.I)), s] =
      s^3 - 3*s*(d * conj d) + Complex.exp (((3*γ : ℝ) : ℂ)*Complex.I) * d^3 +
        Complex.exp (-(((3*γ : ℝ) : ℂ)*Complex.I)) * (conj d)^3 := by
  rw [circulant_det]
  have h1 : Complex.exp (γ*Complex.I) * Complex.exp (-(γ*Complex.I)) = 1 := by
    rw [← Complex.exp_add]; simp
  have h3 : Complex.exp (((3*γ : ℝ) : ℂ)*Complex.I) = Complex.exp (γ*Complex.I)^3 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h3' : Complex.exp (-(((3*γ : ℝ) : ℂ)*Complex.I)) = Complex.exp (-(γ*Complex.I))^3 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [h3, h3']
  linear_combination (-3*s*d*conj d) * h1

theorem polar_cube (r θ δ : ℝ) :
    Complex.exp (δ*Complex.I) * ((r:ℂ) * Complex.exp (θ*Complex.I))^3 =
      ((r^3 : ℝ) : ℂ) * Complex.exp (((3*θ+δ : ℝ) : ℂ)*Complex.I) := by
  have e : Complex.exp (δ*Complex.I) * Complex.exp (((3*θ : ℝ) : ℂ)*Complex.I) =
      Complex.exp (((3*θ+δ : ℝ) : ℂ)*Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [mul_pow, ← Complex.exp_nat_mul,
    show ((3:ℕ):ℂ) * ((θ:ℂ) * Complex.I) = ((3*θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    mul_left_comm, e, Complex.ofReal_pow]

/-- The orientation-dependent part of eq. (58) in polar form `d = r e^{iθ}`. -/
theorem aniso_identity (r θ δ : ℝ) :
    Complex.exp (δ*Complex.I) * ((r:ℂ) * Complex.exp (θ*Complex.I))^3 +
      Complex.exp (-(δ*Complex.I)) * (conj ((r:ℂ) * Complex.exp (θ*Complex.I)))^3 =
      ((2*r^3*Real.cos (3*θ+δ) : ℝ) : ℂ) := by
  have hc : Complex.exp (-(δ*Complex.I)) * (conj ((r:ℂ) * Complex.exp (θ*Complex.I)))^3 =
      conj (Complex.exp (δ*Complex.I) * ((r:ℂ) * Complex.exp (θ*Complex.I))^3) := by
    simp only [map_mul, map_pow, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
      mul_neg]
  rw [hc, polar_cube, Complex.add_conj]
  congr 1
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  ring

theorem normSq_polar (r θ : ℝ) :
    (r:ℂ) * Complex.exp (θ*Complex.I) * conj ((r:ℂ) * Complex.exp (θ*Complex.I)) =
      ((r^2 : ℝ) : ℂ) := by
  have he : Complex.normSq (Complex.exp (θ*Complex.I)) = 1 := by
    rw [Complex.normSq_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination Real.cos_sq_add_sin_sq θ
  rw [Complex.mul_conj, Complex.normSq_mul, Complex.normSq_ofReal, he]
  push_cast; ring

/-- Eq. (58) for real `s` and `d = r e^{iθ}`: `det Z = s³ - 3sr² + 2r³cos(3θ + 3γ)`. -/
theorem det_Z_polar (s r θ γ : ℝ) (d : ℂ) (hd : d = (r:ℂ) * Complex.exp (θ*Complex.I)) :
    Matrix.det !![(s:ℂ), d * Complex.exp (γ*Complex.I), conj d * Complex.exp (-(γ*Complex.I));
        conj d * Complex.exp (-(γ*Complex.I)), (s:ℂ), d * Complex.exp (γ*Complex.I);
        d * Complex.exp (γ*Complex.I), conj d * Complex.exp (-(γ*Complex.I)), (s:ℂ)] =
      ((s^3 - 3*s*r^2 + 2*r^3*Real.cos (3*θ + 3*γ) : ℝ) : ℂ) := by
  subst hd
  rw [det_Z_shift]
  have ha := aniso_identity r θ (3*γ)
  have hn := normSq_polar r θ
  push_cast at ha hn ⊢
  linear_combination ha - 3*(s:ℂ) * hn

/-! ### Eqs. (61)–(63): selection of the orientation -/

/-- `V_θ = -2ρ r³ cos(3θ + δ)`, eq. (61). -/
noncomputable def Vtheta (ρ r δ θ : ℝ) : ℝ := -2*ρ*r^3*Real.cos (3*θ+δ)

theorem orientation_min_iff (ρ r δ θ : ℝ) (hρ : 0 < ρ) (hr : 0 < r) :
    (∀ θ', Vtheta ρ r δ θ ≤ Vtheta ρ r δ θ') ↔ ∃ k : ℤ, 3*θ + δ = k*(2*π) := by
  unfold Vtheta
  have hc : 0 < 2*ρ*r^3 := by positivity
  constructor
  · intro h
    have h1 := h (-δ/3)
    rw [show 3*(-δ/3)+δ = 0 by ring, Real.cos_zero] at h1
    have hge : 1 ≤ Real.cos (3*θ+δ) := by nlinarith
    have heq : Real.cos (3*θ+δ) = 1 := le_antisymm (Real.cos_le_one _) hge
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp heq
    exact ⟨n, hn.symm⟩
  · rintro ⟨k, hk⟩ θ'
    have h1 : Real.cos (3*θ+δ) = 1 := (Real.cos_eq_one_iff _).mpr ⟨k, hk.symm⟩
    rw [h1]
    nlinarith [Real.cos_le_one (3*θ'+δ)]

/-- The minimum of eq. (61) is not unique: `-δ/3` and `-δ/3 + 2π/3` both minimise.
Eq. (63) needs the extra "physical chamber" choice. -/
theorem orientation_min_degenerate (ρ r δ : ℝ) (hρ : 0 < ρ) (hr : 0 < r) :
    (∀ θ', Vtheta ρ r δ (-δ/3) ≤ Vtheta ρ r δ θ') ∧
      (∀ θ', Vtheta ρ r δ (-δ/3 + 2*π/3) ≤ Vtheta ρ r δ θ') ∧
      -δ/3 ≠ -δ/3 + 2*π/3 := by
  refine ⟨(orientation_min_iff ρ r δ _ hρ hr).mpr ⟨0, by push_cast; ring⟩,
    (orientation_min_iff ρ r δ _ hρ hr).mpr ⟨1, by push_cast; ring⟩, ?_⟩
  have := Real.pi_pos
  intro h
  linarith

/-- Eq. (63): with `δ_f = 3γ_C3`, the chamber angle `-δ_f/3` equals `-2λ_B/9`. -/
theorem selected_angle (lamB : ℝ) :
    -(3*gammaC3 lamB)/3 = -(2*lamB/9) ∧ 3*(-(3*gammaC3 lamB)/3) + 3*gammaC3 lamB = 0 := by
  rw [gammaC3_eq]
  constructor <;> ring

/-! ### The matching coefficient is free -/

theorem lambda_reaches_every_angle (θstar : ℝ) :
    ∃ lamB : ℝ, -(3*gammaC3 lamB)/3 = θstar :=
  ⟨-(9*θstar/2), by rw [gammaC3_eq]; ring⟩

theorem angle_injective_in_lambda {l1 l2 : ℝ}
    (h : -(3*gammaC3 l1)/3 = -(3*gammaC3 l2)/3) : l1 = l2 := by
  rw [gammaC3_eq, gammaC3_eq] at h
  linarith

/-- The benchmark `λ_B = 1` is the value producing `-2/9`; no other value does. -/
theorem minus_two_ninths_iff (lamB : ℝ) : -(3*gammaC3 lamB)/3 = -2/9 ↔ lamB = 1 := by
  rw [gammaC3_eq]
  constructor <;> intro h <;> linarith

/-! ### The τ-mass test is the Koide relation alone -/

/-- For `x = √m_e`, `y = √m_μ`, the Koide relation for `z = √m_τ` is a quadratic
with the two roots `2(x+y) ± √(3(x²+4xy+y²))`. -/
theorem koide_quadratic_iff (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2*(x+y+z)^2 = 3*(x^2+y^2+z^2) ↔
      z = 2*(x+y) + Real.sqrt (3*(x^2+4*x*y+y^2)) ∨
        z = 2*(x+y) - Real.sqrt (3*(x^2+4*x*y+y^2)) := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3*(x^2+4*x*y+y^2) by positivity)
  set s := Real.sqrt (3*(x^2+4*x*y+y^2))
  have key : 2*(x+y+z)^2 - 3*(x^2+y^2+z^2) =
      -((z - (2*(x+y)+s))*(z - (2*(x+y)-s))) := by
    linear_combination (-1:ℝ) * hs
  constructor
  · intro h
    have h0 : (z - (2*(x+y)+s))*(z - (2*(x+y)-s)) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h1
    · left; linarith
    · right; linarith
  · intro h
    have h0 : (z - (2*(x+y)+s))*(z - (2*(x+y)-s)) = 0 := by
      rcases h with h | h <;> rw [h] <;> ring
    linarith

theorem koide_cone_root (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let z := 2*(x+y) + Real.sqrt (3*(x^2+4*x*y+y^2))
    2*(x+y+z)^2 = 3*(x^2+y^2+z^2) := by
  intro z
  exact (koide_quadratic_iff x y z hx hy).mpr (Or.inl rfl)

/-- Every eq.-(55) triple lies on the Koide cone, for every orientation `θ`. Hence the
cone prediction of `m_τ` from `(m_e, m_μ)` is independent of `λ_B` and of eqs. (57)–(63). -/
theorem trig_masses_on_cone (s θ x y z : ℝ) (hx : x = s*(1+Real.sqrt 2*Real.cos θ))
    (hy : y = s*(1+Real.sqrt 2*Real.cos (θ+2*π/3)))
    (hz : z = s*(1+Real.sqrt 2*Real.cos (θ+4*π/3))) :
    2*(x+y+z)^2 = 3*(x^2+y^2+z^2) := by
  by_cases hs : s = 0
  · rw [hx, hy, hz, hs]; ring
  have hsum : x + y + z = 3*s := by
    have hc1 : Real.cos (θ+2*π/3) = -(1/2)*Real.cos θ - Real.sqrt 3/2*Real.sin θ := by
      rw [Real.cos_add, show 2*π/3 = π - π/3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
        Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
    have hc2 : Real.cos (θ+4*π/3) = -(1/2)*Real.cos θ + Real.sqrt 3/2*Real.sin θ := by
      rw [show θ+4*π/3 = (θ+π/3)+π by ring, Real.cos_add_pi, Real.cos_add,
        Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
    rw [hx, hy, hz, hc1, hc2]; ring
  have hne : x + y + z ≠ 0 := by rw [hsum]; exact mul_ne_zero (by norm_num) hs
  exact (External.Mass.CompactCycleKoide.koide_iff_trig x y z hne).mpr ⟨s, θ, hs, hx, hy, hz⟩

end External.Mass.CompactCycleKoideSource
