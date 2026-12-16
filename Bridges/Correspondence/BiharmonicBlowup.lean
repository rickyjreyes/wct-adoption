import Mathlib
import WCT.Registry
import External.Adoption.BiharmonicBlowupScaling

/-! # Correspondence record support: Nguyen, Dinh, arXiv 2610.24244 v1, "Nonradial finite-time
blow-up for the mass-critical inhomogeneous biharmonic NLS" (inventory: physics rank 247,
label DIRECT ADOPTION)

Item record: `Correspondence/papers/arXiv.2610.24244.json`.

External objects are stated in the paper's own variables: `h(s) = e^{−s⁴}`,
`ω_R = 1 − h(|x|/R)`, `p = (8−2b)/N`, `q = p + 2`, `θ = 1 − b/4`, `γ = q/2 − θ`.

The bridges compare them with Reyes objects:
* D4: frozen fourth-order binding problem (2026-10-23, after this v1);
* HUB App. B: the Derrick–Pohozaev scaling with `k⁴` regularization (2025-08-13/09-08).

The Reyes objects come from `WCT.Registry` and are never redefined here. -/

noncomputable section

namespace Bridges.Correspondence.BiharmonicBlowup

open WCT.Registry Real MeasureTheory

/-! ## External: the exponential multiplier (§2) -/

/-- `h(s) = e^{−s⁴}`. -/
def h (s : ℝ) : ℝ := Real.exp (-s ^ 4)

theorem h_pos (s : ℝ) : 0 < h s := Real.exp_pos _

theorem h_le_one (s : ℝ) : h s ≤ 1 := by
  unfold h; rw [Real.exp_le_one_iff]; have := pow_nonneg (sq_nonneg s) 2; nlinarith

/-- `h′(s) = −4s³h(s)`. -/
theorem h_hasDerivAt (s : ℝ) : HasDerivAt h (-4 * s ^ 3 * h s) s := by
  have hp := ((hasDerivAt_id' s).pow 4).neg.exp
  unfold h
  convert hp using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, mul_one] <;> ring

/-- I06 (Lemma 2.1), the radial eigenvalue: `(r h(r/R))′ = h(s)(1 − 4s⁴)` with `s = r/R`. -/
theorem radial_eigenvalue (R r : ℝ) (hR : R ≠ 0) :
    HasDerivAt (fun r => r * h (r / R)) (h (r / R) * (1 - 4 * (r / R) ^ 4)) r := by
  have hd : HasDerivAt (fun r : ℝ => r / R) (1 / R) r := (hasDerivAt_id' r).div_const R
  have hc := (h_hasDerivAt (r / R)).comp r hd
  have hm := (hasDerivAt_id' r).mul hc
  have hR' := hR
  convert hm using 1 <;>
    first | rfl | (simp only [Function.comp_apply]; field_simp; ring) |
      (simp only [Function.comp_apply]; field_simp) | (field_simp; ring) | field_simp

/-- I06 (Lemma 2.1), the defect bound: both eigenvalues `h` and `h(1 − 4s⁴)` are at most
`1 − ω = h`, so `1 − λ ≥ ω` for each of them. -/
theorem eigen_defect (s : ℝ) :
    1 - h s ≤ 1 - h s * (1 - 4 * s ^ 4) ∧ 1 - h s ≤ 1 - h s := by
  refine ⟨?_, le_rfl⟩
  have := h_pos s; have h4 : 0 ≤ s ^ 4 := by positivity
  nlinarith [mul_nonneg this.le h4]

/-- I06 (Lemma 2.1), the Laplacian: `φ″ + (N−1)φ′/r = h(N − 4s⁴)` for `φ′ = r h`. -/
theorem multiplier_laplacian (N r s : ℝ) (hr : r ≠ 0) :
    h s * (1 - 4 * s ^ 4) + (N - 1) * (r * h s) / r = h s * (N - 4 * s ^ 4) := by
  first | (field_simp; ring) | (field_simp; done)

/-- I05, the elementary defect bounds with `x = (|x|/R)⁴`: `½ min(x,1) ≤ 1 − e^{−x}`. -/
theorem one_add_mul_exp_neg_le (x : ℝ) : (1 + x) * Real.exp (-x) ≤ 1 := by
  have h1 := Real.add_one_le_exp x
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-x)
  nlinarith

theorem defect_lower (x : ℝ) (hx : 0 ≤ x) : min x 1 / 2 ≤ 1 - Real.exp (-x) := by
  have key := one_add_mul_exp_neg_le x
  have he := Real.exp_pos (-x)
  have hx1 : 0 < 1 + x := by linarith
  rcases le_total x 1 with h | h
  · rw [min_eq_left h]
    nlinarith [mul_nonneg hx (sub_nonneg.2 h)]
  · rw [min_eq_right h]
    nlinarith

/-- I05, the upper bound `1 − e^{−x} ≤ min(x, 1)`. -/
theorem defect_upper (x : ℝ) : 1 - Real.exp (-x) ≤ min x 1 := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 := Real.exp_pos (-x)
  exact le_min (by linarith) (by linarith)

/-- I13 (Prop. 4.1 Step 3), `s⁴e^{−s⁴} ≤ 1 − e^{−s⁴}`, i.e. `x e^{−x} ≤ 1 − e^{−x}`. -/
theorem xexp_le_defect (x : ℝ) : x * Real.exp (-x) ≤ 1 - Real.exp (-x) := by
  have := one_add_mul_exp_neg_le x; linarith

/-- I14 (Prop. 5.1), `∂_j(a_j a_k) = h(N + 1 − 8s⁴)a_k`: the divergence `h(N − 4s⁴)` plus the
transport term `a·∇a_k = h a_k + a_k s h′(s)`, with `s h′(s) = −4s⁴h(s)`. -/
theorem transport_factor (N s : ℝ) :
    h s * (N - 4 * s ^ 4) + (h s + s * (-4 * s ^ 3 * h s)) = h s * (N + 1 - 8 * s ^ 4) := by
  ring

/-- I14 (Prop. 5.1), `|a|⁴ ≤ R⁴ω_R` for `a = x h(|x|/R)` (radial form). -/
theorem multiplier_fourth_power (R r : ℝ) (hR : R ≠ 0) :
    (r * h (r / R)) ^ 4 ≤ R ^ 4 * (1 - h (r / R)) := by
  have hR0 : R ≠ 0 := hR
  set s := r / R with hs
  have hr : r = s * R := by rw [hs]; field_simp
  have h0 := h_pos s
  have h1 := h_le_one s
  have key : s ^ 4 * h s ≤ 1 - h s := xexp_le_defect (s ^ 4)
  have h4 : h s ^ 4 ≤ h s := pow_le_of_le_one h0.le h1 (by norm_num)
  have hs4 : 0 ≤ s ^ 4 := by positivity
  have hR4 : 0 ≤ R ^ 4 := by positivity
  calc (r * h s) ^ 4 = R ^ 4 * (s ^ 4 * h s ^ 4) := by rw [hr]; ring
    _ ≤ R ^ 4 * (1 - h s) :=
      mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left h4 hs4) key) hR4

/-! ## External: exponent bookkeeping (§1, §3) -/

/-- I04, mass-critical relation `Np + 2b = 8` for `p = (8 − 2b)/N`. -/
theorem mass_critical_relation (N b p : ℝ) (hN : N ≠ 0) (hp : p = (8 - 2 * b) / N) :
    N * p + 2 * b = 8 := by
  subst hp; first | (field_simp; done) | (field_simp; ring)

/-- I09 (eq. (3.2)), `θ = 1 − b/4 = N(q−2)/8`, `γ = q/2 − θ = p/2 + b/4`, `b + 4θ = 4`. -/
theorem gn_exponents (N b p : ℝ) (hcrit : N * p + 2 * b = 8) :
    1 - b / 4 = N * ((p + 2) - 2) / 8 ∧ (p + 2) / 2 - (1 - b / 4) = p / 2 + b / 4 ∧
      b + 4 * (1 - b / 4) = 4 := by
  refine ⟨?_, by ring, by ring⟩
  linear_combination (-1 / 8 : ℝ) * hcrit

/-- I09 (Step 3–4), `γ/(1−θ) = 1 + 2p/b`, `b/(1−θ) = 4`, `2γ/(1−θ) = 2 + 4p/b`. -/
theorem young_exponents (b p : ℝ) (hb : b ≠ 0) :
    (p / 2 + b / 4) / (1 - (1 - b / 4)) = 1 + 2 * p / b ∧ b / (1 - (1 - b / 4)) = 4 ∧
      2 * (p / 2 + b / 4) / (1 - (1 - b / 4)) = 2 + 4 * p / b := by
  have e : 1 - (1 - b / 4) = b / 4 := by ring
  rw [e]
  refine ⟨?_, ?_, ?_⟩ <;> first | (field_simp; ring) | (field_simp; done)

/-- I09 (Step 2), the inner-annulus coefficients: `ρ^{−b}((ρ/R)⁴)^{1−θ} = R^{−b}` with
`1 − θ = b/4`. -/
theorem inner_coefficient (ρ R b : ℝ) (hρ : 0 < ρ) (hR : 0 < R) :
    ρ ^ (-b) * ((ρ / R) ^ (4 : ℝ)) ^ (b / 4) = R ^ (-b) := by
  rw [← Real.rpow_mul (div_pos hρ hR).le, show (4 : ℝ) * (b / 4) = b by ring,
    Real.div_rpow hρ.le hR.le, Real.rpow_neg hρ.le, Real.rpow_neg hR.le]
  have : ρ ^ b ≠ 0 := (Real.rpow_pos_of_pos hρ b).ne'
  have : R ^ b ≠ 0 := (Real.rpow_pos_of_pos hR b).ne'
  first | (field_simp; done) | (field_simp; ring)

/-- I09 (Step 2), `d_j ρ^{−b−4θ} = R^{−4}` on inner annuli, using `b + 4θ = 4`. -/
theorem inner_coefficient' (ρ R b θ : ℝ) (hρ : 0 < ρ) (hR : 0 < R) (hb : b + 4 * θ = 4) :
    (ρ / R) ^ (4 : ℝ) * ρ ^ (-(b + 4 * θ)) = R ^ (-(4 : ℝ)) := by
  rw [hb, Real.div_rpow hρ.le hR.le, Real.rpow_neg hρ.le, Real.rpow_neg hR.le]
  have : ρ ^ (4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hρ 4).ne'
  have : R ^ (4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hR 4).ne'
  first | (field_simp; done) | (field_simp; ring)

/-! ## External: virial algebra (§4) -/

/-- I13 (Prop. 4.1 Step 3), the nonlinear virial integrand:
`−(2p/q)Δφ_R + (4/q)∇φ_R·∇|x|^{−b}` with `Δφ_R = h(N − 4s⁴)`, `∇φ_R·∇|x|^{−b} = −b h|x|^{−b}`
equals `−(2/q)h(Np + 2b − 4ps⁴)`, and with `Np + 2b = 8` it is `−16/q + (2/q)Θ_R`,
`Θ_R = 8ω_R + 4ps⁴h`. -/
theorem nonlinear_virial_rewrite (N b p q s : ℝ) (hcrit : N * p + 2 * b = 8) :
    -(2 * p / q) * (h s * (N - 4 * s ^ 4)) + 4 / q * (-b * h s) =
      -(16 / q) + 2 / q * (8 * (1 - h s) + 4 * p * s ^ 4 * h s) := by
  have : -(2 * p / q) * (h s * (N - 4 * s ^ 4)) + 4 / q * (-b * h s) =
      -(2 / q) * (h s * (N * p + 2 * b - 4 * p * s ^ 4)) := by ring
  rw [this, hcrit]; ring

/-- I13, `0 ≤ Θ_R ≤ (8 + 4p)ω_R` for `p ≥ 0`. -/
theorem theta_bounds (p s : ℝ) (hp : 0 ≤ p) :
    0 ≤ 8 * (1 - h s) + 4 * p * s ^ 4 * h s ∧
      8 * (1 - h s) + 4 * p * s ^ 4 * h s ≤ (8 + 4 * p) * (1 - h s) := by
  have h0 := h_pos s; have h1 := h_le_one s
  have key : s ^ 4 * h s ≤ 1 - h s := xexp_le_defect (s ^ 4)
  have hs4 : 0 ≤ s ^ 4 := by positivity
  constructor
  · have : 0 ≤ p * (s ^ 4 * h s) := mul_nonneg hp (mul_nonneg hs4 h0.le)
    nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left key hp]

/-- I13 (Step 4), recovery of the energy: `8‖Δu‖² − 16V = 16E` with `E = ½‖Δu‖² − V`,
`V = (1/q)∫|x|^{−b}|u|^q`. -/
theorem energy_recovery (K V E : ℝ) (hE : E = 1 / 2 * K - V) : 8 * K - 16 * V = 16 * E := by
  subst hE; ring

/-- I13 (Prop. 4.1), the assembly of Steps 1–4 with the paper's estimates as hypotheses. -/
theorem coercive_virial_assembly (Mp K V E DR Hs Ls Ns ε F1 F2 : ℝ)
    (hE : E = 1 / 2 * K - V) (hsplit : Mp = Hs + Ls + (-16 * V + Ns))
    (hH : Hs ≤ 8 * K - 8 * DR) (hL : Ls ≤ ε * DR + F1) (hN : Ns ≤ ε * DR + F2) :
    Mp ≤ 16 * E - (8 - 2 * ε) * DR + (F1 + F2) := by
  subst hE; rw [hsplit]; nlinarith

/-! ## External: virial–defect estimate and the Riccati argument (§5–6) -/

/-- I14 (Prop. 5.1), solving the quadratic inequality `X² ≤ aX + c` gives `X ≤ a + √c`. -/
theorem quadratic_bound (X a c : ℝ) (ha : 0 ≤ a)
    (h : X ^ 2 ≤ a * X + c) : X ≤ a + Real.sqrt c := by
  rcases lt_or_le c 0 with hc | hc
  · rw [Real.sqrt_eq_zero'.mpr hc.le, add_zero]
    by_contra hlt
    push_neg at hlt
    nlinarith [mul_pos (sub_pos.2 hlt) (lt_of_le_of_lt ha hlt)]
  by_contra hlt
  push_neg at hlt
  have hs := Real.sq_sqrt hc
  have hs0 := Real.sqrt_nonneg c
  have hXpos : 0 < X := by linarith
  have h1 := mul_lt_mul_of_pos_right hlt hXpos
  have h2 := mul_le_mul_of_nonneg_left (show Real.sqrt c ≤ X by linarith) hs0
  nlinarith

/-- I15 (proof of Theorem 1.1), the Riccati obstruction: a positive differentiable `y` on
`[t₀, ∞)` with `y′ ≥ κy⁴`, `κ > 0`, cannot exist. -/
theorem riccati_no_global (y y' : ℝ → ℝ) (t0 κ : ℝ) (hκ : 0 < κ)
    (hd : ∀ t, t0 ≤ t → HasDerivAt y (y' t) t) (hpos : ∀ t, t0 ≤ t → 0 < y t)
    (hineq : ∀ t, t0 ≤ t → κ * y t ^ 4 ≤ y' t) : False := by
  let g : ℝ → ℝ := fun s => (y s ^ 3)⁻¹ + 3 * κ * s
  have hg : ∀ t, t0 ≤ t →
      HasDerivAt g (-(3 * y t ^ 2 * y' t) / (y t ^ 3) ^ 2 + 3 * κ) t := by
    intro t ht
    have h1 := ((hd t ht).pow 3).inv (pow_ne_zero 3 (hpos t ht).ne')
    have h2 := (hasDerivAt_id' t).const_mul (3 * κ)
    convert h1.add h2 using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, mul_one] <;> ring
  have hnonpos : ∀ t, t0 ≤ t → -(3 * y t ^ 2 * y' t) / (y t ^ 3) ^ 2 + 3 * κ ≤ 0 := by
    intro t ht
    have hyp : 0 < (y t ^ 3) ^ 2 := by have := hpos t ht; positivity
    have key : 3 * κ ≤ 3 * y t ^ 2 * y' t / (y t ^ 3) ^ 2 := by
      rw [le_div_iff₀ hyp]
      nlinarith [mul_le_mul_of_nonneg_left (hineq t ht) (by positivity : (0 : ℝ) ≤ 3 * y t ^ 2)]
    have : -(3 * y t ^ 2 * y' t) / (y t ^ 3) ^ 2 = -(3 * y t ^ 2 * y' t / (y t ^ 3) ^ 2) :=
      neg_div _ _
    linarith
  have hanti : AntitoneOn g (Set.Ici t0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici t0)
    · exact fun t ht => (hg t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hg t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hg t (le_of_lt ht)).deriv]
      exact hnonpos t (le_of_lt ht)
  have hy0 := hpos t0 le_rfl
  have hinv0 : 0 < (y t0 ^ 3)⁻¹ := inv_pos.2 (pow_pos hy0 3)
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = t0 + (y t0 ^ 3)⁻¹ / (3 * κ) + 1 := ⟨_, rfl⟩
  have hT : t0 ≤ T := by
    have : 0 ≤ (y t0 ^ 3)⁻¹ / (3 * κ) := div_nonneg hinv0.le (by linarith)
    linarith
  have h3 : (y T ^ 3)⁻¹ + 3 * κ * T ≤ (y t0 ^ 3)⁻¹ + 3 * κ * t0 :=
    hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hT) hT
  have e : 3 * κ * ((y t0 ^ 3)⁻¹ / (3 * κ)) = (y t0 ^ 3)⁻¹ := by
    have : (3 * κ) ≠ 0 := by positivity
    have : y t0 ^ 3 ≠ 0 := by positivity
    first | (field_simp; done) | (field_simp; ring)
  have hpT : 0 < (y T ^ 3)⁻¹ := inv_pos.2 (pow_pos (hpos T hT) 3)
  have : 3 * κ * T = 3 * κ * t0 + 3 * κ * ((y t0 ^ 3)⁻¹ / (3 * κ)) + 3 * κ := by
    rw [hTdef]; ring
  linarith

/-! ## External: Pohozaev identities and strong instability (§7) -/

/-- I17 (Lemma 7.1), the algebra of the two Pohozaev identities, with
`A = ‖ΔQ‖²`, `B = ‖Q‖²`, `C = ∫|x|^{−b}|Q|^q` and `qN = 2N + 8 − 2b`:
`A/2 = C/q` (so `E(Q) = 0`), `ωB = ((4 − b)/N)A`, and `ω > 0`. -/
theorem pohozaev_consequences (N b ω A B C q : ℝ) (hN : 0 < N) (hb4 : b < 4) (hA : 0 < A)
    (hB : 0 < B) (hq : q * N = 2 * N + 8 - 2 * b)
    (h1 : A + ω * B - C = 0) (h2 : (N - 4) / 2 * A + N / 2 * ω * B - (N - b) / q * C = 0) :
    A / 2 = C / q ∧ ω * B = (4 - b) / N * A ∧ 0 < ω := by
  have hq0 : 0 < q := by
    by_contra hc
    push_neg at hc
    have hqN : q * N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hN.le
    linarith
  have hq0' : q ≠ 0 := hq0.ne'
  have h2' : (N - 4) / 2 * A + N / 2 * ω * B = (N - b) * C / q := by
    have : (N - b) / q * C = (N - b) * C / q := by ring
    linarith
  rw [eq_div_iff hq0'] at h2'
  have hC : C = q * A / 2 := by
    linear_combination (1 / 4 : ℝ) * h2' - (N * q / 8) * h1 - (C / 8) * hq
  have hωB : ω * B = (4 - b) / N * A := by
    have : ω * B = C - A := by linarith
    rw [this, hC, div_mul_eq_mul_div, eq_div_iff hN.ne']
    linear_combination (A / 2) * hq
  refine ⟨?_, hωB, ?_⟩
  · rw [hC]; first | (field_simp; done) | (field_simp; ring)
  · have hpos : 0 < ω * B := by rw [hωB]; exact mul_pos (div_pos (by linarith) hN) hA
    by_contra hω
    push_neg at hω
    nlinarith

/-- I16 (Corollary 1.5 proof), with `E(Q) = 0` written as `C = qA/2`:
`E(cQ) = ½c²A − (c^q/q)C < 0` for every `c > 1`, `q > 2`, `A > 0`. -/
theorem scaled_energy_negative (A q c : ℝ) (hA : 0 < A) (hq : 2 < q) (hc : 1 < c) :
    1 / 2 * c ^ (2 : ℝ) * A - c ^ q / q * (q * A / 2) < 0 := by
  have hlt : c ^ (2 : ℝ) < c ^ q := Real.rpow_lt_rpow_of_exponent_lt hc hq
  have hq0 : q ≠ 0 := by linarith
  have e : c ^ q / q * (q * A / 2) = c ^ q * A / 2 := by
    first | (field_simp; done) | (field_simp; ring)
  rw [e]
  nlinarith

/-- I16, `‖cQ − Q‖ = |c − 1|‖Q‖`. -/
theorem scaled_distance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Q : E) (c : ℝ) :
    ‖c • Q - Q‖ = |c - 1| * ‖Q‖ := by
  rw [show c • Q - Q = (c - 1) • Q by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]

/-! ## Bridges -/

/-- Derrick–Pohozaev scaling of a weighted potential term, proved from the integral on
`ℝ^d`: `∫ |x|^{−b} |λ^η A(λ^s x)|^q dx = λ^{sb + ηq − ds} ∫ |x|^{−b}|A|^q`. With `b = 0` this
is the nonlinear term of HUB:B; with `s = 1`, `η = N/2`, it is the potential term of (1.1). -/
theorem weighted_nonlinear_scaling (d : ℕ) (A : EuclideanSpace ℝ (Fin d) → ℝ)
    (b η s q l : ℝ) (hl : 0 < l) :
    ∫ x, ‖x‖ ^ (-b) * |l ^ η * A (l ^ s • x)| ^ q =
      l ^ (s * b + η * q - d * s) * ∫ x, ‖x‖ ^ (-b) * |A x| ^ q := by
  have hls : 0 < l ^ s := Real.rpow_pos_of_pos hl s
  have hlη : 0 < l ^ η := Real.rpow_pos_of_pos hl η
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ (-b) * |l ^ η * A (l ^ s • x)| ^ q =
      (l ^ (s * b) * l ^ (η * q)) * (‖l ^ s • x‖ ^ (-b) * |A (l ^ s • x)| ^ q) := by
    intro x
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hls, Real.mul_rpow hls.le (norm_nonneg x),
      abs_mul, abs_of_pos hlη, Real.mul_rpow hlη.le (abs_nonneg _), ← Real.rpow_mul hl.le,
      ← Real.rpow_mul hl.le]
    have hcan : l ^ (s * b) * l ^ (s * -b) = 1 := by
      rw [← Real.rpow_add hl]; simp
    linear_combination (-(l ^ (η * q)) * ‖x‖ ^ (-b) * |A (l ^ s • x)| ^ q) * hcan
  simp_rw [hpt]
  rw [integral_const_mul,
    Measure.integral_comp_smul volume (fun y => ‖y‖ ^ (-b) * |A y| ^ q) (l ^ s),
    finrank_euclideanSpace_fin, smul_eq_mul]
  have h2 : |((l ^ s) ^ d)⁻¹| = l ^ (-(d * s)) := by
    rw [abs_of_pos (inv_pos.2 (pow_pos hls d)), ← Real.rpow_natCast, ← Real.rpow_mul hl.le,
      Real.rpow_neg hl.le, mul_comm s]
  have h3 : l ^ (s * b) * l ^ (η * q) * l ^ (-(d * s)) = l ^ (s * b + η * q - d * s) := by
    rw [← Real.rpow_add hl, ← Real.rpow_add hl, sub_eq_add_neg]
  rw [h2, ← h3]
  ring

/-- HUB:B counter-bridge. Under any convention `A_λ(x) = λ^η A(λ^s x)` on `ℝ^d`, the nonlinear
exponent is `(p+2)η − ds` (`weighted_nonlinear_scaling`, `b = 0`). If the printed gradient
exponent `d − 2 + 2η` equals the chain-rule count `2η + 2s − ds` (`d ≠ 2`), and the printed
nonlinear exponent `d − (p+2)η` equals `(p+2)η − ds`, then `η = 0`. The three printed HUB:B
exponents are therefore not jointly consistent for any `η ≠ 0`. -/
theorem hub_stated_exponents_inconsistent (d p η s : ℝ) (hd : d ≠ 2) (hp : p + 2 ≠ 0)
    (hgrad : (hubStatedExponents d p η).1 = 2 * η + 2 * s - d * s)
    (hnl : (hubStatedExponents d p η).2.2 = (p + 2) * η - d * s) : η = 0 := by
  simp only [hubStatedExponents] at hgrad hnl
  have hs : s = -1 := by
    have : (d - 2) * (s + 1) = 0 := by linear_combination hgrad
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (by linarith) hd
    · linarith
  have : (p + 2) * η = 0 := by rw [hs] at hnl; linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hp
  · exact h

/-- HUB:B, the printed bilaplacian and gradient exponents are both the chain-rule counts for
the convention `A_λ(x) = λ^η A(x/λ)` (`s = −1`). -/
theorem hub_quadratic_exponents_are_s_neg_one (d p η : ℝ) :
    (hubStatedExponents d p η).1 = 2 * η + 2 * (-1) - d * (-1) ∧
      (hubStatedExponents d p η).2.1 = 2 * η + 4 * (-1) - d * (-1) := by
  simp only [hubStatedExponents]; constructor <;> ring

/-- I03/I04 bridge (PARTIAL with HUB:B): under `u_λ = λ^{N/2}u(λx)` (`s = 1`, `η = N/2`) the
weighted potential exponent `b + (N/2)(p+2) − N` equals the bilaplacian exponent
`2η + 4 − N` iff `Np + 2b = 8`: mass criticality is the equal-scaling case of the HUB:B
Derrick count. -/
theorem mass_critical_iff_equal_scaling (N b p : ℝ) :
    1 * b + N / 2 * (p + 2) - N * 1 = 2 * (N / 2) + 4 * 1 - N * 1 ↔ N * p + 2 * b = 8 := by
  constructor <;> intro h
  · linear_combination 2 * h
  · linear_combination h / 2

/-- I02 bridge (STRUCTURAL with D4:H). At `N = 2`, `b = 0` (`q = 6`), the energy of (1.1),
`½D − C/6`, is `½·H_D4` at `k = 0`, `β = 0`, `γ = −1`. D4 requires `k > 0` and `γ > 0`, and the
paper requires `b > 0`, so neither side admits this point. -/
theorem energy_at_N2_b0_is_d4 (M D K Q C : ℝ) :
    1 / 2 * D - 1 / 6 * C = 1 / 2 * d4Energy 0 0 (-1) M D K Q C := by
  unfold d4Energy; ring

/-- I17 bridge (STRUCTURAL with D4:dilation eq. (3)). At `k = β = 0`, `γ = −1`, D4's dilation
stationarity is twice the zero-energy Pohozaev relation `½D − C/6 = 0` of Lemma 7.1
(`N = 2`, `b = 0`). -/
theorem d4_stationarity_is_pohozaev (D K Q C : ℝ) :
    d4Stationarity 0 0 (-1) D K Q C = 2 * (1 / 2 * D - 1 / 6 * C) := by
  unfold d4Stationarity; ring

/-- I03 bridge: at `k = 0`, `B = 0` the D4 dilation polynomial is `λ⁴P` (`z = λ²`), the same
`λ⁴` homogeneity as `E(u_λ) = λ⁴E(u)` for (1.1). -/
theorem d4_dilation_homogeneous (P M l : ℝ) : d4DilationPoly P 0 0 M (l ^ 2) = l ^ 4 * P := by
  unfold d4DilationPoly; ring

/-- I01 counter-bridge (D4 domain): with `γ ≥ 0` the D4 leading coefficient `P = D + γS/3` is
positive, so at `k = 0`, `B = 0` the dilation energy is positive. -/
theorem d4_dilation_positive (D γ S M z : ℝ) (hD : 0 < D) (hγ : 0 ≤ γ) (hS : 0 ≤ S)
    (hz : 0 < z) : 0 < d4DilationPoly (D + γ * S / 3) 0 0 M z := by
  have : d4DilationPoly (D + γ * S / 3) 0 0 M z = (D + γ * S / 3) * z ^ 2 := by
    unfold d4DilationPoly; ring
  rw [this]; positivity

/-- I01 counter-bridge: a negative leading coefficient `D + γS/3 < 0` (the negative-energy
regime of Theorem 1.1) forces the focusing sign `γ < 0`, outside D4's `γ > 0`. -/
theorem negative_energy_needs_focusing (D S γ : ℝ) (hD : 0 < D) (hS : 0 ≤ S)
    (h : D + γ * S / 3 < 0) : γ < 0 := by
  by_contra h'
  push_neg at h'
  nlinarith [mul_nonneg h' hS]

/-- I16 bridge: for `P < 0` the D4 dilation polynomial at `k = 0`, `B = 0` is unbounded below
(the scalar mechanism behind `E(cQ) < 0`). -/
theorem dilation_unbounded_below (P M L : ℝ) (hP : P < 0) :
    ∃ z > 0, d4DilationPoly P 0 0 M z < L := by
  have hnP : 0 < -P := by linarith
  have hq : 0 ≤ |L| / -P := div_nonneg (abs_nonneg L) hnP.le
  refine ⟨1 + |L| / -P, by linarith, ?_⟩
  generalize hz : 1 + |L| / -P = z
  have e : d4DilationPoly P 0 0 M z = P * z ^ 2 := by unfold d4DilationPoly; ring
  have hz1 : 1 ≤ z := by rw [← hz]; linarith
  have hzz : z ≤ z ^ 2 := by nlinarith
  have h1 : P * z ^ 2 ≤ P * z := mul_le_mul_of_nonpos_left hzz hP.le
  have h2 : P * z = P - |L| := by
    rw [← hz]
    have : -P ≠ 0 := hnP.ne'
    have : P ≠ 0 := hP.ne
    first | (field_simp; done) | (field_simp; ring)
  have h3 := neg_abs_le L
  rw [e]; linarith

end Bridges.Correspondence.BiharmonicBlowup
