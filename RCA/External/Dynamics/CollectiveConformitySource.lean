import Mathlib
import RCA.External.Dynamics.CollectiveConformity

/-! RCA-10 source layer: arXiv 2605.10721 v1, Methods E (spinodal line) and G (tipping point).

Checked against the full v1 text. The source states:
* eq. (4) `m = tanh[β(m+h)]`; spinodal conditions `F = 0`, `F' = 0` with
  `F(m) = m - tanh[β(m+h)]`; "the second condition gives `β sech²[β(m+h)] = 1`";
  `|m_spinodal| = √(1 - 1/β)`; "from `h = arctanh(m)/β - m`" eq. (5)
  `|h_spinodal(β)| = √(1-1/β) - (1/β) arctanh √(1-1/β)`;
* Methods G: `m_tot = (N m + N_s s)/N_tot`, `m = m_tot + z(m_tot - s)`, `z = N_s/N`,
  eq. (6) `m_tot = tanh[β(m_tot+h)] + z(s - m_tot)`, and the tipping condition
  `z = β sech²[β(m_tot+h)] - 1`.

Proved here: the derivative of `F` (`F_hasDerivAt`), the reduction of the two spinodal
conditions (`spinodal_iff`), the inversion `h = artanh(m)/β - m` (`spinodal_bias`), eq. (5)
exactly, including the sign of its right-hand side (`eq5`, via `t ≤ sinh t cosh t`),
attainment of the spinodal for every `β > 1` (`spinodal_attained`), the population identity
(`total_magnetization`), eq. (6) (`eq6_iff`) and the tipping derivative (`tipping_iff`).

Not proved: that the spinodal is a saddle-node (non-degeneracy of `F''`), the stability
of the branches under the finite-`N` Glauber dynamics, and the experimental fits.
-/

namespace RCA.External.Dynamics.CollectiveConformitySource

open RCA.External.Dynamics.CollectiveConformity

/-! ### tanh, sech² and artanh -/

theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc0 : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc0
  have e : Real.tanh = fun y => Real.sinh y / Real.cosh y :=
    funext fun y => Real.tanh_eq_sinh_div_cosh y
  convert h using 1 <;>
    first
    | exact e
    | (rw [Real.tanh_eq_sinh_div_cosh, div_pow, one_sub_div (pow_ne_zero 2 hc0)]; ring)

theorem one_sub_tanh_sq (x : ℝ) : 1 - Real.tanh x ^ 2 = 1 / Real.cosh x ^ 2 := by
  have hc := Real.cosh_pos x
  have hsc := Real.cosh_sq_sub_sinh_sq x
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  conv_rhs => rw [← hsc, sub_div, div_self (pow_ne_zero 2 hc.ne')]

/-- `artanh x = ½ log((1+x)/(1-x))`. -/
noncomputable def artanh (x : ℝ) : ℝ := (1/2) * Real.log ((1+x)/(1-x))

theorem tanh_artanh {x : ℝ} (h1 : -1 < x) (h2 : x < 1) : Real.tanh (artanh x) = x := by
  rw [← oddLogistic_eq_tanh]
  unfold oddLogistic artanh
  have hq : 0 < (1+x)/(1-x) := div_pos (by linarith) (by linarith)
  have hb : (1 - x) ≠ 0 := by linarith
  rw [show 2*((1/2)*Real.log ((1+x)/(1-x))) = Real.log ((1+x)/(1-x)) by ring, Real.exp_log hq,
    div_sub_one hb, div_add_one hb, div_div_div_cancel_right₀ hb,
    show 1 + x - (1 - x) = 2*x by ring, show 1 + x + (1 - x) = 2 by ring]
  ring

theorem artanh_tanh (y : ℝ) : artanh (Real.tanh y) = y := by
  rw [← oddLogistic_eq_tanh]
  unfold artanh oddLogistic
  have h1 : Real.exp (2*y) + 1 ≠ 0 := by have := Real.exp_pos (2*y); linarith
  rw [one_add_div h1, one_sub_div h1, div_div_div_cancel_right₀ h1,
    show Real.exp (2*y) + 1 + (Real.exp (2*y) - 1) = 2*Real.exp (2*y) by ring,
    show Real.exp (2*y) + 1 - (Real.exp (2*y) - 1) = 2 by ring,
    mul_div_cancel_left₀ _ (two_ne_zero), Real.log_exp]
  ring

theorem artanh_neg (x : ℝ) : artanh (-x) = -artanh x := by
  unfold artanh
  rw [show (1 + -x)/(1 - -x) = ((1+x)/(1-x))⁻¹ by rw [inv_div]; ring, Real.log_inv]
  ring

theorem artanh_nonneg {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) : 0 ≤ artanh a := by
  unfold artanh
  have : 1 ≤ (1+a)/(1-a) := by
    have hp : 0 < 1 - a := by linarith
    rw [le_div_iff₀ hp]; linarith
  have := Real.log_nonneg this
  linarith

/-- `(1 - tanh² t) t ≤ tanh t` for `t ≥ 0`; equivalently `t ≤ sinh t cosh t`. -/
theorem tanh_bound {t : ℝ} (ht : 0 ≤ t) : (1 - Real.tanh t ^ 2) * t ≤ Real.tanh t := by
  have hc := Real.cosh_pos t
  have h2 : 2*t ≤ Real.sinh (2*t) := Real.self_le_sinh_iff.mpr (by linarith)
  rw [Real.sinh_two_mul] at h2
  rw [one_sub_tanh_sq, Real.tanh_eq_sinh_div_cosh]
  have e2 : Real.sinh t / Real.cosh t = (Real.sinh t * Real.cosh t) * (1 / Real.cosh t ^ 2) := by
    first | (field_simp; done) | (field_simp; ring)
  rw [e2]
  have hpos : 0 < 1 / Real.cosh t ^ 2 := by positivity
  nlinarith [h2, hpos]

/-! ### Spinodal line, Methods E -/

/-- `F(m) = m - tanh[β(m+h)]`. -/
noncomputable def F (β h m : ℝ) : ℝ := m - Real.tanh (β*(m+h))

theorem F_hasDerivAt (β h m : ℝ) :
    HasDerivAt (F β h) (1 - β*(1 - Real.tanh (β*(m+h))^2)) m := by
  have hin : HasDerivAt (fun m => β*(m+h)) β m := by
    simpa using ((hasDerivAt_id m).add_const h).const_mul β
  have h2 := (hasDerivAt_id m).sub ((hasDerivAt_tanh (β*(m+h))).comp m hin)
  have e : F β h = fun y => id y - (Real.tanh ∘ fun m => β*(m+h)) y := rfl
  rw [e]
  convert h2 using 1
  ring

/-- The source's second condition, `β sech²[β(m+h)] = 1`, is `F'(m) = 0`. -/
theorem F_deriv_zero_iff (β h m : ℝ) :
    1 - β*(1 - Real.tanh (β*(m+h))^2) = 0 ↔ β * (1 / Real.cosh (β*(m+h))^2) = 1 := by
  rw [one_sub_tanh_sq]
  constructor <;> intro h <;> linarith

theorem spinodal_iff (β h m : ℝ) :
    (F β h m = 0 ∧ 1 - β*(1 - Real.tanh (β*(m+h))^2) = 0) ↔
      (m = Real.tanh (β*(m+h)) ∧ β*(1 - m^2) = 1) := by
  unfold F
  constructor
  · rintro ⟨h1, h2⟩
    have ht : Real.tanh (β*(m+h)) = m := by linarith
    rw [ht] at h2
    exact ⟨ht.symm, by linarith⟩
  · rintro ⟨h1, h2⟩
    rw [← h1]
    exact ⟨by ring, by linarith⟩

theorem spinodal_bias {β h m : ℝ} (hβ : β ≠ 0) (hfix : m = Real.tanh (β*(m+h))) :
    h = artanh m / β - m := by
  have e : artanh m = β*(m+h) := by
    rw [show artanh m = artanh (Real.tanh (β*(m+h))) from congrArg artanh hfix, artanh_tanh]
  rw [e, mul_div_cancel_left₀ _ hβ]
  ring

/-- Eq. (5), with the sign of the right-hand side: at a spinodal point with `β > 1`,
`|h| = √(1-1/β) - (1/β) artanh √(1-1/β)`. -/
theorem eq5 {β h m : ℝ} (hβ : 1 < β) (hfix : m = Real.tanh (β*(m+h)))
    (hcrit : β*(1 - m^2) = 1) :
    |h| = Real.sqrt (1 - 1/β) - artanh (Real.sqrt (1 - 1/β)) / β := by
  have hβ0 : β ≠ 0 := by linarith
  have hm2 : m^2 = 1 - 1/β := spinodal_amplitude_squared β m hβ0 hcrit
  have ha : Real.sqrt (1 - 1/β) = |m| := by rw [← hm2, Real.sqrt_sq_eq_abs]
  rw [ha]
  have hh := spinodal_bias hβ0 hfix
  set a := |m| with ha_def
  have ha0 : 0 ≤ a := abs_nonneg m
  have ha2 : a^2 = 1 - 1/β := by rw [ha_def, sq_abs, hm2]
  have hinv : 0 < 1/β := by positivity
  have ha1 : a < 1 := by
    by_contra hc
    push_neg at hc
    nlinarith
  -- `artanh a / β ≤ a`
  have hle : artanh a / β ≤ a := by
    have ht0 := artanh_nonneg ha0 ha1
    have hb := tanh_bound ht0
    rw [tanh_artanh (by linarith) ha1, ha2] at hb
    have : artanh a / β = (1 - (1 - 1/β)) * artanh a := by
      ring
    rw [this]
    linarith
  have key : h = artanh a / β - a ∨ h = -(artanh a / β - a) := by
    rcases le_or_lt 0 m with hm | hm
    · left
      rw [ha_def, abs_of_nonneg hm]
      exact hh
    · right
      rw [ha_def, abs_of_neg hm, artanh_neg]
      rw [hh]
      ring
  have hn : artanh a / β - a ≤ 0 := by linarith
  rcases key with hk | hk
  · rw [hk, abs_of_nonpos hn]
    ring
  · rw [hk, abs_neg, abs_of_nonpos hn]
    ring

/-- The spinodal is attained for every `β > 1`. -/
theorem spinodal_attained {β : ℝ} (hβ : 1 < β) :
    let m := Real.sqrt (1 - 1/β)
    let hs := artanh m / β - m
    m = Real.tanh (β*(m+hs)) ∧ β*(1 - m^2) = 1 := by
  intro m hs
  have hβ0 : β ≠ 0 := by linarith
  have hinv : 0 < 1/β := by positivity
  have hinv1 : 1/β < 1 := by rw [div_lt_one (by linarith : (0:ℝ) < β)]; exact hβ
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hm2 : m^2 = 1 - 1/β := Real.sq_sqrt (by linarith)
  have hm1 : m < 1 := by nlinarith [hm2, hinv, hm0]
  constructor
  · have e : β*(m+hs) = artanh m := by
      show β*(m + (artanh m / β - m)) = artanh m
      first | (field_simp; done) | (field_simp; ring)
    rw [e, tanh_artanh (by linarith) hm1]
  · rw [hm2]
    first | (field_simp; done) | (field_simp; ring)

/-! ### Tipping point, Methods G -/

theorem total_magnetization (N Ns m s : ℝ) (hN : 0 < N) (hNs : 0 ≤ Ns) :
    m = (N*m + Ns*s)/(N+Ns) + (Ns/N)*((N*m + Ns*s)/(N+Ns) - s) := by
  have h1 : N + Ns ≠ 0 := by linarith
  have h2 : N ≠ 0 := hN.ne'
  first | (field_simp; done) | (field_simp; ring)

/-- Eq. (6) is the agents' fixed-point equation rewritten in `m_tot`. -/
theorem eq6_iff (β h z s mtot : ℝ) :
    mtot + z*(mtot - s) = Real.tanh (β*(mtot+h)) ↔
      mtot = Real.tanh (β*(mtot+h)) + z*(s - mtot) := by
  constructor <;> intro hh <;> linarith

/-- `F(m_tot) = m_tot - tanh[β(m_tot+h)] - z(s - m_tot)`. -/
noncomputable def G (β h z s mtot : ℝ) : ℝ := mtot - Real.tanh (β*(mtot+h)) - z*(s - mtot)

theorem G_hasDerivAt (β h z s mtot : ℝ) :
    HasDerivAt (G β h z s) (1 - β*(1 - Real.tanh (β*(mtot+h))^2) + z) mtot := by
  have hF := F_hasDerivAt β h mtot
  have hl : HasDerivAt (fun y => z*(s - y)) (-z) mtot := by
    simpa using ((hasDerivAt_id mtot).const_sub s).const_mul z
  have e : G β h z s = fun y => F β h y - z*(s - y) := rfl
  rw [e]
  convert hF.sub hl using 1
  ring

/-- The tipping condition `G' = 0` is `z = β sech²[β(m_tot+h)] - 1`, as in the source. -/
theorem tipping_iff (β h z mtot : ℝ) :
    1 - β*(1 - Real.tanh (β*(mtot+h))^2) + z = 0 ↔
      z = β * (1 / Real.cosh (β*(mtot+h))^2) - 1 := by
  rw [one_sub_tanh_sq]
  constructor <;> intro hh <;> linarith

/-- With no stubborn agents the tipping condition reduces to the spinodal condition. -/
theorem tipping_zero (β h s mtot : ℝ) : G β h 0 s mtot = F β h mtot := by
  unfold G F; ring

end RCA.External.Dynamics.CollectiveConformitySource
