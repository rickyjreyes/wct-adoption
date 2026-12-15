import Mathlib

/-! # (inventory label: DIRECT ADOPTION) Y. Fleck, T. G. Seidel,
J. Yelo-Sarrión, J. Javaloyes, S. V. Gurevich, "Aberration stabilized light bullets in normal
dispersion injected Kerr resonators", arXiv 2611.03459 v1 (2 Nov 2026)

Identity (reconciled 2026-12-15): permanent identifier `10.48550/arXiv.2611.03459`;
inventory internal id 109; displayed physics ledger rank 100. This paper is the correct
record for requested rank #100. The mathematics below is valid for this paper; no adoption
conclusion is drawn in this module.

Source equation (full v1 text read): eq. (1), generalized Lugiato–Lefever equation
`∂ₜE = Y − (1 + iθ)E + iE|E|² + i d₂∂²_z E + d₃∂³_z E + iBΔ⊥E + iSΔ⊥²E`, with the stated
transverse phase rate `−i(Bk² − Sk⁴)` and the claim that for `S < 0` the aberration term
supplies confinement even when `B < 0`; the "analytical CW solution".

Results:
* `transverse_symbol`: the transverse operator acts on `e^{ik·x}` as `−i(Bk² − Sk⁴)`.
* `transverse_flow_unitary`: that linear transverse flow preserves the modulus of every mode.
  Contrast `pff_band_mode_grows`: a mode inside the PFF band (`σ(k) > 0`, real) grows.
  `no_transverse_band_growth`: the biharmonic term of eq. (1) is dispersive (imaginary)
  and cannot produce the PFF finite-`k` Lyapunov band-pass; the shared object is the
  operator `Δ²` only, with a different (imaginary) coefficient.
* `aberration_phase_positive`: for `S < 0` and `k² > B/S` (`k ≠ 0`) the phase rate is
  positive even if `B < 0` (the paper's confinement statement, at the level of the symbol).
* `cw_intensity`: homogeneous stationary states satisfy `|Y|² = I(1 + (θ − I)²)`,
  `I = |E|²`: the Lugiato–Lefever (1987) CW relation.
* Prior art for `Δ²`/fourth-order diffraction and dispersion: Karpman (1996),
  Fibich–Ilan–Papanicolaou (2002); pure-quartic solitons (2016); the aberration model is
  the authors' own earlier ref. [44].
-/

namespace External.Adoption.LightBulletAberration

open Complex

theorem transverse_symbol (B S k : ℝ) :
    I * B * (-(k : ℂ) ^ 2) + I * S * ((k : ℂ) ^ 2) ^ 2
      = -I * ((B * k ^ 2 - S * k ^ 4 : ℝ) : ℂ) := by
  push_cast; ring

theorem transverse_flow_unitary (B S k t : ℝ) :
    ‖exp (-I * ((B * k ^ 2 - S * k ^ 4 : ℝ) : ℂ) * t)‖ = 1 := by
  have : -I * ((B * k ^ 2 - S * k ^ 4 : ℝ) : ℂ) * t
      = ((-(B * k ^ 2 - S * k ^ 4) * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem pff_band_mode_grows (σ t : ℝ) (hσ : 0 < σ) (ht : 0 < t) : 1 < Real.exp (σ * t) :=
  by
  have hp := mul_pos hσ ht
  have := Real.add_one_lt_exp hp.ne'
  linarith

theorem no_transverse_band_growth (B S : ℝ) :
    ¬ ∃ k t : ℝ, 1 < ‖exp (-I * ((B * k ^ 2 - S * k ^ 4 : ℝ) : ℂ) * t)‖ := by
  rintro ⟨k, t, h⟩
  rw [transverse_flow_unitary] at h
  exact lt_irrefl _ h

theorem aberration_phase_positive (B S k : ℝ) (hS : S < 0) (hk0 : k ≠ 0) (hk : B / S < k ^ 2) :
    0 < B * k ^ 2 - S * k ^ 4 := by
  have h1 : k ^ 2 * S < B := (div_lt_iff_of_neg hS).1 hk
  have h2 : 0 < k ^ 2 := by positivity
  have : B * k ^ 2 - S * k ^ 4 = k ^ 2 * (B - S * k ^ 2) := by ring
  rw [this]
  exact mul_pos h2 (by nlinarith)

theorem cw_intensity (Y E : ℂ) (θ : ℝ)
    (h : Y - (1 + I * θ) * E + I * E * (normSq E : ℂ) = 0) :
    normSq Y = normSq E * (1 + (θ - normSq E) ^ 2) := by
  have hY : Y = (1 + I * ((θ - normSq E : ℝ) : ℂ)) * E := by
    push_cast; linear_combination h
  have hn : normSq (1 + I * ((θ - normSq E : ℝ) : ℂ)) = 1 + (θ - normSq E) ^ 2 := by
    rw [normSq_apply]
    simp only [add_re, add_im, one_re, one_im, mul_re, mul_im, I_re, I_im, ofReal_re,
      ofReal_im]
    ring
  rw [hY, normSq_mul, hn]; ring

end External.Adoption.LightBulletAberration
