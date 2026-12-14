import Mathlib

/-! WCT-09: Nonlinear wave dynamics in photonic time crystals
Source: https://doi.org/10.48550/arXiv.2608.13743
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-09.md for the exact research obligation.
Fourth pass (source-verified, arXiv 2608.13743v1): the source's reduction chain eqs. (6)–(16) is in `NonlinearTimeCrystalsSource`; the averaged-tongue results here are reduced models.
-/

namespace External.Photonics.NonlinearTimeCrystals

noncomputable def cubicRestoring (a b x : ℝ) : ℝ := a*x + b*x^3

theorem odd_restoring (a b x : ℝ) : cubicRestoring a b (-x) = -cubicRestoring a b x := by
  unfold cubicRestoring
  ring

/-- Nonlinear Mathieu restoring coefficient, with modulation imposed externally.
Parameterization is a conventional reduced form, pending exact source normalization. -/
noncomputable def mathieuRestoring (a q b t x : ℝ) : ℝ :=
    (a-2*q*Real.cos (2*t))*x+b*x^3

theorem unmodulated_restoring (a b t x : ℝ) :
    mathieuRestoring a 0 b t x = cubicRestoring a b x := by
  simp [mathieuRestoring, cubicRestoring]

theorem mathieu_odd (a q b t x : ℝ) :
    mathieuRestoring a q b t (-x) = -mathieuRestoring a q b t x := by
  unfold mathieuRestoring
  ring

/-- First-tongue discriminant of the conventional Mathieu rotating-wave
reduction with the reported constraint q=a*δ/2. The source normalization
and its relation to the full Maxwell system still require review. -/
noncomputable def gainDiscriminant (δ a : ℝ) : ℝ :=
    (a*δ/2)^2-(a-1)^2

noncomputable def gainCenter (δ : ℝ) : ℝ := 4/(4-δ^2)

/-- Completing the square recovers the reported exact reduced-model center. -/
theorem gain_gap (δ a : ℝ) (hd : 4-δ^2 ≠ 0) :
    gainDiscriminant δ (gainCenter δ) - gainDiscriminant δ a =
      (1-δ^2/4)*(a-gainCenter δ)^2 := by
  unfold gainDiscriminant gainCenter
  field_simp [hd]
  <;> ring

theorem gain_center_max (δ a : ℝ) (h : δ^2 < 4) :
    gainDiscriminant δ a ≤ gainDiscriminant δ (gainCenter δ) := by
  have hd : 4-δ^2 ≠ 0 := by linarith only [h]
  have hg := gain_gap δ a hd
  have hp : 0 ≤ (1-δ^2/4)*(a-gainCenter δ)^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

theorem gain_center_unique (δ a : ℝ) (h : δ^2 < 4)
    (ha : a ≠ gainCenter δ) :
    gainDiscriminant δ a < gainDiscriminant δ (gainCenter δ) := by
  have hd : 4-δ^2 ≠ 0 := by linarith only [h]
  have hg := gain_gap δ a hd
  have hp : 0 < (1-δ^2/4)*(a-gainCenter δ)^2 :=
    mul_pos (by linarith) (sq_pos_of_ne_zero (sub_ne_zero.mpr ha))
  linarith


/-! ## First-tongue averaged dynamics

Averaging the Mathieu equation `x'' + (a - 2q cos 2t) x = 0` at the first
resonance with `x ≈ A cos t + B sin t`, `σ = a - 1`, gives the linear system
`A' = -p B`, `B' = r A` with `p = (σ+q)/2`, `r = (σ-q)/2`. (The averaging step
itself is a standard approximation and is not formalised.) For this system:

* `-p r = ((q² - σ²))/4`; with `σ = a-1`, `q = aδ/2` this is
  `gainDiscriminant δ a / 4` (`averaged_rate_eq_gain`).
* Inside the tongue (`-p r = κ² > 0`) there is an exact solution growing like
  `e^{κ t}` (`tongue_exponential_solution`).
* Outside (`p r > 0`) every solution conserves the definite form
  `r A² + p B²` and is therefore bounded (`outside_conserved`, `outside_bounded`).
-/

theorem averaged_rate_eq_gain (δ a : ℝ) :
    -(((a-1)+a*δ/2)/2 * (((a-1)-a*δ/2)/2)) = gainDiscriminant δ a / 4 := by
  unfold gainDiscriminant; ring

theorem tongue_exponential_solution (p r κ : ℝ) (hp : p ≠ 0) (hκ : κ^2 = -(p*r)) :
    let A : ℝ → ℝ := fun t => Real.exp (κ*t)
    let B : ℝ → ℝ := fun t => -(κ/p) * Real.exp (κ*t)
    ∀ t, HasDerivAt A (-p * B t) t ∧ HasDerivAt B (r * A t) t := by
  intro A B t
  have hexp : HasDerivAt (fun t => Real.exp (κ*t)) (Real.exp (κ*t) * κ) t := by
    have := ((hasDerivAt_id t).const_mul κ).exp
    simpa using this
  have hr' : r + κ^2/p = 0 := by
    rw [hκ, neg_div, mul_div_cancel_left₀ r hp]; ring
  constructor
  · convert hexp using 1
    simp only [B]; field_simp; ring
  · convert hexp.const_mul (-(κ/p)) using 1
    simp only [A]
    linear_combination (Real.exp (κ*t)) * hr'

theorem outside_conserved (p r : ℝ) (A B : ℝ → ℝ)
    (hA : ∀ t, HasDerivAt A (-p * B t) t) (hB : ∀ t, HasDerivAt B (r * A t) t) (t : ℝ) :
    r * A t ^ 2 + p * B t ^ 2 = r * A 0 ^ 2 + p * B 0 ^ 2 := by
  let E : ℝ → ℝ := fun s => r * A s ^ 2 + p * B s ^ 2
  have hE : ∀ s, HasDerivAt E 0 s := by
    intro s
    have h1 := ((hA s).pow 2).const_mul r
    have h2 := ((hB s).pow 2).const_mul p
    convert h1.add h2 using 1
    push_cast; ring
  have hc := is_const_of_deriv_eq_zero
    (fun s => (hE s).differentiableAt) (fun s => (hE s).deriv) t 0
  exact hc

theorem outside_bounded (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) (A B : ℝ → ℝ)
    (hA : ∀ t, HasDerivAt A (-p * B t) t) (hB : ∀ t, HasDerivAt B (r * A t) t) (t : ℝ) :
    A t ^ 2 ≤ (r * A 0 ^ 2 + p * B 0 ^ 2) / r := by
  rw [le_div_iff₀ hr]
  have := outside_conserved p r A B hA hB t
  nlinarith [sq_nonneg (B t)]

end External.Photonics.NonlinearTimeCrystals
