import Mathlib

/-! RCA-10: Conformity Generates Collective Misalignment in AI Agents Societies
Source: https://doi.org/10.48550/arXiv.2605.10721
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/RCA-10.md for the exact research obligation.
Fourth pass (source-verified, arXiv 2605.10721v1 Methods E, G): the spinodal line eq. (5) and tipping point eq. (6) are in `CollectiveConformitySource`.
-/

namespace RCA.External.Dynamics.CollectiveConformity

noncomputable def affineUpdate (a b x : ℝ) : ℝ := a*x+b

theorem difference_update (a b x y : ℝ) : affineUpdate a b x - affineUpdate a b y = a*(x-y) := by
  unfold affineUpdate
  ring

/-- Eq. (2), expressed in its equivalent logistic form using exp. -/
noncomputable def transitionProbability (β h m : ℝ) : ℝ :=
    Real.exp (2*β*(m+h))/(1+Real.exp (2*β*(m+h)))

theorem probability_strictly_between (β h m : ℝ) :
    0 < transitionProbability β h m ∧ transitionProbability β h m < 1 := by
  unfold transitionProbability
  have hp := Real.exp_pos (2*β*(m+h))
  have hd : 0 < 1 + Real.exp (2*β*(m+h)) := by linarith
  exact ⟨div_pos hp hd, (div_lt_iff₀ hd).2 (by linarith)⟩

theorem zero_majority_force (h m : ℝ) :
    transitionProbability 0 h m = 1/2 := by
  norm_num [transitionProbability]

/-- Expected opinion for a ±1 decision with the fitted transition probability. -/
noncomputable def meanFieldUpdate (β h m : ℝ) : ℝ := 2*transitionProbability β h m-1

theorem zero_force_mean (h m : ℝ) : meanFieldUpdate 0 h m = 0 := by
  rw [meanFieldUpdate, zero_majority_force]
  norm_num

/-- Algebraic part of section IV.5: at a fixed point, the spinodal
derivative condition becomes beta*(1-m^2)=1. Differentiation and
bifurcation sufficiency are separate obligations. -/
theorem spinodal_amplitude_squared (β m : ℝ) (hβ : β ≠ 0)
    (hcrit : β*(1-m^2)=1) : m^2 = 1-1/β := by
  field_simp [hβ]
  nlinarith only [hcrit]


/-! ## Mean-field fixed-point theory derived from eq. (2)

The expected opinion of a ±1 agent with transition probability (2) is
`2p-1`. Below this is shown to equal `tanh (β(m+h))`, and the Curie–Weiss
self-consistency `m = tanh (β m)` (no bias) is analysed completely:
a unique (paramagnetic) solution for `0 ≤ β ≤ 1`, and a symmetric pair of
nonzero consensus solutions for `β > 1`. The threshold `β = 1` is sharp.
All statements are about the deterministic mean-field map, not about the
finite-N stochastic dynamics or the experimental fits. -/

/-- Odd logistic function `(e^{2x}-1)/(e^{2x}+1)`. -/
noncomputable def oddLogistic (x : ℝ) : ℝ := (Real.exp (2*x) - 1)/(Real.exp (2*x) + 1)

theorem meanField_eq_oddLogistic (β h m : ℝ) :
    meanFieldUpdate β h m = oddLogistic (β*(m+h)) := by
  unfold meanFieldUpdate transitionProbability oddLogistic
  have hp : 0 < Real.exp (2*β*(m+h)) := Real.exp_pos _
  have e : 2*(β*(m+h)) = 2*β*(m+h) := by ring
  rw [e]
  field_simp
  ring

theorem oddLogistic_eq_tanh (x : ℝ) : oddLogistic x = Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  unfold oddLogistic
  have h2 : Real.exp (2*x) = Real.exp x * Real.exp x := by
    rw [← Real.exp_add]; ring_nf
  have hn : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  have hp : 0 < Real.exp x := Real.exp_pos x
  rw [h2, hn]
  field_simp

/-- The mean-field map is exactly the Curie–Weiss map `tanh (β (m + h))`. -/
theorem meanField_eq_tanh (β h m : ℝ) :
    meanFieldUpdate β h m = Real.tanh (β*(m+h)) := by
  rw [meanField_eq_oddLogistic, oddLogistic_eq_tanh]

theorem oddLogistic_neg (x : ℝ) : oddLogistic (-x) = -oddLogistic x := by
  rw [oddLogistic_eq_tanh, oddLogistic_eq_tanh, Real.tanh_neg]

theorem oddLogistic_zero : oddLogistic 0 = 0 := by simp [oddLogistic]

theorem oddLogistic_lt_one (x : ℝ) : oddLogistic x < 1 := by
  unfold oddLogistic
  have hp := Real.exp_pos (2*x)
  rw [div_lt_one (by linarith)]
  linarith

theorem oddLogistic_pos {x : ℝ} (hx : 0 < x) : 0 < oddLogistic x := by
  unfold oddLogistic
  have h1 : 1 < Real.exp (2*x) := Real.one_lt_exp_iff.mpr (by linarith)
  exact div_pos (by linarith) (by linarith)

theorem continuous_oddLogistic : Continuous oddLogistic := by
  unfold oddLogistic
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro x; have := Real.exp_pos (2*x); linarith

/-- Key analytic inequality `tanh x < x` for `x > 0`, proved from the
power series of `log (1+x) - log (1-x)`. -/
theorem oddLogistic_lt_self {x : ℝ} (hx : 0 < x) : oddLogistic x < x := by
  rcases le_or_lt 1 x with h1 | h1
  · exact lt_of_lt_of_le (oddLogistic_lt_one x) h1
  · have habs : |x| < 1 := by rw [abs_lt]; constructor <;> linarith
    have hs := Real.hasSum_log_sub_log_of_abs_lt_one habs
    have hle := sum_le_hasSum (Finset.range 2)
      (fun k _ => by positivity) hs
    simp [Finset.sum_range_succ] at hle
    have hx3 : 0 < x^3 := by positivity
    have hlog : 2*x < Real.log (1+x) - Real.log (1-x) := by nlinarith
    have h1x : 0 < 1 - x := by linarith
    have hexp : Real.exp (2*x) < (1+x)/(1-x) := by
      rw [← Real.log_div (by linarith) (by linarith)] at hlog
      calc Real.exp (2*x) < Real.exp (Real.log ((1+x)/(1-x))) := Real.exp_lt_exp.mpr hlog
        _ = (1+x)/(1-x) := Real.exp_log (div_pos (by linarith) h1x)
    rw [lt_div_iff₀ h1x] at hexp
    unfold oddLogistic
    have hp := Real.exp_pos (2*x)
    rw [div_lt_iff₀ (by linarith)]
    nlinarith

/-- Lower bound `tanh (β m) > m` on `0 < m < 1 - 1/β`, from `e^y ≥ 1 + y`. -/
theorem lt_oddLogistic_of_small {β m : ℝ} (hβ : 1 < β) (hm : 0 < m)
    (hsmall : m < 1 - 1/β) : m < oddLogistic (β*m) := by
  have hβ0 : 0 < β := by linarith
  have hm1 : m < 1 := by
    have : 0 < 1/β := by positivity
    linarith
  have hkey : 1 < β*(1-m) := by
    have h := hsmall
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt'] at h
    rw [div_lt_iff₀ hβ0] at h
    linarith
  have he := Real.add_one_le_exp (2*(β*m))
  unfold oddLogistic
  have hp := Real.exp_pos (2*(β*m))
  rw [lt_div_iff₀ (by linarith)]
  nlinarith

/-- Paramagnetic phase: for `0 ≤ β ≤ 1` the only unbiased fixed point is 0. -/
theorem paramagnetic_unique {β m : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hfix : oddLogistic (β*m) = m) : m = 0 := by
  have pos_case : ∀ y : ℝ, 0 < y → oddLogistic (β*y) ≠ y := by
    intro y hy
    rcases eq_or_lt_of_le hβ0 with hb | hb
    · rw [← hb, zero_mul, oddLogistic_zero]; exact ne_of_lt hy
    · have hby : 0 < β*y := mul_pos hb hy
      have : β*y ≤ y := by nlinarith
      exact ne_of_lt (lt_of_lt_of_le (oddLogistic_lt_self hby) this)
  rcases lt_trichotomy m 0 with hm | hm | hm
  · exfalso
    apply pos_case (-m) (by linarith)
    rw [mul_neg, oddLogistic_neg, hfix]
  · exact hm
  · exact absurd hfix (pos_case m hm)

/-- Ordered (consensus) phase: for `β > 1` there is a fixed point in `(0,1)`. -/
theorem ferromagnetic_fixed_point {β : ℝ} (hβ : 1 < β) :
    ∃ m : ℝ, 0 < m ∧ m < 1 ∧ oddLogistic (β*m) = m := by
  have hβ0 : 0 < β := by linarith
  set m0 := (1 - 1/β)/2 with hm0
  have hinv : 1/β < 1 := by rw [div_lt_one hβ0]; exact hβ
  have hm0pos : 0 < m0 := by rw [hm0]; linarith
  have hm0small : m0 < 1 - 1/β := by rw [hm0]; linarith
  have hm0le : m0 ≤ 1 := by
    have : 0 < 1/β := by positivity
    rw [hm0]; linarith
  let g : ℝ → ℝ := fun m => oddLogistic (β*m) - m
  have hg : ContinuousOn g (Set.Icc m0 1) :=
    ((continuous_oddLogistic.comp (continuous_const.mul continuous_id)).sub
      continuous_id).continuousOn
  have hga : 0 < g m0 := by
    have := lt_oddLogistic_of_small hβ hm0pos hm0small
    simp only [g]; linarith
  have hgb : g 1 < 0 := by
    have := oddLogistic_lt_one (β*1)
    simp only [g]; linarith
  obtain ⟨c, ⟨hc0, hc1⟩, hgc⟩ :=
    intermediate_value_Icc' hm0le hg ⟨hgb.le, hga.le⟩
  have hc1' : c < 1 := by
    rcases eq_or_lt_of_le hc1 with h | h
    · rw [h] at hgc; linarith
    · exact h
  refine ⟨c, lt_of_lt_of_le hm0pos hc0, hc1', ?_⟩
  simp only [g] at hgc; linarith

/-- Bistability for `β > 1`: three distinct fixed points `-m*, 0, m*`. -/
theorem ferromagnetic_bistability {β : ℝ} (hβ : 1 < β) :
    ∃ m : ℝ, 0 < m ∧ oddLogistic (β*m) = m ∧ oddLogistic (β*(-m)) = -m ∧
      oddLogistic (β*0) = 0 := by
  obtain ⟨m, hm, _, hfix⟩ := ferromagnetic_fixed_point hβ
  refine ⟨m, hm, hfix, ?_, by simp [oddLogistic_zero]⟩
  rw [mul_neg, oddLogistic_neg, hfix]

/-- Sharp threshold: for `β ≥ 0`, uniqueness of the unbiased mean-field
fixed point holds if and only if `β ≤ 1`. -/
theorem unique_fixed_point_iff {β : ℝ} (hβ0 : 0 ≤ β) :
    (∀ m : ℝ, oddLogistic (β*m) = m → m = 0) ↔ β ≤ 1 := by
  constructor
  · intro h
    by_contra hb
    obtain ⟨m, hm, _, hfix⟩ := ferromagnetic_fixed_point (lt_of_not_le hb)
    exact absurd (h m hfix) (ne_of_gt hm)
  · intro hb m hm
    exact paramagnetic_unique hβ0 hb hm

/-- With any bias `h` and any `β`, the biased mean-field map has a fixed
point in `(-1,1)`; existence does not need `β > 1`. -/
theorem biased_fixed_point_exists (β h : ℝ) :
    ∃ m : ℝ, -1 < m ∧ m < 1 ∧ oddLogistic (β*(m+h)) = m := by
  let g : ℝ → ℝ := fun m => oddLogistic (β*(m+h)) - m
  have hg : ContinuousOn g (Set.Icc (-1) 1) := by
    apply Continuous.continuousOn
    exact (continuous_oddLogistic.comp
      (continuous_const.mul (continuous_id.add continuous_const))).sub continuous_id
  have hlow : ∀ x, -1 < oddLogistic x := by
    intro x
    have := oddLogistic_lt_one (-x)
    rw [oddLogistic_neg] at this
    linarith
  have hga : 0 < g (-1) := by simp only [g]; linarith [hlow (β*(-1+h))]
  have hgb : g 1 < 0 := by simp only [g]; linarith [oddLogistic_lt_one (β*(1+h))]
  obtain ⟨c, ⟨hc0, hc1⟩, hgc⟩ :=
    intermediate_value_Icc' (by norm_num : (-1:ℝ) ≤ 1) hg ⟨hgb.le, hga.le⟩
  simp only [g] at hgc
  refine ⟨c, ?_, ?_, by linarith⟩
  · rcases eq_or_lt_of_le hc0 with h' | h'
    · rw [← h'] at hgc; linarith [hlow (β*(-1+h))]
    · exact h'
  · rcases eq_or_lt_of_le hc1 with h' | h'
    · rw [h'] at hgc; linarith [oddLogistic_lt_one (β*(1+h))]
    · exact h'

end RCA.External.Dynamics.CollectiveConformity
