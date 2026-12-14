import Mathlib

/-! WCT-08 source layer: T. Bergmann, B. Schwager, J. Berakdar, "Curvature-induced
bound states in quantum wires", arXiv:2604.01856v1 (PDF sha256 prefix dead9fe3;
equations read from the rendered pages). Published as doi:10.1103/rt1z-yf5j
(the published version could not be retrieved and is not compared).

Units ħ²/(2m) = 1 throughout, so the geometric potential of eq. (15) is v = −κ²/4
and the constant ħ²K²/(8m) of eqs. (26), (28) is c = K²/4.

Source objects formalised here:
* eq. (15): V_geo = −ħ²κ²/(8m) is (ħ²/2m)·(−κ²/4) (`eq15_units`);
* eq. (25): K = (1−α)(π−θ)/(|a|^{1−α}+|b|^{1−α}) is exactly the total-turning
  condition ∫_J K|s|^{−α} ds = π − θ (`eq25_iff_total_turning`);
* eq. (28): the printed U_ε is discontinuous at s = 0 for ε ≠ 1
  (`printed_Ueps_not_continuous`), so it is not the classical antiderivative that
  Definition A.3 requires;
* Definition A.3(ii) for the example α = 1/2: every classical antiderivative
  u_ε of v_ε = −c/(|s|+ε) has odd part −2c(log(s+ε) − log ε)
  (`antiderivative_odd_part`). Its difference from the odd part of
  U_geo = −c·sgn(s)·log|s| + C (eq. 26) diverges to −∞ at every s > 0 as ε → 0
  (`odd_part_gap_diverges`).

Consequence (standard measure theory, not formalised here): L²(J) convergence
u_ε → U_geo would give a.e. convergence along a subsequence at both s and −s, which
contradicts the pointwise divergence. So the family (27)/(28) with α = 1/2 does not
satisfy Definition A.3(ii), contrary to the text's "It is easily verified that this
is an admissible regularization". The finite-part limit operator may still exist,
but the paper's numerics, which use eq. (15) with κ_ε, do not approximate it in
the sense of its Theorem A.2. -/

namespace External.Curvature.QuantumWiresSource

open Real intervalIntegral

theorem eq15_units (ħ m κ : ℝ) :
    ħ^2/(2*m) * (-(κ^2)/4) = -(ħ^2*κ^2)/(8*m) := by
  ring

/-- ∫₀^c s^{−α} ds = c^{1−α}/(1−α) for 0 < α < 1, c ≥ 0. -/
theorem right_piece (K α c : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 ≤ c) :
    ∫ s in (0:ℝ)..c, K * |s|^(-α) = K * c^(1-α)/(1-α) := by
  have hcongr : Set.EqOn (fun s : ℝ => K * |s|^(-α)) (fun s => K * s^(-α)) (Set.uIcc 0 c) := by
    intro s hs
    rw [Set.uIcc_of_le hc] at hs
    simp only [abs_of_nonneg hs.1]
  rw [integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith))]
  have h1 : -α + 1 = 1 - α := by ring
  rw [h1, Real.zero_rpow (ne_of_gt (by linarith))]
  ring

/-- Total turning of the curve κ(s) = K|s|^{−α} over J = (a, b), with arc length
measured from the singular point in both directions (eq. 24 convention). -/
noncomputable def totalTurning (K α a b : ℝ) : ℝ :=
  (∫ s in a..0, K * |s|^(-α)) + ∫ s in (0:ℝ)..b, K * |s|^(-α)

theorem totalTurning_eq (K α a b : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (ha : a ≤ 0) (hb : 0 ≤ b) :
    totalTurning K α a b = K * (|a|^(1-α) + |b|^(1-α)) / (1 - α) := by
  unfold totalTurning
  have hleft : ∫ s in a..0, K * |s|^(-α) = ∫ s in (0:ℝ)..(-a), K * |s|^(-α) := by
    have := intervalIntegral.integral_comp_neg (a := a) (b := 0) (fun s : ℝ => K * |s|^(-α))
    simp only [abs_neg, neg_zero] at this
    exact this
  rw [hleft, right_piece K α (-a) hα0 hα1 (by linarith), right_piece K α b hα0 hα1 hb,
    abs_of_nonpos ha, abs_of_nonneg hb]
  ring

/-- Eq. (25) is equivalent to the total-turning condition ∫ κ = π − θ. -/
theorem eq25_iff_total_turning (K α a b θ : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (ha : a < 0) (hb : 0 < b) :
    K = (1 - α)*(Real.pi - θ)/(|a|^(1-α) + |b|^(1-α)) ↔ totalTurning K α a b = Real.pi - θ := by
  rw [totalTurning_eq K α a b hα0 hα1 ha.le hb.le]
  have hpa : 0 < |a|^(1-α) := Real.rpow_pos_of_pos (abs_pos.mpr ha.ne) _
  have hpb : 0 < |b|^(1-α) := Real.rpow_pos_of_pos (abs_pos.mpr hb.ne') _
  have hS : 0 < |a|^(1-α) + |b|^(1-α) := by linarith
  have h1 : (0:ℝ) < 1 - α := by linarith
  rw [eq_div_iff hS.ne', div_eq_iff h1.ne']
  constructor <;> intro h <;> linarith

/-- Printed eq. (28) primitive (units ħ²/2m = 1, c = K²/4). -/
noncomputable def printedU (c ε C s : ℝ) : ℝ := -c * Real.sign s * Real.log (|s| + ε) + C

theorem printedU_odd_part (c ε C s : ℝ) (hs : 0 < s) :
    printedU c ε C s - printedU c ε C (-s) = -2*c*Real.log (s + ε) := by
  unfold printedU
  rw [Real.sign_of_pos hs, Real.sign_of_neg (by linarith), abs_neg, abs_of_pos hs]
  ring

/-- The printed U_ε of eq. (28) has a jump −2c·log ε at s = 0, so it is not
continuous (hence not a classical antiderivative) unless c = 0 or ε = 1. -/
theorem printed_Ueps_not_continuous (c ε C : ℝ) (hc : c ≠ 0) (hε : 0 < ε) (hε1 : ε ≠ 1) :
    ¬ ContinuousAt (printedU c ε C) 0 := by
  intro hcont
  have hlogε : Real.log ε ≠ 0 := by
    intro h
    rcases Real.log_eq_zero.mp h with h' | h' | h'
    · linarith
    · exact hε1 h'
    · linarith
  -- s ↦ U(s) − U(−s) is continuous at 0 with value 0
  have hodd : ContinuousAt (fun s => printedU c ε C s - printedU c ε C (-s)) 0 := by
    apply hcont.sub
    have : ContinuousAt (fun s : ℝ => -s) 0 := continuous_neg.continuousAt
    have h0 : ContinuousAt (printedU c ε C) (-(0:ℝ)) := by simpa using hcont
    exact h0.comp this
  have t1 : Filter.Tendsto (fun s => printedU c ε C s - printedU c ε C (-s))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have := hodd.tendsto.mono_left nhdsWithin_le_nhds
    simpa using this
  have t2 : Filter.Tendsto (fun s => printedU c ε C s - printedU c ε C (-s))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-2*c*Real.log (0 + ε))) := by
    have hc2 : ContinuousAt (fun s : ℝ => -2*c*Real.log (s + ε)) 0 := by
      apply ContinuousAt.mul continuousAt_const
      apply ContinuousAt.log (by fun_prop)
      simp; exact hε.ne'
    have := hc2.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    apply this.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (printedU_odd_part c ε C s hs).symm
  have := tendsto_nhds_unique t1 t2
  rw [zero_add] at this
  have : c * Real.log ε = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact hc h
  · exact hlogε h

/-- Definition A.3: any classical antiderivative of v_ε = −c/(|s|+ε) on ℝ has odd
part −2c(log(s+ε) − log ε). -/
theorem antiderivative_odd_part (c ε : ℝ) (hε : 0 < ε) (F : ℝ → ℝ)
    (hF : ∀ t, HasDerivAt F (-c/(|t| + ε)) t) (s : ℝ) (hs : 0 ≤ s) :
    F s - F (-s) = -2*c*(Real.log (s + ε) - Real.log ε) := by
  have hpos : ∀ t : ℝ, |t| + ε ≠ 0 := fun t => by positivity
  have hcont : Continuous (fun t : ℝ => -c/(|t| + ε)) :=
    continuous_const.div (continuous_abs.add continuous_const) hpos
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => -c/(|t| + ε)) MeasureTheory.volume a b :=
    fun a b => hcont.intervalIntegrable a b
  have h1 : ∫ t in (-s)..s, -c/(|t| + ε) = F s - F (-s) :=
    integral_eq_sub_of_hasDerivAt (f' := fun t => -c/(|t| + ε)) (fun t _ => hF t) (hint _ _)
  have hsplit := integral_add_adjacent_intervals (hint (-s) 0) (hint 0 s)
  have hleft : ∫ t in (-s)..0, -c/(|t| + ε) = ∫ t in (0:ℝ)..s, -c/(|t| + ε) := by
    have := intervalIntegral.integral_comp_neg (a := -s) (b := 0) (fun t : ℝ => -c/(|t| + ε))
    simp only [abs_neg, neg_zero, neg_neg] at this
    exact this
  have hright : ∫ t in (0:ℝ)..s, -c/(|t| + ε) = -c*(Real.log (s + ε) - Real.log ε) := by
    have hcongr : Set.EqOn (fun t : ℝ => -c/(|t| + ε)) (fun t => -c * (t + ε)⁻¹) (Set.uIcc 0 s) := by
      intro t ht
      rw [Set.uIcc_of_le hs] at ht
      simp only [abs_of_nonneg ht.1, div_eq_mul_inv]
    have hshift := intervalIntegral.integral_comp_add_right (a := 0) (b := s) (fun t : ℝ => t⁻¹) ε
    simp only [zero_add] at hshift
    rw [integral_congr hcongr, intervalIntegral.integral_const_mul, hshift,
      integral_inv_of_pos hε (by linarith), Real.log_div (ne_of_gt (by linarith)) hε.ne']
  rw [← h1, ← hsplit, hleft, hright]
  ring

/-- Odd part of U_geo (eq. 26) at s > 0: −2c·log s. -/
noncomputable def Ugeo (c C s : ℝ) : ℝ := -c * Real.sign s * Real.log |s| + C

theorem Ugeo_odd_part (c C s : ℝ) (hs : 0 < s) :
    Ugeo c C s - Ugeo c C (-s) = -2*c*Real.log s := by
  unfold Ugeo
  rw [Real.sign_of_pos hs, Real.sign_of_neg (by linarith), abs_neg, abs_of_pos hs]
  ring

/-- For every family of classical antiderivatives F_ε of v_ε, the difference of odd
parts (F_ε − U_geo)(s) − (F_ε − U_geo)(−s) diverges to −∞ as ε → 0⁺, at every s > 0
and for every c > 0. -/
theorem odd_part_gap_diverges (c C s : ℝ) (hc : 0 < c) (hs : 0 < s)
    (F : ℝ → ℝ → ℝ) (hF : ∀ ε > 0, ∀ t, HasDerivAt (F ε) (-c/(|t| + ε)) t) :
    Filter.Tendsto (fun ε => (F ε s - Ugeo c C s) - (F ε (-s) - Ugeo c C (-s)))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
  have heq : ∀ ε > 0, (F ε s - Ugeo c C s) - (F ε (-s) - Ugeo c C (-s))
      = -2*c*Real.log (s + ε) + 2*c*Real.log s + 2*c*Real.log ε := by
    intro ε hε
    have h1 := antiderivative_odd_part c ε hε (F ε) (hF ε hε) s hs.le
    have h2 := Ugeo_odd_part c C s hs
    linear_combination h1 - h2
  have hlog : Filter.Tendsto Real.log (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
    Real.tendsto_log_nhdsWithin_zero_right
  have hA : Filter.Tendsto (fun ε => 2*c*Real.log ε) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
    hlog.const_mul_atBot (by linarith)
  have hB : Filter.Tendsto (fun ε => -2*c*Real.log (s + ε) + 2*c*Real.log s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-2*c*Real.log (s + 0) + 2*c*Real.log s)) := by
    have : ContinuousAt (fun ε : ℝ => -2*c*Real.log (s + ε) + 2*c*Real.log s) 0 := by
      apply ContinuousAt.add _ continuousAt_const
      apply ContinuousAt.mul continuousAt_const
      apply ContinuousAt.log (by fun_prop)
      simp; exact hs.ne'
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  have hsum := hB.add_atBot hA
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (heq ε hε).symm

end External.Curvature.QuantumWiresSource
