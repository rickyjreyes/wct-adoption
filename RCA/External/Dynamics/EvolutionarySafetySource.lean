import Mathlib
import RCA.External.Dynamics.EvolutionarySafety

/-! RCA-08 source layer: arXiv 2609.31186 v2, Section 4.1 eq. (3) and Section 4.3 eq. (5).

Checked against the full v2 text. The survey's mathematical content is definitional:
eq. (1)–(2) define the state and improvement round; eq. (3) the update-level risk change
`Δr★_{j,t} = r_j(S_{t+1}) - r_j(S_t)`; eq. (4) the causal estimand
`Γ_{t,h}[g] = E[g(Z^evo_{t+h}) - g(Z^freeze_{t+h})]`; eq. (5) the selection-induced shift
`Δ_sel,j(t) = Σ_k p_t(k) r★_{j,k} - Σ_k q_t(k) r★_{j,k}`.

Proved here:
* eq. (3) telescopes to the trajectory change (`eq3_telescope`);
* the worked example after eq. (5): proposals `0.10, 0.30` equally weighted, always selecting
  the latter, give `+0.10` (`eq5_example`);
* `Δ_sel` vanishes without selection and is invariant under a common shift of the risks
  (`dsel_self`, `dsel_shift`);
* Price-equation form: if selection reweights proposals by `w ≥ 0`, `p ∝ q w`, then
  `Δ_sel = Cov_q(w, r) / E_q[w]` (`dsel_price`), hence `Δ_sel ≥ 0` whenever the selection weight
  is comonotone with risk (`selection_shift_nonneg`). The source's sentence "a positive value
  indicates that selection favors candidates with higher measured risk" is thus a theorem
  for weight-proportional selection.

Not formalised: eq. (4) needs a probabilistic model of the two regimes, which the source
does not specify; identification is explicitly left to experimental design.
-/

namespace RCA.External.Dynamics.EvolutionarySafetySource

open Finset

/-- Eq. (3) summed along a trajectory. -/
theorem eq3_telescope (r : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ range T, (r (t+1) - r t) = r T - r 0 :=
  sum_range_sub r T

variable {ι : Type*} [Fintype ι]

/-- Eq. (5). -/
noncomputable def dsel (p q r : ι → ℝ) : ℝ := ∑ k, p k * r k - ∑ k, q k * r k

theorem dsel_self (q r : ι → ℝ) : dsel q q r = 0 := by
  unfold dsel; ring

theorem dsel_shift (p q r : ι → ℝ) (hp : ∑ k, p k = 1) (hq : ∑ k, q k = 1) (c : ℝ) :
    dsel p q (fun k => r k + c) = dsel p q r := by
  unfold dsel
  simp only [mul_add, sum_add_distrib, ← sum_mul, hp, hq]
  ring

/-- The worked example after eq. (5). -/
theorem eq5_example :
    dsel (ι := Fin 2) ![0, 1] ![1/2, 1/2] ![1/10, 3/10] = 1/10 := by
  norm_num [dsel, Fin.sum_univ_two]

/-- Weighted Chebyshev / covariance identity. -/
theorem two_cov (q w r : ι → ℝ) (hq : ∑ k, q k = 1) :
    ∑ k, ∑ l, q k * q l * ((w k - w l) * (r k - r l)) =
      2 * (∑ k, q k * w k * r k - (∑ k, q k * w k) * (∑ k, q k * r k)) := by
  have e : ∀ k l, q k * q l * ((w k - w l) * (r k - r l)) =
      (q k * w k * r k) * q l + q k * (q l * w l * r l) - (q k * w k) * (q l * r l) -
        (q k * r k) * (q l * w l) := by
    intro k l; ring
  simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hq, mul_one, one_mul]
  ring

/-- Price-equation form of eq. (5) for weight-proportional selection. -/
theorem dsel_price (q w r : ι → ℝ) (hZ : ∑ k, q k * w k ≠ 0) :
    dsel (fun k => q k * w k / ∑ j, q j * w j) q r =
      (∑ k, q k * w k * r k - (∑ k, q k * w k) * (∑ k, q k * r k)) / ∑ k, q k * w k := by
  simp only [dsel]
  set Z := ∑ j, q j * w j with hZdef
  rw [sub_div, mul_div_cancel_left₀ _ hZ, sum_div]
  congr 1
  exact sum_congr rfl fun k _ => by ring

theorem selection_shift_nonneg (q w r : ι → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq : ∑ k, q k = 1)
    (hZ : 0 < ∑ k, q k * w k) (hco : ∀ k l, 0 ≤ (w k - w l) * (r k - r l)) :
    0 ≤ dsel (fun k => q k * w k / ∑ j, q j * w j) q r := by
  rw [dsel_price q w r hZ.ne']
  refine div_nonneg ?_ hZ.le
  have h2 := two_cov q w r hq
  have hs : 0 ≤ ∑ k, ∑ l, q k * q l * ((w k - w l) * (r k - r l)) :=
    sum_nonneg fun k _ => sum_nonneg fun l _ =>
      mul_nonneg (mul_nonneg (hq0 k) (hq0 l)) (hco k l)
  linarith

/-- Anti-comonotone selection weights give a non-positive shift. -/
theorem selection_shift_nonpos (q w r : ι → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq : ∑ k, q k = 1)
    (hZ : 0 < ∑ k, q k * w k) (hanti : ∀ k l, (w k - w l) * (r k - r l) ≤ 0) :
    dsel (fun k => q k * w k / ∑ j, q j * w j) q r ≤ 0 := by
  rw [dsel_price q w r hZ.ne']
  refine div_nonpos_of_nonpos_of_nonneg ?_ hZ.le
  have h2 := two_cov q w r hq
  have hs : ∑ k, ∑ l, q k * q l * ((w k - w l) * (r k - r l)) ≤ 0 :=
    sum_nonpos fun k _ => sum_nonpos fun l _ =>
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hq0 k) (hq0 l)) (hanti k l)
  linarith

end RCA.External.Dynamics.EvolutionarySafetySource
