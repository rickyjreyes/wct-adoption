import Mathlib
import RCA.External.Oversight.RewardHacking

/-! RCA-04 source layer: arXiv 2609.28614 v1, Appendix E ("Formal version of the
organizing model"): Definitions 1–2, Assumptions 1–3, eq. (1), Propositions 1–4.

Checked against the full v1 text. The agent maximises `U(r) = r - λ φ(r)` over the
frontier, `φ` strictly increasing, convex and differentiable (Assumption 2).

* Proposition 1 holds, in a stronger form than stated: for *any* selection of maximisers
  and *any* strictly increasing `φ` (no convexity or differentiability), `λ₁ < λ₂` gives
  `r₂ ≤ r₁` (`prop1_monotone`); if both maximisers are interior and `φ` is differentiable
  there, the inequality is strict (`prop1_strict`). The source's proof, "φ′ is increasing,
  hence invertible; r* = (φ′)⁻¹(1/λ)", is not valid under Assumption 2: convexity gives
  only a non-decreasing `φ′`, and for the linear frontier `φ(r) = r` the maximiser is not
  unique (`linear_frontier_all_optimal`).
* Proposition 2 (`prop2_evasion`) and Proposition 3 (`prop3_propensity`) hold as stated.
* Proposition 4 is false under Assumptions 1–3 as stated: with `φ̂_t = φ̂_{t+1} = id`,
  `λ = 1`, the interior solutions `r_t = 1/4`, `r_{t+1} = 1/2` satisfy eq. (1) and
  Assumption 3, and `r_{t+1} > r_t` (`prop4_counterexample`). It holds when the updated
  estimate has strictly increasing marginal detectability, i.e. is strictly convex
  (`prop4_strict`).
-/

namespace RCA.External.Oversight.RewardHackingSource

open Set Filter Topology

/-- Assumption 1 on the frontier: `U(r) = r - λ φ(r)`. -/
def U (lam : ℝ) (φ : ℝ → ℝ) (r : ℝ) : ℝ := r - lam * φ r

/-- Proposition 1, monotone part, for any maximisers and any strictly increasing frontier. -/
theorem prop1_monotone (φ : ℝ → ℝ) (S : Set ℝ) (hφ : StrictMono φ) {l1 l2 r1 r2 : ℝ}
    (h12 : l1 < l2) (hr1 : r1 ∈ S) (hr2 : r2 ∈ S)
    (max1 : ∀ r ∈ S, U l1 φ r ≤ U l1 φ r1) (max2 : ∀ r ∈ S, U l2 φ r ≤ U l2 φ r2) :
    r2 ≤ r1 := by
  have a := max1 r2 hr2
  have b := max2 r1 hr1
  unfold U at a b
  have hφle : φ r2 ≤ φ r1 := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_pos (sub_pos.2 h12) (sub_pos.2 hc)]
  exact hφ.le_iff_le.mp hφle

/-- First-order condition, eq. (1): an interior maximiser satisfies `λ φ′(r) = 1`. -/
theorem foc (φ : ℝ → ℝ) {lam rbar r d : ℝ} (hr : r ∈ Ioo 0 rbar) (hd : HasDerivAt φ d r)
    (hmax : ∀ x ∈ Icc 0 rbar, U lam φ x ≤ U lam φ r) : lam * d = 1 := by
  have hloc : IsLocalMax (U lam φ) r :=
    (isMaxOn_iff.mpr hmax).isLocalMax (Icc_mem_nhds hr.1 hr.2)
  have hU : HasDerivAt (U lam φ) (1 - lam * d) r := (hasDerivAt_id' r).sub (hd.const_mul lam)
  have := hloc.hasDerivAt_eq_zero hU
  linarith

/-- Proposition 1, strict part: interior maximisers at `λ₁ < λ₂` satisfy `r₂ < r₁`. -/
theorem prop1_strict (φ : ℝ → ℝ) (hφ : StrictMono φ) {rbar l1 l2 r1 r2 d1 d2 : ℝ}
    (h12 : l1 < l2) (hr1 : r1 ∈ Ioo 0 rbar) (hr2 : r2 ∈ Ioo 0 rbar)
    (hd1 : HasDerivAt φ d1 r1) (hd2 : HasDerivAt φ d2 r2)
    (max1 : ∀ r ∈ Icc 0 rbar, U l1 φ r ≤ U l1 φ r1)
    (max2 : ∀ r ∈ Icc 0 rbar, U l2 φ r ≤ U l2 φ r2) :
    r2 < r1 := by
  have hle := prop1_monotone φ (Icc 0 rbar) hφ h12 (Ioo_subset_Icc_self hr1)
    (Ioo_subset_Icc_self hr2) max1 max2
  rcases hle.lt_or_eq with h | h
  · exact h
  · exfalso
    subst h
    have e1 := foc φ hr1 hd1 max1
    have e2 := foc φ hr2 hd2 max2
    have hdd : d1 = d2 := hd1.unique hd2
    subst hdd
    have hd0 : d1 ≠ 0 := by rintro rfl; simp at e1
    have : l1 = l2 := mul_right_cancel₀ hd0 (e1.trans e2.symm)
    linarith

/-- Proposition 1's proof assumes a unique maximiser. For the linear frontier every reward
is optimal at `λ = 1`, although Assumption 2 holds. -/
theorem linear_frontier_all_optimal (r x : ℝ) : U 1 id x ≤ U 1 id r := by
  simp [U]

/-- Proposition 2: evasion `1 - φ(r)` is strictly decreasing in `r`. -/
theorem prop2_evasion (φ : ℝ → ℝ) (hφ : StrictMono φ) : StrictAnti (fun r => 1 - φ r) :=
  fun a b h => by have := hφ h; dsimp only; linarith

/-- Proposition 3: a pointwise lower frontier makes cheating at least as likely. -/
theorem prop3_propensity (φ1 φ2 : ℝ → ℝ) (S : Set ℝ) {lam Rh : ℝ} (hlam : 0 ≤ lam)
    (hle : ∀ r, φ1 r ≤ φ2 r) (hcheat2 : ∃ r ∈ S, Rh < U lam φ2 r) :
    ∃ r ∈ S, Rh < U lam φ1 r := by
  obtain ⟨r, hr, h⟩ := hcheat2
  refine ⟨r, hr, ?_⟩
  unfold U at h ⊢
  nlinarith [mul_le_mul_of_nonneg_left (hle r) hlam]

/-- Proposition 4 under strictly increasing marginal detectability of the updated estimate.
No sign condition on `λ` is needed: eq. (1) already forces `λ ≠ 0`. -/
theorem prop4_strict (d0 d1 : ℝ → ℝ) (hd1 : StrictMono d1) (hA3 : ∀ r, d0 r ≤ d1 r)
    {lam r0 r1 : ℝ} (h0 : lam * d0 r0 = 1) (h1 : lam * d1 r1 = 1) : r1 ≤ r0 := by
  by_contra hc
  push_neg at hc
  have hlt : d0 r0 < d1 r1 := lt_of_le_of_lt (hA3 r0) (hd1 hc)
  have hz : lam * (d1 r1 - d0 r0) = 0 := by linear_combination h1 - h0
  rcases mul_eq_zero.mp hz with hl | hl
  · rw [hl, zero_mul] at h0; exact zero_ne_one h0
  · linarith

/-- Proposition 4 fails under Assumptions 1–3: linear estimates `φ̂_t = φ̂_{t+1} = id`
(convex, strictly increasing, differentiable, Assumption 3 with equality), `λ = 1`.
Both `1/4` and `1/2` are interior maximisers on `[0,1]` satisfying eq. (1), and the
later choice is larger. -/
theorem prop4_counterexample :
    let φ : ℝ → ℝ := id
    StrictMono φ ∧ ConvexOn ℝ univ φ ∧ (∀ r, HasDerivAt φ 1 r) ∧
      (1/4 : ℝ) ∈ Ioo 0 1 ∧ (1/2 : ℝ) ∈ Ioo 0 1 ∧
      (∀ x ∈ Icc (0:ℝ) 1, U 1 φ x ≤ U 1 φ (1/4)) ∧
      (∀ x ∈ Icc (0:ℝ) 1, U 1 φ x ≤ U 1 φ (1/2)) ∧
      (1:ℝ) * 1 = 1 ∧ (1/4 : ℝ) < 1/2 := by
  intro φ
  refine ⟨strictMono_id, convexOn_id convex_univ, fun r => hasDerivAt_id r,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    fun x _ => linear_frontier_all_optimal _ x, fun x _ => linear_frontier_all_optimal _ x,
    by norm_num, by norm_num⟩

end RCA.External.Oversight.RewardHackingSource
