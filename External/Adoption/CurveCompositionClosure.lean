import Mathlib

/-! # H. Wang, R. Adhikari, M. E. Cates, "Coupling between Phase Separation and Geometry on a
Closed Elastic Curve: Free Energy Minimization and Dynamics", arXiv 2602.22977 v1
(26 Feb 2026), v2 (18 Jun 2026); J. Chem. Phys. 164, 234902, doi 10.1063/5.0331589

Identity: permanent identifier `10.1063/5.0331589` (preprint `10.48550/arXiv.2602.22977`;
matched by title, authors and Crossref); inventory internal id 41; displayed physics ledger
rank 37 (requested case #37 of the original fifteen; anchor confirmed by the user). Inventory
related claim: WCT-CORE-001. No adoption conclusion is drawn in this module.

Source equations (v1 and v2 read in full): eq. (7) turning number `∮κ ds = 2πm`; eq. (29)
energy `½∫(κ − κ₀c)² h dσ + …`; eq. (35) Lagrangian with multiplier `λ` for the turning
constraint; eq. (36) `κ*(s) = κ̄ + κ₀(c(s) − c̄)`, `λ = κ̄ − κ₀c̄`, `κ̄ = 2πm/L`;
eq. (38) `E_sharp = (L/2)λ² + γN`; App. C, Prop. C.3 (two arcs: closure ⇔
`(1/κ₁ − 1/κ₂)(e^{iΔθ₁} − 1) = 0`) and Prop. C.4 (equal split, `N = 2M ≥ 4`: displacement
vectors form a regular `M`-gon, step `2πm/M`, hence sum to zero).

Results:
* `locked_profile_constraint`, `locked_profile_minimizes` (generic, discretized): the minimizer
  of `Σ wᵢ(xᵢ − pᵢ)²` subject to `Σ xᵢ = T` is `xᵢ = pᵢ + α/wᵢ`,
  `α = (T − Σpᵢ)/Σ(1/wᵢ)`. With `w ≡ 1`, `p = κ₀c`, `T = 2πm` this is eq. (36). With `w` the
  WCT weight, `p = σ`, `T = 2πn` it is WCT MASS-002 eqs. (3.2)–(3.3)
  (`∂_sφ = σ + α/w`, `α = (2πn − ∮σ)/∮ds/w`). Both are the same quadratic program with one
  linear constraint, a Lagrange-multiplier computation that predates both papers.
* `sharp_energy`: with `κ − κ₀c ≡ λ` the bending energy is `(L/2)λ²` (eq. (38)).
* `two_arc_closure`: the algebra of Prop. C.3 is correct.
* `polygon_closes`: Prop. C.4 holds when the step `z = e^{2πim/M} ≠ 1`.
* `polygon_fails_full_turn` (gap in Prop. C.4): when `M ∣ m` (e.g. `m = M = 2`, `N = 4`), the
  step is `e^{2πi} = 1`. The `M` displacement vectors are then equal and sum to `M v ≠ 0`, so the
  construction does not close. The proposition needs `M ∤ m`. It holds for the simple loops
  (`m = 1`) used in the paper's simulations.

Comparison with WCT CORE-001 / MASS-002: the shared structure is the multiplier formula above
together with the integer winding constraint. For a planar curve, `∮κ ds = 2πm` is Hopf's
Umlaufsatz (1935). The external paper's distinctive content (Cahn–Hilliard coupling, closure
frustration, multi-domain metastability) has no WCT counterpart in the dated corpus.
-/

namespace External.Adoption.CurveCompositionClosure

open BigOperators Finset

/-- The multiplier `α = (T − Σp)/Σ(1/w)`. -/
noncomputable def lockShift {n : ℕ} (w p : Fin n → ℝ) (T : ℝ) : ℝ :=
  (T - ∑ i, p i) / ∑ i, 1 / w i

/-- The locked profile `xᵢ = pᵢ + α/wᵢ`. -/
noncomputable def lockedProfile {n : ℕ} (w p : Fin n → ℝ) (T : ℝ) (i : Fin n) : ℝ :=
  p i + lockShift w p T / w i

theorem locked_profile_constraint {n : ℕ} (w p : Fin n → ℝ) (T : ℝ)
    (hS : ∑ i, 1 / w i ≠ 0) : ∑ i, lockedProfile w p T i = T := by
  unfold lockedProfile
  have h : ∑ i, (p i + lockShift w p T / w i)
      = ∑ i, p i + lockShift w p T * ∑ i, 1 / w i := by
    rw [sum_add_distrib, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  rw [h]
  unfold lockShift
  field_simp
  ring

theorem locked_profile_minimizes {n : ℕ} (w p : Fin n → ℝ) (T : ℝ)
    (hw : ∀ i, 0 < w i) (hS : ∑ i, 1 / w i ≠ 0) (y : Fin n → ℝ) (hy : ∑ i, y i = T) :
    ∑ i, w i * (lockedProfile w p T i - p i) ^ 2 ≤ ∑ i, w i * (y i - p i) ^ 2 := by
  set x := lockedProfile w p T with hx
  set α := lockShift w p T with hα
  have hpt : ∀ i, w i * (y i - p i) ^ 2
      = w i * (x i - p i) ^ 2 + w i * (y i - x i) ^ 2 + 2 * α * (y i - x i) := by
    intro i
    have hwi : w i ≠ 0 := (hw i).ne'
    simp only [hx, lockedProfile]
    field_simp
    ring
  have hsum : ∑ i, w i * (y i - p i) ^ 2
      = ∑ i, w i * (x i - p i) ^ 2 + ∑ i, w i * (y i - x i) ^ 2
        + 2 * α * (∑ i, y i - ∑ i, x i) := by
    rw [sum_congr rfl (fun i _ => hpt i), sum_add_distrib, sum_add_distrib, ← mul_sum,
      sum_sub_distrib]
  have hxT : ∑ i, x i = T := locked_profile_constraint w p T hS
  have hnn : 0 ≤ ∑ i, w i * (y i - x i) ^ 2 :=
    sum_nonneg (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
  rw [hsum, hy, hxT, sub_self, mul_zero, add_zero]
  linarith

/-- Eq. (38): if `κ − κ₀c ≡ λ` on a loop of length `L`, the bending energy is `(L/2)λ²`. -/
theorem sharp_energy (L lam : ℝ) : (1 / 2) * (lam ^ 2 * L) = L / 2 * lam ^ 2 := by ring

/-- Prop. C.3: with `e^{2πim} = 1`, two-arc closure is `(1/κ₁ − 1/κ₂)(e^{iΔθ₁} − 1) = 0`. -/
theorem two_arc_closure (k1 k2 : ℂ) (z : ℂ) (hk1 : k1 ≠ 0) (hk2 : k2 ≠ 0) :
    (z - 1) / (Complex.I * k1) + (1 - z) / (Complex.I * k2)
      = (1 / k1 - 1 / k2) * (z - 1) / Complex.I := by
  field_simp
  ring

/-- Prop. C.4 with step `z ≠ 1`, `z^M = 1`: the regular `M`-gon of displacements closes. -/
theorem polygon_closes (z v : ℂ) (M : ℕ) (hz : z ≠ 1) (hM : z ^ M = 1) :
    ∑ j ∈ range M, z ^ j * v = 0 := by
  rw [← sum_mul, geom_sum_eq hz M, hM, sub_self, zero_div, zero_mul]

/-- Gap in Prop. C.4: for `m = M` the step is `e^{2πi} = 1` and the `M ≥ 1` equal
displacements `v ≠ 0` do not close. -/
theorem polygon_fails_full_turn (v : ℂ) (M : ℕ) (hM : 1 ≤ M) (hv : v ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I * ((M : ℂ) / M)) = 1 ∧
    ∑ j ∈ range M, (1 : ℂ) ^ j * v ≠ 0 := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  constructor
  · rw [div_self hM0, mul_one]
    exact Complex.exp_two_pi_mul_I
  · simp only [one_pow, one_mul, sum_const, card_range, nsmul_eq_mul]
    exact mul_ne_zero hM0 hv

end External.Adoption.CurveCompositionClosure
