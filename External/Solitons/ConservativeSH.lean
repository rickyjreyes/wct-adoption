import Mathlib

/-! # Kusdiantara, Susanto, arXiv 2504.19947 (v1 2025-04, v2 2025-07-18),
"Nonlinear states of the conservative complex Swift–Hohenberg equation"

Source objects, written from the paper:
* eq. (2): `iψ_t = −(1 + ∂ₓₓ)²ψ + b₃|ψ|²ψ − |ψ|⁴ψ`, pointwise with `(1+∂ₓₓ)²ψ = ψ + 2ψₓₓ + ψₓₓₓₓ`;
* eq. (5): standing waves `ψ = e^{−iωt}u`, `−ωu − (1+∂ₓₓ)²u + b₃u³ − u⁵ = 0`;
* eq. (8): uniform states `u₀ = 0`, `u±² = (b₃ ± √(b₃² − 4(ω+1)))/2`;
* eqs. (9)–(10): `λ(k) = ±√(−L₁L₂)`, `L₁ = −ω − (1−k²)² + b₃u² − u⁴`,
  `L₂ = −ω − (1−k²)² + 3b₃u² − 5u⁴`.

Proved here: eq. (8) in both directions; the paper's statement "u₀ is always stable"
(`trivial_stable`); and "u± are modulationally unstable" (`uniform_modulational_instability`),
with an explicit unstable wavenumber, under the nondegeneracy `b₃² ≠ 4(ω+1)` that the paper
leaves implicit (at `b₃² = 4(ω+1)` the shift `c` below vanishes; `degenerate_shift_zero`). -/

namespace External.Solitons.ConservativeSH

/-- Eq. (2), pointwise right-hand side of `iψ_t`. -/
noncomputable def cshRhs (b3 : ℝ) (ψ lap bilap : ℂ) : ℂ :=
  -(ψ + 2 * lap + bilap) + b3 * (Complex.normSq ψ : ℂ) * ψ - (Complex.normSq ψ : ℂ) ^ 2 * ψ

/-- Eq. (5), pointwise left-hand side for real `u`. -/
noncomputable def stationary (ω b3 u lap bilap : ℝ) : ℝ :=
  -ω * u - (u + 2 * lap + bilap) + b3 * u ^ 3 - u ^ 5

/-- Uniform states of eq. (5): for `u ≠ 0`, `u` is a uniform solution iff `y = u²` solves
`y² − b₃y + (ω+1) = 0`. -/
theorem uniform_iff (ω b3 u : ℝ) (hu : u ≠ 0) :
    stationary ω b3 u 0 0 = 0 ↔ (u ^ 2) ^ 2 - b3 * u ^ 2 + (ω + 1) = 0 := by
  unfold stationary
  have e : -ω * u - (u + 2 * 0 + 0) + b3 * u ^ 3 - u ^ 5 = -u * ((u ^ 2) ^ 2 - b3 * u ^ 2 + (ω + 1)) := by ring
  rw [e, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd (neg_eq_zero.mp h) hu
    · exact h
  · exact fun h => Or.inr h

/-- Eq. (8): with `D = b₃² − 4(ω+1) ≥ 0`, the quadratic's roots are exactly `(b₃ ± √D)/2`. -/
theorem uniform_roots (ω b3 y : ℝ) (hD : 0 ≤ b3 ^ 2 - 4 * (ω + 1)) :
    y ^ 2 - b3 * y + (ω + 1) = 0 ↔
      y = (b3 + Real.sqrt (b3 ^ 2 - 4 * (ω + 1))) / 2 ∨
        y = (b3 - Real.sqrt (b3 ^ 2 - 4 * (ω + 1))) / 2 := by
  have hs := Real.sq_sqrt hD
  have e : y ^ 2 - b3 * y + (ω + 1) =
      (y - (b3 + Real.sqrt (b3 ^ 2 - 4 * (ω + 1))) / 2) *
        (y - (b3 - Real.sqrt (b3 ^ 2 - 4 * (ω + 1))) / 2) := by
    linear_combination (1 / 4 : ℝ) * hs
  rw [e, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Eq. (10). -/
noncomputable def L1 (ω b3 u2 k : ℝ) : ℝ := -ω - (1 - k ^ 2) ^ 2 + b3 * u2 - u2 ^ 2
noncomputable def L2 (ω b3 u2 k : ℝ) : ℝ := -ω - (1 - k ^ 2) ^ 2 + 3 * b3 * u2 - 5 * u2 ^ 2

/-- §3: the trivial state is spectrally stable, `−L₁L₂ ≤ 0` for every `k` (so `λ` is purely
imaginary). -/
theorem trivial_stable (ω b3 k : ℝ) : -(L1 ω b3 0 k * L2 ω b3 0 k) ≤ 0 := by
  have e : L1 ω b3 0 k * L2 ω b3 0 k = (ω + (1 - k ^ 2) ^ 2) ^ 2 := by unfold L1 L2; ring
  rw [e]
  nlinarith [sq_nonneg (ω + (1 - k ^ 2) ^ 2)]

/-- On a nontrivial uniform state, `L₁ = 1 − (1−k²)²` and `L₂ = L₁ + 2u²(b₃ − 2u²)`. -/
theorem L_on_uniform (ω b3 u2 k : ℝ) (h : u2 ^ 2 - b3 * u2 + (ω + 1) = 0) :
    L1 ω b3 u2 k = 1 - (1 - k ^ 2) ^ 2 ∧
      L2 ω b3 u2 k = (1 - (1 - k ^ 2) ^ 2) + 2 * u2 * (b3 - 2 * u2) := by
  unfold L1 L2
  constructor <;> linear_combination (-1 : ℝ) * h

/-- The shift `c = 2u²(b₃ − 2u²)` squares to `4u⁴D`: `(b₃ − 2u²)² = D` on a uniform state. -/
theorem shift_sq (ω b3 u2 : ℝ) (h : u2 ^ 2 - b3 * u2 + (ω + 1) = 0) :
    (b3 - 2 * u2) ^ 2 = b3 ^ 2 - 4 * (ω + 1) := by
  linear_combination (4 : ℝ) * h

theorem degenerate_shift_zero (ω b3 u2 : ℝ) (h : u2 ^ 2 - b3 * u2 + (ω + 1) = 0)
    (hD : b3 ^ 2 - 4 * (ω + 1) = 0) : 2 * u2 * (b3 - 2 * u2) = 0 := by
  have := shift_sq ω b3 u2 h
  rw [hD] at this
  have h0 : b3 - 2 * u2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  rw [h0, mul_zero]

/-- For every nonzero shift `c`, some wavenumber has `L(k)(L(k) + c) < 0`, `L(k) = 1 − (1−k²)²`. -/
theorem shift_instability (c : ℝ) (hc : c ≠ 0) :
    ∃ k : ℝ, (1 - (1 - k ^ 2) ^ 2) * ((1 - (1 - k ^ 2) ^ 2) + c) < 0 := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · -- c < 0: make L(k) = t with 0 < t ≤ 1/2 and t < −c
    set t := min 1 (-c) / 2 with ht
    have ht0 : 0 < t := by rw [ht]; exact div_pos (lt_min one_pos (by linarith)) two_pos
    have ht1 : t ≤ 1 / 2 := by rw [ht]; linarith [min_le_left 1 (-c)]
    have htc : t < -c := by rw [ht]; linarith [min_le_right 1 (-c)]
    have h1t : 0 ≤ 1 - t := by linarith
    have hs : Real.sqrt (1 - t) ≤ 1 :=
      calc Real.sqrt (1 - t) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
        _ = 1 := Real.sqrt_one
    refine ⟨Real.sqrt (1 - Real.sqrt (1 - t)), ?_⟩
    rw [Real.sq_sqrt (show (0 : ℝ) ≤ 1 - Real.sqrt (1 - t) by linarith)]
    have : (1 - (1 - Real.sqrt (1 - t))) ^ 2 = 1 - t := by
      rw [show 1 - (1 - Real.sqrt (1 - t)) = Real.sqrt (1 - t) by ring, Real.sq_sqrt h1t]
    rw [this]
    nlinarith
  · -- c > 0: make L(k) = −c/2
    have h0 : 0 ≤ 1 + c / 2 := by linarith
    refine ⟨Real.sqrt (1 + Real.sqrt (1 + c / 2)), ?_⟩
    rw [Real.sq_sqrt (show (0 : ℝ) ≤ 1 + Real.sqrt (1 + c / 2) by positivity)]
    have : (1 - (1 + Real.sqrt (1 + c / 2))) ^ 2 = 1 + c / 2 := by
      rw [show 1 - (1 + Real.sqrt (1 + c / 2)) = -Real.sqrt (1 + c / 2) by ring, neg_sq,
        Real.sq_sqrt h0]
    rw [this]
    nlinarith

/-- §3: every nontrivial nondegenerate uniform state is modulationally unstable: some `k` has
`−L₁L₂ > 0`, i.e. a real positive growth rate `√(−L₁L₂)`. -/
theorem uniform_modulational_instability (ω b3 u2 : ℝ) (hu : 0 < u2)
    (h : u2 ^ 2 - b3 * u2 + (ω + 1) = 0) (hD : b3 ^ 2 - 4 * (ω + 1) ≠ 0) :
    ∃ k : ℝ, 0 < -(L1 ω b3 u2 k * L2 ω b3 u2 k) := by
  have hc : 2 * u2 * (b3 - 2 * u2) ≠ 0 := by
    have hb : b3 - 2 * u2 ≠ 0 := by
      intro h0
      apply hD
      rw [← shift_sq ω b3 u2 h, h0]; ring
    exact mul_ne_zero (mul_ne_zero two_ne_zero hu.ne') hb
  obtain ⟨k, hk⟩ := shift_instability _ hc
  refine ⟨k, ?_⟩
  obtain ⟨e1, e2⟩ := L_on_uniform ω b3 u2 k h
  rw [e1, e2]
  linarith

end External.Solitons.ConservativeSH
