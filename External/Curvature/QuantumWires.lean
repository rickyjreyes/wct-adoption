import Mathlib

/-! WCT-08: Curvature-induced bound states in quantum wires
Source: https://doi.org/10.1103/rt1z-yf5j
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-08.md for the exact research obligation.
Fourth pass (source-verified, arXiv 2604.01856v1): `smoothProxy κ = −κ²/4` is eq. (15) in units ħ²/2m = 1. The regularisation analysis (eq. (28) and Definition A.3) is in `QuantumWiresSource`.
-/

namespace External.Curvature.QuantumWires

noncomputable def smoothProxy (κ : ℝ) : ℝ := -(κ^2)/4

theorem proxy_nonpositive (κ : ℝ) : smoothProxy κ ≤ 0 := by
  unfold smoothProxy
  nlinarith [sq_nonneg κ]

/-- Smooth curvature proxy only. Singular distributional potentials in the
paper require a separate self-adjoint operator domain. -/
theorem curvature_proxy_strict (κ : ℝ) (hκ : κ ≠ 0) : smoothProxy κ < 0 := by
  unfold smoothProxy
  have hp : 0 < κ^2 := sq_pos_of_ne_zero hκ
  linarith

theorem curvature_proxy_even (κ : ℝ) : smoothProxy (-κ) = smoothProxy κ := by
  unfold smoothProxy
  ring


/-! ## Weak-coupling bound state below the continuum (lattice form)

The curvature-induced effective potential `-κ²/4` is attractive. On the
lattice `ℤ` (a discretisation of the arclength; the continuum operator domain
is not formalised) the free form `∑ (φ(n+1)-φ(n))²` is nonnegative, so the
continuum edge is `0`. We prove that *every* nonpositive potential supported in
`[-R,R]` with strictly negative total produces a finitely supported trial state
of negative energy: arbitrarily weak attraction binds in one dimension. By the
min–max principle (not formalised here) this places spectrum below the edge. -/

open BigOperators

/-- Tent trial state of half-width `L`. -/
noncomputable def tent (L : ℕ) (n : ℤ) : ℝ := max 0 ((L:ℝ) - |(n:ℝ)|)

/-- Lattice energy with kinetic window `[-L-1, L]` and potential window `[-R,R]`. -/
noncomputable def latticeEnergy (V : ℤ → ℝ) (R L : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc (-(L:ℤ)-1) L, (tent L (n+1) - tent L n)^2) +
    ∑ n ∈ Finset.Icc (-(R:ℤ)) R, V n * (tent L n)^2

theorem tent_lipschitz (L : ℕ) (n : ℤ) : |tent L (n+1) - tent L n| ≤ 1 := by
  unfold tent
  have h : |(|((n+1:ℤ):ℝ)| - |(n:ℝ)|)| ≤ 1 := by
    have := abs_abs_sub_abs_le_abs_sub (((n+1:ℤ):ℝ)) (n:ℝ)
    push_cast at this ⊢
    simpa using this
  have key : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := by
    intro a b
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha]
      rw [abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb]
      rw [abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_left hb]; simp
  calc |max 0 ((L:ℝ) - |((n+1:ℤ):ℝ)|) - max 0 ((L:ℝ) - |(n:ℝ)|)|
      ≤ |((L:ℝ) - |((n+1:ℤ):ℝ)|) - ((L:ℝ) - |(n:ℝ)|)| := key _ _
    _ = |(|((n+1:ℤ):ℝ)| - |(n:ℝ)|)| := by rw [← abs_neg]; ring_nf
    _ ≤ 1 := h

theorem kinetic_le (L : ℕ) :
    (∑ n ∈ Finset.Icc (-(L:ℤ)-1) L, (tent L (n+1) - tent L n)^2) ≤ 2*L+2 := by
  have hterm : ∀ n ∈ Finset.Icc (-(L:ℤ)-1) L, (tent L (n+1) - tent L n)^2 ≤ 1 := by
    intro n _
    have := tent_lipschitz L n
    have h0 := abs_nonneg (tent L (n+1) - tent L n)
    rw [← sq_abs]; nlinarith
  calc _ ≤ ∑ n ∈ Finset.Icc (-(L:ℤ)-1) L, (1:ℝ) := Finset.sum_le_sum hterm
    _ = 2*L+2 := by
      rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
      have : ((L:ℤ) + 1 - (-(L:ℤ)-1)).toNat = 2*L+2 := by omega
      rw [this]; push_cast; ring

theorem tent_ge (L R : ℕ) (n : ℤ) (hn : n ∈ Finset.Icc (-(R:ℤ)) R) :
    (L:ℝ) - R ≤ tent L n := by
  unfold tent
  rw [Finset.mem_Icc] at hn
  have : |(n:ℝ)| ≤ R := by
    rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
  exact le_max_of_le_right (by linarith)

/-- **Weak-coupling binding.** A nonpositive potential supported in `[-R,R]`
with negative total admits a trial state of strictly negative lattice energy. -/
theorem weak_coupling_bound_state (V : ℤ → ℝ) (R : ℕ)
    (hneg : ∀ n, V n ≤ 0)
    (htot : ∑ n ∈ Finset.Icc (-(R:ℤ)) R, V n < 0) :
    ∃ L : ℕ, latticeEnergy V R L < 0 := by
  set S := ∑ n ∈ Finset.Icc (-(R:ℤ)) R, V n with hS
  have hSneg : 0 < -S := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((2*(R:ℝ)+4)/(-S) + 1)
  have hk1 : (1:ℝ) < k := by
    have : 0 ≤ (2*(R:ℝ)+4)/(-S) := by positivity
    linarith
  have hkS : 2*(R:ℝ)+4 < k*(-S) := by
    have := (div_lt_iff₀ hSneg).mp (by linarith : (2*(R:ℝ)+4)/(-S) < (k:ℝ))
    linarith
  refine ⟨R + k, ?_⟩
  unfold latticeEnergy
  have hkin := kinetic_le (R+k)
  have hpot : ∑ n ∈ Finset.Icc (-(R:ℤ)) R, V n * (tent (R+k) n)^2 ≤
      ((k:ℝ))^2 * S := by
    rw [hS, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have hge := tent_ge (R+k) R n hn
    push_cast at hge
    have hk0 : (0:ℝ) ≤ k := by positivity
    have : (k:ℝ)^2 ≤ (tent (R+k) n)^2 := by
      have : (k:ℝ) ≤ tent (R+k) n := by linarith
      exact pow_le_pow_left₀ hk0 this 2
    nlinarith [hneg n]
  push_cast at hkin
  have h2 : (k:ℝ)*(2*(R:ℝ)+4) < (k:ℝ)*(k*(-S)) :=
    mul_lt_mul_of_pos_left hkS (by linarith)
  have hR0 : (0:ℝ) ≤ R := by positivity
  have h3 : 0 ≤ ((k:ℝ)-1)*(2*R+2) := mul_nonneg (by linarith) (by linarith)
  have h4 : (k:ℝ)*(k*(-S)) = -((k:ℝ)^2*S) := by ring
  push_cast
  nlinarith [h2, hkin, hpot, h3, h4]

end External.Curvature.QuantumWires
