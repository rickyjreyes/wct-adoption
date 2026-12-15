import Mathlib

/-! # L. Blum, S. Profumo, R. Schantz, Q. H. Tran, "Self-Similar Mass Spectra of
Hierarchical Black Hole Mergers", arXiv 2609.21033 v1 (17 Sep 2026)

Identity (reconciled 2026-12-15): permanent identifier `10.48550/arXiv.2609.21033`;
inventory internal id 35; not shown in the ledger (label ALTERNATIVE EXPLANATION). The fifth
pass filed this paper as requested case #35; that was an identity error (requested #35 is a
different paper; see `Papers/IdentityReconciliation.md`). The mathematics below is valid for
this paper; no adoption conclusion is drawn in this module.

Source equations (full v1 text read): (2.4) `K(m,m′,t) = (m + m′)^{−α}(mm′)^{−β}t^{−δ}`;
(2.5) `λ ≡ −(α + 2β)`; (2.6) `M_final = L(m₁ + m₂)`; (2.8)
`dM₁/dt = −(1 − L)/2 ∫∫ (m₁ + m₂) K c c`; `z = (1 − δ)/(1 + α + 2β)`.

Results:
* `kernel_homogeneous`: `K(am, am′, t) = a^{−(α+2β)} K(m, m′, t)` for `a, m, m′ > 0`: (2.5).
* `z_formula`: `(1 − δ)/(1 − λ) = (1 − δ)/(1 + α + 2β)`.
* `loss_symmetrization`, `mass_loss_identity`: discrete analogue of (2.8) for a symmetric
  kernel: the merger budget `½ΣΣ K cᵢcⱼ(L(mᵢ + mⱼ) − (mᵢ + mⱼ))` equals
  `−(1 − L)/2 ΣΣ (mᵢ + mⱼ)K cᵢcⱼ`, so mass is conserved iff `L = 1` (given positive flux).
* Prior art: Smoluchowski (1916); homogeneous-kernel scaling theory. No WCT functional.
-/

namespace External.Adoption.MergerCoagulation

open Real Finset

noncomputable def K (α β δ m m' t : ℝ) : ℝ := (m + m') ^ (-α) * (m * m') ^ (-β) * t ^ (-δ)

theorem kernel_homogeneous (α β δ a m m' t : ℝ) (ha : 0 < a) (hm : 0 < m) (hm' : 0 < m') :
    K α β δ (a * m) (a * m') t = a ^ (-(α + 2 * β)) * K α β δ m m' t := by
  unfold K
  have e1 : a * m + a * m' = a * (m + m') := by ring
  have e2 : a * m * (a * m') = (a * a) * (m * m') := by ring
  rw [e1, e2, mul_rpow ha.le (add_pos hm hm').le, mul_rpow (mul_self_nonneg a) (mul_pos hm hm').le,
    mul_rpow ha.le ha.le]
  have e3 : a ^ (-(α + 2 * β)) = a ^ (-α) * a ^ (-β) * a ^ (-β) := by
    rw [← rpow_add ha, ← rpow_add ha]; congr 1; ring
  rw [e3]; ring

theorem z_formula (α β δ : ℝ) :
    (1 - δ) / (1 - (-(α + 2 * β))) = (1 - δ) / (1 + α + 2 * β) := by
  congr 1; ring

theorem loss_symmetrization {n : ℕ} (Kij : Fin n → Fin n → ℝ) (hK : ∀ i j, Kij i j = Kij j i)
    (m c : Fin n → ℝ) :
    ∑ i, ∑ j, m i * Kij i j * c i * c j
      = (1 / 2) * ∑ i, ∑ j, (m i + m j) * Kij i j * c i * c j := by
  have h : ∑ i, ∑ j, m j * Kij i j * c i * c j = ∑ i, ∑ j, m i * Kij i j * c i * c j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hK j i]; ring
  have e : ∑ i, ∑ j, (m i + m j) * Kij i j * c i * c j
      = ∑ i, ∑ j, m i * Kij i j * c i * c j + ∑ i, ∑ j, m j * Kij i j * c i * c j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, h]; ring

theorem mass_loss_identity {n : ℕ} (Kij : Fin n → Fin n → ℝ) (m c : Fin n → ℝ) (L : ℝ) :
    ∑ i, ∑ j, (1 / 2) * Kij i j * c i * c j * (L * (m i + m j) - (m i + m j))
      = -((1 - L) / 2) * ∑ i, ∑ j, (m i + m j) * Kij i j * c i * c j := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end External.Adoption.MergerCoagulation
