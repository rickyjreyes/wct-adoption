import Mathlib
import WCT.Pinned.WCTLeanCore
import WCT.Pinned.R14Koide
import External.Adoption.KoideEquipartition

/-! # Cross-repository bridge: Koide equipartition vs wct-lean Koide objects

Earlier bridges (`Bridges/KoideR14`, `Bridges/CurveClosureLocking`) compared the external Koide
formalisations with mass R14 and with the transcribed WCT-KOIDE-001 numerals. This module uses
the wct-lean Lean objects themselves (pinned verbatim in `WCT.Pinned.WCTLeanCore`):
`WCTLean.koide` (a mass ratio), `spinKoide`, `curvatureHarmonicSq` and `geometricKoide`.

What is proved:

* `koide_of_roots`: the wct-lean mass ratio at `m = λ²` is the external root ratio
  `Σλ²/(Σ|λ|)²` (transformation `m_k = λ_k²`).
* `equipartition_gives_spin_half_koide`: the external sum rule (eq. 13, nonnegative roots) gives
  `WCTLean.koide = WCTLean.spinKoide (1/2)`.
* `sign_obstruction_transfers`: the external sign counterexample transfers. The sum rule with a
  negative root does not give the spin-1/2 value of the wct-lean ratio.
* `equipartition_cos_sq_is_curvature_harmonic` and `geometricKoide_half`: the external
  equipartition condition `cos²θ = 1/2` is `WCTLean.curvatureHarmonicSq (1/2)`, where the Reyes
  geometric Koide value is `2/3`.
* Consistency inside the Reyes corpus. `geometricKoide_eq_R14`: wct-lean's
  `geometricKoide(cos²θ) = 1/(3cos²θ)` is mass R14's `koide_geometric_invariant`.
  `harmonic_objects_agree`: R14's `harmonicQ` and `harmonicK2` are wct-lean's `spinKoide` and
  `curvatureHarmonicSq`.

The geometric reading `Q = 1/(3cos²θ)` (Foot 1994) predates both sides. -/

namespace Bridges.Correspondence.CrossRepoKoide

open External.Adoption.KoideEquipartition

theorem koide_of_roots (a b c : ℝ) :
    WCTLean.koide (a ^ 2) (b ^ 2) (c ^ 2) = (a ^ 2 + b ^ 2 + c ^ 2) / (|a| + |b| + |c|) ^ 2 := by
  unfold WCTLean.koide
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]

theorem equipartition_gives_spin_half_koide (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hS : a + b + c ≠ 0) (h : a ^ 2 + b ^ 2 + c ^ 2 = 2 / 3 * (a + b + c) ^ 2) :
    WCTLean.koide (a ^ 2) (b ^ 2) (c ^ 2) = WCTLean.spinKoide (1 / 2) := by
  rw [koide_of_roots, sum_rule_gives_koide a b c ha hb hc hS h, WCTLean.spinKoide_half]

theorem sign_obstruction_transfers :
    ∃ a b c : ℝ, a < 0 ∧ a ^ 2 + b ^ 2 + c ^ 2 = 2 / 3 * (a + b + c) ^ 2 ∧
      WCTLean.koide (a ^ 2) (b ^ 2) (c ^ 2) ≠ WCTLean.spinKoide (1 / 2) := by
  obtain ⟨a, b, c, ha, h, hne⟩ := sign_condition_needed
  exact ⟨a, b, c, ha, h, by rw [koide_of_roots, WCTLean.spinKoide_half]; exact hne⟩

theorem equipartition_cos_sq_is_curvature_harmonic (S N : ℝ) (hN : N ≠ 0) :
    S ^ 2 / 3 = N - S ^ 2 / 3 ↔ S ^ 2 / (3 * N) = WCTLean.curvatureHarmonicSq (1 / 2) := by
  rw [equipartition_iff_cos_sq_half S N hN]
  norm_num [WCTLean.curvatureHarmonicSq]

theorem geometricKoide_half :
    WCTLean.geometricKoide (WCTLean.curvatureHarmonicSq (1 / 2)) = 2 / 3 := by
  rw [WCTLean.geometricKoide_of_curvature_harmonic _ (by norm_num) (by norm_num),
    WCTLean.spinKoide_half]

theorem geometricKoide_eq_R14 (x y z : ℝ) (hs : x + y + z ≠ 0)
    (hn : x ^ 2 + y ^ 2 + z ^ 2 ≠ 0) :
    ReleaseProofs.R14.koideFromRoots x y z =
      WCTLean.geometricKoide (ReleaseProofs.R14.angleCosSquared x y z) := by
  have h := ReleaseProofs.R14.koide_geometric_invariant x y z hs hn
  have hc : ReleaseProofs.R14.angleCosSquared x y z ≠ 0 := by
    unfold ReleaseProofs.R14.angleCosSquared
    exact div_ne_zero (pow_ne_zero 2 hs) (mul_ne_zero three_ne_zero hn)
  unfold WCTLean.geometricKoide
  rw [eq_div_iff (mul_ne_zero three_ne_zero hc)]
  linear_combination 3 * h

theorem harmonic_objects_agree (s : ℝ) :
    ReleaseProofs.R14.harmonicQ s = WCTLean.spinKoide s ∧
      ReleaseProofs.R14.harmonicK2 s = WCTLean.curvatureHarmonicSq s := ⟨rfl, rfl⟩

end Bridges.Correspondence.CrossRepoKoide
