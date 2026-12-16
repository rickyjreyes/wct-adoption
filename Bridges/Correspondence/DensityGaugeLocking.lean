import Mathlib
import WCT.Publications.ReyesManuscripts
import External.Solitons.GaugeQuasiparticles

/-! # Density-dependent gauge fields and density-weighted locking

External: WCT-05 (arXiv 2607.29309). In the uniform-condensate sector a plane wave of density
`n` sees the density-dependent gauge field only as the momentum shift `p ↦ p − g n`
(`External.Solitons.GaugeQuasiparticles.gaugeShift`, recorded there as a reduced model).

Reyes: [REW] (2025-11-11) Prop. 4 and the locking principle: `k_eff = ⟨∂_sφ + (q/ħ)A_s⟩_w`, a
density-weighted average of the gauge-covariant phase gradient (`ReyesPub.keff`).

Results:
* `keff_split`: `k_eff = ⟨k⟩_w + (q/ħ)⟨A⟩_w`, with no premise.
* `uniform_is_gaugeShift`: with a density-dependent potential, constant phase gradient `p`,
  constant density `n` and coupling `−g`, the Reyes locked wavenumber is **exactly** the external
  shifted momentum `p − g n`.
* `density_gauge_shift` and `self_weighted_ge_mean`: for a nonuniform density `ρ ≥ 0` used both
  as weight and as gauge source, the Reyes shift is `(q/ħ) Σρ²/Σρ`, which is at least
  `(q/ħ)·mean(ρ)` (Cauchy–Schwarz). This prediction lies outside the external uniform sector.

Classification: REYES_STRONGER on the uniform sector. The external plane-wave shift is the
special case of the Reyes covariant locking with `A_s = ρ_s` and uniform `ρ`. The external
nonlinear soliton physics (chiral BF dynamics) has no Reyes counterpart, so overall PARTIAL.
-/

namespace Bridges.Correspondence.DensityGaugeLocking

open External.Solitons.GaugeQuasiparticles (gaugeShift)

theorem keff_split {N : ℕ} (coupling : ℝ) (w k A : Fin N → ℝ) :
    ReyesPub.keff coupling w k A = ReyesPub.wavg w k + coupling * ReyesPub.wavg w A := by
  unfold ReyesPub.keff ReyesPub.wavg ReyesPub.covGrad
  have e : ∑ i, w i * (k i + coupling * A i) = ∑ i, w i * k i + coupling * ∑ i, w i * A i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [e, add_div, mul_div_assoc]

theorem wavg_const {N : ℕ} (w : Fin N → ℝ) (c : ℝ) (hw : ∑ i, w i ≠ 0) :
    ReyesPub.wavg w (fun _ => c) = c := by
  unfold ReyesPub.wavg
  rw [← Finset.sum_mul]
  exact mul_div_cancel_left₀ c hw

theorem uniform_is_gaugeShift {N : ℕ} (w : Fin N → ℝ) (hw : ∑ i, w i ≠ 0) (g n p : ℝ) :
    ReyesPub.keff (-g) w (fun _ => p) (fun _ => n) = gaugeShift g n p := by
  rw [keff_split, wavg_const w p hw, wavg_const w n hw]
  unfold gaugeShift
  ring

theorem density_gauge_shift {N : ℕ} (coupling : ℝ) (ρ k : Fin N → ℝ) :
    ReyesPub.keff coupling ρ k ρ =
      ReyesPub.wavg ρ k + coupling * ((∑ i, ρ i * ρ i) / ∑ i, ρ i) := by
  rw [keff_split]
  rfl

/-- Cauchy–Schwarz: the self-weighted mean density dominates the arithmetic mean. -/
theorem self_weighted_ge_mean {N : ℕ} (ρ : Fin N → ℝ) (hN : 0 < N) (hS : 0 < ∑ i, ρ i) :
    (∑ i, ρ i) / N ≤ (∑ i, ρ i * ρ i) / ∑ i, ρ i := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := ρ)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  have hsq : ∑ i, ρ i ^ 2 = ∑ i, ρ i * ρ i := Finset.sum_congr rfl (fun i _ => sq (ρ i))
  rw [hsq] at hcs
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [le_div_iff₀ hS, div_mul_eq_mul_div, div_le_iff₀ hN']
  nlinarith

/-- Strictness witness: for densities `(1, 3)` the self-weighted mean `5/2` exceeds the mean `2`. -/
theorem nonuniform_strict :
    (∑ i : Fin 2, ![(1 : ℝ), 3] i) / 2 < (∑ i : Fin 2, ![(1 : ℝ), 3] i * ![(1 : ℝ), 3] i) /
      ∑ i : Fin 2, ![(1 : ℝ), 3] i := by
  simp [Fin.sum_univ_two]
  norm_num

end Bridges.Correspondence.DensityGaugeLocking
