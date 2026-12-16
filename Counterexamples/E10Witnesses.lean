import Mathlib
import WCT.Registry
import Bridges.Correspondence.CubicQuinticNLS
import Bridges.Correspondence.GPBranch
import Bridges.Correspondence.GreenDressedKoide
import Bridges.Correspondence.HelicalRibbon
import Bridges.Correspondence.CurvatureConfinement
import RCA.External.Cascades.ErrorCascade

/-! # E10 second pass: mechanised verdicts for premises previously argued only

Each `_needs_` theorem fixes a witness at which the named premise fails, the other premises
hold (stated as conjuncts where they are not immediate), and the conclusion fails.
`total_potential_normalisation_general` removes two premises that were recorded as
`ARGUED_UNNECESSARY_UNMECHANISED`. The pinned theorems are unchanged.
-/

namespace Counterexamples.E10Witnesses

open WCT.Registry
open Bridges.Correspondence.CubicQuinticNLS (cqEnergy)
open Bridges.Correspondence.GreenDressedKoide (formFactor)
open Bridges.Correspondence.HelicalRibbon (elasticU quantumU metricE)
open External.Adoption.GrossPitaevskiiBranch (T)

/-! ## CubicQuinticNLS.prop22_from_identities -/

/-- `hN` is needed: `K = ω = 1, S = 0, Q = 4/3, M = 0` satisfies `hP`, violates `hN`, and the
mass formula fails. -/
theorem prop22_needs_N :
    (1 : ℝ) + 1 * 0 + 0 - 4 / 3 ≠ 0 ∧ (1 : ℝ) / 3 + 0 / 3 - (4 / 3) / 4 = 0 ∧
      ¬ ((0 : ℝ) = (0 / 1 + 1) / (3 * 1) * 1) := by norm_num

/-- `hP` is needed: `K = ω = 1, S = 0, Q = 0, M = −1` satisfies `hN`, violates `hP`, and the
mass formula fails. -/
theorem prop22_needs_P :
    (1 : ℝ) + 1 * (-1) + 0 - 0 = 0 ∧ (1 : ℝ) / 3 + 0 / 3 - 0 / 4 ≠ 0 ∧
      ¬ ((-1 : ℝ) = (0 / 1 + 1) / (3 * 1) * 1) := by norm_num

/-! ## GPBranch.qc_identity -/

/-- `hγ` is needed: `c = γ = κ = 0` satisfies `hκ` and the first conjunct fails. -/
theorem qc_needs_gamma :
    (0 : ℝ) * Real.sqrt 2 = 0 ∧ (0 : ℝ) ^ 2 ≠ 1 - 0 ^ 2 / 2 ∧
      ¬ (1 - ((0 * T 0 0) ^ 2 + (0 / Real.sqrt 2) ^ 2) = (0 : ℝ) ^ 2 - (0 * T 0 0) ^ 2) := by
  simp

/-! ## GreenDressedKoide.masses_from_samples -/

private theorem cos_sample : Real.cos (2 * Real.pi * ((0 : ℕ) : ℝ) / 3 + 0) = 1 := by simp

private theorem cos_sample' : Real.cos (0 + 2 * Real.pi * ((0 : ℕ) : ℝ) / 3) = 1 := by simp

/-- `hs : 0 < s` is needed: `s = −√2, r = 1` satisfies `hr` and `hsd`; at `c = 1, θ = 0, a = 0`
the two sides differ by `8√2`. -/
theorem masses_needs_s :
    (0 : ℝ) ≤ 1 ∧ (-Real.sqrt 2) ^ 2 = 2 * (1 : ℝ) ^ 2 ∧
      ¬ (1 * formFactor (-Real.sqrt 2) 1 0 (2 * Real.pi * ((0 : ℕ) : ℝ) / 3) ^ 2 =
        koideCircleMass (1 * (-Real.sqrt 2) ^ 2) 0 0) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := by positivity
  refine ⟨by norm_num, by rw [neg_sq, h2]; ring, ?_⟩
  unfold formFactor koideCircleMass
  have c1 := cos_sample
  have c2 : Real.cos (0 + 2 * Real.pi * ((0 : ℕ) : ℝ) / 3) = 1 := cos_sample'
  rw [c1, c2]
  intro H
  have e : 1 * (-Real.sqrt 2 + 2 * 1 * 1) ^ 2 - 1 * (-Real.sqrt 2) ^ 2 * (1 + Real.sqrt 2 * 1) ^ 2
      = -8 * Real.sqrt 2 := by
    linear_combination (-(Real.sqrt 2 ^ 2 + 2 * Real.sqrt 2 + 2)) * h2
  linarith

/-- `hr : 0 ≤ r` is needed: `s = √2, r = −1` satisfies `hs` and `hsd`; at `c = 1, θ = 0, a = 0`
the two sides differ by `8√2`. -/
theorem masses_needs_r :
    (0 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 ^ 2 = 2 * (-1 : ℝ) ^ 2 ∧
      ¬ (1 * formFactor (Real.sqrt 2) (-1) 0 (2 * Real.pi * ((0 : ℕ) : ℝ) / 3) ^ 2 =
        koideCircleMass (1 * Real.sqrt 2 ^ 2) 0 0) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := by positivity
  refine ⟨hp, by rw [h2]; ring, ?_⟩
  unfold formFactor koideCircleMass
  have c1 := cos_sample
  have c2 : Real.cos (0 + 2 * Real.pi * ((0 : ℕ) : ℝ) / 3) = 1 := cos_sample'
  rw [c1, c2]
  intro H
  have e : 1 * (Real.sqrt 2 + 2 * -1 * 1) ^ 2 - 1 * Real.sqrt 2 ^ 2 * (1 + Real.sqrt 2 * 1) ^ 2
      = -8 * Real.sqrt 2 := by
    linear_combination (-(Real.sqrt 2 ^ 2 + 2 * Real.sqrt 2 + 2)) * h2
  linarith

/-! ## HelicalRibbon.common_extremum -/

/-- `hτ : τ ≠ 0` is needed: at `κ = 1, τ = 0, ζ = 0` the candidate minimiser of the metric is
`ξ = 1` with `E = 0`, where the quantum potential evaluates to `0` by the division convention,
and at `ξ = 0` it is `−1` (with `a = 1, b = 0`), so the second inequality fails. -/
theorem common_extremum_needs_tau :
    ¬ (elasticU 1 0 0 (metricE 1 0 0 0) ≤
          elasticU 1 0 0 (metricE 1 0 0 (1 * Real.cos 0 / (1 ^ 2 * Real.cos 0 ^ 2 + 0 ^ 2))) ∧
        quantumU 1 0 (metricE 1 0 0 (1 * Real.cos 0 / (1 ^ 2 * Real.cos 0 ^ 2 + 0 ^ 2))) ≤
          quantumU 1 0 (metricE 1 0 0 0)) := by
  intro H
  have h2 := H.2
  norm_num [quantumU, metricE] at h2

/-! ## HelicalRibbon.total_potential_normalisation -/

/-- The conclusion of `total_potential_normalisation`, as a proposition. -/
def tpEq (hbar m L d D1 κ τ ζ E a : ℝ) : Prop :=
  (-(hbar ^ 2 * (κ ^ 2 + τ ^ 2) / (8 * m)) * (a / E + (τ ^ 2 / (κ ^ 2 + τ ^ 2)) / E ^ 2) +
        D1 * L * d * elasticU κ τ ζ E) =
      D1 * L * d * (κ ^ 2 + τ ^ 2) *
        ((κ ^ 2 * Real.sin ζ ^ 2 / (κ ^ 2 + τ ^ 2)) / (2 * Real.sqrt E) +
          (τ ^ 2 / (κ ^ 2 + τ ^ 2)) / (E * Real.sqrt E) -
          hbar ^ 2 / (8 * m * L * d * D1) * (a / E + (τ ^ 2 / (κ ^ 2 + τ ^ 2)) / E ^ 2))

/-- `tpEq` is the pinned conclusion (definitional fidelity check). -/
theorem tpEq_of_pinned (hbar m L d D1 κ τ ζ E a : ℝ) (hm : m ≠ 0) (hL : L ≠ 0) (hd : d ≠ 0)
    (hD : D1 ≠ 0) (hα : κ ^ 2 + τ ^ 2 ≠ 0) (hE : 0 < E) : tpEq hbar m L d D1 κ τ ζ E a :=
  Bridges.Correspondence.HelicalRibbon.total_potential_normalisation hbar m L d D1 κ τ ζ E a
    hm hL hd hD hα hE

/-- Premises `m ≠ 0` and `κ² + τ² ≠ 0` removed (E10 entries 57 and 61, formerly
`ARGUED_UNNECESSARY_UNMECHANISED`). -/
theorem total_potential_normalisation_general (hbar m L d D1 κ τ ζ E a : ℝ) (hL : L ≠ 0)
    (hd : d ≠ 0) (hD : D1 ≠ 0) (hE : 0 < E) : tpEq hbar m L d D1 κ τ ζ E a := by
  rcases eq_or_ne (κ ^ 2 + τ ^ 2) 0 with hα | hα
  · have hκ2 : κ ^ 2 = 0 := by nlinarith [sq_nonneg κ, sq_nonneg τ]
    have hτ2 : τ ^ 2 = 0 := by nlinarith [sq_nonneg κ, sq_nonneg τ]
    have hκ : κ = 0 := pow_eq_zero_iff two_ne_zero |>.mp hκ2
    have hτ : τ = 0 := pow_eq_zero_iff two_ne_zero |>.mp hτ2
    subst hκ hτ
    simp [tpEq, elasticU]
  · rcases eq_or_ne m 0 with hm | hm
    · subst hm
      unfold tpEq elasticU
      have hs : Real.sqrt E ≠ 0 := (Real.sqrt_pos.mpr hE).ne'
      have hE0 : E ≠ 0 := hE.ne'
      simp only [mul_zero, zero_mul, div_zero, neg_zero, zero_add, sub_zero]
      first | (field_simp; done) | (field_simp; ring)
    · exact tpEq_of_pinned hbar m L d D1 κ τ ζ E a hm hL hd hD hα hE

/-- `hL : L ≠ 0` is needed (`ħ = m = κ = d = D₁ = E = a = 1`, `τ = ζ = 0`). -/
theorem total_potential_needs_L : ¬ tpEq 1 1 0 1 1 1 0 0 1 1 := by
  unfold tpEq elasticU; norm_num

/-- `hd : d ≠ 0` is needed. -/
theorem total_potential_needs_d : ¬ tpEq 1 1 1 0 1 1 0 0 1 1 := by
  unfold tpEq elasticU; norm_num

/-- `hD : D₁ ≠ 0` is needed. -/
theorem total_potential_needs_D : ¬ tpEq 1 1 1 1 0 1 0 0 1 1 := by
  unfold tpEq elasticU; norm_num

/-! ## Premises flagged in modules added in this pass -/

/-- `CurvatureConfinement.planar_mass_form` needs `ħ ≠ 0` (`ħ = 0, c = κ = 1`: the right side
collapses to `0` while the proxy is `−1/4`). -/
theorem planar_mass_needs_hbar :
    ¬ (External.Curvature.QuantumWires.smoothProxy 1 =
        -(1 * ReyesPub.curvatureMass 0 1 1 0 / 0) ^ 2 / 4) := by
  unfold External.Curvature.QuantumWires.smoothProxy; norm_num

/-- `CurvatureConfinement.planar_mass_form` needs `c ≠ 0` (`c = 0, ħ = κ = 1`). -/
theorem planar_mass_needs_c :
    ¬ (External.Curvature.QuantumWires.smoothProxy 1 =
        -(0 * ReyesPub.curvatureMass 1 0 1 0 / 1) ^ 2 / 4) := by
  unfold External.Curvature.QuantumWires.smoothProxy; norm_num

/-- `ErrorCascade.update_mem_unit` needs `δ ≤ 1` (`δ = 2, s = 1, f = 0` gives `−1`). -/
theorem update_mem_unit_needs_delta_le_one :
    ¬ (0 ≤ RCA.External.Cascades.ErrorCascade.update 2 1 0) := by
  unfold RCA.External.Cascades.ErrorCascade.update; norm_num

/-- `ErrorCascade.update_le_linear` needs `f ≤ lin` (`s = 0, f = 1, lin = 0`). -/
theorem update_le_linear_needs_lin (δ : ℝ) :
    ¬ (RCA.External.Cascades.ErrorCascade.update δ 0 1 ≤ (1 - δ) * 0 + 0) := by
  unfold RCA.External.Cascades.ErrorCascade.update; norm_num

/-! ## LightBullet.confinement_regime_violates_e12_sign -/

/-- `hS : S < 0` is needed: at `S = 1` the first conjunct fails, and at `S = 0` the second
fails at `k = 1`. -/
theorem light_bullet_needs_S :
    ¬ (¬ (0 < (1 : ℝ)) ∧ ∀ k : ℝ, k ≠ 0 → 0 < -1 * k ^ 4) ∧
      ¬ (¬ (0 < (0 : ℝ)) ∧ ∀ k : ℝ, k ≠ 0 → 0 < -0 * k ^ 4) := by
  refine ⟨fun h => h.1 one_pos, fun h => ?_⟩
  have := h.2 1 one_ne_zero
  norm_num at this

end Counterexamples.E10Witnesses
