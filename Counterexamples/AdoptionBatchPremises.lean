import Mathlib
import External.Adoption.CarrierDriftHyperbolic
import External.Adoption.LightBulletAberration
import RCA.External.Adoption.ShadowMemoryClip

/-! Necessity checks for premises flagged as E10 ("unmentioned premise") in the batch-1 and
batch-2 adoption modules. Each premise is consumed by automation (`field_simp`,
`positivity`, `linarith`); these counterexamples show that dropping it makes the
statement false. Premises found unnecessary were removed from the theorems instead
(`second_difference_exact`, `equal_mass_chirp_pow_five`) or weakened (`nss_on_ring`). -/

namespace Counterexamples.AdoptionBatchPremises

/-- `PhaseRigidity.second_difference_exact` needs `eps ≠ 0`. -/
theorem second_difference_needs_eps :
    ¬ (-(((0 + 0 * (0:ℝ) + 1 * 0 ^ 2) + (0 + 0 * (-0) + 1 * (-0) ^ 2) - 2 * 0) / (1 * 0) ^ 2)
      = -2 * 1 / (1:ℝ) ^ 2) := by norm_num

/-- `CarrierDriftHyperbolic.eps_pos_iff` needs `ω ≠ 0`. -/
theorem eps_pos_iff_needs_omega :
    ¬ (0 < External.Adoption.CarrierDriftHyperbolic.eps 1 2 0 0 ↔
        (2:ℝ) ^ 2 - 0 ^ 2 < 0 ^ 2) := by
  unfold External.Adoption.CarrierDriftHyperbolic.eps; norm_num

/-- `LightBulletAberration.aberration_phase_positive` needs `k ≠ 0`. -/
theorem aberration_needs_k : ¬ (0 < (-1:ℝ) * 0 ^ 2 - (-1) * 0 ^ 4) := by norm_num

/-- `BiharmonicBlowupScaling.critical_exponent_equation` needs `N ≠ 0`. -/
theorem critical_exponent_needs_N : ¬ ((0:ℝ) + 0 * ((8 - 2 * 0) / 0) / 2 = 4) := by norm_num

/-- `ShadowMemoryClip.clip_gain_bounded` needs `0 ≤ ε`. -/
theorem clip_gain_needs_eps :
    ¬ (RCA.External.Adoption.ShadowMemoryClip.surrogate 0 1 (-2) ≤ (1 + -2) * 1) := by
  unfold RCA.External.Adoption.ShadowMemoryClip.surrogate
    RCA.External.Adoption.ShadowMemoryClip.clip
  norm_num

end Counterexamples.AdoptionBatchPremises
