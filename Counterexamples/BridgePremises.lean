import Mathlib
import WCT.Registry
import Bridges.Correspondence.BiharmonicBlowup
import Bridges.Correspondence.ShadowMemory
import Bridges.Correspondence.SurfaceNematic
import Bridges.Correspondence.SwiftHohenbergDihedral

/-! # Necessity counterexamples for bridge premises (E10, formerly argued only)

Each theorem fixes a witness at which the named premise of the named theorem fails, every other
premise of that theorem holds (it is stated as a conjunct where it is not immediate), and the
conclusion fails. This mechanises verdicts that `SemanticAudit/E10Adjudication.md` previously
recorded as `NECESSARY_ARGUED`, and one that was recorded as `STRONGER_THAN_NEEDED` and is now
weakened.
-/

namespace Counterexamples.BridgePremises

open WCT.Registry
open Bridges.Correspondence.BiharmonicBlowup (h h_pos)

/-! ## BiharmonicBlowup -/

/-- `multiplier_laplacian` needs `r ≠ 0` (`N = 2, r = 0, s = 0`). -/
theorem multiplier_laplacian_needs_r :
    ¬ (h 0 * (1 - 4 * 0 ^ 4) + (2 - 1) * (0 * h 0) / 0 = h 0 * (2 - 4 * 0 ^ 4)) := by
  have hp := h_pos 0
  intro H
  norm_num at H <;> linarith

/-- `mass_critical_relation` needs `N ≠ 0` (`N = 0, b = 0`, `p = (8 − 2b)/N`). -/
theorem mass_critical_needs_N : ¬ ((0 : ℝ) * ((8 - 2 * 0) / 0) + 2 * 0 = 8) := by norm_num

/-- `young_exponents` needs `b ≠ 0`. -/
theorem young_needs_b : ¬ ((0 : ℝ) / (1 - (1 - 0 / 4)) = 4) := by norm_num

/-- `coercive_virial_assembly` needs each bound `hH`, `hL`, `hN`. -/
theorem virial_needs_H : ∃ Mp K V E DR Hs Ls Ns ε F1 F2 : ℝ,
    E = 1 / 2 * K - V ∧ Mp = Hs + Ls + (-16 * V + Ns) ∧ Ls ≤ ε * DR + F1 ∧ Ns ≤ ε * DR + F2 ∧
      ¬ Mp ≤ 16 * E - (8 - 2 * ε) * DR + (F1 + F2) :=
  ⟨1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, by norm_num⟩

theorem virial_needs_L : ∃ Mp K V E DR Hs Ls Ns ε F1 F2 : ℝ,
    E = 1 / 2 * K - V ∧ Mp = Hs + Ls + (-16 * V + Ns) ∧ Hs ≤ 8 * K - 8 * DR ∧
      Ns ≤ ε * DR + F2 ∧ ¬ Mp ≤ 16 * E - (8 - 2 * ε) * DR + (F1 + F2) :=
  ⟨1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, by norm_num⟩

theorem virial_needs_N : ∃ Mp K V E DR Hs Ls Ns ε F1 F2 : ℝ,
    E = 1 / 2 * K - V ∧ Mp = Hs + Ls + (-16 * V + Ns) ∧ Hs ≤ 8 * K - 8 * DR ∧
      Ls ≤ ε * DR + F1 ∧ ¬ Mp ≤ 16 * E - (8 - 2 * ε) * DR + (F1 + F2) :=
  ⟨1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, by norm_num⟩

/-- `quadratic_bound` needs `0 ≤ a` (`X = 0, a = −1, c = 0`) and its main hypothesis
(`X = 1, a = c = 0`). Its former premise `0 ≤ c` was removed as unnecessary. -/
theorem quadratic_needs_a : (0 : ℝ) ^ 2 ≤ -1 * 0 + 0 ∧ ¬ ((0 : ℝ) ≤ -1 + Real.sqrt 0) := by
  norm_num

theorem quadratic_needs_main : ¬ ((1 : ℝ) ≤ 0 + Real.sqrt 0) := by norm_num

/-- `riccati_no_global` needs `κ > 0`: with `κ = 0` the constant `y = 1` satisfies every other
premise, so no contradiction can follow. -/
theorem riccati_needs_kappa : ∃ (y y' : ℝ → ℝ) (t0 : ℝ),
    (∀ t, t0 ≤ t → HasDerivAt y (y' t) t) ∧ (∀ t, t0 ≤ t → 0 < y t) ∧
      (∀ t, t0 ≤ t → 0 * y t ^ 4 ≤ y' t) :=
  ⟨fun _ => 1, fun _ => 0, 0, fun t _ => hasDerivAt_const t 1, fun _ _ => one_pos,
    fun _ _ => by simp⟩

/-- `pohozaev_consequences` needs `b < 4` (`N = 1, b = 4, q = 2, A = B = C = 1, ω = 0`). -/
theorem pohozaev_needs_b4 :
    (2 : ℝ) * 1 = 2 * 1 + 8 - 2 * 4 ∧ (1 : ℝ) + 0 * 1 - 1 = 0 ∧
      ((1 : ℝ) - 4) / 2 * 1 + 1 / 2 * 0 * 1 - (1 - 4) / 2 * 1 = 0 ∧ ¬ (0 : ℝ) < 0 := by
  norm_num

/-- `pohozaev_consequences` needs `B > 0` (`N = 1, b = 0, q = 10, A = 1, B = −1, ω = −4,
C = 5`). -/
theorem pohozaev_needs_B :
    (10 : ℝ) * 1 = 2 * 1 + 8 - 2 * 0 ∧ (1 : ℝ) + -4 * -1 - 5 = 0 ∧
      ((1 : ℝ) - 4) / 2 * 1 + 1 / 2 * -4 * -1 - (1 - 0) / 10 * 5 = 0 ∧ ¬ (0 : ℝ) < -4 := by
  norm_num

/-- `scaled_energy_negative` needs `A > 0` and `c > 1`. -/
theorem scaled_needs_A :
    ¬ (1 / 2 * (2 : ℝ) ^ (2 : ℝ) * 0 - (2 : ℝ) ^ (3 : ℝ) / 3 * (3 * 0 / 2) < 0) := by norm_num

theorem scaled_needs_c :
    ¬ (1 / 2 * (1 : ℝ) ^ (2 : ℝ) * 1 - (1 : ℝ) ^ (3 : ℝ) / 3 * (3 * 1 / 2) < 0) := by
  norm_num [Real.one_rpow]

/-- `d4_dilation_positive` needs each of `D > 0`, `γ ≥ 0`, `S ≥ 0`, and `z ≠ 0`. -/
theorem d4_positive_needs_D : ¬ (0 < d4DilationPoly (0 + 0 * 0 / 3) 0 0 1 1) := by
  unfold d4DilationPoly; norm_num

theorem d4_positive_needs_gamma : ¬ (0 < d4DilationPoly (1 + -3 * 1 / 3) 0 0 1 1) := by
  unfold d4DilationPoly; norm_num

theorem d4_positive_needs_S : ¬ (0 < d4DilationPoly (1 + 3 * -1 / 3) 0 0 1 1) := by
  unfold d4DilationPoly; norm_num

theorem d4_positive_needs_z : ¬ (0 < d4DilationPoly (1 + 0 * 0 / 3) 0 0 1 0) := by
  unfold d4DilationPoly; norm_num

/-- `negative_energy_needs_focusing` needs `D > 0`, `S ≥ 0` and its main hypothesis. -/
theorem focusing_needs_D : (-1 : ℝ) + 0 * 0 / 3 < 0 ∧ ¬ (0 : ℝ) < 0 := by norm_num

theorem focusing_needs_S : (1 : ℝ) + 1 * -6 / 3 < 0 ∧ ¬ (1 : ℝ) < 0 := by norm_num

theorem focusing_needs_main : ¬ (0 : ℝ) < 0 := lt_irrefl 0

/-- `dilation_unbounded_below` needs `P < 0`. -/
theorem unbounded_needs_P : ¬ ∃ z > 0, d4DilationPoly 0 0 0 1 z < 0 := by
  rintro ⟨z, _, hz⟩
  unfold d4DilationPoly at hz
  norm_num at hz

/-- `multiplier_fourth_power` needs `R ≠ 0` (to which it is now weakened): `R = 0, r = 1`. -/
theorem multiplier_fourth_needs_R : ¬ ((1 * h (1 / 0)) ^ 4 ≤ (0 : ℝ) ^ 4 * (1 - h (1 / 0))) := by
  unfold h; norm_num

/-! ## CubicQuinticNLS (`prop22_from_identities`, `rescaled_constraints`) -/

theorem prop22_needs_K :
    (0 : ℝ) + 1 * 1 + 3 - 4 = 0 ∧ (0 : ℝ) / 3 + 3 / 3 - 4 / 4 = 0 ∧
      ¬ ((1 : ℝ) = (3 / 0 + 1) / (3 * 1) * 0) := by norm_num

theorem prop22_needs_omega :
    (1 : ℝ) + 0 * 5 + -1 - 0 = 0 ∧ (1 : ℝ) / 3 + -1 / 3 - 0 / 4 = 0 ∧
      ¬ ((5 : ℝ) = (-1 / 1 + 1) / (3 * 0) * 1) := by norm_num

/-- `rescaled_constraints`: `β ≠ 0` alone is not enough (`β = −1` gives `a₂ = L = 0`). -/
theorem rescaled_needs_beta_ne_neg_one :
    ¬ (((1 + -1) / (4 * -1) : ℝ) ^ 2 / (9 * (1 + -1) ^ 2 / (48 * -1)) * -1 = 1 / 3) := by
  norm_num

/-! ## CurvedWire, GPBranch, GreenDressedKoide, HelicalRibbon -/

theorem quasi_units_needs_hbar :
    ¬ (2 * 1 / (0 : ℝ) ^ 2 * (-((0 : ℝ) ^ 2 * 1 ^ 2) / (8 * 1)) = -(1 : ℝ) ^ 2 / 4) := by
  norm_num

theorem quasi_units_needs_m :
    ¬ (2 * 0 / (1 : ℝ) ^ 2 * (-((1 : ℝ) ^ 2 * 1 ^ 2) / (8 * 0)) = -(1 : ℝ) ^ 2 / 4) := by
  norm_num

theorem action_square_needs_r :
    ¬ (1 / 2 * ((0 : ℝ) ^ 2 * 0 ^ 2) + 1 / 4 * (1 - (0 : ℝ) ^ 2) ^ 2 + 1 / 2 * ((0 : ℝ) ^ 2 - 1) * 0 =
      1 / 2 * (0 : ℝ) ^ 2 * (0 - 1 / 2 * ((0 : ℝ)⁻¹ ^ 2 - 1)) ^ 2 +
        (1 / 4 * ((0 : ℝ) ^ 2 - 1) ^ 2 - 1 ^ 2 / 8 * ((0 : ℝ) ^ 2 - 2 + (0 : ℝ)⁻¹ ^ 2))) := by
  norm_num

theorem dark_bright_needs :
    ¬ (2 * (1 : ℝ) ^ 2 * (1 - 1) / (1 - 1 ^ 2) - 1 * (2 * 1 ^ 2 * (1 - 1) / (1 - 1 ^ 2)) =
      2 * 1 ^ 2) := by norm_num

/-- `p_alpha_root` needs `α ≥ −1/8` (to which it is now weakened from `α ≥ 0`): `α = −1`. -/
theorem p_alpha_needs :
    ¬ ((Real.sqrt (1 + 8 * (-1)) - 1) / 2 * ((Real.sqrt (1 + 8 * (-1)) - 1) / 2 + 1) =
      2 * (-1 : ℝ)) := by
  rw [Real.sqrt_eq_zero'.mpr (by norm_num)]
  norm_num

/-- `selfdual_iff_spin_half` needs `β > 0`: `β = −√2`. -/
theorem selfdual_needs_beta : ¬ (1 / (-Real.sqrt 2) ^ 2 = 1 / 2 ↔ -Real.sqrt 2 = Real.sqrt 2) := by
  intro H
  have hs : 0 < Real.sqrt 2 := by positivity
  have := H.mp (by rw [neg_sq, Real.sq_sqrt (by norm_num)])
  linarith

theorem eta_needs :
    ¬ (1 / 3 + (2 / (1 + (-1 : ℝ))) / 6 = 2 / 3 - (-1) / 3 + (-1) ^ 2 / (3 * (1 + (-1 : ℝ)))) := by
  norm_num

/-- `two_M_sq_sub_K` needs `E ≥ 0` (to which it is now weakened from `E > 0`): `E = −1`. -/
theorem two_M_sq_needs_E :
    ¬ (2 * (-(1 : ℝ) * Real.sin (Real.pi / 2) / (2 * Real.sqrt (-1))) ^ 2 - (-(0 : ℝ) ^ 2 / (-1) ^ 2) =
      1 ^ 2 * Real.sin (Real.pi / 2) ^ 2 / (2 * (-1)) + 0 ^ 2 / (-1) ^ 2) := by
  rw [Real.sin_pi_div_two, Real.sqrt_eq_zero'.mpr (by norm_num)]
  norm_num

/-! ## RingSuperfluid, ShadowMemory, SurfaceNematic, SwiftHohenberg, Registry -/

theorem flow_needs_m : ¬ ((0 : ℝ) * (1 * 1 / (0 * 1)) = reMomentum 1 (holonomyIndex 1 0 1 0 1) 1) := by
  unfold reMomentum holonomyIndex; norm_num

theorem memReward_needs_gamma :
    ¬ (Bridges.Correspondence.ShadowMemory.memReward 1 (fun _ => true) 0 2 ≤ 1 / (1 - 1)) := by
  unfold Bridges.Correspondence.ShadowMemory.memReward
  simp [Finset.sum_range_succ]
  norm_num

theorem lengthPenalty_needs_lam :
    ¬ (Bridges.Correspondence.ShadowMemory.lengthPenalty (-2) 2500 -
        Bridges.Correspondence.ShadowMemory.lengthPenalty (-2) 2501 ≥ -2 / 2) := by
  unfold Bridges.Correspondence.ShadowMemory.lengthPenalty
  norm_num

theorem mass_sq_needs_hbar :
    ¬ ((restMass 0 1 (sigma 1 0) * (1 / 0)) ^ 2 =
      Bridges.Correspondence.SurfaceNematic.nematicMassSq 1 0) := by
  unfold restMass Bridges.Correspondence.SurfaceNematic.nematicMassSq; norm_num

theorem mass_sq_needs_c :
    ¬ ((restMass 1 0 (sigma 1 0) * (0 / 1)) ^ 2 =
      Bridges.Correspondence.SurfaceNematic.nematicMassSq 1 0) := by
  unfold restMass Bridges.Correspondence.SurfaceNematic.nematicMassSq; norm_num

theorem sphere_needs_R : ∃ c : ℝ,
    Bridges.Correspondence.SurfaceNematic.nematicMassSq (1 / 0) 0 = c * sigmaDens (1 / 0) 0 ∧
      Bridges.Correspondence.SurfaceNematic.nematicMassSq (1 / 0) (1 / 0) =
        c * sigmaDens (1 / 0) 0 :=
  ⟨0, by unfold Bridges.Correspondence.SurfaceNematic.nematicMassSq sigmaDens; norm_num⟩

/-- `cylinder_mass_is_directrix_rate` needs `R ≥ 0` (to which it is now weakened): `R = −1`. -/
theorem cylinder_needs_R : ¬ (lockRadius (sigma (1 / (-1)) 0) = -1) := by
  unfold lockRadius sigma; norm_num

theorem sh_symbol_needs_mu :
    ¬ (0 < Bridges.Correspondence.SwiftHohenbergDihedral.shSymbol 0 1) := by
  unfold Bridges.Correspondence.SwiftHohenbergDihedral.shSymbol; norm_num

theorem sh_band_needs_mu : ¬ (e12Rate (-1 - 0 : ℝ) 2 1 1 < 0) := by
  unfold e12Rate; norm_num

theorem radii_needs_Y :
    (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧ 0 * 1 ^ 2 / 2 - (1 - 1) * 1 + (-1 : ℝ) < 0 ∧ ¬ (1 : ℝ) < 1 := by
  norm_num

theorem radii_needs_r :
    (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 ∧ 0 * (-1) ^ 2 / 2 - (1 - 2) * (-1) + (0 : ℝ) < 0 ∧
      ¬ (2 : ℝ) < 1 := by
  norm_num

theorem e49_needs_hbar :
    ¬ ((∀ lam : ℝ, gapOmegaSq 1 lam 0 = kgOmegaSq 0 1 lam 1) ↔ (1 : ℝ) ^ 2 = 0 ^ 2 / 1 ^ 4 * 0) := by
  simp [gapOmegaSq, kgOmegaSq]

theorem e49_needs_c :
    ¬ ((∀ lam : ℝ, gapOmegaSq 0 lam 0 = kgOmegaSq 1 0 lam 1) ↔ (1 : ℝ) ^ 2 = 1 ^ 2 / 0 ^ 4 * 0) := by
  simp [gapOmegaSq, kgOmegaSq]

theorem d4_square_needs_gamma :
    ¬ (-(1 / 2) * (1 : ℝ) ^ 2 + 0 / 3 * 1 ^ 3 =
      0 / 3 * 1 * (1 - 3 * 1 / (4 * 0)) ^ 2 - 3 * 1 ^ 2 / (16 * 0) * 1) := by
  norm_num

end Counterexamples.BridgePremises
