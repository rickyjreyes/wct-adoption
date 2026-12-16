import Mathlib
import WCT.Registry
import WCT.Pinned.WCTLeanCore
import Bridges.Correspondence.SwiftHohenbergDihedral

/-! # Registry fidelity: transcriptions against the Reyes Lean code

`WCT.Registry` transcribes Reyes corpus items from the equation list and papers. This module
checks each transcription that has a Lean counterpart in the Reyes repositories against
pinned verbatim copies (`WCT.Pinned.WCTLeanCore`). It then transfers the Reyes theorems to the
external objects that were bridged through the registry.

Fidelity results:

| registry | Reyes Lean | relation |
|---|---|---|
| `e12Rate` (over ℝ) | `WCTLean.quarticGrowthSymbol` | definitional |
| `helixKappa`, `helixTau` | `WCTLean.helixCurvature`, `helixTorsion` | definitional |
| `bandGreen r a (k⋆²) (k²)` | `WCTLean.bandGreenKernel r a k k⋆` | definitional, after `y = k²` |
| `d4DilationPoly P B k M (λ²)` | `WCTLean.D4.dilationEnergy P B (k⁴M) λ` | `z = λ²` |
| `d4Energy` under dilation | `WCTLean.D4.dilation_polynomial` | ring identity |
| `covDeriv 0 ħ 0 m Ω χ'` | `ReyesMath.covariantGradient Ω m χ` | specialisation `q = A = 0` |

These checks are the source-fidelity requirement of the audit protocol: a bridge through
the registry is only as good as the transcription. Each check here passed, and none needed
an adjustment. Transfer results: `sh_selected_shell_from_reyes` (the Swift–Hohenberg linear
symbol, WCT-#4 / SwiftHohenbergDihedral) obtains its maximum and selected shell from the
Reyes E12 theorem; `helix_scale_from_reyes` transfers the Reyes helix identity to the registry
helix used by TorsionWaveguide and HelicalRibbon. -/

namespace Bridges.Correspondence.RegistryFidelity

open WCT.Registry

/-! ### Fidelity -/

theorem e12Rate_eq (r a b k : ℝ) : e12Rate r a b k = WCTLean.quarticGrowthSymbol r a b k := by
  unfold e12Rate WCTLean.quarticGrowthSymbol; ring

theorem helixKappa_eq (r b : ℝ) : helixKappa r b = WCTLean.helixCurvature r b := rfl

theorem helixTau_eq (r b : ℝ) : helixTau r b = WCTLean.helixTorsion r b := rfl

theorem bandGreen_eq (r a k kStar : ℝ) :
    bandGreen r a (kStar ^ 2) (k ^ 2) = WCTLean.bandGreenKernel r a k kStar := rfl

theorem d4DilationPoly_eq (P B k M lam : ℝ) :
    d4DilationPoly P B k M (lam ^ 2) = WCTLean.D4.dilationEnergy P B (k ^ 4 * M) lam := by
  unfold d4DilationPoly WCTLean.D4.dilationEnergy
  ring

/-- The registry D4 energy, evaluated on the dilation scalings `D λ⁴, K λ², Q λ², S λ⁴`
(mass `M` fixed), is the Reyes dilation polynomial. -/
theorem d4Energy_dilation (k β γ M D K Q S lam : ℝ) :
    d4Energy k β γ M (lam ^ 4 * D) (lam ^ 2 * K) (lam ^ 2 * Q) (lam ^ 4 * S) =
      WCTLean.D4.dilationEnergy (D + γ * S / 3) (2 * k ^ 2 * K + β * Q / 2) (k ^ 4 * M) lam := by
  rw [← WCTLean.D4.dilation_polynomial]
  unfold d4Energy
  ring

theorem covDeriv_eq (hbar : ℝ) (Ω : ℝ → ℝ) (m : ℤ) (χ : ℝ → ℝ) (s : ℝ) :
    covDeriv 0 hbar 0 m (Ω s) (deriv χ s) = ReyesMath.covariantGradient Ω m χ s := by
  unfold covDeriv ReyesMath.covariantGradient
  simp

/-! ### Transfer -/

/-- The Swift–Hohenberg linear growth `−((1 − k²)² + μ)` attains its maximum `−μ` exactly on
the shell `k² = 1`. This is obtained from the Reyes E12 completed square
(`WCTLean.quarticGrowthSymbol_completedSquare`) through `sh_linear_is_e12`. -/
theorem sh_selected_shell_from_reyes (μ k : ℝ) :
    -SwiftHohenbergDihedral.shSymbol μ k = -μ - (k ^ 2 - 1) ^ 2 ∧
      (-SwiftHohenbergDihedral.shSymbol μ k ≤ -μ) ∧
      (-SwiftHohenbergDihedral.shSymbol μ k = -μ ↔ k ^ 2 = 1) := by
  have h : -SwiftHohenbergDihedral.shSymbol μ k = -μ - (k ^ 2 - 1) ^ 2 := by
    rw [SwiftHohenbergDihedral.sh_linear_is_e12, e12Rate_eq,
      WCTLean.quarticGrowthSymbol_completedSquare _ _ _ _ one_ne_zero]
    ring
  refine ⟨h, ?_, ?_⟩
  · rw [h]; nlinarith [sq_nonneg (k ^ 2 - 1)]
  · rw [h]
    constructor
    · intro he
      have : (k ^ 2 - 1) ^ 2 = 0 := by linarith
      have := pow_eq_zero_iff (n := 2) two_ne_zero |>.mp this
      linarith
    · intro hk; rw [hk]; ring

/-- The Reyes selected squared wavenumber of the SH symbol in E12 form is `1`. -/
theorem sh_selectedWavenumberSq : WCTLean.selectedWavenumberSq 2 1 = 1 := by
  unfold WCTLean.selectedWavenumberSq; norm_num

/-- The Reyes helix identity `κ² + τ² = 1/(r² + b²)`, for the registry helix. -/
theorem helix_scale_from_reyes (r b : ℝ) (h : r ^ 2 + b ^ 2 ≠ 0) :
    helixKappa r b ^ 2 + helixTau r b ^ 2 = 1 / (r ^ 2 + b ^ 2) := by
  rw [helixKappa_eq, helixTau_eq]
  exact WCTLean.helixCurvatureSq_add_torsionSq r b h

/-- The Reyes D4 lower bound, for the registry dilation polynomial: for `P > 0`,
`d4DilationPoly P B k M z ≥ k⁴M − B²/(4P)` on `z = λ² ≥ 0`. -/
theorem d4_lower_from_reyes (P B k M lam : ℝ) (hP : 0 < P) :
    k ^ 4 * M - B ^ 2 / (4 * P) ≤ d4DilationPoly P B k M (lam ^ 2) := by
  rw [d4DilationPoly_eq]
  exact WCTLean.D4.dilation_lower_bound P B (k ^ 4 * M) lam hP

/-- The E58 band Green kernel is positive for `r > 0`, `a ≥ 0` (Reyes
`bandGreenDenominator_pos`), in registry variables. -/
theorem bandGreen_pos (r a k kStar : ℝ) (hr : 0 < r) (ha : 0 ≤ a) :
    0 < bandGreen r a (kStar ^ 2) (k ^ 2) := by
  rw [bandGreen_eq]
  unfold WCTLean.bandGreenKernel
  exact one_div_pos.mpr (WCTLean.bandGreenDenominator_pos r a k kStar hr ha)

end Bridges.Correspondence.RegistryFidelity
