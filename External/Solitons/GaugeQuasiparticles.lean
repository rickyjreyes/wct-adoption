import Mathlib

/-! WCT-05: Quasiparticle modes across soliton transition with density-dependent gauge field
Source: https://doi.org/10.48550/arXiv.2607.29309
Illustrative starter mathematics, NOT a source-faithful formalization or evidence of adoption.
See Papers/WCT-05.md for the exact research obligation.
-/

namespace External.Solitons.GaugeQuasiparticles

noncomputable def gaugeShift (g density momentum : ℝ) : ℝ := momentum - g*density

theorem uncoupled (density momentum : ℝ) : gaugeShift 0 density momentum = momentum := by
  simp [gaugeShift]

end External.Solitons.GaugeQuasiparticles
