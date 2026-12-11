import Mathlib

/-! WCT-05: Quasiparticle modes across soliton transition with density-dependent gauge field
Source: https://doi.org/10.48550/arXiv.2607.29309
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-05.md for the exact research obligation.
-/

namespace External.Solitons.GaugeQuasiparticles

noncomputable def gaugeShift (g density momentum : ℝ) : ℝ := momentum - g*density

theorem uncoupled (density momentum : ℝ) : gaugeShift 0 density momentum = momentum := by
  simp [gaugeShift]

/-- Lattice-density difference, rather than a single-site density alone. -/
noncomputable def linkGauge (g nLeft nRight : ℝ) : ℝ := g*(nRight-nLeft)

theorem link_reverse (g a b : ℝ) : linkGauge g b a = -linkGauge g a b := by
  unfold linkGauge
  ring

theorem link_uniform_density (g n : ℝ) : linkGauge g n n = 0 := by
  simp [linkGauge]

end External.Solitons.GaugeQuasiparticles
