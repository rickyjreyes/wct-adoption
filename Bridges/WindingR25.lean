import External.Topology.WindingEngineering
import WCT.Pinned.R25ScaleWinding

namespace Bridges.WindingR25

open External.Topology.WindingEngineering ReleaseProofs.R25

/-- Exact integer-additive correspondence of the reduced slip model and
the R25 closure coordinate; not a theorem about the actual condensate evolution. -/
theorem slip_transport (omega : ℝ) (w d : ℤ) :
    logClosureCoordinate omega (phaseSlip w d) =
      logClosureCoordinate omega w + logClosureCoordinate omega d := by
  exact closure_additive omega w d

end Bridges.WindingR25
