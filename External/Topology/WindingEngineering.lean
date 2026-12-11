import Mathlib

/-! WCT-06: Engineering the winding number of a toroidal Bose condensate by accelerating dark solitons
Source: https://doi.org/10.1103/l9b2-pt7r
Illustrative starter mathematics, NOT a source-faithful formalization or evidence of adoption.
See Papers/WCT-06.md for the exact research obligation.
-/

namespace External.Topology.WindingEngineering

def phaseSlip (w slip : ℤ) : ℤ := w + slip

theorem compose_slips (w a b : ℤ) : phaseSlip (phaseSlip w a) b = phaseSlip w (a+b) := by
  simp [phaseSlip, add_assoc]

end External.Topology.WindingEngineering
