import Mathlib

/-! WCT-06: Engineering the winding number of a toroidal Bose condensate by accelerating dark solitons
Source: https://doi.org/10.1103/l9b2-pt7r
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-06.md for the exact research obligation.
-/

namespace External.Topology.WindingEngineering

def phaseSlip (w slip : ℤ) : ℤ := w + slip

theorem compose_slips (w a b : ℤ) : phaseSlip (phaseSlip w a) b = phaseSlip w (a+b) := by
  simp [phaseSlip, add_assoc]

theorem reversed_slip_restores (w d : ℤ) :
    phaseSlip (phaseSlip w d) (-d) = w := by
  simp [phaseSlip, add_assoc]

theorem change_requires_nonzero_slip (w d : ℤ) :
    phaseSlip w d ≠ w ↔ d ≠ 0 := by
  unfold phaseSlip
  omega

end External.Topology.WindingEngineering
