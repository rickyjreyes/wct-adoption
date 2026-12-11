# WCT-06: Engineering the winding number of a toroidal Bose condensate by accelerating dark solitons

- Authors: Xiao-Lin Li; Ming Gong; Yu-Hao Wang; Li-Chen Zhao
- Source: https://doi.org/10.1103/l9b2-pt7r
- Supplied date: 2026-08-24
- Supplied overlap score: 9.7/10
- Supplied relationship: Post-date convergence; potential adoption (unverified)
- Intake: indexed abstract
- Lean: `External/Topology/WindingEngineering.lean`
- Status: partial case mathematics and reduced-model contract kernel-verified; full external theorem fidelity not certified.

## Mathematical target

Formalize winding degree for nonvanishing fields and phase-slip transitions under externally driven soliton motion; identify failure of homotopy invariance at zeros.

## Acceptance gates

1. Archive exact source version and locate the governing equations or precise empirical protocol; transcribe assumptions and claimed result independently of WCT.
2. Formalize the actual object, domain, hypotheses and conclusion; compare against the source, with human-readable derivation. The starter lemma is illustrative only and is not a completion criterion.
3. Pin the relevant dated Reyes source and matching Lean declaration; explicitly map variables, units, domains and assumptions. Never assume the bridge conclusion.
4. Independently test nonvacuity, counterexamples, dependencies and axioms, and run the Trojan Horse semantic audit at a reviewed pinned revision.
5. Classify as structural correspondence, implication, equivalence, strict generalization, incompatible or inconclusive; empirical/chronological evidence and documented adoption belong to separate fields.

## Implementation pass 2026-12-11

Source review: publisher abstract matched.

Integer phase-slip identities and additive map to pinned R25 closure coordinate; no proof of driven condensate dynamics or topological degree.

New theorem roots (build pending):
- `External.Topology.WindingEngineering.reversed_slip_restores`
- `External.Topology.WindingEngineering.change_requires_nonzero_slip`

The source/principal-result fidelity gate remains open. No adoption is established.

## Verification receipt

[CI #8, e729684](https://github.com/rickyjreyes/wct-adoption/actions/runs/48867363260) verified the partial implementation and audited its theorem roots. The latest source refinements and case contract passed CI #11 at ab2c3d9. The principal external publication's mathematical fidelity is not certified.

Latest verified code: [CI run #11](https://github.com/rickyjreyes/wct-adoption/actions/runs/48868028978), commit `ab2c3d9af9d1c7abff00763fb7ee523bae6a85c8`.
