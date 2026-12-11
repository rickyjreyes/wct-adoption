# WCT-02: Emergence of giant vortices under nonlinear rotation with attractive interactions in a toroidal condensate

- Authors: Rony Boral; Swarup K. Sarkar; Matthew Edmonds; Paulsamy Muruganandam; Pankaj Kumar Mishra
- Source: https://doi.org/10.48550/arXiv.2607.19840
- Supplied date: 2026-07
- Supplied overlap score: 9.8/10
- Supplied relationship: Post-date convergence; potential adoption (unverified)
- Intake: unverified
- Lean: `External/Topology/GiantVortices.lean`
- Status: partial case mathematics and reduced-model contract kernel-verified; full external theorem fidelity not certified.

## Mathematical target

Extract rotating Gross–Pitaevskii energy and boundary conditions, compare energies of winding sectors, and distinguish imposed rotation from spontaneous WCT confinement.

## Acceptance gates

1. Archive exact source version and locate the governing equations or precise empirical protocol; transcribe assumptions and claimed result independently of WCT.
2. Formalize the actual object, domain, hypotheses and conclusion; compare against the source, with human-readable derivation. The starter lemma is illustrative only and is not a completion criterion.
3. Pin the relevant dated Reyes source and matching Lean declaration; explicitly map variables, units, domains and assumptions. Never assume the bridge conclusion.
4. Independently test nonvacuity, counterexamples, dependencies and axioms, and run the Trojan Horse semantic audit at a reviewed pinned revision.
5. Classify as structural correspondence, implication, equivalence, strict generalization, incompatible or inconclusive; empirical/chronological evidence and documented adoption belong to separate fields.

## Implementation pass 2026-12-11

Source review: abstract matched.

Exact adjacent-sector energy difference in reduced quadratic energy; no vortex transition or BdG stability proved.

New theorem roots (build pending):
- `External.Topology.GiantVortices.adjacent_energy_difference`
- `External.Topology.GiantVortices.adjacent_preferred`

The source/principal-result fidelity gate remains open. No adoption is established.

## Verification receipt

[CI #8, e729684](https://github.com/rickyjreyes/wct-adoption/actions/runs/48867363260) verified the partial implementation and audited its theorem roots. The latest source refinements and case contract passed CI #11 at ab2c3d9. The principal external publication's mathematical fidelity is not certified.

Latest verified code: [CI run #11](https://github.com/rickyjreyes/wct-adoption/actions/runs/48868028978), commit `ab2c3d9af9d1c7abff00763fb7ee523bae6a85c8`.
