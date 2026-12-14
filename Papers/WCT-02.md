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

## Second pass 2026-12-11

Exact ground-state winding selection rule for the reduced sector energy (nearest integer to b/2a), existence, and necessity of a>0. Bridge Bridges.LockingWinding: the discretised Reyes E3/E4 locking minimum is the same quadratic sector energy; the selection rules are equivalent under the unjustified identification Σσ = πb/a. Nonlinear Gross–Pitaevskii dynamics remain open.

Bridge/classification: reduced selection-rule equivalence under explicit parameter identification (Bridges.LockingWinding).

New theorem roots:
- `External.Topology.GiantVortices.nearest_integer_iff`
- `External.Topology.GiantVortices.sectorEnergy_complete_square`
- `External.Topology.GiantVortices.ground_winding_iff`
- `External.Topology.GiantVortices.ground_winding_exists`
- `External.Topology.GiantVortices.no_ground_winding_of_neg`

Derivations: [second-pass manuscript](SecondPass.md). Full-text access to the external source was unavailable in this pass (host not reachable); the source-fidelity gate remains open.

## Fourth pass 2026-12-14: source verification

- Source text: arXiv 2607.19840v1.
- Classification: SV\* (eq. 16 corrected); RM `sectorEnergy`; CB `LockingWinding` under Σσ = πb/a.
- Verified: `GiantVorticesSource`: eqs. (11)–(14), eq. (12) as the exact first variation, eq. (13) root branch, eq. (14) turning points, eq. (16).
- Findings: Eq. (16): only "+" gives R*² > 0 for 0 ≤ Ω < 1, ν ≠ 0 (`eq16_unique_positive_branch`).
- Unresolved: GP dynamics, normalisation (15), Bogoliubov eqs. (18)–(29).

Details and the completion matrix: [SourceVerification.md](SourceVerification.md).
