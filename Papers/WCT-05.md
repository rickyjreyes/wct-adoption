# WCT-05: Quasiparticle modes across soliton transition with density-dependent gauge field

- Authors: Poorava Kumar Meena; Kuldeep Suthar
- Source: https://doi.org/10.48550/arXiv.2607.29309
- Supplied date: 2026-07
- Supplied overlap score: 9.7/10
- Supplied relationship: Post-date convergence; potential adoption (unverified)
- Intake: unverified
- Lean: `External/Solitons/GaugeQuasiparticles.lean`
- Status: partial case mathematics and reduced-model contract kernel-verified; full external theorem fidelity not certified.

## Mathematical target

Extract density-dependent gauge coupling and Bogoliubov linearization; test stability spectra across the soliton transition.

## Acceptance gates

1. Archive exact source version and locate the governing equations or precise empirical protocol; transcribe assumptions and claimed result independently of WCT.
2. Formalize the actual object, domain, hypotheses and conclusion; compare against the source, with human-readable derivation. The starter lemma is illustrative only and is not a completion criterion.
3. Pin the relevant dated Reyes source and matching Lean declaration; explicitly map variables, units, domains and assumptions. Never assume the bridge conclusion.
4. Independently test nonvacuity, counterexamples, dependencies and axioms, and run the Trojan Horse semantic audit at a reviewed pinned revision.
5. Classify as structural correspondence, implication, equivalence, strict generalization, incompatible or inconclusive; empirical/chronological evidence and documented adoption belong to separate fields.

## Implementation pass 2026-12-11

Source review: abstract matched; longer indexed title.

Reversal and uniform-density identities for linear density-difference proxy; discrete tunneling and BdG modes unresolved.

New theorem roots (build pending):
- `External.Solitons.GaugeQuasiparticles.link_reverse`
- `External.Solitons.GaugeQuasiparticles.link_uniform_density`

The source/principal-result fidelity gate remains open. No adoption is established.

## Verification receipt

[CI #8, e729684](https://github.com/rickyjreyes/wct-adoption/actions/runs/48867363260) verified the partial implementation and audited its theorem roots. The latest source refinements and case contract passed CI #11 at ab2c3d9. The principal external publication's mathematical fidelity is not certified.

Latest verified code: [CI run #11](https://github.com/rickyjreyes/wct-adoption/actions/runs/48868028978), commit `ab2c3d9af9d1c7abff00763fb7ee523bae6a85c8`.

## Second pass 2026-12-11

No new results: full-text equations not retrievable in this pass.

Bridge/classification: not established.

Derivations: [second-pass manuscript](SecondPass.md). Full-text access to the external source was unavailable in this pass (host not reachable); the source-fidelity gate remains open.
