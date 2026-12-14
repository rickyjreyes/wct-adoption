# WCT-03: Photon trapping in a time cavity flying at the speed of light

- Authors: Ihar Babushkin; Oliver Melchert; Uwe Morgner; Ayhan Demircan
- Source: https://doi.org/10.1038/s41467-026-77059-1
- Supplied date: 2026-08-29
- Supplied overlap score: 9.8/10
- Supplied relationship: Post-date convergence; potential adoption (unverified)
- Intake: indexed abstract
- Lean: `External/Photonics/TimeCavity.lean`
- Status: partial case mathematics and reduced-model contract kernel-verified; full external theorem fidelity not certified.

## Mathematical target

Recover the moving-frame wave operator, pump dependence, boundary conditions and leakage criterion; compare localized eigenmodes with WCT without treating the pump as self-induced.

## Acceptance gates

1. Archive exact source version and locate the governing equations or precise empirical protocol; transcribe assumptions and claimed result independently of WCT.
2. Formalize the actual object, domain, hypotheses and conclusion; compare against the source, with human-readable derivation. The starter lemma is illustrative only and is not a completion criterion.
3. Pin the relevant dated Reyes source and matching Lean declaration; explicitly map variables, units, domains and assumptions. Never assume the bridge conclusion.
4. Independently test nonvacuity, counterexamples, dependencies and axioms, and run the Trojan Horse semantic audit at a reviewed pinned revision.
5. Classify as structural correspondence, implication, equivalence, strict generalization, incompatible or inconclusive; empirical/chronological evidence and documented adoption belong to separate fields.

## Implementation pass 2026-12-11

Source review: publisher text indexed; full operator not retrieved.

Moving potential identity and relative velocity formula only; leakage, spectrum and time-bandwidth claims unresolved.

New theorem roots (build pending):
- `External.Photonics.TimeCavity.potential_comoving`
- `External.Photonics.TimeCavity.relative_motion`

The source/principal-result fidelity gate remains open. No adoption is established.

## Verification receipt

[CI #8, e729684](https://github.com/rickyjreyes/wct-adoption/actions/runs/48867363260) verified the partial implementation and audited its theorem roots. The latest source refinements and case contract passed CI #11 at ab2c3d9. The principal external publication's mathematical fidelity is not certified.

Latest verified code: [CI run #11](https://github.com/rickyjreyes/wct-adoption/actions/runs/48868028978), commit `ab2c3d9af9d1c7abff00763fb7ee523bae6a85c8`.

## Second pass 2026-12-11

Phase continuity on a moving boundary is equivalent to invariance of ω−vk; frequency-conversion law; luminal degeneracy (n₂v=c forces zero incident comoving frequency). Assumption c≠0 eliminated. Full Maxwell model and trapping time remain open.

Bridge/classification: not established.

New theorem roots:
- `External.Photonics.TimeCavity.phase_matching_invariant`
- `External.Photonics.TimeCavity.phase_matching_iff`
- `External.Photonics.TimeCavity.frequency_conversion`
- `External.Photonics.TimeCavity.luminal_blocks_transmission`
- `External.Photonics.TimeCavity.conversion_nonvacuous`

Derivations: [second-pass manuscript](SecondPass.md). Full-text access to the external source was unavailable in this pass (host not reachable); the source-fidelity gate remains open.

## Fourth pass 2026-12-14: source verification

- Source text: not retrieved (publisher and preprint hosts unreachable).
- Classification: BLK; RM only.
- Verified: none
- Findings: none
- Unresolved: Full operator and principal result; nothing was transcribed and no equations were invented.

Details and the completion matrix: [SourceVerification.md](SourceVerification.md).
