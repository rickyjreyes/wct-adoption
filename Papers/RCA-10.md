# RCA-10: Conformity Generates Collective Misalignment in AI Agents Societies

- Authors: Giordano De Marzo; Alessandro Bellina; Claudio Castellano; Viola Priesemann; David Garcia
- Source: https://doi.org/10.48550/arXiv.2605.10721
- Supplied date: 2026-05-11
- Supplied overlap score: 9.8/10
- Supplied relationship: Empirical convergence; potential adoption (unverified)
- Intake: indexed abstract
- Lean: `RCA/External/Dynamics/CollectiveConformity.lean`
- Status: partial case mathematics and reduced-model contract kernel-verified; full external theorem fidelity not certified.

## Mathematical target

Extract majority influence and intrinsic bias equations, equilibria and tipping conditions; compare RCA collective instability without inferring universal behavior.

## Acceptance gates

1. Archive exact source version and locate the governing equations or precise empirical protocol; transcribe assumptions and claimed result independently of RCA.
2. Formalize the actual object, domain, hypotheses and conclusion; compare against the source, with human-readable derivation. The starter lemma is illustrative only and is not a completion criterion.
3. Pin the relevant dated Reyes source and matching Lean declaration; explicitly map variables, units, domains and assumptions. Never assume the bridge conclusion.
4. Independently test nonvacuity, counterexamples, dependencies and axioms, and run the Trojan Horse semantic audit at a reviewed pinned revision.
5. Classify as structural correspondence, implication, equivalence, strict generalization, incompatible or inconclusive; empirical/chronological evidence and documented adoption belong to separate fields.

## Implementation pass 2026-12-11

Source review: arXiv v1 section II.2 eq. (2) accessed.

Logistic form of Curie–Weiss transition function, probability bounds and zero-majority-force unbiased mean. Bistability, spinodal and experimental fits unresolved.

New theorem roots (build pending):
- `RCA.External.Dynamics.CollectiveConformity.probability_strictly_between`
- `RCA.External.Dynamics.CollectiveConformity.zero_majority_force`
- `RCA.External.Dynamics.CollectiveConformity.zero_force_mean`

The source/principal-result fidelity gate remains open. No adoption is established.

### Additional source-targeted results

Added the algebraic spinodal amplitude equation from IV.5, conditional on the critical derivative equation; derivative and sufficiency remain open.

- `RCA.External.Dynamics.CollectiveConformity.spinodal_amplitude_squared`

## Verification receipt

[CI #8, e729684](https://github.com/rickyjreyes/wct-adoption/actions/runs/48867363260) verified the partial implementation and audited its theorem roots. The latest source refinements and case contract passed CI #11 at ab2c3d9. The principal external publication's mathematical fidelity is not certified.

Latest verified code: [CI run #11](https://github.com/rickyjreyes/wct-adoption/actions/runs/48868028978), commit `ab2c3d9af9d1c7abff00763fb7ee523bae6a85c8`.
