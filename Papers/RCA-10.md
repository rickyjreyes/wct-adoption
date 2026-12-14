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

## Second pass 2026-12-11

Mean-field map of eq. (2) equals tanh(β(m+h)); sharp threshold: unique unbiased fixed point iff β≤1; symmetric nonzero consensus states for β>1; biased fixed points exist for all β,h. Finite-N dynamics, stability and fits remain open.

Bridge/classification: independent: no RCA population/mean-field model; not encompassed.

New theorem roots:
- `RCA.External.Dynamics.CollectiveConformity.meanField_eq_oddLogistic`
- `RCA.External.Dynamics.CollectiveConformity.oddLogistic_eq_tanh`
- `RCA.External.Dynamics.CollectiveConformity.meanField_eq_tanh`
- `RCA.External.Dynamics.CollectiveConformity.oddLogistic_lt_self`
- `RCA.External.Dynamics.CollectiveConformity.lt_oddLogistic_of_small`
- `RCA.External.Dynamics.CollectiveConformity.paramagnetic_unique`
- `RCA.External.Dynamics.CollectiveConformity.ferromagnetic_fixed_point`
- `RCA.External.Dynamics.CollectiveConformity.ferromagnetic_bistability`
- `RCA.External.Dynamics.CollectiveConformity.unique_fixed_point_iff`
- `RCA.External.Dynamics.CollectiveConformity.biased_fixed_point_exists`

Derivations: [second-pass manuscript](SecondPass.md). Full-text access to the external source was unavailable in this pass (host not reachable); the source-fidelity gate remains open.

## Fourth pass 2026-12-14: source verification

- Source text: arXiv 2605.10721v1 Methods E, G.
- Classification: SV; IND.
- Verified: `CollectiveConformitySource`: F′, spinodal conditions, h = artanh(m)/β − m, eq. (5) with sign (`eq5`), attainment, population identity, eq. (6), tipping condition.
- Findings: None (eq. (5) is correct as printed, including its sign).
- Unresolved: Saddle-node non-degeneracy, finite-N dynamics, fits.

Details and the completion matrix: [SourceVerification.md](SourceVerification.md).
