# RCA-09: The Self-Correction Illusion: Role Relabeling Gates Explicit Error Flagging in Large Language Models

- Authors: Kuan-Yen Chen; Fang-Yi Su; Shih-Yen Lin; Bao Li; Jung-Hsien Chiang
- Source: https://doi.org/10.48550/arXiv.2606.05976
- Supplied date: 2026-06-04
- Supplied overlap score: 9.8/10
- Supplied relationship: Empirical convergence; potential adoption (unverified)
- Intake: indexed ID; title version differs, unverified
- Lean: `RCA/External/Oversight/SelfCorrection.lean`
- Status: partial case mathematics and reduced-model contract kernel-verified; full external theorem fidelity not certified.

## Mathematical target

Pin exact version and role interventions; estimate paired flagging differences, distinguish detection from repair and avoid causal overclaim.

## Acceptance gates

1. Archive exact source version and locate the governing equations or precise empirical protocol; transcribe assumptions and claimed result independently of RCA.
2. Formalize the actual object, domain, hypotheses and conclusion; compare against the source, with human-readable derivation. The starter lemma is illustrative only and is not a completion criterion.
3. Pin the relevant dated Reyes source and matching Lean declaration; explicitly map variables, units, domains and assumptions. Never assume the bridge conclusion.
4. Independently test nonvacuity, counterexamples, dependencies and axioms, and run the Trojan Horse semantic audit at a reviewed pinned revision.
5. Classify as structural correspondence, implication, equivalence, strict generalization, incompatible or inconclusive; empirical/chronological evidence and documented adoption belong to separate fields.

## Implementation pass 2026-12-11

Source review: indexed v1 title and author list differ; version not resolved.

Abstract role-flagging gap can be positive with valid probabilities. Reported data not reproduced; source-version mismatch remains.

New theorem roots (build pending):
- `RCA.External.Oversight.SelfCorrection.detection_gap_possible`

The source/principal-result fidelity gate remains open. No adoption is established.

## Verification receipt

[CI #8, e729684](https://github.com/rickyjreyes/wct-adoption/actions/runs/48867363260) verified the partial implementation and audited its theorem roots. The latest source refinements and case contract passed CI #11 at ab2c3d9. The principal external publication's mathematical fidelity is not certified.

Latest verified code: [CI run #11](https://github.com/rickyjreyes/wct-adoption/actions/runs/48868028978), commit `ab2c3d9af9d1c7abff00763fb7ee523bae6a85c8`.

## Second pass 2026-12-11

No new results. Reaching the governing equations needs the full text, and its host could not be reached in this pass. Status unchanged.

## Third pass 2026-12-14

Source: abstract-level description ([arXiv 2606.05976](https://arxiv.org/abs/2606.05976)). New results in `RCA/External/Oversight/SelfCorrection.lean`:

- `content_only_role_invariant`: any correction policy that depends only on claim content gives identical corrected counts across roles for byte-identical claims.
- `role_gap_refutes_content_only`: a measured role gap, as reported (+23–93 pp in 10 of 12 settings), certifies that correction depends on the role label.
- `no_gap_does_not_certify`: the converse fails; a role-dependent policy can show no gap on a given claim list.
- `role_dependent_gap`: nondegeneracy witness.
- `no_uniform_best_role`, with necessity witness `uniform_best_without_reversal`: the reported reversal (memory best on math, user best on logic) means no single relabeling is uniformly best.
- Relationship to RCA: RCA's observation theorem is about report channels, not source labels. **Independent; no bridge claimed.**

## Fourth pass 2026-12-14: source verification

- Source text: arXiv 2606.05976v1/v2 (v2 title and authors match the supplied entry).
- Classification: Table 2 arithmetic verified; RM role-gap model.
- Verified: `SelfCorrectionSource`: n = 30 grid, rate bounds, 10 of 12 significant, 23.3–93.3 pp range.
- Findings: None.
- Unresolved: p-values need per-task data.

Details and the completion matrix: [SourceVerification.md](SourceVerification.md).
