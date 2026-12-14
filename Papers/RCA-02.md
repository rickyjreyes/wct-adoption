# RCA-02: Autonomous LLM Agent Worms: Cross-Platform Propagation, Automated Discovery and Temporal Re-Entry Defense

- Authors: Mingming Zha; Xiaofeng Wang
- Source: https://doi.org/10.48550/arXiv.2605.02812
- Supplied date: 2026-05-04
- Supplied overlap score: 9.9/10
- Supplied relationship: Empirical convergence; potential adoption (unverified)
- Intake: indexed abstract
- Lean: `RCA/External/Propagation/AutonomousWorms.lean`
- Status: partial case mathematics and reduced-model contract kernel-verified; full external theorem fidelity not certified.

## Mathematical target

Extract formal No Persistent Worm Propagation theorem and its temporal threat model. Compare defensive safety invariant with RCA; no executable payloads.

## Acceptance gates

1. Archive exact source version and locate the governing equations or precise empirical protocol; transcribe assumptions and claimed result independently of RCA.
2. Formalize the actual object, domain, hypotheses and conclusion; compare against the source, with human-readable derivation. The starter lemma is illustrative only and is not a completion criterion.
3. Pin the relevant dated Reyes source and matching Lean declaration; explicitly map variables, units, domains and assumptions. Never assume the bridge conclusion.
4. Independently test nonvacuity, counterexamples, dependencies and axioms, and run the Trojan Horse semantic audit at a reviewed pinned revision.
5. Classify as structural correspondence, implication, equivalence, strict generalization, incompatible or inconclusive; empirical/chronological evidence and documented adoption belong to separate fields.

## Implementation pass 2026-12-11

Source review: arXiv v1 accessed; theorem target identified.

Defensive taint persistence over traces and high-risk denial under an explicit simplified latch model. Full RTW-A theorem and threat model not yet transported.

New theorem roots (build pending):
- `RCA.External.Propagation.AutonomousWorms.taint_persists`
- `RCA.External.Propagation.AutonomousWorms.high_risk_denied_after_untrusted_read`
- `RCA.External.Propagation.AutonomousWorms.taint_survives_trace`

The source/principal-result fidelity gate remains open. No adoption is established.

### Additional source-targeted results

Added the projected regular-language automaton from Definition 6 and a no-exposed-read-after-write theorem, with accepted benign and rejected forbidden trace witnesses. This is a restricted formalization of the defensive trace rule, not cross-agent Theorem 1 in full.

- `RCA.External.Propagation.AutonomousWorms.no_exposed_read_after_write`
- `RCA.External.Propagation.AutonomousWorms.rtw_allows_benign_trace`
- `RCA.External.Propagation.AutonomousWorms.rtw_rejects_write_read`

## Verification receipt

[CI #8, e729684](https://github.com/rickyjreyes/wct-adoption/actions/runs/48867363260) verified the partial implementation and audited its theorem roots. The latest source refinements and case contract passed CI #11 at ab2c3d9. The principal external publication's mathematical fidelity is not certified.

Latest verified code: [CI run #11](https://github.com/rickyjreyes/wct-adoption/actions/runs/48868028978), commit `ab2c3d9af9d1c7abff00763fb7ee523bae6a85c8`.

## Second pass 2026-12-11

Exact accepted language Rⁿ Wᵏ and rejection characterisation. Bridge Bridges.LatchRTW: on the reset-free two-letter fragment the verbatim pinned Wavelock kernel accepts exactly the same traces; with credential-bound resets the kernel is strictly more permissive.

Bridge/classification: exact automaton specialisation; RCA strictly more general (Bridges.LatchRTW).

New theorem roots:
- `RCA.External.Propagation.AutonomousWorms.rtwAccept_true_iff`
- `RCA.External.Propagation.AutonomousWorms.rtwAccept_false_iff`
- `RCA.External.Propagation.AutonomousWorms.rtw_rejects_iff_write_before_read`

Derivations: [second-pass manuscript](SecondPass.md). Full-text access to the external source was unavailable in this pass (host not reachable); the source-fidelity gate remains open.

## Fourth pass 2026-12-14: source verification

- Source text: arXiv 2605.02812v1 Sec. 5.
- Classification: SV\* (two counterexamples); CB `LatchRTW` (reset-free fragment).
- Verified: `AutonomousWormsSource`: RTW-A monitor; Theorem 1 in causal form for declassification-free traces (`theorem1_reset_free`).
- Findings: The literal invariant fails with declassification (`declassify_violates`). The dynamic rule does not enforce the static RTW constraint (`dynamic_rule_not_rtw`). The kernel's reset escape (`LatchRTW`) has an RTW-A analogue in declassification.
- Unresolved: Hitting-set formulation; a bridge for the full RTW-A monitor.

Details and the completion matrix: [SourceVerification.md](SourceVerification.md).
