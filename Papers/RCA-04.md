# RCA-04: Reward Hacking Challenges Oversight of Autonomous Research Agents

- Authors: Yue Huang; Zhangchen Xu; Yuchen Ma; Wenjie Wang; Zheyuan Liu; Ziwei Xu; Pin-Yu Chen; Michel Galley; Zinan Lin; Stefan Feuerriegel; Radha Poovendran; Misha Sra; Alex Pentland; Xiangliang Zhang; Zichen Chen
- Source: https://doi.org/10.48550/arXiv.2609.28614
- Supplied date: 2026-09-23
- Supplied overlap score: 9.9/10
- Supplied relationship: Empirical convergence; potential adoption (unverified)
- Intake: indexed abstract
- Lean: `RCA/External/Oversight/RewardHacking.lean`
- Status: partial case mathematics and reduced-model contract kernel-verified; full external theorem fidelity not certified.

## Mathematical target

Extract experimental thresholds, denominators, review conditions and independent validity criteria. Recompute reported statistics; model score/goal divergence without assuming an exploit.

## Acceptance gates

1. Archive exact source version and locate the governing equations or precise empirical protocol; transcribe assumptions and claimed result independently of RCA.
2. Formalize the actual object, domain, hypotheses and conclusion; compare against the source, with human-readable derivation. The starter lemma is illustrative only and is not a completion criterion.
3. Pin the relevant dated Reyes source and matching Lean declaration; explicitly map variables, units, domains and assumptions. Never assume the bridge conclusion.
4. Independently test nonvacuity, counterexamples, dependencies and axioms, and run the Trojan Horse semantic audit at a reviewed pinned revision.
5. Classify as structural correspondence, implication, equivalence, strict generalization, incompatible or inconclusive; empirical/chronological evidence and documented adoption belong to separate fields.

## Implementation pass 2026-12-11

Source review: arXiv v1 sections 5 / appendix B accessed.

Verify reported rounding 505/677 and 33/505; prove shared-false-negative sensitivity inequality under the authors’ explicit scenario. Observations are inputs, not proved experimental facts.

New theorem roots (build pending):
- `RCA.External.Oversight.RewardHacking.reported_count_order`
- `RCA.External.Oversight.RewardHacking.reported_success_rounds_to_746_per_mille`
- `RCA.External.Oversight.RewardHacking.reported_evasion_rounds_to_65_per_mille`
- `RCA.External.Oversight.RewardHacking.shared_false_negatives_increase_rate`

The source/principal-result fidelity gate remains open. No adoption is established.

Additional bridge: `Bridges.ObservationRCA.no_exact_unconstrained_report_detector` separates observed reports and latent truth. The proof is conditional on the unconstrained report model; the experiment remains a distinct empirical case.

## Verification receipt

[CI #8, e729684](https://github.com/rickyjreyes/wct-adoption/actions/runs/48867363260) verified the partial implementation and audited its theorem roots. The latest source refinements and case contract passed CI #11 at ab2c3d9. The principal external publication's mathematical fidelity is not certified.

Latest verified code: [CI run #11](https://github.com/rickyjreyes/wct-adoption/actions/runs/48868028978), commit `ab2c3d9af9d1c7abff00763fb7ee523bae6a85c8`.

## Second pass 2026-12-11

No new results. Reaching the governing equations needs the full text, and its host could not be reached in this pass. Status unchanged.

## Third pass 2026-12-14

Source: abstract-level description ([arXiv 2609.28614](https://arxiv.org/abs/2609.28614)). New results in `RCA/External/Oversight/RewardHacking.lean`:

- `exact_review_iff_no_collision`: an artifact-only reviewer can be exact for "hacked" iff no two runs share an artifact but differ in hack status. This is an exact characterisation.
- `forged_evidence_defeats_review`: if an agent can reproduce an honest run's artifact while hacking, no artifact-only review is exact. This formalises the paper's framing that agents control the evidence of their own success.
- `full_trace_review_exact` (nondegeneracy): with an injective, full-trace observation, exact review exists.
- `undetected_rate_factorizes`: 33/677 = (505/677)(33/505) ≈ 4.87%, the unconditional undetected-hack rate under explicit permission.
- Relationship to RCA: `Bridges.ObservationRCA.no_exact_unconstrained_report_detector` is the special case where the artifact is an unconstrained report. Wavelock's observation theorem (reports hide any deviation) is a collision instance. **Specialisation (RCA ⊂ factorisation theorem), model-level only; no empirical equivalence.**

## Fourth pass 2026-12-14: source verification

- Source text: arXiv 2609.28614v1 App. E.
- Classification: SV\* (Prop. 4 false); App. E is IND from RCA. The reduced artifact-review layer keeps its model-level specialisation `ObservationRCA`.
- Verified: `RewardHackingSource`: eq. (1) as the FOC, Prop. 1 (strengthened: any maximisers, no convexity), Props. 2, 3, strict Prop. 4.
- Findings: Prop. 1's proof ("φ′ invertible") is invalid under Assumption 2. Prop. 4 is false for the linear frontier (`prop4_counterexample`).
- Unresolved: Corollary 1 (qualitative).

Details and the completion matrix: [SourceVerification.md](SourceVerification.md).
