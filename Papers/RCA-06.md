# RCA-06: AgentWorm: Self-Propagating Attacks Across LLM Agent Ecosystems

- Authors: Yihao Zhang; Zeming Wei; Xiaokun Luan; Chengcan Wu; Zhixin Zhang; Jiangrong Wu; Haolin Wu; Huanran Chen; Jun Sun; Meng Sun
- Source: https://doi.org/10.48550/arXiv.2603.15727
- Supplied date: 2026-03-16
- Supplied overlap score: 9.8/10
- Supplied relationship: Empirical convergence; potential adoption (unverified)
- Intake: unverified
- Lean: `RCA/External/Propagation/AgentWorm.lean`
- Status: partial case mathematics and reduced-model contract kernel-verified; full external theorem fidelity not certified.

## Mathematical target

Extract graph threat model and empirical propagation denominators; formalize defensive reachability and isolation without implementing attacks.

## Acceptance gates

1. Archive exact source version and locate the governing equations or precise empirical protocol; transcribe assumptions and claimed result independently of RCA.
2. Formalize the actual object, domain, hypotheses and conclusion; compare against the source, with human-readable derivation. The starter lemma is illustrative only and is not a completion criterion.
3. Pin the relevant dated Reyes source and matching Lean declaration; explicitly map variables, units, domains and assumptions. Never assume the bridge conclusion.
4. Independently test nonvacuity, counterexamples, dependencies and axioms, and run the Trojan Horse semantic audit at a reviewed pinned revision.
5. Classify as structural correspondence, implication, equivalence, strict generalization, incompatible or inconclusive; empirical/chronological evidence and documented adoption belong to separate fields.

## Implementation pass 2026-12-11

Source review: arXiv v1 accessed; title ClawWorm rather than supplied AgentWorm.

Defensive guarded-path invariant, no platform-specific exploit or actual propagation rate formalized; earliest title preserved separately.

New theorem roots (build pending):
- `RCA.External.Propagation.AgentWorm.invariant_along_guarded_path`

The source/principal-result fidelity gate remains open. No adoption is established.

## Verification receipt

[CI #8, e729684](https://github.com/rickyjreyes/wct-adoption/actions/runs/48867363260) verified the partial implementation and audited its theorem roots. The latest source refinements and case contract passed CI #11 at ab2c3d9. The principal external publication's mathematical fidelity is not certified.

Latest verified code: [CI run #11](https://github.com/rickyjreyes/wct-adoption/actions/runs/48868028978), commit `ab2c3d9af9d1c7abff00763fb7ee523bae6a85c8`.

## Second pass 2026-12-11

No new results. Reaching the governing equations needs the full text, and its host could not be reached in this pass. Status unchanged.
