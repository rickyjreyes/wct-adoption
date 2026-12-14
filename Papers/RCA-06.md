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

## Third pass 2026-12-14

Title correction: the arXiv record 2603.15727 is titled **"ClawWorm: Self-Propagating Attacks Across LLM Agent Ecosystems"** ([arXiv](https://arxiv.org/abs/2603.15727), [project page](https://clawworm.github.io)). It targets OpenClaw. The earlier "AgentWorm" label was not the source title.

New results in `RCA/External/Propagation/AgentWorm.lean` (reduced model):
- `infection_persists`: persistent configuration makes infection monotone.
- `eventually_infected_iff_reachable`: an agent is eventually infected iff it is reachable from a seed along unblocked messaging edges.
- `one_message_complete_graph`: on a complete peer graph, one seed infects everyone in one round.
- `contained_in_closed_region` and `guarded_messaging_contains`: containment by closed regions, specialising the first-pass `invariant_along_guarded_path`.
- `volatile_restart_clears` (counterexample) and `persistent_restart_refires`: persistence of the planted configuration is necessary for re-firing on restart.
- `reported_trial_arithmetic`: 36 cells × 50 = 1,800 trials, and an ASR of 0.85 corresponds to 1,530 successes. The 1,800-trial and 3×3×4 breakdown is from a search snippet of the project page; 0.85 is confirmed on arXiv.
- Not modelled: the reported semantic degradation of payloads over multiple hops.
- Relationship to RCA: the Wavelock latch kernel's credential-bound transitions play the role of `authorized` edges. `guarded_messaging_contains` is the propagation analogue of RCA's credential requirement (`Bridges.LatchRTW.kernel_reset_needs_credential`). **Analogy, not a proved bridge.**

## Fourth pass 2026-12-14: source verification

- Source text: arXiv 2603.15727v1/v2 (title ClawWorm).
- Classification: RM.
- Verified: Algorithm 1 and the three-condition infection definition were read; there are no equations.
- Findings: The reachability model equals Algorithm 1 Phase III only with certain per-hop success (the source's ASR is 64.5 %).
- Unresolved: The source specifies no stochastic model.

Details and the completion matrix: [SourceVerification.md](SourceVerification.md).
