# RCA-08: Evolutionary Safety of Recursive Self-Improving AI: Taxonomy, Risk Discovery, and Evaluation

- Authors: Chang Gong; Jingping Bi; Di Yao; Xinjian Liang; Chao Xiang; Ruijie Guo
- Source: https://doi.org/10.48550/arXiv.2609.31186
- Supplied date: 2026-09
- Supplied overlap score: 9.8/10
- Supplied relationship: Post-date convergence; potential adoption (unverified)
- Intake: indexed abstract
- Lean: `RCA/External/Dynamics/EvolutionarySafety.lean`
- Status: partial case mathematics and reduced-model contract kernel-verified; full external theorem fidelity not certified.

## Mathematical target

Extract state and update taxonomy; compare safety preservation across trajectories and lineages against RCA, with explicit stability assumptions.

## Acceptance gates

1. Archive exact source version and locate the governing equations or precise empirical protocol; transcribe assumptions and claimed result independently of RCA.
2. Formalize the actual object, domain, hypotheses and conclusion; compare against the source, with human-readable derivation. The starter lemma is illustrative only and is not a completion criterion.
3. Pin the relevant dated Reyes source and matching Lean declaration; explicitly map variables, units, domains and assumptions. Never assume the bridge conclusion.
4. Independently test nonvacuity, counterexamples, dependencies and axioms, and run the Trojan Horse semantic audit at a reviewed pinned revision.
5. Classify as structural correspondence, implication, equivalence, strict generalization, incompatible or inconclusive; empirical/chronological evidence and documented adoption belong to separate fields.

## Implementation pass 2026-12-11

Source review: abstract matched.

If a recursively evolved state loses a property, global one-step preservation is false. Taxonomy and evaluation data unresolved.

New theorem roots (build pending):
- `RCA.External.Dynamics.EvolutionarySafety.loss_refutes_global_preservation`

The source/principal-result fidelity gate remains open. No adoption is established.

## Verification receipt

[CI #8, e729684](https://github.com/rickyjreyes/wct-adoption/actions/runs/48867363260) verified the partial implementation and audited its theorem roots. The latest source refinements and case contract passed CI #11 at ab2c3d9. The principal external publication's mathematical fidelity is not certified.

Latest verified code: [CI run #11](https://github.com/rickyjreyes/wct-adoption/actions/runs/48868028978), commit `ab2c3d9af9d1c7abff00763fb7ee523bae6a85c8`.

## Second pass 2026-12-11

Reduced compounding-risk model: geometric survival bound and decay to zero under uniform per-generation risk; counterexample without uniform risk. Correspondence to Wavelock step_detector_evaded is candidate only.

Bridge/classification: candidate only.

New theorem roots:
- `RCA.External.Dynamics.EvolutionarySafety.survival_geometric_bound`
- `RCA.External.Dynamics.EvolutionarySafety.survival_tends_to_zero`
- `RCA.External.Dynamics.EvolutionarySafety.no_decay_without_uniform_risk`

Derivations: [second-pass manuscript](SecondPass.md). Full-text access to the external source was unavailable in this pass (host not reachable); the source-fidelity gate remains open.

## Fourth pass 2026-12-14: source verification

- Source text: arXiv 2609.31186v1/v2.
- Classification: SV for eqs. (3), (5); RM compounding model; candidate CB only.
- Verified: `EvolutionarySafetySource`: eq. (3) telescoping, eq. (5) worked example (+0.10), shift invariance, Price form Δ_sel = Cov_q(w,r)/E_q w, sign theorems.
- Findings: None.
- Unresolved: Eq. (4) (the source gives no probabilistic model).

Details and the completion matrix: [SourceVerification.md](SourceVerification.md).
