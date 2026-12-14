# WCT-10: Time domain Stokes mechanism of pair correlated k gap solitons in nonlinear photonic time crystal slabs

- Authors: Jiaxiang Sun; Guowei Chen; Liang Zhang; Yiming Pan
- Source: https://doi.org/10.48550/arXiv.2607.07340
- Supplied date: 2026-07
- Supplied overlap score: 9.6/10
- Supplied relationship: Post-date convergence; potential adoption (unverified)
- Intake: unverified
- Lean: `External/Photonics/KGapSolitons.lean`
- Status: partial case mathematics and reduced-model contract kernel-verified; full external theorem fidelity not certified.

## Mathematical target

Extract slab model, Stokes coupling and momentum-gap pair correlation; verify boundary conditions and compare actual invariant with WCT.

## Acceptance gates

1. Archive exact source version and locate the governing equations or precise empirical protocol; transcribe assumptions and claimed result independently of WCT.
2. Formalize the actual object, domain, hypotheses and conclusion; compare against the source, with human-readable derivation. The starter lemma is illustrative only and is not a completion criterion.
3. Pin the relevant dated Reyes source and matching Lean declaration; explicitly map variables, units, domains and assumptions. Never assume the bridge conclusion.
4. Independently test nonvacuity, counterexamples, dependencies and axioms, and run the Trojan Horse semantic audit at a reviewed pinned revision.
5. Classify as structural correspondence, implication, equivalence, strict generalization, incompatible or inconclusive; empirical/chronological evidence and documented adoption belong to separate fields.

## Implementation pass 2026-12-11

Source review: abstract/index matched.

Opposite-momentum condition only; exact Stokes-coupled slab equations and correlated solution existence unresolved.

New theorem roots (build pending):
- `External.Photonics.KGapSolitons.zero_mismatch_iff`

The source/principal-result fidelity gate remains open. No adoption is established.

## Verification receipt

[CI #8, e729684](https://github.com/rickyjreyes/wct-adoption/actions/runs/48867363260) verified the partial implementation and audited its theorem roots. The latest source refinements and case contract passed CI #11 at ab2c3d9. The principal external publication's mathematical fidelity is not certified.

Latest verified code: [CI run #11](https://github.com/rickyjreyes/wct-adoption/actions/runs/48868028978), commit `ab2c3d9af9d1c7abff00763fb7ee523bae6a85c8`.

## Second pass 2026-12-11

Reduced parametric pair amplifier: Manley–Rowe invariant for all solutions, explicit cosh/sinh solution, seeded pair correlation and unbounded idler. Source equations not transcribed.

Bridge/classification: not established.

New theorem roots:
- `External.Photonics.KGapSolitons.manley_rowe`
- `External.Photonics.KGapSolitons.pair_solution`
- `External.Photonics.KGapSolitons.seeded_pair_correlation`
- `External.Photonics.KGapSolitons.idler_unbounded`

Derivations: [second-pass manuscript](SecondPass.md). Full-text access to the external source was unavailable in this pass (host not reachable); the source-fidelity gate remains open.

## Fourth pass 2026-12-14: source verification

- Source text: arXiv 2607.07340v1.
- Classification: SV\* (three corrections); RM older module (proved equal to the M14–15 centre quadrature); IND.
- Verified: `KGapSolitonsSource`: eq. (2) → (3) averaging, eq. (4) rescaling, M13–M17, M19, M20, M22, Q conservation.
- Findings: The ramp coefficient is δ₀γ/8, not δ₀γ/2. "∝ e^r" is false. M21's 75 % is not the standard threshold-detector HOM model (`m21_not_standard_threshold_model`).
- Unresolved: Airy asymptotics (5), (6), FDTD, soliton dynamics.

Details and the completion matrix: [SourceVerification.md](SourceVerification.md).
