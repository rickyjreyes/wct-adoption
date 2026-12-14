# WCT-09: Nonlinear wave dynamics in photonic time crystals

- Authors: Fabio Biancalana
- Source: https://doi.org/10.48550/arXiv.2608.13743
- Supplied date: 2026-08
- Supplied overlap score: 9.6/10
- Supplied relationship: Post-date convergence; potential adoption (unverified)
- Intake: indexed abstract
- Lean: `External/Photonics/NonlinearTimeCrystals.lean`
- Status: partial case mathematics and reduced-model contract kernel-verified; full external theorem fidelity not certified.

## Mathematical target

Extract nonlinear Mathieu equation, periodic modulation, homoclinic existence and stability conditions; compare externally driven finite-band resonance with autonomous dispersion.

## Acceptance gates

1. Archive exact source version and locate the governing equations or precise empirical protocol; transcribe assumptions and claimed result independently of WCT.
2. Formalize the actual object, domain, hypotheses and conclusion; compare against the source, with human-readable derivation. The starter lemma is illustrative only and is not a completion criterion.
3. Pin the relevant dated Reyes source and matching Lean declaration; explicitly map variables, units, domains and assumptions. Never assume the bridge conclusion.
4. Independently test nonvacuity, counterexamples, dependencies and axioms, and run the Trojan Horse semantic audit at a reviewed pinned revision.
5. Classify as structural correspondence, implication, equivalence, strict generalization, incompatible or inconclusive; empirical/chronological evidence and documented adoption belong to separate fields.

## Implementation pass 2026-12-11

Source review: abstract matched.

Conventional nonlinear Mathieu restoring term and unmodulated limit; normalization, homoclinic solutions, Floquet stability unresolved.

New theorem roots (build pending):
- `External.Photonics.NonlinearTimeCrystals.unmodulated_restoring`
- `External.Photonics.NonlinearTimeCrystals.mathieu_odd`

The source/principal-result fidelity gate remains open. No adoption is established.

### Additional source-targeted results

Added constrained first-tongue discriminant, completing-square identity and strict global maximum at 4/(4-δ²) for δ²<4. The relation to the exact paper normalization remains to be verified.

- `External.Photonics.NonlinearTimeCrystals.gain_gap`
- `External.Photonics.NonlinearTimeCrystals.gain_center_max`
- `External.Photonics.NonlinearTimeCrystals.gain_center_unique`

Assumption audit: the completing-square equality holds whenever 4−δ² is nonzero. Strict δ²<4 remains essential to establish the maximum and uniqueness.

## Verification receipt

[CI #8, e729684](https://github.com/rickyjreyes/wct-adoption/actions/runs/48867363260) verified the partial implementation and audited its theorem roots. The latest source refinements and case contract passed CI #11 at ab2c3d9. The principal external publication's mathematical fidelity is not certified.

Latest verified code: [CI run #11](https://github.com/rickyjreyes/wct-adoption/actions/runs/48868028978), commit `ab2c3d9af9d1c7abff00763fb7ee523bae6a85c8`.

## Second pass 2026-12-11

First-tongue averaged dynamics: rate identity with the gain discriminant, exact exponential solution inside the tongue, conserved definite form and boundedness outside. Averaging step, nonlinear/homoclinic results remain open.

Bridge/classification: not established.

New theorem roots:
- `External.Photonics.NonlinearTimeCrystals.averaged_rate_eq_gain`
- `External.Photonics.NonlinearTimeCrystals.tongue_exponential_solution`
- `External.Photonics.NonlinearTimeCrystals.outside_conserved`
- `External.Photonics.NonlinearTimeCrystals.outside_bounded`

Derivations: [second-pass manuscript](SecondPass.md). Full-text access to the external source was unavailable in this pass (host not reachable); the source-fidelity gate remains open.

## Fourth pass 2026-12-14: source verification

- Source text: arXiv 2608.13743v1.
- Classification: SV; RM older module; IND.
- Verified: `NonlinearTimeCrystalsSource`: the reduction chain eqs. (6)–(16), conserved H, fixed points, gap edges (7), (8), homoclinic level, eq. (16).
- Findings: No error was found.
- Unresolved: Averaging eq. (5) → (6), spatial model; eqs. (18)–(20) were checked numerically only.

Details and the completion matrix: [SourceVerification.md](SourceVerification.md).
