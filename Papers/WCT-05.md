# WCT-05: Quasiparticle modes across soliton transition with density-dependent gauge field

- Authors: Poorava Kumar Meena; Kuldeep Suthar
- Source: https://doi.org/10.48550/arXiv.2607.29309
- Supplied date: 2026-07
- Supplied overlap score: 9.7/10
- Supplied relationship: Post-date convergence; potential adoption (unverified)
- Intake: unverified
- Lean: `External/Solitons/GaugeQuasiparticles.lean`
- Status: partial case mathematics and reduced-model contract kernel-verified; full external theorem fidelity not certified.

## Mathematical target

Extract density-dependent gauge coupling and Bogoliubov linearization; test stability spectra across the soliton transition.

## Acceptance gates

1. Archive exact source version and locate the governing equations or precise empirical protocol; transcribe assumptions and claimed result independently of WCT.
2. Formalize the actual object, domain, hypotheses and conclusion; compare against the source, with human-readable derivation. The starter lemma is illustrative only and is not a completion criterion.
3. Pin the relevant dated Reyes source and matching Lean declaration; explicitly map variables, units, domains and assumptions. Never assume the bridge conclusion.
4. Independently test nonvacuity, counterexamples, dependencies and axioms, and run the Trojan Horse semantic audit at a reviewed pinned revision.
5. Classify as structural correspondence, implication, equivalence, strict generalization, incompatible or inconclusive; empirical/chronological evidence and documented adoption belong to separate fields.

## Implementation pass 2026-12-11

Source review: abstract matched; longer indexed title.

Reversal and uniform-density identities for linear density-difference proxy; discrete tunneling and BdG modes unresolved.

New theorem roots (build pending):
- `External.Solitons.GaugeQuasiparticles.link_reverse`
- `External.Solitons.GaugeQuasiparticles.link_uniform_density`

The source/principal-result fidelity gate remains open. No adoption is established.

## Verification receipt

[CI #8, e729684](https://github.com/rickyjreyes/wct-adoption/actions/runs/48867363260) verified the partial implementation and audited its theorem roots. The latest source refinements and case contract passed CI #11 at ab2c3d9. The principal external publication's mathematical fidelity is not certified.

Latest verified code: [CI run #11](https://github.com/rickyjreyes/wct-adoption/actions/runs/48868028978), commit `ab2c3d9af9d1c7abff00763fb7ee523bae6a85c8`.

## Second pass 2026-12-11

No new results: full-text equations not retrievable in this pass.

Bridge/classification: not established.

Derivations: [second-pass manuscript](SecondPass.md). Full-text access to the external source was unavailable in this pass (host not reachable); the source-fidelity gate remains open.

## Third pass 2026-12-14

Source: abstract-level description only ([arXiv 2607.29309](https://arxiv.org/abs/2607.29309)); full text unreachable from this environment. **Reduced model, not source-verified.** It covers the uniform-condensate sector of a lattice DNLS with on-link phase g·n (`External/Solitons/GaugeQuasiparticles.lean`).

- `planeWave_lower_bound`, `planeWave_ground_momentum`, `planeWave_ground_unique`: the plane-wave energy −2J cos(k − g n) + U n/2 is minimised exactly at k ≡ g n (mod 2π). The density-dependent gauge field drags the condensate momentum.
- `bogo_goldstone`: the uniform condensate's Bogoliubov spectrum ω² = ε(ε + 2Un), with ε = 4J sin²(q/2), is gapless at q = 0. So a quasiparticle gap that grows at the transition cannot be a property of the uniform phase. That is consistent with the reported transition to a localised soliton, but it does not derive the gap.
- `bogo_stability_iff` (for J > 0): every mode is stable iff U n ≥ 0. `modulational_instability` gives an explicit unstable mode, found by the intermediate value theorem.
- Necessity: `stability_needs_hopping` (J = 0), `lower_bound_needs_nonneg_hopping`, `ground_unique_needs_hopping`.
- Not formalised: density-dependent corrections to the fluctuation operator, the soliton profile, and the critical coupling. Abstract snippets give inconsistent values for the critical coupling, so no number is asserted.
- Relationship to WCT: no WCT/Reyes statement contains a density-dependent gauge DNLS. The nearest WCT objects (E3–E4 winding locking) give a momentum-locking minimiser of the same cosine form: compare `locking_attained` with `planeWave_ground_momentum`. The analogy is formal only: **independent; no bridge claimed.**

## Fourth pass 2026-12-14: source verification

- Source text: arXiv 2607.29309v1.
- Classification: SV\* (eq. 11 misprint); RM `gaugeShift`; IND.
- Verified: `D4NLSE`: eq. (2), linearisation eq. (10), BdG ansatz, eq. (12) dispersion, threshold γ_I > JL/2.
- Findings: The printed eq. (11) σ_y coefficient (4γ_I/L) sin k must be (4γ_I/L)(1 − cos k) (`printed_eq11_ne_derived`). The older `gaugeShift` is not a source equation.
- Unresolved: Eq. (8) inhomogeneous BdG, phase diagram, dynamics.

Details and the completion matrix: [SourceVerification.md](SourceVerification.md).
