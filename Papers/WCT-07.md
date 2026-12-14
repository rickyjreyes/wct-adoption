# WCT-07: Charged-Lepton Koide Geometry from a Green-Dressed Compact Family Cycle

- Authors: Kirill Shulga
- Source: https://doi.org/10.48550/arXiv.2605.10245
- Supplied date: 2026-05-11
- Supplied overlap score: 9.7/10
- Supplied relationship: Post-date convergence; potential adoption (unverified)
- Intake: abstract verified v2; v1 comparison pending
- Lean: `External/Mass/CompactCycleKoide.lean`
- Status: partial case mathematics and reduced-model contract kernel-verified; full external theorem fidelity not certified.

## Mathematical target

Formalize equal singlet/doublet norms in the explicitly assumed rank-one branch and derive Koide algebra. Distinguish the free matching coefficient from any exact numeric prediction.

## Acceptance gates

1. Archive exact source version and locate the governing equations or precise empirical protocol; transcribe assumptions and claimed result independently of WCT.
2. Formalize the actual object, domain, hypotheses and conclusion; compare against the source, with human-readable derivation. The starter lemma is illustrative only and is not a completion criterion.
3. Pin the relevant dated Reyes source and matching Lean declaration; explicitly map variables, units, domains and assumptions. Never assume the bridge conclusion.
4. Independently test nonvacuity, counterexamples, dependencies and axioms, and run the Trojan Horse semantic audit at a reviewed pinned revision.
5. Classify as structural correspondence, implication, equivalence, strict generalization, incompatible or inconclusive; empirical/chronological evidence and documented adoption belong to separate fields.

## Implementation pass 2026-12-11

Source review: arXiv v1 section IV eqs. 18–31 retrieved.

C3 sample sums and squared sums in Cartesian coordinates; branch-real determinant zero implies signed-root quotient. Positive physical branch remains an additional condition. R14 algebraic equivalence; both mechanisms and orientation matching unresolved.

New theorem roots (build pending):
- `External.Mass.CompactCycleKoide.sample_sum`
- `External.Mass.CompactCycleKoide.sample_squared_sum`
- `External.Mass.CompactCycleKoide.coherent_samples_equal_norms`
- `External.Mass.CompactCycleKoide.coherent_koide_ratio`
- `External.Mass.CompactCycleKoide.coherent_sector_nonempty`

The source/principal-result fidelity gate remains open. No adoption is established.

### Additional source-targeted results

Added a strictly positive nonzero coherent-sector witness; does not use observed lepton masses.

- `External.Mass.CompactCycleKoide.positive_coherent_sector_nonempty`

Principal-root transfer: `External.Mass.CompactCycleKoide.coherent_positive_physical_ratio` proves the physical mass quotient under the explicitly positive branch; no observed masses enter the proof.

## Verification receipt

[CI #8, e729684](https://github.com/rickyjreyes/wct-adoption/actions/runs/48867363260) verified the partial implementation and audited its theorem roots. The latest source refinements and case contract passed CI #11 at ab2c3d9. The principal external publication's mathematical fidelity is not certified.

Latest verified code: [CI run #11](https://github.com/rickyjreyes/wct-adoption/actions/runs/48868028978), commit `ab2c3d9af9d1c7abff00763fb7ee523bae6a85c8`.

## Second pass 2026-12-11

Complete classification: the determinant condition (18) is exactly the Koide cone in C3 Fourier coordinates (no additional prediction); Koide ⇔ trigonometric form s(1+√2cos(θ+2πk/3)); strict positivity eliminated in favour of nonnegativity, with a counterexample showing some sign condition is necessary.

Bridge/classification: scalar equivalence with R14 and WCT-04 (Bridges.KoideR14, Bridges.KoideTriangle).

New theorem roots:
- `External.Mass.CompactCycleKoide.fourier_reconstructs`
- `External.Mass.CompactCycleKoide.samples_injective`
- `External.Mass.CompactCycleKoide.coherent_iff_equal_norms`
- `External.Mass.CompactCycleKoide.equal_norms_iff_coherent`
- `External.Mass.CompactCycleKoide.trig_is_coherent`
- `External.Mass.CompactCycleKoide.equal_norms_trig_complete`
- `External.Mass.CompactCycleKoide.koide_iff_trig`
- `External.Mass.CompactCycleKoide.coherent_nonneg_physical_ratio`
- `External.Mass.CompactCycleKoide.physical_ratio_needs_sign`

Derivations: [second-pass manuscript](SecondPass.md). Full-text access to the external source was unavailable in this pass (host not reachable); the source-fidelity gate remains open.

## Fourth pass 2026-12-14: source verification

- Source text: arXiv 2605.10245v1, v2.
- Classification: SV; CB Koide-cone layer (R14); IND Green/selection layer.
- Verified: `CompactCycleKoideSource`: eq. (39) link factor, eq. (41) stationary value, eq. (43) Green sum 2π²/9, γ = 2λ_B/9, eq. (58) determinant, eqs. (61)–(63) selection.
- Findings: λ_B is free (`lambda_reaches_every_angle`), and −2/9 ⇔ λ_B = 1. The minimum is 3-fold degenerate (`orientation_min_degenerate`). The τ test is Koide-only (`trig_masses_on_cone`). Table I is reproduced numerically (mpmath).
- Unresolved: A microscopic derivation of λ_B (open in the source itself).

Details and the completion matrix: [SourceVerification.md](SourceVerification.md).
