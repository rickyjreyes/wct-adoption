# WCT-08: Curvature-induced bound states in quantum wires

- Authors: Tim Bergmann; Benjamin Schwager; Jamal Berakdar
- Source: https://doi.org/10.1103/rt1z-yf5j
- Supplied date: 2026-08-25
- Supplied overlap score: 9.7/10
- Supplied relationship: Post-date convergence; potential adoption (unverified)
- Intake: publisher abstract verified
- Lean: `External/Curvature/QuantumWires.lean`
- Status: partial case mathematics and reduced-model contract kernel-verified; full external theorem fidelity not certified.

## Mathematical target

Recover the singular Sturm–Liouville operator, distributional potential and self-adjoint domain; prove localization under the actual hypotheses. Smooth scalar proxy is not the singular problem.

## Acceptance gates

1. Archive exact source version and locate the governing equations or precise empirical protocol; transcribe assumptions and claimed result independently of WCT.
2. Formalize the actual object, domain, hypotheses and conclusion; compare against the source, with human-readable derivation. The starter lemma is illustrative only and is not a completion criterion.
3. Pin the relevant dated Reyes source and matching Lean declaration; explicitly map variables, units, domains and assumptions. Never assume the bridge conclusion.
4. Independently test nonvacuity, counterexamples, dependencies and axioms, and run the Trojan Horse semantic audit at a reviewed pinned revision.
5. Classify as structural correspondence, implication, equivalence, strict generalization, incompatible or inconclusive; empirical/chronological evidence and documented adoption belong to separate fields.

## Implementation pass 2026-12-11

Source review: publisher abstract matched.

Smooth curvature proxy negativity and sign symmetry only. Singular Sturm–Liouville operator/domain and bound-state existence unresolved.

New theorem roots (build pending):
- `External.Curvature.QuantumWires.curvature_proxy_strict`
- `External.Curvature.QuantumWires.curvature_proxy_even`

The source/principal-result fidelity gate remains open. No adoption is established.

## Verification receipt

[CI #8, e729684](https://github.com/rickyjreyes/wct-adoption/actions/runs/48867363260) verified the partial implementation and audited its theorem roots. The latest source refinements and case contract passed CI #11 at ab2c3d9. The principal external publication's mathematical fidelity is not certified.

Latest verified code: [CI run #11](https://github.com/rickyjreyes/wct-adoption/actions/runs/48868028978), commit `ab2c3d9af9d1c7abff00763fb7ee523bae6a85c8`.

## Second pass 2026-12-11

Lattice weak-coupling binding: every nonpositive finitely supported potential with negative total has a negative-energy trial state. Unneeded hypothesis R≤L eliminated. Min–max step, thin-tube limit and singular potentials remain open.

Bridge/classification: not established: no linear bound-state theorem in WCT sources.

New theorem roots:
- `External.Curvature.QuantumWires.tent_lipschitz`
- `External.Curvature.QuantumWires.kinetic_le`
- `External.Curvature.QuantumWires.tent_ge`
- `External.Curvature.QuantumWires.weak_coupling_bound_state`

Derivations: [second-pass manuscript](SecondPass.md). Full-text access to the external source was unavailable in this pass (host not reachable); the source-fidelity gate remains open.

## Fourth pass 2026-12-14: source verification

- Source text: arXiv 2604.01856v1 (published version not compared).
- Classification: SV\* (admissibility claim false); IND.
- Verified: `QuantumWiresSource`: eq. (15) units, eq. (25) ⇔ total turning, odd-part analysis.
- Findings: For α = 1/2 the eq. (27)/(28) regularisation is not admissible: the printed U_ε is discontinuous, and the odd-part gap diverges pointwise.
- Unresolved: The final L² step (standard measure theory) is not formalised.

Details and the completion matrix: [SourceVerification.md](SourceVerification.md).
