# WCT-01: Raw-Curve Quantum Fingerprints: A Mahalanobis Authentication Framework with Drift Early Warning and Adversarial Detection

- Authors: Geyuyan Ma; Xiangdong Meng; Yangyang Fei; Zhiqiang Fan; Hanshi Zhao; Chenhui Wang; Haoran Yang; Weilong Wang; Zheng Shan
- Source: https://doi.org/10.48550/arXiv.2606.11644
- Supplied date: 2026-06
- Supplied overlap score: 9.9/10
- Supplied relationship: Structural overlap; potential adoption (unverified)
- Intake: unverified
- Lean: `External/Authentication/RawCurveFingerprints.lean`
- Status: partial case mathematics and reduced-model contract kernel-verified; full external theorem fidelity not certified.

## Mathematical target

Extract the exact feature vector, covariance estimator, threshold and drift statistics. Prove whitening invariance only for invertible covariance; separate statistical false alarms from cryptographic security.

## Acceptance gates

1. Archive exact source version and locate the governing equations or precise empirical protocol; transcribe assumptions and claimed result independently of WCT.
2. Formalize the actual object, domain, hypotheses and conclusion; compare against the source, with human-readable derivation. The starter lemma is illustrative only and is not a completion criterion.
3. Pin the relevant dated Reyes source and matching Lean declaration; explicitly map variables, units, domains and assumptions. Never assume the bridge conclusion.
4. Independently test nonvacuity, counterexamples, dependencies and axioms, and run the Trojan Horse semantic audit at a reviewed pinned revision.
5. Classify as structural correspondence, implication, equivalence, strict generalization, incompatible or inconclusive; empirical/chronological evidence and documented adoption belong to separate fields.

## Implementation pass 2026-12-11

Source review: abstract matched.

Diagonal squared Mahalanobis score: nonnegativity and translation invariance; full covariance, confidence and trace expectation unresolved.

New theorem roots (build pending):
- `External.Authentication.RawCurveFingerprints.diagonal_nonnegative`
- `External.Authentication.RawCurveFingerprints.scalar_translation_invariant`

The source/principal-result fidelity gate remains open. No adoption is established.

### Additional source-targeted results

Additional source-indexed algebra: affine-noise squared-distance ratio increases when bc-ad>0 and denominators are positive. The Gaussian expectation and confidence approximation remain separate.

- `External.Authentication.RawCurveFingerprints.variance_ratio_increases`

## Verification receipt

[CI #8, e729684](https://github.com/rickyjreyes/wct-adoption/actions/runs/48867363260) verified the partial implementation and audited its theorem roots. The latest source refinements and case contract passed CI #11 at ab2c3d9. The principal external publication's mathematical fidelity is not certified.

Latest verified code: [CI run #11](https://github.com/rickyjreyes/wct-adoption/actions/runs/48868028978), commit `ab2c3d9af9d1c7abff00763fb7ee523bae6a85c8`.

## Second pass 2026-12-11

Full-covariance squared Mahalanobis distance: affine equivariance under invertible recalibration, positivity and identifiability for positive-definite covariance, and the diagonal score as the special case. Chi-square law, thresholds and datasets remain open.

Bridge/classification: not established: no Mahalanobis statistic in WCT sources; classified independent.

New theorem roots:
- `External.Authentication.RawCurveFingerprints.mahalanobis_affine_invariant`
- `External.Authentication.RawCurveFingerprints.mahalanobis_translation_invariant`
- `External.Authentication.RawCurveFingerprints.mahalanobis_pos`
- `External.Authentication.RawCurveFingerprints.mahalanobis_self`
- `External.Authentication.RawCurveFingerprints.mahalanobis_eq_zero_iff`
- `External.Authentication.RawCurveFingerprints.mahalanobis_diagonal`

Derivations: [second-pass manuscript](SecondPass.md). Full-text access to the external source was unavailable in this pass (host not reachable); the source-fidelity gate remains open.

## Fourth pass 2026-12-14: source verification

- Source text: arXiv 2606.11644v1 (arXiv dataset mirror).
- Classification: SV for App. C; RM for the older module; IND from WCT.
- Verified: `RawCurveFingerprintsSource`: whitening identity, confidence score sign, App. C-A exact expectation for any mean-0, covariance-σ²I noise (`expected_quadratic`), App. C-B derivative, monotonicity cases and limit, device numbers (`critical_287`).
- Findings: Notation: D_M is square-rooted in the main text but squared in App. C. E[R] ≈ √E[R²] is an approximation (an upper bound by Jensen).
- Unresolved: Ledoit–Wolf, PCA, chi-square thresholds, data experiments.

Details and the completion matrix: [SourceVerification.md](SourceVerification.md).
