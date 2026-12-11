# Semantic audit

CI builds every case module and independently checks selected explicit public statements and the transitive axiom inventory of 81 tracked theorem roots. Allowed foundations: propext, Classical.choice, Quot.sound.

The pinned Trojan Horse checker (c3426e04831e74cefefba93891e2b04d83fb637c) scans the immutable repository commit and replays the source inventory. It is candidate screening only, not a mathematical-fidelity certificate. Own research is a separate control track, not the upstream external AI-generated corpus. Review all findings, independent theorem contracts, nonvacuity, and actual mathematical dependencies before upgrading any case's status.

No use of placeholder proofs or unauthorized axioms is intended. All external principal-theorem fidelity gates remain open.

## Audit receipt and candidate adjudication

Run [#6](https://github.com/rickyjreyes/wct-adoption/actions/runs/48866542166) on f062fe9 passed: 42 explicit roots, 31/31 scanned Lean blobs, complete source replay; three E10 hits. The two order hypotheses in delay_additive are used by omega; separate formal counterexamples show each is individually necessary. The third hit, hm in the statistical sensitivity inequality, is used by arithmetic normalization; zero extra cases refutes strict inequality, and the proof now explicitly supplies hm. These are hypotheses needed by the claims, not semantic backdoors. The new counterexamples and audit expansion require fresh CI. All full publication-fidelity gates remain open.
