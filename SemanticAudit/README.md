# Semantic audit

CI builds every case module and independently checks explicit reduced-model statements for all 20 cases, plus bridge contracts and the transitive axiom inventory of 83 tracked theorem roots. Allowed foundations: propext, Classical.choice, Quot.sound.

The pinned Trojan Horse checker (c3426e04831e74cefefba93891e2b04d83fb637c) scans the immutable repository commit and replays the source inventory. It is candidate screening only, not a mathematical-fidelity certificate. Own research is a separate control track, not the upstream external AI-generated corpus. Review all findings, independent theorem contracts, nonvacuity, and actual mathematical dependencies before upgrading any case's status.

No use of placeholder proofs or unauthorized axioms is intended. All external principal-theorem fidelity gates remain open.

## Audit receipt and candidate adjudication

Run [#6](https://github.com/rickyjreyes/wct-adoption/actions/runs/48866542166) on f062fe9 passed: 42 explicit roots, 31/31 scanned Lean blobs, complete source replay; three E10 hits. The two order hypotheses in delay_additive are used by omega; separate formal counterexamples show each is individually necessary. The third hit, hm in the statistical sensitivity inequality, is used by arithmetic normalization; zero extra cases refutes strict inequality, and the proof now explicitly supplies hm. These are hypotheses needed by the claims, not semantic backdoors. The new counterexamples and audit expansion require fresh CI. All full publication-fidelity gates remain open.

Run [#7](https://github.com/rickyjreyes/wct-adoption/actions/runs/48867033001) on f15c126 passed 51-root foundation audit and 31/31 source replay. The additional E10 flag in gain_gap pointed to a sufficient but unnecessarily strong assumption: the equality only needs a nonzero denominator. The theorem now uses that weaker domain condition, while the maximum and uniqueness claims retain strict concavity. The two elapsed-time order hypotheses are explicitly supplied to Nat.sub_add_cancel; their necessity is checked by the counterexample module. Latest proof obligations still await CI.

Run [#8](https://github.com/rickyjreyes/wct-adoption/actions/runs/48867363260) on e729684 passed 81-root audit, 35/35 source scan and replay. The remaining E10 in the verbatim pinned observation theorem is its threshold-domain assumption: with threshold zero a report cannot fall strictly below threshold. A separate counterexample checks this without editing the pinned source. Other E10s in that run were the gain and chronology assumptions already addressed. All 20 reduced-model contract examples and the 83-root audit await final CI.
