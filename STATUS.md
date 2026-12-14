# Status

Third pass (2026-12-14): [58b4cd0](https://github.com/rickyjreyes/wct-adoption/commit/58b4cd0), [CI run 49360678637](https://github.com/rickyjreyes/wct-adoption/actions/runs/49360678637). **596 project declarations (383 theorems)**, standard axioms only. Trojan scan 42/42 files, 0 errors. 27 E10 candidates adjudicated; the 8 new ones are premises consumed by `linarith`/`nlinarith`/`positivity`, each backed by a necessity counterexample or the opposite-regime theorem. New: WCT-05 Bogoliubov stability and gauge momentum drag; RCA-04 artifact-review factorisation; RCA-06 infection ⇔ reachability with persistence necessity; RCA-09 role-gap refutes content-only correction. The RCA-06 title was corrected to ClawWorm.

Verified proof revision: [1b2aac1](https://github.com/rickyjreyes/wct-adoption/commit/1b2aac19c4685ac0fa2887e918637e5525c5e5c9), [CI #23](https://github.com/rickyjreyes/wct-adoption/actions/runs/48876322286), preserved in `backup/verified-second-pass-1b2aac1`.

- 42 Lean files, 2,706 source lines. The exhaustive elaborated-environment audit (`SemanticAudit/AllDeclarations.lean`) enumerates **538 project declarations (339 theorems)** and finds only `propext`, `Classical.choice` and `Quot.sound` in their transitive axiom closures. It excludes compiler-IR `_cstage` auxiliaries, which are never kernel proof terms. The 83 legacy explicit roots also pass. There is no `sorry` and no user axiom.
- The pinned Trojan Horse scanner covered 42/42 tracked Lean files, with zero errors and a passing independent replay. All 19 E10 "unmentioned premise" candidates were adjudicated. Each premise is consumed by automation (`linarith`/`nlinarith`/`positivity`/`field_simp`), and its necessity is backed by a counterexample or the opposite-regime theorem; the exception is the verbatim pinned Wavelock observation theorem, already covered by `zero_threshold_cannot_hide`. Assumption elimination in this pass removed or weakened six premises: `tent_ge` R≤L, survival positivity, the tongue bound p>0→p≥0, idler g>0→g≠0, Koide strict→nonnegative signs, and c≠0 in frequency conversion.
- Second-pass mathematics: [manuscript](Papers/SecondPass.md).
  - RCA-10: the Curie–Weiss threshold is sharp; the unbiased fixed point is unique iff β≤1.
  - WCT-07: complete classification; the coherent sector equals the Koide cone, which equals the trigonometric form.
  - RCA-02: the exact monitor language is Rⁿ Wᵏ.
  - WCT-02: winding selection rule.
  - WCT-08: lattice weak-coupling binding.
  - WCT-09: averaged tongue dynamics.
  - WCT-01: full-covariance Mahalanobis invariance.
  - WCT-03, WCT-06 and WCT-10: kinematic results.
  - RCA-08: compounding-risk bounds.
- Bridges, with the strongest established relationship for each:
  - R14 ⇔ WCT-04 ⇔ WCT-07: exact scalar equivalence. The condition underdetermines mass ratios (explicit counterexample).
  - RCA-02 vs the pinned Wavelock latch kernel (verbatim `fold`): exact language equality on the reset-free fragment. RCA is strictly more general once credential-bound resets are allowed.
  - WCT-02 vs Reyes E3–E4 (discretised): equivalent reduced winding-selection rules, under the explicit and unjustified parameter identification Σσ = πb/a.
  - First-pass bridges: R25 additivity and the RCA observation indistinguishability.
- Falsified Reyes statements: E5 and E8 of `wct-lean/EQUATIONS.md` (a1e3ab5) do not follow from E3–E4. E5 holds only when α = 0. The printed E8 is false; the correct identity is Σwg = Σwσ + αN.
- Independent, not encompassed: RCA-10 (no RCA population model), WCT-01, WCT-08. Non-mathematical sources: RCA-01, RCA-03, RCA-05, RCA-07. Reduced models from abstract-level sources (third pass): WCT-05, RCA-04, RCA-06, RCA-09; see manuscript §11.
- Source access limit: arxiv.org, zenodo.org and the Mathlib cache host were unreachable from this environment, so no new full-text transcription was done. Results marked "reduced model" use standard equations for the setting and are not source-verified.
- No WCT or RCA result is shown to predict or derive an external principal result without added assumptions. No adoption or historical priority is certified.

Earlier baselines: `backup/verified-correspondence-ab2c3d9`, `backup/verified-partial-f15c126`, `backup/verified-starter-ea044c1`.
