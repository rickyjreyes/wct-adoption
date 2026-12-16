# Status

**Exhaustive correspondence and semantic verification (2026-12-16):** [08002aa](https://github.com/rickyjreyes/wct-adoption/commit/08002aa6ea2747d44a0a9449189a5885c7cab8aa), [CI run 49896606708](https://github.com/rickyjreyes/wct-adoption/actions/runs/49896606708).
- **2111 project declarations (1553 theorems)**, standard axioms only.
- Pinned Trojan scan: 122/122 files, 15,032 lines, independent replay passing, verdict `review_required`, 212 E10 candidates.
- Publication-level bridges: 12 entries in [Papers/PublicationCorrespondence.md](Papers/PublicationCorrespondence.md), CI-checked against `Correspondence/crossrepo/publication_ledger.json`. They compare external equations with equations transcribed from the dated manuscripts (`WCT/Publications/ReyesManuscripts.lean`: Solenoidal, Rest Energy, RCA), not only with existing Lean declarations. Derivations are in [Papers/CrossRepoDerivations.md §9](Papers/CrossRepoDerivations.md).
  - Mathematical classes:
    - EXACT 1;
    - EQUIVALENT 1;
    - REYES_STRONGER 3;
    - PARTIAL 4 (curvature confinement, density gauge, error cascade, mean-field conformity);
    - STRUCTURAL 2 (Mahalanobis, gated agent control);
    - UNRESOLVED 1 (counter-propagating rest mass: the Reyes identity `M²c⁴ = 4E₁E₂` is proved, but no external counterpart exists).
  - History class: all 12 are CLASSICAL_CONVERGENCE. Every Reyes date precedes the external v1, each shared object has a complete classical antecedent, and no external text cites Reyes.
- The four RCA papers (2603.04474, 2605.10481, 2611.10884, 2605.10721) have new Lean modules (`RCA/External/Cascades`, `RCA/External/Governance`) and item records: 38 items: 6 STRUCTURAL, 4 PARTIAL and 28 NO_MATCH, each NO_MATCH with a search record. The portfolio now has 24 papers and 372 items.
- Trojan/E10: this pass's 105 candidates ([SemanticAudit/E10Adjudication.md](SemanticAudit/E10Adjudication.md); earlier candidates are adjudicated in earlier receipts) are backed by compiled Lean except for 7:
  - 66 necessity counterexamples mechanised (`Counterexamples/BridgePremises.lean`, `Counterexamples/E10Witnesses.lean`);
  - 15 premises removed;
  - 2 removed in a corrected module, with the pinned statement kept (`total_potential_normalisation_general`);
  - 5 weakened;
  - 4 unnecessary in pinned source;
  - 6 scanner false positives.
- Remaining E10 obligations (7):
  - 6 NECESSARY_ARGUED: quasi_derivative_form h2/hu, projection_gives_covariant_derivative hψ1/hψ2 and twistAngle continuity, which are derivative hypotheses needing a non-differentiable witness, plus LightBullet hS;
  - 1 STRONGER_THAN_NEEDED: rescaled_constraints β.
- **Remaining mathematical verification obligations:**
  1. Fourth-order dispersion and pure-quartic soliton stability: no Reyes manuscript equation was matched; not compared.
  2. Bifurcation normal forms: no Reyes normal form exists; only the linear threshold is compared (PB-10, PB-11).
  3. Toroidal and solenoidal confinement beyond loop quantisation: only `k_n = 2πn/(L n_geo)` and winding selection are bridged.
  4. Emergent-mass spectral selection beyond Koide (PB-01) and the curvature mass (PB-07) has not been compared.
  5. Records marked provisional (`extraction_complete: false`) need table-level extraction.
  6. Of the 367 inventory works, only 24 papers have item-level records; the rest have only the citation and chronology screen.
  7. Patents and dated technical documentation have not been searched; no priority claim rests on them.

**Exhaustive cross-repository convergence audit (2026-12-16):** [10a672e](https://github.com/rickyjreyes/wct-adoption/commit/10a672ea6d5d8bff1d90fb6f1d697bda939f5086), [CI run 49866575368](https://github.com/rickyjreyes/wct-adoption/actions/runs/49866575368).
- **1945 project declarations (1416 theorems)**, standard axioms only.
- Pinned Trojan scan: 111/111 files, 13,799 lines, 0 errors, replay passing, verdict `review_required`.
- E10 candidates: 209, down from 224 before premise elimination.
- 868 external declarations were screened against 16,756 Reyes declarations in 14 repositories. Results are in [Papers/ConvergenceAudit.md](Papers/ConvergenceAudit.md), with the 11 priority targets.
- New cross-repository bridges, with plain-language derivations and the counterexample and obstruction inventory in [Papers/CrossRepoDerivations.md](Papers/CrossRepoDerivations.md):
  - Koide equal-norm: EQUIVALENT on the nonnegative cone, Reyes stronger; sign obstruction.
  - Winding selection: EQUIVALENT, Reyes stronger.
  - Sideband conservation: EQUIVALENT; bound regimes disjoint.
  - Registry fidelity to wct-lean: EXACT.
  - Mahalanobis/WaveLock band: STRUCTURAL.
  - RCA #66 drift detection: PARTIAL; category-masking obstruction.
- Four priority targets have no Reyes Lean counterpart: curvature confinement, counterpropagating pairing, density-dependent gauge/PFF, bifurcation/mean-field. These are recorded as unmatched, not as incompatible.
- Premise audit, per-candidate in [SemanticAudit/E10Adjudication.md](SemanticAudit/E10Adjudication.md) (CI-checked), covering the 98 new candidates:
  - 15 premises removed and 1 weakened;
  - 13 necessity counterexamples mechanised;
  - 4 premises unnecessary in verbatim pinned Reyes code, with premise-free variants proved;
  - 5 domain premises stronger than needed;
  - 54 necessary by argument, not mechanised;
  - 2 argued unnecessary, not mechanised;
  - 4 scanner false positives.

**Identity reconciliation (2026-12-15).** The fifth pass mapped the requested case numbers to the internal `id` field of the inventory records. The numbers are actually displayed ledger ranks, so **13 of the 15 requested cases were investigated with the wrong paper**; only #3 and #4 matched. See [Papers/IdentityReconciliation.md](Papers/IdentityReconciliation.md).
- The complete crosswalk is in [References/identity_crosswalk.json](References/identity_crosswalk.json).
- The batch-1 dossier is quarantined in [Papers/Quarantine/](Papers/Quarantine/AdoptionBatch1-fifth-pass.md), and its classifications and chronology conclusions are withdrawn.
- The Lean results are preserved and relabelled by permanent identifier.
- The batch-2 reclassification proposals are suspended.
- The screen was regenerated, keyed by permanent ID.
- The corrected 15-case investigation: [Papers/AdoptionBatch1-Corrected.md](Papers/AdoptionBatch1-Corrected.md).

**Corrected 15-case investigation (2026-12-15):** [6bbd1b0](https://github.com/rickyjreyes/wct-adoption/commit/6bbd1b0f21a2c3cd4f3a2fd6a650825a95931dbc), [CI run 49432109335](https://github.com/rickyjreyes/wct-adoption/actions/runs/49432109335). **1286 project declarations (930 theorems)**, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). Pinned Trojan scan: 80/80 files, 8,437 lines, 0 errors. E10 candidates: 126 (118 before this pass, plus 8 new).
- The new candidates were adjudicated as follows:
  - 9 premises were removed as unnecessary.
  - 3 premises were weakened.
  - The 8 remaining new candidates each have a necessity counterexample in `Counterexamples/CorrectedBatchPremises.lean`.
- Dossier: [Papers/AdoptionBatch1-Corrected.md](Papers/AdoptionBatch1-Corrected.md).
- Access: 11 cases have full text; 4 are blocked (#3, #4, #19, #35) and get no conclusion.
- Citations: none of the 18 accessible texts (all versions) cites Reyes or WCT.
- No accessible case shows direct, partial or potential adoption. The only mathematical equivalences found are generic and pre-WCT:
  - #37: the constrained minimizer `σ + α/w`;
  - #23: the Koide 45° condition, compared with KOIDE-001, which the inventory does not assign to this record.
- The proposal for #100 is to replace DIRECT ADOPTION with structural overlap. Inventory labels are unchanged; proposals are in `References/inventory.json` under `audit_assessment`.
- New source errors and gaps, each proved in Lean:
  - #28: eq. (6) needs the trace convention for the mean curvature.
  - #20: eq. (21) has a closed form that differs from (24) by `δ²`; eq. (8) has a units gap; the Landau threshold does not follow from eq. (28).
  - #23: eq. (18) needs `λ_k ≥ 0`.
  - #37: Prop. C.4 fails when `M ∣ m`.

The fifth-pass summary below is kept for audit history. Its CI receipt (build, axioms, Trojan scan) remains valid; its case conclusions do not.

<details><summary>Superseded fifth-pass summary</summary>

Fifth pass, adoption investigation (2026-12-14): [d35940f](https://github.com/rickyjreyes/wct-adoption/commit/d35940fda51014b3e84a3f865d292823b77b99e6), [CI run 49422549680](https://github.com/rickyjreyes/wct-adoption/actions/runs/49422549680). **1214 project declarations (860 theorems)**, standard axioms only. Trojan scan: 70/70 files, 7,401 lines, 0 errors, independent replay passing. E10 candidates: 118. The 22 new candidates are adjudicated in [Papers/AdoptionBatch2.md](Papers/AdoptionBatch2.md#premise-audit): two premises removed as unnecessary, one weakened, five necessity counterexamples added (`Counterexamples/AdoptionBatchPremises.lean`).

- **Ranked batch 1** (#100, #28, #49, #56, #68, #3, #4, #11, #16, #17, #19, #20, #23, #35, #37): [Papers/AdoptionBatch1.md](Papers/AdoptionBatch1.md). Full texts were read for 9 external works. #100, #28, #3, #4 and #20 are blocked. Lean modules: `External/Adoption/*` and `WCT/Formalized/PhaseFluxField.lean`.
- **DIRECT ADOPTION labels** (#109, #220, #261, #325): [Papers/AdoptionBatch2.md](Papers/AdoptionBatch2.md). All four labels are unsupported: there is no citation, no Reyes-specific construction, and each shared object has a cited pre-WCT source. Each source's stated solution or identity is verified in Lean (GP branch, LLE CW relation, mass-critical exponents, PPO clipping).
- **Inventory-wide screen** of the remaining 355 records: [Papers/InventoryScreen.md](Papers/InventoryScreen.md) and [References/inventory_screen.json](References/inventory_screen.json).
  - There are 251 accessible v1 full texts. None cites Reyes, WCT, PFF or RCA; all 23 string matches are false positives.
  - Nine records predate their related claim.
  - For 35 records, priority rests on unverified Zenodo dates.
  - This screen is chronology and citation only, not mathematical review.
- **No record examined in this pass shows direct, partial or potential adoption.**
- **New source errors** (each corrected version proved, each failure shown by counterexample):
  - #49: the α = 0 annihilation statement and an energy-sign pairing.
  - #56: the factor t₀² between Fig. 1 and eq. (8); and `R > 0` is not a stability criterion.
  - #23: the profile is C¹, not C².
  - GoR eq. (88) is not the Euler–Lagrange equation of eq. (87).
- **PFF:**
  - eq. (10), the band design and the instability criterion are verified;
  - the symbol is the Swift–Hohenberg operator (1977);
  - PFF plane waves cannot rotate (ω = 0), which bars PFF from the limit-cycle and time-crystal mechanisms of #68, #16, #19 and #11.
- **Next:** ranked batch 3 (physics #5, #12–#15, #18, #21, #22, #24–#27, #29–#31).

</details>


Fourth pass, source verification (2026-12-14): [f76dd27](https://github.com/rickyjreyes/wct-adoption/commit/f76dd27117ae7607591da6518d8cc3094d5fb0c1), [CI run 49380914450](https://github.com/rickyjreyes/wct-adoption/actions/runs/49380914450). **1094 project declarations (758 theorems)**, standard axioms only. Trojan scan: 55/55 files, 6,277 lines, 0 errors, replay passing. All 98 E10 candidates are adjudicated in [SemanticAudit/README](SemanticAudit/README.md#fourth-pass-receipt-source-verification); four premises in three theorems were weakened. Manuscript and completion matrix: [Papers/SourceVerification.md](Papers/SourceVerification.md).

- Full texts were read for 18/20 cases: 14 papers from the official arXiv GCS mirror, plus 4 non-mathematical reports. **Blocked:** WCT-03 (Nature Communications; the publisher and Research Square were unreachable) and WCT-04 (Zenodo was unreachable). No equations were invented for them.
- Source-verified Lean layers (`*Source.lean`, `D4NLSE.lean`) exist for WCT-01, 02, 05, 06 (source identity probable), 07, 08, 09, 10 and RCA-02, 04, 08, 09 (table arithmetic), 10. RCA-06 has no equations, and RCA-01/03/05/07 are not mathematical.
- **Source statements found false or misprinted** (each corrected version proved, each failure shown by counterexample):
  - WCT-02 eq. (16): "±" must be "+".
  - WCT-05 eq. (11): sin k should be 1−cos k.
  - WCT-08 eq. (28): the regularisation is not admissible at α=½.
  - WCT-10: the ramp factor is δ₀γ/8; the pair number goes as e^{2r}/4, not e^r; M21's 75 % is not the standard threshold-detector model.
  - RCA-02 Theorem 1: the literal invariant fails with declassification, and the dynamic rule does not enforce static RTW.
  - RCA-04 Proposition 4 is false; the strict variant is proved.
  - Also: the proof of RCA-04 Proposition 1 is invalid, although the statement holds.
  - Also: WCT-07 −2/9 requires λ_B=1 (λ_B is free in the source), and the selected minimum is three-fold degenerate.
- Relationships: no WCT or RCA result derives an external principal result without added assumptions. The exact bridges are still R14 ⇔ Koide cone (WCT-07 on that scalar level) and LatchRTW on the reset-free RCA-02 fragment. Specialisation: `ObservationRCA` is a special case of the RCA-04 artifact-review reduced model. Everything else is independent or reduced-model only.

Third pass: [58b4cd0](https://github.com/rickyjreyes/wct-adoption/commit/58b4cd0), [CI run 49360678637](https://github.com/rickyjreyes/wct-adoption/actions/runs/49360678637). **596 project declarations (383 theorems)**, standard axioms only. Trojan scan 42/42 files, 0 errors. 27 E10 candidates adjudicated; the 8 new ones are premises consumed by `linarith`/`nlinarith`/`positivity`, each backed by a necessity counterexample or the opposite-regime theorem. New: WCT-05 Bogoliubov stability and gauge momentum drag; RCA-04 artifact-review factorisation; RCA-06 infection ⇔ reachability with persistence necessity; RCA-09 role-gap refutes content-only correction. The RCA-06 title was corrected to ClawWorm.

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
- Source access limit (third pass, superseded by the fourth pass above): arxiv.org, zenodo.org and the Mathlib cache host were unreachable, so the third pass did no new full-text transcription. Results marked "reduced model" use standard equations for the setting and are not source-verified.
- No WCT or RCA result is shown to predict or derive an external principal result without added assumptions. No adoption or historical priority is certified.

Earlier baselines: `backup/verified-correspondence-ab2c3d9`, `backup/verified-partial-f15c126`, `backup/verified-starter-ea044c1`.
