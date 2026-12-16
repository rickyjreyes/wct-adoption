# WCT Adoption and Mathematical Correspondence

Research program of Richard J. Reyes. Tests whether independent research results can be recovered from Wave Confinement Theory (WCT), with a separate Recursive AI Drift (RCA) track. Similarity or chronology alone establishes neither adoption nor validation.

WCT starting reference: https://doi.org/10.5281/zenodo.15644222. Pin the exact relevant Reyes and external versions for every comparison.

## Adoption investigation

**Identity reconciliation (2026-12-15):** the fifth-pass batch used the wrong papers for 13 of the 15 requested cases. Inventory numbers are displayed ledger ranks, not internal ids. See the [reconciliation and crosswalk](Papers/IdentityReconciliation.md).

**Corrected 15-case investigation:** [Papers/AdoptionBatch1-Corrected.md](Papers/AdoptionBatch1-Corrected.md), keyed by permanent identifier.
- 11 cases accessible (full arXiv text), 4 blocked (#3, #4, #19, #35); no conclusion is drawn for blocked cases.
- New Lean modules: `External/Adoption/{SurfaceNematicMass, HyperbolicAngularLocalization, QuarticLugiatoLefever, TorsionGaugeWaveguide, StripeSolitonBending, RingSuperfluidKinetic, KoideEquipartition, CurveCompositionClosure}.lean`, bridge `Bridges/CurveClosureLocking.lean`, necessity counterexamples `Counterexamples/CorrectedBatchPremises.lean`.
- No accessible case cites Reyes/WCT, and none shows direct, partial or potential adoption. Inventory labels are unchanged; proposals are recorded separately as `audit_assessment` in `References/inventory.json`.

Also: the [DIRECT ADOPTION label review](Papers/AdoptionBatch2.md) (identities correct; proposals suspended) and the [citation and chronology screen](Papers/InventoryScreen.md) keyed by permanent identifier.

## First 20 cases

**Latest receipt:** 2112 project declarations (1554 theorems), standard axioms only; [CI run 49898828204](https://github.com/rickyjreyes/wct-adoption/actions/runs/49898828204). Publication-level correspondence (12 bridges against dated manuscript equations): [Papers/PublicationCorrespondence.md](Papers/PublicationCorrespondence.md). Cross-repository convergence: [Papers/ConvergenceAudit.md](Papers/ConvergenceAudit.md), [derivations and obstructions](Papers/CrossRepoDerivations.md), [E10 premise adjudication](SemanticAudit/E10Adjudication.md). Remaining verification obligations: [STATUS](STATUS.md).

[Case dossiers and Lean modules](References/First20.md): 10 WCT and 10 RCA. Exhaustive audit of all 1094 project declarations (758 theorems) passed [CI run 49380914450](https://github.com/rickyjreyes/wct-adoption/actions/runs/49380914450). The fourth pass compared each case with its full source text; see the [source-verification manuscript and completion matrix](Papers/SourceVerification.md). WCT-03 and WCT-04 are blocked by source access. See the [second-pass manuscript](Papers/SecondPass.md) for derivations, bridges and the falsified identities. These are partial source-grounded calculations and mathematical abstractions, not full source-faithful reproductions. [Status](STATUS.md) records exact verification and unresolved obligations.

See the [mathematical bridge manuscript](Papers/Bridges.md), [pinned sources](WCT/Pinned/README.md), and [semantic audit](SemanticAudit/README.md). External case modules are independent of Reyes modules; bridges are separate. Failed attempts, counterexamples, statistical qualifications, and evidence of adoption are distinguished.
