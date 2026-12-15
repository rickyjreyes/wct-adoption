# Inventory identity reconciliation (2026-12-15)

## 1. Finding

The fifth pass (commits 90aa06f–9b0b952) looked up each requested case "#N" by the `id`
field of the records in `overlap/*.js` (`rickyjreyes/rickyjreyes.github.io`, commit
`ec6b60a`). That is the wrong key. The numbers the user gives are the **displayed ledger
ranks**. In `overlap/index.html`, `domainRecords` sorts the track by `id`, then removes
PRIOR ART / CONTROL and ALTERNATIVE EXPLANATION rows. `renderLedger` numbers the remaining
rows `i+1`. Rank and `id` therefore diverge after every hidden row.

**Verification.** All four anchors supplied by the user match the displayed rank exactly
and do not match the `id`:

| Displayed rank | Permanent ID | Internal id |
|---|---|---|
| 100 | arXiv 2611.03459 | 109 |
| 35 | 10.1364/OL.603068 | 39 |
| 37 | 10.1063/5.0331589 | 41 |
| 56 | arXiv 2607.29174 | 63 |

A further sign of the error: two papers the fifth pass investigated as "#35" and "#37"
(Blum et al.; Willcox et al.) are ALTERNATIVE EXPLANATION rows. They do not appear in the
ledger at all.

The site's history was checked commit by commit (40 commits touching `overlap/`). The
internal ids of the four anchors never equal the requested numbers, so the error is not a
later renumbering. It is a key-mapping error in this audit.

**Primary key from now on.** The permanent identifier (DOI, or URL where there is no DOI).
The internal id and displayed rank are recorded as attributes only.

## 2. The 15 requested cases: correct versus used identity

| Requested rank | Correct record (permanent ID; internal id) | Fifth pass actually used (permanent ID; internal id → true displayed rank) | Identity | PDF used | Lean module | Chronology / dossier / classification |
|---|---|---|---|---|---|---|
| 100 | 10.48550/arXiv.2611.03459 — Aberration stabilized light bullets in normal dispersion injected Kerr resonators (Yannick Fleck et al.; id 109) | 10.1038/s41598-025-96385-w — Deep learning for simultaneous phase and amplitude identification in c (id 100 → rank 92) | **MISMATCH** | — | none (blocked) | **quarantined** for this rank |
| 28 | 10.48550/arXiv.2605.19183 — Mass Generation from Embedding Geometry in Surface Nematics (J. A. Santiago et al.; id 29) | 10.1016/j.physleta.2026.131477 — Gravitational buckling of the complex ray: A geometric origin of the S (id 28 → rank 27) | **MISMATCH** | — | none (blocked) | **quarantined** for this rank |
| 49 | 10.48550/arXiv.2512.21940 — Local Sources of Phase Curvature and Rigidity in Finite Quantum Matter (Riccardo Castagna et al.; id 56) | 10.48550/arXiv.2608.19694 — Dissipation-tunable extended and localized steady states in a non-diso (id 49 → rank 43) | **MISMATCH** | 2608.19694v1 | External/Adoption/DissipativeBondSelection.lean | **quarantined** for this rank |
| 56 | 10.48550/arXiv.2607.29174 — Curvature-amplified angular localization of radially localized states (Hiroyuki Shima et al.; id 63) | 10.48550/arXiv.2512.21940 — Local Sources of Phase Curvature and Rigidity in Finite Quantum Matter (id 56 → rank 49) | **MISMATCH** | 2512.21940v1 | External/Adoption/PhaseRigidity.lean | **quarantined** for this rank |
| 68 | 10.48550/arXiv.2612.12574 — Soliton Interactions and Bound States in the Quartic Lugiato Lefever Equation (Robert J. Decker et al.; id 76) | 10.1103/xb4r-9wxk — Quantum limit cycles with continuous symmetries from coherent parametr (id 68 → rank 60) | **MISMATCH** | 2604.25864v1,v2 | External/Adoption/ParametricLimitCycle.lean | **quarantined** for this rank |
| 3 | 10.1038/s41467-026-77059-1 — Photon trapping in a time cavity flying at the speed of light (Ihar Babushkin et al.; id 3) | 10.1038/s41467-026-77059-1 — Photon trapping in a time cavity flying at the speed of light (id 3 → rank 3) | MATCH | — | earlier TimeCavity (WCT-03) | valid for this rank |
| 4 | 10.5281/zenodo.21195612 — The Geometric Origin of the Koide Relation in the DSM-861 Vorton Manifold: The Lepton Mass Ratio as an Exact 45° Topological Inclination (Michael Aksman et al.; id 4) | 10.5281/zenodo.21195612 — The Geometric Origin of the Koide Relation in the DSM-861 Vorton Manif (id 4 → rank 4) | MATCH | — | earlier VortonKoide (WCT-04) | valid for this rank |
| 11 | 10.48550/arXiv.2606.03725 — Torsion-induced gauge structure in curved quantum waveguides (Xu-Yang Hou et al.; id 12) | 10.48550/arXiv.2607.07340 — Time domain Stokes mechanism of pair correlated k gap solitons in nonl (id 11 → rank 10) | **MISMATCH** | 2607.07340v1 (earlier pass) | earlier KGapSolitons* (WCT-10) | **quarantined** for this rank |
| 16 | 10.48550/arXiv.2511.03208 — Finding the stable mechanism of ring solitons in two-dimensional Fermi superfluids (Hao-Xuan Sun et al.; id 17) | 10.1038/s44455-026-00043-8 — Carrier drift modulation and hyperbolic time crystals (id 16 → rank 15) | **MISMATCH** | 2601.00547v1 | External/Adoption/CarrierDriftHyperbolic.lean | **quarantined** for this rank |
| 17 | 10.48550/arXiv.2606.25687 — Self-Organized Stabilization of Straight Dark Solitons in Stripe Supersolids (Koushik Mukherjee et al.; id 18) | 10.48550/arXiv.2511.03208 — Finding the stable mechanism of ring solitons in two-dimensional Fermi (id 17 → rank 16) | **MISMATCH** | 2511.03208v1,v2 | External/Adoption/RingSolitonNegativeMass.lean | **quarantined** for this rank |
| 19 | 10.1063/5.0331446 — Localized dynamic patterns in the complex cubic-quintic Swift-Hohenberg equation in one and two dimensions (Hannes Uecker et al.; id 20) | 10.48550/arXiv.2608.00618 — Generation and manipulation of multipole and vortex events in (1+1)-di (id 19 → rank 18) | **MISMATCH** | 2608.00618v1 | External/Adoption/SpacetimeEvents.lean | **quarantined** for this rank |
| 20 | 10.1140/epjd/s10053-026-01252-6 — Phase-space origin of superfluid stability in ring Bose-Einstein condensates (M. O. C. Pires et al.; id 21) | 10.1063/5.0331446 — Localized dynamic patterns in the complex cubic-quintic Swift-Hohenber (id 20 → rank 19) | **MISMATCH** | — | none (blocked); WCT/Formalized/PhaseFluxField.lean pff_symbol_is_swift_hohenberg | **quarantined** for this rank |
| 23 | 10.48550/arXiv.2608.19277 — Effective flavor interaction for the charged-lepton mass hierarchy and the Koide relation (Olivier Rousselle et al.; id 24) | 10.1103/v6pf-rgv8 — Curvature-Induced Magnon Frequency Combs (id 23 → rank 22) | **MISMATCH** | 2512.14283v1,v2 | External/Adoption/CurvedMagnonProfile.lean | **quarantined** for this rank |
| 35 | 10.1364/OL.603068 — Perfect soliton crystals in Kerr optical cavities with pure-quartic dispersion (Krupamaya Panda et al.; id 39) | 10.48550/arXiv.2609.21033 — Self-Similar Mass Spectra of Hierarchical Black Hole Mergers (id 35 → hidden: ALTERNATIVE EXPLANATION) | **MISMATCH** | 2609.21033v1 | External/Adoption/MergerCoagulation.lean | **quarantined** for this rank |
| 37 | 10.1063/5.0331589 — Coupling between Phase Separation and Geometry on a Closed Elastic Curve: Free Energy Minimization and Dynamics (Hanchun Wang et al.; id 41) | 10.48550/arXiv.2508.20787 — New gravitational-wave data support a bimodal black-hole mass distribu (id 37 → hidden: ALTERNATIVE EXPLANATION) | **MISMATCH** | 2508.20787v1 | External/Adoption/ChirpMass.lean | **quarantined** for this rank |

**Result: 2 of 15 match (#3, #4) and 13 are mismatched.**

Four mismatched studies happen to be the correct paper for another requested rank. Their
mathematics can be reused for that rank, but none of their classifications transfers
automatically:

| Paper studied | Fifth pass called it | Correct for requested rank |
|---|---|---|
| 2512.21940 (Castagna) | "#56" | #49 |
| 2511.03208 (ring solitons) | "#17" | #16 |
| 10.1063/5.0331446 (Uecker et al.; blocked) | "#20" | #19 |
| 2611.03459 (Fleck et al.) | batch 2, "#109" | #100 |

## 3. Correct identities, verified against permanent identifiers

Sources:

- Crossref (`api.crossref.org`) for journal DOIs.
- The arXiv API (`export.arxiv.org`) for arXiv metadata, journal references and preprint
  searches.
- arXiv full texts from the arXiv dataset mirror on Google Cloud Storage.

| Rank | Permanent ID | Title | Authors | Publication history | Full text |
|---|---|---|---|---|---|
| 100 | 10.48550/arXiv.2611.03459 | Aberration stabilized light bullets in normal dispersion injected Kerr resonators | Fleck, Seidel, Yelo-Sarrión, Javaloyes, Gurevich | arXiv v1 2026-11-02 | v1 |
| 28 | 10.48550/arXiv.2605.19183 | Mass Generation from Embedding Geometry in Surface Nematics | J. A. Santiago, F. Monroy | arXiv v1 2026-05-18 | v1 |
| 49 | 10.48550/arXiv.2512.21940 | Local Sources of Phase Curvature and Rigidity in Finite Quantum Matter | R. Castagna | arXiv v1 2025-12-26 | v1 |
| 56 | 10.48550/arXiv.2607.29174 | Curvature-amplified angular localization of radially localized states | H. Shima | arXiv v1 2026-07-31 | v1 |
| 68 | 10.48550/arXiv.2612.12574 | Soliton Interactions and Bound States in the Quartic Lugiato–Lefever Equation | Decker, Demirkaya, de Sterke, Kevrekidis, Lustri, Runge | arXiv v1 2026-12-08 | v1 |
| 3 | 10.1038/s41467-026-77059-1 | Photon trapping in a time cavity flying at the speed of light | Babushkin, Melchert, Morgner, Demircan | Nat. Commun., published 2026-08-29 (Crossref); no arXiv preprint found | **BLK** |
| 4 | 10.5281/zenodo.21195612 | The Geometric Origin of the Koide Relation in the DSM-861 Vorton Manifold | M. Aksman | Zenodo (unreachable) | **BLK** |
| 11 | 10.48550/arXiv.2606.03725 | Torsion-induced gauge structure in curved quantum waveguides | Hou, Gao, Guo | arXiv v1 2026-06-02, v2 2026-09-02; Phys. Rev. A 114, 022216 (2026), doi 10.1103/sr2d-dlh6 | v1, v2 |
| 16 | 10.48550/arXiv.2511.03208 | Finding the stable mechanism of ring solitons in two-dimensional Fermi superfluids | Sun, Cheng, Peng, Li, Zou | v1 2025-11-05, v2 2026-01-13; Phys. Rev. A 113, 013327 (2026), doi 10.1103/b7vy-bs5b | v1, v2 |
| 17 | 10.48550/arXiv.2606.25687 | Self-Organized Stabilization of Straight Dark Solitons in Stripe Supersolids | K. Mukherjee, H. Saito | arXiv v1 2026-06-24 | v1 |
| 19 | 10.1063/5.0331446 | Localized dynamic patterns in the complex cubic–quintic Swift–Hohenberg equation in one and two dimensions | Uecker, Verschueren, Knobloch | Chaos, online 2026-07-17 (Crossref); no 2026 arXiv preprint found | **BLK** |
| 20 | 10.1140/epjd/s10053-026-01252-6 | Phase-space origin of superfluid stability in ring Bose–Einstein condensates | M. O. C. Pires | EPJ D, online 2026-09-18 (Crossref); preprint arXiv 2604.12030 v1 2026-04-13 | preprint v1 |
| 23 | 10.48550/arXiv.2608.19277 | Effective flavor interaction for the charged-lepton mass hierarchy and the Koide relation | O. Rousselle | v1 2026-08-18, v2 2026-09-10, v3 2026-10-26 | v1–v3 |
| 35 | 10.1364/OL.603068 | Perfect soliton crystals in Kerr optical cavities with pure-quartic dispersion | Panda, Silvestri, Coen, Monat, Grillet, de Sterke, Runge | Opt. Lett., Crossref record created 2026-06-18, published 2026-07-13; no arXiv preprint found | **BLK** |
| 37 | 10.1063/5.0331589 | Coupling between Phase Separation and Geometry on a Closed Elastic Curve: Free Energy Minimization and Dynamics | H. Wang, R. Adhikari, M. E. Cates | arXiv 2602.22977 v1 2026-02-26, v2 2026-06-18; J. Chem. Phys. 164, 234902 (2026) (arXiv journal_ref; DOI not yet in Crossref) | v1, v2 |

## 4. Fifth-pass artifact audit

| Artifact | Defect | Disposition |
|---|---|---|
| `Papers/AdoptionBatch1.md` | 13/15 sections describe the wrong paper | **Quarantined**: moved to `Papers/Quarantine/AdoptionBatch1-fifth-pass.md` with a banner. All its chronology comparisons, classifications ("reclassified", "independent", "excluded by chronology") and attribution statements are withdrawn for the requested ranks. |
| Lean modules `External/Adoption/{DissipativeBondSelection, PhaseRigidity, ParametricLimitCycle, CarrierDriftHyperbolic, RingSolitonNegativeMass, SpacetimeEvents, CurvedMagnonProfile, MergerCoagulation, ChirpMass}.lean` | headers said "Inventory #N" using internal ids | **Preserved.** The mathematics is valid for the paper each module names. Headers now give the permanent identifier, internal id and displayed rank, plus a note on the identity error. No adoption conclusion is attached to any module. |
| `WCT/Formalized/PhaseFluxField.lean` | none (Reyes side; no external identity) | Preserved. The obstruction "PFF plane waves have ω = 0" is a statement about PFF, valid independently of any case. |
| `External/Adoption/{LightBulletAberration, GrossPitaevskiiBranch, BiharmonicBlowupScaling}.lean`, `RCA/External/Adoption/ShadowMemoryClip.lean` | headers used internal ids (#109, #220, #261, #325) | Identity correct (selected by label and DOI). Headers relabelled. `LightBulletAberration` is the correct paper for requested #100. |
| `Counterexamples/AdoptionBatchPremises.lean` | none | Preserved: premise-necessity results about the Lean statements. |
| `Papers/AdoptionBatch2.md` | internal ids used as ranks; reclassification proposals | Identity note added. Reclassification proposals **suspended**; inventory labels unchanged. |
| `Papers/InventoryScreen.md`, `References/inventory_screen.json` | keyed by internal id called "rank"; excluded the wrong 15 records | **Regenerated**, keyed by permanent identifier, with internal id and displayed rank. It excludes only the DOI-keyed first-20 cases and marks the correct requested 15. |
| `References/inventory.json` (16 `INV-xxx` entries) | keys and `inventory_rank` were internal ids; `relationship` held fifth-pass conclusions | **Re-keyed** by permanent identifier (`PID:<id>`), with `internal_id` and `display_rank`. `relationship` reset to the unchanged inventory label. Fifth-pass conclusions moved to `quarantined_fifth_pass_assessment`. Entries for the correct requested records added by the corrected investigation. |
| `STATUS.md`, `README.md`, `SemanticAudit/README.md` | summarised the fifth-pass conclusions | Updated with the reconciliation notice. The CI receipts (build and audits) stay valid, because they are about Lean code, not case identity. |
| Chronology comparisons in batch 1 | compared the wrong external dates with the claim dates | Withdrawn for the requested ranks. They remain true as facts about the papers actually examined, which are recorded in the crosswalk by permanent identifier. |
| "Next batch" queue (physics #5, #12, …) | internal ids | Withdrawn. Future batches will be listed by displayed rank and permanent identifier. |
| First-20 cases (`WCT-01…10`, `RCA-01…10`) | checked | **Not affected.** They were keyed by DOI from the user's table. For reference, their displayed ranks are WCT-01…04 → 1–4 and WCT-05…10 → 5–10. |

## 5. Complete crosswalk

`References/identity_crosswalk.json` lists all 383 inventory records (300 physics, 83 AI/RCA)
at `ec6b60a`. For each it gives:

- the permanent identifier and URL;
- the track, internal id and displayed rank, or `hidden_from_ledger` (14 physics and 2
  AI/RCA rows are hidden as PRIOR ART / CONTROL or ALTERNATIVE EXPLANATION);
- the title, authors and venue;
- the inventory label and the related Reyes claim.

The inventory has not changed since the request: the latest commit touching `overlap/` is
`ec6b60a` (2026-12-11), so the request's numbering and the current numbering are the same.

## 6. Rules applied going forward

- No adoption or non-adoption conclusion is drawn for inaccessible or wrongly identified
  sources.
- Inventory classifications are not modified until the source identity and the
  mathematical evidence are both verified. Proposed changes are recorded separately as
  proposals.
- The corrected 15-case investigation is in `Papers/AdoptionBatch1-Corrected.md`.
