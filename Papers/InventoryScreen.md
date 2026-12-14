# Inventory-wide citation and chronology screen (2026-12-14)

This ledger covers the **355 inventory records** that were not among the first twenty
cases or ranked batch 1: 278 physics and 77 AI/RCA records from `overlap/*.js` in
`rickyjreyes/rickyjreyes.github.io`. Every record is listed in rank order. None is
sampled or skipped. The machine-readable copy is `References/inventory_screen.json`.

This is **not** a mathematical verification. It establishes, for every record, two things
that can be checked mechanically:

1. **Chronology.** The external v1 date is compared with the inventory's Reyes claim date.
   The v1 date comes from the arXiv stamp in the v1 PDF, or, when the stamp is missing, from
   the month in the arXiv identifier.
2. **Citation screen.** The full v1 text, reference list included, is searched for
   `Reyes`, `Wave Confinement`, `WCT`, `Phase-Flux Field`, `Recursive AI Drift`,
   `Resonance-Confinement`, every Zenodo DOI in the 15–22 million range, and each of the 28
   Reyes DOIs in `publications.json`. Each match was inspected.

Mathematical comparison (equations, Lean formalisation, obstructions) is done separately,
in ranked batches. See `Papers/AdoptionBatch1.md`, `Papers/AdoptionBatch2.md` and the
queue in §4.

## 1. Results

**Access.** 251 records had a retrievable arXiv v1 full text. 104 are journal- or
Zenodo-only, or have no arXiv identifier. Their full texts were blocked from this
environment, and they are marked BLK.

**Citation screen.** In all 251 accessible full texts there is **no citation of Reyes,
WCT, PFF or RCA, and no Reyes Zenodo DOI.** There were 23 string matches, all false
positives:

- 17 are other authors named Reyes: J. R. Reyes-Ayona (photonic time crystals),
  J. D. Co-Reyes (LLM self-correction), M. Ibarra-Reyes, K. G. Reyes, and S. Reyes (LIGO).
- 6 are non-Reyes Zenodo records, such as data releases.

**Chronology:**

| Track | Postdates claim | Predates claim | Undetermined (BLK) | No claim date |
|---|---|---|---|---|

| physics | 182 | 7 | 86 | 3 |
| AI/RCA | 57 | 2 | 18 | 0 |

**Records that predate the related Reyes claim.** For these, adoption from that claim is
chronologically excluded:

| # | Track | Inventory label | External v1 | Claim | Claim date | Title |
|---|---|---|---|---|---|---|
| 44 | physics | METHODOLOGICAL RESOURCE | 2025-07-11 | WCT-SPEC-001 | 2025-09-16 | Mining the Alerts: A Preliminary Catalog of Compact Binaries from the Fourth Observing Run |
| 79 | physics | METHODOLOGICAL RESOURCE | 2025-10-22 | WCT-PHOTO-001 | 2025-12 | Adaptive Laser Beam Engineering with Coherent Beam Combining for Efficient Power Delivery |
| 101 | physics | PRIOR ART / CONTROL | 2025-08 | WCT-PFF-001 | 2025-09-08 | Multipulse Soliton Attractors Facilitated by High-Birefringence Fibers |
| 134 | physics | PRIOR ART / CONTROL | 2025-08-18 | WCT-PFF-001 | 2025-09-08 | Next-generation soliton frequency combs in photonic-crystal and nanocomposite microresonators |
| 138 | physics | PRIOR ART / CONTROL | 2025-04-28 | WCT-PFF-001 | 2025-09-08 | Nonlinear states of the conservative complex Swift-Hohenberg equation |
| 175 | physics | STRUCTURAL OVERLAP | 2025-06 | WCT-PHOTO-001 | 2025-12 | NEO-PGA: Nonvolatile electro-optically programmable gate array |
| 186 | physics | EMPIRICAL CONVERGENCE | 2025-07 | WCT-PFF-001 | 2025-09-08 | Observation of wave amplification and temporal topological state in a genuine photonic time crystal |
| 367 | ai | PRIOR ART / CONTROL | 2025-02-26 | WCT-AI-001 | 2025-06-11 | Stay Focused: Problem Drift in Multi-Agent Debate |
| 381 | ai | PRIOR ART / CONTROL | 2025-02-04 | WCT-AI-001 | 2025-06-11 | Fully Autonomous AI Agents Should Not be Developed |

Records #79 and #175 are labelled METHODOLOGICAL RESOURCE and STRUCTURAL OVERLAP, and #186
is labelled EMPIRICAL CONVERGENCE. All three predate their claim, so any adoption reading is
excluded, although the labels themselves can stand as non-attributive descriptions. #186 is
by Reyes-Ayona's field (photonic time crystals) and cites J. R. Reyes-Ayona, who is not
R. J. Reyes.

**Chronology caveat.** Claim dates come from the inventory. For several claims, the
earliest commit-verified Reyes copy in `rickyjreyes/geometry_of_resonance` is later than
the claim date:

- PFF-001: claim 2025-09-08; verified copy 2025-11-14.
- SPEC-001 and MASS-002: verified copy 2025-11-14.
- AI-001 (RCA), COMP-001 and EXP-001: verified copy 2026-06-03.

Zenodo could not be reached to confirm the deposit dates. **35 records** fall between a
claim date and the verified copy: 31 under AI-001, 3 under PFF-001 and 1 under COMP-001.
For these, "postdates claim" rests on the unverified Zenodo date. They are marked
`chron_note` in the JSON.

## 2. What the screen does and does not show

- **Shown.** No accessible external text in the remaining inventory documents a
  connection to Reyes's work. Every "postdates claim" entry is therefore, at most,
  convergence or overlap pending mathematical review. A post-date alone is not evidence of
  adoption.
- **Not shown.** Absence of a citation does not prove independence. The BLK records have
  not been screened. Later arXiv versions and published versions were not screened, so
  the result covers v1 only.

## 3. Ledger (rank order)

| # | Track | Inventory label | Claim (date) | Access | External v1 | Chronology | Citation screen |
|---|---|---|---|---|---|---|---|
| 5 | physics | ALTERNATIVE EXPLANATION | WCT-SPEC-001 (2025-09-16) | full v1 | 2026-05-26 | postdates claim | none |
| 12 | physics | POST-DATE CONVERGENCE | WCT-MASS-002 (2025-11-11) | full v1 | 2026-06-02 | postdates claim | none |
| 13 | physics | POST-DATE CONVERGENCE | WCT-FUSION-001 (2026-04-14) | full v1 | 2026-05-11 | postdates claim | none |
| 14 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 15 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 18 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-06-24 | postdates claim | none |
| 21 | physics | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | BLK | — | undetermined (BLK) | not screened |
| 22 | physics | EMPIRICAL CONVERGENCE | WCT-CORE-001 (2025-04-22) | BLK | — | undetermined (BLK) | not screened |
| 24 | physics | POST-DATE CONVERGENCE | — (—) | full v1 | 2026-08-18 | no claim date | none |
| 25 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 26 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 27 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-06-23 | postdates claim | none |
| 29 | physics | POST-DATE CONVERGENCE | WCT-MASS-002 (2025-11-11) | full v1 | 2026-05-18 | postdates claim | none |
| 30 | physics | STRUCTURAL OVERLAP | WCT-CORE-001 (2025-04-22) | BLK | — | undetermined (BLK) | not screened |
| 31 | physics | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-07-31 | postdates claim | none |
| 32 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 33 | physics | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-09-25 | postdates claim | none |
| 34 | physics | INSTITUTIONAL RESPONSE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 36 | physics | ALTERNATIVE EXPLANATION | WCT-SPEC-001 (2025-09-16) | BLK | — | undetermined (BLK) | not screened |
| 38 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 39 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 40 | physics | EMPIRICAL CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-08-17 | postdates claim | none |
| 41 | physics | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | BLK | — | undetermined (BLK) | not screened |
| 42 | physics | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | BLK | — | undetermined (BLK) | not screened |
| 43 | physics | ALTERNATIVE EXPLANATION | WCT-KOIDE-001 (2025-12-10) | BLK | — | undetermined (BLK) | not screened |
| 44 | physics | METHODOLOGICAL RESOURCE | WCT-SPEC-001 (2025-09-16) | full v1 | 2025-07-11 | predates claim | none |
| 45 | physics | STRUCTURAL OVERLAP | WCT-PFF-001 (2025-09-08) | full v1 | 2026-07-12 | postdates claim | none |
| 46 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 47 | physics | ALTERNATIVE EXPLANATION | WCT-LEPTON-001 (2026-03-10) | BLK | — | undetermined (BLK) | not screened |
| 48 | physics | EMPIRICAL CONVERGENCE | WCT-FUSION-001 (2026-04-14) | BLK | — | undetermined (BLK) | not screened |
| 50 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-09 | postdates claim | none |
| 51 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-09-21 | postdates claim | none |
| 52 | physics | ALTERNATIVE EXPLANATION | WCT-LEPTON-001 (2026-03-10) | full v1 | 2026-05-24 | postdates claim | none |
| 53 | physics | POST-DATE CONVERGENCE | WCT-MASS-002 (2025-11-11) | full v1 | 2026-01-29 | postdates claim | none |
| 54 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2025-09-12 | postdates claim † | none |
| 55 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-08-14 | postdates claim | none |
| 57 | physics | STRUCTURAL OVERLAP | WCT-FUSION-001 (2026-04-14) | full v1 | 2026-06-14 | postdates claim | none |
| 58 | physics | POST-DATE CONVERGENCE | WCT-FUSION-001 (2026-04-14) | BLK | — | undetermined (BLK) | not screened |
| 59 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 60 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 61 | physics | POST-DATE CONVERGENCE | — (—) | BLK | — | undetermined (BLK) | not screened |
| 62 | physics | EMPIRICAL CONVERGENCE | WCT-MASS-002 (2025-11-11) | full v1 | 2026-02-16 | postdates claim | none |
| 63 | physics | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-07-31 | postdates claim | none |
| 64 | physics | ALTERNATIVE EXPLANATION | WCT-LEPTON-001 (2026-03-10) | full v1 | 2026-06-09 | postdates claim | none |
| 65 | physics | EMPIRICAL CONVERGENCE | WCT-MASS-002 (2025-11-11) | BLK | — | undetermined (BLK) | not screened |
| 66 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-08-21 | postdates claim | none |
| 67 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 69 | physics | POST-DATE CONVERGENCE | WCT-MASS-002 (2025-11-11) | BLK | — | undetermined (BLK) | not screened |
| 70 | physics | EMPIRICAL CONVERGENCE | WCT-FUSION-001 (2026-04-14) | full v1 | 2026-09-16 | postdates claim | none |
| 71 | physics | METHODOLOGICAL RESOURCE | WCT-SPEC-001 (2025-09-16) | full v1 | 2026-09-21 | postdates claim | none |
| 72 | physics | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-09-16 | postdates claim | none |
| 73 | physics | INSTITUTIONAL RESPONSE | — (—) | BLK | — | undetermined (BLK) | not screened |
| 74 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-11-07 | postdates claim | none |
| 75 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-11-09 | postdates claim | none |
| 76 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-12-08 | postdates claim | none |
| 77 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 78 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-30 | postdates claim | none |
| 79 | physics | METHODOLOGICAL RESOURCE | WCT-PHOTO-001 (2025-12) | full v1 | 2025-10-22 | predates claim | none |
| 80 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 81 | physics | EMPIRICAL CONVERGENCE | WCT-COMP-001 (2025-05-07) | full v1 | 2025-07 | postdates claim † | none |
| 82 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 83 | physics | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-09-02 | postdates claim | none |
| 84 | physics | STRUCTURAL OVERLAP | WCT-SPEC-001 (2025-09-16) | BLK | — | undetermined (BLK) | not screened |
| 85 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-09-10 | postdates claim | none |
| 86 | physics | STRUCTURAL OVERLAP | WCT-CORE-001 (2025-04-22) | full v1 | 2026-09-10 | postdates claim | none |
| 87 | physics | STRUCTURAL OVERLAP | WCT-MASS-001 (2025-10-27) | BLK | — | undetermined (BLK) | not screened |
| 88 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-07-07 | postdates claim | none |
| 89 | physics | STRUCTURAL OVERLAP | WCT-FUSION-001 (2026-04-14) | full v1 | 2026-06-11 | postdates claim | none |
| 90 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-05-14 | postdates claim | none |
| 91 | physics | POST-DATE CONVERGENCE | WCT-MASS-002 (2025-11-11) | full v1 | 2026-08 | postdates claim | none |
| 92 | physics | POST-DATE CONVERGENCE | WCT-MASS-002 (2025-11-11) | BLK | — | undetermined (BLK) | not screened |
| 93 | physics | EMPIRICAL CONVERGENCE | WCT-MASS-002 (2025-11-11) | BLK | — | undetermined (BLK) | not screened |
| 94 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-09 | postdates claim | none |
| 95 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-09-03 | postdates claim | none |
| 96 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-09-02 | postdates claim | none |
| 97 | physics | EMPIRICAL CONVERGENCE | WCT-LEPTON-001 (2026-03-10) | full v1 | 2026-04 | postdates claim | none |
| 98 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-11-23 | postdates claim | none |
| 99 | physics | STRUCTURAL OVERLAP | WCT-CORE-001 (2025-04-22) | BLK | — | undetermined (BLK) | not screened |
| 101 | physics | PRIOR ART / CONTROL | WCT-PFF-001 (2025-09-08) | full v1 | 2025-08 | predates claim | none |
| 102 | physics | METHODOLOGICAL RESOURCE | WCT-CRYPTO-001 (2025-12-01) | full v1 | 2026-05 | postdates claim | none |
| 103 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-07-21 | postdates claim | none |
| 104 | physics | EMPIRICAL CONVERGENCE | WCT-SPEC-001 (2025-09-16) | BLK | — | undetermined (BLK) | not screened |
| 105 | physics | POST-DATE CONVERGENCE | WCT-MASS-002 (2025-11-11) | BLK | — | undetermined (BLK) | not screened |
| 106 | physics | STRUCTURAL OVERLAP | WCT-SPEC-001 (2025-09-16) | BLK | — | undetermined (BLK) | not screened |
| 107 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-09-03 | postdates claim | none |
| 108 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-09-10 | postdates claim | none |
| 109 | physics | DIRECT ADOPTION | WCT-PFF-001 (2025-09-08) | full v1 | 2026-11-02 | postdates claim | none |
| 110 | physics | POST-DATE CONVERGENCE | WCT-MASS-002 (2025-11-11) | BLK | — | undetermined (BLK) | not screened |
| 111 | physics | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | BLK | — | undetermined (BLK) | not screened |
| 112 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-04 | postdates claim | none |
| 113 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 114 | physics | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2025-12-19 | postdates claim | none |
| 115 | physics | STRUCTURAL OVERLAP | WCT-FUSION-001 (2026-04-14) | full v1 | 2026-07-13 | postdates claim | none |
| 116 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-09 | postdates claim | none |
| 117 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 118 | physics | STRUCTURAL OVERLAP | WCT-PHOTO-001 (2025-12) | full v1 | 2026-05 | postdates claim | none |
| 119 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-03-06 | postdates claim | none |
| 120 | physics | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-09-18 | postdates claim | none |
| 121 | physics | ALTERNATIVE EXPLANATION | WCT-KOIDE-001 (2025-12-10) | full v1 | 2026-05-10 | postdates claim | none |
| 122 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-11-03 | postdates claim | none |
| 123 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 124 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-11-05 | postdates claim | none |
| 125 | physics | EMPIRICAL CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-11-13 | postdates claim | none |
| 126 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-11-22 | postdates claim | none |
| 127 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-12-02 | postdates claim | none |
| 128 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-12-08 | postdates claim | none |
| 129 | physics | STRUCTURAL OVERLAP | WCT-PHOTO-001 (2025-12) | BLK | — | undetermined (BLK) | not screened |
| 130 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-06-21 | postdates claim | none |
| 131 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-07-01 | postdates claim | none |
| 132 | physics | STRUCTURAL OVERLAP | WCT-PHOTO-001 (2025-12) | BLK | — | undetermined (BLK) | not screened |
| 133 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-07-20 | postdates claim | none |
| 134 | physics | PRIOR ART / CONTROL | WCT-PFF-001 (2025-09-08) | full v1 | 2025-08-18 | predates claim | none |
| 135 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-09-02 | postdates claim | none |
| 136 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 137 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-07-13 | postdates claim | none |
| 138 | physics | PRIOR ART / CONTROL | WCT-PFF-001 (2025-09-08) | full v1 | 2025-04-28 | predates claim | none |
| 139 | physics | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-07-09 | postdates claim | none |
| 140 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-05-07 | postdates claim | none |
| 141 | physics | METHODOLOGICAL RESOURCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-08-25 | postdates claim | none |
| 142 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-12-05 | postdates claim | none |
| 143 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 144 | physics | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-08-11 | postdates claim | none |
| 145 | physics | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-10-23 | postdates claim | none |
| 146 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-07 | postdates claim | none |
| 147 | physics | METHODOLOGICAL RESOURCE | WCT-PHOTO-001 (2025-12) | full v1 | 2026-04-24 | postdates claim | none |
| 148 | physics | STRUCTURAL OVERLAP | WCT-FUSION-001 (2026-04-14) | full v1 | 2026-04-16 | postdates claim | none |
| 149 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-07-06 | postdates claim | none |
| 150 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-11-04 | postdates claim | none |
| 151 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-11-16 | postdates claim | none |
| 152 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-06-23 | postdates claim | none |
| 153 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-04-10 | postdates claim | none |
| 154 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-12-03 | postdates claim | none |
| 155 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 156 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2025-10-03 | postdates claim † | none |
| 157 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-02-04 | postdates claim | none |
| 158 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 159 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2025-11-01 | postdates claim † | none |
| 160 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-08-12 | postdates claim | none |
| 161 | physics | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-09-10 | postdates claim | none |
| 162 | physics | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | BLK | — | undetermined (BLK) | not screened |
| 163 | physics | POST-DATE CONVERGENCE | WCT-MASS-002 (2025-11-11) | full v1 | 2026-08-01 | postdates claim | none |
| 164 | physics | STRUCTURAL OVERLAP | WCT-CORE-001 (2025-04-22) | BLK | — | undetermined (BLK) | not screened |
| 165 | physics | STRUCTURAL OVERLAP | WCT-SPEC-001 (2025-09-16) | full v1 | 2026-09-28 | postdates claim | none |
| 166 | physics | POST-DATE CONVERGENCE | WCT-SPEC-001 (2025-09-16) | BLK | — | undetermined (BLK) | not screened |
| 167 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 168 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 169 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-12-03 | postdates claim | none |
| 170 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 171 | physics | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-09-02 | postdates claim | none |
| 172 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-11-03 | postdates claim | none |
| 173 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 174 | physics | POST-DATE CONVERGENCE | WCT-SPEC-001 (2025-09-16) | full v1 | 2026-03-17 | postdates claim | none |
| 175 | physics | STRUCTURAL OVERLAP | WCT-PHOTO-001 (2025-12) | full v1 | 2025-06 | predates claim | none |
| 176 | physics | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-05-18 | postdates claim | none |
| 177 | physics | STRUCTURAL OVERLAP | WCT-SPEC-001 (2025-09-16) | full v1 | 2026-09-01 | postdates claim | none |
| 178 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-19 | postdates claim | none |
| 179 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-22 | postdates claim | none |
| 180 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 181 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-12-07 | postdates claim | none |
| 182 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-31 | postdates claim | none |
| 183 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 184 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 185 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 186 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2025-07 | predates claim | none |
| 187 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-05-14 | postdates claim | none |
| 188 | physics | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2025-08-31 | postdates claim | none |
| 189 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-07-16 | postdates claim | none |
| 190 | physics | METHODOLOGICAL RESOURCE | WCT-DIM-001 (2025-08-13) | full v1 | 2026-10-23 | postdates claim | none |
| 191 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 192 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 193 | physics | STRUCTURAL OVERLAP | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 194 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-12-02 | postdates claim | none |
| 195 | physics | EMPIRICAL CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2025-07-26 | postdates claim | none |
| 196 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-05 | postdates claim | none |
| 197 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-05-19 | postdates claim | none |
| 198 | physics | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2025-06-02 | postdates claim | none |
| 199 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 200 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-17 | postdates claim | none |
| 201 | physics | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-10-21 | postdates claim | none |
| 202 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-06-26 | postdates claim | none |
| 203 | physics | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-06-22 | postdates claim | none |
| 204 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-06-21 | postdates claim | none |
| 205 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-08-14 | postdates claim | none |
| 206 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-23 | postdates claim | none |
| 207 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-04-15 | postdates claim | none |
| 208 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2025-12-25 | postdates claim | none |
| 209 | physics | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-05-22 | postdates claim | none |
| 210 | physics | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-08-27 | postdates claim | none |
| 211 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-19 | postdates claim | none |
| 212 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-21 | postdates claim | none |
| 213 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-06-25 | postdates claim | none |
| 214 | physics | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 215 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-06 | postdates claim | none |
| 216 | physics | EMPIRICAL CONVERGENCE | WCT-DIM-001 (2025-08-13) | full v1 | 2026-10-19 | postdates claim | none |
| 217 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-20 | postdates claim | none |
| 218 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 219 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-06-26 | postdates claim | none |
| 220 | physics | DIRECT ADOPTION | WCT-CORE-001 (2025-04-22) | full v1 | 2026-10-16 | postdates claim | none |
| 221 | physics | STRUCTURAL OVERLAP | WCT-CORE-001 (2025-04-22) | full v1 | 2026-10-21 | postdates claim | none |
| 222 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-06-14 | postdates claim | none |
| 223 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2025-12 | postdates claim | none |
| 224 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 225 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 226 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 227 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 228 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-08-14 | postdates claim | none |
| 229 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-04-01 | postdates claim | none |
| 230 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-02-08 | postdates claim | none |
| 231 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-06-14 | postdates claim | none |
| 232 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-06-30 | postdates claim | none |
| 233 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2025-11-20 | postdates claim | none |
| 234 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 235 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 236 | physics | EMPIRICAL CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2025-11-30 | postdates claim | none |
| 237 | physics | PRIOR ART / CONTROL | WCT-CORE-001 (2025-04-22) | BLK | — | undetermined (BLK) | not screened |
| 238 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 239 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 240 | physics | EMPIRICAL CONVERGENCE | WCT-CORE-001 (2025-04-22) | BLK | — | undetermined (BLK) | not screened |
| 241 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 242 | physics | METHODOLOGICAL RESOURCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-12-01 | postdates claim | none |
| 243 | physics | METHODOLOGICAL RESOURCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-01-27 | postdates claim | none |
| 244 | physics | METHODOLOGICAL RESOURCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-11-23 | postdates claim | none |
| 245 | physics | STRUCTURAL OVERLAP | WCT-SPEC-001 (2025-09-16) | full v1 | 2026-09-28 | postdates claim | none |
| 246 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-04 | postdates claim | none |
| 247 | physics | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2025-07-21 | postdates claim | none |
| 248 | physics | METHODOLOGICAL RESOURCE | WCT-FUSION-001 (2026-04-14) | full v1 | 2026-11-30 | postdates claim | none |
| 249 | physics | POST-DATE CONVERGENCE | WCT-FUSION-001 (2026-04-14) | BLK | — | undetermined (BLK) | not screened |
| 250 | physics | EMPIRICAL CONVERGENCE | WCT-FUSION-001 (2026-04-14) | BLK | — | undetermined (BLK) | not screened |
| 251 | physics | ALTERNATIVE EXPLANATION | WCT-KOIDE-001 (2025-12-10) | full v1 | 2026-10-07 | postdates claim | none |
| 252 | physics | EMPIRICAL CONVERGENCE | WCT-CORE-001 (2025-04-22) | BLK | — | undetermined (BLK) | not screened |
| 253 | physics | STRUCTURAL OVERLAP | WCT-PFF-001 (2025-09-08) | full v1 | 2026-12-05 | postdates claim | none |
| 254 | physics | STRUCTURAL OVERLAP | — (—) | BLK | — | undetermined (BLK) | not screened |
| 255 | physics | EMPIRICAL CONVERGENCE | WCT-SPEC-001 (2025-09-16) | full v1 | 2026-07-30 | postdates claim | none |
| 256 | physics | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-07-31 | postdates claim | none |
| 257 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-21 | postdates claim | none |
| 258 | physics | METHODOLOGICAL RESOURCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-10-21 | postdates claim | none |
| 259 | physics | POST-DATE CONVERGENCE | WCT-SPEC-001 (2025-09-16) | BLK | — | undetermined (BLK) | not screened |
| 260 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 261 | physics | DIRECT ADOPTION | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-16 | postdates claim | none |
| 262 | physics | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-20 | postdates claim | none |
| 263 | physics | STRUCTURAL OVERLAP | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-20 | postdates claim | none |
| 264 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 265 | physics | STRUCTURAL OVERLAP | WCT-CORE-001 (2025-04-22) | BLK | — | undetermined (BLK) | not screened |
| 266 | physics | METHODOLOGICAL RESOURCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-06-26 | postdates claim | none |
| 267 | physics | STRUCTURAL OVERLAP | WCT-PFF-001 (2025-09-08) | full v1 | 2026-11-01 | postdates claim | none |
| 268 | physics | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 269 | physics | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-06-26 | postdates claim | none |
| 270 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-18 | postdates claim | none |
| 271 | physics | METHODOLOGICAL RESOURCE | WCT-SPEC-001 (2025-09-16) | full v1 | 2026-06-20 | postdates claim | none |
| 272 | physics | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-10-20 | postdates claim | none |
| 273 | physics | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-10-21 | postdates claim | none |
| 274 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-12-01 | postdates claim | none |
| 275 | physics | EMPIRICAL CONVERGENCE | WCT-FUSION-001 (2026-04-14) | full v1 | 2026-04-29 | postdates claim | none |
| 276 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-21 | postdates claim | none |
| 277 | physics | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-23 | postdates claim | none |
| 278 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-22 | postdates claim | none |
| 279 | physics | METHODOLOGICAL RESOURCE | WCT-CORE-001 (2025-04-22) | BLK | — | undetermined (BLK) | not screened |
| 280 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-19 | postdates claim | none |
| 281 | physics | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-20 | postdates claim | none |
| 282 | physics | POST-DATE CONVERGENCE | WCT-FUSION-001 (2026-04-14) | full v1 | 2026-10-23 | postdates claim | none |
| 283 | physics | STRUCTURAL OVERLAP | WCT-PFF-001 (2025-09-08) | full v1 | 2026-12-04 | postdates claim | none |
| 284 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-20 | postdates claim | none |
| 285 | physics | STRUCTURAL OVERLAP | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-21 | postdates claim | none |
| 286 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-07-05 | postdates claim | none |
| 287 | physics | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-21 | postdates claim | none |
| 288 | physics | STRUCTURAL OVERLAP | — (—) | full v1 | 2026-10-20 | no claim date | none |
| 289 | physics | EMPIRICAL CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-10 | postdates claim | none |
| 290 | physics | METHODOLOGICAL RESOURCE | WCT-FUSION-001 (2026-04-14) | full v1 | 2026-10-22 | postdates claim | none |
| 291 | physics | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-20 | postdates claim | none |
| 292 | physics | EMPIRICAL CONVERGENCE | — (—) | full v1 | 2026-10 | no claim date | none |
| 293 | physics | EMPIRICAL CONVERGENCE | WCT-FUSION-001 (2026-04-14) | full v1 | 2026-10-22 | postdates claim | none |
| 294 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-22 | postdates claim | none |
| 295 | physics | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10 | postdates claim | none |
| 296 | physics | STRUCTURAL OVERLAP | WCT-SPEC-001 (2025-09-16) | full v1 | 2026-10-21 | postdates claim | none |
| 297 | physics | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-22 | postdates claim | none |
| 298 | physics | METHODOLOGICAL RESOURCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-10-22 | postdates claim | none |
| 299 | physics | POST-DATE CONVERGENCE | WCT-SPEC-001 (2025-09-16) | full v1 | 2026-10-20 | postdates claim | none |
| 300 | physics | METHODOLOGICAL RESOURCE | WCT-FUSION-001 (2026-04-14) | full v1 | 2026-10-23 | postdates claim | none |
| 301 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| 303 | ai | INSTITUTIONAL RESPONSE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| 305 | ai | INSTITUTIONAL RESPONSE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| 307 | ai | INSTITUTIONAL RESPONSE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| 311 | ai | METHODOLOGICAL RESOURCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-09-01 | postdates claim | none |
| 312 | ai | INSTITUTIONAL RESPONSE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| 313 | ai | METHODOLOGICAL RESOURCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-05-19 | postdates claim † | none |
| 314 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-04-09 | postdates claim † | none |
| 315 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2025-09-29 | postdates claim † | none |
| 316 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2025-07-03 | postdates claim † | none |
| 317 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| 318 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-09-10 | postdates claim | none |
| 319 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-03-04 | postdates claim † | none |
| 320 | ai | METHODOLOGICAL RESOURCE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| 321 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2025-10-25 | postdates claim † | none |
| 322 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-09-27 | postdates claim | none |
| 323 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-05-18 | postdates claim † | none |
| 324 | ai | INSTITUTIONAL RESPONSE | WCT-AI-001 (2025-06-11) | full v1 | 2026-08 | postdates claim | none |
| 325 | ai | DIRECT ADOPTION | WCT-AI-001 (2025-06-11) | full v1 | 2026-05-04 | postdates claim † | none |
| 326 | ai | METHODOLOGICAL RESOURCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-07-08 | postdates claim | none |
| 327 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-10-19 | postdates claim | none |
| 328 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-05-14 | postdates claim † | none |
| 329 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| 330 | ai | METHODOLOGICAL RESOURCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-06-09 | postdates claim | none |
| 331 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-11-03 | postdates claim | none |
| 332 | ai | INSTITUTIONAL RESPONSE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| 333 | ai | POST-DATE CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-06-23 | postdates claim | none |
| 334 | ai | METHODOLOGICAL RESOURCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-04-17 | postdates claim † | none |
| 335 | ai | STRUCTURAL OVERLAP | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| 336 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-07-21 | postdates claim | none |
| 337 | ai | METHODOLOGICAL RESOURCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-03-20 | postdates claim † | none |
| 338 | ai | POST-DATE CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-04-16 | postdates claim † | none |
| 339 | ai | METHODOLOGICAL RESOURCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-05-20 | postdates claim † | none |
| 340 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-10-23 | postdates claim | none |
| 341 | ai | POST-DATE CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-03-28 | postdates claim † | none |
| 342 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-11-09 | postdates claim | none |
| 343 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-11-07 | postdates claim | none |
| 344 | ai | POST-DATE CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-06-22 | postdates claim | none |
| 345 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-03-04 | postdates claim † | none |
| 346 | ai | INSTITUTIONAL RESPONSE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| 347 | ai | METHODOLOGICAL RESOURCE | WCT-AI-001 (2025-06-11) | full v1 | 2025-11-29 | postdates claim † | none |
| 348 | ai | POST-DATE CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-12-02 | postdates claim | none |
| 349 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-11-24 | postdates claim | none |
| 350 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-02-25 | postdates claim † | none |
| 351 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-05-28 | postdates claim † | none |
| 352 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-03-02 | postdates claim † | none |
| 353 | ai | METHODOLOGICAL RESOURCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-03-20 | postdates claim † | none |
| 354 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-05-26 | postdates claim † | none |
| 355 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-05-28 | postdates claim † | none |
| 356 | ai | POST-DATE CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-05-11 | postdates claim † | none |
| 357 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| 358 | ai | INSTITUTIONAL RESPONSE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| 359 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-12-07 | postdates claim | none |
| 360 | ai | METHODOLOGICAL RESOURCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-03-12 | postdates claim † | none |
| 361 | ai | INSTITUTIONAL RESPONSE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| 362 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-11-09 | postdates claim | none |
| 363 | ai | METHODOLOGICAL RESOURCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-12-02 | postdates claim | none |
| 364 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-06-13 | postdates claim | none |
| 365 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-10-26 | postdates claim | none |
| 366 | ai | POST-DATE CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-01-07 | postdates claim † | none |
| 367 | ai | PRIOR ART / CONTROL | WCT-AI-001 (2025-06-11) | full v1 | 2025-02-26 | predates claim | none |
| 368 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-11-09 | postdates claim | none |
| 369 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| 370 | ai | INSTITUTIONAL RESPONSE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| 371 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-11-23 | postdates claim | none |
| 372 | ai | METHODOLOGICAL RESOURCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-05-10 | postdates claim † | none |
| 373 | ai | POST-DATE CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-03-16 | postdates claim † | none |
| 374 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2025-11-23 | postdates claim † | none |
| 375 | ai | METHODOLOGICAL RESOURCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-08-25 | postdates claim | none |
| 376 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-04-16 | postdates claim † | none |
| 377 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-05-03 | postdates claim † | none |
| 378 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2025-08-24 | postdates claim † | none |
| 379 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-10-08 | postdates claim | none |
| 380 | ai | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-10-23 | postdates claim | none |
| 381 | ai | PRIOR ART / CONTROL | WCT-AI-001 (2025-06-11) | full v1 | 2025-02-04 | predates claim | none |
| 382 | ai | STRUCTURAL OVERLAP | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| 383 | ai | EMPIRICAL CONVERGENCE | — (—) | BLK | — | undetermined (BLK) | not screened |

† The external work falls between the claim date and the earliest commit-verified Reyes copy.

## 4. Mathematical-review queue

- **Done.** Ranked batch 1 (15 records). The four records labelled DIRECT ADOPTION
  (#109, #220, #261, #325).
- **Next.** The remaining records in rank order, in batches of 15. The next batch is
  physics #5, #12, #13, #14, #15, #18, #21, #22, #24, #25, #26, #27, #29, #30, #31.
- **BLK records.** These stay at abstract or metadata level until a full text can be
  obtained. No equations are attributed to them.
