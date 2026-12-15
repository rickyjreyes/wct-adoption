# Inventory-wide citation and chronology screen (regenerated 2026-12-15, keyed by permanent identifier)

This screen replaces the 2026-12-14 version. That version keyed records by the internal `id`
field of `overlap/*.js` and called it the rank. It also excluded the wrong 15 records, the
ones the fifth pass mistook for the requested cases. See `Papers/IdentityReconciliation.md`.

This version:

- is keyed by **permanent identifier** (DOI or URL);
- reports both the internal id and the **displayed ledger rank**, which is the number shown
  on the overlap page (it hides PRIOR ART / CONTROL and ALTERNATIVE EXPLANATION rows before
  numbering);
- covers every record except the first 20 cases, which are keyed by DOI;
- marks the 15 originally requested records.

It checks chronology and citations only. **It draws no adoption or non-adoption
conclusion.** Classifications are not changed. Machine-readable copy:
`References/inventory_screen.json`.

**Method.**

- The v1 date is taken from the arXiv stamp in the v1 PDF, or from the identifier month
  when the stamp is missing.
- The citation screen searches the v1 full text, reference list included, for `Reyes`,
  `Wave Confinement`, `WCT`, `Phase-Flux Field`, `Recursive AI Drift`,
  `Resonance-Confinement` and every Zenodo record number, and checks the matches against
  the 28 Reyes DOIs.
- Every match is inspected. All are other authors named Reyes (Reyes-Ayona, Co-Reyes,
  Ibarra-Reyes, K. G. Reyes, S. Reyes) or non-Reyes Zenodo records.

**Totals.** 367 records: 258 with an accessible v1 full text and 109 blocked. No accessible text cites Reyes, WCT, PFF or RCA, and none contains a Reyes Zenodo DOI. The screen covers v1 only.

| Track | Postdates claim | Predates claim | Undetermined (BLK) | No claim date |
|---|---|---|---|---|
| physics | 188 | 8 | 91 | 3 |
| AI/RCA | 57 | 2 | 18 | 0 |

**Caveat.** For 35 records (†), the v1 date falls between the inventory claim date and the earliest commit-verified Reyes copy. Their ordering rests on Zenodo dates that could not be checked.

"Postdates claim" is a date comparison only. It is not evidence of adoption.

## Ledger (by track, then internal id)

| Permanent ID | Track | Internal id | Displayed rank | Requested-15 | Inventory label | Claim (date) | Access | v1 | Chronology | Citation screen |
|---|---|---|---|---|---|---|---|---|---|---|
| METR incident investigation · 2026-08-26 | ai | 301 | 1 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| OpenAI · 2026-08-26 | ai | 303 | 3 |  | INSTITUTIONAL RESPONSE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| Official OpenAI disclosure | ai | 305 | 5 |  | INSTITUTIONAL RESPONSE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| OpenAI · 2026-07-21 | ai | 307 | 7 |  | INSTITUTIONAL RESPONSE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2609.00595 | ai | 311 | 11 |  | METHODOLOGICAL RESOURCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-09-01 | postdates claim | none found in v1 |
| OWASP Top 10 for Agentic Applications 2026 | ai | 312 | 12 |  | INSTITUTIONAL RESPONSE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2605.19240 | ai | 313 | 13 |  | METHODOLOGICAL RESOURCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-05-19 | postdates claim † | none found in v1 |
| 10.48550/arXiv.2604.07775 | ai | 314 | 14 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-04-09 | postdates claim † | none found in v1 |
| 10.48550/arXiv.2510.02373 | ai | 315 | 15 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2025-09-29 | postdates claim † | none found in v1 |
| 10.48550/arXiv.2507.02778 | ai | 316 | 16 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2025-07-03 | postdates claim † | none found in v1 (1 false-positive matches) |
| Official Anthropic research disclosure | ai | 317 | 17 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2609.11149 | ai | 318 | 18 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-09-10 | postdates claim | none found in v1 |
| 10.48550/arXiv.2603.04474 | ai | 319 | 19 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-03-04 | postdates claim † | none found in v1 |
| Maintained incident catalogue | ai | 320 | 20 |  | METHODOLOGICAL RESOURCE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2510.22422 | ai | 321 | 21 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2025-10-25 | postdates claim † | none found in v1 |
| 10.48550/arXiv.2609.33495 | ai | 322 | 22 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-09-27 | postdates claim | none found in v1 |
| 10.48550/arXiv.2605.17830 | ai | 323 | 23 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-05-18 | postdates claim † | none found in v1 |
| 10.48550/arXiv.2608.14611 | ai | 324 | 24 |  | INSTITUTIONAL RESPONSE | WCT-AI-001 (2025-06-11) | full v1 | 2026-08 | postdates claim | none found in v1 |
| 10.48550/arXiv.2605.03228 | ai | 325 | 25 |  | DIRECT ADOPTION | WCT-AI-001 (2025-06-11) | full v1 | 2026-05-04 | postdates claim † | none found in v1 |
| 10.48550/arXiv.2607.07663 | ai | 326 | 26 |  | METHODOLOGICAL RESOURCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-07-08 | postdates claim | none found in v1 (1 false-positive matches) |
| 10.48550/arXiv.2610.27406 | ai | 327 | 27 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-10-19 | postdates claim | none found in v1 |
| 10.48550/arXiv.2605.15338 | ai | 328 | 28 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-05-14 | postdates claim † | none found in v1 |
| Anthropic Alignment Science report | ai | 329 | 29 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2606.10749 | ai | 330 | 30 |  | METHODOLOGICAL RESOURCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-06-09 | postdates claim | none found in v1 |
| 10.48550/arXiv.2611.04315 | ai | 331 | 31 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-11-03 | postdates claim | none found in v1 |
| Google DeepMind AI Control Roadmap | ai | 332 | 32 |  | INSTITUTIONAL RESPONSE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2606.24322 | ai | 333 | 33 |  | POST-DATE CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-06-23 | postdates claim | none found in v1 |
| 10.48550/arXiv.2604.16548 | ai | 334 | 34 |  | METHODOLOGICAL RESOURCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-04-17 | postdates claim † | none found in v1 |
| Official research note | ai | 335 | 35 |  | STRUCTURAL OVERLAP | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2607.18966 | ai | 336 | 36 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-07-21 | postdates claim | none found in v1 |
| 10.48550/arXiv.2603.20357 | ai | 337 | 37 |  | METHODOLOGICAL RESOURCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-03-20 | postdates claim † | none found in v1 |
| 10.48550/arXiv.2604.15034 | ai | 338 | 38 |  | POST-DATE CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-04-16 | postdates claim † | none found in v1 |
| 10.48550/arXiv.2605.20833 | ai | 339 | 39 |  | METHODOLOGICAL RESOURCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-05-20 | postdates claim † | none found in v1 |
| 10.48550/arXiv.2610.32060 | ai | 340 | 40 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-10-23 | postdates claim | none found in v1 |
| 10.48550/arXiv.2603.27148 | ai | 341 | 41 |  | POST-DATE CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-03-28 | postdates claim † | none found in v1 |
| 10.48550/arXiv.2611.13254 | ai | 342 | 42 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-11-09 | postdates claim | none found in v1 |
| 10.48550/arXiv.2611.10884 | ai | 343 | 43 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-11-07 | postdates claim | none found in v1 |
| 10.48550/arXiv.2606.23075 | ai | 344 | 44 |  | POST-DATE CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-06-22 | postdates claim | none found in v1 |
| 10.48550/arXiv.2603.03824 | ai | 345 | 45 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-03-04 | postdates claim † | none found in v1 |
| Official OpenAI safety publication | ai | 346 | 46 |  | INSTITUTIONAL RESPONSE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2512.00403 | ai | 347 | 47 |  | METHODOLOGICAL RESOURCE | WCT-AI-001 (2025-06-11) | full v1 | 2025-11-29 | postdates claim † | none found in v1 (1 false-positive matches) |
| 10.48550/arXiv.2612.04113 | ai | 348 | 48 |  | POST-DATE CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-12-02 | postdates claim | none found in v1 |
| 10.48550/arXiv.2611.33385 | ai | 349 | 49 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-11-24 | postdates claim | none found in v1 |
| 10.48550/arXiv.2602.22303 | ai | 350 | 50 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-02-25 | postdates claim † | none found in v1 |
| 10.48550/arXiv.2605.30322 | ai | 351 | 51 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-05-28 | postdates claim † | none found in v1 |
| 10.48550/arXiv.2603.01608 | ai | 352 | 52 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-03-02 | postdates claim † | none found in v1 |
| 10.48550/arXiv.2603.19935 | ai | 353 | 53 |  | METHODOLOGICAL RESOURCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-03-20 | postdates claim † | none found in v1 |
| 10.48550/arXiv.2605.27681 | ai | 354 | 54 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-05-26 | postdates claim † | none found in v1 |
| 10.48550/arXiv.2607.24758 | ai | 355 | 55 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-05-28 | postdates claim † | none found in v1 |
| 10.48550/arXiv.2605.10481 | ai | 356 | 56 |  | POST-DATE CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-05-11 | postdates claim † | none found in v1 (1 false-positive matches) |
| Anthropic Alignment Science report | ai | 357 | 57 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| Official Google DeepMind research initiative | ai | 358 | 58 |  | INSTITUTIONAL RESPONSE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2612.10794 | ai | 359 | 59 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-12-07 | postdates claim | none found in v1 |
| 10.48550/arXiv.2603.11768 | ai | 360 | 60 |  | METHODOLOGICAL RESOURCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-03-12 | postdates claim † | none found in v1 |
| Frontier Safety Framework update | ai | 361 | 61 |  | INSTITUTIONAL RESPONSE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2611.12835 | ai | 362 | 62 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-11-09 | postdates claim | none found in v1 |
| 10.48550/arXiv.2612.03355 | ai | 363 | 63 |  | METHODOLOGICAL RESOURCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-12-02 | postdates claim | none found in v1 |
| 10.48550/arXiv.2606.15385 | ai | 364 | 64 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-06-13 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.35671 | ai | 365 | 65 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-10-26 | postdates claim | none found in v1 |
| 10.48550/arXiv.2601.04170 | ai | 366 | 66 |  | POST-DATE CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-01-07 | postdates claim † | none found in v1 |
| 10.48550/arXiv.2502.19559 | ai | 367 | hidden |  | PRIOR ART / CONTROL | WCT-AI-001 (2025-06-11) | full v1 | 2025-02-26 | predates claim | none found in v1 |
| 10.48550/arXiv.2611.11861 | ai | 368 | 67 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-11-09 | postdates claim | none found in v1 |
| Official OpenAI safety publication | ai | 369 | 68 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| Official Apollo Research note | ai | 370 | 69 |  | INSTITUTIONAL RESPONSE | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2611.31063 | ai | 371 | 70 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-11-23 | postdates claim | none found in v1 |
| 10.48550/arXiv.2605.11026 | ai | 372 | 71 |  | METHODOLOGICAL RESOURCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-05-10 | postdates claim † | none found in v1 |
| 10.48550/arXiv.2603.15255 | ai | 373 | 72 |  | POST-DATE CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-03-16 | postdates claim † | none found in v1 |
| 10.48550/arXiv.2511.18397 | ai | 374 | 73 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2025-11-23 | postdates claim † | none found in v1 |
| 10.48550/arXiv.2608.26195 | ai | 375 | 74 |  | METHODOLOGICAL RESOURCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-08-25 | postdates claim | none found in v1 |
| 10.48550/arXiv.2604.15149 | ai | 376 | 75 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-04-16 | postdates claim † | none found in v1 |
| 10.48550/arXiv.2605.02964 | ai | 377 | 76 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-05-03 | postdates claim † | none found in v1 |
| 10.48550/arXiv.2508.17511 | ai | 378 | 77 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2025-08-24 | postdates claim † | none found in v1 |
| 10.48550/arXiv.2610.11600 | ai | 379 | 78 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-10-08 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.33282 | ai | 380 | 79 |  | EMPIRICAL CONVERGENCE | WCT-AI-001 (2025-06-11) | full v1 | 2026-10-23 | postdates claim | none found in v1 |
| 10.48550/arXiv.2502.02649 | ai | 381 | hidden |  | PRIOR ART / CONTROL | WCT-AI-001 (2025-06-11) | full v1 | 2025-02-04 | predates claim | none found in v1 |
| No DOI assigned | ai | 382 | 80 |  | STRUCTURAL OVERLAP | WCT-AI-001 (2025-06-11) | BLK | — | undetermined (BLK) | not screened |
| No DOI assigned; Technical Disclosure Commons record 9903 | ai | 383 | 81 |  | EMPIRICAL CONVERGENCE | — (—) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2605.27226 | physics | 5 | hidden |  | ALTERNATIVE EXPLANATION | WCT-SPEC-001 (2025-09-16) | full v1 | 2026-05-26 | postdates claim | none found in v1 (5 false-positive matches) |
| 10.48550/arXiv.2606.03725 | physics | 12 | 11 | yes | POST-DATE CONVERGENCE | WCT-MASS-002 (2025-11-11) | full v1 | 2026-06-02 | postdates claim | none found in v1 |
| 10.48550/arXiv.2605.10694 | physics | 13 | 12 |  | POST-DATE CONVERGENCE | WCT-FUSION-001 (2026-04-14) | full v1 | 2026-05-11 | postdates claim | none found in v1 |
| 10.1016/j.chaos.2026.118227 | physics | 14 | 13 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.1364/CLEO_FS.2026.FW1H.3 | physics | 15 | 14 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.1038/s44455-026-00043-8 | physics | 16 | 15 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2511.03208 | physics | 17 | 16 | yes | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2025-11-05 | postdates claim | none found in v1 |
| 10.48550/arXiv.2606.25687 | physics | 18 | 17 | yes | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-06-24 | postdates claim | none found in v1 |
| 10.48550/arXiv.2608.00618 | physics | 19 | 18 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-08 | postdates claim | none found in v1 |
| 10.1063/5.0331446 | physics | 20 | 19 | yes | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.1140/epjd/s10053-026-01252-6 | physics | 21 | 20 | yes | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | BLK | — | undetermined (BLK) | not screened |
| 10.1364/CLEO_FS.2026.FW1H.7 | physics | 22 | 21 |  | EMPIRICAL CONVERGENCE | WCT-CORE-001 (2025-04-22) | BLK | — | undetermined (BLK) | not screened |
| 10.1103/v6pf-rgv8 | physics | 23 | 22 |  | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2608.19277 | physics | 24 | 23 | yes | POST-DATE CONVERGENCE | — (—) | full v1 | 2026-08-18 | no claim date | none found in v1 |
| 10.1002/lpor.72012 | physics | 25 | 24 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.1038/s41586-026-10825-9 | physics | 26 | 25 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2606.25064 | physics | 27 | 26 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-06-23 | postdates claim | none found in v1 |
| 10.1016/j.physleta.2026.131477 | physics | 28 | 27 |  | STRUCTURAL OVERLAP | WCT-MASS-002 (2025-11-11) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2605.19183 | physics | 29 | 28 | yes | POST-DATE CONVERGENCE | WCT-MASS-002 (2025-11-11) | full v1 | 2026-05-18 | postdates claim | none found in v1 |
| 10.1103/jb7b-rsfb | physics | 30 | 29 |  | STRUCTURAL OVERLAP | WCT-CORE-001 (2025-04-22) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2607.29623 | physics | 31 | 30 |  | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-07-31 | postdates claim | none found in v1 |
| 10.1007/s11071-026-13056-9 | physics | 32 | 31 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2609.31267 | physics | 33 | 32 |  | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-09-25 | postdates claim | none found in v1 |
| Institutional experimental program | physics | 34 | 33 |  | INSTITUTIONAL RESPONSE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2609.21033 | physics | 35 | hidden |  | ALTERNATIVE EXPLANATION | WCT-SPEC-001 (2025-09-16) | full v1 | 2026-09-17 | postdates claim | none found in v1 |
| Physics 19, 96 (2026) | physics | 36 | hidden |  | ALTERNATIVE EXPLANATION | WCT-SPEC-001 (2025-09-16) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2508.20787 | physics | 37 | hidden |  | ALTERNATIVE EXPLANATION | WCT-SPEC-001 (2025-09-16) | full v1 | 2025-08-28 | predates claim | none found in v1 |
| 10.1063/5.0339700 | physics | 38 | 34 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.1364/OL.603068 | physics | 39 | 35 | yes | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2608.16138 | physics | 40 | 36 |  | EMPIRICAL CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-08-17 | postdates claim | none found in v1 |
| 10.1063/5.0331589 | physics | 41 | 37 | yes | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-02-26 | postdates claim | none found in v1 |
| 10.1088/0256-307X/43/4/040302 | physics | 42 | 38 |  | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | BLK | — | undetermined (BLK) | not screened |
| 10.5281/zenodo.20738865 | physics | 43 | hidden |  | ALTERNATIVE EXPLANATION | WCT-KOIDE-001 (2025-12-10) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2507.08778 | physics | 44 | 39 |  | METHODOLOGICAL RESOURCE | WCT-SPEC-001 (2025-09-16) | full v1 | 2025-07-11 | predates claim | none found in v1 |
| 10.48550/arXiv.2607.10577 | physics | 45 | 40 |  | STRUCTURAL OVERLAP | WCT-PFF-001 (2025-09-08) | full v1 | 2026-07-12 | postdates claim | none found in v1 (1 false-positive matches) |
| 10.1038/s41586-026-10292-2 | physics | 46 | 41 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.20944/preprints202606.0502.v1 | physics | 47 | hidden |  | ALTERNATIVE EXPLANATION | WCT-LEPTON-001 (2026-03-10) | BLK | — | undetermined (BLK) | not screened |
| 10.1103/1kzf-4n8n | physics | 48 | 42 |  | EMPIRICAL CONVERGENCE | WCT-FUSION-001 (2026-04-14) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2608.19694 | physics | 49 | 43 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-08-20 | postdates claim | none found in v1 |
| 10.48550/arXiv.2609.13951 | physics | 50 | 44 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-09 | postdates claim | none found in v1 |
| 10.48550/arXiv.2609.24327 | physics | 51 | 45 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-09-21 | postdates claim | none found in v1 (1 false-positive matches) |
| 10.48550/arXiv.2605.24866 | physics | 52 | hidden |  | ALTERNATIVE EXPLANATION | WCT-LEPTON-001 (2026-03-10) | full v1 | 2026-05-24 | postdates claim | none found in v1 |
| 10.48550/arXiv.2601.21144 | physics | 53 | 46 |  | POST-DATE CONVERGENCE | WCT-MASS-002 (2025-11-11) | full v1 | 2026-01-29 | postdates claim | none found in v1 |
| 10.48550/arXiv.2509.10375 | physics | 54 | 47 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2025-09-12 | postdates claim † | none found in v1 |
| 10.48550/arXiv.2608.14077 | physics | 55 | 48 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-08-14 | postdates claim | none found in v1 |
| 10.48550/arXiv.2512.21940 | physics | 56 | 49 | yes | POST-DATE CONVERGENCE | WCT-MASS-002 (2025-11-11) | full v1 | 2025-12-26 | postdates claim | none found in v1 |
| 10.48550/arXiv.2606.15965 | physics | 57 | 50 |  | STRUCTURAL OVERLAP | WCT-FUSION-001 (2026-04-14) | full v1 | 2026-06-14 | postdates claim | none found in v1 |
| 10.1103/6m2z-wlmb | physics | 58 | 51 |  | POST-DATE CONVERGENCE | WCT-FUSION-001 (2026-04-14) | BLK | — | undetermined (BLK) | not screened |
| 10.1364/OL.608452 | physics | 59 | 52 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.1016/j.physd.2026.135239 | physics | 60 | 53 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.5281/zenodo.20090881 | physics | 61 | 54 |  | POST-DATE CONVERGENCE | — (—) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2602.14549 | physics | 62 | 55 |  | EMPIRICAL CONVERGENCE | WCT-MASS-002 (2025-11-11) | full v1 | 2026-02-16 | postdates claim | none found in v1 |
| 10.48550/arXiv.2607.29174 | physics | 63 | 56 | yes | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-07-31 | postdates claim | none found in v1 |
| 10.48550/arXiv.2606.10405 | physics | 64 | hidden |  | ALTERNATIVE EXPLANATION | WCT-LEPTON-001 (2026-03-10) | full v1 | 2026-06-09 | postdates claim | none found in v1 |
| 10.1103/316q-596d | physics | 65 | 57 |  | EMPIRICAL CONVERGENCE | WCT-MASS-002 (2025-11-11) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2608.20867 | physics | 66 | 58 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-08-21 | postdates claim | none found in v1 |
| 10.1038/s42005-026-02623-6 | physics | 67 | 59 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.1103/xb4r-9wxk | physics | 68 | 60 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.1103/2h27-c8sp | physics | 69 | 61 |  | POST-DATE CONVERGENCE | WCT-MASS-002 (2025-11-11) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2609.18883 | physics | 70 | 62 |  | EMPIRICAL CONVERGENCE | WCT-FUSION-001 (2026-04-14) | full v1 | 2026-09-16 | postdates claim | none found in v1 |
| 10.48550/arXiv.2609.24063 | physics | 71 | 63 |  | METHODOLOGICAL RESOURCE | WCT-SPEC-001 (2025-09-16) | full v1 | 2026-09-21 | postdates claim | none found in v1 |
| 10.48550/arXiv.2609.19348 | physics | 72 | 64 |  | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-09-16 | postdates claim | none found in v1 |
| Institutional research programme | physics | 73 | 65 |  | INSTITUTIONAL RESPONSE | — (—) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2611.10964 | physics | 74 | 66 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-11-07 | postdates claim | none found in v1 |
| 10.48550/arXiv.2611.12826 | physics | 75 | 67 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-11-09 | postdates claim | none found in v1 |
| 10.48550/arXiv.2612.12574 | physics | 76 | 68 | yes | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-12-08 | postdates claim | none found in v1 |
| 10.1002/lpor.72067 | physics | 77 | 69 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2610.41315 | physics | 78 | 70 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-30 | postdates claim | none found in v1 |
| 10.48550/arXiv.2510.19464 | physics | 79 | 71 |  | METHODOLOGICAL RESOURCE | WCT-PHOTO-001 (2025-12) | full v1 | 2025-10-22 | predates claim | none found in v1 |
| 10.1016/j.optlastec.2026.115113 | physics | 80 | 72 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2507.06473 | physics | 81 | 73 |  | EMPIRICAL CONVERGENCE | WCT-COMP-001 (2025-05-07) | full v1 | 2025-07 | postdates claim † | none found in v1 |
| 10.1016/j.optlastec.2026.115112 | physics | 82 | 74 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2609.03040 | physics | 83 | 75 |  | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-09-02 | postdates claim | none found in v1 |
| 10.1103/58r5-8zng | physics | 84 | 76 |  | STRUCTURAL OVERLAP | WCT-SPEC-001 (2025-09-16) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2609.11668 | physics | 85 | 77 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-09-10 | postdates claim | none found in v1 |
| 10.48550/arXiv.2609.12080 | physics | 86 | 78 |  | STRUCTURAL OVERLAP | WCT-CORE-001 (2025-04-22) | full v1 | 2026-09-10 | postdates claim | none found in v1 |
| 10.1103/tz41-5qcp | physics | 87 | 79 |  | STRUCTURAL OVERLAP | WCT-MASS-001 (2025-10-27) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2607.06406 | physics | 88 | 80 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-07-07 | postdates claim | none found in v1 |
| 10.48550/arXiv.2606.13938 | physics | 89 | 81 |  | STRUCTURAL OVERLAP | WCT-FUSION-001 (2026-04-14) | full v1 | 2026-06-11 | postdates claim | none found in v1 |
| 10.48550/arXiv.2605.14250 | physics | 90 | 82 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-05-14 | postdates claim | none found in v1 |
| 10.48550/arXiv.2608.24036 | physics | 91 | 83 |  | POST-DATE CONVERGENCE | WCT-MASS-002 (2025-11-11) | full v1 | 2026-08 | postdates claim | none found in v1 |
| 10.1103/qvg7-mr18 | physics | 92 | 84 |  | POST-DATE CONVERGENCE | WCT-MASS-002 (2025-11-11) | BLK | — | undetermined (BLK) | not screened |
| 10.1103/3249-x994 | physics | 93 | 85 |  | EMPIRICAL CONVERGENCE | WCT-MASS-002 (2025-11-11) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2609.17092 | physics | 94 | 86 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-09 | postdates claim | none found in v1 |
| 10.48550/arXiv.2609.03259 | physics | 95 | 87 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-09-03 | postdates claim | none found in v1 |
| 10.48550/arXiv.2609.02374 | physics | 96 | 88 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-09-02 | postdates claim | none found in v1 |
| 10.48550/arXiv.2604.02630 | physics | 97 | 89 |  | EMPIRICAL CONVERGENCE | WCT-LEPTON-001 (2026-03-10) | full v1 | 2026-04 | postdates claim | none found in v1 |
| 10.48550/arXiv.2611.30313 | physics | 98 | 90 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-11-23 | postdates claim | none found in v1 |
| 10.1038/s41467-026-78404-0 | physics | 99 | 91 |  | STRUCTURAL OVERLAP | WCT-CORE-001 (2025-04-22) | BLK | — | undetermined (BLK) | not screened |
| 10.1038/s41598-025-96385-w | physics | 100 | 92 |  | METHODOLOGICAL RESOURCE | WCT-COMP-001 (2025-05-07) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2508.10274 | physics | 101 | hidden |  | PRIOR ART / CONTROL | WCT-PFF-001 (2025-09-08) | full v1 | 2025-08 | predates claim | none found in v1 |
| 10.48550/arXiv.2605.14959 | physics | 102 | 93 |  | METHODOLOGICAL RESOURCE | WCT-CRYPTO-001 (2025-12-01) | full v1 | 2026-05 | postdates claim | none found in v1 |
| 10.48550/arXiv.2607.18858 | physics | 103 | 94 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-07-21 | postdates claim | none found in v1 |
| 10.1103/tgtw-qnyq | physics | 104 | 95 |  | EMPIRICAL CONVERGENCE | WCT-SPEC-001 (2025-09-16) | BLK | — | undetermined (BLK) | not screened |
| 10.1103/35kh-qp2g | physics | 105 | 96 |  | POST-DATE CONVERGENCE | WCT-MASS-002 (2025-11-11) | BLK | — | undetermined (BLK) | not screened |
| 10.1103/18d3-vdf3 | physics | 106 | 97 |  | STRUCTURAL OVERLAP | WCT-SPEC-001 (2025-09-16) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2609.03491 | physics | 107 | 98 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-09-03 | postdates claim | none found in v1 |
| 10.48550/arXiv.2609.11577 | physics | 108 | 99 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-09-10 | postdates claim | none found in v1 |
| 10.48550/arXiv.2611.03459 | physics | 109 | 100 | yes | DIRECT ADOPTION | WCT-PFF-001 (2025-09-08) | full v1 | 2026-11-02 | postdates claim | none found in v1 |
| 10.1016/j.chaos.2026.119003 | physics | 110 | 101 |  | POST-DATE CONVERGENCE | WCT-MASS-002 (2025-11-11) | BLK | — | undetermined (BLK) | not screened |
| 10.1016/j.chaos.2026.118933 | physics | 111 | 102 |  | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2604.03474 | physics | 112 | 103 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-04 | postdates claim | none found in v1 |
| 10.1038/s41377-025-02147-8 | physics | 113 | 104 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2512.17337 | physics | 114 | 105 |  | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2025-12-19 | postdates claim | none found in v1 |
| 10.48550/arXiv.2607.11789 | physics | 115 | 106 |  | STRUCTURAL OVERLAP | WCT-FUSION-001 (2026-04-14) | full v1 | 2026-07-13 | postdates claim | none found in v1 |
| 10.48550/arXiv.2609.00979 | physics | 116 | 107 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-09 | postdates claim | none found in v1 |
| 10.1103/m5ww-n7ws | physics | 117 | 108 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2605.22577 | physics | 118 | 109 |  | STRUCTURAL OVERLAP | WCT-PHOTO-001 (2025-12) | full v1 | 2026-05 | postdates claim | none found in v1 |
| 10.48550/arXiv.2603.05948 | physics | 119 | 110 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-03-06 | postdates claim | none found in v1 |
| 10.48550/arXiv.2609.21314 | physics | 120 | 111 |  | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-09-18 | postdates claim | none found in v1 |
| 10.48550/arXiv.2605.09651 | physics | 121 | hidden |  | ALTERNATIVE EXPLANATION | WCT-KOIDE-001 (2025-12-10) | full v1 | 2026-05-10 | postdates claim | none found in v1 |
| 10.48550/arXiv.2611.04752 | physics | 122 | 112 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-11-03 | postdates claim | none found in v1 |
| 10.1103/44mq-jfp1 | physics | 123 | 113 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2611.07467 | physics | 124 | 114 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-11-05 | postdates claim | none found in v1 |
| 10.48550/arXiv.2611.17964 | physics | 125 | 115 |  | EMPIRICAL CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-11-13 | postdates claim | none found in v1 |
| 10.48550/arXiv.2611.33208 | physics | 126 | 116 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-11-22 | postdates claim | none found in v1 |
| 10.48550/arXiv.2612.04282 | physics | 127 | 117 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-12-02 | postdates claim | none found in v1 (1 false-positive matches) |
| 10.48550/arXiv.2612.12454 | physics | 128 | 118 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-12-08 | postdates claim | none found in v1 |
| 10.1038/s41467-025-63850-z | physics | 129 | 119 |  | STRUCTURAL OVERLAP | WCT-PHOTO-001 (2025-12) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2606.22503 | physics | 130 | 120 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-06-21 | postdates claim | none found in v1 |
| 10.48550/arXiv.2607.00618 | physics | 131 | 121 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-07-01 | postdates claim | none found in v1 |
| 10.1038/s41566-026-01934-y | physics | 132 | 122 |  | STRUCTURAL OVERLAP | WCT-PHOTO-001 (2025-12) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2607.17706 | physics | 133 | 123 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-07-20 | postdates claim | none found in v1 |
| 10.48550/arXiv.2508.13393 | physics | 134 | hidden |  | PRIOR ART / CONTROL | WCT-PFF-001 (2025-09-08) | full v1 | 2025-08-18 | predates claim | none found in v1 |
| 10.48550/arXiv.2609.02488 | physics | 135 | 124 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-09-02 | postdates claim | none found in v1 |
| 10.1016/j.chaos.2026.118344 | physics | 136 | 125 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2607.11278 | physics | 137 | 126 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-07-13 | postdates claim | none found in v1 |
| 10.48550/arXiv.2504.19947 | physics | 138 | hidden |  | PRIOR ART / CONTROL | WCT-PFF-001 (2025-09-08) | full v1 | 2025-04-28 | predates claim | none found in v1 |
| 10.48550/arXiv.2607.08345 | physics | 139 | 127 |  | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-07-09 | postdates claim | none found in v1 |
| 10.48550/arXiv.2605.05649 | physics | 140 | 128 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-05-07 | postdates claim | none found in v1 (1 false-positive matches) |
| 10.48550/arXiv.2608.24290 | physics | 141 | 129 |  | METHODOLOGICAL RESOURCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-08-25 | postdates claim | none found in v1 |
| 10.48550/arXiv.2612.08620 | physics | 142 | 130 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-12-05 | postdates claim | none found in v1 |
| 10.1016/j.chaos.2026.118468 | physics | 143 | 131 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2608.10510 | physics | 144 | 132 |  | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-08-11 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.32249 | physics | 145 | 133 |  | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-10-23 | postdates claim | none found in v1 |
| 10.48550/arXiv.2607.06077 | physics | 146 | 134 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-07 | postdates claim | none found in v1 (2 false-positive matches) |
| 10.48550/arXiv.2604.22620 | physics | 147 | 135 |  | METHODOLOGICAL RESOURCE | WCT-PHOTO-001 (2025-12) | full v1 | 2026-04-24 | postdates claim | none found in v1 |
| 10.48550/arXiv.2604.15024 | physics | 148 | 136 |  | STRUCTURAL OVERLAP | WCT-FUSION-001 (2026-04-14) | full v1 | 2026-04-16 | postdates claim | none found in v1 |
| 10.48550/arXiv.2607.05244 | physics | 149 | 137 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-07-06 | postdates claim | none found in v1 |
| 10.48550/arXiv.2611.06456 | physics | 150 | 138 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-11-04 | postdates claim | none found in v1 |
| 10.48550/arXiv.2611.21351 | physics | 151 | 139 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-11-16 | postdates claim | none found in v1 |
| 10.48550/arXiv.2606.24580 | physics | 152 | 140 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-06-23 | postdates claim | none found in v1 |
| 10.48550/arXiv.2604.09530 | physics | 153 | 141 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-04-10 | postdates claim | none found in v1 (1 false-positive matches) |
| 10.48550/arXiv.2612.05411 | physics | 154 | 142 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-12-03 | postdates claim | none found in v1 |
| 10.1103/pfw7-xc4t | physics | 155 | 143 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2510.02867 | physics | 156 | 144 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2025-10-03 | postdates claim † | none found in v1 |
| 10.48550/arXiv.2602.04325 | physics | 157 | 145 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-02-04 | postdates claim | none found in v1 |
| 10.1111/sapm.70222 | physics | 158 | 146 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2511.00471 | physics | 159 | 147 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2025-11-01 | postdates claim † | none found in v1 |
| 10.48550/arXiv.2608.11885 | physics | 160 | 148 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-08-12 | postdates claim | none found in v1 (1 false-positive matches) |
| 10.48550/arXiv.2609.12269 | physics | 161 | 149 |  | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-09-10 | postdates claim | none found in v1 |
| 10.1016/j.chaos.2026.118831 | physics | 162 | 150 |  | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2608.02659 | physics | 163 | 151 |  | POST-DATE CONVERGENCE | WCT-MASS-002 (2025-11-11) | full v1 | 2026-08-01 | postdates claim | none found in v1 |
| 10.1016/j.aop.2025.170144 | physics | 164 | 152 |  | STRUCTURAL OVERLAP | WCT-CORE-001 (2025-04-22) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2609.35940 | physics | 165 | 153 |  | STRUCTURAL OVERLAP | WCT-SPEC-001 (2025-09-16) | full v1 | 2026-09-28 | postdates claim | none found in v1 |
| 10.1103/ms7s-4mw3 | physics | 166 | 154 |  | POST-DATE CONVERGENCE | WCT-SPEC-001 (2025-09-16) | BLK | — | undetermined (BLK) | not screened |
| 10.1016/j.chaos.2026.119334 | physics | 167 | 155 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.1038/s41467-026-78194-5 | physics | 168 | 156 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2612.11821 | physics | 169 | 157 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-12-03 | postdates claim | none found in v1 |
| 10.1038/s41566-025-01840-9 | physics | 170 | 158 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2609.02842 | physics | 171 | 159 |  | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-09-02 | postdates claim | none found in v1 |
| 10.48550/arXiv.2611.05305 | physics | 172 | 160 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-11-03 | postdates claim | none found in v1 |
| 10.1016/j.chaos.2026.118510 | physics | 173 | 161 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2603.16095 | physics | 174 | 162 |  | POST-DATE CONVERGENCE | WCT-SPEC-001 (2025-09-16) | full v1 | 2026-03-17 | postdates claim | none found in v1 |
| 10.48550/arXiv.2506.18592 | physics | 175 | 163 |  | STRUCTURAL OVERLAP | WCT-PHOTO-001 (2025-12) | full v1 | 2025-06 | predates claim | none found in v1 |
| 10.48550/arXiv.2605.17940 | physics | 176 | 164 |  | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-05-18 | postdates claim | none found in v1 |
| 10.48550/arXiv.2609.01363 | physics | 177 | 165 |  | STRUCTURAL OVERLAP | WCT-SPEC-001 (2025-09-16) | full v1 | 2026-09-01 | postdates claim | none found in v1 (1 false-positive matches) |
| 10.48550/arXiv.2610.26289 | physics | 178 | 166 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-19 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.31581 | physics | 179 | 167 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-22 | postdates claim | none found in v1 |
| 10.1103/xw6j-58wy | physics | 180 | 168 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2612.11685 | physics | 181 | 169 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-12-07 | postdates claim | none found in v1 |
| 10.48550/arXiv.2611.00743 | physics | 182 | 170 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-31 | postdates claim | none found in v1 (1 false-positive matches) |
| 10.1016/j.chaos.2026.118534 | physics | 183 | 171 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.1038/s41467-026-70880-8 | physics | 184 | 172 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.1038/s42005-026-02585-9 | physics | 185 | 173 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2507.02223 | physics | 186 | 174 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2025-07 | predates claim | none found in v1 (2 false-positive matches) |
| 10.48550/arXiv.2605.14268 | physics | 187 | 175 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-05-14 | postdates claim | none found in v1 |
| 10.48550/arXiv.2509.00795 | physics | 188 | 176 |  | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2025-08-31 | postdates claim | none found in v1 (1 false-positive matches) |
| 10.48550/arXiv.2607.14912 | physics | 189 | 177 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-07-16 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.32173 | physics | 190 | 178 |  | METHODOLOGICAL RESOURCE | WCT-DIM-001 (2025-08-13) | full v1 | 2026-10-23 | postdates claim | none found in v1 |
| 10.1364/OL.617906 | physics | 191 | 179 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.1103/44jl-1b99 | physics | 192 | 180 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.1016/j.optcom.2026.133649 | physics | 193 | 181 |  | STRUCTURAL OVERLAP | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2612.03044 | physics | 194 | 182 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-12-02 | postdates claim | none found in v1 (2 false-positive matches) |
| 10.48550/arXiv.2507.19916 | physics | 195 | 183 |  | EMPIRICAL CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2025-07-26 | postdates claim | none found in v1 (1 false-positive matches) |
| 10.48550/arXiv.2605.21014 | physics | 196 | 184 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-05 | postdates claim | none found in v1 |
| 10.48550/arXiv.2605.20042 | physics | 197 | 185 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-05-19 | postdates claim | none found in v1 |
| 10.48550/arXiv.2506.01472 | physics | 198 | 186 |  | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2025-06-02 | postdates claim | none found in v1 |
| 10.1016/j.chaos.2026.118390 | physics | 199 | 187 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2610.24565 | physics | 200 | 188 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-17 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.29218 | physics | 201 | 189 |  | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-10-21 | postdates claim | none found in v1 |
| 10.48550/arXiv.2606.27768 | physics | 202 | 190 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-06-26 | postdates claim | none found in v1 |
| 10.48550/arXiv.2606.23505 | physics | 203 | 191 |  | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-06-22 | postdates claim | none found in v1 |
| 10.48550/arXiv.2606.22523 | physics | 204 | 192 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-06-21 | postdates claim | none found in v1 |
| 10.48550/arXiv.2608.14918 | physics | 205 | 193 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-08-14 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.32600 | physics | 206 | 194 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-23 | postdates claim | none found in v1 |
| 10.48550/arXiv.2604.14131 | physics | 207 | 195 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-04-15 | postdates claim | none found in v1 |
| 10.48550/arXiv.2512.21690 | physics | 208 | 196 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2025-12-25 | postdates claim | none found in v1 |
| 10.48550/arXiv.2605.23881 | physics | 209 | 197 |  | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-05-22 | postdates claim | none found in v1 |
| 10.48550/arXiv.2608.27650 | physics | 210 | 198 |  | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-08-27 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.26281 | physics | 211 | 199 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-19 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.29353 | physics | 212 | 200 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-21 | postdates claim | none found in v1 |
| 10.48550/arXiv.2606.26606 | physics | 213 | 201 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-06-25 | postdates claim | none found in v1 |
| 10.1038/s44310-026-00141-5 | physics | 214 | 202 |  | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2606.26860 | physics | 215 | 203 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-06 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.26449 | physics | 216 | 204 |  | EMPIRICAL CONVERGENCE | WCT-DIM-001 (2025-08-13) | full v1 | 2026-10-19 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.27771 | physics | 217 | 205 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-20 | postdates claim | none found in v1 |
| 10.1063/5.0336210 | physics | 218 | 206 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2606.28178 | physics | 219 | 207 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-06-26 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.24261 | physics | 220 | 208 |  | DIRECT ADOPTION | WCT-CORE-001 (2025-04-22) | full v1 | 2026-10-16 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.30381 | physics | 221 | 209 |  | STRUCTURAL OVERLAP | WCT-CORE-001 (2025-04-22) | full v1 | 2026-10-21 | postdates claim | none found in v1 |
| 10.48550/arXiv.2606.15855 | physics | 222 | 210 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-06-14 | postdates claim | none found in v1 |
| 10.48550/arXiv.2512.03603 | physics | 223 | 211 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2025-12 | postdates claim | none found in v1 |
| 10.1002/lpor.202502552 | physics | 224 | 212 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.1364/OL.622454 | physics | 225 | 213 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.1103/3fd5-nkxc | physics | 226 | 214 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.1103/ttnx-3lyr | physics | 227 | 215 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2608.14174 | physics | 228 | 216 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-08-14 | postdates claim | none found in v1 |
| 10.48550/arXiv.2604.00446 | physics | 229 | 217 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-04-01 | postdates claim | none found in v1 |
| 10.48550/arXiv.2602.07762 | physics | 230 | 218 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-02-08 | postdates claim | none found in v1 |
| 10.48550/arXiv.2606.15567 | physics | 231 | 219 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-06-14 | postdates claim | none found in v1 |
| 10.48550/arXiv.2606.31972 | physics | 232 | 220 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-06-30 | postdates claim | none found in v1 |
| 10.48550/arXiv.2511.16444 | physics | 233 | 221 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2025-11-20 | postdates claim | none found in v1 |
| 10.1103/921d-nf7h | physics | 234 | 222 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.1002/nap2.70206 | physics | 235 | 223 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2512.00735 | physics | 236 | 224 |  | EMPIRICAL CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2025-11-30 | postdates claim | none found in v1 |
| 10.1038/s42005-025-02272-1 | physics | 237 | hidden |  | PRIOR ART / CONTROL | WCT-CORE-001 (2025-04-22) | BLK | — | undetermined (BLK) | not screened |
| 10.1038/s41467-026-74610-y | physics | 238 | 225 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.1103/sh72-wnmv | physics | 239 | 226 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.1103/ggbs-y21w | physics | 240 | 227 |  | EMPIRICAL CONVERGENCE | WCT-CORE-001 (2025-04-22) | BLK | — | undetermined (BLK) | not screened |
| 10.1063/5.0343035 | physics | 241 | 228 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2612.02700 | physics | 242 | 229 |  | METHODOLOGICAL RESOURCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-12-01 | postdates claim | none found in v1 |
| 10.48550/arXiv.2601.19196 | physics | 243 | 230 |  | METHODOLOGICAL RESOURCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-01-27 | postdates claim | none found in v1 |
| 10.48550/arXiv.2611.31024 | physics | 244 | 231 |  | METHODOLOGICAL RESOURCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-11-23 | postdates claim | none found in v1 (1 false-positive matches) |
| 10.48550/arXiv.2609.34926 | physics | 245 | 232 |  | STRUCTURAL OVERLAP | WCT-SPEC-001 (2025-09-16) | full v1 | 2026-09-28 | postdates claim | none found in v1 |
| 10.48550/arXiv.2604.17408 | physics | 246 | 233 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-04 | postdates claim | none found in v1 (1 false-positive matches) |
| 10.48550/arXiv.2507.15644 | physics | 247 | 234 |  | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2025-07-21 | postdates claim | none found in v1 (1 false-positive matches) |
| 10.48550/arXiv.2611.40557 | physics | 248 | 235 |  | METHODOLOGICAL RESOURCE | WCT-FUSION-001 (2026-04-14) | full v1 | 2026-11-30 | postdates claim | none found in v1 |
| 10.1103/txpw-j2xx | physics | 249 | 236 |  | POST-DATE CONVERGENCE | WCT-FUSION-001 (2026-04-14) | BLK | — | undetermined (BLK) | not screened |
| 10.1103/z7j9-1t1m | physics | 250 | 237 |  | EMPIRICAL CONVERGENCE | WCT-FUSION-001 (2026-04-14) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2610.10696 | physics | 251 | hidden |  | ALTERNATIVE EXPLANATION | WCT-KOIDE-001 (2025-12-10) | full v1 | 2026-10-07 | postdates claim | none found in v1 |
| 10.1038/s42005-025-02158-2 | physics | 252 | 238 |  | EMPIRICAL CONVERGENCE | WCT-CORE-001 (2025-04-22) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2612.08515 | physics | 253 | 239 |  | STRUCTURAL OVERLAP | WCT-PFF-001 (2025-09-08) | full v1 | 2026-12-05 | postdates claim | none found in v1 |
| 10.1088/1402-4896/ae3f61 | physics | 254 | 240 |  | STRUCTURAL OVERLAP | — (—) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2607.27734 | physics | 255 | 241 |  | EMPIRICAL CONVERGENCE | WCT-SPEC-001 (2025-09-16) | full v1 | 2026-07-30 | postdates claim | none found in v1 |
| 10.48550/arXiv.2607.29608 | physics | 256 | 242 |  | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-07-31 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.30079 | physics | 257 | 243 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-21 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.29562 | physics | 258 | 244 |  | METHODOLOGICAL RESOURCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-10-21 | postdates claim | none found in v1 |
| 10.1007/s00205-026-02217-0 | physics | 259 | 245 |  | POST-DATE CONVERGENCE | WCT-SPEC-001 (2025-09-16) | BLK | — | undetermined (BLK) | not screened |
| 10.1017/S0022377826101354 | physics | 260 | 246 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2610.24244 | physics | 261 | 247 |  | DIRECT ADOPTION | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-16 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.27878 | physics | 262 | 248 |  | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-20 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.28621 | physics | 263 | 249 |  | STRUCTURAL OVERLAP | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-20 | postdates claim | none found in v1 |
| 10.1017/jnw.2026.10053 | physics | 264 | 250 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.1140/epjc/s10052-026-15907-6 | physics | 265 | 251 |  | STRUCTURAL OVERLAP | WCT-CORE-001 (2025-04-22) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2606.28263 | physics | 266 | 252 |  | METHODOLOGICAL RESOURCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-06-26 | postdates claim | none found in v1 |
| 10.48550/arXiv.2611.01488 | physics | 267 | 253 |  | STRUCTURAL OVERLAP | WCT-PFF-001 (2025-09-08) | full v1 | 2026-11-01 | postdates claim | none found in v1 |
| 10.1007/s40314-026-03839-6 | physics | 268 | 254 |  | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2606.28250 | physics | 269 | 255 |  | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-06-26 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.25222 | physics | 270 | 256 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-18 | postdates claim | none found in v1 |
| 10.48550/arXiv.2606.24923 | physics | 271 | 257 |  | METHODOLOGICAL RESOURCE | WCT-SPEC-001 (2025-09-16) | full v1 | 2026-06-20 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.28466 | physics | 272 | 258 |  | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-10-20 | postdates claim | none found in v1 (1 false-positive matches) |
| 10.48550/arXiv.2610.29921 | physics | 273 | 259 |  | POST-DATE CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-10-21 | postdates claim | none found in v1 |
| 10.48550/arXiv.2612.01973 | physics | 274 | 260 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-12-01 | postdates claim | none found in v1 |
| 10.48550/arXiv.2604.26403 | physics | 275 | 261 |  | EMPIRICAL CONVERGENCE | WCT-FUSION-001 (2026-04-14) | full v1 | 2026-04-29 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.29301 | physics | 276 | 262 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-21 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.32274 | physics | 277 | 263 |  | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-23 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.30550 | physics | 278 | 264 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-22 | postdates claim | none found in v1 |
| 10.1007/s10915-026-03242-7 | physics | 279 | 265 |  | METHODOLOGICAL RESOURCE | WCT-CORE-001 (2025-04-22) | BLK | — | undetermined (BLK) | not screened |
| 10.48550/arXiv.2610.26499 | physics | 280 | 266 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-19 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.28494 | physics | 281 | 267 |  | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-20 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.32100 | physics | 282 | 268 |  | POST-DATE CONVERGENCE | WCT-FUSION-001 (2026-04-14) | full v1 | 2026-10-23 | postdates claim | none found in v1 |
| 10.48550/arXiv.2612.07639 | physics | 283 | 269 |  | STRUCTURAL OVERLAP | WCT-PFF-001 (2025-09-08) | full v1 | 2026-12-04 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.27589 | physics | 284 | 270 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-20 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.30266 | physics | 285 | 271 |  | STRUCTURAL OVERLAP | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-21 | postdates claim | none found in v1 (1 false-positive matches) |
| 10.48550/arXiv.2607.04214 | physics | 286 | 272 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-07-05 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.29307 | physics | 287 | 273 |  | POST-DATE CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-21 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.28308 | physics | 288 | 274 |  | STRUCTURAL OVERLAP | — (—) | full v1 | 2026-10-20 | no claim date | none found in v1 |
| 10.48550/arXiv.2610.29251 | physics | 289 | 275 |  | EMPIRICAL CONVERGENCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-10 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.31021 | physics | 290 | 276 |  | METHODOLOGICAL RESOURCE | WCT-FUSION-001 (2026-04-14) | full v1 | 2026-10-22 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.27500 | physics | 291 | 277 |  | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-20 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.30638 | physics | 292 | 278 |  | EMPIRICAL CONVERGENCE | — (—) | full v1 | 2026-10 | no claim date | none found in v1 |
| 10.48550/arXiv.2610.31782 | physics | 293 | 279 |  | EMPIRICAL CONVERGENCE | WCT-FUSION-001 (2026-04-14) | full v1 | 2026-10-22 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.31185 | physics | 294 | 280 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-22 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.32032 | physics | 295 | 281 |  | EMPIRICAL CONVERGENCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.29709 | physics | 296 | 282 |  | STRUCTURAL OVERLAP | WCT-SPEC-001 (2025-09-16) | full v1 | 2026-10-21 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.31634 | physics | 297 | 283 |  | METHODOLOGICAL RESOURCE | WCT-PFF-001 (2025-09-08) | full v1 | 2026-10-22 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.30833 | physics | 298 | 284 |  | METHODOLOGICAL RESOURCE | WCT-CORE-001 (2025-04-22) | full v1 | 2026-10-22 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.28130 | physics | 299 | 285 |  | POST-DATE CONVERGENCE | WCT-SPEC-001 (2025-09-16) | full v1 | 2026-10-20 | postdates claim | none found in v1 |
| 10.48550/arXiv.2610.32264 | physics | 300 | 286 |  | METHODOLOGICAL RESOURCE | WCT-FUSION-001 (2026-04-14) | full v1 | 2026-10-23 | postdates claim | none found in v1 |
