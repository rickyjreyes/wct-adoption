> **QUARANTINED (2026-12-15). Identity error.** This dossier treated the requested numbers
> (#100, #28, #49, …) as the internal `id` field of `overlap/*.js`. The user's numbers are
> the **displayed ledger ranks**: the page hides PRIOR ART / CONTROL and ALTERNATIVE
> EXPLANATION rows before numbering. As a result, **13 of the 15 sections describe the
> wrong paper**. Only #3 and #4 match.
>
> - Every chronology comparison, relationship classification and attribution statement
>   below is **withdrawn** as a statement about the requested case.
> - The Lean results remain valid for the paper each module actually names. They are
>   preserved and relabelled by permanent identifier.
> - The crosswalk is in `Papers/IdentityReconciliation.md`. The corrected investigation is
>   in `Papers/AdoptionBatch1-Corrected.md`.
> - Kept unchanged below for audit history only.

# Adoption investigation, ranked batch 1 (fifth pass, 2026-12-14)

This batch covers fifteen physics-track inventory records, in the order requested:
#100, #28, #49, #56, #68, #3, #4, #11, #16, #17, #19, #20, #23, #35, #37.
The record numbers are the `id` and displayed rank in `overlap/*.js` of
`rickyjreyes/rickyjreyes.github.io`. Three records were already cases of the first twenty:
#3 is WCT-03, #4 is WCT-04 and #11 is WCT-10. Their earlier dossiers stay authoritative, and
this file adds only the chronology and attribution screen for them.

## 0. Method and evidence rules

- **External sources.** arXiv full texts (v1, and later versions where they exist) were
  read from the arXiv dataset mirror on Google Cloud Storage. Publisher pages, doi.org,
  Research Square, SSRN, Zenodo, NCBI, ScienceDirect and AIP could not be reached, so
  journal-only records are **BLK** (blocked). For BLK records only inventory metadata and
  abstract-level descriptions are used. No equation is attributed to a blocked source.
- **Reyes sources.** Reyes PDFs were read from `rickyjreyes/geometry_of_resonance`. Dates are
  the dates of the earliest commit that adds each file. Zenodo could not be reached, so
  the claim dates in the inventory's evidence audit (`overlapEvidenceAuditByUrl`) are
  reported as given, and a commit-verified date is added where one exists:
  - Phase-Flux Field (PFF, WCT-PFF-001, zenodo.17578766). Claim date 2025-09-08. Earliest
    verified copy: commit `d707295`, 2025-11-14. Its text is identical to the current copy.
  - Rest Energy from Density-Weighted Loop Curvature (WCT-MASS-002, zenodo.20533537). Claim
    date 2025-11-11. Earliest verified copy: commit `d707295`, 2025-11-14, which contains
    Theorem 11.1, eq. (11.2).
  - Self-Emergent Fourier Cymatics (WCT-SPEC-001, zenodo.17732648). Claim date 2025-09-16.
    Earliest verified copy: commit `d707295`, 2025-11-14.
  - The Geometry of Resonance (WCT-CORE-001, zenodo.15644222). Claim date 2025-04-22.
    Earliest verified copy: commit `2551290`, 2025-04-23.
- **Citation screen.** Every accessible external full text was searched for "Reyes", "Wave
  Confinement", "WCT", "Phase-Flux", "Zenodo" and the Reyes DOIs. **None of the nine
  accessible texts matches.** The search was over the full texts, reference lists
  included.
- **Attribution rule.** Mathematical similarity and chronology are never treated as proof
  of attribution. "Adoption excluded by chronology" is used only when the external work
  provably predates the Reyes claim date.

Classification vocabulary: direct adoption, partial adoption, potential adoption,
mathematical equivalence, structural overlap, empirical convergence and independent
convergence. The inventory's own labels (POST-DATE CONVERGENCE, ALTERNATIVE EXPLANATION,
METHODOLOGICAL RESOURCE, STRUCTURAL OVERLAP) are quoted where they are retained or
corrected.

## 1. Summary matrix

| # | External work (DOI) | Access | Reyes counterpart | Chronology | Lean | Classification | Attribution |
|---|---|---|---|---|---|---|---|
| 100 | Chernikov et al., Sci. Rep. 10.1038/s41598-025-96385-w | BLK | WCT-COMP-001 (P vs NP Part I, zenodo.17743607, 2025-05-07) | external published 2025-04-06, before the claim | — | methodological resource (retained); no mathematical overlap identified | **adoption excluded by chronology** |
| 28 | Menard, Phys. Lett. A 10.1016/j.physleta.2026.131477 | BLK | WCT-MASS-002 (eq. 11.2) | SSRN 2025-12-25 (secondary), after 2025-11-11 | — | structural overlap, analogy only (retained, provisional) | unresolved (no text) |
| 49 | Tao et al., arXiv 2608.19694 | full v1 | WCT-PFF-001 | 2026-08-20, after PFF | `DissipativeBondSelection` (9 results) | **corrected** from post-date convergence to structural overlap with a pre-WCT mechanism (Diehl et al. 2008 dark-state engineering) | no evidence of adoption |
| 56 | Castagna, arXiv 2512.21940 | full v1 | WCT-MASS-002 | 2025-12-26, after 2025-11-14 | `PhaseRigidity` (3) | **corrected** to terminological coincidence (shared term "phase curvature" only; no shared equation) | no evidence of adoption |
| 68 | Chen and Clerk, PRR 10.1103/xb4r-9wxk; arXiv 2604.25864 | full v1, v2 | WCT-PFF-001 | 2026-04-28, after PFF | `ParametricLimitCycle` (8) + PFF obstruction | **corrected** to independent: PFF provably cannot express the mechanism | no evidence of adoption |
| 3 | Babushkin et al., Nat. Commun. 10.1038/s41467-026-77059-1 (= WCT-03) | BLK | WCT-EXP-001 (water cavities, 2025-05-17) | 2022 preprint (secondary evidence), before all WCT | earlier `TimeCavity` reduced model | as WCT-03 (reduced model; independent) | **adoption excluded by chronology** if the 2022 preprint is confirmed |
| 4 | Aksman, Zenodo 10.5281/zenodo.21195612 (= WCT-04) | BLK | WCT-04 dossier (Koide) | 2026-07-04 (secondary) | earlier `VortonKoide` | as WCT-04 | unresolved |
| 11 | Sun, Chen, Zhang, Pan, arXiv 2607.07340 (= WCT-10) | full v1 (earlier pass) | WCT-PFF-001 | 2026-07, after PFF | earlier `KGapSolitons*` + PFF obstruction | as WCT-10; PFF obstruction added | no evidence of adoption |
| 16 | Narimanov and Shapiro, npj Metamaterials 10.1038/s44455-026-00043-8; arXiv 2601.00547 | full v1 | WCT-PFF-001 | 2026-01-02, after PFF | `CarrierDriftHyperbolic` (5) + PFF obstruction | **corrected** to independent | no evidence of adoption |
| 17 | Sun et al., arXiv 2511.03208 | full v1, v2 | WCT-CORE-001 | 2025-11-05, after 2025-04-23 | `RingSolitonNegativeMass` (2) | limiting counterexample (retained direction "limits") | not applicable |
| 19 | Pan and Chen, arXiv 2608.00618 | full v1 | WCT-PFF-001 | 2026-08, after PFF | `SpacetimeEvents` (5) | **corrected** to independent: the operator is provably not a PFF/Swift–Hohenberg symbol | no evidence of adoption |
| 20 | Uecker, Verschueren, Knobloch, Chaos 10.1063/5.0331446 | BLK | WCT-PFF-001 | 2026-07-17, after PFF | `pff_symbol_is_swift_hohenberg` | structural overlap through a **common pre-WCT ancestor** (Swift–Hohenberg 1977) | overlap explained by prior literature |
| 23 | Zhao, Zheng, Yan, PRL 10.1103/v6pf-rgv8; arXiv 2512.14283 | full v1, v2 | WCT-CORE-001 | 2025-12-16, after 2025-04-23 | `CurvedMagnonProfile` (7) | **corrected** to independent (curvilinear-magnetism lineage, cited by the paper) | no evidence of adoption |
| 35 | Blum, Profumo, Schantz, Tran, arXiv 2609.21033 | full v1 | WCT-SPEC-001 and the Reyes GWTC paper | 2026-09-17, after both | `MergerCoagulation` (5) | alternative explanation (retained) | not applicable |
| 37 | Willcox et al., arXiv 2508.20787 | full v1 | WCT-SPEC-001 and the Reyes GWTC paper | 2025-08-28, **before** SPEC-001 (2025-09-16) | `ChirpMass` (5) | alternative explanation (retained); empirical | **adoption excluded by chronology** |

No record in this batch shows direct, partial or potential adoption. None of the "corrected" entries
is a downgrade without evidence. Each correction rests on a proved obstruction, or on a
documented pre-WCT source for the shared mechanism.

## 2. Case reports

### #100: coherent beam combination phase retrieval (BLK)

- **External.** F. Chernikov, Y. Xie, J. A. Grant-Jacob, Y. Liu, M. N. Zervas, B. Mills,
  "Deep learning for simultaneous phase and amplitude identification in coherent beam
  combination", Sci. Rep. (2025), doi 10.1038/s41598-025-96385-w. The full text could not
  be reached, so no equation is quoted.
- **WCT.** The inventory links WCT-COMP-001, "Part I — P vs NP in Curvature-Bounded Wave
  Computation" (zenodo.17743607, dated 2025-05-07). No specific WCT equation is named in the
  audit record. The text read for this pass (commit `f925c77`) contains no phase-retrieval,
  beam-combination or neural-network construction.
- **Chronology.** Submitted 2025-01-29 and published 2025-04-06, both from inventory and
  secondary metadata. Both dates precede the claim date.
- **Correspondence.** None identified. The inventory itself labels it a methodological
  resource.
- **Lean.** None. There is no source equation to formalise.
- **Classification.** Methodological resource, retained. **Adoption is excluded by
  chronology.**
- **Unresolved.** Full text; verification of the publication date at the publisher.

### #28: gravitational buckling of the complex ray (BLK)

- **External.** K. A. Menard, Phys. Lett. A (2026), doi 10.1016/j.physleta.2026.131477.
  An SSRN preprint is dated 2025-12-25 (secondary). Text not retrieved.
- **WCT.** MASS-002, Theorem 11.1, eq. (11.2): `k_eff = ⟨∂_s φ⟩_w = ⟨σ + α H⟩_w`
  (zenodo.20533537; earliest verified copy 2025-11-14).
- **Correspondence.** From the abstract-level audit basis only: Gaussian-width and
  phase-curvature dynamics of Schrödinger–Newton solitons. Gravitational self-interaction
  is not the WCT locking operator. No equation can be compared without the text.
- **Classification.** Structural overlap, analogy only. Retained as provisional (BLK).
- **Attribution.** Unresolved. The external preprint postdates the claim date, but no
  citation evidence can be checked.
- **Unresolved.** Full text and reference list.

### #49: dissipation-tunable extended and localized steady states

- **External.** M.-J. Tao, Y.-T. Wang, J. Li, H. Hou, X.-P. Jiang, L. Pan, arXiv 2608.19694 v1
  (2026-08-20), doi 10.48550/arXiv.2608.19694. Equations used:
  - Eqs. (2)–(3): block hopping `t_{κN} = ((κ+1)/κ)^β t` and the eigen-equation.
  - Surface bound state in the continuum: `ψ_j = A_j sin(j k_σ)`, `A_j = 𝒩 κ^{−β}`,
    `E = −2t cos k_σ`.
  - Eq. (8): jump operator `O_j = (c†_j + e^{iα}c†_{j+l})(c_j − e^{iα}c_{j+l})`.
- **WCT.** PFF (zenodo.17578766) contains no Lindblad, jump or dark-state operator. Its
  phase dynamics are eqs. (4)–(5): `S_ij = c u_ij sin(θ_j − θ_i) ê_ij`. The audit basis is
  "phase-dependent mode selection".
- **Lean.** `External/Adoption/DissipativeBondSelection.lean`:
  - `jump_eq_zero_iff`, `dark_state`, `target_ann` and `target_dark_iff`.
  - `sq_exp_eq_one_iff`: the bond-symmetric target state is dark iff `α ∈ πℤ`.
  - `target_not_dark_half_pi`.
  - `alpha0_symmetric_annihilated` and `alpha0_antisymmetric_not_annihilated`. Correction:
    at `α = 0` the annihilation factor vanishes on the **symmetric** combination, not the
    antisymmetric one stated in the text.
  - `bulk_eigenvalue`.
  - `printed_energy_sign_counterexample`: the printed energy-sign pairing fails at
    `k = π/3`.
  - `bic_block_matching`: the block recurrence holds under `sin x = 0`.
- **Distinctiveness.** Dark-state selection by jump operators of the form `(a†_i ± a†_j)(a_i ∓ a_j)`
  predates WCT: Diehl et al., Nat. Phys. 4, 878 (2008), and the paper cites this line
  (ref. [73], Marcos/Tomadin/Diehl/Rabl). The bond-tuned BIC is a lattice construction
  with no PFF counterpart.
- **Evidence for adoption.** Post-date chronology only.
- **Evidence against adoption.**
  - No citation.
  - The mechanism has an explicit pre-WCT lineage.
  - No PFF equation corresponds.
- **Classification.** Corrected from "post-date convergence" to **structural overlap
  (generic, pre-WCT mechanism)**. No adoption evidence.
- **Unresolved.** The many-site Lindblad steady-state uniqueness claims, which are
  numerical in the source.

### #56: local sources of phase curvature and rigidity

- **External.** R. Castagna, arXiv 2512.21940 v1 (2025-12-26). Equations used:
  - (4): `ΔE ≃ ½ δ·K·δ`.
  - (5): `K_ij = Kδ_ij − α²t₀²χ_ij`.
  - (7): `R = K − α²t₀²χ_loc`.
  - (8): the finite-difference `χ_loc`.
  - Fig. 1: `χ_loc ≡ −∂²_δE₀`.
- **WCT.** MASS-002, eq. (11.2), `k_eff = ⟨σ + αH⟩_w`. This is a phase-gradient locking
  rule on a loop, not a stiffness kernel.
- **Lean.** `External/Adoption/PhaseRigidity.lean`:
  - `second_difference_exact`: eq. (8) recovers `−∂²E₀/∂t_j²`. Fig. 1's `−∂²_δE₀` is `t₀²`
    times this, a notational inconsistency between caption and text.
  - `diagonal_rigidity_not_stability`: `R > 0` does not imply stability. Counterexample:
    `K = [[1,−2],[−2,1]]`, `δ = (1,1)`.
  - `min_le_diagonal`: the stability threshold is the lowest eigenvalue, which is at most
    `R`.
- **Correspondence.** The only shared element is the words "phase curvature". No equation,
  operator or functional corresponds.
- **Classification.** Corrected to **terminological coincidence / independent**. No
  adoption evidence.
- **Unresolved.** The tight-binding Lehmann sums are numerical in the source.

### #68: quantum limit cycles from coherent parametric driving

- **External.** S. Chen, A. A. Clerk, Phys. Rev. Research (2026), doi 10.1103/xb4r-9wxk;
  arXiv 2604.25864 v1 (2026-04-28) and v2 (2026-10-16). Equations used:
  - Eq. (6): mean field `∂ₜa = −2iun a + 2iD a* − (κ/2)a + hJa`.
  - Eq. (9): `n_ss = (D/u)√(1 − κ²/16D²)`.
  - Eq. (11): `φ = ht`.
- **WCT.** PFF eq. (13), `∂_T A = μA + ξ∇²A − g|A|²A`, with real coefficients, and the
  dispersion `σ(k) = r + ak² − bk⁴`.
- **Lean.**
  - `External/Adoption/ParametricLimitCycle.lean`:
    - `mode_field`.
    - `nontrivial_fixed_point_iff`: a nonzero steady state forces `u²n² = D² − κ²/16`.
    - `nss_on_ring`: eq. (9) satisfies the steady-state condition (verified).
    - `normSq_rot`, `rot_equivariant_zero`, `rot_equivariant_one` and
      `real_rotation_equivariant`: weak O(2) symmetry, which `h` turns into rotation.
  - `WCT/Formalized/PhaseFluxField.lean`:
    - `pff_plane_wave_frequency_zero`: a PFF plane-wave solution has `ω = 0`.
    - `pff_no_rotating_plane_wave`.
- **Obstruction.** The PFF amplitude equation is a real gradient flow and admits no
  rotating (`ω ≠ 0`) plane wave. The limit cycle of #68 needs the non-gradient terms `κ`
  and `h`.
- **Classification.** Corrected to **independent**. PFF cannot express the mechanism.
- **Unresolved.** The quantum (Lindblad) exact-solution layer.

### #3 (= WCT-03), #4 (= WCT-04), #11 (= WCT-10)

- **#3.** The new finding is chronological. Secondary sources (search metadata for a 2022
  Research Square preprint, a ResearchGate entry and a 2023 IEEE conference paper) place
  the time-cavity concept before every WCT date, including EXP-001 (2025-05-17). The
  primary record is blocked, so this is reported as **probable exclusion by chronology**,
  not as proved.
- **#4.** Blocked. The WCT-04 dossier stands.
- **#11.** The PFF obstruction above (`pff_no_rotating_plane_wave`) also applies to its
  time-domain Stokes mechanism. The WCT-10 classification (independent) is reinforced.

### #16: carrier drift modulation and hyperbolic time crystals

- **External.** E. Narimanov, B. Shapiro, npj Metamaterials (2026),
  doi 10.1038/s44455-026-00043-8; arXiv 2601.00547 v1 (2026-01-02). Equations used:
  - (45): `ε_{∥,⊥} = ε_∞(1 − (ω_p² − Ω²_{∥,⊥})/ω²)`.
  - (46): the band `√(ω_p² − Ω∥²) < ω < √(ω_p² − Ω⊥²)`.
  - (97): ratio 3.
- **Lean.** `External/Adoption/CarrierDriftHyperbolic.lean`:
  - `eps_pos_iff` and `eps_neg_iff`.
  - `hyperbolic_iff`: eq. (46) is equivalent to `ε∥ > 0 > ε⊥`.
  - `band_nonempty_iff` and `band_nonempty_ratio_three`.
- **Correspondence.** None. The mechanism is anisotropic Drude response. The audit's
  "time crystal" link to PFF fails for the reason proved for #68.
- **Classification.** Corrected to **independent**.
- **Unresolved.** The transfer forms in eq. (17).

### #17: stable mechanism of ring solitons in 2D Fermi superfluids

- **External.** H.-X. Sun, L.-Y. Cheng, S.-G. Peng, Y.-Q. Li, P. Zou, arXiv 2511.03208 v1
  (2025-11-05) and v2 (2026-01-13). The work is numerical: Bogoliubov–de Gennes spectra and
  dynamics. Its analytic claim is a negative effective mass, stable at a maximum of the
  ring free energy.
- **WCT.** CORE-001 (GoR) identifies stability with low-action, minimal configurations,
  e.g. "stable, low-action configurations" and "mass corresponds to stable localized
  energy gradients".
- **Lean.** `External/Adoption/RingSolitonNegativeMass.lean`:
  - `negative_mass_at_maximum_oscillates`: `F'' < 0` and `M < 0` give `F''/M > 0`.
  - `positive_mass_at_maximum_unstable`.
- **Classification.** Limiting counterexample (the inventory direction "limits" is
  retained). A stable state at an energy maximum shows that "stable ⇔ minimal" is not an
  unconditional principle.
- **Attribution.** Not applicable.

### #19: multipole and vortex events in (1+1)-dimensional spacetime

- **External.** Y. Pan, G. Chen, arXiv 2608.00618 v1 (August 2026). Equations used:
  - (1): `(1 − ∂ₜₜ)(1 − ∂ₓₓ)ψ − 4|ψ|²ψ = 0`.
  - (2): `λ = (1 + kₓ²)(1 + kₜ²) ≥ 1`.
  - (3): the action.
  - The solution `sech x · sech t`.
- **Lean.** `External/Adoption/SpacetimeEvents.lean`:
  - `one_minus_dxx_sech` and `sech_product_solves`: `sech x sech t` solves eq. (1).
  - `symbol_ge_one`: eq. (2).
  - `reduced_action`.
  - `not_swift_hohenberg_symbol`: no `r, a, b, c` make the PFF/Swift–Hohenberg symbol equal
    eq. (2).
- **Correspondence.** "D4" in PFF (the dihedral symmetry of a square cell) and the D4NLSE
  literature are unrelated uses of the same symbol. The quartic sign and the mixed
  derivative `|ψₓₜ|²` differ from PFF's `|Δψ|²` structure.
- **Classification.** Corrected to **independent**. The shared pattern, gapped linear
  operator plus Kerr localisation, is generic.

### #20: complex cubic-quintic Swift–Hohenberg (BLK)

- **External.** H. Uecker, N. Verschueren, E. Knobloch, Chaos 36, 073128 (2026),
  doi 10.1063/5.0331446. Text blocked.
- **WCT.**
  - PFF `σ(k) = r + ak² − bk⁴` and eq. (10).
  - Lean `pff_symbol_is_swift_hohenberg`: `σ = (r + a²/4b) − b(k² − a/2b)²`, i.e. the
    Swift–Hohenberg linear operator.
  - Lean also verifies PFF eq. (10) (`pff_band_roots`, `pff_band_peak`, `pff_band_ratio`)
    and the instability criterion (`pff_unstable_iff`).
- **Distinctiveness.**
  - Swift–Hohenberg, Phys. Rev. A 15, 319 (1977).
  - Complex Swift–Hohenberg for lasers: Lega, Moloney, Newell, PRL 73, 2978 (1994).
  - Localized states in the cubic-quintic Swift–Hohenberg equation: Burke and Knobloch
    (2006–2007); for the real case, arXiv 2104.05852 (2021).
  - The PFF dispersion is a re-parameterisation of this pre-WCT operator.
- **Classification.** Structural overlap through a common pre-WCT ancestor. If either work
  derives from the other, the shared mathematics still originates in 1977 and later
  literature, not in WCT.
- **Unresolved.** Full text.

### #23: curvature-induced magnon frequency combs

- **External.** H. Zhao, Q. Zheng, P. Yan, Phys. Rev. Lett. (2026), doi 10.1103/v6pf-rgv8;
  arXiv 2512.14283 v1 (2025-12-16) and v2 (2025-12-17). Equations used:
  - Eq. (2): exchange energy with curvature gauge `Γ`.
  - Eq. (3): the cosine membrane profile.
  - The phrase "abrupt curvature gradient κ = π²R/r₂²".
- **Lean.** `External/Adoption/CurvedMagnonProfile.lean`:
  - `zc_left` and `zc_right`.
  - `hasDerivAt_zc`, `zc_deriv` and `zc_second_deriv`.
  - `first_derivative_matches`: the profile is `C¹`.
  - `second_derivative_jump`: `z''` jumps by `∓R(π/r₂)²` at the junctions, so the profile
    is not `C²`. Correction: eq. (3)'s "smooth transition" holds only to first order. The
    jump is exactly the paper's later "abrupt curvature gradient".
- **Distinctiveness.** Curvilinear magnetism: Gaididei, Kravchuk, Sheka (2014) and
  follow-ups. These are cited in the paper (9 matches for Gaididei, Sheka or da Costa).
  The geometric potential goes back to da Costa (1981).
- **Classification.** Corrected to **independent**. The lineage is pre-WCT and cited.

### #35: self-similar mass spectra of hierarchical black-hole mergers

- **External.** L. Blum, S. Profumo, R. Schantz, Q. H. Tran, arXiv 2609.21033 v1
  (2026-09-17). Equations used:
  - (2.4): `K = (m + m′)^{−α}(mm′)^{−β}t^{−δ}`.
  - (2.5): `λ = −(α + 2β)`.
  - (2.8): mass loss `dM₁/dt = −(1−L)/2 ∫∫(m₁+m₂)Kcc`.
  - `z = (1−δ)/(1+α+2β)`.
- **Lean.** `External/Adoption/MergerCoagulation.lean`:
  - `kernel_homogeneous`: (2.5).
  - `z_formula`.
  - `loss_symmetrization` and `mass_loss_identity`: discrete (2.8).
- **WCT.** SPEC-001 (Cymatics) and the later Reyes GWTC log-periodicity paper
  (zenodo.22256802). Neither contains a coagulation equation.
- **Distinctiveness.** Smoluchowski (1916), cited by the paper.
- **Classification.** Alternative explanation, retained. No adoption question arises.

### #37: bimodal black-hole mass distribution

- **External.** R. Willcox, F. R. N. Schneider, E. Laplace, Ph. Podsiadlowski, K. Maltsev,
  I. Mandel et al., arXiv 2508.20787 v1 (2025-08-28). Only the standard chirp mass
  `𝓜 = M₁^{3/5}M₂^{3/5}(M₁+M₂)^{−1/5}` is used, with an empirical peak near 10 M⊙.
- **Lean.** `External/Adoption/ChirpMass.lean`:
  - `chirp_pow_five`.
  - `equal_mass_chirp_pow_five`.
  - `ten_solar_equal_mass`: `8.70 < 𝓜 < 8.71`.
  - `mixed_between`.
- **Chronology.** v1 predates SPEC-001 (2025-09-16) and the Reyes GWTC paper.
- **Classification.** Alternative explanation, retained; empirical. **Adoption is excluded
  by chronology.**

## 3. WCT-side findings (PFF)

`WCT/Formalized/PhaseFluxField.lean`:

- **Verified.**
  - PFF eq. (10) and the band design (`pff_band_roots`, `pff_band_peak`,
    `pff_band_ratio`).
  - The finite-band instability criterion (`pff_unstable_iff`).
  - The Swift–Hohenberg form of the symbol (`pff_symbol_is_swift_hohenberg`).
- **Obstruction.** PFF plane waves have `ω = 0` (`pff_plane_wave_frequency_zero`,
  `pff_no_rotating_plane_wave`). This bars PFF from representing the limit-cycle and
  time-crystal mechanisms of #68, #16, #19 and #11.
- **GoR error.** Eq. (88) is not the Euler–Lagrange equation of eq. (87).
  `gor_eq88_not_euler_lagrange` evaluates the curvature term at `ψ = cosh`, `x = 0`: the
  exact term is `−4α`, and the printed term is `0`.

## 4. Verification

The CI receipts (Lean build, transitive axiom audit, semantic contracts and the pinned
Trojan-horse checker) are recorded in `STATUS.md` for the commit that adds this file.
