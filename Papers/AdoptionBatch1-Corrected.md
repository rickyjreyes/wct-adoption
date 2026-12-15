# Original fifteen requested cases, repeated with verified identities (2026-12-15)

This replaces the quarantined fifth-pass dossier
(`Papers/Quarantine/AdoptionBatch1-fifth-pass.md`). Every case is keyed by its **permanent
identifier**. The requested number is the displayed physics-ledger rank; see
`Papers/IdentityReconciliation.md` for the identity proof and `References/identity_crosswalk.json`
for the full crosswalk.

## 0. Rules followed

- **Sources.** arXiv full texts were taken from the arXiv dataset mirror. Metadata came from
  Crossref and the arXiv API. Journal-only records are **BLK**: the publisher, doi.org and Zenodo
  are not reachable. No equation is attributed to a BLK source, and no adoption or non-adoption
  conclusion is drawn for one.
- **Reyes sources and dates.** Texts were read from `rickyjreyes/geometry_of_resonance`. A
  date is a claim date from the inventory, and where one exists, the date of the earliest
  commit holding the text:

  | Claim | Title | Claim date | Earliest commit holding the text |
  |---|---|---|---|
  | CORE-001 | Geometry of Resonance | 2025-04-22 | `2551290`, 2025-04-23 |
  | PFF-001 | Phase-Flux Field | 2025-09-08 | `d707295`, 2025-11-14 |
  | MASS-002 | Rest Energy from Density-Weighted Loop Curvature | 2025-11-11 | `d707295`, 2025-11-14 |
  | KOIDE-001 | Wave Confinement Theory Predicts the Koide Mass Relation | dated in text 2025-12-10 | `f925c77`, 2026-06-03 |
  | EXP-001 | (inventory claim for #3) | 2025-05-17 | not read in this pass |

- **Citation screen.** Each accessible text (all versions, reference lists included) was
  searched for "Reyes", "Wave Confinement", "WCT", "Phase-Flux", "Geometry of Resonance",
  "zenodo" and the Reyes Zenodo record numbers. **0 matches in all 18 texts**:
  - 2611.03459 v1
  - 2605.19183 v1
  - 2512.21940 v1
  - 2607.29174 v1
  - 2612.12574 v1
  - 2606.03725 v1–v2
  - 2511.03208 v1–v2
  - 2606.25687 v1
  - 2604.12030 v1
  - 2608.19277 v1–v3
  - 2602.22977 v1–v2
- **Attribution rule.** Mathematical similarity and later publication are never taken as
  proof of attribution.
- **Classification vocabulary.** Direct adoption, partial adoption, potential adoption,
  mathematical equivalence, structural overlap, empirical convergence, independent
  convergence.
- **Inventory labels are not modified in this pass.** The audit's own assessment is recorded
  separately (`audit_assessment` in `References/inventory.json`). It is offered as a proposal
  only where both the source identity and the Lean mathematics are verified.

## 1. Summary matrix

| Rank | Permanent ID | Access | First public date | Claim (inventory) | Chronology | Lean | Shared mathematics | Assessment (proposal; label unchanged) |
|---|---|---|---|---|---|---|---|---|
| 100 | 10.48550/arXiv.2611.03459 | v1 | 2026-11-02 | PFF-001 | after | `LightBulletAberration` | operator `Δ²`, opposite role | structural overlap through pre-WCT operator; DIRECT ADOPTION label not supported |
| 28 | 10.48550/arXiv.2605.19183 | v1 | 2026-05-18 | MASS-002 | after | `SurfaceNematicMass` | "mass from curvature"; root-sum-square form | structural overlap (thematic); no equation correspondence |
| 49 | 10.48550/arXiv.2512.21940 | v1 | 2025-12-26 | MASS-002 | after | `PhaseRigidity` | the words "phase curvature" | terminological coincidence; no equation correspondence |
| 56 | 10.48550/arXiv.2607.29174 | v1 | 2026-07-31 | CORE-001 | after | `HyperbolicAngularLocalization` | none beyond generic Schrödinger structure | independent |
| 68 | 10.48550/arXiv.2612.12574 | v1 | 2026-12-08 | PFF-001 | after | `QuarticLugiatoLefever` | a fourth-order derivative, opposite role | structural overlap (generic); independent lineage |
| 3 | 10.1038/s41467-026-77059-1 | **BLK** | 2026-08-29 (journal) | EXP-001 | undetermined | `TimeCavity` (partial, earlier) | — | **no conclusion** |
| 4 | 10.5281/zenodo.21195612 | **BLK** | — | none | undetermined | `VortonKoide`, `Bridges/KoideTriangle` (earlier) | — | **no conclusion** |
| 11 | 10.48550/arXiv.2606.03725 | v1, v2 | 2026-06-02 | MASS-002 | after | `TorsionGaugeWaveguide` | Frenet pair `(κ, τ)` | structural overlap; predictions differ |
| 16 | 10.48550/arXiv.2511.03208 | v1, v2 | 2025-11-05 | CORE-001 | after | `RingSolitonNegativeMass` | stability criterion | limiting counterexample |
| 17 | 10.48550/arXiv.2606.25687 | v1 | 2026-06-24 | PFF-001 | after | `StripeSolitonBending` | `k²`, `k⁴` expansion, opposite regime | independent |
| 19 | 10.1063/5.0331446 | **BLK** | 2026-07-17 (journal) | PFF-001 | undetermined | (WCT side only) `pff_symbol_is_swift_hohenberg` | — | **no conclusion** |
| 20 | 10.1140/epjd/s10053-026-01252-6 | preprint v1 | 2026-04-13 (preprint) | CORE-001 | after | `RingSuperfluidKinetic` | boundary-condition quantization (textbook) | independent |
| 23 | 10.48550/arXiv.2608.19277 | v1–v3 | 2026-08-18 | **none assigned** | after KOIDE-001 text date | `KoideEquipartition`, `Bridges/CurveClosureLocking` | Koide 45° condition | mathematical equivalence through pre-WCT ancestor (Koide 1981, Foot 1994) |
| 35 | 10.1364/OL.603068 | **BLK** | 2026-07-13 (journal) | PFF-001 | undetermined | — | — | **no conclusion** |
| 37 | 10.1063/5.0331589 | v1, v2 (preprint 2602.22977) | 2026-02-26 | CORE-001 | after | `CurveCompositionClosure`, `Bridges/CurveClosureLocking` | constrained minimizer `σ + α/w` | mathematical equivalence of a generic Lagrange-multiplier formula; independent lineage |

In the Chronology column, "after" means the external first public date is after both the
claim date and the earliest commit holding the Reyes text. For this set, chronology alone
excludes no case and supports no case.

No accessible case shows evidence of direct, partial or potential adoption. Specifically,
none of them has:

- a citation;
- a shared distinctive equation that originates in the Reyes corpus;
- a shared error.

For the four BLK cases nothing is concluded.

## 2. Case reports

### #100: Fleck, Seidel, Yelo-Sarrión, Javaloyes, Gurevich, arXiv 2611.03459 v1

- **WCT.** PFF-001, eq. (8): `∂ₜA = (r − aΔ − bΔ²)A − β|A|²A`, symbol `r + ak² − bk⁴`
  (zenodo 10.5281/zenodo.17578766).
- **External.** Eq. (1), generalized Lugiato–Lefever with `iBΔ⊥E + iSΔ⊥²E`; transverse phase
  rate `−i(Bk² − Sk⁴)`.
- **Chronology.** 2026-11-02, after 2025-09-08 and after the 2025-11-14 commit.
- **Correspondence.** Both contain `Δ²`. In the external equation its coefficient is
  imaginary (dispersive). In PFF it is real (growth/damping).
- **Lean.** `External/Adoption/LightBulletAberration.lean`:
  - `transverse_flow_unitary` and `no_transverse_band_growth`: the external transverse flow
    preserves every mode's modulus, so no PFF-type growth band exists.
  - `pff_band_mode_grows`;
  - `aberration_phase_positive` (the paper's confinement claim at the level of the symbol);
  - `cw_intensity` (Lugiato–Lefever 1987).
- **Distinctiveness.**
  - Fourth-order diffraction: Karpman (1996), Fibich–Ilan–Papanicolaou (2002).
  - Pure-quartic solitons (2016).
  - The aberration model is the authors' own ref. [44].
- **Evidence for adoption.** The shared `Δ²` term and the later date.
- **Evidence against.**
  - The coefficient has the opposite role.
  - No citation.
  - The authors' own prior model.
- **Assessment.** Structural overlap through a pre-WCT operator. The inventory label
  DIRECT ADOPTION is **not supported** by the accessible text. Proposal: structural overlap.
  The label itself is unchanged.
- **Unresolved.** None in the mathematics. The proposal awaits the inventory owner.

### #28: Santiago & Monroy, arXiv 2605.19183 v1

- **WCT.** MASS-002, eqs. (3.2)–(3.3), (11.2):
  - `σ = √(κ² + τ²)`, `∂_sφ = σ + α/w`, `E_rest = ħc⟨σ⟩_w`;
  - zenodo 10.5281/zenodo.20533537.
- **External.**
  - Eq. (5) `(−∇² + m²)χₙ = ρ`.
  - Eq. (6) `m² = K² − 2K_G = K_abK^ab`.
  - Eq. (7) `ρ = 2πΣqᵢδ_S − K_G`.
  - Eqs. (18)–(20): cylinder `1/R²` with propagator `e^{−|s−s′|/R}/(4π)`; sphere `2/R²`.
- **Chronology.** 2026-05-18, after.
- **Correspondence.** Both make a mass scale from extrinsic curvature. Both mass scalars are
  root sums of squares of two curvature invariants. The objects differ: a curve's
  `(κ, τ)` versus a surface's principal curvatures. The physical roles also differ: a rest
  energy linear in `σ` versus a Yukawa screening mass.
- **Lean.** `External/Adoption/SurfaceNematicMass.lean`:
  - `mass_identity_trace`;
  - `cylinder_mass`, `sphere_mass`;
  - `yukawa_solves`;
  - `cylinder_propagator_prefactor`, which confirms eq. (19)'s `1/(4π)`;
  - `no_universal_constant_relating_sigma_and_mass`: no single constant maps WCT's `σ²` to
    `m²` on both benchmark geometries.
- **Errors.** `mass_identity_fails_for_average` and `sphere_average_convention_negative`:
  eq. (6) holds only if "mean curvature" `K` is the trace `k₁ + k₂`. With the average it
  fails, and the sphere's `m²` would be negative. The paper's (18) and (20) use the trace, so
  the wording is a convention error, not a result error.
- **Distinctiveness.**
  - Geometric potentials: Jensen–Koppe (1971), da Costa (1981).
  - Nematic shells: Kamien (2002), Vitelli–Nelson.
  - The authors' own earlier papers, refs. [5]–[7].
  - The Anderson–Higgs analogy, ref. [12].
- **Evidence against adoption.**
  - No citation.
  - Different object and role.
  - Own lineage.
- **Assessment.** Structural (thematic) overlap; no equation correspondence.
- **Unresolved.** The Supplementary Information was not reached; the v1 PDF has the main
  text only.

### #49: Castagna, arXiv 2512.21940 v1

- **WCT.** MASS-002 (as above).
- **External.**
  - Eq. (4) `ΔE ≃ ½δ·K·δ`.
  - Eq. (5) `K_ij = Kδ_ij − α²t₀²χ_ij`.
  - Eq. (7) `R = K − α²t₀²χ_loc`.
  - Eq. (8): the finite difference.
- **Chronology.** 2025-12-26. This is after the MASS-002 claim date (2025-11-11) and after
  the 2025-11-14 commit, by six weeks.
- **Lean.** `External/Adoption/PhaseRigidity.lean`:
  - `second_difference_exact`: eq. (8) is `−∂²E₀/∂t_j²`. The Fig. 1 caption differs from it
    by `t₀²`.
  - `diagonal_rigidity_not_stability`, `min_le_diagonal`: `R > 0` does not give stability.
- **Correspondence.** Only the phrase "phase curvature". MASS-002 is a loop phase-locking
  rule, not a stiffness kernel.
- **Assessment.** Terminological coincidence; no equation correspondence.

  This assessment was first written in the fifth pass under the wrong rank (#56). It was
  re-derived here for rank #49 after verifying the identity (anchor-consistent rank 49 ↔
  internal id 56) and the inventory claim (MASS-002).
- **Unresolved.** The paper's Lehmann sums are numerical.

### #56: Shima, arXiv 2607.29174 v1 (user anchor)

- **WCT.** CORE-001 (GoR): `W_ψ = −∇²ψ/ψ`, `W_ψ = k²` for Helmholtz modes; "curvature
  confinement".
- **External.**
  - Eqs. (1)–(2): constant-curvature metric.
  - Eq. (11): geometric potential.
  - Eq. (12): `U_{m,−} = (ħ²/2Ma²)[1/4 + (m² − 1/4)/sinh²(r/a)]`.
  - Eqs. (15)–(16): Born exponent.
  - Eqs. (41)–(47): shell-breaking radius `2a ln(1/ε)`.
- **Chronology.** 2026-07-31, after.
- **Lean.** `External/Adoption/HyperbolicAngularLocalization.lean`:
  - `geometric_potential_hyperbolic` proves (11) ⇒ (12), using the actual derivatives.
  - The flat and spherical analogues (the sphere's shift has the opposite sign).
  - `curvature_energy`: `ħ²/(8Ma²)`.
  - `born_exponent`.
  - `shell_radius_log_split`: eq. (47).
  - `arsinh_bounds`: an explicit error bound behind eq. (46).
  - `euclidean_radius_quadratic`.
  - `field_curvature_of_eigenmode`: GoR's `−u''/u` equals `E − U` on any eigenfunction, so
    its use here is generic.
- **Errors.** None found. Every checked equation is correct.
- **Distinctiveness.**
  - The author's own lineage on localization in curved and hyperbolic geometry, refs. [7],
    [8], [14], [15].
  - Anderson localization theory, refs. [1]–[6], [19].
- **Assessment.** Independent. GoR's field curvature is not the base-surface Gaussian
  curvature used by the paper.

### #68: Decker, Demirkaya, de Sterke, Kevrekidis, Lustri, Runge, Silvestri, Tsolias, arXiv 2612.12574 v1

- **WCT.** PFF-001 (as #100).
- **External.**
  - Eq. (1): quartic LLE.
  - Eq. (3): homogeneous state.
  - Eqs. (4)–(7): tail eigenvalues.
  - The amplitudes before eq. (8).
  - Eqs. (11)–(13): Manton momentum flux.
- **Chronology.** 2026-12-08, after.
- **Lean.** `External/Adoption/QuarticLugiatoLefever.lean`:
  - `homogeneous_intensity`, `fig1_condition`;
  - `tail_determinant_zero` (eq. (7));
  - `tail_amplitudes_solve`;
  - `intensity_value`;
  - `lle_linear_damping_uniform` and `pff_symbol_not_uniform`: the LLE's linear damping is
    `k`-independent and its `k⁴` term is dispersive, while PFF's `k⁴` term is a growth
    coefficient.
- **Numerical check.** From eq. (7) with `Δ = 20`, `|u₀|² = 0.0905924` (eq. (3) with `S = 6`),
  the decay rates come out as `r = 1.51104` and `k = 1.47357`, and the amplitude ratio as
  `(1 + √(1−|u₀|⁴))/|u₀|² = 22.03`. All match the paper.
- **Distinctiveness.**
  - Pure-quartic cavity solitons, refs. [7]–[10] (including the same group's earlier
    work).
  - Manton's method, ref. [17].
- **Assessment.** Structural overlap at the level of "a fourth-order spatial derivative",
  with opposite roles; independent lineage.

### #3: Babushkin, Melchert, Morgner, Demircan, doi 10.1038/s41467-026-77059-1 (BLK)

- **Access.** Nature Communications, published 2026-08-29 (Crossref). No arXiv preprint
  found. Full text blocked.
- **Existing work.** `External/Photonics/TimeCavity.lean` (WCT-03, earlier passes): the
  moving-frame potential identity, the relative-velocity formula and phase matching. These
  are partial. Its fidelity to the source is not certified.
- **Chronology.** Secondary indications of a 2022 preprint were noted earlier but are not
  verified against a primary record.
- **Assessment.** None. No adoption or non-adoption conclusion.

### #4: Aksman, zenodo.21195612 (BLK)

- **Access.** Zenodo unreachable.
- **Existing work.** `External/Mass/VortonKoide.lean` and `Bridges/KoideTriangle.lean`
  (WCT-04): the 45° cone constraint ≡ equal singlet/doublet norms ≡ R14 `Q = 2/3`.
- **Inventory claim.** None.
- **Assessment.** None.

### #11: Hou, Gao, Guo, arXiv 2606.03725 v1/v2; Phys. Rev. A 114, 022216 (doi 10.1103/sr2d-dlh6)

- **WCT.** MASS-002: `σ = √(κ² + τ²)`, locked `∂_sφ = σ + α/w`.
- **External.**
  - Eq. (7): `ω = −iτσ_y ds`.
  - Eq. (16): da Costa potential `−ħ²κ²/(8m)`.
  - Eq. (31): `H = (1/2m)(−iħ∂_s − ħτσ_y)² − ħ²κ²/(8m)`.
  - Eqs. (33)–(34): the helix.
  - Eq. (37): `E_± = (ħ²/2m)(k ∓ τ)² − ħ²κ²/(8m)`.
  - Equations are identical in v1 and v2. v2 reframes the derivation as a finite-width
    adiabatic projection.
- **Chronology.** 2026-06-02, after.
- **Lean.** `External/Adoption/TorsionGaugeWaveguide.lean`:
  - `helix_unit_speed`;
  - `helix_sigma`: `κ² + τ² = 1/ρ²`, so WCT's `σ = 1/ρ`;
  - `branch_minimum`;
  - `ground_energy_not_function_of_sigma`;
  - `locked_wavenumber_is_torsion`: the external preferred wavenumber is `τ`, which equals
    WCT's `σ` only when `κ = 0`.
- **Numerical check.** For eq. (39), `ρ = 28.21 nm`, `τ = 0.02500 nm⁻¹`,
  `ħ²τ²/2mₑ = 2.38×10⁻⁵ eV` (0.276 K) and `2π/τ = 0.251 µm`. All match.
- **Distinctiveness.**
  - Frenet–Serret.
  - da Costa (1981).
  - Twist- and torsion-induced gauge fields, refs. [8], [9], [12], [13].
  - Wilczek–Zee (1984).
- **Assessment.** Structural overlap: both are built on the Frenet pair. The two papers assign
  different geometric wavenumbers to the same curve, so the theories are not equivalent.

### #16: Sun, Cheng, Peng, Li, Zou, arXiv 2511.03208 v1/v2; Phys. Rev. A 113, 013327

- **WCT.** CORE-001: stability is identified with low-action, minimal configurations.
- **External.** A numerical BdG analysis. Its analytic claim is a ring of negative effective
  mass that is stable at a maximum of `F(R)`.
- **Chronology.** 2025-11-05, after the 2025-04-22 claim date.
- **Lean.** `External/Adoption/RingSolitonNegativeMass.lean`:
  `negative_mass_at_maximum_oscillates`, `positive_mass_at_maximum_unstable`.
- **Assessment.** Limiting counterexample to "stable ⇔ minimal". This is not evidence of
  adoption.

  First written in the fifth pass under the wrong rank (#17). Re-derived here for #16 after
  verifying the identity and the claim (CORE-001).

### #17: Mukherjee & Saito, arXiv 2606.25687 v1

- **WCT.** PFF-001.
- **External.**
  - Eq. (1): `ΔE = A²L_xΓ(k)`.
  - Eq. (2): `Γ = σ₂k² + σ₄k⁴ + O(k⁶)`.
  - Supplemental Material (SM) eqs. (12), (14), (26)–(34).
- **Chronology.** 2026-06-24, after.
- **Lean.** `External/Adoption/StripeSolitonBending.lean`:
  - `sin_sq_integral` (SM eq. (14));
  - `local_energy_shift_invariant`: the contact and LHY bending costs vanish exactly, which
    strengthens SM eqs. (29) and (34);
  - `positive_stiffness_no_band`.
- **Correspondence.** Read as a PFF symbol, `−Γ` has `a = −σ₂ < 0`, so there is no band
  (`pff_unstable_iff`). The paper's stability is the regime opposite to the PFF band design.
- **Distinctiveness.** Dipolar roton and stripe supersolid literature, refs. [34]–[46], from
  2003 on.
- **Assessment.** Independent.

### #19: Uecker, Verschueren, Knobloch, doi 10.1063/5.0331446 (BLK)

- **Access.** Chaos, online 2026-07-17. No 2026 preprint found.
- **WCT-side fact (independent of the external text).** `pff_symbol_is_swift_hohenberg`: the
  PFF symbol is the Swift–Hohenberg symbol (1977).
- **Assessment.** None for the external paper.

### #20: Pires, doi 10.1140/epjd/s10053-026-01252-6 (journal BLK; preprint arXiv 2604.12030 v1 read)

- **WCT.** CORE-001, GoR "Confinement and Quantization": `k_n = nπ/L`.
- **External (preprint).**
  - Eq. (4) `v_ℓ = ħℓ/(mR)`.
  - Eq. (8): Vlasov form.
  - Eq. (21): the discrete dispersion.
  - Eqs. (24)–(25): Bogoliubov sound.
  - Eq. (28): resonance.
- **Chronology.** The preprint is dated 2026-04-13, after.
- **Lean.** `External/Adoption/RingSuperfluidKinetic.lean`:
  - `discrete_dispersion_closed_form`: (21) ⇔ `Ω² = δ² + Gδ`;
  - `discrete_modes_real`;
  - `smooth_limit_drops_free_term`;
  - `resonance_independent_of_flow`;
  - `ring_winding_quantized`, `box_quantization`.
- **Errors and gaps.**
  1. Eq. (21) has a closed-form solution with real roots. The paper does not derive it.
     That solution differs from the smooth limit (24) by `δ²`.
  2. Eq. (8), `v_ℓ ∂_θ`, is dimensionally consistent only in units `ħ = m = R = 1`. These
     units are not stated, while `c_s² = gn₀/m` is written with dimensions.
  3. The Landau threshold does not follow from eq. (28) alone.
- **Distinctiveness.** Wigner/Vlasov kinetic theory; Landau (1941); Bloch (1973); Onsager–
  Feynman quantization.
- **Assessment.** Independent. The shared quantization is textbook.
- **Unresolved.** The journal version may differ from the preprint.

### #23: Rousselle, arXiv 2608.19277 v1–v3

- **WCT.** **No claim is assigned in the inventory.** Inferred comparison with KOIDE-001
  (text dated 2025-12-10):
  - `Q = 1/(3cos²θ)`;
  - `K(s)² = 2s/(2s+1)`;
  - `Q(s) = (2s+1)/(6s)`.
- **External.**
  - v3 eqs. (6)–(10): equipartition `I₀ = I₈`.
  - Eq. (13).
  - Eqs. (16)–(18): `Q = 2/3`.
  - Eq. (19): fitted `θ_F ≈ 0.2222`.
  - v1 claimed `θ_F = −2/9` is "rigorously locked". v3 calls it phenomenological.
- **Chronology.** v1 is dated 2026-08-18. That is after the KOIDE-001 text date and after the
  2026-06-03 commit.
- **Lean.**
  - `External/Adoption/KoideEquipartition.lean`:
    - `stationary_equipartition`;
    - `equipartition_iff_sum_rule`;
    - `sum_rule_gives_koide`;
    - `sign_condition_needed` (gap: eq. (18) needs `λ_k ≥ 0`; counterexample with
      `Q = 6/(1+2√2)² ≈ 0.409`);
    - `wct_spin_half`;
    - `equipartition_iff_cos_sq_half`.
  - `Bridges/CurveClosureLocking.lean`, `koide_equipartition_is_wct_spin_half`.
- **Numerical check.** With PDG masses, `Q = 0.6666645` and the fitted
  `θ_F = 0.2222216 ≈ 2/9`.
- **Correspondence.** The final conditions are mathematically equivalent:
  `I₀ = I₈ ⇔ cos²θ = 1/2`.
- **Distinctiveness.**
  - The condition is Koide (1981).
  - The 45° form is Foot (1994).
  - Singlet–octet equality from a U(3) family potential is Koide's model, which the paper
    cites as ref. [4].
  - `θ_F ≈ 2/9` is a known phenomenological value.
- **Evidence against adoption.**
  - A common pre-WCT ancestor.
  - No citation.
  - Different mechanisms: flavon potential versus spin-curvature identification.
- **Assessment.** Mathematical equivalence through a common pre-WCT ancestor.
- **Unresolved.** The claim assignment is the inventory owner's decision.

### #35: Panda, Silvestri, Coen, Monat, Grillet, de Sterke, Runge, doi 10.1364/OL.603068 (BLK; user anchor)

- **Access.** Optics Letters. Crossref record created 2026-06-18, published 2026-07-13. No
  arXiv preprint found.
- **Assessment.** None. Three of the authors also wrote #68, which is accessible and
  independent, but nothing is inferred from that.

### #37: Wang, Adhikari, Cates, doi 10.1063/5.0331589; arXiv 2602.22977 v1/v2 (user anchor)

- **WCT.**
  - CORE-001 (inventory claim).
  - The locking formula of MASS-002, eqs. (3.2)–(3.3), which is also WCT E3–E4 and is
    formalized in `WCT/Formalized/LoopLocking.lean`.
- **External.**
  - Eq. (7) `∮κ ds = 2πm`.
  - Eq. (35).
  - Eq. (36) `κ* = κ̄ + κ₀(c − c̄)`.
  - Eq. (38).
  - Appendix C, Props. C.3–C.4.
- **Chronology.** v1 2026-02-26, after both claims.
- **Lean.**
  - `External/Adoption/CurveCompositionClosure.lean`:
    - `locked_profile_constraint`, `locked_profile_minimizes`: the generic constrained
      minimizer `pᵢ + α/wᵢ`;
    - `sharp_energy`;
    - `two_arc_closure` (Prop. C.3 correct);
    - `polygon_closes`;
    - `polygon_fails_full_turn` (gap in Prop. C.4 when `M ∣ m`).
  - `Bridges/CurveClosureLocking.lean`, `closure_profile_is_wct_locking`: eq. (36), with unit
    weights and turning number `m`, is WCT's E4 locked gradient by definition.
- **Correspondence.** The two formulas are the same quadratic program with one linear
  constraint. The constraint `∮κ = 2πm` is Hopf's Umlaufsatz (1935).
- **Distinctiveness.**
  - Lagrange multipliers.
  - Kawakatsu et al. (closed loop with curvature–composition coupling), ref. 43.
  - Willmore and Cahn–Hilliard flows.
- **Evidence against adoption.**
  - The shared formula is generic and pre-WCT.
  - No citation.
  - The paper's distinctive content (closure frustration, multi-domain metastability) has
    no WCT counterpart.
- **Assessment.** Mathematical equivalence of a generic formula; independent lineage.

## 3. Unresolved obligations

- BLK full texts: #3, #4, #19, #35, and the journal version of #20.
- The #28 Supplementary Information.
- The claim assignment for #23 (inventory owner).
- Inventory-label proposals: #100 (DIRECT ADOPTION → structural overlap). For the others the
  label POST-DATE CONVERGENCE is chronologically correct; the assessment adds the
  relationship type.
- The following ranked batches, listed by displayed rank and permanent identifier, follow
  only after this batch's CI verification.

## 4. Verification

- **Receipt.** [6bbd1b0](https://github.com/rickyjreyes/wct-adoption/commit/6bbd1b0f21a2c3cd4f3a2fd6a650825a95931dbc), [CI run 49432109335](https://github.com/rickyjreyes/wct-adoption/actions/runs/49432109335).
- **Build and axioms.** Full `lake build` passed. The exhaustive audit covers 1286 project
  declarations (930 theorems), with standard axioms only.
- **Contracts.** Passing.
- **Pinned Trojan scan.** 80/80 files, 8,437 lines, 0 errors.
- **Premise adjudication.** There were 22 new E10 candidates at 02df8fc.
  - 9 premises were removed as unnecessary: `two_arc_closure` (×2), the hyperbolic and
    spherical `a ≠ 0`, the flat `r ≠ 0`, shell `a > 0`, `euclidean_radius_quadratic` (×2) and
    `sin_sq_integral` `L ≠ 0`. `sphere_average_convention_negative` `R ≠ 0` was also dropped.
  - 3 premises were weakened: `arsinh_bounds` to `z ≥ 0`, shell positivity to nonvanishing,
    and `equipartition_iff_cos_sq_half` to `N ≠ 0`.
  - The 8 remaining candidates each have a necessity counterexample in
    `Counterexamples/CorrectedBatchPremises.lean`.
  - After this pass the scan reports 126 E10 candidates: the 118 from before, plus these 8.
