# Cross-repository bridges: plain-language derivations, counterexamples and obstructions

This document goes with the modules in `Bridges/Correspondence/CrossRepo*.lean`,
`RegistryFidelity.lean`, `AuthenticationBand.lean` and `DriftDetection.lean`, and with the
verbatim pinned Reyes sources in `WCT/Pinned/`. Each derivation below is a paraphrase of a Lean
proof that CI compiles. The Lean declaration is the authority; the prose is not. On every Reyes
side the pinned statement is used as written, never re-defined. Where a pinned proof needed a
v4.19 tweak, the file header says so.

Classes follow `Correspondence/schema.md`. "Reyes stronger" means the Reyes statement implies the
external one under the stated transformation and covers strictly more cases.

## 1. Koide equal-norm (WCT-03/WCT-05 and wct-lean `Koide`, `KoideDerivation`; R14)

**External.** Equipartition of the root vector `(a, b, c)` (`a, b, c ≥ 0`):
`a² + b² + c² = ⅔ (a + b + c)²`.

**Reyes.**
- `WCTLean.koide m₁ m₂ m₃ = (m₁ + m₂ + m₃)/(√m₁ + √m₂ + √m₃)²` (wct-lean `Koide.lean`,
  2026-05-25).
- `spinKoide s`, `curvatureHarmonicSq s`, `geometricKoide` (`KoideDerivation.lean`, 2026-06-27).

**Derivation.**
1. With `mᵢ = aᵢ²` we have `√(aᵢ²) = |aᵢ|`, so `koide = Σaᵢ² / (Σ|aᵢ|)²` (`koide_of_roots`).
2. For nonnegative roots, `Σ|aᵢ| = Σaᵢ`, and equipartition gives exactly `⅔`. That is
   `spinKoide (1/2)` (`equipartition_gives_spin_half_koide`).
3. Writing `cos²θ = S²/(3N)` with `S = Σaᵢ` and `N = Σaᵢ²`, equipartition becomes the curvature
   harmonic `cos²θ = curvatureHarmonicSq (1/2)` (`equipartition_cos_sq_is_curvature_harmonic`).
4. Hence `geometricKoide = 2/3` (`geometricKoide_half`).
5. The release R14 `koideFromRoots` equals `geometricKoide ∘ angleCosSquared` for every root
   vector with nonzero sum and norm (`geometricKoide_eq_R14`). The R14 harmonic objects are
   definitionally the wct-lean ones (`harmonic_objects_agree`).

**Class.** EQUIVALENT on the nonnegative cone. The Reyes side is stronger: it gives the whole
spin family `s`, and equipartition is the case `s = 1/2`.

**Obstruction.** The sign hypothesis cannot be dropped. Take `a = −1` with the other roots on the
equipartition cone. The quadratic relation still holds, but `koide ≠ ⅔`, because the Koide ratio
sees `|a|` and not `a` (`sign_obstruction_transfers`).

## 2. Toroidal winding and phase closure (WCT-02 and math F07 `PhaseLockingContinuous`)

**External.** Reduced sector energy `E(w) = a w² − b w` over integer windings `w`, with `a > 0`.

**Reyes.** The minimisers are the nearest integers to the centre
(`nearest_integers_unique`, `nearest_integers_tie`; math 2026-10-26).

**Derivation.**
1. Complete the square: `E(w) = a (w − b/(2a))² − b²/(4a)`. So the minimisers of `E` are the
   integers nearest to `b/(2a)` (`ground_set_eq_nearest`).
2. The nearest-integer set has the absolute-value form `|n − t| ≤ ½` (`nearest_set_iff`).
3. Off half-integers the ground winding is unique and equals `round(b/2a)`
   (`ground_unique_off_half`).
4. At a half-integer `k + ½` it is exactly `{k, k+1}` (`ground_degenerate_at_half`).
5. Conversely, the Reyes tie theorem is re-derived from the external characterisation
   (`reyes_tie_from_external`).
6. The Reyes uniform-weight sector functional `w₀/S · (2πn − Sσ₀)²` is the external energy with
   `a = 4π²w₀/S` and `b = 4πw₀σ₀`, up to an `n`-independent shift (`uniform_weight_transform`).
   The two centres agree: `b/2a = Sσ₀/2π` (`uniform_weight_centre`).

**Class.** EQUIVALENT under the stated affine map. The Reyes side is stronger: it allows general
weights, and the uniform weight is a special case.

**Nonvacuity.** `half_integer_witness` (`{0,1}`) and `unique_witness` (`{0}`).

**Necessity.**
- `centre_needs_weight`: `w₀ = 0` breaks the centre identity.
- `S = 0` is no longer excluded. The premise was removed, and both sides vanish there.

## 3. Finite-wavenumber selection, helix geometry, D4 dilation, band Green kernel (`RegistryFidelity`)

These are fidelity bridges. Each registry formula is proved equal to the pinned wct-lean object,
and the Reyes theorem is then transported to the registry:

- `e12Rate = quarticGrowthSymbol`. Consequence: the Swift–Hohenberg growth peaks exactly on
  `k² = 1` (`sh_selected_shell_from_reyes`).
- Helix: `κ = helixCurvature`, `τ = helixTorsion`, and `κ² + τ² = 1/(r² + b²)`
  (`helix_scale_from_reyes`).
- D4: the registry energy at dilation scalings is `dilationEnergy`. The Reyes lower bound
  `k⁴M − B²/(4P)` follows (`d4_lower_from_reyes`).
- Band Green kernel: definitionally the Reyes kernel, so positivity transfers (`bandGreen_pos`).

**Class.** EXACT for each fidelity equation.

## 4. Counterpropagating sidebands (WCT-09/WCT-10 and PVNP `SidebandEnergy`; `CrossRepoPVNP`)

**Coefficient map.** `(p, r) ↦ (h, g) = (−p, (p − r)/2)`. It is an involution pair
(`toSideband_toTimeCrystal`, `toTimeCrystal_toSideband`), and it sends one invariant to minus
the other (`invariant_map`).

**Derivation.** Each conservation law is obtained from the other theorem through the map, in both
directions (`timeCrystal_conservation_from_sideband`, `sideband_conservation_from_timeCrystal`).

**Instability.** For `h > 0`, a growing real mode exists iff `h + 2g < 0`
(`sideband_growing_mode_iff`). The proof combines the WCT-10 eigenvalue condition with the PVNP
sign criterion.

**Class.** EQUIVALENT (conservation) and CONSEQUENCE (instability).

**Obstruction.** The two *bound* theorems cover disjoint informative regimes
(`bound_regimes_disjoint`, with witness `(p, r) = (1, 1)`). The premise audit shows the PVNP sign
premises are not needed for the inequality itself. Outside the positive-definite regime, however,
the left side is `≤ 0` (`indefinite_regime_lhs_nonpos`), so the bound says nothing there.
Neither bound theorem is an instance of the other.

**External sharper than Reyes.**
- `1 − e^{−x} ≤ min(x, 1)` implies the PVNP `≤ √x` bound and is strictly sharper at `x = ¼`
  (`defect_strictly_sharper`).
- `x e^{−x} ≤ 1 − e^{−x}` implies the math `E57` bound, for all real `x`.

## 5. Mahalanobis authentication and WaveLock bands (`AuthenticationBand`)

**Theorem.** For any pseudometric: if the measurement noise is `≤ ε` and the true distance is at
least `θ + ε` (respectively below `θ − ε`), the measured decision is correct (`band_no_false_*`).
- The pinned WaveLock `l1` band theorems are the `List ℤ` instance (`wavelock_band_is_instance`).
- Whitening by `L` with `Σ⁻¹ = LᵀL` turns Euclidean distance into the Mahalanobis form
  (`whitened_dist_sq`), so the band theorem transfers to WCT-01 (`mahalanobis_band`).

**Class.** STRUCTURAL (supporting). Both sides are instances of a common pseudometric lemma. No
equation of one is an equation of the other.

**Obstruction.** Inside the band both errors occur (`band_errors_real`: threshold 5, noise 1).

## 6. RCA drift detection (RCA #66 I07 and Wavelock `RCADriftMetrics`; `DriftDetection`)

**Derivation.**
- A Rath alarm (three consecutive windows with ASI below τ) implies that the anchored latch has
  fired at each of those windows (`rath_imp_anchored`). So the anchored latch fires at least two
  windows earlier (`anchored_two_windows_earlier`).
- On a slow ramp, every step detector with threshold above the slope is silent forever, while
  Rath's rule fires (`ramp_step_evaded_rath_fires`). This is the real-valued counterpart of
  pinned Wavelock counterexample 7 (`wavelock_ce7`).

**Class.** PARTIAL. Rath's rule is a strict special case of anchored detection, and there is no
converse.

**Obstructions.**
- A one-window collapse fires the latch but never Rath (`transient_counterexample`).
- A whole behavioural-category collapse gives `ASI = 0.8` and is never detected
  (`category_masking`, `category_masking_never_fires`).

## 7. Priority targets with no Reyes Lean counterpart

The searches are recorded in `Correspondence/crossrepo/adjudication.json` → `priority_targets`.
Patterns over 16,756 Reyes declarations found:

- no curvature-confinement potential `−κ²/4`;
- no counterpropagating-pair or soliton-pairing statement;
- no density-dependent gauge or PFF statement;
- no `tanh`, mean-field or bifurcation statement.

These are recorded as **no Lean counterpart found**, not as incompatibilities. A failed search is
not evidence against correspondence.

## 8. Counterexample and obstruction inventory

| Item | Lean | Shows |
|---|---|---|
| Koide sign | `CrossRepoKoide.sign_obstruction_transfers` | equipartition without sign ≠ ⅔ |
| Band errors | `AuthenticationBand.band_errors_real` | both in-band errors occur |
| Transient drift | `DriftDetection.transient_counterexample` | latch fires, Rath never |
| Category masking | `DriftDetection.category_masking_never_fires` | ASI blind to category collapse |
| Ramp evasion | `DriftDetection.ramp_step_evaded_rath_fires`, `wavelock_ce7` | step detectors evaded |
| Bound regimes | `CrossRepoPVNP.bound_regimes_disjoint`, `bound_regimes_witness` | no instance relation |
| Indefinite regime | `Counterexamples.CrossRepoPremises.indefinite_regime_lhs_nonpos` | PVNP bound uninformative |
| Defect sharper | `CrossRepoPVNP.defect_strictly_sharper` | external bound strictly sharper |
| Premise necessity (13) | `Counterexamples/CrossRepoPremises.lean` | each listed premise is needed |
| Torsion blindness | `CurvatureConfinement.not_function_of_kgeom`, `kgeom_not_function_of_proxy` | da Costa term and Reyes mass not functions of each other |
| Rest-energy sign | `CounterpropagatingMass.rest_energy_needs_sign` | `Mc² = E₁+E₂` needs nonnegative energies |
| Boundedness gap | `CriticalityBridge.reyes_runaway_exceeds_unit`, `ErrorCascade.update_mem_unit` | cascade bounded, Reyes runaway unbounded |
| Bistability vs runaway | `CollectiveConformity.ferromagnetic_bistability` | supercritical outcomes differ |
| Rejection semantics | `AgentGovernance.kernel_rejection_absorbing` | fail-closed vs reject-and-continue |
| Hash collision | `AuditedGate.collision_breaks_evidence` | tamper-evidence needs collision-freeness |
| Bridge premise necessity (≈45) | `Counterexamples/BridgePremises.lean` | formerly argued E10 premises are needed |
| E10 second pass (9 + 1 corrected) | `Counterexamples/E10Witnesses.lean` | prop22 hN/hP, qc hγ, masses hs/hr, common_extremum hτ, total_potential hL/hd/hD; hm, hα removed |
| Premise-free variants | `dilation_unique_positive_any_P`, `stable_sideband_bound_unconditional`, `mul_exp_neg_le_one_all` | pinned Reyes premises unnecessary |

The E10 adjudication of every flagged premise is in `SemanticAudit/E10Adjudication.md`, and CI
checks that it is up to date.

## 9. Publication bridges PB-07 to PB-12 (manuscript equations, not only Lean registries)

These bridges compare external equations with equations transcribed from the dated Reyes
manuscripts (`WCT/Publications/ReyesManuscripts.lean`: [SOL] Solenoidal, 2025-10-27; [REW] Rest
Energy, 2025-11-11; [RCA], 2025-06-11). The machine-checked ledger is
`Correspondence/crossrepo/publication_ledger.json` (rendered in `Papers/PublicationCorrespondence.md`).

### PB-07 Curvature-induced confinement (`CurvatureConfinement`) — PARTIAL
- Reyes [SOL]: `m = (ħ/c)·k_geom` with `k_geom = √(κ² + τ²)`.
- External (da Costa thin-wire reduction): `V = −ħ²κ²/(8m)`, i.e. `V ∝ −κ²/4`.
- Derivation: `κ² = (κ²/(κ²+τ²))·k_geom²`, so `V = −(κ²/(κ²+τ²))·k_geom²/4` (`projection_identity`).
  For a planar curve (τ = 0) this is exactly `−k_geom²/4` (`planar_exact`), and the planar Reyes mass
  satisfies `(c·m/ħ)² = κ²` (`planar_mass_form`). So both depend on curvature through `κ²` alone.
- Obstruction: with torsion neither is a function of the other. (κ, τ) = (1, 0) and (0, 1) have the
  same `k_geom = 1` but different da Costa terms (`not_function_of_kgeom`). (0, 0) and (0, 1) have the
  same da Costa term (0) but different `k_geom` (`kgeom_not_function_of_proxy`). The da Costa term
  ignores torsion; the Reyes mass does not.

### PB-08 Counter-propagating populations and rest mass (`CounterpropagatingMass`) — UNRESOLVED
- Reyes [SOL]: two massless populations with opposite momenta carry an invariant mass.
- Verified: `M²c⁴ = (E₁+E₂)² − (E₁ − E₂)² = 4E₁E₂` (`pair_mass_sq`). The rest frame is the
  balanced case `E₁ = E₂` (`balanced_iff`, `rest_energy_balanced`), and a single population is
  massless (`single_population_massless`).
- Necessity: the rest-energy reading `Mc² = E₁ + E₂` needs nonnegative energies. At
  `E₁ = E₂ = −1`, `√(M²c⁴) = 2 ≠ −2` (`rest_energy_needs_sign`).
- No external paper in the inventory states this construction, so there is nothing to compare it
  with. The Reyes claim is verified; the correspondence is unresolved.

### PB-09 Density-dependent gauge and density-weighted locking (`DensityGaugeLocking`) — PARTIAL
- Reyes [REW]: `k_eff = ⟨k + g A⟩_w`, a weighted average of the covariant gradient.
- External: density-dependent vector potentials, `A = A₀ + a₁ ρ`.
- Derivation: `k_eff = ⟨k⟩_w + g⟨A⟩_w` (`keff_split`). With uniform A the coupling is a constant
  gauge shift (`uniform_is_gaugeShift`). With `A = ρ` and weights `w = ρ` (the density-linear gauge, up to a
  constant shift and scale) the shift is `g⟨ρ⟩_ρ = gΣρ²/Σρ` (`density_gauge_shift`), and `⟨ρ⟩_ρ ≥ ⟨ρ⟩` (`self_weighted_ge_mean`), with
  strict inequality for non-uniform density (`nonuniform_strict`).
- Gap: the external field enters the Hamiltonian dynamically (chiral solitons); the Reyes average is
  a static locking rule. Only the averaging algebra matches.

### PB-10 Error cascades vs RCA criticality (`CriticalityBridge`, arXiv:2603.04474) — PARTIAL
- External: `sᵢ(t+1) = (1−δ)sᵢ + (1−sᵢ)fᵢ`, linearised to `s(t+1) = ((1−δ)I + βA)s(t)`, with
  amplification iff `(1−δ) + βρ(A) > 1`.
- Reyes [RCA]: `E[A_t] = R_ψ^t A₀` with subcritical/critical/supercritical regimes for `R_ψ` below,
  at or above 1. This agrees with the registry recursion (`expectedActivation_eq_registry`).
- Forward: on an eigenvector of A with eigenvalue λ the linear cascade is the RCA recursion with
  `R_ψ = (1−δ) + βλ` (`cascade_eigenmode_is_reyes`), and the thresholds coincide (`cascade_threshold`).
- T4: one nonlinear step is one load-balance step `L + R_prop − R_corr` with `R_prop = (1−s)f` and
  `R_corr = δs` (`cascade_is_T4_step`). The state falls iff `R_prop < R_corr` (`cascade_T4_stability`).
- Reverse fails: the nonlinear external state stays in [0, 1] (`cascade_nonlinear_bounded`,
  `update_mem_unit`), while the supercritical Reyes amplitude leaves every bound
  (`reyes_runaway_exceeds_unit`). The linearisation is an upper bound (`one_sub_prod_le_sum`).

### PB-11 Mean-field conformity vs RCA criticality (`CriticalityBridge`, arXiv:2605.10721) — PARTIAL
- External: `m = tanh(β(m + h))`. At h = 0, `m = 0` is the unique fixed point iff β ≤ 1
  (`unique_fixed_point_iff`).
- Derivation: the slope of `tanh(βm)` at 0 is β (`conformity_slope`), so the linear part is the RCA
  recursion with `R_ψ = β`, and the threshold β = 1 is `R_ψ = 1` (`conformity_threshold_coincides`).
- Obstruction: above threshold the external system becomes bistable (`ferromagnetic_bistability`)
  and stays bounded, while the Reyes recursion runs away. Spinodal (eq. 5) and tipping (eq. 6)
  analysis have no Reyes counterpart.

### PB-12 Gated agent control (`AgentGovernance`, arXiv:2605.10481, 2611.10884) — STRUCTURAL
- Wavelock: `fold` applies a record only when `admissible` holds and otherwise fails closed;
  `View.authorizes` = not locked ∧ not prohibited.
- External: Algorithm 1 realises an action iff every check passes; the procedure FSM moves
  `s → s′` iff the guard holds and otherwise stays at `s`.
- All three are instances of `gatedStep adm step` (`kernel_fold_cons`, `fsm_is_gated_with_stay`). With
  one check the gate realises `execute k` exactly when the Wavelock guard passes
  (`gate_matches_execute_guard`).
- Obstruction: on rejection Wavelock is absorbing (`kernel_rejection_absorbing`) and a locked view
  blocks every execute (`kernel_locked_blocks_execute`), whereas the external systems continue. The
  audit-chain tamper-evidence holds only if the hash is collision-free (`root_injective`); one
  collision breaks it (`collision_breaks_evidence`).

### Adoption dimension for PB-07 to PB-12
Every Reyes date precedes every external v1 date. However, each shared object has a complete
classical antecedent: da Costa (1981); the invariant mass of a photon pair; density-dependent gauge
potentials (Edmonds et al. 2013); SIS thresholds (Wang et al. 2003); Curie–Weiss; reference
monitors and hash chains. None of the external texts cites Reyes, RCA or WCT. The history class is
therefore CLASSICAL_CONVERGENCE throughout. That is a statement about provenance only; the
mathematical classes above are unaffected.
