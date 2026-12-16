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
| Premise-free variants | `dilation_unique_positive_any_P`, `stable_sideband_bound_unconditional`, `mul_exp_neg_le_one_all` | pinned Reyes premises unnecessary |

The E10 adjudication of every flagged premise is in `SemanticAudit/E10Adjudication.md`, and CI
checks that it is up to date.
