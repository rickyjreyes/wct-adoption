# E10 unmentioned-premise adjudication (trojan-horse)

Scope: 98 E10 candidates new since adjudicated receipt 6bbd1b0 (lint at ffcd4f7).

Only `REMOVED`, `WEAKENED`, `NECESSARY_MECHANISED` and `UNNECESSARY_IN_PINNED_SOURCE` are backed by compiled Lean. `NECESSARY_ARGUED`, `STRONGER_THAN_NEEDED` and `ARGUED_UNNECESSARY_UNMECHANISED` are reasoned verdicts that have not been compiler-checked; they are not counted as verified.

| verdict | count |
|---|---|
| ARGUED_UNNECESSARY_UNMECHANISED | 2 |
| NECESSARY_ARGUED | 54 |
| NECESSARY_MECHANISED | 13 |
| REMOVED | 15 |
| SCANNER_FALSE_POSITIVE | 4 |
| STRONGER_THAN_NEEDED | 5 |
| UNNECESSARY_IN_PINNED_SOURCE | 4 |
| WEAKENED | 1 |

| # | module | declaration | premise | verdict | evidence |
|---|---|---|---|---|---|
| 0 | AuthenticationBand.lean | `band_no_false_negative` | `hε : dist m t ≤ ε` | NECESSARY_MECHANISED | Counterexamples/CrossRepoPremises.lean: band_fn_needs_noise |
| 1 | AuthenticationBand.lean | `band_no_false_negative` | `htrue : θ + ε ≤ dist t b` | NECESSARY_MECHANISED | Counterexamples/CrossRepoPremises.lean: band_fn_needs_margin |
| 2 | AuthenticationBand.lean | `band_no_false_positive` | `hε : dist m t ≤ ε` | NECESSARY_MECHANISED | Counterexamples/CrossRepoPremises.lean: band_fp_needs_noise |
| 3 | AuthenticationBand.lean | `band_no_false_positive` | `htrue : dist t b + ε < θ` | NECESSARY_MECHANISED | Counterexamples/CrossRepoPremises.lean: band_fp_needs_margin |
| 4 | BiharmonicBlowup.lean | `multiplier_laplacian` | `hr : r ≠ 0` | NECESSARY_ARGUED | N = 2, r = 0, s = 0 breaks the closed form |
| 5 | BiharmonicBlowup.lean | `defect_upper` | `hx : 0 ≤ x` | REMOVED | premise deleted from the statement; proof covers the excluded case (commit e4d906a) |
| 6 | BiharmonicBlowup.lean | `multiplier_fourth_power` | `hR : 0 < R` | STRONGER_THAN_NEEDED | domain premise stronger than required: R ≠ 0 suffices (argued; statement left as the source states it) |
| 7 | BiharmonicBlowup.lean | `mass_critical_relation` | `hN : N ≠ 0` | NECESSARY_ARGUED | N = 0 |
| 8 | BiharmonicBlowup.lean | `young_exponents` | `hb : b ≠ 0` | NECESSARY_ARGUED | b = 0 |
| 9 | BiharmonicBlowup.lean | `coercive_virial_assembly` | `hH : Hs ≤ 8 * K - 8 * DR` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 10 | BiharmonicBlowup.lean | `coercive_virial_assembly` | `hL : Ls ≤ ε * DR + F1` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 11 | BiharmonicBlowup.lean | `coercive_virial_assembly` | `hN : Ns ≤ ε * DR + F2` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 12 | BiharmonicBlowup.lean | `quadratic_bound` | `hX : 0 ≤ X` | REMOVED | premise deleted from the statement; proof covers the excluded case (commit e4d906a) |
| 13 | BiharmonicBlowup.lean | `quadratic_bound` | `ha : 0 ≤ a` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 14 | BiharmonicBlowup.lean | `quadratic_bound` | `h : X ^ 2 ≤ a * X + c` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 15 | BiharmonicBlowup.lean | `riccati_no_global` | `hκ : 0 < κ` | NECESSARY_ARGUED | κ = 0 admits the constant solution y = 1 |
| 16 | BiharmonicBlowup.lean | `pohozaev_consequences` | `hb4 : b < 4` | NECESSARY_ARGUED | b = 4 gives ω = 0 |
| 17 | BiharmonicBlowup.lean | `pohozaev_consequences` | `hB : 0 < B` | NECESSARY_ARGUED | B = 0 removes the sign of ω |
| 18 | BiharmonicBlowup.lean | `pohozaev_consequences` | `hq0 : 0 < q` | REMOVED | premise deleted from the statement; proof covers the excluded case (commit e4d906a) |
| 19 | BiharmonicBlowup.lean | `scaled_energy_negative` | `hA : 0 < A` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 20 | BiharmonicBlowup.lean | `hub_stated_exponents_inconsistent` | `hp : 0 < p` | WEAKENED | 0 < p weakened to p + 2 ≠ 0, the exact condition the proof uses |
| 21 | BiharmonicBlowup.lean | `d4_dilation_positive` | `hD : 0 < D` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 22 | BiharmonicBlowup.lean | `d4_dilation_positive` | `hγ : 0 ≤ γ` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 23 | BiharmonicBlowup.lean | `d4_dilation_positive` | `hS : 0 ≤ S` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 24 | BiharmonicBlowup.lean | `d4_dilation_positive` | `hz : 0 < z` | STRONGER_THAN_NEEDED | domain premise stronger than required: z ≠ 0 suffices for the identity; positivity used only for the sign conclusion (argued; statement left as the source states it) |
| 25 | BiharmonicBlowup.lean | `negative_energy_needs_focusing` | `hD : 0 < D` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 26 | BiharmonicBlowup.lean | `negative_energy_needs_focusing` | `h : D + γ * S / 3 < 0` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 27 | BiharmonicBlowup.lean | `dilation_unbounded_below` | `hP : P < 0` | NECESSARY_ARGUED | P = 0 makes the energy bounded below |
| 28 | CrossRepoPVNP.lean | `bound_regimes_disjoint` | `hp : 0 ≤ p` | NECESSARY_MECHANISED | Counterexamples/CrossRepoPremises.lean: disjoint_needs_sign |
| 29 | CrossRepoWinding.lean | `uniform_weight_centre` | `hS : S ≠ 0` | REMOVED | hS deleted; S = 0 case closed by simp |
| 30 | CrossRepoWinding.lean | `uniform_weight_centre` | `hw : w₀ ≠ 0` | NECESSARY_MECHANISED | Counterexamples/CrossRepoPremises.lean: centre_needs_weight |
| 31 | CubicQuinticNLS.lean | `prop22_from_identities` | `hK : K ≠ 0` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 32 | CubicQuinticNLS.lean | `prop22_from_identities` | `hN : K + ω * M + S - Q = 0` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 33 | CubicQuinticNLS.lean | `prop22_from_identities` | `hP : K / 3 + S / 3 - Q / 4 = 0` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 34 | CubicQuinticNLS.lean | `rescaled_constraints` | `hβ : 0 < β` | STRONGER_THAN_NEEDED | domain premise stronger than required: β ≠ 0 suffices for the rescaling identity (argued; statement left as the source states it) |
| 35 | CurvedWire.lean | `quasi_derivative_form` | `h2 : HasDerivAt dχ d2χ s` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 36 | CurvedWire.lean | `quasi_derivative_form` | `hu : HasDerivAt u v s` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 37 | CurvedWire.lean | `quasi_potential_units` | `hh : hbar ≠ 0` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 38 | CurvedWire.lean | `quasi_potential_units` | `hm : m ≠ 0` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 39 | DriftDetection.lean | `ramp_step_evaded_rath_fires` | `hθ : ε < θ` | NECESSARY_MECHANISED | Counterexamples/CrossRepoPremises.lean: ramp_needs_strict |
| 40 | GPBranch.lean | `qc_identity` | `hγ : γ ^ 2 = 1 - c ^ 2 / 2` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 41 | GPBranch.lean | `p_alpha_root` | `hα : 0 ≤ α` | STRONGER_THAN_NEEDED | domain premise stronger than required: α ≥ −1/8 suffices (discriminant) (argued; statement left as the source states it) |
| 42 | GPBranch.lean | `stationary_action_square` | `hr : r ≠ 0` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 43 | GPBranch.lean | `dark_bright_amplitudes` | `h : β - α ^ 2 ≠ 0` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 44 | GreenDressedKoide.lean | `masses_from_samples` | `hs : 0 < s` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 45 | GreenDressedKoide.lean | `masses_from_samples` | `hr : 0 ≤ r` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 46 | GreenDressedKoide.lean | `selfdual_iff_spin_half` | `hβ : 0 < β` | NECESSARY_ARGUED | β = −√2 |
| 47 | GreenDressedKoide.lean | `appendixA_eta` | `hη : 1 + η ≠ 0` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 48 | GreenDressedKoide.lean | `appendixA_eta_spin` | `hη : 0 < 1 + η` | REMOVED | premise deleted from the statement; proof covers the excluded case (commit e4d906a) |
| 49 | HelicalRibbon.lean | `sol_alpha_sq` | `h : 0 < r ^ 2 + b ^ 2` | REMOVED | premise deleted from the statement; proof covers the excluded case (commit e4d906a) |
| 50 | HelicalRibbon.lean | `wavenumber` | `hq : q ≠ 0` | REMOVED | premise deleted from the statement; proof covers the excluded case (commit e4d906a) |
| 51 | HelicalRibbon.lean | `wavenumber` | `hα : α ≠ 0` | REMOVED | premise deleted from the statement; proof covers the excluded case (commit e4d906a) |
| 52 | HelicalRibbon.lean | `two_M_sq_sub_K` | `hE : 0 < E` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 53 | HelicalRibbon.lean | `metricE_complete_square` | `hA : κ ^ 2 * Real.cos ζ ^ 2 + τ ^ 2 ≠ 0` | REMOVED | premise deleted from the statement; proof covers the excluded case (commit e4d906a) |
| 54 | HelicalRibbon.lean | `common_extremum` | `hτ : τ ≠ 0` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 55 | HelicalRibbon.lean | `eq23_from_eq21` | `hq : q ≠ 0` | REMOVED | premise deleted; degenerate case closed in the proof (this commit) |
| 56 | HelicalRibbon.lean | `eq23_from_eq21` | `hE : E ≠ 0` | REMOVED | premise deleted; degenerate case closed in the proof (this commit) |
| 57 | HelicalRibbon.lean | `total_potential_normalisation` | `hm : m ≠ 0` | ARGUED_UNNECESSARY_UNMECHANISED | proof sketch shows the excluded case is trivial (division by zero yields 0 on both sides); not yet compiled, so the premise is kept |
| 58 | HelicalRibbon.lean | `total_potential_normalisation` | `hL : L ≠ 0` | NECESSARY_ARGUED | witness: the factor set to 0 with hbar = m = 1, κ²+τ² ≠ 0, a = E = 1 makes the right side drop the hbar² term while the left keeps it |
| 59 | HelicalRibbon.lean | `total_potential_normalisation` | `hd : d ≠ 0` | NECESSARY_ARGUED | witness: the factor set to 0 with hbar = m = 1, κ²+τ² ≠ 0, a = E = 1 makes the right side drop the hbar² term while the left keeps it |
| 60 | HelicalRibbon.lean | `total_potential_normalisation` | `hD : D1 ≠ 0` | NECESSARY_ARGUED | witness: the factor set to 0 with hbar = m = 1, κ²+τ² ≠ 0, a = E = 1 makes the right side drop the hbar² term while the left keeps it |
| 61 | HelicalRibbon.lean | `total_potential_normalisation` | `hα : κ ^ 2 + τ ^ 2 ≠ 0` | ARGUED_UNNECESSARY_UNMECHANISED | proof sketch shows the excluded case is trivial (division by zero yields 0 on both sides); not yet compiled, so the premise is kept |
| 62 | LightBullet.lean | `confinement_regime_violates_e12_sign` | `hS : S < 0` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 63 | RingSuperfluid.lean | `flow_momentum_is_re_momentum` | `hm : m ≠ 0` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 64 | RingSuperfluid.lean | `flow_momentum_is_re_momentum` | `hR : R ≠ 0` | REMOVED | premise deleted from the statement; proof covers the excluded case (commit e4d906a) |
| 65 | ShadowMemory.lean | `algorithm1_is_pskl` | `A : Agent Tr Act Mem Stp` | SCANNER_FALSE_POSITIVE | bound variable of a structure or complex type, not a hypothesis |
| 66 | ShadowMemory.lean | `algorithm1_rejection_absorbing` | `A : Agent Tr Act Mem Stp` | SCANNER_FALSE_POSITIVE | bound variable of a structure or complex type, not a hypothesis |
| 67 | ShadowMemory.lean | `wavelock_latch_resettable` | `_hv : v.locked = true` | REMOVED | premise deleted from the statement; proof covers the excluded case (commit e4d906a) |
| 68 | ShadowMemory.lean | `advantage_sum_zero` | `hG : 0 < G` | REMOVED | premise deleted from the statement; proof covers the excluded case (commit e4d906a) |
| 69 | ShadowMemory.lean | `memReward_bounds` | `hγ1 : γ < 1` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 70 | ShadowMemory.lean | `lengthPenalty_jump` | `h : 0 ≤ lam` | NECESSARY_ARGUED | lam < 0 reverses the jump |
| 71 | SpectralLocking.lean | `rank_one_coherence_is_ccs_sq` | `hh : 0 < dotProduct h h` | REMOVED | premise deleted; degenerate case closed in the proof (this commit) |
| 72 | SurfaceNematic.lean | `mass_sq_same_quadratic_form` | `hh : hbar ≠ 0` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 73 | SurfaceNematic.lean | `mass_sq_same_quadratic_form` | `hc : c ≠ 0` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 74 | SurfaceNematic.lean | `sphere_breaks_circle_matching` | `hR : R ≠ 0` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 75 | SurfaceNematic.lean | `cylinder_mass_is_directrix_rate` | `hR : 0 < R` | STRONGER_THAN_NEEDED | domain premise stronger than required: R ≥ 0 suffices (argued; statement left as the source states it) |
| 76 | SwiftHohenbergDihedral.lean | `sh_symbol_pos` | `hμ : 0 < μ` | NECESSARY_ARGUED | μ = 0, k = 1 gives symbol 0 |
| 77 | SwiftHohenbergDihedral.lean | `sh_no_growing_band` | `hμ : 0 < μ` | NECESSARY_ARGUED | μ = 0 |
| 78 | SwiftHohenbergDihedral.lean | `no_e13_instance` | `u : ℂ` | SCANNER_FALSE_POSITIVE | bound variable of a structure or complex type, not a hypothesis |
| 79 | SwiftHohenbergDihedral.lean | `no_d4_instance` | `u : ℂ` | SCANNER_FALSE_POSITIVE | bound variable of a structure or complex type, not a hypothesis |
| 80 | SwiftHohenbergDihedral.lean | `radii_forces_Z1` | `hY : 0 ≤ Y0` | NECESSARY_ARGUED | Y0 < 0 |
| 81 | SwiftHohenbergDihedral.lean | `radii_forces_Z1` | `hr : 0 < r` | NECESSARY_ARGUED | r = 0 |
| 82 | TorsionWaveguide.lean | `projection_gives_covariant_derivative` | `hψ1 : HasDerivAt ψ1 dψ1 s` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 83 | TorsionWaveguide.lean | `projection_gives_covariant_derivative` | `hψ2 : HasDerivAt ψ2 dψ2 s` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 84 | PVNPSideband.lean | `stable_sideband_bound` | `hh : 0 < h` | UNNECESSARY_IN_PINNED_SOURCE | pinned Reyes code kept verbatim; premise-free version stable_sideband_bound_unconditional proved, plus indefinite_regime_lhs_nonpos |
| 85 | PVNPSideband.lean | `stable_sideband_bound` | `hg : 0 < h+2*g` | UNNECESSARY_IN_PINNED_SOURCE | pinned Reyes code kept verbatim; premise-free version stable_sideband_bound_unconditional proved, plus indefinite_regime_lhs_nonpos |
| 86 | PVNPSideband.lean | `mul_exp_neg_le_one` | `hx : 0 ≤ x` | UNNECESSARY_IN_PINNED_SOURCE | pinned verbatim; mul_exp_neg_le_one_all proves it for every real x |
| 87 | RCADriftDetectors.lean | `step_detector_evaded` | `hθ : 2 ≤ θ` | NECESSARY_MECHANISED | Counterexamples/CrossRepoPremises.lean: step_evasion_needs_two |
| 88 | RCADriftDetectors.lean | `measured_dev_bounds` | `hε : l1 m t ≤ ε` | NECESSARY_MECHANISED | Counterexamples/CrossRepoPremises.lean: measured_needs_noise |
| 89 | RCADriftDetectors.lean | `no_false_negative_outside_band` | `htrue : θ + ε ≤ l1 t b` | NECESSARY_MECHANISED | Counterexamples/CrossRepoPremises.lean: fn_band_needs_margin |
| 90 | RCADriftDetectors.lean | `no_false_positive_outside_band` | `htrue : l1 t b + ε < θ` | NECESSARY_MECHANISED | Counterexamples/CrossRepoPremises.lean: fp_band_needs_margin |
| 91 | WCTLeanCore.lean | `dilation_lower_bound` | `hP : 0 < P` | NECESSARY_MECHANISED | Counterexamples/CrossRepoPremises.lean: lower_bound_needs_P |
| 92 | WCTLeanCore.lean | `dilation_unique_positive` | `hP : 0 < P` | UNNECESSARY_IN_PINNED_SOURCE | pinned verbatim; dilation_unique_positive_any_P proves it with no sign on P |
| 93 | WCTLeanCore.lean | `dilation_unique_positive` | `hlam : 0 < lam` | NECESSARY_MECHANISED | Counterexamples/CrossRepoPremises.lean: unique_needs_positive_lam |
| 94 | Registry.lean | `e49_mass_gap` | `hh : hbar ≠ 0` | NECESSARY_ARGUED | hbar = 0 or c = 0 with Δ = 0, m = 1 |
| 95 | Registry.lean | `e49_mass_gap` | `hc : c ≠ 0` | NECESSARY_ARGUED | see hbar |
| 96 | Registry.lean | `twistAngle_hasDerivAt` | `hτ : Continuous τ` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
| 97 | Registry.lean | `d4_potential_square` | `hγ : γ ≠ 0` | NECESSARY_ARGUED | substantive input of the claim (derivative, identity or sign hypothesis the conclusion depends on); counterexample by deleting it is immediate but not mechanised |
