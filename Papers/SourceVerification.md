# Source verification of the first 20 cases (fourth pass, 2026-12-14)

This pass compares every existing formalisation with the full text of its source, where the
text could be obtained. No new cases and no new reduced models were added. For each case
the source equations were transcribed from the paper itself. Results proved in Lean are
named with their module. A result is called **source-verified** only when the Lean statement
is the source's own equation or claim, under the source's hypotheses.

Compilation, theorem counts and automated audits are not treated as evidence of
mathematical completeness. They show only that the stated Lean propositions are proved from
standard foundations. Whether those propositions are the source's mathematics is argued
case by case below.

## 0. Source access

Full texts were obtained from the official arXiv dataset mirror on Google Cloud Storage
(`storage.googleapis.com/arxiv-dataset/arxiv/arxiv/pdf/YYMM/ID vN.pdf`), which serves the
same PDFs as arxiv.org. arxiv.org, zenodo.org, nature.com and researchsquare.com could not be
reached from the working environment. Equations were read from the extracted text and,
where layout mattered, from rendered pages.

| Case | Source text used | Identity |
|---|---|---|
| WCT-01 | arXiv 2606.11644v1 | matches supplied DOI |
| WCT-02 | arXiv 2607.19840v1 | matches |
| WCT-03 | — (Nature Communications; publisher and preprint hosts unreachable) | **blocked** |
| WCT-04 | — (Zenodo 21195612 unreachable) | **blocked** |
| WCT-05 | arXiv 2607.29309v1 | matches |
| WCT-06 | arXiv 2412.07101v1, v2 | supplied DOI 10.1103/l9b2-pt7r; titles differ, match by content only (**probable**) |
| WCT-07 | arXiv 2605.10245v1, v2 | matches |
| WCT-08 | arXiv 2604.01856v1 | preprint of doi 10.1103/rt1z-yf5j; published version not compared |
| WCT-09 | arXiv 2608.13743v1 | matches |
| WCT-10 | arXiv 2607.07340v1 | matches |
| RCA-01, 03, 05, 07 | web reports (METR, OpenAI) read in earlier passes | no mathematics |
| RCA-02 | arXiv 2605.02812v1 | matches |
| RCA-04 | arXiv 2609.28614v1 | matches |
| RCA-06 | arXiv 2603.15727v1, v2 | title is "ClawWorm", not the supplied "AgentWorm" |
| RCA-08 | arXiv 2609.31186v1, v2 | matches |
| RCA-09 | arXiv 2606.05976v1, v2 | v2 title and authors match the supplied entry; v1 differ |
| RCA-10 | arXiv 2605.10721v1 | matches |

## 1. Completion matrix

Legend:

- **SV**: source-verified, meaning the source's equation or claim is formalised as stated.
- **SV\***: source-verified with a correction, meaning the source statement is false or misprinted, and the corrected statement is proved together with the counterexample.
- **RM**: reduced model, not the source's equations.
- **CB**: conditional bridge to a Reyes (WCT/RCA) result, valid under a stated identification.
- **IND**: independent, meaning there is no WCT/RCA counterpart.
- **UNR**: unresolved obligation.
- **BLK**: blocked by source access.

| Case | Source-verified layer | Corrections / counterexamples | Reduced models (older modules) | Bridge to WCT/RCA | Unresolved |
|---|---|---|---|---|---|
| WCT-01 | SV: whitening; confidence score; App. C-A exact E[R²] (any noise with mean 0, cov σ²I); App. C-B monotonicity, three cases, limit b/d; device numbers incl. critical D≈14.65 | notational: D_M with √ (main text) vs D² (App. C); E[R]≈√E[R²] is an approximation (upper bound by Jensen) | RM: scalar and full-covariance Mahalanobis algebra | IND (no Mahalanobis statistic in WCT) | Ledoit–Wolf, PCA, chi-square thresholds, data |
| WCT-02 | SV: eqs. (11)–(14) TF layer; eq. (12) first variation; eq. (13) root branch; eq. (14) turning points | SV\*: eq. (16) "±" must be "+" for 0≤Ω<1, ν≠0 | RM: `sectorEnergy` winding selection | CB: `LockingWinding` under the unjustified identification Σσ = πb/a | GP dynamics eqs. (5)–(9), normalisation (15), Bogoliubov (18)–(29) |
| WCT-03 | — | — | RM: `TimeCavity` | none | BLK: full operator not retrieved |
| WCT-04 | — | — | RM: `VortonKoide` | CB: R14 ⇔ WCT-04 scalar equivalence (on the reduced statement) | BLK: source not retrieved |
| WCT-05 | SV: eq. (2) D⁴NLSE (3-site window); eq. (10) linearisation; BdG ansatz; eq. (12) dispersion and the threshold γ_I > JL/2 | SV\*: printed eq. (11) has sin k where (1−cos k) is required; the printed form is inconsistent with (10) and (12) | RM: `gaugeShift` "momentum drag" is not a source equation | IND | eq. (8) inhomogeneous BdG, phase diagram, dynamics |
| WCT-06 | SV (probable source): eq. (2) solves the co-moving GP profile equation; density and zeros; phase lift; eq. (4) limits ∓π; eq. (3) winding step ±1 | old `grayJump` = source jump only mod 2π; the old theorem's mechanism differs (background current carries the unit) | RM: `WindingEngineering` | CB: `WindingR25` additivity (structural) | 2D functional eq. (1), coupling, numerics; source identity probable only |
| WCT-07 | SV: v1 eqs. (18)–(31) (earlier); v2 eq. (39) link factor; (41) stationary value; (43) Green sum = 2π²/9; γ_C3 = 2λ_B/9; (58) determinant; (61)–(63) selection θ = −2λ_B/9 | λ_B is free (`lambda_reaches_every_angle`); −2/9 ⇔ λ_B = 1; the minimum is 3-fold degenerate (`orientation_min_degenerate`); the τ test is Koide-only (`trig_masses_on_cone`) | — | CB: R14 ⇔ Koide cone (exact); IND for the Green/selection layer (no WCT counterpart found) | numerics (Table I) reproduced in mpmath only |
| WCT-08 | SV: eq. (15) units; eq. (25) ⇔ total turning; eq. (26) odd part | SV\*: eq. (28) U_ε is discontinuous at 0; for α = 1/2 the regularisation is **not** admissible (odd-part gap → −∞ pointwise) | RM: `QuantumWires` weak-coupling binding | IND | the L² step uses standard measure theory, not formalised |
| WCT-09 | SV: eq. (9) ⇔ (10),(11) ⇔ (12),(13); conserved H; fixed points; eqs. (7),(8),(15),(16) | none found | RM: averaged tongue (`NonlinearTimeCrystals`) | IND | averaging eq. (5)→(6); spatial model; eqs. (18)–(20) numerical only |
| WCT-10 | SV: eq. (2)→(3) averaging; eq. (4) rescaling; M13–M17, M19, M20, M22; Q conservation (M18) | SV\*: ramp coefficient δ₀γ/8, not δ₀γ/2; "pair number ∝ e^r" false (∝ e^{2r}/4); M21's 75 % is **not** the standard threshold-detector HOM model (`m21_not_standard_threshold_model`) | RM: `KGapSolitons` pair model = centre quadrature of M14–M15 at Δ=0 (proved) | IND | Airy asymptotics (5),(6) (no Mathlib Airy); FDTD; soliton dynamics |
| RCA-01 | — | — | RM: incident model | IND | no mathematics in source |
| RCA-02 | SV: Def. 6 language (earlier); RTW-A monitor; Theorem 1 in causal, declassification-free form (`theorem1_reset_free`) | SV\*: the literal invariant fails once declassification is allowed (`declassify_violates`); the dynamic rule does not enforce the static RTW constraint (`dynamic_rule_not_rtw`) | RM: taint monitor | CB: `LatchRTW` exact language equality on the reset-free fragment | hitting-set NP-hardness (Sec. 5.6); a bridge for the full RTW-A monitor |
| RCA-03 | — | — | RM | IND | no mathematics in source |
| RCA-04 | SV: App. E eq. (1) as FOC (`foc`); Props. 1, 2, 3 | Prop. 1 holds for any maximiser selection, but its proof ("φ′ invertible") is invalid under Assumption 2; SV\*: **Prop. 4 is false** (linear frontier), true under strict convexity (`prop4_strict`) | RM: artifact-review factorisation | IND for App. E; the RM artifact-review layer has RCA `ObservationRCA` as a model-level special case | Corollary 1 (qualitative) |
| RCA-05 | — | — | RM | CB: `ObservationRCA` (structural) | no mathematics in source |
| RCA-06 | Algorithm 1 and the infection definition read; no equations | — | RM: reachability model = Algorithm 1 Phase III with certain per-hop success | IND | source gives no stochastic model |
| RCA-07 | — | — | RM | IND | no mathematics in source |
| RCA-08 | SV: eq. (3) telescoping; eq. (5) and its worked example; Price-equation form and sign of the selection shift | none | RM: compounding-risk bounds | candidate only (Wavelock `step_detector_evaded`) | eq. (4) unspecified by the source |
| RCA-09 | Table 2 arithmetic (grid, bounds, "10 of 12", 23.3–93.3 pp) | none | RM: role-gap refutes content-only | IND | p-values need per-task data |
| RCA-10 | SV: eq. (2) → mean field (earlier); Methods E: F′, spinodal conditions, h = artanh(m)/β − m, eq. (5) **with sign**, attainment; Methods G: population identity, eq. (6), tipping condition | none | — | IND (no RCA population model) | saddle-node non-degeneracy; finite-N dynamics; fits |

Summary of statuses:

- **Sources read.** 18 of the 20 sources were read in full: 14 papers and 4 web reports. The 4 web reports contain no mathematics.
- **Source-verified layers.** 13 cases now have one: WCT-01, 02, 05–10 and RCA-02, 04, 08, 09 (arithmetic only), 10.
- **Blocked.** WCT-03 and WCT-04.
- **Algorithm only.** RCA-06 has an algorithm but no equations.
- **False or misprinted statements.** Nine source statements are false or misprinted. Each is established by a Lean counterexample or a proved correction:
  - WCT-02: eq. (16) sign.
  - WCT-05: eq. (11).
  - WCT-08: the admissibility claim.
  - WCT-10: three items (η factor, e^r, the M21 model).
  - RCA-02: two items (the literal invariant, the dynamic-rule claim).
  - RCA-04: Prop. 4.
- **Omitted hypothesis.** WCT-07 omits a hypothesis: the angle minimum is degenerate, and the "physical chamber" choice is needed.
- **Invalid proof of a true statement.** RCA-04 Prop. 1.

## 2. WCT cases

### WCT-01 (`RawCurveFingerprintsSource`)
- **Distance.** The main text defines D_M with a square root. Appendix C uses D² for the quadratic form, while C_claimed uses square-rooted distances. Both readings are formalised (`whitening`, `conf_pos_iff`).
- **App. C-A.** E[(u+η)ᵀA(u+η)] = uᵀAu + σ² tr A holds for *any* noise with mean 0 and covariance σ²I on any probability space (`expected_quadratic`). Gaussianity, which the text assumes, is not needed for this identity.
- **App. C-B.**
  - With t = σ², d r²/dt = (bc−ad)/(c+dt)² (`r2_hasDerivAt`).
  - This gives three monotonicity cases (`r2_strictMono`, `r2_strictAnti`, `r2_const`).
  - The limit is r² → b/d (`r2_tendsto`).
- **Device numbers.** The Δ signs and the critical D_c(0) ∈ (14.64, 14.66) for TianYan-287 are verified (`critical_287`).
- **Approximation.** E[R] ≈ √E[R²] is an approximation. The Delta-method correction printed in the source is right, and by Jensen √E[R²] is an upper bound.
- **Classification.** SV for App. C. IND from WCT.

### WCT-02 (`GiantVorticesSource`)
- The TF energy density, eq. (11), has stationarity condition eq. (12), which is its exact first variation (`eq12_is_first_variation`). The gradient term ∇n·A vanishes for radial n (`grad_radial_perp_azimuthal`).
- Eq. (13) is the root branch of eq. (12) that vanishes at the turning points of eq. (14).
- **Correction.** In eq. (16), for 0 ≤ Ω < 1 and ν ≠ 0, only "+" gives R*² > 0 (`eq16_unique_positive_branch`, `eq16_minus_branch_negative`). The printed "±" admits a spurious branch.
- The older `sectorEnergy a w² − b w` is a reduced winding-selection rule. The bridge to Reyes E3–E4 (`LockingWinding`) holds only under the identification Σσ = πb/a, which nothing in either source justifies, so it is a **conditional bridge**.

### WCT-05 (`D4NLSE`)
- The D⁴NLSE, eq. (2), linearised about Ψ = 1/√L (U = 0, μ = −2J), gives eq. (10) exactly (`eq10_is_linearisation`).
- The Bogoliubov ansatz leads to a 2×2 problem whose nontrivial solutions satisfy eq. (12): ω² = 4J²(1 − 4γ_I²/(J²L²))(1 − cos k)² (`derived_dispersion_eq12`).
- Stability holds iff γ_I ≤ JL/2 (`derived_stability_iff`).
- **Correction.** The σ_y coefficient printed in eq. (11) is (4γ_I/L) sin k. This is inconsistent with eqs. (10) and (12) (`printed_eq11_ne_derived`): the printed matrix is unstable below the paper's threshold (`printed_eq11_unstable_below_threshold`). The coefficient must be (4γ_I/L)(1 − cos k).
- The older `gaugeShift` ("momentum drag") is not an equation of the source. It is retained as a reduced model only.

### WCT-06 (`WindingEngineeringSource`)
- **Source identity.** The text used is arXiv 2412.07101 (v2 "Topological charges engineered by density zeros"). The supplied DOI's title differs, so the identification is **probable**, by content.
- **Verified.**
  - The dark-soliton profile, eq. (2), solves the co-moving GP profile equation (`gp_profile`).
  - The density minimum is v², with a zero iff v = 0.
  - The phase jump is Δϕ = −2 arctan(k/v), and eq. (4) gives the limits ∓π (`eq4_right`, `eq4_left`).
  - Eq. (3) gives a winding change of exactly ±1 at each density zero (`winding_step`).
- **Older module.** `grayJump u = 2 arccos u` equals the source jump only mod 2π (`source_vs_grayJump_pos/neg`). The old theorem reaches the correct net count (+1), but through grayJump(−1) = 2π at a velocity where no soliton exists (`no_soliton_at_unit_speed`). In the source the unit is carried by the background current (`background_carries_winding`).
- **Classification.** SV (probable source). RM for the old module. Structural CB through `WindingR25` additivity only.

### WCT-07 (`CompactCycleKoideSource`; earlier `CompactCycleKoide`)
- **Verified from v2.**
  - Link factor |1−e^{−inΔ}|² = 2(1−cos nΔ) (`link_factor`).
  - Mode-wise completing the square (`complete_square`, `stationary_value`).
  - **Eq. (43):** Σ_{n≥1}(1−cos(2πn/3))/n² = 2π²/9 (`green_sum`), proved from ζ(2) = π²/6 by removing the multiples of 3. Hence γ_C3 = 2λ_B/9 (`gammaC3_eq`).
  - **Eq. (58):** det(s1 + dU + d*U†) = s³ − 3s|d|² + e^{iδ}d³ + e^{−iδ}d*³, with U = e^{iγ}P and δ = 3γ (`det_Z_shift`). In polar form this is s³ − 3sr² + 2r³cos(3θ+δ) (`det_Z_polar`).
  - **Eqs. (61)–(63):** for ρ, r > 0 the orientation potential is minimised iff 3θ+δ ∈ 2πℤ (`orientation_min_iff`).
- **What the formalisation adds.**
  - The minimum is three-fold degenerate (−δ/3 and −δ/3 + 2π/3 both minimise; `orientation_min_degenerate`). Eq. (63) therefore needs the additional "physical chamber" selection, which v2 states in words.
  - λ_B is free. Every angle is reached by some λ_B (`lambda_reaches_every_angle`), and −2/9 is obtained iff λ_B = 1 (`minus_two_ninths_iff`). v2 says so itself, so the prediction θ = −2/9 is a normalisation choice, not a derivation.
  - The τ-mass test in Table I ("cone from m_e, m_μ") is the classic Koide prediction. Every eq.-(55) triple lies on the Koide cone for every θ (`trig_masses_on_cone`), and the predicted √m_τ is the larger root of the Koide quadratic (`koide_quadratic_iff`). It carries no information about λ_B or the determinant selection.
- **Numerics.** mpmath (30 digits) reproduces Table I: θ_eμ = −0.222222047…, θ_eμ + 2/9 = 1.7515×10⁻⁷, cone m_τ = 1776.96903 MeV, and the λ_B=1 normalised m_τ = 1776.96750 MeV.
- **Bridges.** The Koide-cone layer is exactly R14 / WCT-04 (`KoideR14`, `KoideTriangle`). No Reyes source contains the Green-sum or determinant-selection layer, so that layer is IND.

### WCT-08 (`QuantumWiresSource`)
- **Verified.**
  - Eq. (15) in units ħ²/2m = 1 (`eq15_units`).
  - Eq. (25) ⇔ total turning π−θ (`eq25_iff_total_turning`).
- **Correction.**
  - The printed U_ε of eq. (28) is discontinuous at 0 (`printed_Ueps_not_continuous`), so it is not the classical antiderivative that Definition A.3 requires.
  - For α = 1/2, every classical antiderivative of v_ε has odd part −2c(log(s+ε) − log ε) (`antiderivative_odd_part`). Its gap to the odd part of U_geo diverges to −∞ at each s > 0 (`odd_part_gap_diverges`).
  - L² convergence would give a.e. convergence along a subsequence at both s and −s, which this divergence contradicts. That last step is standard measure theory and is **not** formalised.
  - So the text's "easily verified … admissible regularization" is false.
- **Classification.** SV\*, IND.

### WCT-09 (`NonlinearTimeCrystalsSource`)
- The whole reduction chain is verified, eq. (6) → (9) → (10),(11) → (12),(13):
  - the conserved Hamiltonian, which generates (12),(13) canonically;
  - the complete fixed-point classification;
  - the gap edges of eq. (7) with width 4Δ/(4−Δ²);
  - the n = 2 edges of eq. (8);
  - the homoclinic level and ρ_max;
  - eq. (15);
  - eq. (16) as an exact solution of the reduced ODE.
- No error was found. Eqs. (18)–(20) were checked numerically only, with residual ≤ 10⁻¹⁰.
- **Classification.** SV, IND.

### WCT-10 (`KGapSolitonsSource`)
- **Verified.**
  - First-order averaging of the Mathieu form of eq. (2) gives eq. (3), μ = ½√((δ/2)² − d²), including the period averages (`averaged_flow_iff`, `eq3_rate`).
  - The Airy rescaling of eq. (4).
  - M13–M16 Bogoliubov growth, the k-gap condition |Δ| < 2g, and canonicity.
  - M17 TMSV moments N = sinh²r and ⟨n²⟩ = 2N² + N, with g_HBT(0) equal to the M19 ratio.
  - M22 visibility V(0) = 3/4, 0 < V ≤ 3/4, V → 0.
  - M18 conservation of Q.
- **Corrections.**
  - The ramp coefficient is δ₀γ/8, not δ₀γ/2 (`printed_eta_factor`). Only the sign enters eq. (4), so the Airy reduction survives.
  - "Pair number grows ∝ e^r" is false: N = sinh²r ∼ e^{2r}/4 (`pair_number_not_O_exp_r`).
  - M21's 75 % weak-squeezing visibility is not produced by the standard lossless 50:50, ideal-threshold-detector HOM model of the TMSV state (`m21_not_standard_threshold_model`, witness `m21_witness`). That model gives V → 1 as r → 0.
- **Older module.** The `KGapSolitons` pair model is exactly the centre quadrature of M14–M15 at Δ = 0 (`reduced_model_is_centre_quadrature`).
- **Classification.** SV\*, IND.

### WCT-03, WCT-04 (blocked)
- The full texts could not be retrieved. The existing modules remain reduced models.
- The R14 ⇔ WCT-04 equivalence is a theorem about the reduced Koide statement, not about the Zenodo source.
- No equations were invented for either case.

## 3. RCA cases

### RCA-02 (`AutonomousWormsSource`; earlier `AutonomousWorms`, bridge `LatchRTW`)
- **Monitor.** The RTW-A runtime monitor of Sec. 5 is formalised, with HighCap modelled as ¬Contaminated (the attenuation state):
  - deny exposed reads of tainted carriers while HighCap;
  - contaminate on any allowed exposed read of untrusted content;
  - deny A_H while contaminated;
  - taint writes made by a contaminated state (Assumption 1);
  - clear contamination on declassification.
- **Theorem 1, causal form (`theorem1_reset_free`).** For every start state and every declassification-free trace, no allowed exposed read of a carrier tainted at read time is followed by an allowed high-risk action.
- **Counterexamples.**
  1. *Declassification* (`declassify_violates`, `declassify_literal_chain`). Wτ(0), external read, R↑(0), declassify, A_H: every event is allowed and the chain completes. The invariant ¬∃ f,tw,tr,ta … needs "no declassification between t_r and t_a".
  2. *Overwrite* (`overwrite_all_allowed`, `dynamic_rule_not_rtw`). Wτ(0), clean W(0), R↑(0), A_H: every event is allowed. The projection onto {Wτ, R↑} is W·R↑, which Definition 6 rejects. So "this rule dynamically enforces the RTW trace constraint" is false as stated. The literal temporal chain also completes. The causal guarantee is not violated (`overwrite_not_causal`), because the read content is clean.
- **Bridge.** `LatchRTW` proves exact language equality with the pinned Wavelock latch kernel on the reset-free fragment. It also proves that credential-bound resets let the kernel escape the *static* RTW language. The full source shows that RTW-A has an analogous escape: declassification restores capabilities (counterexample 1). Compared with RTW-A rather than with Definition 6 alone, the earlier "strictly more permissive" statement is therefore not a difference in kind.
- **Unresolved.** A formal bridge between the full RTW-A monitor and the kernel is unresolved. The hitting-set formulation (Sec. 5.6) is not formalised.

### RCA-04 (`RewardHackingSource`)
- **Prop. 1 holds, in a stronger form.** For any strictly increasing φ (no convexity needed) and *any* maximisers r₁ at λ₁ < λ₂ and r₂, we get r₂ ≤ r₁ (`prop1_monotone`, by revealed preference). When both maximisers are interior and φ is differentiable there, r₂ < r₁ (`prop1_strict`, via the first-order condition `foc`).
- **Prop. 1's proof is invalid.** The source's proof uses "φ′ increasing, hence invertible". Assumption 2 (convex) gives only a non-decreasing φ′, and for φ = id the maximiser is not unique (`linear_frontier_all_optimal`).
- **Props. 2 and 3** hold as stated (`prop2_evasion`, `prop3_propensity`).
- **Prop. 4 is false under Assumptions 1–3** (`prop4_counterexample`). Take φ̂_t = φ̂_{t+1} = id, which is convex, strictly increasing and differentiable, and satisfies Assumption 3 with equality. With λ = 1, the points r_t = 1/4 and r_{t+1} = 1/2 are both interior maximisers satisfying eq. (1), yet r_{t+1} > r_t. Prop. 4 holds when the updated estimate has strictly increasing marginal detectability (`prop4_strict`).
- **Classification.** SV\*, IND.

### RCA-08 (`EvolutionarySafetySource`)
- **Eq. (3).** It telescopes along a trajectory (`eq3_telescope`).
- **Eq. (5).**
  - The worked example evaluates to +0.10 (`eq5_example`).
  - Δ_sel = 0 without selection and is invariant under a common shift of risks (`dsel_self`, `dsel_shift`).
  - For weight-proportional selection p ∝ qw, Δ_sel = Cov_q(w,r)/E_q[w] (`dsel_price`, via the weighted Chebyshev identity `two_cov`).
  - Hence Δ_sel ≥ 0 when w is comonotone with risk (`selection_shift_nonneg`) and ≤ 0 when anti-comonotone (`selection_shift_nonpos`). The source's interpretive sentence is a theorem for this class of selection rules.
- **Not formalisable.** Eq. (4) is a causal estimand whose probabilistic model the source leaves unspecified.
- **Classification.** SV for eqs. (3) and (5). The older compounding-risk module is RM. The correspondence to Wavelock `step_detector_evaded` remains a candidate only.

### RCA-09 (`SelfCorrectionSource`)
- The source is empirical, with n = 30 paired tasks and two-sided paired-bootstrap p-values. The p-values cannot be recomputed without per-task data.
- **Table 2 arithmetic (kernel-checked).**
  - Every entry is a rounded multiple of 100/30 pp.
  - Every L0 + Δ lies in [0, 100 %].
  - Exactly 10 of 12 rows have a significant lift.
  - The best significant lift per row ranges over 23.3–93.3 pp, as the abstract states.
- The older role-gap model remains RM.

### RCA-10 (`CollectiveConformitySource`; earlier `CollectiveConformity`)
- **Methods E.**
  - F′(m) = 1 − β(1 − tanh²) (`F_hasDerivAt`).
  - The second condition is β sech² = 1 (`F_deriv_zero_iff`).
  - The two spinodal conditions reduce to m = tanh(β(m+h)) together with β(1−m²) = 1 (`spinodal_iff`).
  - h = artanh(m)/β − m (`spinodal_bias`).
  - **Eq. (5)** holds as printed, including the sign of the right-hand side, for β > 1 (`eq5`). The proof uses (1−tanh²t)·t ≤ tanh t for t ≥ 0, that is, t ≤ sinh t cosh t (`tanh_bound`).
  - The spinodal is attained for every β > 1 (`spinodal_attained`).
- **Methods G.**
  - The population identity m = m_tot + z(m_tot − s) (`total_magnetization`).
  - Eq. (6) (`eq6_iff`).
  - The tipping condition z = β sech² − 1 (`tipping_iff`).
- **Not formalised.** Saddle-node non-degeneracy (F″ ≠ 0) and the finite-N dynamics.
- **Classification.** SV, IND (no RCA population model).

### RCA-06, RCA-01, RCA-03, RCA-05, RCA-07
- **RCA-06.** ClawWorm has no equations. Its infection definition (persistence, execution, propagation) and Algorithm 1 match the older reachability model only under certain per-hop success, whereas the source reports a 64.5 % aggregate ASR over 1,800 trials. It stays RM.
- **The four reports.** They contain no mathematics. Their modules are RM incident models, and nothing further can be verified.

## 4. Do WCT/RCA results reproduce the external results?

| Relationship | Cases |
|---|---|
| **Equivalent** (exact theorem) | Koide cone: R14 ⇔ WCT-04 (reduced) ⇔ WCT-07 coherent sector. RCA-02 Definition 6 ⇔ pinned latch kernel on the reset-free fragment |
| **Generalises** | Pinned latch kernel vs Definition 6 only (resets); not vs full RTW-A, which also resets |
| **Conditional** | WCT-02 ↔ Reyes E3–E4 (needs Σσ = πb/a); WCT-06 ↔ R25 (additivity only) |
| **Specialisation** (RCA ⊂ external model) | RCA `ObservationRCA` ⊂ RCA-04 artifact-review factorisation (reduced model, third pass) |
| **Independent / not encompassed** | WCT-01, 05, 08, 09, 10, the WCT-07 Green/selection layer, RCA-04 App. E, RCA-08, 09, 10 |
| **Incompatible** | none established |

No WCT or RCA statement derives an external principal result without added assumptions. In
particular, no Reyes source contains the WCT-07 Green sum, the λ_B normalisation or the
determinant selection, so −2/9 is not reproduced by WCT. No adoption or priority is
certified.

## 5. Declaration audit

CI is the only verifier here; no local Mathlib build is available. Each pushed revision is
checked in three ways:

- **Build and exhaustive axiom audit.** The project builds, and the axiom audit enumerates every declaration of the repository's own modules from the elaborated environment. Every transitive closure must lie in {propext, Classical.choice, Quot.sound}, and no `axiom` is allowed.
- **Contracts.** The 83 legacy theorem roots and the 20 case contracts are checked.
- **Trojan Horse scan.** The pinned scanner (c3426e04) is run with independent replay.

The audit rejected one revision of this pass. Two computable definitions containing lambdas
produced compiler `_elambda` auxiliaries, which the audit flags as axioms. Later revisions hit
the same problem with Finset and List `_spec` auxiliaries. A `noncomputable section` did not
help. Marking each such definition `noncomputable def` resolved it, with no change to any
statement; `decide` still works through kernel reduction.

**Premise audit.** The pinned scan flagged 73 new "unmentioned premise" (E10) candidates in
the source layers. Every one is consumed by a tactic (the build has no unused-variable
warnings). Four premises in three theorems were stronger than necessary and have been
weakened:
- `prop4_strict` no longer needs λ>0;
- `dsel_price` needs only Z≠0;
- `total_magnetization` needs only N≠0 and N+Nₛ≠0.

The rest are nondegeneracy conditions or the source's own domain hypotheses. For the
per-premise adjudication, see [SemanticAudit/README](../SemanticAudit/README.md).

Final receipt: [f76dd27](https://github.com/rickyjreyes/wct-adoption/commit/f76dd27117ae7607591da6518d8cc3094d5fb0c1), [CI run 49380914450](https://github.com/rickyjreyes/wct-adoption/actions/runs/49380914450). It audited 1094 project declarations (758 theorems: 498 new in this pass), with standard axioms only. The Trojan scan covered 55/55 tracked Lean files, 6,277 lines, with 0 errors, the independent replay passing and 98 E10 candidates, all adjudicated.

**Non-vacuity of the new layer.**

- *Hypotheses are satisfiable.* Each theorem with nontrivial hypotheses has them shown satisfiable:
  - `spinodal_attained` for `eq5`;
  - `prop4_counterexample` exhibits the hypotheses of Prop. 4 with the conclusion false;
  - `m21_witness`;
  - `declassify_violates` / `overwrite_*` are concrete traces;
  - `orientation_min_degenerate` gives explicit minimisers;
  - `critical_287` uses the paper's numbers.
- *Conclusions are not absorbed.* No conclusion is assumed. Where a source states an implication, the converse direction or a counterexample is proved separately.
- *Definitions match the source.* Definitions such as `gammaC3`, `Vtheta`, `F`, `G`, `U`, `dsel` and `step` transcribe the source formulas, so a reader can compare them line by line with the cited equations.
