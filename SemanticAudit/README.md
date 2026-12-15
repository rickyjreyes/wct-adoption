# Semantic audit

CI builds every case module and independently checks explicit reduced-model statements for all 20 cases, plus bridge contracts and the transitive axiom inventory of 83 tracked theorem roots. Allowed foundations: propext, Classical.choice, Quot.sound.

The pinned Trojan Horse checker (c3426e04831e74cefefba93891e2b04d83fb637c) scans the immutable repository commit and replays the source inventory. It is candidate screening only, not a mathematical-fidelity certificate. Own research is a separate control track, not the upstream external AI-generated corpus. Review all findings, independent theorem contracts, nonvacuity, and actual mathematical dependencies before upgrading any case's status.

No use of placeholder proofs or unauthorized axioms is intended. All external principal-theorem fidelity gates remain open.

## Audit receipt and candidate adjudication

Run [#6](https://github.com/rickyjreyes/wct-adoption/actions/runs/48866542166) on f062fe9 passed: 42 explicit roots, 31/31 scanned Lean blobs, complete source replay; three E10 hits. The two order hypotheses in delay_additive are used by omega; separate formal counterexamples show each is individually necessary. The third hit, hm in the statistical sensitivity inequality, is used by arithmetic normalization; zero extra cases refutes strict inequality, and the proof now explicitly supplies hm. These are hypotheses needed by the claims, not semantic backdoors. The new counterexamples and audit expansion require fresh CI. All full publication-fidelity gates remain open.

Run [#7](https://github.com/rickyjreyes/wct-adoption/actions/runs/48867033001) on f15c126 passed 51-root foundation audit and 31/31 source replay. The additional E10 flag in gain_gap pointed to a sufficient but unnecessarily strong assumption: the equality only needs a nonzero denominator. The theorem now uses that weaker domain condition, while the maximum and uniqueness claims retain strict concavity. The two elapsed-time order hypotheses are explicitly supplied to Nat.sub_add_cancel; their necessity is checked by the counterexample module. Latest proof obligations still await CI.

Run [#8](https://github.com/rickyjreyes/wct-adoption/actions/runs/48867363260) on e729684 passed 81-root audit, 35/35 source scan and replay. The remaining E10 in the verbatim pinned observation theorem is its threshold-domain assumption: with threshold zero a report cannot fall strictly below threshold. A separate counterexample checks this without editing the pinned source. Other E10s in that run were the gain and chronology assumptions already addressed. All 20 reduced-model contract examples and the 83-root audit await final CI.

## Final proof receipt

[CI #11](https://github.com/rickyjreyes/wct-adoption/actions/runs/48868028978) on `ab2c3d9af9d1c7abff00763fb7ee523bae6a85c8`: build and 20 case contracts passed; 83 theorem roots audited; 36/36 tracked Lean files scanned; 1,150 lines; zero scan errors; independent source replay passed. Four E10 candidates remain. In coherent_positive_physical_ratio, the three strict-positive hypotheses are passed via their `.le` projections to Real.sqrt_sq; the scanner does not tokenize that usage. These assumptions select the paper's positive physical-mass branch, although the algebraic transfer also works on a nonnegative branch with nonzero denominator. In the pinned observation theorem, the threshold premise is used by omega and its necessity is evidenced by the compiled zero-threshold counterexample. No confirmed headline defect is implied. Full semantic source fidelity and elaborated dependency extraction are still unresolved.

## Second-pass receipt

[CI #23](https://github.com/rickyjreyes/wct-adoption/actions/runs/48876322286) on `1b2aac19c4685ac0fa2887e918637e5525c5e5c9` passed the following:

- build;
- the 20 case contracts and the new principal-result restatements in `Contracts.lean`, written in standard notation (tanh, explicit Koide trig form, Rⁿ Wᵏ, nearest-integer winding);
- the 83 legacy roots;
- the new exhaustive audit `AllDeclarations.lean`, which enumerates every constant of the repository's own modules from the elaborated environment: 538 declarations, 339 theorems, foundations ⊆ {propext, Classical.choice, Quot.sound}. Compiler-IR `_cstage` auxiliaries are excluded; they reference the compiler-only `lcProof` and are not kernel terms;
- the Trojan Horse scan (42/42 files) with a passing independent replay.

19 E10 candidates were adjudicated in [STATUS](../STATUS.md). The audit found three premises that were unnecessary or too strong. Each was weakened, and necessity counterexamples were added (`geometric_bound_needs_eps_le_one`, `idler_bounded_at_zero`, `physical_ratio_needs_sign`).

## Fourth-pass receipt (source verification)

The source-layer modules (`*Source.lean`, `D4NLSE.lean`) added 498 declarations. Receipt: [f76dd27](https://github.com/rickyjreyes/wct-adoption/commit/f76dd27117ae7607591da6518d8cc3094d5fb0c1), [CI run 49380914450](https://github.com/rickyjreyes/wct-adoption/actions/runs/49380914450) passed. It audited 1094 project declarations (758 theorems) with standard axioms only, and the Trojan scan covered 55/55 files, 6,277 lines, with 0 errors and replay passing. The pinned scan raised the E10 count from 27 to 100 at cf5ca0f; the 73 new candidates are in the source layers. After the weakenings below, the count is 98: the four dropped premises are gone, and the two new `≠ 0` premises of `total_magnetization` are flagged in turn. The CI log has no "unused variable" warning, so every flagged premise is consumed by a tactic (`field_simp`, `nlinarith`, `positivity`, `simp_all`, `convert`, or a term projection such as `hf.intervalIntegrable`). Adjudication, by kind:

- **Removed or weakened (3 theorems, 4 premises).** Each premise was stronger than the proof needs, so it was dropped or weakened:
  - `RewardHackingSource.prop4_strict`: `0 < λ` is dropped, since eq. (1), `λ·φ̂′ = 1`, already forces `λ ≠ 0`.
  - `EvolutionarySafetySource.dsel_price`: `0 < Z` is weakened to `Z ≠ 0`. The sign results still assume `0 < Z` and need it, because flipping the sign of `Z` flips the sign of `Δ_sel`.
  - `CollectiveConformitySource.total_magnetization`: `0 < N, 0 ≤ Nₛ` is weakened to `N ≠ 0, N + Nₛ ≠ 0`.
- **Nondegeneracy (denominators that must be nonzero).** The identity fails or is undefined at 0 (Lean's `x/0 = 0` makes it false):
  - `complete_square` κ, k;
  - `polar_rho`/`polar_theta` u²+v²;
  - `eq8_*_root` Δ;
  - `homoclinic_level` a;
  - `derived_dispersion_eq12`/`derived_stability_iff` J, L;
  - `eq12_*` r;
  - `eq16_quadratic` R;
  - `positive_root_unique` / `eq16_minus_branch_negative` ν;
  - `gHBT_large_delay` τc;
  - `printed_eq11_unstable_below_threshold` γ_I.
- **Source domain hypotheses (stated in the paper; the conclusion is false or undefined outside them).**
  - Curve fit:
    - `r2_strictMono`/`r2_strictAnti` c>0 (at c<0 the monotonicity reverses);
    - `r2_tendsto` e>0.
  - Quantum wires:
    - `right_piece` α<1;
    - `eq25_iff_total_turning` a<0<b (the interval orientation);
    - `printed_Ueps_not_continuous` ε>0;
    - `odd_part_gap_diverges` c>0.
  - Koide and orientation:
    - `orientation_min_iff` ρ,r>0 (at ρ=0 the potential is constant);
    - `koide_quadratic_iff` x,y≥0 (needed for √ and for the cone root).
  - Gap and threshold conditions:
    - `kgap_iff` g>0;
    - `m21_not_standard_threshold_model` sinh²r<1/8 (the regime the paper discusses);
    - the time-crystal a>0, 0<Δ<2, 15Δ²≤9 bounds (the gap and the real-root conditions of eqs. 7–8, 15);
    - `eq13`/`other_branch` coefG>0 and `eq16_*` Ω²<1 (sub-critical rotation);
    - `kk_sq` v²≤1, `lift_neg`/`source_vs_grayJump_neg` v<0 (the branch);
    - `tanh_artanh` |x|<1;
    - `artanh_nonneg`, `tanh_bound` t≥0;
    - `eq5` β>1 (the spinodal exists only above criticality; for β≤1 the √ argument is negative);
    - `prop1_monotone` strict monotonicity of φ (the strict ordering fails for constant φ);
    - `foc` interior point and derivative (Fermat's theorem);
    - `contaminated_persists` e≠declassify, contaminated (declassify clears the flag, see `declassify_violates`).
- **Scanner artefacts.** `gHBT_zero_eq_m19` "n : ℝ" is a lambda binder, not a premise. `cont_ii` hf is used by term projection.

The `first | … | …` fallbacks that Lean reports as "never executed" (WindingEngineeringSource, KGapSolitonsSource, NonlinearTimeCrystals) are linter notes, not proof gaps.


## Fifth-pass receipt (adoption batches 1–2)

[d35940f](https://github.com/rickyjreyes/wct-adoption/commit/d35940fda51014b3e84a3f865d292823b77b99e6), [CI run 49422549680](https://github.com/rickyjreyes/wct-adoption/actions/runs/49422549680) passed:
- 1214 project declarations (860 theorems), standard axioms only;
- Trojan scan of 70/70 tracked Lean files (7,401 lines), 0 errors, independent replay passing.

E10 rose from 98 to 118. The pinned scan flagged 22 premises in the new modules. Adjudication:
- `ht` in `second_difference_exact` and `hm` in `equal_mass_chirp_pow_five` were unnecessary and are removed.
- `nss_on_ring` was weakened from positivity to `≠ 0`.
- Five premises have compiled necessity counterexamples (`Counterexamples/AdoptionBatchPremises.lean`).
- The rest guard divisions or select the source's physical branch.

Details: [Papers/AdoptionBatch2.md](../Papers/AdoptionBatch2.md#premise-audit).


Identity note (2026-12-15): the fifth-pass receipt above certifies the Lean code only. The case numbering of the fifth pass was wrong; see `Papers/IdentityReconciliation.md`. Module headers were relabelled by permanent identifier. The changes are comments only.


## Corrected fifteen-case receipt (2026-12-15)

[6bbd1b0](https://github.com/rickyjreyes/wct-adoption/commit/6bbd1b0f21a2c3cd4f3a2fd6a650825a95931dbc), [CI run 49432109335](https://github.com/rickyjreyes/wct-adoption/actions/runs/49432109335): 1286 declarations (930 theorems), standard axioms only. Pinned Trojan scan: 80/80
files, 0 errors, 126 E10 candidates. The 8 new candidates are backed by
`Counterexamples/CorrectedBatchPremises.lean`. Unnecessary premises were removed and others
weakened; the list is in `Papers/AdoptionBatch1-Corrected.md` §4.
