> **Identity note (2026-12-15).** These four records were selected by inventory label and
> permanent identifier, so the papers are correctly identified. The numbers below are
> internal `id`s, not displayed ranks:
>
> | Internal id | Displayed rank |
> |---|---|
> | #109 | physics 100 (also requested case #100) |
> | #220 | physics 208 |
> | #261 | physics 247 |
> | #325 | AI/RCA 25 |
>
> Under the reconciliation rule, the reclassification proposals below ("label unsupported",
> "independent", …) are **suspended**, and the inventory labels are left unchanged. The
> mathematics and the citation checks stand.

# Adoption investigation, batch 2: the four records labelled DIRECT ADOPTION (2026-12-14)

The inventory (`overlapRelationshipByUrl`) gives the label **DIRECT ADOPTION** to four records
outside the cases already examined: #109, #220, #261 (physics) and #325 (AI/RCA). The request
gives priority to evidence of direct and partial adoption, so these four are examined in
full before the ranked continuation. The inventory's own audit text already says the label
is "original author-designated", kept "for technical-adoption and priority review", and that
"attribution has not been established". This batch tests the label against the full texts.

All four full texts (arXiv v1) were read, including their reference lists. **None cites
Reyes, Wave Confinement Theory, PFF, RCA, or any Reyes Zenodo DOI.**

## Summary

| # | External work (DOI) | Reyes counterpart | Chronology | Lean | Shared object | Classification after review |
|---|---|---|---|---|---|---|
| 109 | Fleck, Seidel, Yelo-Sarrión, Javaloyes, Gurevich, arXiv 2611.03459 (10.48550/arXiv.2611.03459) | WCT-PFF-001 `σ(k) = r + ak² − bk⁴` | v1 2026-11-02, after PFF (verified copy 2025-11-14) | `LightBulletAberration` (6) | the operator `Δ²` | **structural overlap (pre-WCT operator); not adoption** |
| 220 | Kowalczyk, Mederski, Miranda, arXiv 2610.24261 (10.48550/arXiv.2610.24261) | WCT-CORE-001 | v1 2026-10-16 | `GrossPitaevskiiBranch` (8) | none specific (GP soliton) | **independent; label unsupported** |
| 261 | Nguyen, Dinh, arXiv 2610.24244 (10.48550/arXiv.2610.24244) | WCT-PFF-001 | v1 2026-10-16 | `BiharmonicBlowupScaling` (5) | the operator `Δ²` | **structural overlap (pre-WCT operator), limiting; not adoption** |
| 325 | Wang, Jiang, Liang, Fleming, Wang, arXiv 2605.03228 (10.48550/arXiv.2605.03228) | WCT-AI-001 (RCA, zenodo.17732661, claim date 2025-06-11) | v1 2026-05-04 | `ShadowMemoryClip` (3) | functional analogy ("anchoring" vs "shadow memory") | **functional analogy; not adoption** |

**Correction.** In all four cases the DIRECT ADOPTION label is unsupported by the
documentary evidence:

- None of the papers cites Reyes.
- None uses a Reyes-specific equation, term or construction.
- Every shared object has an explicit pre-WCT source, which the paper itself cites.

The correction is documented below case by case. It is not an automatic downgrade: each
step rests on a full-text check and on a proved mathematical statement.

## #109: aberration-stabilized light bullets

- **External equation.** Eq. (1):
  `∂ₜE = Y − (1 + iθ)E + iE|E|² + i d₂∂²_zE + d₃∂³_zE + iBΔ⊥E + iSΔ⊥²E`. The text states
  the transverse phase rate `−i(Bk² − Sk⁴)` and the confinement for `S < 0`, including
  `B < 0`.
- **WCT equation.** PFF (zenodo.17578766), §5: `σ(k) = r + ak² − bk⁴`, `b > 0`, a *real*
  growth rate (a Lyapunov band-pass). It enters a real amplitude equation, eq. (13).
- **Lean** (`External/Adoption/LightBulletAberration.lean`):
  - `transverse_symbol`: the source's phase rate.
  - `transverse_flow_unitary`: the transverse linear flow preserves every mode.
  - `pff_band_mode_grows`: a PFF band mode grows.
  - `no_transverse_band_growth`: the biharmonic term of eq. (1) cannot produce PFF band
    growth.
  - `aberration_phase_positive`: the `S < 0` confinement statement at the level of the
    symbol.
  - `cw_intensity`: the CW relation `|Y|² = I(1 + (θ − I)²)`.
- **Correspondence.** The only shared object is the biharmonic operator. Its coefficient is
  imaginary (dispersive) in #109 and real (dissipative) in PFF. The mechanisms are
  different: aberration-induced dispersion against band-pass growth.
- **Distinctiveness.**
  - Fourth-order diffraction or dispersion in nonlinear optics: Karpman (1996);
    Fibich, Ilan and Papanicolaou (2002); pure-quartic solitons (2016), cited by the paper
    in this lineage.
  - The aberration model is the authors' own earlier work (ref. [44]).
  - The LLE is Lugiato–Lefever (1987).
  - The Swift–Hohenberg form of PFF's symbol dates from 1977.
- **Evidence for adoption.** A shared `Δ²`. The paper postdates PFF.
- **Evidence against adoption.**
  - No citation.
  - Different coefficient type, with a proved obstruction to PFF band growth.
  - An explicit self-cited lineage.
- **Classification.** Structural overlap through a pre-WCT operator. Not adoption.
- **Unresolved.** The numerical bifurcation results (Figs. 2–10), which are not
  formalisable as stated.

## #220: GP branch in a coupled defocusing system

- **External equations.**
  - (1.1): `iψₜ = ψₓₓ + ψ(1 − |ψ|² − α|ϕ|²)`, `iϕₜ = ϕₓₓ + ϕ(1 − α|ψ|² − β|ϕ|²)`.
  - The branch `U_c = γ tanh(γx/√2) − ic/√2`, `γ² = 1 − c²/2`.
  - (1.4) energy and (1.5) bright mass.
- **WCT counterpart named by the inventory.** CORE-001 (GoR). GoR contains no coupled
  defocusing GP system and no dark soliton with nonzero background.
- **Lean** (`External/Adoption/GrossPitaevskiiBranch.lean`):
  - `hasDerivAt_T`, `deriv_T`, `hasDerivAt_T'` and `deriv2_T`: tanh calculus, from
    sinh/cosh.
  - `gp_branch_real` and `gp_branch_imag`: the stated branch solves (1.1) with `ϕ = 0`.
    This is **source-verified**.
  - `branch_parameters_exist`: for every `c² < 2`.
- **Distinctiveness.**
  - The GP dark/grey soliton: Tsuzuki (1971).
  - Orbital stability of the black soliton: Béthuel–Gravejat–Saut–Smets (2008), Lin
    (2002), and Gravejat–Smets. All are cited by the paper ([1], [2], [3], [8], [9]).
- **Evidence for adoption.** None found. The inventory text itself says the paper "does not
  use or test the WCT fourth-order model".
- **Classification.** Independent. The DIRECT ADOPTION label is unsupported.
- **Unresolved.** Global well-posedness and orbital stability. They are not formalised;
  doing so would be a major Mathlib undertaking.

## #261: blow-up for the inhomogeneous biharmonic NLS

- **External equations.**
  - (1.1): `i∂ₜu = Δ²u − |x|^{−b}|u|^{(8−2b)/N}u`.
  - The scaling `u_λ = λ^{N/2}u(λ⁴t, λx)`.
  - Mass and energy.
- **WCT equation.** PFF `σ(k) = r + ak² − bk⁴` (real coefficients, competing terms).
- **Lean** (`External/Adoption/BiharmonicBlowupScaling.lean`):
  - `critical_exponent_equation`, `critical_exponent_energy` and `energy_power_matches`:
    the mass-critical exponent arithmetic of the scaling.
  - `mass_invariant`.
  - `linear_flow_unitary`: the linear biharmonic flow is dispersive.
- **Distinctiveness.** Karpman (1996), Karpman–Shagalov (2000), Boulenger–Lenzmann (2017),
  Cho–Ozawa–Wang. All are cited by the paper.
- **Classification.** Structural overlap through the pre-WCT operator `Δ²`, with a limiting
  direction: blow-up for a single focusing nonlinearity. Not adoption.
- **Unresolved.** The localized virial argument (the paper's main theorem).

## #325: MAGE shadow memory

- **External equations.**
  - Eq. (1): the decision `d_t, e_t = J(a_t | τ_{t−1})`.
  - Eq. (6): the clipped surrogate (PPO/GRPO).
  - The design is stated to be inspired by the "shadow stack" of systems security.
- **RCA counterpart.** "Resonance-Confinement Architecture" (WCT-AI-001,
  zenodo.17732661), with an inventory claim date of 2025-06-11. The earliest copy in
  `geometry_of_resonance` is commit `f925c77` (2026-06-03); Zenodo could not be reached to
  confirm the deposit date. RCA's mathematics consists of empirical drift metrics (anchor
  survival rate, collapse score) and an entropy balance `dI/dt = ∫J·∇log p` (eqs. (12)–(17)).
  RCA has no decision function, memory module or RL objective.
- **Lean** (`RCA/External/Adoption/ShadowMemoryClip.lean`):
  - `clip_pessimistic`.
  - `clip_inactive`.
  - `clip_gain_bounded`.

  These are properties of eq. (6), i.e. of PPO (Schulman et al. 2017), which predates RCA.
- **Correspondence.** A functional analogy only: retaining safety-relevant context ("anchors")
  across a long horizon. No equation corresponds.
- **Chronology caveat.** MAGE (2026-05-04) postdates the inventory claim date, but the
  earliest commit-verified RCA copy (2026-06-03) postdates MAGE. Priority therefore rests on
  the Zenodo record, which could not be checked.
- **Classification.** Functional analogy. Not adoption. The DIRECT ADOPTION label is
  unsupported.

## Premise audit

The pinned Trojan-horse scanner flagged 22 new E10 ("unmentioned premise") candidates in
the batch-1 and batch-2 modules. Each was adjudicated:

- **Removed as unnecessary.**
  - `ht : t0 ≠ 0` in `second_difference_exact`: both sides are 0 when `t0 = 0`.
  - `hm : 0 < m` in `equal_mass_chirp_pow_five`.
- **Weakened.** `nss_on_ring` now assumes `u ≠ 0`, `D ≠ 0` instead of `0 < u`, `0 < D`.
- **Necessary, with a counterexample** (`Counterexamples/AdoptionBatchPremises.lean`):
  - `eps ≠ 0`: `second_difference_needs_eps`.
  - `ω ≠ 0`: `eps_pos_iff_needs_omega`.
  - `k ≠ 0`: `aberration_needs_k`.
  - `N ≠ 0`: `critical_exponent_needs_N`.
  - `0 ≤ ε`: `clip_gain_needs_eps`.
- **Necessary by inspection.** The remaining flagged premises guard a division or select
  the source's physical branch:
  - positive masses in `chirp_pow_five`, where real powers of negative numbers are not the
    physical formula;
  - `b ≠ 0` and `0 < a`, `0 < b` in the PFF lemmas, which are the PFF paper's own
    hypotheses;
  - `c² < 2`, the subsonic branch;
  - `Ω⊥ ≠ 0` with ratio 3;
  - `N ≠ 0` in `reduced_action`, where `N = 0` makes the derivative `L`.
