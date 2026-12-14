# Second-pass mathematical manuscript (2026-12-11)

Every statement below is proved in Lean 4 (Mathlib v4.19.0) in the module named
with it, without `sorry` or added axioms. "Reduced model" means a model whose
equations are standard for the cited setting but were **not** transcribed
from the full external text in this pass. arxiv.org, zenodo.org and the Mathlib
cache host could not be reached from the working environment, so no new
full-text transcription was possible. Where a dossier cites equation numbers,
they come from the earlier pass's transcription.

Reyes sources consulted, pinned by commit:

- `rickyjreyes/Wavelock` `51cf16a5e00d7612bab0ba3019522b08483c7978` (2026-12-10): RCA reference kernel, `lean/WaveLockProofs/RCA*.lean`.
- `rickyjreyes/wct-lean` `a1e3ab515589332b5a1fb62a77f0faddef5f4378` (2026-11-25): `EQUATIONS.md` E3–E8 and `MASTER_EQUATIONS.md`.
- `rickyjreyes/mass` R14 and `geometry_of_resonance` R25, as pinned in the first pass.

Commit pins identify code snapshots. They do not establish publication chronology.

---

## 1. RCA-10: Curie–Weiss mean field from eq. (2) (`RCA/External/Dynamics/CollectiveConformity.lean`)

**Setting.** Eq. (2) of De Marzo et al. gives an agent's probability of choosing +1 as
p = e^{2β(m+h)}/(1+e^{2β(m+h)}). The expected ±1 opinion is 2p−1.

**Lemma 1 (`meanField_eq_tanh`).** 2p−1 = tanh(β(m+h)).
*Proof.* 2p−1 = (e^{2x}−1)/(e^{2x}+1) with x=β(m+h). Multiplying the numerator and
denominator of (e^x−e^{−x})/(e^x+e^{−x}) by e^x gives the same expression.

**Lemma 2 (`oddLogistic_lt_self`).** For x>0, tanh x < x.
*Proof.* If x ≥ 1 the claim follows from tanh x < 1. If 0<x<1, the power series
log(1+x)−log(1−x) = Σ 2x^{2k+1}/(2k+1) has positive terms, so it exceeds its
first two terms 2x+2x³/3 > 2x. Exponentiating gives e^{2x} < (1+x)/(1−x),
which rearranges to (e^{2x}−1)/(e^{2x}+1) < x.

**Lemma 3 (`lt_oddLogistic_of_small`).** If β>1 and 0<m<1−1/β, then tanh(βm) > m.
*Proof.* Use e^{2βm} ≥ 1+2βm. Then e^{2βm}(1−m) ≥ (1+2βm)(1−m) = 1+m+2m(β(1−m)−1) > 1+m,
because β(1−m)>1.

**Theorem 4 (sharp threshold, `unique_fixed_point_iff`).** Let β ≥ 0. The unbiased
mean-field equation m = tanh(βm) has m=0 as its only solution **iff** β ≤ 1.
*Proof.* (⇐) For m>0, tanh(βm) < βm ≤ m by Lemma 2 (or tanh 0 = 0 < m when β=0).
Oddness of tanh handles m<0. (⇒) If β>1, let g(m)=tanh(βm)−m. Then g(m₀)>0 at
m₀=(1−1/β)/2 by Lemma 3, and g(1)<0. By the intermediate value theorem g has a
zero in (0,1), which is a nonzero fixed point (`ferromagnetic_fixed_point`).
For β>1, −m* is also a fixed point (`ferromagnetic_bistability`).

**Theorem 5 (`biased_fixed_point_exists`).** For every β and h, the equation
m = tanh(β(m+h)) has a solution in (−1,1). This follows from the intermediate value theorem on [−1,1].

**Scope.** These results concern the deterministic mean-field map. The finite-N
stochastic dynamics, the stability of the ordered states and the paper's fits are not formalised.

**RCA relationship.** The Wavelock RCA kernel is a single-agent reference
monitor: an append-only log, a sticky latch on anchored deviation, and resets
bound to credentials. It has no population, mean-field or stochastic
transition model. No RCA statement recovers Theorem 4. Classification:
**independent, not encompassed.** No incompatibility theorem applies,
because the two frameworks do not share objects.

## 2. WCT-07, WCT-04 and R14: the Koide cone (`External/Mass/CompactCycleKoide.lean`, `Bridges/KoideTriangle.lean`)

**Theorem 6 (`equal_norms_iff_coherent`).** A real triple (x,y,z) satisfies
2(x+y+z)² = 3(x²+y²+z²) iff it equals the C3 samples (s+2u, s−u−√3v, s−u+√3v)
of some (s,u,v) with det = u²+v²−s²/2 = 0.
*Proof.* The C3 Fourier map is a bijection (`fourier_reconstructs`,
`samples_injective`) with inverse s=(x+y+z)/3, u=(2x−y−z)/6, v=(z−y)/(2√3).
Under it, the sum is 3s and the sum of squares is 3s²+6(u²+v²). So the Koide
relation becomes 6(u²+v²) = 3s², which is det = 0.

**Consequence.** The determinant condition (18) of the WCT-07 source **is**
the Koide cone in Fourier coordinates. It does not select a sub-family, so the
construction contains no prediction beyond the Koide relation itself.

**Theorem 7 (`koide_iff_trig`).** For x+y+z ≠ 0, the Koide relation holds iff
(x,y,z) = s(1+√2 cos(θ+2πk/3)), k=0,1,2, for some s ≠ 0 and θ.
*Proof.* (⇐) Take u = (s√2/2) cos θ and v = (s√2/2) sin θ. Then u²+v² = s²/2, and the
addition formulas give the three samples. (⇒) From Theorem 6, (u/r, v/r) with
r = s√2/2 is a unit vector. Take θ = arg(u/r + i v/r).

**Theorem 8 (`Bridges.KoideTriangle`).** WCT-04's 45° cone, WCT-07's equal
norms, and R14's `koideFromRoots = 2/3` / `angleCosSquared = 1/2` are the same
condition (with the stated nonzero-denominator hypotheses).
**Counterexample (`koide_underdetermines_ratios`).** The triples (1,1,4+3√2) and
(1,2,6+√39) are both positive cone points, and the second has three distinct
entries. The condition fixes one equation, not the mass ratios.

**Assumption audit.** The physical principal-root ratio needs only
nonnegative samples (`coherent_nonneg_physical_ratio`). Some sign condition is
necessary: the coherent triple (1−√2, 1+√2/2, 1+√2/2) has physical ratio ≠ 2/3
(`physical_ratio_needs_sign`).

**Classification.** R14 ⇔ WCT-04 ⇔ WCT-07 is a **mathematical equivalence of
scalar statements.** Koide geometry predates all three works. No mechanism or
adoption follows.

## 3. RCA-02 and the RCA latch kernel (`RCA/External/Propagation/AutonomousWorms.lean`, `Bridges/LatchRTW.lean`)

**Theorem 9 (`rtwAccept_false_iff`).** The R*W* monitor of Definition 6 accepts
exactly the traces Rⁿ Wᵏ. Equivalently, it rejects exactly those traces with a write
strictly before an exposed read (`rtw_rejects_iff_write_before_read`).
*Proof.* Induction on the trace with the two automaton states. In the written state,
the accepted language is exactly Wᵏ.

**Theorem 10 (`kernel_fragment_iff_rtw`).** Take Wavelock's verbatim `fold`
(pinned in `WCT/Pinned/RCAKernel.lean`). Map each write to an observation at
deviation θ, and each exposed read to `execute 0`, with baseline [0] and nothing
prohibited. Then the kernel accepts an encoded trace iff the external monitor
accepts it, from the same latch state.
*Proof.* Induction on the trace, generalising over the view. Executes are
admissible exactly when the view is unlocked. An observation at deviation θ ≥
threshold θ sets the sticky latch.

**Theorem 11 (strictness, `kernel_reset_escapes_rtw`).** On the full kernel
alphabet, a credential-bound reset after a below-threshold observation lets the
kernel accept an execute after a hazard. The projected pattern (write, read) is
rejected by the external monitor. Without a valid credential the same trace
fails closed (`kernel_reset_needs_credential`).

**Classification.** The external monitor is **exactly a specialisation** of the RCA
latch kernel: equal languages on the reset-free two-letter fragment. RCA is
**strictly more general** on its full alphabet. This is an automaton-level
correspondence. Complete mediation, taint soundness and adoption are not implied.

## 4. WCT-02 and Reyes E3–E8 (`External/Topology/GiantVortices.lean`, `WCT/Formalized/LoopLocking.lean`, `Bridges/LockingWinding.lean`)

**Theorem 12 (`ground_winding_iff`).** For a>0, w ∈ ℤ minimises
E(w) = a w² − b w over ℤ iff |w − b/(2a)| ≤ 1/2. A minimiser always exists
(`ground_winding_exists`, w = round(b/2a)). For a<0 none exists, because the
second difference is 2a < 0 (`no_ground_winding_of_neg`).
*Proof.* E(w) = a(w−b/2a)² − b²/4a. Integer minimisers of (w−t)² are the integers
within 1/2 of t: compare with w±1 for necessity, and factor
(m−t)²−(n−t)² = (m−n)((m−n)+2(n−t)) for sufficiency.

**Reyes E3/E4, discretised.** Take N unit cells with weights wᵢ>0, curvature σᵢ
and phase gradient gᵢ, subject to Σg = 2πn. Let W = Σ1/wᵢ and α = (2πn − Σσ)/W.

**Theorem 13 (`action_decomposition`, `locking_attained`, `locking_minimiser_unique`).**
Σ wᵢ(gᵢ−σᵢ)² = α²W + Σ wᵢ(gᵢ − σᵢ − α/wᵢ)². Hence E4 (g = σ + α/w) is the
unique constrained minimiser, and the minimum is α²W.

**Theorem 14 (findings about the Reyes text).**
- E5 (`2πn = ∮σ`) holds for the E4 minimiser iff α = 0 (`e5_requires_quantised_curvature`). It fails in general (`e5_counterexample`).
- The correct weighted identity is Σ w g = Σ w σ + αN (`e8_true_identity`). The printed E8 (`+ 2παN/W`) is false: for one cell with w=1, σ=0, n=1 the true value is 2π and the printed value is 4π² (`e8_counterexample`).

**Theorem 15 (`locking_sector_is_sectorEnergy`, `locking_selects_nearest`, `every_reduced_pair_realised`).**
The minimum energy in the winding-n sector, α²W, is the external reduced sector energy
a n² − b n plus a constant, with a = 4π²/W and b = 4πΣσ/W. So the
locking functional selects the winding nearest Σσ/2π. Every external pair
(a>0, b) is realised by a one-cell locking model.

**Classification.** The **reduced quadratic selection rules are equivalent**
under the identification Σσ = πb/a. That identification is an unproved
assumption: WCT derives no rotation parameter. Neither side is the nonlinear
Gross–Pitaevskii dynamics of the source.

## 5. WCT-08: weak-coupling binding (`External/Curvature/QuantumWires.lean`)

**Theorem 16 (`weak_coupling_bound_state`).** Let V ≤ 0 be supported in [−R,R]
with Σ V < 0 on ℤ. Then there is a finitely supported φ (a tent of half-width
L = R+k) with Σ(φ(n+1)−φ(n))² + Σ V φ² < 0.
*Proof.* The tent is 1-Lipschitz, so the kinetic sum is at most 2L+2
(`kinetic_le`). On [−R,R], φ ≥ L−R = k (`tent_ge`), so the potential term is at
most k²ΣV. Choose k with k(−ΣV) > 2R+4. Then k²(−ΣV) > 2Rk+4k ≥ 2R+2k+2.

**Scope.** This is a lattice discretisation. The min–max step to an eigenvalue, the
thin-tube limit producing −κ²/4, and the paper's singular potentials are
not formalised. The assumption audit found the hypothesis R ≤ L unnecessary and
removed it.

**WCT relationship.** `wct-lean`'s curvature operator Θ[ψ] = −∇²ψ/(ψ+ε e^{−α|ψ|²})
is nonlinear and has no stated linear bound-state theorem. **Inconclusive / not
encompassed.**

## 6. WCT-09: first-tongue averaged dynamics (`External/Photonics/NonlinearTimeCrystals.lean`)

Assume the averaged system A' = −pB, B' = rA with p = (σ+q)/2, r = (σ−q)/2 and σ = a−1.
The averaging step itself is not formalised.
- `averaged_rate_eq_gain`: with q = aδ/2, −pr = gainDiscriminant(δ,a)/4. This ties the dynamics to the first-pass gain optimum 4/(4−δ²).
- `tongue_exponential_solution`: if κ² = −pr, then A = e^{κt}, B = −(κ/p)e^{κt} is an exact solution.
- `outside_conserved`, `outside_bounded`: every solution conserves rA²+pB². For p,r>0 this bounds A.

## 7. WCT-10, WCT-03 and WCT-06 (reduced kinematics)

- WCT-10 (`KGapSolitons.lean`): for a' = gb and b' = ga, a²−b² is conserved by every solution (Manley–Rowe). (a₀ cosh gt + b₀ sinh gt, b₀ cosh gt + a₀ sinh gt) is the explicit solution. A seeded single mode gives cosh²−sinh² = 1 with an unbounded idler.
- WCT-03 (`TimeCavity.lean`): phase continuity on x = vt holds iff ω−vk is invariant (`phase_matching_iff`). With ω n = c k this gives ω₂ = ω₁(c−n₁v)/(c−n₂v). When n₂v = c, phase matching forces ω₁(c−n₁v) = 0 (`luminal_blocks_transmission`). The hypothesis c ≠ 0 was eliminated as unnecessary.
- WCT-06 (`WindingEngineering.lean`): the gray-soliton phase jump is Δ(u) = 2 arccos u. It is strictly decreasing on [−1,1], with Δ(1)=0, Δ(0)=π and Δ(−1)=2π. Driving the soliton from u = 1 to u = −1 with the background restored changes the winding by exactly +1 (`acceleration_changes_winding`). This relates to R25 only through integer additivity (first pass). **No WCT derivation** of the soliton mechanism exists.

## 8. WCT-01 and RCA-08

- WCT-01 (`RawCurveFingerprints.lean`): for the full-covariance score (x−μ)ᵀC⁻¹(x−μ), affine equivariance holds: (A C Aᵀ, Aμ+c, Ax+c) gives the same score for invertible A. The score is positive with d² = 0 ⇔ x = μ for positive-definite C, and the diagonal score is the special case C = diag(1/p). The chi-square law and thresholds are not formalised. WCT has no Mahalanobis statistic: **independent.**
- RCA-08 (`EvolutionarySafety.lean`, reduced model): if each generation preserves safety with probability at most 1−ε, survival is at most (1−ε)ⁿ and tends to 0. Without uniform risk, decay can fail (`no_decay_without_uniform_risk`). The candidate RCA analogue is Wavelock's `step_detector_evaded` / `kernel_latches_on_anchored` (per-step checks cannot bound cumulative drift). Without the paper's text this mapping is **candidate only.**

## 9. Cases without new mathematics

RCA-01, RCA-03, RCA-05 and RCA-07 are incident or disclosure reports with no
mathematical theorem to formalise. The first-pass event-logic lemmas stand, and the
classification is **non-mathematical / inconclusive.** RCA-04, RCA-06, RCA-09 and WCT-05 are treated in §11 (third pass).

## 10. Overall assessment

Across the 20 cases, the strongest established relationships are:
- an exact scalar equivalence (Koide: R14 ⇔ WCT-04 ⇔ WCT-07);
- an exact automaton specialisation, strict on the RCA side (RCA-02 ⊂ Wavelock kernel);
- an equivalence of reduced selection rules under an explicit, unjustified parameter identification (WCT-02 ↔ E3–E4).

None shows that WCT or RCA predicts or derives an external result without
added assumptions. The formalisation also falsified two printed Reyes identities, E5 and E8,
as consequences of E3–E4.

## 11. Third pass (2026-12-14): WCT-05, RCA-04, RCA-06, RCA-09

Full texts are still unreachable, so these are reduced models built from abstract-level descriptions. Every theorem below is kernel-checked: CI run 49360678637 at 58b4cd0 audited 596 declarations (383 theorems), all closing over the three standard axioms only.

**WCT-05.** Consider the DNLS i∂ₜψⱼ = −J(e^{igρ}ψⱼ₊₁ + c.c.) + U|ψⱼ|²ψⱼ with a uniform plane wave ψⱼ = √n e^{ikj}. Its energy is E(k) = −2J cos(k − gn) + Un/2. For J > 0 the minimum is attained exactly at k ∈ gn + 2πℤ: the density drags the condensate momentum (`planeWave_ground_unique`). Linearising about the ground state gives ω²(q) = ε(q)(ε(q) + 2Un), with ε(q) = 4J sin²(q/2):
- ω(0) = 0: the uniform phase is gapless (`bogo_goldstone`).
- For J > 0, all modes are real iff Un ≥ 0 (`bogo_stability_iff`). If Un < 0, the intermediate value theorem gives q with ε(q) = min(−Un, 2J), and there ω² < 0.
- A growing quasiparticle gap therefore needs the broken-translation (soliton) state.
- Density-dependent corrections to the fluctuation operator are not formalised.

**RCA-04.** Let review: A → Bool act on artifacts. Exactness for `hacked` is equivalent to `hacked` factoring through `artifact`, i.e. to the absence of a collision (`exact_review_iff_no_collision`, using choice for the inverse direction). Forgeable honest artifacts make exact review impossible. Injective full traces make it possible. The RCA report-channel impossibility is the case "artifact = unconstrained report".

**RCA-06.** Infection after n rounds, Iₙ₊₁ = Iₙ ∪ E[Iₙ], is monotone (persistence). Its union is exactly the E-reachability closure of the seeds (`eventually_infected_iff_reachable`). Regions closed under unblocked edges contain the spread. Volatile storage defeats re-firing.

**RCA-09.** For a correction policy d(role, content), content-only means d factors through content. That forces equal corrected counts across roles for byte-identical claims (`content_only_role_invariant`), so the reported role gap refutes content-only correction. The converse fails (`no_gap_does_not_certify`).

**Classification.**
| Case | WCT-05 | RCA-04 | RCA-06 | RCA-09 |
|---|---|---|---|---|
| Classification | independent (formal cosine-minimiser analogy with E3–E4 only) | the RCA observation bridge is a specialisation of the factorisation theorem | analogy to credential-bound transitions | independent |

No adoption is established.


## 12. Fourth pass: source verification

The fourth pass compares each case with the full text of its source, and it supersedes the source-access caveat of §11. Several statements there are corrected for the source text: WCT-05 eq. (11) is misprinted, and RCA-04 Proposition 4 is false as stated. See [SourceVerification.md](SourceVerification.md) for the completion matrix, the corrections and the blocked cases (WCT-03, WCT-04).
