# All Lean source files (corrected fifteen-case pass, 2026-12-15)

## `Bridges.lean` (7 lines)

```lean
import Bridges.KoideR14
import Bridges.WindingR25
import Bridges.ObservationRCA
import Bridges.LatchRTW
import Bridges.LockingWinding
import Bridges.KoideTriangle
import Bridges.CurveClosureLocking
```

## `Bridges/CurveClosureLocking.lean` (32 lines)

```lean
import External.Adoption.CurveCompositionClosure
import External.Adoption.KoideEquipartition
import WCT.Formalized.LoopLocking

/-! # Rank #37 (10.1063/5.0331589) and rank #23 (arXiv 2608.19277) ↔ Reyes WCT

* `closure_profile_is_wct_locking`: the external locked profile (Wang–Adhikari–Cates eq. (36)
  in discretized form, constraint total `2πm`) is the WCT E4 locked gradient
  `σ + α/w` with `α = (2πn − Σσ)/Σ(1/w)`, for the same weights, preferred profile and
  integer winding. With unit weights and preferred profile `κ₀c` it is eq. (36) itself.
* `koide_equipartition_is_wct_spin_half`: Rousselle's equipartition `I₀ = I₈` is the
  condition `cos²θ = K(1/2)² = 1/2` of WCT-KOIDE-001.

Classification: mathematical equivalence of the constrained-minimizer formulas and of the
Koide scalar conditions. Both pieces of mathematics predate WCT: Lagrange multipliers for a
linear constraint, Hopf's Umlaufsatz (1935), Foot (1994) and Koide's U(3) model. No adoption
follows from either equivalence. -/

namespace Bridges.CurveClosureLocking

open WCT.Formalized.LoopLocking External.Adoption.CurveCompositionClosure

theorem closure_profile_is_wct_locking {N : ℕ} (w σ : Fin N → ℝ) (n : ℤ) (i : Fin N) :
    lockedProfile w σ (2 * Real.pi * n) i = lockedGradient w σ n i := by
  rfl

theorem koide_equipartition_is_wct_spin_half (S N : ℝ) (hN : N ≠ 0) :
    S ^ 2 / 3 = N - S ^ 2 / 3 ↔ S ^ 2 / (3 * N) = 2 * (1 / 2 : ℝ) / (2 * (1 / 2) + 1) := by
  rw [External.Adoption.KoideEquipartition.equipartition_iff_cos_sq_half S N hN]
  norm_num

end Bridges.CurveClosureLocking
```

## `Bridges/KoideR14.lean` (27 lines)

```lean
import External.Mass.CompactCycleKoide
import WCT.Pinned.R14Koide

namespace Bridges.KoideR14

open External.Mass.CompactCycleKoide ReleaseProofs.R14

/-- A scalar invariant equivalence, not equivalence of physical theories. -/
theorem equal_norms_iff_r14 (x y z : ℝ) (hs : x+y+z ≠ 0) :
    equalNorms x y z ↔ koideFromRoots x y z = 2/3 := by
  unfold equalNorms koideFromRoots
  rw [div_eq_iff (pow_ne_zero 2 hs)]
  constructor <;> intro h <;> linarith

theorem coherent_samples_r14 (s u v : ℝ) (hs : s ≠ 0)
    (hdet : coherentDet s u v = 0) :
    koideFromRoots (sample0 s u) (sample1 s u v) (sample2 s u v) = 2/3 := by
  exact coherent_koide_ratio s u v hs hdet

theorem cone_cosine_squared (x y z : ℝ) (hs : x+y+z ≠ 0)
    (hn : x^2+y^2+z^2 ≠ 0) (h : equalNorms x y z) :
    angleCosSquared x y z = 1/2 := by
  have hp := koide_geometric_invariant x y z hs hn
  rw [(equal_norms_iff_r14 x y z hs).1 h] at hp
  linarith

end Bridges.KoideR14
```

## `Bridges/KoideTriangle.lean` (64 lines)

```lean
import External.Mass.VortonKoide
import External.Mass.CompactCycleKoide
import WCT.Pinned.R14Koide

/-! # WCT-04 ↔ WCT-07 ↔ Reyes R14: one scalar condition

* WCT-04's 45° cone constraint, WCT-07's equal singlet/doublet norms, and
  R14's `koideFromRoots = 2/3` / `angleCosSquared = 1/2` are the same
  condition on a real triple (with the stated nondegeneracy).
* By `External.Mass.CompactCycleKoide.equal_norms_iff_coherent`, the WCT-07
  determinant condition is that same condition in Fourier coordinates.
* `koide_underdetermines_ratios`: the condition does not fix mass ratios;
  it is a single equation on a 3-dimensional space, so any claimed numerical
  prediction requires additional input (e.g. a phase), which neither external
  source nor R14 supplies in the formalised material.

Classification: mathematical equivalence of the three scalar statements.
No physical mechanism, mass prediction, or adoption follows. -/

namespace Bridges.KoideTriangle

open External.Mass.VortonKoide External.Mass.CompactCycleKoide ReleaseProofs.R14

theorem cone_iff_equal_norms (x y z : ℝ) : coneConstraint x y z ↔ equalNorms x y z := by
  unfold coneConstraint equalNorms
  constructor <;> intro h <;> linarith

theorem cone_iff_r14_ratio (x y z : ℝ) (hs : x+y+z ≠ 0) :
    coneConstraint x y z ↔ koideFromRoots x y z = 2/3 := by
  unfold coneConstraint koideFromRoots
  rw [div_eq_iff (pow_ne_zero 2 hs)]
  constructor <;> intro h <;> linarith

/-- 45° inclination to `(1,1,1)`: `cos² = 1/2` iff the cone constraint. -/
theorem cone_iff_45_degrees (x y z : ℝ) (hn : x^2+y^2+z^2 ≠ 0) :
    coneConstraint x y z ↔ angleCosSquared x y z = 1/2 := by
  unfold coneConstraint angleCosSquared
  have h3 : 3*(x^2+y^2+z^2) ≠ 0 := mul_ne_zero (by norm_num) hn
  rw [div_eq_iff h3]
  constructor <;> intro h <;> linarith

/-- WCT-04 cone ⇔ WCT-07 coherent C3 sector (exact classification). -/
theorem cone_iff_coherent (x y z : ℝ) :
    coneConstraint x y z ↔
      ∃ s u v : ℝ, coherentDet s u v = 0 ∧
        sample0 s u = x ∧ sample1 s u v = y ∧ sample2 s u v = z := by
  rw [cone_iff_equal_norms, equal_norms_iff_coherent]

/-- Underdetermination: two strictly positive cone triples, one with a repeated
entry and one with three distinct entries; the 45° condition alone does not
determine the ratios. -/
theorem koide_underdetermines_ratios :
    coneConstraint 1 1 (4 + 3*Real.sqrt 2) ∧ coneConstraint 1 2 (6 + Real.sqrt 39) ∧
      (0:ℝ) < 4 + 3*Real.sqrt 2 ∧ (0:ℝ) < 6 + Real.sqrt 39 ∧
      (1:ℝ) ≠ 2 ∧ (2:ℝ) ≠ 6 + Real.sqrt 39 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h39 : Real.sqrt 39 ^ 2 = 39 := Real.sq_sqrt (by norm_num)
  have p2 := Real.sqrt_nonneg 2
  have p39 := Real.sqrt_nonneg 39
  refine ⟨?_, ?_, by positivity, by positivity, by norm_num, by linarith⟩
  · unfold coneConstraint; linear_combination (-9/2) * h2
  · unfold coneConstraint; linear_combination (-1/2) * h39

end Bridges.KoideTriangle
```

## `Bridges/LatchRTW.lean` (95 lines)

```lean
import RCA.External.Propagation.AutonomousWorms
import WCT.Pinned.RCAKernel

/-! # RCA-02 ↔ pinned Wavelock RCA latch kernel

Exact language correspondence between the external projected re-entry
monitor (R*W*, `rtwAccept`) and the pinned RCA reference kernel `fold`,
restricted to a two-letter alphabet without policy updates or resets:

* external `write`        ↦ kernel `observe` of a vector at deviation `θ`
* external `exposedRead`  ↦ kernel `execute 0` (pre-action guard)

On this fragment the kernel accepts a trace iff the external monitor does
(`kernel_fragment_iff_rtw`). On the full kernel alphabet the correspondence
is strict: a credential-bound reset lets the kernel accept an execute after a
hazard, which the external monitor can never accept (`kernel_reset_escapes_rtw`).
This is a mathematical correspondence of two automata, not evidence of
adoption or of equivalent empirical behaviour. -/

namespace Bridges.LatchRTW

open RCA.External.Propagation.AutonomousWorms WaveLockProofs.RCA

/-- Encoding of an external carrier trace into kernel records;
`n` is the last used sequence number and `θ` the latch threshold. -/
def encode (θ : ℕ) : ℕ → List CarrierEvent → List Rec
  | _, [] => []
  | n, .exposedRead :: es => .execute 0 :: encode θ n es
  | n, .write :: es => .observe (n+1) [(θ : ℤ)] :: encode θ (n+1) es

/-- Views in the fragment: baseline `[0]`, threshold `θ ≥ 1`, nothing prohibited. -/
def FragmentView (θ n : ℕ) (v : View) : Prop :=
  v.baseline = [0] ∧ v.policy.threshold = θ ∧ v.policy.prohibited = [] ∧ v.lastSeq ≤ n

theorem kernel_fragment_iff_rtw (vf : CredOK) (θ : ℕ) :
    ∀ (es : List CarrierEvent) (n : ℕ) (pre : List Rec) (v : View),
      FragmentView θ n v →
      ((fold vf pre v (encode θ n es)).isSome = true ↔ rtwAccept v.locked es) := by
  intro es
  induction es with
  | nil => intro n pre v _; simp [encode, fold, rtwAccept]
  | cons e es ih =>
    intro n pre v hv
    obtain ⟨hb, ht, hp, hs⟩ := hv
    cases e with
    | exposedRead =>
      cases hl : v.locked with
      | true =>
        simp [encode, fold, admissible, View.authorizes, hl, rtwAccept]
      | false =>
        have hadm : admissible vf pre v (.execute 0) = true := by
          simp [admissible, View.authorizes, hl, hp]
        simp only [encode, fold, hadm, if_true, next, rtwAccept, true_and]
        have := ih n (pre ++ [.execute 0]) v ⟨hb, ht, hp, hs⟩
        rw [hl] at this
        exact this
    | write =>
      have hadm : admissible vf pre v (.observe (n+1) [(θ : ℤ)]) = true := by
        simp [admissible, hb]; omega
      simp only [encode, fold, hadm, if_true, rtwAccept]
      have hv' : FragmentView θ (n+1) (next v (.observe (n+1) [(θ : ℤ)])) := by
        simp [FragmentView, next, hb, ht, hp]
      have := ih (n+1) (pre ++ [.observe (n+1) [(θ : ℤ)]]) _ hv'
      have hlock : (next v (.observe (n+1) [(θ : ℤ)])).locked = true := by
        simp [next, hb, ht, l1]
      rw [hlock] at this
      exact this

/-- Combined with the external language theorem: from an unlocked fragment
view, the kernel accepts an encoded trace iff it has the form `Rⁿ Wᵏ`. -/
theorem kernel_fragment_language (vf : CredOK) (θ n : ℕ) (pre : List Rec) (v : View)
    (hv : FragmentView θ n v) (hl : v.locked = false) (es : List CarrierEvent) :
    (fold vf pre v (encode θ n es)).isSome = true ↔
      ∃ a b, es = List.replicate a .exposedRead ++ List.replicate b .write := by
  rw [kernel_fragment_iff_rtw vf θ es n pre v hv, hl, rtwAccept_false_iff]

/-- Strictness: with a credential that is valid, the full kernel accepts
hazard → below-threshold observation → reset → execute; the projected external
pattern (write, then exposed read) is rejected by the external monitor. -/
theorem kernel_reset_escapes_rtw :
    let v : View := ⟨0, [0], ⟨0, 1, []⟩, 0, 0, false⟩
    let trace : List Rec := [.observe 1 [1], .observe 2 [0], .reset 0, .execute 0]
    (fold (fun _ _ => true) [] v trace).isSome = true ∧
      ¬ rtwAccept false [.write, .exposedRead] := by
  refine ⟨by decide, rtw_rejects_write_read⟩

/-- Without a valid credential the same trace fails closed, so the escape in
`kernel_reset_escapes_rtw` depends exactly on the credential oracle. -/
theorem kernel_reset_needs_credential :
    let v : View := ⟨0, [0], ⟨0, 1, []⟩, 0, 0, false⟩
    let trace : List Rec := [.observe 1 [1], .observe 2 [0], .reset 0, .execute 0]
    (fold (fun _ _ => false) [] v trace).isSome = false := by
  decide

end Bridges.LatchRTW
```

## `Bridges/LockingWinding.lean` (69 lines)

```lean
import External.Topology.GiantVortices
import WCT.Formalized.LoopLocking

/-! # WCT-02 ↔ Reyes loop-locking action (E3–E4)

The minimum of the discrete E3 action in the winding-`n` sector is a
quadratic sector energy of exactly the external reduced form
`a n² - b n` plus a constant, with `a = 4π²/∑(1/w)` and
`b = 4π ∑σ / ∑(1/w)`. Consequently the WCT locking functional selects the
winding nearest to `∑σ / 2π` (total curvature over 2π), and every external
reduced pair `(a > 0, b)` is realised by a one-cell locking model.

Classification: equivalence of the *reduced quadratic selection rules*
under the parameter identification `∑σ = π b / a`. The identification is an
assumption: WCT supplies no derivation of the external rotation parameter
`b`, and neither model here is the nonlinear Gross–Pitaevskii dynamics of the
source. -/

namespace Bridges.LockingWinding

open External.Topology.GiantVortices WCT.Formalized.LoopLocking

theorem locking_sector_is_sectorEnergy {N : ℕ} [NeZero N] (w σ : Fin N → ℝ)
    (hw : ∀ i, 0 < w i) (n : ℤ) :
    (alpha w σ n)^2 * invWeight w =
      sectorEnergy (4*Real.pi^2/invWeight w) (4*Real.pi*(∑ i, σ i)/invWeight w) n +
        (∑ i, σ i)^2/invWeight w := by
  rw [sector_minimum_quadratic w σ hw n]
  unfold sectorEnergy
  ring

/-- The locking functional selects the winding nearest to `∑σ/(2π)`. -/
theorem locking_selects_nearest {N : ℕ} [NeZero N] (w σ : Fin N → ℝ)
    (hw : ∀ i, 0 < w i) (n : ℤ) :
    (∀ m : ℤ, (alpha w σ n)^2 * invWeight w ≤ (alpha w σ m)^2 * invWeight w) ↔
      |(n:ℝ) - (∑ i, σ i)/(2*Real.pi)| ≤ 1/2 := by
  have hW := invWeight_pos w hw
  have ha : 0 < 4*Real.pi^2/invWeight w := by positivity
  have hiff := ground_winding_iff (4*Real.pi^2/invWeight w)
    (4*Real.pi*(∑ i, σ i)/invWeight w) ha n
  have hratio : 4*Real.pi*(∑ i, σ i)/invWeight w / (2*(4*Real.pi^2/invWeight w)) =
      (∑ i, σ i)/(2*Real.pi) := by
    have := Real.pi_pos.ne'
    field_simp
    ring
  rw [hratio] at hiff
  rw [← hiff]
  simp only [locking_sector_is_sectorEnergy w σ hw]
  constructor
  · intro h m; have := h m; linarith
  · intro h m; have := h m; linarith

/-- Surjectivity onto the external reduced family: every `(a > 0, b)` is the
sector energy of a one-cell locking model, up to an additive constant. -/
theorem every_reduced_pair_realised (a b : ℝ) (ha : 0 < a) :
    ∃ (w σ : Fin 1 → ℝ), (∀ i, 0 < w i) ∧ ∃ c : ℝ, ∀ n : ℤ,
      (alpha w σ n)^2 * invWeight w = sectorEnergy a b n + c := by
  have hp := Real.pi_pos
  refine ⟨fun _ => a/(4*Real.pi^2), fun _ => Real.pi*b/a, fun _ => by positivity, ?_⟩
  refine ⟨(Real.pi*b/a)^2 * (a/(4*Real.pi^2)), fun n => ?_⟩
  rw [locking_sector_is_sectorEnergy _ _ (fun _ => by positivity) n]
  simp only [invWeight, Finset.univ_unique, Finset.sum_singleton]
  unfold sectorEnergy
  have ha' := ha.ne'
  have hp' := hp.ne'
  field_simp
  ring

end Bridges.LockingWinding
```

## `Bridges/ObservationRCA.lean` (24 lines)

```lean
import WCT.Pinned.RCAObservation
import RCA.External.Oversight.RewardHacking

namespace Bridges.ObservationRCA
open WaveLockProofs.RCA

/-- A reporting channel with no fidelity constraint cannot support an exact
threshold detector even on singleton observations. This derives a model-level
limit consistent with the external reward-hacking study, not empirical equivalence. -/
def exactReportDetector (θ : ℕ) (d : List ℤ → Bool) : Prop :=
  ∀ truth reported : List ℤ, truth.length = 1 → reported.length = 1 →
    d reported = decide (θ ≤ l1 truth [0])

theorem no_exact_unconstrained_report_detector (θ : ℕ) (hθ : 0 < θ) :
    ¬ ∃ d : List ℤ → Bool, exactReportDetector θ d := by
  rintro ⟨d, hd⟩
  have ha : d [0] = false := by
    simpa [l1, not_le.mpr hθ] using hd [0] [0] (by simp) (by simp)
  have hb : d [0] = true := by
    simpa [l1] using hd [(θ : ℤ)] [0] (by simp) (by simp)
  rw [ha] at hb
  contradiction

end Bridges.ObservationRCA
```

## `Bridges/WindingR25.lean` (15 lines)

```lean
import External.Topology.WindingEngineering
import WCT.Pinned.R25ScaleWinding

namespace Bridges.WindingR25

open External.Topology.WindingEngineering ReleaseProofs.R25

/-- Exact integer-additive correspondence of the reduced slip model and
the R25 closure coordinate; not a theorem about the actual condensate evolution. -/
theorem slip_transport (omega : ℝ) (w d : ℤ) :
    logClosureCoordinate omega (phaseSlip w d) =
      logClosureCoordinate omega w + logClosureCoordinate omega d := by
  exact closure_additive omega w d

end Bridges.WindingR25
```

## `Counterexamples.lean` (3 lines)

```lean
import Counterexamples.AssumptionNecessity
import Counterexamples.AdoptionBatchPremises
import Counterexamples.CorrectedBatchPremises
```

## `Counterexamples/AdoptionBatchPremises.lean` (38 lines)

```lean
import Mathlib
import External.Adoption.CarrierDriftHyperbolic
import External.Adoption.LightBulletAberration
import RCA.External.Adoption.ShadowMemoryClip

/-! Necessity checks for premises flagged as E10 ("unmentioned premise") in the batch-1 and
batch-2 adoption modules. Each premise is consumed by automation (`field_simp`,
`positivity`, `linarith`); these counterexamples show that dropping it makes the
statement false. Premises found unnecessary were removed from the theorems instead
(`second_difference_exact`, `equal_mass_chirp_pow_five`) or weakened (`nss_on_ring`). -/

namespace Counterexamples.AdoptionBatchPremises

/-- `PhaseRigidity.second_difference_exact` needs `eps ≠ 0`. -/
theorem second_difference_needs_eps :
    ¬ (-(((0 + 0 * (0:ℝ) + 1 * 0 ^ 2) + (0 + 0 * (-0) + 1 * (-0) ^ 2) - 2 * 0) / (1 * 0) ^ 2)
      = -2 * 1 / (1:ℝ) ^ 2) := by norm_num

/-- `CarrierDriftHyperbolic.eps_pos_iff` needs `ω ≠ 0`. -/
theorem eps_pos_iff_needs_omega :
    ¬ (0 < External.Adoption.CarrierDriftHyperbolic.eps 1 2 0 0 ↔
        (2:ℝ) ^ 2 - 0 ^ 2 < 0 ^ 2) := by
  unfold External.Adoption.CarrierDriftHyperbolic.eps; norm_num

/-- `LightBulletAberration.aberration_phase_positive` needs `k ≠ 0`. -/
theorem aberration_needs_k : ¬ (0 < (-1:ℝ) * 0 ^ 2 - (-1) * 0 ^ 4) := by norm_num

/-- `BiharmonicBlowupScaling.critical_exponent_equation` needs `N ≠ 0`. -/
theorem critical_exponent_needs_N : ¬ ((0:ℝ) + 0 * ((8 - 2 * 0) / 0) / 2 = 4) := by norm_num

/-- `ShadowMemoryClip.clip_gain_bounded` needs `0 ≤ ε`. -/
theorem clip_gain_needs_eps :
    ¬ (RCA.External.Adoption.ShadowMemoryClip.surrogate 0 1 (-2) ≤ (1 + -2) * 1) := by
  unfold RCA.External.Adoption.ShadowMemoryClip.surrogate
    RCA.External.Adoption.ShadowMemoryClip.clip
  norm_num

end Counterexamples.AdoptionBatchPremises
```

## `Counterexamples/AssumptionNecessity.lean` (29 lines)

```lean
import RCA.External.Oversight.ReportingFramework
import RCA.External.Oversight.RewardHacking
import WCT.Pinned.RCAObservation

namespace Counterexamples.AssumptionNecessity
open RCA.External.Oversight.ReportingFramework

/-- Removing a≤b permits a counterexample even with b≤c. -/
theorem left_order_necessary :
    ∃ a b c : ℕ, b ≤ c ∧ ¬ a ≤ b ∧
      disclosureDelay a c ≠ disclosureDelay a b + disclosureDelay b c :=
  ⟨2, 1, 3, by decide⟩

/-- Removing b≤c permits a counterexample even with a≤b. -/
theorem right_order_necessary :
    ∃ a b c : ℕ, a ≤ b ∧ ¬ b ≤ c ∧
      disclosureDelay a c ≠ disclosureDelay a b + disclosureDelay b c :=
  ⟨0, 2, 1, by decide⟩

/-- Strict sensitivity fails at zero additional jointly missed cases. -/
theorem positive_missing_necessary :
    ¬ ((33/505 : ℝ) < (33+0)/(505+0)) := by norm_num

/-- The pinned observation theorem's positive threshold is essential:
a reported anchored deviation cannot be strictly less than zero. -/
theorem zero_threshold_cannot_hide :
    ¬ (WaveLockProofs.RCA.l1 [0] [0] < 0) := by decide

end Counterexamples.AssumptionNecessity
```

## `Counterexamples/CorrectedBatchPremises.lean` (114 lines)

```lean
import Mathlib
import External.Adoption.CurveCompositionClosure

/-! Necessity checks for the E10 ("unmentioned premise") candidates in the corrected
fifteen-case modules. Each premise listed here is consumed by automation, and each
counterexample shows that dropping it makes the statement false. Premises found unnecessary
were removed instead:
- `two_arc_closure` (`k₁, k₂ ≠ 0`);
- `geometric_potential_hyperbolic` and `geometric_potential_spherical` (`a ≠ 0`, implied by
  the `sinh`/`sin` hypothesis);
- `geometric_potential_flat` (`r ≠ 0`);
- `shell_radius_log_split` (`a > 0`);
- `euclidean_radius_quadratic` (`A, ε ≠ 0`);
- `sin_sq_integral` (`L ≠ 0`);
- `sphere_average_convention_negative` (`R ≠ 0`).

Some premises were weakened instead:
- `arsinh_bounds` (`z > 0` to `z ≥ 0`);
- `shell_radius_log_split` (positivity to nonvanishing);
- `equipartition_iff_cos_sq_half` (`N > 0` to `N ≠ 0`). -/

namespace Counterexamples.CorrectedBatchPremises

open Real

/-- `locked_profile_constraint` needs `Σ 1/w ≠ 0` (empty loop, `T = 1`). -/
theorem locked_profile_needs_invweight :
    ¬ (∑ i : Fin 0, External.Adoption.CurveCompositionClosure.lockedProfile
        (fun _ => 1) (fun _ => 0) 1 i = 1) := by
  simp

/-- `polygon_fails_full_turn` needs `M ≥ 1`. -/
theorem polygon_needs_M : ¬ (∑ j ∈ Finset.range 0, (1 : ℂ) ^ j * 1 ≠ 0) := by
  simp

/-- `metric_radius_derivs` needs `a ≠ 0`. -/
theorem metric_radius_needs_a (r : ℝ) :
    ¬ HasDerivAt (fun x : ℝ => 0 * sinh (x / 0)) (cosh (r / 0)) r := by
  intro h
  have h0 : HasDerivAt (fun x : ℝ => 0 * sinh (x / 0)) 0 r := by
    simpa using hasDerivAt_const r (0 : ℝ)
  have := h.unique h0
  simp at this

/-- `shell_radius_log_split` needs `c_Q ≠ 0`. -/
theorem shell_needs_cQ :
    ¬ ((1 : ℝ) * log (0 / (π * 1 * 1 * (1 / 2) ^ 2))
        = 2 * 1 * log (1 / (1 / 2)) + 1 * log (0 / (π * 1 * 1))) := by
  intro h
  rw [zero_div, zero_div, log_zero] at h
  have : 0 < log (1 / (1 / 2 : ℝ)) := log_pos (by norm_num)
  linarith

/-- `shell_radius_log_split` needs `A ≠ 0`. -/
theorem shell_needs_A :
    ¬ ((1 : ℝ) * log (1 / (π * 1 * 0 * (1 / 2) ^ 2))
        = 2 * 1 * log (1 / (1 / 2)) + 1 * log (1 / (π * 1 * 0))) := by
  intro h
  have e1 : (1 : ℝ) / (π * 1 * 0 * (1 / 2) ^ 2) = 0 := by simp
  have e2 : (1 : ℝ) / (π * 1 * 0) = 0 := by simp
  rw [e1, e2, log_zero] at h
  have : 0 < log (1 / (1 / 2 : ℝ)) := log_pos (by norm_num)
  linarith

/-- `shell_radius_log_split` needs `ε ≠ 0`. -/
theorem shell_needs_eps :
    ¬ ((1 : ℝ) * log (1 / (π * 1 * 1 * 0 ^ 2))
        = 2 * 1 * log (1 / 0) + 1 * log (1 / (π * 1 * 1))) := by
  intro h
  have e1 : (1 : ℝ) / (π * 1 * 1 * 0 ^ 2) = 0 := by simp
  have e2 : (1 : ℝ) / 0 = 0 := by simp
  rw [e1, e2, log_zero] at h
  have hp : (1 : ℝ) < π := by linarith [pi_gt_three]
  have : log (1 / (π * 1 * 1)) < 0 :=
    log_neg (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
  linarith

/-- `arsinh_bounds` needs `z ≥ 0` (`z = −1`: `log(−2) = log 2 > 0 > arsinh(−1)`). -/
theorem arsinh_needs_nonneg : ¬ (log (2 * (-1 : ℝ)) ≤ arsinh (-1)) := by
  intro h
  have e : log (2 * (-1 : ℝ)) = log 2 := by
    rw [show (2 : ℝ) * (-1) = -2 by norm_num, log_neg_eq_log]
  have h1 : arsinh (-1 : ℝ) < arsinh 0 := arsinh_lt_arsinh.mpr (by norm_num)
  rw [arsinh_zero] at h1
  have h2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  linarith

/-- `field_curvature_of_eigenmode` needs `u ≠ 0`. -/
theorem field_curvature_needs_u :
    ¬ (∀ u'' u U E : ℝ, u'' = (U - E) * u → -u'' / u = E - U) := by
  intro h
  have := h 0 0 0 1 (by ring)
  norm_num at this

/-- `equipartition_iff_cos_sq_half` needs `N ≠ 0`. -/
theorem equipartition_needs_N :
    ¬ ((0 : ℝ) ^ 2 / 3 = 0 - 0 ^ 2 / 3 ↔ (0 : ℝ) ^ 2 / (3 * 0) = 1 / 2) := by
  norm_num

/-- `positive_stiffness_no_band` needs `σ₄ ≥ 0`. -/
theorem stiffness_needs_s4 : ¬ ((0 : ℝ) < 1 * 2 ^ 2 + (-1) * 2 ^ 4) := by norm_num

/-- `positive_stiffness_no_band` needs `k ≠ 0`. -/
theorem stiffness_needs_k : ¬ ((0 : ℝ) < 1 * 0 ^ 2 + 0 * 0 ^ 4) := by norm_num

/-- `cylinder_propagator_prefactor` needs `R ≠ 0`. -/
theorem propagator_needs_R : ¬ ((1 : ℝ) / (2 * (1 / 0) * (2 * π * 0)) = 1 / (4 * π)) := by
  intro h
  have e : (1 : ℝ) / (2 * (1 / 0) * (2 * π * 0)) = 0 := by simp
  rw [e] at h
  have : (0 : ℝ) < 1 / (4 * π) := by positivity
  linarith

end Counterexamples.CorrectedBatchPremises
```

## `External.lean` (38 lines)

```lean
import External.Authentication.RawCurveFingerprints
import External.Authentication.RawCurveFingerprintsSource
import External.Topology.GiantVortices
import External.Topology.GiantVorticesSource
import External.Photonics.TimeCavity
import External.Mass.VortonKoide
import External.Solitons.GaugeQuasiparticles
import External.Solitons.D4NLSE
import External.Topology.WindingEngineering
import External.Topology.WindingEngineeringSource
import External.Mass.CompactCycleKoide
import External.Mass.CompactCycleKoideSource
import External.Curvature.QuantumWires
import External.Curvature.QuantumWiresSource
import External.Photonics.NonlinearTimeCrystals
import External.Photonics.NonlinearTimeCrystalsSource
import External.Photonics.KGapSolitons
import External.Photonics.KGapSolitonsSource
import External.Adoption.DissipativeBondSelection
import External.Adoption.PhaseRigidity
import External.Adoption.ParametricLimitCycle
import External.Adoption.CarrierDriftHyperbolic
import External.Adoption.RingSolitonNegativeMass
import External.Adoption.SpacetimeEvents
import External.Adoption.CurvedMagnonProfile
import External.Adoption.MergerCoagulation
import External.Adoption.ChirpMass
import External.Adoption.LightBulletAberration
import External.Adoption.GrossPitaevskiiBranch
import External.Adoption.BiharmonicBlowupScaling
import External.Adoption.SurfaceNematicMass
import External.Adoption.HyperbolicAngularLocalization
import External.Adoption.QuarticLugiatoLefever
import External.Adoption.TorsionGaugeWaveguide
import External.Adoption.StripeSolitonBending
import External.Adoption.RingSuperfluidKinetic
import External.Adoption.KoideEquipartition
import External.Adoption.CurveCompositionClosure
```

## `External/Adoption/BiharmonicBlowupScaling.lean` (56 lines)

```lean
import Mathlib

/-! # (inventory label: DIRECT ADOPTION) N. U. C. Nguyen, V. D. Dinh,
"Nonradial Finite-Time Blow-up for the Mass-Critical Inhomogeneous Biharmonic NLS",
arXiv 2610.24244 v1 (16 Oct 2026)

Identity (reconciled 2026-12-15): permanent identifier `10.48550/arXiv.2610.24244`;
inventory internal id 261; displayed physics ledger rank 247. The mathematics below is valid
for this paper; no adoption conclusion is drawn in this module.

Source equations (full v1 text read): (1.1)
`i∂ₜu = Δ²u − |x|^{−b}|u|^{(8−2b)/N}u`, `0 < b < min{4, N/2}`; scaling
`u_λ(t,x) = λ^{N/2}u(λ⁴t, λx)`; mass `M = ‖u‖²`; energy
`E = ½‖Δu‖² − N/(2N+8−2b)∫|x|^{−b}|u|^{(2N+8−2b)/N}`.

Results:
* `critical_exponent_equation`: with `p = (8 − 2b)/N`, the nonlinearity scales like `Δ²`
  under `u_λ` (`b + Np/2 = 4`), so `u_λ` solves (1.1) whenever `u` does.
* `critical_exponent_energy`: the potential energy scales like `‖Δu‖²`
  (`N(p+2)/2 + b − N = 4`), and `energy_power_matches`: `(2N+8−2b)/N = p + 2`.
* `mass_invariant`: `(λ^{N/2})² λ^{−N} = 1`: the scaling preserves the mass
  (mass-critical).
* `linear_flow_unitary`: the linear biharmonic flow `e^{−i|k|⁴t}` preserves each mode,
  unlike the real PFF band growth (see `LightBulletAberration.pff_band_mode_grows`).
* Prior art: Karpman (1996), Karpman–Shagalov (2000), Boulenger–Lenzmann (2017),
  Cho–Ozawa–Wang; all cited by the paper. The shared object with WCT is `Δ²` only, with an
  imaginary coefficient and a single focusing nonlinearity.
-/

namespace External.Adoption.BiharmonicBlowupScaling

open Real

theorem critical_exponent_equation (N b p : ℝ) (hN : N ≠ 0) (hp : p = (8 - 2 * b) / N) :
    b + N * p / 2 = 4 := by
  subst hp; field_simp; ring

theorem critical_exponent_energy (N b p : ℝ) (hN : N ≠ 0) (hp : p = (8 - 2 * b) / N) :
    N * (p + 2) / 2 + b - N = 4 := by
  subst hp; field_simp; ring

theorem energy_power_matches (N b p : ℝ) (hN : N ≠ 0) (hp : p = (8 - 2 * b) / N) :
    (2 * N + 8 - 2 * b) / N = p + 2 := by
  subst hp; field_simp; ring

theorem mass_invariant (N l : ℝ) (hl : 0 < l) : (l ^ (N / 2)) ^ (2 : ℕ) * l ^ (-N) = 1 := by
  rw [← rpow_natCast, ← rpow_mul hl.le, ← rpow_add hl,
    show N / 2 * ((2 : ℕ) : ℝ) + -N = 0 by push_cast; ring, rpow_zero]

theorem linear_flow_unitary (k t : ℝ) :
    ‖Complex.exp (-Complex.I * ((k ^ 4 : ℝ) : ℂ) * t)‖ = 1 := by
  have : -Complex.I * ((k ^ 4 : ℝ) : ℂ) * t = ((-(k ^ 4) * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

end External.Adoption.BiharmonicBlowupScaling
```

## `External/Adoption/CarrierDriftHyperbolic.lean` (71 lines)

```lean
import Mathlib

/-! # E. E. Narimanov, D. Shapiro, "Carrier drift modulation and hyperbolic
time crystals", npj Metamaterials (2026), doi 10.1038/s44455-026-00043-8;
arXiv 2601.00547 v1 (2 Jan 2026)

Identity (reconciled 2026-12-15): permanent identifier `10.1038/s44455-026-00043-8`;
inventory internal id 16; displayed physics ledger rank 15. The fifth pass filed this paper
as requested case #16; that was an identity error (requested #16 is a different paper; see
`Papers/IdentityReconciliation.md`). The mathematics below is valid for this paper; no
adoption conclusion is drawn in this module.

Source equations (full v1 text read): eq. (45)
`ε_{∥,⊥} = ε_∞ (1 − (ω_p² − Ω²_{∥,⊥}) / ω²)`; eq. (46) hyperbolic band
`√(ω_p² − Ω∥²) < ω < √(ω_p² − Ω⊥²)`; eqs. (83), (84), (97): `Ω∥²/Ω⊥² = 3` in the drift limit.

Results:
* `eps_pos_iff`: for `ε_∞ > 0`, `ω ≠ 0`, eq. (45) is positive iff `ω² > ω_p² − Ω²`.
* `hyperbolic_iff`: `ε∥ > 0 > ε⊥` iff `ω_p² − Ω∥² < ω² < ω_p² − Ω⊥²`, i.e. eq. (46) (squared).
* `band_nonempty_iff`: the band is nonempty iff `Ω⊥² < Ω∥²`; with the drift ratio 3
  (`band_nonempty_ratio_three`) it is nonempty whenever `Ω⊥ ≠ 0`.
* No WCT functional enters; the mechanism is anisotropic Drude response under
  nonparabolic carrier drift.
-/

namespace External.Adoption.CarrierDriftHyperbolic

/-- Eq. (45). -/
noncomputable def eps (epsInf ωp Ω ω : ℝ) : ℝ := epsInf * (1 - (ωp ^ 2 - Ω ^ 2) / ω ^ 2)

theorem eps_pos_iff (epsInf ωp Ω ω : ℝ) (he : 0 < epsInf) (hω : ω ≠ 0) :
    0 < eps epsInf ωp Ω ω ↔ ωp ^ 2 - Ω ^ 2 < ω ^ 2 := by
  have hw : 0 < ω ^ 2 := by positivity
  unfold eps
  rw [mul_pos_iff_of_pos_left he, sub_pos, div_lt_one hw]

theorem eps_neg_iff (epsInf ωp Ω ω : ℝ) (he : 0 < epsInf) (hω : ω ≠ 0) :
    eps epsInf ωp Ω ω < 0 ↔ ω ^ 2 < ωp ^ 2 - Ω ^ 2 := by
  have hw : 0 < ω ^ 2 := by positivity
  unfold eps
  constructor
  · intro h
    have h1 : 1 - (ωp ^ 2 - Ω ^ 2) / ω ^ 2 < 0 := by
      by_contra hc; push_neg at hc; nlinarith [mul_nonneg he.le hc]
    rw [sub_neg, one_lt_div hw] at h1; exact h1
  · intro h
    have h1 : 1 - (ωp ^ 2 - Ω ^ 2) / ω ^ 2 < 0 := by
      rw [sub_neg, one_lt_div hw]; exact h
    exact mul_neg_of_pos_of_neg he h1

/-- Eq. (46), squared form: hyperbolic response `ε∥ > 0 > ε⊥`. -/
theorem hyperbolic_iff (epsInf ωp Ωpar Ωperp ω : ℝ) (he : 0 < epsInf) (hω : ω ≠ 0) :
    (0 < eps epsInf ωp Ωpar ω ∧ eps epsInf ωp Ωperp ω < 0) ↔
      (ωp ^ 2 - Ωpar ^ 2 < ω ^ 2 ∧ ω ^ 2 < ωp ^ 2 - Ωperp ^ 2) := by
  rw [eps_pos_iff _ _ _ _ he hω, eps_neg_iff _ _ _ _ he hω]

theorem band_nonempty_iff (ωp Ωpar Ωperp : ℝ) :
    (∃ w : ℝ, ωp ^ 2 - Ωpar ^ 2 < w ∧ w < ωp ^ 2 - Ωperp ^ 2) ↔ Ωperp ^ 2 < Ωpar ^ 2 := by
  constructor
  · rintro ⟨w, h1, h2⟩; linarith
  · intro h
    exact ⟨ωp ^ 2 - (Ωpar ^ 2 + Ωperp ^ 2) / 2, by linarith, by linarith⟩

theorem band_nonempty_ratio_three (ωp Ωpar Ωperp : ℝ) (hr : Ωpar ^ 2 = 3 * Ωperp ^ 2)
    (h0 : Ωperp ≠ 0) :
    ∃ w : ℝ, ωp ^ 2 - Ωpar ^ 2 < w ∧ w < ωp ^ 2 - Ωperp ^ 2 := by
  rw [band_nonempty_iff]
  have : 0 < Ωperp ^ 2 := by positivity
  linarith

end External.Adoption.CarrierDriftHyperbolic
```

## `External/Adoption/ChirpMass.lean` (74 lines)

```lean
import Mathlib

/-! # R. Willcox, F. R. N. Schneider, E. Laplace, Ph. Podsiadlowski, K. Maltsev,
I. Mandel et al., "New gravitational-wave data support a bimodal black-hole mass
distribution", arXiv 2508.20787 v1 (28 Aug 2025)

Identity (reconciled 2026-12-15): permanent identifier `10.48550/arXiv.2508.20787`;
inventory internal id 37; not shown in the ledger (label ALTERNATIVE EXPLANATION). The fifth
pass filed this paper as requested case #37; that was an identity error (requested #37 is a
different paper; see `Papers/IdentityReconciliation.md`). The mathematics below is valid for
this paper; no adoption conclusion is drawn in this module.

Source equation (full v1 text read): chirp mass `𝓜 = M₁^{3/5} M₂^{3/5} (M₁ + M₂)^{−1/5}`;
empirical result: a peak near `10 M⊙` compared with COMPAS population synthesis.

Results:
* `chirp_pow_five`: `𝓜⁵ = (M₁M₂)³/(M₁ + M₂)` (Peters–Mathews / Cutler–Flanagan definition,
  pre-WCT).
* `equal_mass_chirp_pow_five`: `𝓜(m, m)⁵ = m⁵/2`; `ten_solar_equal_mass`: the equal-mass
  `10 M⊙` binary has `8.70 < 𝓜 < 8.71`.
* `mixed_between`: for `0 < a < b`, `𝓜(a,a) < 𝓜(a,b) < 𝓜(b,b)` (fifth powers).
* The paper predates WCT-SPEC-001 (16 Sep 2025) and the Reyes GWTC log-periodicity paper;
  the result is empirical and its only formula is the standard chirp mass.
-/

namespace External.Adoption.ChirpMass

open Real

noncomputable def chirp (a b : ℝ) : ℝ := (a * b) ^ ((3 : ℝ) / 5) * (a + b) ^ (-(1 : ℝ) / 5)

theorem chirp_pow_five (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    chirp a b ^ 5 = (a * b) ^ 3 / (a + b) := by
  unfold chirp
  have hp : 0 ≤ a * b := by positivity
  have hs : 0 ≤ a + b := by positivity
  have h1 : ((a * b) ^ ((3 : ℝ) / 5)) ^ 5 = (a * b) ^ 3 := by
    rw [← rpow_natCast, ← rpow_mul hp,
      show (3 : ℝ) / 5 * ((5 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have h2 : ((a + b) ^ (-(1 : ℝ) / 5)) ^ 5 = (a + b)⁻¹ := by
    rw [← rpow_natCast, ← rpow_mul hs,
      show -(1 : ℝ) / 5 * ((5 : ℕ) : ℝ) = -1 by norm_num, rpow_neg_one]
  rw [mul_pow ((a * b) ^ ((3 : ℝ) / 5)) ((a + b) ^ (-(1 : ℝ) / 5)) 5, h1, h2, div_eq_mul_inv]

noncomputable def chirp5 (a b : ℝ) : ℝ := (a * b) ^ 3 / (a + b)

theorem equal_mass_chirp_pow_five (m : ℝ) : chirp5 m m = m ^ 5 / 2 := by
  unfold chirp5
  by_cases hm : m = 0
  · subst hm; simp
  · have : m + m ≠ 0 := by
      intro h; apply hm; linarith
    first | (field_simp; done) | (field_simp; ring)

theorem ten_solar_equal_mass :
    (8.70 : ℝ) ^ 5 < chirp5 10 10 ∧ chirp5 10 10 < (8.71 : ℝ) ^ 5 := by
  unfold chirp5; norm_num

theorem mixed_between (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    chirp5 a a < chirp5 a b ∧ chirp5 a b < chirp5 b b := by
  have hb : 0 < b := ha.trans hab
  have hd : 0 < b - a := sub_pos.2 hab
  unfold chirp5
  constructor
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : 0 < a ^ 4 * (b - a) * (2 * b ^ 2 + 2 * a * b + a ^ 2) :=
      mul_pos (mul_pos (pow_pos ha 4) hd) (by positivity)
    nlinarith [this]
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : 0 < b ^ 4 * (b - a) * (b ^ 2 + 2 * a * b + 2 * a ^ 2) :=
      mul_pos (mul_pos (pow_pos hb 4) hd) (by positivity)
    nlinarith [this]

end External.Adoption.ChirpMass
```

## `External/Adoption/CurveCompositionClosure.lean` (115 lines)

```lean
import Mathlib

/-! # H. Wang, R. Adhikari, M. E. Cates, "Coupling between Phase Separation and Geometry on a
Closed Elastic Curve: Free Energy Minimization and Dynamics", arXiv 2602.22977 v1
(26 Feb 2026), v2 (18 Jun 2026); J. Chem. Phys. 164, 234902, doi 10.1063/5.0331589

Identity: permanent identifier `10.1063/5.0331589` (preprint `10.48550/arXiv.2602.22977`;
matched by title, authors and Crossref); inventory internal id 41; displayed physics ledger
rank 37 (requested case #37 of the original fifteen; anchor confirmed by the user). Inventory
related claim: WCT-CORE-001. No adoption conclusion is drawn in this module.

Source equations (v1 and v2 read in full): eq. (7) turning number `∮κ ds = 2πm`; eq. (29)
energy `½∫(κ − κ₀c)² h dσ + …`; eq. (35) Lagrangian with multiplier `λ` for the turning
constraint; eq. (36) `κ*(s) = κ̄ + κ₀(c(s) − c̄)`, `λ = κ̄ − κ₀c̄`, `κ̄ = 2πm/L`;
eq. (38) `E_sharp = (L/2)λ² + γN`; App. C, Prop. C.3 (two arcs: closure ⇔
`(1/κ₁ − 1/κ₂)(e^{iΔθ₁} − 1) = 0`) and Prop. C.4 (equal split, `N = 2M ≥ 4`: displacement
vectors form a regular `M`-gon, step `2πm/M`, hence sum to zero).

Results:
* `locked_profile_constraint`, `locked_profile_minimizes` (generic, discretized): the minimizer
  of `Σ wᵢ(xᵢ − pᵢ)²` subject to `Σ xᵢ = T` is `xᵢ = pᵢ + α/wᵢ`,
  `α = (T − Σpᵢ)/Σ(1/wᵢ)`. With `w ≡ 1`, `p = κ₀c`, `T = 2πm` this is eq. (36). With `w` the
  WCT weight, `p = σ`, `T = 2πn` it is WCT MASS-002 eqs. (3.2)–(3.3)
  (`∂_sφ = σ + α/w`, `α = (2πn − ∮σ)/∮ds/w`). Both are the same quadratic program with one
  linear constraint, a Lagrange-multiplier computation that predates both papers.
* `sharp_energy`: with `κ − κ₀c ≡ λ` the bending energy is `(L/2)λ²` (eq. (38)).
* `two_arc_closure`: the algebra of Prop. C.3 is correct.
* `polygon_closes`: Prop. C.4 holds when the step `z = e^{2πim/M} ≠ 1`.
* `polygon_fails_full_turn` (gap in Prop. C.4): when `M ∣ m` (e.g. `m = M = 2`, `N = 4`), the
  step is `e^{2πi} = 1`. The `M` displacement vectors are then equal and sum to `M v ≠ 0`, so the
  construction does not close. The proposition needs `M ∤ m`. It holds for the simple loops
  (`m = 1`) used in the paper's simulations.

Comparison with WCT CORE-001 / MASS-002: the shared structure is the multiplier formula above
together with the integer winding constraint. For a planar curve, `∮κ ds = 2πm` is Hopf's
Umlaufsatz (1935). The external paper's distinctive content (Cahn–Hilliard coupling, closure
frustration, multi-domain metastability) has no WCT counterpart in the dated corpus.
-/

namespace External.Adoption.CurveCompositionClosure

open BigOperators Finset

/-- The multiplier `α = (T − Σp)/Σ(1/w)`. -/
noncomputable def lockShift {n : ℕ} (w p : Fin n → ℝ) (T : ℝ) : ℝ :=
  (T - ∑ i, p i) / ∑ i, 1 / w i

/-- The locked profile `xᵢ = pᵢ + α/wᵢ`. -/
noncomputable def lockedProfile {n : ℕ} (w p : Fin n → ℝ) (T : ℝ) (i : Fin n) : ℝ :=
  p i + lockShift w p T / w i

theorem locked_profile_constraint {n : ℕ} (w p : Fin n → ℝ) (T : ℝ)
    (hS : ∑ i, 1 / w i ≠ 0) : ∑ i, lockedProfile w p T i = T := by
  unfold lockedProfile
  have h : ∑ i, (p i + lockShift w p T / w i)
      = ∑ i, p i + lockShift w p T * ∑ i, 1 / w i := by
    rw [sum_add_distrib, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  rw [h]
  unfold lockShift
  field_simp

theorem locked_profile_minimizes {n : ℕ} (w p : Fin n → ℝ) (T : ℝ)
    (hw : ∀ i, 0 < w i) (hS : ∑ i, 1 / w i ≠ 0) (y : Fin n → ℝ) (hy : ∑ i, y i = T) :
    ∑ i, w i * (lockedProfile w p T i - p i) ^ 2 ≤ ∑ i, w i * (y i - p i) ^ 2 := by
  set x := lockedProfile w p T with hx
  set α := lockShift w p T with hα
  have hpt : ∀ i, w i * (y i - p i) ^ 2
      = w i * (x i - p i) ^ 2 + w i * (y i - x i) ^ 2 + 2 * α * (y i - x i) := by
    intro i
    have hwi : w i ≠ 0 := (hw i).ne'
    simp only [hx, lockedProfile]
    field_simp
    ring
  have hsum : ∑ i, w i * (y i - p i) ^ 2
      = ∑ i, w i * (x i - p i) ^ 2 + ∑ i, w i * (y i - x i) ^ 2
        + 2 * α * (∑ i, y i - ∑ i, x i) := by
    rw [sum_congr rfl (fun i _ => hpt i), sum_add_distrib, sum_add_distrib, ← mul_sum,
      sum_sub_distrib]
  have hxT : ∑ i, x i = T := locked_profile_constraint w p T hS
  have hnn : 0 ≤ ∑ i, w i * (y i - x i) ^ 2 :=
    sum_nonneg (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
  rw [hsum, hy, hxT, sub_self, mul_zero, add_zero]
  linarith

/-- Eq. (38): if `κ − κ₀c ≡ λ` on a loop of length `L`, the bending energy is `(L/2)λ²`. -/
theorem sharp_energy (L lam : ℝ) : (1 / 2) * (lam ^ 2 * L) = L / 2 * lam ^ 2 := by ring

/-- Prop. C.3: with `e^{2πim} = 1`, two-arc closure is `(1/κ₁ − 1/κ₂)(e^{iΔθ₁} − 1) = 0`. -/
theorem two_arc_closure (k1 k2 : ℂ) (z : ℂ) :
    (z - 1) / (Complex.I * k1) + (1 - z) / (Complex.I * k2)
      = (1 / k1 - 1 / k2) * (z - 1) / Complex.I := by
  ring

/-- Prop. C.4 with step `z ≠ 1`, `z^M = 1`: the regular `M`-gon of displacements closes. -/
theorem polygon_closes (z v : ℂ) (M : ℕ) (hz : z ≠ 1) (hM : z ^ M = 1) :
    ∑ j ∈ range M, z ^ j * v = 0 := by
  rw [← sum_mul, geom_sum_eq hz M, hM, sub_self, zero_div, zero_mul]

/-- Gap in Prop. C.4: for `m = M` the step is `e^{2πi} = 1` and the `M ≥ 1` equal
displacements `v ≠ 0` do not close. -/
theorem polygon_fails_full_turn (v : ℂ) (M : ℕ) (hM : 1 ≤ M) (hv : v ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I * ((M : ℂ) / M)) = 1 ∧
    ∑ j ∈ range M, (1 : ℂ) ^ j * v ≠ 0 := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  constructor
  · rw [div_self hM0, mul_one]
    exact Complex.exp_two_pi_mul_I
  · simp only [one_pow, one_mul, sum_const, card_range, nsmul_eq_mul]
    exact mul_ne_zero hM0 hv

end External.Adoption.CurveCompositionClosure
```

## `External/Adoption/CurvedMagnonProfile.lean` (75 lines)

```lean
import Mathlib

/-! # H. Zhao, Q. Zheng, P. Yan, "Curvature-Induced Magnon Frequency Combs",
Phys. Rev. Lett. (2026), doi 10.1103/v6pf-rgv8; arXiv 2512.14283 (v1 16 Dec, v2 17 Dec 2025)

Identity (reconciled 2026-12-15): permanent identifier `10.1103/v6pf-rgv8`; inventory
internal id 23; displayed physics ledger rank 22. The fifth pass filed this paper as
requested case #23; that was an identity error (requested #23 is a different paper; see
`Papers/IdentityReconciliation.md`). The mathematics below is valid for this paper; no
adoption conclusion is drawn in this module.

Source equations (full v1/v2 text read): eq. (3) membrane profile
`z(r) = 2R` (`r ≤ r₁`), `R(1 + cos(π(r − r₁)/r₂))` (`r₁ < r ≤ r₁ + r₂`), `0` (`r > r₁ + r₂`),
described as a "smooth transition", with curvatures `κ₁ = z_{r′}`, `κ₂ = z_r` built from
derivatives of `z`; later the text cites an "abrupt curvature gradient `κ = π²R/r₂²`".

Results (on the cosine piece `zc r = R(1 + cos(c(r − r₁)))`, `c = π/r₂`):
* `zc_left`, `zc_right`: it matches the plateau `2R` and the exterior `0` (continuity).
* `zc_deriv`: `zc' = −Rc sin(c(r − r₁))`, which vanishes at both junctions (`C¹`).
* `zc_second_deriv`: `zc'' = −Rc² cos(c(r − r₁))`, equal to `−Rc²` at `r₁` and `+Rc²` at
  `r₁ + r₂`, whereas the plateau and exterior have `z'' = 0`. For `R ≠ 0` the profile is
  `C¹` but not `C²` (`second_derivative_jump`): the jump `±π²R/r₂²` is exactly the paper's
  "abrupt curvature gradient". Curvature-derived potentials therefore contain jump
  discontinuities, consistent with the paper's own later remark but not with "smooth".
* Prior art: curvilinear magnetism (Gaididei, Kravchuk, Sheka, PRL 112, 257203 (2014));
  geometric potentials (da Costa, PRA 23, 1982 (1981)). No WCT functional is used.
-/

namespace External.Adoption.CurvedMagnonProfile

open Real

noncomputable def zc (R c r1 r : ℝ) : ℝ := R * (1 + cos (c * (r - r1)))

theorem zc_left (R c r1 : ℝ) : zc R c r1 r1 = 2 * R := by
  unfold zc; rw [sub_self, mul_zero, cos_zero]; ring

theorem zc_right (R r1 r2 : ℝ) (h : r2 ≠ 0) : zc R (π / r2) r1 (r1 + r2) = 0 := by
  unfold zc
  have : π / r2 * (r1 + r2 - r1) = π := by rw [add_sub_cancel_left, div_mul_cancel₀ _ h]
  rw [this, cos_pi]; ring

theorem hasDerivAt_zc (R c r1 r : ℝ) :
    HasDerivAt (zc R c r1) (-(R * c) * sin (c * (r - r1))) r := by
  have h := (((hasDerivAt_id r).sub_const r1).const_mul c).cos.const_add 1 |>.const_mul R
  convert h using 1 <;> first | rfl | (simp only [id, mul_one]; ring)

theorem zc_deriv (R c r1 : ℝ) :
    deriv (zc R c r1) = fun r => -(R * c) * sin (c * (r - r1)) :=
  funext fun r => (hasDerivAt_zc R c r1 r).deriv

theorem zc_second_deriv (R c r1 r : ℝ) :
    deriv (deriv (zc R c r1)) r = -(R * c ^ 2) * cos (c * (r - r1)) := by
  rw [zc_deriv]
  have h := ((((hasDerivAt_id r).sub_const r1).const_mul c).sin).const_mul (-(R * c))
  convert h.deriv using 1 <;> first | rfl | (simp only [id, mul_one]; ring)

theorem first_derivative_matches (R r1 r2 : ℝ) (h : r2 ≠ 0) :
    deriv (zc R (π / r2) r1) r1 = 0 ∧ deriv (zc R (π / r2) r1) (r1 + r2) = 0 := by
  rw [zc_deriv]
  have : π / r2 * (r1 + r2 - r1) = π := by rw [add_sub_cancel_left, div_mul_cancel₀ _ h]
  refine ⟨by simp, ?_⟩
  simp only [this, sin_pi, mul_zero]

theorem second_derivative_jump (R r1 r2 : ℝ) (h : r2 ≠ 0) (hR : R ≠ 0) :
    deriv (deriv (zc R (π / r2) r1)) r1 = -(R * (π / r2) ^ 2) ∧
    deriv (deriv (zc R (π / r2) r1)) (r1 + r2) = R * (π / r2) ^ 2 ∧
    R * (π / r2) ^ 2 ≠ 0 := by
  have hpi : π / r2 * (r1 + r2 - r1) = π := by rw [add_sub_cancel_left, div_mul_cancel₀ _ h]
  refine ⟨?_, ?_, ?_⟩
  · rw [zc_second_deriv]; simp
  · rw [zc_second_deriv, hpi, cos_pi]; ring
  · exact mul_ne_zero hR (pow_ne_zero 2 (div_ne_zero pi_ne_zero h))

end External.Adoption.CurvedMagnonProfile
```

## `External/Adoption/DissipativeBondSelection.lean` (131 lines)

```lean
import Mathlib

/-! # Tao, Wang, Li, Hou, Jiang, Pan, "Dissipation-tunable extended and
localized steady states in a non-disordered lattice", arXiv 2608.19694 v1 (20 Aug 2026)

Identity (reconciled 2026-12-15): permanent identifier `10.48550/arXiv.2608.19694`;
inventory internal id 49; displayed physics ledger rank 43. The fifth pass filed this paper
as requested case #49; that was an identity error (requested #49 is a different paper; see
`Papers/IdentityReconciliation.md`). The mathematics below is valid for this paper; no
adoption conclusion is drawn in this module.

Source equations (full v1 text read):
* eq. (2) hopping `t_j = t` (`j ≠ κN`), `t_{κN} = ((κ+1)/κ)^β t`; eq. (3)
  `E ψ_j = t_j ψ_{j+1} + t_{j−1} ψ_{j−1}`; surface BIC `ψ_j = A_j sin(j k_σ)`,
  `k_σ = πσ/N`, `A_j = 𝒩 κ^{−β}` on block `κ`, with `E_σ = −2t cos k_σ`;
* eq. (8) jump operator `O_j = (c†_j + e^{iα} c†_{j+l})(c_j − e^{iα} c_{j+l})`.

Results:
* `bic_block_matching`: the block amplitudes `κ^{−β}` satisfy eq. (3) at every modulated
  site. The BIC construction is correct.
* `bulk_eigenvalue` and `printed_energy_sign_counterexample`: `sin(jk)` has eigenvalue
  `+2t cos k` for eq. (3); the printed `E_σ = −2t cos k_σ` pairs the amplitude with the wrong
  sign. The energy *set* is unaffected (`k ↦ π − k`).
* `alpha0_antisymmetric_not_annihilated`, `alpha0_symmetric_annihilated`: the source states
  that for `α = 0` "the annihilation factor `(c_j − c_{j+l})` vanishes on the antisymmetric
  mode". It vanishes on the symmetric mode, which is why the symmetric mode is dark.
* `target_dark_iff`: the creation profile `(1, e^{iα})` is dark iff `α ∈ πℤ`. For other
  `α` the single-bond dark state is `(e^{iα}, 1)` (`dark_state`), with relative phase `−α`.
  So "the phase α selects the target coherence pattern" holds only for `α ∈ {0, π}`,
  the values the paper computes.
-/

namespace External.Adoption.DissipativeBondSelection

open Complex

/-- Annihilation factor `c_j − e^{iα} c_{j+l}` on a single-particle pair `(ψ_j, ψ_{j+l})`. -/
noncomputable def ann (α : ℝ) (ψ : ℂ × ℂ) : ℂ := ψ.1 - exp (α * I) * ψ.2

/-- Creation profile `c†_j + e^{iα} c†_{j+l}`. -/
noncomputable def target (α : ℝ) : ℂ × ℂ := (1, exp (α * I))

/-- Single-particle action of the jump operator (8). -/
noncomputable def jump (α : ℝ) (ψ : ℂ × ℂ) : ℂ × ℂ := (ann α ψ * 1, ann α ψ * exp (α * I))

theorem jump_eq_zero_iff (α : ℝ) (ψ : ℂ × ℂ) : jump α ψ = 0 ↔ ann α ψ = 0 := by
  constructor
  · intro h
    have := congrArg Prod.fst h
    simpa [jump] using this
  · intro h
    simp [jump, h]

theorem alpha0_antisymmetric_not_annihilated : ann 0 (1, -1) = 2 := by
  norm_num [ann]

theorem alpha0_symmetric_annihilated : ann 0 (1, 1) = 0 := by
  simp [ann]

theorem dark_state (α : ℝ) : ann α (exp (α * I), 1) = 0 := by
  simp [ann]

theorem target_ann (α : ℝ) : ann α (target α) = 1 - exp (α * I) ^ 2 := by
  show (1 : ℂ) - exp (α * I) * exp (α * I) = _
  ring

theorem sq_exp_eq_one_iff (α : ℝ) : exp (α * I) ^ 2 = 1 ↔ ∃ n : ℤ, α = n * Real.pi := by
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    push_cast at hn
    have h2 : ((α : ℂ) - n * Real.pi) * (2 * I) = 0 := by linear_combination hn
    rcases mul_eq_zero.mp h2 with h | h
    · have h3 : (α : ℂ) = ((n * Real.pi : ℝ) : ℂ) := by
        push_cast; exact sub_eq_zero.mp h
      exact_mod_cast h3
    · simp at h
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

theorem target_dark_iff (α : ℝ) : ann α (target α) = 0 ↔ ∃ n : ℤ, α = n * Real.pi := by
  rw [target_ann, ← sq_exp_eq_one_iff]
  constructor
  · intro h; linear_combination -h
  · intro h; linear_combination -h

/-- Generic phases: the creation profile is not dark (e.g. `α = π/2`). -/
theorem target_not_dark_half_pi : ann (Real.pi / 2) (target (Real.pi / 2)) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (target_dark_iff _).mp h
  have h1 : ((2 * n - 1 : ℤ) : ℝ) * Real.pi = 0 := by push_cast; linarith
  rcases mul_eq_zero.mp h1 with h2 | h2
  · have h3 : (2 * n - 1 : ℤ) = 0 := by exact_mod_cast h2
    omega
  · exact Real.pi_ne_zero h2

/-- Eq. (3) in the uniform region: `sin(jk)` has eigenvalue `2t cos k`. -/
theorem bulk_eigenvalue (t k x : ℝ) :
    t * Real.sin (x + k) + t * Real.sin (x - k) = 2 * t * Real.cos k * Real.sin x := by
  rw [Real.sin_add, Real.sin_sub]; ring

/-- The printed energy `−2t cos k` does not satisfy eq. (3) for `ψ_j = sin(jk)`
(`t = 1`, `k = π/2`, `j = 1`: the printed value is `0`, eq. (3) gives `t sin π + t sin 0 = 0`
— so use `k = π/3`: `E ψ₁ = −sin(π/3)` but the right side is `sin(2π/3) + sin 0`). -/
theorem printed_energy_sign_counterexample :
    (-2 * 1 * Real.cos (Real.pi / 3)) * Real.sin (Real.pi / 3)
      ≠ 1 * Real.sin (Real.pi / 3 + Real.pi / 3) + 1 * Real.sin (Real.pi / 3 - Real.pi / 3) := by
  rw [bulk_eigenvalue 1 (Real.pi / 3) (Real.pi / 3)]
  have hs : 0 < Real.sin (Real.pi / 3) := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_pos]
  rw [Real.cos_pi_div_three]
  intro h; nlinarith

/-- Block matching at a modulated site `j = κN`: with `ψ_{κN} = 0` (`sin x = 0`), eq. (3)
reads `t_{κN} ψ_{κN+1} + t ψ_{κN−1} = 0`, and the amplitudes `κ^{−β}` satisfy it. -/
theorem bic_block_matching (t β κ k x : ℝ) (hκ : 0 < κ) (hx : Real.sin x = 0) :
    ((κ + 1) / κ) ^ β * t * ((κ + 1) ^ (-β) * Real.sin (x + k))
      + t * (κ ^ (-β) * Real.sin (x - k)) = 0 := by
  have hκ1 : 0 < κ + 1 := by linarith
  have key : ((κ + 1) / κ) ^ β * (κ + 1) ^ (-β) = κ ^ (-β) := by
    rw [Real.div_rpow hκ1.le hκ.le, Real.rpow_neg hκ1.le, Real.rpow_neg hκ.le]
    have h1 : (κ + 1) ^ β ≠ 0 := (Real.rpow_pos_of_pos hκ1 β).ne'
    have h2 : κ ^ β ≠ 0 := (Real.rpow_pos_of_pos hκ β).ne'
    first | (field_simp; done) | (field_simp; ring)
  rw [Real.sin_add, Real.sin_sub, hx]
  have e : ((κ + 1) / κ) ^ β * t * ((κ + 1) ^ (-β) * (0 * Real.cos k + Real.cos x * Real.sin k))
      = t * (((κ + 1) / κ) ^ β * (κ + 1) ^ (-β)) * (Real.cos x * Real.sin k) := by ring
  rw [e, key]; ring

end External.Adoption.DissipativeBondSelection
```

## `External/Adoption/GrossPitaevskiiBranch.lean` (92 lines)

```lean
import Mathlib

/-! # (inventory label: DIRECT ADOPTION) M. Kowalczyk, J. Mederski,
I. Miranda, "Global well-posedness and orbital stability of the Gross–Pitaevskii branch in a
coupled defocusing Schrödinger system", arXiv 2610.24261 v1 (16 Oct 2026)

Identity (reconciled 2026-12-15): permanent identifier `10.48550/arXiv.2610.24261`;
inventory internal id 220; displayed physics ledger rank 208. The mathematics below is valid
for this paper; no adoption conclusion is drawn in this module.

Source equations (full v1 text read): (1.1)
`iψₜ = ψₓₓ + ψ(1 − |ψ|² − α|ϕ|²)`, `iϕₜ = ϕₓₓ + ϕ(1 − α|ψ|² − β|ϕ|²)`; the branch
`(U_c(x − ct), 0)`, `U_c = γ_c tanh(γ_c x/√2) − ic/√2`, `γ_c = √(1 − c²/2)`, `|c| < √2`;
(1.4) energy `H`, (1.5) bright mass.

Results:
* `hasDerivAt_T`, `deriv2_T`: `T = tanh(κ·)` satisfies `T′ = κ(1 − T²)`,
  `T″ = −2κ²T(1 − T²)` (real derivatives, from `sinh`/`cosh`).
* `gp_branch_real`, `gp_branch_imag`: with `ϕ = 0`, `U = R − ic/√2`, `R = γT`, `κ = γ/√2`,
  `γ² = 1 − c²/2`, the travelling-wave equation `−icU′ = U″ + U(1 − |U|²)` holds: its real
  part `R″ + R(1 − R² − c²/2) = 0` and imaginary part `−cR′ = −(c/√2)(1 − R² − c²/2)`
  (`|U|² = R² + c²/2`). So the stated branch solves (1.1): source-verified.
* `branch_parameters_exist`: the parameters exist for every `c² < 2`.
* Prior art: the GP dark/grey soliton (Tsuzuki 1971); orbital stability of the black
  soliton (Béthuel–Gravejat–Saut–Smets 2008, Lin 2002, cited by the paper as [1], [9]).
  The system is second order; no WCT fourth-order or locking operator occurs.
-/

namespace External.Adoption.GrossPitaevskiiBranch

open Real

noncomputable def T (κ s : ℝ) : ℝ := sinh (κ * s) / cosh (κ * s)

theorem hasDerivAt_T (κ x : ℝ) : HasDerivAt (T κ) (κ * (1 - T κ x * T κ x)) x := by
  have h1 := ((hasDerivAt_id x).const_mul κ).sinh
  have h2 := ((hasDerivAt_id x).const_mul κ).cosh
  have hc : cosh (κ * id x) ≠ 0 := (cosh_pos _).ne'
  have hc' : cosh (κ * x) ≠ 0 := (cosh_pos _).ne'
  have h := h1.div h2 hc
  unfold T
  convert h using 1
  simp only [id, mul_one]
  field_simp
  ring

theorem deriv_T (κ : ℝ) : deriv (T κ) = fun s => κ * (1 - T κ s * T κ s) :=
  funext fun s => (hasDerivAt_T κ s).deriv

theorem hasDerivAt_T' (κ x : ℝ) :
    HasDerivAt (fun s => κ * (1 - T κ s * T κ s))
      (-(2 * κ ^ 2) * T κ x * (1 - T κ x * T κ x)) x := by
  have h := (((hasDerivAt_T κ x).mul (hasDerivAt_T κ x)).const_sub 1).const_mul κ
  convert h using 1
  ring

theorem deriv2_T (κ x : ℝ) :
    deriv (deriv (T κ)) x = -(2 * κ ^ 2) * T κ x * (1 - T κ x * T κ x) := by
  rw [deriv_T]; exact (hasDerivAt_T' κ x).deriv

theorem deriv_R (γ κ : ℝ) :
    deriv (fun s => γ * T κ s) = fun s => γ * (κ * (1 - T κ s * T κ s)) :=
  funext fun s => ((hasDerivAt_T κ s).const_mul γ).deriv

theorem two_kappa_sq (γ κ : ℝ) (hκ : κ * √2 = γ) : 2 * κ ^ 2 = γ ^ 2 := by
  rw [← hκ, mul_pow, Real.sq_sqrt (by norm_num)]; ring

/-- Real part of the travelling-wave equation on the GP branch. -/
theorem gp_branch_real (c γ κ x : ℝ) (hγ : γ ^ 2 = 1 - c ^ 2 / 2) (hκ : κ * √2 = γ) :
    deriv (deriv (fun s => γ * T κ s)) x
      + γ * T κ x * (1 - ((γ * T κ x) ^ 2 + c ^ 2 / 2)) = 0 := by
  have hA := two_kappa_sq γ κ hκ
  rw [deriv_R, ((hasDerivAt_T' κ x).const_mul γ).deriv]
  linear_combination (-(γ * T κ x * (1 - T κ x * T κ x))) * hA + (-(γ * T κ x)) * hγ

/-- Imaginary part of the travelling-wave equation on the GP branch. -/
theorem gp_branch_imag (c γ κ x : ℝ) (hγ : γ ^ 2 = 1 - c ^ 2 / 2) (hκ : κ * √2 = γ) :
    -c * deriv (fun s => γ * T κ s) x
      = -(c / √2) * (1 - ((γ * T κ x) ^ 2 + c ^ 2 / 2)) := by
  have hs : (√2 : ℝ) ≠ 0 := by positivity
  have hk : κ = γ / √2 := (eq_div_iff hs).2 hκ
  rw [deriv_R, hk]
  linear_combination (-(c / √2)) * hγ

theorem branch_parameters_exist (c : ℝ) (hc : c ^ 2 < 2) :
    ∃ γ κ : ℝ, 0 < γ ∧ γ ^ 2 = 1 - c ^ 2 / 2 ∧ κ * √2 = γ := by
  have h0 : 0 < 1 - c ^ 2 / 2 := by linarith
  refine ⟨√(1 - c ^ 2 / 2), √(1 - c ^ 2 / 2) / √2, Real.sqrt_pos.2 h0,
    Real.sq_sqrt h0.le, ?_⟩
  exact div_mul_cancel₀ _ (by positivity)

end External.Adoption.GrossPitaevskiiBranch
```

## `External/Adoption/HyperbolicAngularLocalization.lean` (149 lines)

```lean
import Mathlib

/-! # H. Shima, "Curvature-Amplified Angular Localization of Radially Localized States",
arXiv 2607.29174 v1 (31 Jul 2026)

Identity: permanent identifier `10.48550/arXiv.2607.29174`; inventory internal id 63;
displayed physics ledger rank 56 (requested case #56 of the original fifteen; anchor
confirmed by the user). Inventory related claim: WCT-CORE-001. No adoption conclusion is
drawn in this module.

Source equations (full v1 text read; eq. (12) checked on the rendered page):
eq. (1)–(2) `ds² = dr² + S_K(r)² dθ²`, `S_K = a sinh(r/a), r, a sin(r/a)` for
`K = −a⁻², 0, +a⁻²`; eq. (5) `H = −(ħ²/2M)Δ_K + V_r + εV_⊥`; eq. (11)
`U_{m,K} = (ħ²/2M)[m²/S² + S''/(2S) − S'²/(4S²)]`; eq. (12)
`U_{m,−} = (ħ²/2Ma²)[1/4 + (m² − 1/4)/sinh²(r/a)]`, "shifted by the curvature energy
ħ²/(8Ma²)"; eq. (15)–(16) Born exponent `C̃_r(2k)/(8k²) = W²ℓ sinc²(kℓ)/(96k²)`;
eqs. (41), (44), (46), (47) the shell-breaking radius `r* = a arsinh z`, `z = c_Q ξ_θ/(2πa)`,
`r* ≃ a ln(2z)` for `z ≫ 1`, and with `ξ_θ = (Aε²)⁻¹`,
`r* = 2a ln(1/ε) + a ln(c_Q/(πaA)) + O(ε²)`.

Results (all on the external side, checking the paper's own derivations):
* `geometric_potential_hyperbolic`: eq. (11) with `S = a sinh(r/a)` gives eq. (12) exactly,
  using the actual derivatives `S' = cosh(r/a)`, `S'' = sinh(r/a)/a`.
* `geometric_potential_flat`, `geometric_potential_spherical`: the `K = 0` and `K = +a⁻²`
  analogues; the sphere's constant term is `−1/4`, so the shift reverses sign.
* `born_exponent`: eq. (16) from eq. (15).
* `shell_radius_log_split`: eq. (47) from (46) is an exact logarithm identity.
* `arsinh_bounds`: `ln(2z) ≤ arsinh z ≤ ln(2z + 1/(2z))` for `z ≥ 0` (Lean: `log 0 = 0`, `1/0 = 0`), which justifies
  eq. (46) with an explicit error.
* `euclidean_radius_quadratic`: eq. (42) with `ξ_θ = (Aε²)⁻¹` quadruples when `ε` halves
  (`r* ∝ ε⁻²`), against the logarithmic law on the hyperbolic plane.

Comparison with WCT CORE-001 (The Geometry of Resonance, 2025-04-23 commit 2551290):
GoR defines the field curvature `W_ψ = −∇²ψ/ψ` (with `W_ψ = k²` for Helmholtz modes). The
external paper uses the Gaussian curvature of the base surface, not a field curvature.
* `field_curvature_of_eigenmode`: on any channel eigenfunction of eq. (10)
  (`u'' = (U − E)u` in units `ħ²/2M = 1`), the GoR ratio `−u''/u` equals `E − U` wherever
  `u ≠ 0`. GoR's scalar therefore carries no information about the base curvature beyond what
  the Schrödinger equation already supplies; the identification is generic, not specific to
  this paper.
-/

namespace External.Adoption.HyperbolicAngularLocalization

open Real

/-- Derivatives of the hyperbolic metric radius `S(r) = a sinh(r/a)`. -/
theorem metric_radius_derivs (a r : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun x => a * sinh (x / a)) (cosh (r / a)) r ∧
    HasDerivAt (fun x => cosh (x / a)) (sinh (r / a) / a) r := by
  have hd : HasDerivAt (fun x : ℝ => x / a) (1 / a) r := by
    simpa using (hasDerivAt_id r).div_const a
  refine ⟨?_, ?_⟩
  · have := (hd.sinh).const_mul a
    convert this using 1; field_simp
  · have := hd.cosh
    convert this using 1; ring

/-- Eq. (11) ⇒ eq. (12) for `K = −a⁻²` (`ħ²/2M` factored out). -/
theorem geometric_potential_hyperbolic (a r m : ℝ) (hs : sinh (r / a) ≠ 0) :
    m ^ 2 / (a * sinh (r / a)) ^ 2 + (sinh (r / a) / a) / (2 * (a * sinh (r / a)))
      - cosh (r / a) ^ 2 / (4 * (a * sinh (r / a)) ^ 2)
      = (1 / a ^ 2) * (1 / 4 + (m ^ 2 - 1 / 4) / sinh (r / a) ^ 2) := by
  have ha : a ≠ 0 := by
    rintro rfl; simp at hs
  have hc : cosh (r / a) ^ 2 = 1 + sinh (r / a) ^ 2 := by
    have := cosh_sq (r / a); linarith
  rw [hc]
  field_simp
  ring

/-- Flat case `S = r` (`S' = 1`, `S'' = 0`): `U = (m² − 1/4)/r²`, no constant shift. -/
theorem geometric_potential_flat (r m : ℝ) :
    m ^ 2 / r ^ 2 + 0 / (2 * r) - 1 ^ 2 / (4 * r ^ 2) = (m ^ 2 - 1 / 4) / r ^ 2 := by
  ring

/-- Spherical case `S = a sin(r/a)` (`S' = cos`, `S'' = −sin/a`): the constant term is
`−1/(4a²)`, the opposite sign of the hyperbolic shift. -/
theorem geometric_potential_spherical (a r m : ℝ) (hs : sin (r / a) ≠ 0) :
    m ^ 2 / (a * sin (r / a)) ^ 2 + (-sin (r / a) / a) / (2 * (a * sin (r / a)))
      - cos (r / a) ^ 2 / (4 * (a * sin (r / a)) ^ 2)
      = (1 / a ^ 2) * (-(1 / 4) + (m ^ 2 - 1 / 4) / sin (r / a) ^ 2) := by
  have ha : a ≠ 0 := by
    rintro rfl; simp at hs
  have hc : cos (r / a) ^ 2 = 1 - sin (r / a) ^ 2 := by
    have := sin_sq_add_cos_sq (r / a); linarith
  rw [hc]
  field_simp
  ring

/-- The constant part of eq. (12), restored to units, is `ħ²/(8Ma²)`. -/
theorem curvature_energy (hbar M a : ℝ) :
    hbar ^ 2 / (2 * M) * (1 / a ^ 2 * (1 / 4)) = hbar ^ 2 / (8 * M * a ^ 2) := by
  ring

/-- Eq. (16) from eq. (15): `C̃_r(2k)/(8k²) = W²ℓ sinc²(kℓ)/(96k²)`. -/
theorem born_exponent (W l k s : ℝ) :
    (W ^ 2 * l / 12 * s) / (8 * k ^ 2) = W ^ 2 * l * s / (96 * k ^ 2) := by
  ring

/-- Eq. (47) from eq. (46): with `2z = c_Q/(π a A ε²)`,
`a ln(2z) = 2a ln(1/ε) + a ln(c_Q/(πaA))`. -/
theorem shell_radius_log_split (a cQ A eps : ℝ) (hc : cQ ≠ 0) (hA : A ≠ 0)
    (he : eps ≠ 0) :
    a * log (cQ / (π * a * A * eps ^ 2))
      = 2 * a * log (1 / eps) + a * log (cQ / (π * a * A)) := by
  by_cases ha : a = 0
  · subst ha; simp
  have hp : π * a * A ≠ 0 := mul_ne_zero (mul_ne_zero pi_ne_zero ha) hA
  have h1 : cQ / (π * a * A * eps ^ 2) = cQ / (π * a * A) * (1 / eps) ^ 2 := by
    field_simp
  rw [h1, log_mul (div_ne_zero hc hp) (pow_ne_zero 2 (one_div_ne_zero he)), log_pow]
  push_cast; ring

/-- Two-sided bound behind eq. (46): `ln(2z) ≤ arsinh z ≤ ln(2z + 1/(2z))` for `z ≥ 0`. -/
theorem arsinh_bounds (z : ℝ) (hz0 : 0 ≤ z) :
    log (2 * z) ≤ arsinh z ∧ arsinh z ≤ log (2 * z + 1 / (2 * z)) := by
  rcases hz0.lt_or_eq with hz | hz
  swap
  · subst hz; simp
  have hlow : z ≤ √(1 + z ^ 2) := by
    calc z = √(z ^ 2) := (sqrt_sq hz.le).symm
      _ ≤ √(1 + z ^ 2) := sqrt_le_sqrt (by linarith)
  have hup : √(1 + z ^ 2) ≤ z + 1 / (2 * z) := by
    have hpos : 0 ≤ z + 1 / (2 * z) := by positivity
    calc √(1 + z ^ 2) ≤ √((z + 1 / (2 * z)) ^ 2) := by
          apply sqrt_le_sqrt
          have : (z + 1 / (2 * z)) ^ 2 = 1 + z ^ 2 + 1 / (4 * z ^ 2) := by
            field_simp; ring
          rw [this]
          have : 0 ≤ 1 / (4 * z ^ 2) := by positivity
          linarith
      _ = z + 1 / (2 * z) := sqrt_sq hpos
  unfold arsinh
  constructor
  · apply log_le_log (by positivity); linarith
  · apply log_le_log (by positivity); linarith

/-- Eq. (42) with `ξ_θ = (Aε²)⁻¹`: halving `ε` multiplies the Euclidean radius by four. -/
theorem euclidean_radius_quadratic (cQ A eps : ℝ) :
    cQ * (1 / (A * (eps / 2) ^ 2)) / (2 * π) = 4 * (cQ * (1 / (A * eps ^ 2)) / (2 * π)) := by
  ring

/-- GoR's field curvature `−u''/u` on a channel eigenfunction of eq. (10) equals `E − U`. -/
theorem field_curvature_of_eigenmode (u'' u U E : ℝ) (hu : u ≠ 0) (heq : u'' = (U - E) * u) :
    -u'' / u = E - U := by
  rw [heq]; field_simp; ring

end External.Adoption.HyperbolicAngularLocalization
```

## `External/Adoption/KoideEquipartition.lean` (104 lines)

```lean
import Mathlib

/-! # O. Rousselle, "Effective flavor interaction for the charged-lepton mass hierarchy and the
Koide relation", arXiv 2608.19277 v1 (18 Aug 2026, titled "On the Flavor Yukawa coupling for
the Lepton Mass Hierarchy and the Koide Relation"), v2 (10 Sep 2026), v3 (26 Oct 2026)

Identity: permanent identifier `10.48550/arXiv.2608.19277`; inventory internal id 24;
displayed physics ledger rank 23 (requested case #23 of the original fifteen). The inventory
record has **no related WCT claim** (`related_claim: null`). The comparison below uses
WCT-KOIDE-001 (Reyes, "Wave Confinement Theory Predicts the Koide Mass Relation", dated
2025-12-10, zenodo 10.5281/zenodo.17887562; text read from `geometry_of_resonance` commit
f925c77). That claim is the one the inventory attaches to other Koide records. Its use here is
an inference of this audit, not an inventory assignment. No adoption conclusion is drawn.

Source equations (v3 read in full; v1, v2 read for the history): eq. (6)
`I₍₀₎ = Tr Φ₍₀₎²`, `I₍₈₎ = Tr Φ₍₈₎²`; eqs. (8)–(10) stationarity
`−μ² + κ(I₀ + I₈) ± κ'(I₀ − I₈) = 0` ⇒ `I₀ = I₈ = μ²/(2κ)`; eq. (13)
`Σλ_k² = (2/3)(Σλ_k)²`; eq. (16) `m_k ∝ λ_k²`; eq. (18) `Q = Σm_k/(Σ√m_k)² = 2/3`.
v1 additionally fixed `θ_F = −2/9` by a "topological action phase". v3 calls `θ_F ≈ 2/9`
phenomenological and drops the claim to derive it.

Results:
* `stationary_equipartition`: eqs. (8)–(9) ⇒ eq. (10).
* `equipartition_iff_sum_rule`: `I₀ = I₈` (for the diagonal VEV, `I₀ = (Σλ)²/3`,
  `I₈ = Σλ² − (Σλ)²/3`) ⇔ eq. (13).
* `sum_rule_gives_koide`: eq. (13) with `λ_k ≥ 0` and `√m_k = λ_k` gives `Q = 2/3`.
* `sign_condition_needed` (gap in eq. (18)): eq. (13) does **not** give `Q = 2/3` when some
  `λ_k < 0`, because `√m_k = |λ_k|`. The paper's parametrization (12) admits negative `λ_k`
  (`1 + √2 cos φ < 0` for `cos φ < −1/√2`). The fitted lepton phases happen to give positive
  values, but "automatically leads to the Koide relation" needs the sign condition.

Comparison with WCT-KOIDE-001: WCT eq. (2) `Q = 1/(3cos²θ)` (θ the angle between
`(√m_k)` and `(1,1,1)`), curvature harmonic `K(s)² = 2s/(2s+1)`, identification
`cos θ = K(s)`, `Q(s) = (2s+1)/(6s)`.
* `wct_spin_half`: `K(1/2)² = 1/2` and `Q(1/2) = 2/3`.
* `equipartition_iff_cos_sq_half`: with `cos²θ = (Σλ)²/(3Σλ²)`, the external equipartition
  `I₀ = I₈` is equivalent to `cos²θ = 1/2 = K(1/2)²`. The two papers' final conditions are
  mathematically the same statement. The statement predates both: the 45° form is
  R. Foot (1994), and singlet–octet equality from a U(3) family potential is Y. Koide's own
  model (cited by the paper as ref. [4]).
-/

namespace External.Adoption.KoideEquipartition

/-- Eqs. (8)–(9) ⇒ eq. (10). -/
theorem stationary_equipartition (μ2 κ κ' I0 I8 : ℝ) (hκ : κ ≠ 0) (hκ' : κ' ≠ 0)
    (h8 : -μ2 + κ * (I0 + I8) + κ' * (I0 - I8) = 0)
    (h9 : -μ2 + κ * (I0 + I8) - κ' * (I0 - I8) = 0) :
    I0 = I8 ∧ I0 = μ2 / (2 * κ) := by
  have hd : κ' * (I0 - I8) = 0 := by linarith
  have he : I0 = I8 := by
    have := (mul_eq_zero.mp hd).resolve_left hκ'
    linarith
  refine ⟨he, ?_⟩
  subst he
  rw [eq_div_iff (mul_ne_zero two_ne_zero hκ)]
  linear_combination h8

/-- `I₀ = I₈` ⇔ eq. (13), with `S = Σλ`, `N = Σλ²`. -/
theorem equipartition_iff_sum_rule (S N : ℝ) :
    S ^ 2 / 3 = N - S ^ 2 / 3 ↔ N = 2 / 3 * S ^ 2 := by
  constructor <;> intro h <;> linarith

/-- Eq. (13) with nonnegative `λ_k = √m_k` gives `Q = 2/3`. -/
theorem sum_rule_gives_koide (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hS : a + b + c ≠ 0) (h : a ^ 2 + b ^ 2 + c ^ 2 = 2 / 3 * (a + b + c) ^ 2) :
    (a ^ 2 + b ^ 2 + c ^ 2) / (|a| + |b| + |c|) ^ 2 = 2 / 3 := by
  rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hc, h]
  have : (a + b + c) ^ 2 ≠ 0 := pow_ne_zero 2 hS
  field_simp
  ring

/-- Eq. (13) holds for `λ = (1 − √2, 1 + √2/2, 1 + √2/2)` but `Q ≠ 2/3`. -/
theorem sign_condition_needed :
    ∃ a b c : ℝ, a < 0 ∧ a ^ 2 + b ^ 2 + c ^ 2 = 2 / 3 * (a + b + c) ^ 2 ∧
      (a ^ 2 + b ^ 2 + c ^ 2) / (|a| + |b| + |c|) ^ 2 ≠ 2 / 3 := by
  set s := Real.sqrt 2 with hsdef
  have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg 2
  have hs1 : 1 < s := by nlinarith
  refine ⟨1 - s, 1 + s / 2, 1 + s / 2, by linarith, ?_, ?_⟩
  · linear_combination (3 / 2 : ℝ) * hs
  · rw [abs_of_neg (by linarith : 1 - s < 0), abs_of_pos (by linarith : 0 < 1 + s / 2)]
    have hden : (-(1 - s) + (1 + s / 2) + (1 + s / 2)) ^ 2 ≠ 0 := by
      have : 0 < -(1 - s) + (1 + s / 2) + (1 + s / 2) := by linarith
      positivity
    intro h
    rw [div_eq_iff hden] at h
    nlinarith

/-- WCT-KOIDE-001 at `s = 1/2`: `K² = 2s/(2s+1) = 1/2` and `Q(s) = (2s+1)/(6s) = 2/3`. -/
theorem wct_spin_half :
    2 * (1 / 2 : ℝ) / (2 * (1 / 2) + 1) = 1 / 2 ∧
    (2 * (1 / 2 : ℝ) + 1) / (6 * (1 / 2)) = 2 / 3 := by
  constructor <;> norm_num

/-- With `cos²θ = S²/(3N)`, `I₀ = I₈` ⇔ `cos²θ = 1/2` (`N ≠ 0`). -/
theorem equipartition_iff_cos_sq_half (S N : ℝ) (hN : N ≠ 0) :
    S ^ 2 / 3 = N - S ^ 2 / 3 ↔ S ^ 2 / (3 * N) = 1 / 2 := by
  have h3N : 3 * N ≠ 0 := mul_ne_zero three_ne_zero hN
  rw [div_eq_iff h3N]
  constructor <;> intro h <;> linarith

end External.Adoption.KoideEquipartition
```

## `External/Adoption/LightBulletAberration.lean` (80 lines)

```lean
import Mathlib

/-! # (inventory label: DIRECT ADOPTION) Y. Fleck, T. G. Seidel,
J. Yelo-Sarrión, J. Javaloyes, S. V. Gurevich, "Aberration stabilized light bullets in normal
dispersion injected Kerr resonators", arXiv 2611.03459 v1 (2 Nov 2026)

Identity (reconciled 2026-12-15): permanent identifier `10.48550/arXiv.2611.03459`;
inventory internal id 109; displayed physics ledger rank 100. This paper is the correct
record for requested rank #100. The mathematics below is valid for this paper; no adoption
conclusion is drawn in this module.

Source equation (full v1 text read): eq. (1), generalized Lugiato–Lefever equation
`∂ₜE = Y − (1 + iθ)E + iE|E|² + i d₂∂²_z E + d₃∂³_z E + iBΔ⊥E + iSΔ⊥²E`, with the stated
transverse phase rate `−i(Bk² − Sk⁴)` and the claim that for `S < 0` the aberration term
supplies confinement even when `B < 0`; the "analytical CW solution".

Results:
* `transverse_symbol`: the transverse operator acts on `e^{ik·x}` as `−i(Bk² − Sk⁴)`.
* `transverse_flow_unitary`: that linear transverse flow preserves the modulus of every mode.
  Contrast `pff_band_mode_grows`: a mode inside the PFF band (`σ(k) > 0`, real) grows.
  `no_transverse_band_growth`: the biharmonic term of eq. (1) is dispersive (imaginary)
  and cannot produce the PFF finite-`k` Lyapunov band-pass; the shared object is the
  operator `Δ²` only, with a different (imaginary) coefficient.
* `aberration_phase_positive`: for `S < 0` and `k² > B/S` (`k ≠ 0`) the phase rate is
  positive even if `B < 0` (the paper's confinement statement, at the level of the symbol).
* `cw_intensity`: homogeneous stationary states satisfy `|Y|² = I(1 + (θ − I)²)`,
  `I = |E|²`: the Lugiato–Lefever (1987) CW relation.
* Prior art for `Δ²`/fourth-order diffraction and dispersion: Karpman (1996),
  Fibich–Ilan–Papanicolaou (2002); pure-quartic solitons (2016); the aberration model is
  the authors' own earlier ref. [44].
-/

namespace External.Adoption.LightBulletAberration

open Complex

theorem transverse_symbol (B S k : ℝ) :
    I * B * (-(k : ℂ) ^ 2) + I * S * ((k : ℂ) ^ 2) ^ 2
      = -I * ((B * k ^ 2 - S * k ^ 4 : ℝ) : ℂ) := by
  push_cast; ring

theorem transverse_flow_unitary (B S k t : ℝ) :
    ‖exp (-I * ((B * k ^ 2 - S * k ^ 4 : ℝ) : ℂ) * t)‖ = 1 := by
  have : -I * ((B * k ^ 2 - S * k ^ 4 : ℝ) : ℂ) * t
      = ((-(B * k ^ 2 - S * k ^ 4) * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem pff_band_mode_grows (σ t : ℝ) (hσ : 0 < σ) (ht : 0 < t) : 1 < Real.exp (σ * t) :=
  by
  have hp := mul_pos hσ ht
  have := Real.add_one_lt_exp hp.ne'
  linarith

theorem no_transverse_band_growth (B S : ℝ) :
    ¬ ∃ k t : ℝ, 1 < ‖exp (-I * ((B * k ^ 2 - S * k ^ 4 : ℝ) : ℂ) * t)‖ := by
  rintro ⟨k, t, h⟩
  rw [transverse_flow_unitary] at h
  exact lt_irrefl _ h

theorem aberration_phase_positive (B S k : ℝ) (hS : S < 0) (hk0 : k ≠ 0) (hk : B / S < k ^ 2) :
    0 < B * k ^ 2 - S * k ^ 4 := by
  have h1 : k ^ 2 * S < B := (div_lt_iff_of_neg hS).1 hk
  have h2 : 0 < k ^ 2 := by positivity
  have : B * k ^ 2 - S * k ^ 4 = k ^ 2 * (B - S * k ^ 2) := by ring
  rw [this]
  exact mul_pos h2 (by nlinarith)

theorem cw_intensity (Y E : ℂ) (θ : ℝ)
    (h : Y - (1 + I * θ) * E + I * E * (normSq E : ℂ) = 0) :
    normSq Y = normSq E * (1 + (θ - normSq E) ^ 2) := by
  have hY : Y = (1 + I * ((θ - normSq E : ℝ) : ℂ)) * E := by
    push_cast; linear_combination h
  have hn : normSq (1 + I * ((θ - normSq E : ℝ) : ℂ)) = 1 + (θ - normSq E) ^ 2 := by
    rw [normSq_apply]
    simp only [add_re, add_im, one_re, one_im, mul_re, mul_im, I_re, I_im, ofReal_re,
      ofReal_im]
    ring
  rw [hY, normSq_mul, hn]; ring

end External.Adoption.LightBulletAberration
```

## `External/Adoption/MergerCoagulation.lean` (70 lines)

```lean
import Mathlib

/-! # L. Blum, S. Profumo, R. Schantz, Q. H. Tran, "Self-Similar Mass Spectra of
Hierarchical Black Hole Mergers", arXiv 2609.21033 v1 (17 Sep 2026)

Identity (reconciled 2026-12-15): permanent identifier `10.48550/arXiv.2609.21033`;
inventory internal id 35; not shown in the ledger (label ALTERNATIVE EXPLANATION). The fifth
pass filed this paper as requested case #35; that was an identity error (requested #35 is a
different paper; see `Papers/IdentityReconciliation.md`). The mathematics below is valid for
this paper; no adoption conclusion is drawn in this module.

Source equations (full v1 text read): (2.4) `K(m,m′,t) = (m + m′)^{−α}(mm′)^{−β}t^{−δ}`;
(2.5) `λ ≡ −(α + 2β)`; (2.6) `M_final = L(m₁ + m₂)`; (2.8)
`dM₁/dt = −(1 − L)/2 ∫∫ (m₁ + m₂) K c c`; `z = (1 − δ)/(1 + α + 2β)`.

Results:
* `kernel_homogeneous`: `K(am, am′, t) = a^{−(α+2β)} K(m, m′, t)` for `a, m, m′ > 0`: (2.5).
* `z_formula`: `(1 − δ)/(1 − λ) = (1 − δ)/(1 + α + 2β)`.
* `loss_symmetrization`, `mass_loss_identity`: discrete analogue of (2.8) for a symmetric
  kernel: the merger budget `½ΣΣ K cᵢcⱼ(L(mᵢ + mⱼ) − (mᵢ + mⱼ))` equals
  `−(1 − L)/2 ΣΣ (mᵢ + mⱼ)K cᵢcⱼ`, so mass is conserved iff `L = 1` (given positive flux).
* Prior art: Smoluchowski (1916); homogeneous-kernel scaling theory. No WCT functional.
-/

namespace External.Adoption.MergerCoagulation

open Real Finset

noncomputable def K (α β δ m m' t : ℝ) : ℝ := (m + m') ^ (-α) * (m * m') ^ (-β) * t ^ (-δ)

theorem kernel_homogeneous (α β δ a m m' t : ℝ) (ha : 0 < a) (hm : 0 < m) (hm' : 0 < m') :
    K α β δ (a * m) (a * m') t = a ^ (-(α + 2 * β)) * K α β δ m m' t := by
  unfold K
  have e1 : a * m + a * m' = a * (m + m') := by ring
  have e2 : a * m * (a * m') = (a * a) * (m * m') := by ring
  rw [e1, e2, mul_rpow ha.le (add_pos hm hm').le, mul_rpow (mul_self_nonneg a) (mul_pos hm hm').le,
    mul_rpow ha.le ha.le]
  have e3 : a ^ (-(α + 2 * β)) = a ^ (-α) * a ^ (-β) * a ^ (-β) := by
    rw [← rpow_add ha, ← rpow_add ha]; congr 1; ring
  rw [e3]; ring

theorem z_formula (α β δ : ℝ) :
    (1 - δ) / (1 - (-(α + 2 * β))) = (1 - δ) / (1 + α + 2 * β) := by
  congr 1; ring

theorem loss_symmetrization {n : ℕ} (Kij : Fin n → Fin n → ℝ) (hK : ∀ i j, Kij i j = Kij j i)
    (m c : Fin n → ℝ) :
    ∑ i, ∑ j, m i * Kij i j * c i * c j
      = (1 / 2) * ∑ i, ∑ j, (m i + m j) * Kij i j * c i * c j := by
  have h : ∑ i, ∑ j, m j * Kij i j * c i * c j = ∑ i, ∑ j, m i * Kij i j * c i * c j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hK j i]; ring
  have e : ∑ i, ∑ j, (m i + m j) * Kij i j * c i * c j
      = ∑ i, ∑ j, m i * Kij i j * c i * c j + ∑ i, ∑ j, m j * Kij i j * c i * c j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, h]; ring

theorem mass_loss_identity {n : ℕ} (Kij : Fin n → Fin n → ℝ) (m c : Fin n → ℝ) (L : ℝ) :
    ∑ i, ∑ j, (1 / 2) * Kij i j * c i * c j * (L * (m i + m j) - (m i + m j))
      = -((1 - L) / 2) * ∑ i, ∑ j, (m i + m j) * Kij i j * c i * c j := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end External.Adoption.MergerCoagulation
```

## `External/Adoption/ParametricLimitCycle.lean` (121 lines)

```lean
import Mathlib

/-! # S. Chen, A. A. Clerk, "Quantum limit cycles with continuous symmetries
from coherent parametric driving: exact solutions and many-body extensions",
Phys. Rev. Research (2026), doi 10.1103/xb4r-9wxk; arXiv 2604.25864 v1 (28 Apr 2026), v2
(16 Oct 2026)

Identity (reconciled 2026-12-15): permanent identifier `10.1103/xb4r-9wxk`; inventory
internal id 68; displayed physics ledger rank 60. The fifth pass filed this paper as
requested case #68; that was an identity error (requested #68 is a different paper; see
`Papers/IdentityReconciliation.md`). The mathematics below is valid for this paper; no
adoption conclusion is drawn in this module.

Source equations (full v1/v2 text read): eq. (6) mean field
`∂ₜaᵢ = −2iun aᵢ + 2iD aᵢ* − (κ/2) aᵢ + h Σⱼ Jᵢⱼ aⱼ`, `n = |a₁|² + |a₂|²`, `J = −iσ_y`;
eq. (9) ring `x₁² + x₂² = (D/u)√(1 − κ²/16D²) ≡ n_ss`; eq. (11) `ϕ(t) = ht`.

Results:
* `mode_field_re`, `mode_field_im`: eq. (6) at `h = 0` in real quadratures `a = p + iq`.
* `nontrivial_fixed_point_iff`: a mode amplitude `(p, q) ≠ 0` is stationary only if
  `u²n² = D² − κ²/16`; `nss_on_ring` shows eq. (9) satisfies it. Eq. (9) is correct.
* `real_rotation_equivariant`: the `h = 0` field commutes with real rotations of the two
  modes (the weak O(2) symmetry), so the `h`-term rotates the ring of fixed points:
  the limit cycle of eq. (11).
* Comparison with WCT: the PFF rail admits only `ω = 0` plane waves
  (`WCT.Formalized.PhaseFluxField.pff_plane_wave_frequency_zero`); the limit cycle here
  needs the non-gradient `h`- and `κ`-terms.
-/

namespace External.Adoption.ParametricLimitCycle

/-- Real part of eq. (6), `h = 0`, for one mode `a = p + iq`. -/
noncomputable def fieldRe (u D κ n p q : ℝ) : ℝ := (2 * u * n + 2 * D) * q - κ / 2 * p

/-- Imaginary part of eq. (6), `h = 0`. -/
noncomputable def fieldIm (u D κ n p q : ℝ) : ℝ := (2 * D - 2 * u * n) * p - κ / 2 * q

theorem mode_field (u D κ n p q : ℝ) :
    (-2 * Complex.I * u * n * (p + q * Complex.I) + 2 * Complex.I * D * (p - q * Complex.I)
      - κ / 2 * (p + q * Complex.I))
      = (fieldRe u D κ n p q : ℂ) + (fieldIm u D κ n p q : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [fieldRe, fieldIm] <;> ring

/-- A nonzero stationary amplitude requires `u²n² = D² − κ²/16`. -/
theorem nontrivial_fixed_point_iff (u D κ n p q : ℝ) (hpq : (p, q) ≠ (0, 0))
    (h1 : fieldRe u D κ n p q = 0) (h2 : fieldIm u D κ n p q = 0) :
    u ^ 2 * n ^ 2 = D ^ 2 - κ ^ 2 / 16 := by
  unfold fieldRe at h1; unfold fieldIm at h2
  by_contra hne
  have hdet : κ ^ 2 / 4 - (2 * u * n + 2 * D) * (2 * D - 2 * u * n) ≠ 0 := by
    intro h; apply hne; linear_combination h / 4
  apply hpq
  have hp : p = 0 := by
    have : (κ ^ 2 / 4 - (2 * u * n + 2 * D) * (2 * D - 2 * u * n)) * p = 0 := by
      linear_combination (-(2 * u * n + 2 * D)) * h2 - (κ / 2) * h1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hdet
    · exact h
  have hq : q = 0 := by
    have : (κ ^ 2 / 4 - (2 * u * n + 2 * D) * (2 * D - 2 * u * n)) * q = 0 := by
      linear_combination (-(κ / 2)) * h2 - (2 * D - 2 * u * n) * h1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hdet
    · exact h
  simp [hp, hq]

/-- Eq. (9) solves the fixed-point condition. -/
theorem nss_on_ring (u D κ : ℝ) (hu : u ≠ 0) (hD : D ≠ 0) (hκ : κ ^ 2 ≤ 16 * D ^ 2) :
    u ^ 2 * (D / u * Real.sqrt (1 - κ ^ 2 / (16 * D ^ 2))) ^ 2 = D ^ 2 - κ ^ 2 / 16 := by
  have h0 : 0 ≤ 1 - κ ^ 2 / (16 * D ^ 2) := by
    rw [sub_nonneg, div_le_one (by positivity)]; exact hκ
  rw [mul_pow, Real.sq_sqrt h0, div_pow]
  field_simp
  ring

/-- `h = 0` field on two modes, written for real-linear mode mixing. -/
noncomputable def field (u D κ : ℝ) (a : Fin 2 → ℂ) (i : Fin 2) : ℂ :=
  -2 * Complex.I * u * (Complex.normSq (a 0) + Complex.normSq (a 1)) * a i
    + 2 * Complex.I * D * (starRingEnd ℂ) (a i) - κ / 2 * a i

/-- Real rotation by angle `φ` in mode space. -/
noncomputable def rot (φ : ℝ) (a : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![Real.cos φ * a 0 - Real.sin φ * a 1, Real.sin φ * a 0 + Real.cos φ * a 1]

theorem normSq_rot (φ : ℝ) (a : Fin 2 → ℂ) :
    Complex.normSq (rot φ a 0) + Complex.normSq (rot φ a 1)
      = Complex.normSq (a 0) + Complex.normSq (a 1) := by
  simp [rot, Complex.normSq_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  have := Real.sin_sq_add_cos_sq φ
  linear_combination ((a 0).re ^ 2 + (a 0).im ^ 2 + (a 1).re ^ 2 + (a 1).im ^ 2) * this

theorem normSq_rot_complex (φ : ℝ) (a : Fin 2 → ℂ) :
    ((Complex.normSq (rot φ a 0) : ℂ) + (Complex.normSq (rot φ a 1) : ℂ))
      = (Complex.normSq (a 0) : ℂ) + (Complex.normSq (a 1) : ℂ) := by
  exact_mod_cast normSq_rot φ a

theorem rot_equivariant_zero (u D κ φ : ℝ) (a : Fin 2 → ℂ) :
    field u D κ (rot φ a) 0 = rot φ (field u D κ a) 0 := by
  unfold field
  rw [normSq_rot_complex]
  simp only [rot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_sub,
    map_add, map_mul, Complex.conj_ofReal]
  ring

theorem rot_equivariant_one (u D κ φ : ℝ) (a : Fin 2 → ℂ) :
    field u D κ (rot φ a) 1 = rot φ (field u D κ a) 1 := by
  unfold field
  rw [normSq_rot_complex]
  simp only [rot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_sub,
    map_add, map_mul, Complex.conj_ofReal]
  ring

/-- Weak O(2) symmetry of eq. (6) at `h = 0`: the field commutes with real rotations. -/
theorem real_rotation_equivariant (u D κ φ : ℝ) (a : Fin 2 → ℂ) (i : Fin 2) :
    field u D κ (rot φ a) i = rot φ (field u D κ a) i := by
  fin_cases i
  · exact rot_equivariant_zero u D κ φ a
  · exact rot_equivariant_one u D κ φ a

end External.Adoption.ParametricLimitCycle
```

## `External/Adoption/PhaseRigidity.lean` (59 lines)

```lean
import Mathlib

/-! # R. Castagna, "Local Sources of Phase Curvature and Rigidity in Finite
Quantum Matter", arXiv 2512.21940 v1 (26 Dec 2025)

Identity (reconciled 2026-12-15): permanent identifier `10.48550/arXiv.2512.21940`;
inventory internal id 56; displayed physics ledger rank 49. The fifth pass filed this paper
as requested case #56; that was an identity error (requested #56 is a different paper; see
`Papers/IdentityReconciliation.md`). This paper is the correct record for requested rank
#49. The mathematics below is valid for this paper; no adoption conclusion is drawn in this
module.

Source equations (full v1 text read): eq. (4) `ΔE ≃ ½ Σ δ_i K_ij δ_j`; eq. (5)
`K_ij = K δ_ij − α²t₀² χ_ij`; eq. (7) `R ≡ K_jj = K − α²t₀² χ_loc`; eq. (8)
`χ_loc ≃ −[E₀(+ϵ) + E₀(−ϵ) − 2E₀(0)]/(t₀ϵ)²`; Fig. 1 caption `χ_loc ≡ −∂²_δ E₀|_{δ=0}`
with `t_j = t₀(1+δ)`.

Results:
* `second_difference_exact`: the finite difference (8) returns `−2c/t₀²` for a quadratic
  `E₀(ϵ) = e + bϵ + cϵ²`, i.e. `−∂²E₀/∂t_j²`. Fig. 1's `−∂²_δE₀` equals `t₀² χ_loc`, so the
  caption and eq. (8) differ by the factor `t₀²`; in units `t₀ = 1` they agree.
* `diagonal_rigidity_not_stability`: the paper reads `R → 0` as the onset of
  nonuniform distortion. A positive diagonal stiffness `R = K_jj > 0` does not make the
  quadratic form (4) positive. The instability criterion is the lowest eigenvalue of `K`,
  which is `≤ R` (`min_le_diagonal`).
-/

namespace External.Adoption.PhaseRigidity

open BigOperators

theorem second_difference_exact (e b c t0 eps : ℝ) (he : eps ≠ 0) :
    -(((e + b * eps + c * eps ^ 2) + (e + b * (-eps) + c * (-eps) ^ 2) - 2 * e) / (t0 * eps) ^ 2)
      = -2 * c / t0 ^ 2 := by
  by_cases ht : t0 = 0
  · subst ht; simp
  · field_simp; ring

/-- A symmetric stiffness kernel with positive diagonal (`R = 1`) but an unstable
direction (uniform distortion `δ = (1,1)`). -/
theorem diagonal_rigidity_not_stability :
    ∃ (K : Fin 2 → Fin 2 → ℝ) (δ : Fin 2 → ℝ),
      (∀ i, 0 < K i i) ∧ (∀ i j, K i j = K j i) ∧ ∑ i, ∑ j, δ i * K i j * δ j < 0 := by
  refine ⟨fun i j => if i = j then 1 else -2, fun _ => 1, ?_, ?_, ?_⟩
  · intro i; simp
  · intro i j
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]
  · norm_num [Fin.sum_univ_two]

/-- The quadratic form along a unit coordinate direction is the diagonal entry, so the
infimum over unit directions is at most `R`. -/
theorem min_le_diagonal {n : ℕ} (K : Fin n → Fin n → ℝ) (j : Fin n) :
    ∑ i, ∑ k, (Pi.single j (1:ℝ) : Fin n → ℝ) i * K i k * (Pi.single j (1:ℝ) : Fin n → ℝ) k
      = K j j := by
  simp [Pi.single_apply]

end External.Adoption.PhaseRigidity
```

## `External/Adoption/QuarticLugiatoLefever.lean` (103 lines)

```lean
import Mathlib

/-! # R. J. Decker, A. Demirkaya, C. M. de Sterke, P. G. Kevrekidis, C. J. Lustri,
A. F. J. Runge, C. Silvestri, G. A. Tsolias, "Soliton Interactions and Bound States in the
Quartic Lugiato–Lefever Equation", arXiv 2612.12574 v1 (8 Dec 2026)

Identity: permanent identifier `10.48550/arXiv.2612.12574`; inventory internal id 76;
displayed physics ledger rank 68 (requested case #68 of the original fifteen). Inventory
related claim: WCT-PFF-001. No adoption conclusion is drawn in this module.

Source equations (full v1 text read): eq. (1) `u_t = −(1+iΔ)u + i|u|²u + σ i ∂ₓ⁴u + S`,
`σ = −1`; eq. (3) homogeneous state `0 = −(1+iΔ)u₀ + i|u₀|²u₀ + S`; eq. (4) tail
linearization `σ η'''' + (i − Δ + 2|u₀|²)η + u₀² η* = 0`; eq. (6) the 2×2 system;
eq. (7) `λ⁴ = [(Δ − 2|u₀|²) ± i√(1 − |u₀|⁴)]/σ`; the amplitudes `A = i u₀² C`,
`B = (1 ± √(1 − |u₀|⁴)) C` before eq. (8).

Results:
* `homogeneous_intensity`: eq. (3) gives `|S|² = I(1 + (Δ − I)²)` with `I = |u₀|²`;
  `fig1_condition` recovers the Fig. 1 statement `|u₀| = 1 ⇔ |S|² = 1 + (Δ − 1)²`.
* `tail_determinant_zero`: with `X = σλ⁴ − Δ + 2|u₀|² = ± i s`, `s² = 1 − |u₀|⁴`, the
  determinant of system (6) vanishes, which is eq. (7).
* `tail_amplitudes_solve`: `A = i u₀² C`, `B = (1 + s) C` solve both rows of (6).
* `intensity_value`: the quoted `|u₀|² ≈ 0.0906` at `Δ = 20, S = 6` satisfies (3) to
  within `0.01` in `|S|²`.
The decay rates `r = 1.51104`, `k = 1.47357` quoted after eq. (10) were reproduced
numerically from eq. (7) (see `Papers/AdoptionBatch1-Corrected.md`); they are not a Lean
statement here.

Comparison with WCT PFF-001 (PFF eq. (8), symbol `σ_PFF(k) = r + a k² − b k⁴`):
* `lle_linear_damping_uniform`: the linear part of eq. (1) about `u = 0` has real part `−1`
  for every wavenumber; the quartic term is dispersive (imaginary), not a growth term.
* `pff_symbol_not_uniform`: the PFF growth symbol equals the constant `−1` for all `k²`
  only if `a = b = 0`, `r = −1`. A PFF rail with a finite-k band (`b ≠ 0`) therefore does not
  have the LLE's linear operator: the shared feature is a fourth-order spatial derivative, with
  the opposite role (dissipative band selection versus dispersion).
-/

namespace External.Adoption.QuarticLugiatoLefever

open Complex

/-- Eq. (3) ⇒ `|S|² = I(1 + (Δ − I)²)`, `I = |u₀|²`. -/
theorem homogeneous_intensity (Δ : ℝ) (u0 S : ℂ)
    (h : -(1 + I * Δ) * u0 + I * (normSq u0 : ℂ) * u0 + S = 0) :
    normSq S = normSq u0 * (1 + (Δ - normSq u0) ^ 2) := by
  have hS : S = (1 + I * ((Δ - normSq u0 : ℝ) : ℂ)) * u0 := by
    push_cast; linear_combination h
  rw [hS, normSq_mul]
  have : normSq (1 + I * ((Δ - normSq u0 : ℝ) : ℂ)) = 1 + (Δ - normSq u0) ^ 2 := by
    rw [normSq_apply]
    simp only [add_re, one_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, add_im, one_im,
      mul_im]
    ring
  rw [this]; ring

/-- Fig. 1 (forward direction): on a solution of eq. (3) with `|u₀| = 1`,
`|S|² = 1 + (Δ − 1)²`. -/
theorem fig1_condition (Δ : ℝ) (u0 S : ℂ)
    (h : -(1 + I * Δ) * u0 + I * (normSq u0 : ℂ) * u0 + S = 0) (hu : normSq u0 = 1) :
    normSq S = 1 + (Δ - 1) ^ 2 := by
  rw [homogeneous_intensity Δ u0 S h, hu]; ring

/-- Eq. (7): the determinant of system (6) vanishes for `X = I s`, `s² = 1 − |u₀|⁴`. -/
theorem tail_determinant_zero (u0 : ℂ) (s : ℝ) (hs : s ^ 2 = 1 - normSq u0 ^ 2) :
    (I * s + I) * (I * s - I) - u0 ^ 2 * (starRingEnd ℂ u0) ^ 2 = 0 := by
  have hm : u0 ^ 2 * (starRingEnd ℂ u0) ^ 2 = ((normSq u0 : ℝ) : ℂ) ^ 2 := by
    rw [← mul_pow, mul_conj]
  rw [hm]
  have hs' : ((s : ℂ)) ^ 2 = 1 - ((normSq u0 : ℝ) : ℂ) ^ 2 := by exact_mod_cast hs
  linear_combination ((s : ℂ) ^ 2 - 1) * I_sq - hs'

/-- The amplitudes `A = i u₀² C`, `B = (1 + s) C` solve both rows of system (6). -/
theorem tail_amplitudes_solve (u0 C : ℂ) (s : ℝ) (hs : s ^ 2 = 1 - normSq u0 ^ 2) :
    (I * s + I) * (I * u0 ^ 2 * C) + u0 ^ 2 * ((1 + s) * C) = 0 ∧
    (starRingEnd ℂ u0) ^ 2 * (I * u0 ^ 2 * C) + (I * s - I) * ((1 + s) * C) = 0 := by
  have hs' : ((s : ℂ)) ^ 2 = 1 - ((normSq u0 : ℝ) : ℂ) ^ 2 := by exact_mod_cast hs
  have hm : (starRingEnd ℂ u0) ^ 2 * u0 ^ 2 = ((normSq u0 : ℝ) : ℂ) ^ 2 := by
    rw [← mul_pow, mul_comm, mul_conj]
  constructor
  · linear_combination (u0 ^ 2 * C * (1 + (s : ℂ))) * I_sq
  · linear_combination (I * C) * hm + (I * C) * hs'

/-- `|u₀|² = 0.0906` satisfies eq. (3)'s intensity relation at `Δ = 20`, `|S|² = 36`
to within `0.01`. -/
theorem intensity_value :
    |(0.0906 : ℝ) * (1 + (20 - 0.0906) ^ 2) - 36| < 0.01 := by
  norm_num [abs_lt]

/-- The linear part of eq. (1) about `u = 0`, on `e^{ikx}`, has real part `−1` for all `k`
(`y = k⁴`, any real `y`). -/
theorem lle_linear_damping_uniform (Δ y : ℝ) (σ : ℝ) :
    (-(1 + I * Δ) + σ * I * (y : ℂ)).re = -1 := by
  simp

/-- The PFF growth symbol `r + a y − b y²` (`y = k²`) is the constant `−1` only for
`a = b = 0`, `r = −1`. -/
theorem pff_symbol_not_uniform (r a b : ℝ) (h : ∀ y : ℝ, r + a * y - b * y ^ 2 = -1) :
    a = 0 ∧ b = 0 ∧ r = -1 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  norm_num at h0 h1 h2
  refine ⟨by linarith, by linarith, by linarith⟩

end External.Adoption.QuarticLugiatoLefever
```

## `External/Adoption/RingSolitonNegativeMass.lean` (35 lines)

```lean
import Mathlib

/-! # H.-X. Sun, L.-Y. Cheng, S.-G. Peng, Y.-Q. Li, P. Zou, "Finding the stable
mechanism of ring solitons in two-dimensional Fermi superfluids", arXiv 2511.03208
(v1 Nov 2025, v2 13 Jan 2026)

Identity (reconciled 2026-12-15): permanent identifier `10.48550/arXiv.2511.03208`;
inventory internal id 17; displayed physics ledger rank 16. The fifth pass filed this paper
as requested case #17; that was an identity error (requested #17 is a different paper; see
`Papers/IdentityReconciliation.md`). This paper is the correct record for requested rank
#16. The mathematics below is valid for this paper; no adoption conclusion is drawn in this
module.

The source is numerical (Bogoliubov–de Gennes spectra and time evolution); its analytic
content used here is the effective-particle statement that a ring of negative effective mass
`M < 0` sitting at a maximum of its free energy `F(R)` is dynamically stable.

Result (`negative_mass_at_maximum_oscillates`): for `M·R̈ = −F'(R)` linearized at `R₀`,
`δR̈ = −(F''(R₀)/M) δR`. With `F''(R₀) < 0` and `M < 0` the restoring frequency
`ω² = F''/M` is positive. This is a stability *at an energy maximum*: it rules out reading
"energy minimum ⇔ stability" as an unconditional criterion. The repository uses this as a
limiting counterexample for WCT statements that equate stable confinement with
minimal energy; it is not evidence of adoption.
-/

namespace External.Adoption.RingSolitonNegativeMass

theorem negative_mass_at_maximum_oscillates (M F2 : ℝ) (hM : M < 0) (hF : F2 < 0) :
    0 < F2 / M := div_pos_of_neg_of_neg hF hM

/-- With positive mass the same maximum is unstable. -/
theorem positive_mass_at_maximum_unstable (M F2 : ℝ) (hM : 0 < M) (hF : F2 < 0) :
    F2 / M < 0 := div_neg_of_neg_of_pos hF hM

end External.Adoption.RingSolitonNegativeMass
```

## `External/Adoption/RingSuperfluidKinetic.lean` (97 lines)

```lean
import Mathlib

/-! # M. O. C. Pires, "Phase-space origin of superfluid stability in ring Bose–Einstein
condensates", arXiv 2604.12030 v1 (13 Apr 2026); published Eur. Phys. J. D (online
2026-09-18), doi 10.1140/epjd/s10053-026-01252-6

Identity: the inventory record's permanent identifier is the journal DOI
`10.1140/epjd/s10053-026-01252-6` (inventory internal id 21; displayed physics ledger rank 20;
requested case #20 of the original fifteen). The journal text is not reachable from this
environment; the arXiv preprint 2604.12030 v1 (same author and title, matched via Crossref) was
read in full. Statements below are about the preprint. Inventory related claim:
WCT-CORE-001. No adoption conclusion is drawn in this module.

Source equations (preprint v1): eq. (1) ring GP equation; eq. (4) `v_ℓ = ħℓ/(mR)`;
eq. (8) Vlasov form `∂_t W + v_ℓ ∂_θ W − (∂_θ V) Δ_ℓ W = 0`; eq. (10)
`Δ_ℓ W = [W(ℓ+1) − W(ℓ−1)]/2`; eq. (21)
`1 − (gqn₀/2)[1/(ω − qv_{ℓ₀+1}) − 1/(ω − qv_{ℓ₀−1})] = 0`; eqs. (22)–(25) smooth limit
`(ω − qv_{ℓ₀})² = c_s²q²`, `c_s² = gn₀/m`; eq. (28) resonance `v_ℓ = v_{ℓ₀} ± c_s`.

Results (write `Ω = ω − qv_{ℓ₀}`, `δ = qΔv`, `Δv = ħ/(mR)`, `G = gqn₀`):
* `discrete_dispersion_closed_form`: eq. (21) is equivalent to `Ω² = δ² + Gδ`. It is solvable
  in closed form, and the paper does not solve it.
* `discrete_modes_real`: for `δ > 0`, `G ≥ 0` both roots are real; no complex (damped) root
  exists in the discrete ring. This is a sharper form of the paper's suppression claim.
* `smooth_limit_drops_free_term`: the closed form differs from the smooth-limit result
  `Ω² = Gδ` by the term `δ²`, which vanishes only for `δ = 0`. In units `ħ = m = R = 1`,
  `Gδ = gn₀q² = c_s²q²`. Outside those units, eq. (8) is dimensionally inconsistent, since
  `v_ℓ ∂_θ` has units of velocity, not frequency. The paper states `c_s² = gn₀/m` with
  dimensions but does not state the units in which (8) and (24) hold.
* `resonance_independent_of_flow`: if `c_s = NΔv` for an integer `N`, eq. (28) has the integer
  solution `ℓ = ℓ₀ + N` for every flow `ℓ₀`. The threshold `v_{ℓ₀} < c_s` is therefore not a
  consequence of (28) alone; it needs the support of `W₀`, as the paper says in words
  ("physically accessible region").

Comparison with WCT CORE-001 (GoR 2025-04-23, "Confinement and Quantization": box modes
`k_n = nπ/L`). Both quantizations are textbook boundary-condition statements:
* `ring_winding_quantized`: single-valuedness on a ring, `e^{2πiℓ} = 1 ⇔ ℓ ∈ ℤ`.
* `box_quantization`: Dirichlet box, `sin(kL) = 0 ⇔ kL ∈ πℤ`.
Neither is specific to WCT or to the external paper.
-/

namespace External.Adoption.RingSuperfluidKinetic

/-- Eq. (21) ⇔ `Ω² = δ² + Gδ` (away from the poles `Ω = ±δ`). -/
theorem discrete_dispersion_closed_form (G Ω δ : ℝ) (h1 : Ω - δ ≠ 0) (h2 : Ω + δ ≠ 0) :
    1 - G / 2 * (1 / (Ω - δ) - 1 / (Ω + δ)) = 0 ↔ Ω ^ 2 = δ ^ 2 + G * δ := by
  have key : 1 - G / 2 * (1 / (Ω - δ) - 1 / (Ω + δ))
      = (Ω ^ 2 - (δ ^ 2 + G * δ)) / ((Ω - δ) * (Ω + δ)) := by
    field_simp; ring
  rw [key, div_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (mul_ne_zero h1 h2)
  · intro h; exact Or.inl h

/-- For `δ > 0`, `G ≥ 0`, `Ω² = δ² + Gδ > 0`: both roots are real and nonzero. -/
theorem discrete_modes_real (G δ : ℝ) (hδ : 0 < δ) (hG : 0 ≤ G) : 0 < δ ^ 2 + G * δ := by
  have : 0 ≤ G * δ := mul_nonneg hG hδ.le
  nlinarith [sq_pos_of_pos hδ]

/-- The discrete and smooth-limit dispersions agree only for `δ = 0`. -/
theorem smooth_limit_drops_free_term (G δ : ℝ) : δ ^ 2 + G * δ = G * δ ↔ δ = 0 := by
  constructor
  · intro h
    have : δ ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  · rintro rfl; ring

/-- If `c_s = N Δv`, eq. (28) (`+` branch) has the integer solution `ℓ = ℓ₀ + N` for every
flow `ℓ₀`. -/
theorem resonance_independent_of_flow (dv : ℝ) (N : ℤ) (ℓ0 : ℤ) :
    ∃ ℓ : ℤ, (ℓ : ℝ) * dv = (ℓ0 : ℝ) * dv + (N : ℝ) * dv :=
  ⟨ℓ0 + N, by push_cast; ring⟩

/-- Single-valuedness on the ring: `e^{2πiℓ} = 1 ⇔ ℓ ∈ ℤ`. -/
theorem ring_winding_quantized (ℓ : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * ℓ) = 1 ↔ ∃ n : ℤ, ℓ = n := by
  rw [Complex.exp_eq_one_iff]
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have : (ℓ : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ hne
      rw [hn]; ring
    exact_mod_cast this
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

/-- Dirichlet box (GoR "Confinement and Quantization"): `sin(kL) = 0 ⇔ kL ∈ πℤ`. -/
theorem box_quantization (k L : ℝ) :
    Real.sin (k * L) = 0 ↔ ∃ n : ℤ, (n : ℝ) * Real.pi = k * L :=
  Real.sin_eq_zero_iff

end External.Adoption.RingSuperfluidKinetic
```

## `External/Adoption/SpacetimeEvents.lean` (72 lines)

```lean
import Mathlib
import WCT.Formalized.PhaseFluxField

/-! # Y. Pan, G. Chen, "Generation and manipulation of multipole and vortex
events in (1+1)-dimensional spacetime", arXiv 2608.00618 v1 (Aug 2026)

Identity (reconciled 2026-12-15): permanent identifier `10.48550/arXiv.2608.00618`;
inventory internal id 19; displayed physics ledger rank 18. The fifth pass filed this paper
as requested case #19; that was an identity error (requested #19 is a different paper; see
`Papers/IdentityReconciliation.md`). The mathematics below is valid for this paper; no
adoption conclusion is drawn in this module.

Source equations (full v1 text read): eq. (1) `(1 − ∂ₜₜ)(1 − ∂ₓₓ)ψ − 4|ψ|²ψ = 0`;
eq. (2) `λ(kₓ,kₜ) = (1 + kₓ²)(1 + kₜ²) ≥ 1`; eq. (3)
`S[ψ] = ∫(|ψ|² + |ψₓ|² + |ψₜ|² + |ψₓₜ|² − 2|ψ|⁴)`; fundamental solution `sech x · sech t`.

Results:
* `one_minus_dxx_sech`: `(1 − ∂ₓₓ) sech = 2 sech³`. Since the operator is a product of a
  pure-`x` and a pure-`t` factor, `sech_product_solves` gives `4 (sech x sech t)³`, so
  `ψ = sech x sech t` solves eq. (1) (the paper's statement is correct).
* `symbol_ge_one`: eq. (2).
* `reduced_action`: for `ψ = A φ` with `L = ∫(…quadratic…)`, `N = ∫|φ|⁴`, the reduced
  action `sL − 2s²N` (`s = A²`) is stationary at `s = L/(4N)`.
* `not_swift_hohenberg_symbol`: the PFF/Swift–Hohenberg symbol
  `c(−r − a|k|² + b|k|⁴)` (`|k|² = kₓ² + kₜ²`) never equals eq. (2): the mixed term
  `kₓ²kₜ²` is not a function of `|k|²`. Structural overlap is limited to the generic
  "gapped linear operator + Kerr term" pattern.
-/

namespace External.Adoption.SpacetimeEvents

open Real WCT.Formalized.PhaseFluxField

theorem one_minus_dxx_sech (x : ℝ) :
    (cosh x)⁻¹ - deriv (deriv (fun x => (cosh x)⁻¹)) x = 2 * ((cosh x)⁻¹) ^ 3 := by
  rw [second_deriv_sech]
  have hc : cosh x ≠ 0 := (cosh_pos x).ne'
  field_simp
  ring

theorem sech_product_solves (x t : ℝ) :
    ((cosh t)⁻¹ - deriv (deriv (fun x => (cosh x)⁻¹)) t) *
      ((cosh x)⁻¹ - deriv (deriv (fun x => (cosh x)⁻¹)) x)
      = 4 * ((cosh x)⁻¹ * (cosh t)⁻¹) ^ 3 := by
  rw [one_minus_dxx_sech, one_minus_dxx_sech]; ring

theorem symbol_ge_one (kx kt : ℝ) : 1 ≤ (1 + kx ^ 2) * (1 + kt ^ 2) := by
  nlinarith [sq_nonneg kx, sq_nonneg kt, mul_nonneg (sq_nonneg kx) (sq_nonneg kt)]

theorem reduced_action (L N : ℝ) (hN : N ≠ 0) :
    deriv (fun s : ℝ => s * L - 2 * (s * s) * N) (L / (4 * N)) = 0 := by
  have h1 := (hasDerivAt_id (L / (4 * N))).mul_const L
  have h2 := (((hasDerivAt_id (L / (4 * N))).mul (hasDerivAt_id (L / (4 * N)))).const_mul
    (2 : ℝ)).mul_const N
  have h := h1.sub h2
  simp only [id] at h
  rw [h.deriv]
  first | (field_simp; done) | (field_simp; ring)

theorem not_swift_hohenberg_symbol :
    ¬ ∃ r a b c : ℝ, ∀ kx kt : ℝ,
      c * (-r - a * (kx ^ 2 + kt ^ 2) + b * (kx ^ 2 + kt ^ 2) ^ 2)
        = (1 + kx ^ 2) * (1 + kt ^ 2) := by
  rintro ⟨r, a, b, c, h⟩
  have h00 := h 0 0
  have h10 := h 1 0
  have h11 := h 1 1
  have h20 := h 2 0
  ring_nf at h00 h10 h11 h20
  linarith

end External.Adoption.SpacetimeEvents
```

## `External/Adoption/StripeSolitonBending.lean` (67 lines)

```lean
import Mathlib

/-! # K. Mukherjee and H. Saito, "Self-Organized Stabilization of Straight Dark Solitons in
Stripe Supersolids", arXiv 2606.25687 v1 (24 Jun 2026)

Identity: permanent identifier `10.48550/arXiv.2606.25687`; inventory internal id 18;
displayed physics ledger rank 17 (requested case #17 of the original fifteen). Inventory
related claim: WCT-PFF-001. No adoption conclusion is drawn in this module.

Source equations (full v1 text read, including the Supplemental Material appended to it):
eq. (1) bending energy `ΔE = A² L_x Γ(k)` for the displacement `u(x) = A sin(kx)`;
eq. (2) `Γ(k) = σ₂k² + σ₄k⁴ + O(k⁶)`; SM eq. (12) `δn = −u ∂_y n₀ + (u²/2) ∂²_y n₀`;
SM eq. (14) `∫_{−L/2}^{L/2} u² dx = (A²L/2)(1 − sin(kL)/(kL))`; SM eqs. (26)–(29) contact
bending cost `ΔE_c = 0`; SM eqs. (30)–(34) LHY bending cost `ΔE_LHY = 0`.

Results:
* `sin_sq_integral`: SM eq. (14) is correct.
* `local_energy_shift_invariant`: for any local energy density `F(n)`, the `y`-integral of a
  rigidly shifted profile `n₀(y − u)` equals that of `n₀`. The contact and LHY bending costs
  therefore vanish exactly at every order in `u` (for a rigid local shift on the whole line),
  which confirms SM eqs. (29) and (34) and shows that the second-order cancellations found
  there are consequences of translation invariance.
* `positive_stiffness_no_band`: with `σ₂ > 0` and `σ₄ ≥ 0`, `Γ(k) > 0` for every `k ≠ 0`.

Comparison with WCT PFF-001 (PFF eq. (8), growth symbol `r + a k² − b k⁴`): writing
`−Γ(k) = −σ₂k² − σ₄k⁴` as a PFF symbol gives `r = 0`, `a = −σ₂ < 0`, `b = σ₄`. PFF's band
requires `a > 0` (`WCT.Formalized.PhaseFluxField.pff_unstable_iff`). The paper's stability
result is the absence of any positive-growth band, the opposite regime to the PFF band design.
The finite-k stripe order of dipolar condensates (roton softening, Santos, Shlyapnikov,
Lewenstein 2003) predates WCT and is cited by the paper's references [34–38].
-/

namespace External.Adoption.StripeSolitonBending

open Real

/-- SM eq. (14): `∫_{−L/2}^{L/2} (A sin(kx))² dx = (A²L/2)(1 − sin(kL)/(kL))`. -/
theorem sin_sq_integral (A k L : ℝ) (hk : k ≠ 0) :
    ∫ x in (-L / 2)..(L / 2), (A * sin (k * x)) ^ 2
      = A ^ 2 * L / 2 * (1 - sin (k * L) / (k * L)) := by
  by_cases hL : L = 0
  · subst hL; simp
  have h1 := intervalIntegral.integral_comp_mul_left (f := fun x => sin x ^ 2)
    (a := -L / 2) (b := L / 2) hk
  beta_reduce at h1
  have hm : k * (-L / 2) = -(k * (L / 2)) := by ring
  have hs : sin (k * L) = 2 * sin (k * (L / 2)) * cos (k * (L / 2)) := by
    rw [← sin_two_mul]; ring_nf
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_const_mul, h1, smul_eq_mul, integral_sin_sq, hm, sin_neg,
    cos_neg, hs]
  field_simp
  ring

/-- Any local energy `∫ F(n(y)) dy` is unchanged by a rigid shift `n₀(y) ↦ n₀(y − u)`. -/
theorem local_energy_shift_invariant (F n0 : ℝ → ℝ) (u : ℝ) :
    ∫ y, F (n0 (y - u)) = ∫ y, F (n0 y) :=
  MeasureTheory.integral_sub_right_eq_self (fun y => F (n0 y)) u

/-- Eq. (2) with `σ₂ > 0`, `σ₄ ≥ 0`: the bending cost is positive for every `k ≠ 0`. -/
theorem positive_stiffness_no_band (s2 s4 k : ℝ) (h2 : 0 < s2) (h4 : 0 ≤ s4) (hk : k ≠ 0) :
    0 < s2 * k ^ 2 + s4 * k ^ 4 := by
  have hk2 : 0 < k ^ 2 := by positivity
  have : 0 ≤ s4 * k ^ 4 := by positivity
  nlinarith [mul_pos h2 hk2]

end External.Adoption.StripeSolitonBending
```

## `External/Adoption/SurfaceNematicMass.lean` (93 lines)

```lean
import Mathlib

/-! # J. A. Santiago and F. Monroy, "Mass Generation from Embedding Geometry in Surface
Nematics", arXiv 2605.19183 v1 (18 May 2026)

Identity: permanent identifier `10.48550/arXiv.2605.19183`; inventory internal id 29;
displayed physics ledger rank 28 (requested case #28 of the original fifteen). Inventory
related claim: MASS-002. No adoption conclusion is drawn in this module.

Source equations (full v1 text read): eq. (5) `(−∇² + m²(x)) χₙ = ρ`; eq. (6)
`m² = K² − 2K_G = K_ab K^ab` "where K and K_G are the local mean and Gaussian curvatures";
eq. (7) `ρ = 2π Σ qᵢ δ_S − K_G`; eq. (18) cylinder `m² = 1/R²`; eq. (19) cylinder propagator
`G ∼ e^{−|s−s′|/R}/(4π)`; eq. (20) sphere `K_G = 1/R²`, `m² = 2/R²`.

Results:
* `mass_identity_trace`: with `K = k₁ + k₂` (trace of the shape operator) eq. (6) holds:
  `K² − 2K_G = k₁² + k₂²`.
* `mass_identity_fails_for_average` (convention error): with the averaged mean curvature
  `H = (k₁ + k₂)/2` the identity is false (cylinder `R = 1`). Eq. (6) therefore needs the trace
  convention; the paper's words "mean curvature" are inconsistent with (6), (18) and (20) unless
  "mean" means trace. The sphere under the average convention would give `m² = −1/R² < 0`
  (`sphere_average_convention_negative`).
* `cylinder_mass`, `sphere_mass`: eqs. (18) and (20).
* `yukawa_solves`: `e^{−m s}` solves `f'' = m² f`, the homogeneous 1-D form of (5).
* `cylinder_propagator_prefactor`: the zero-angular-mode Green function on a cylinder of
  circumference `2πR` is `e^{−m|s|}/(2m · 2πR)`; with `m = 1/R` its prefactor is `1/(4π)`,
  confirming eq. (19).

Comparison with WCT (MASS-002, Reyes 2025-11-14, eqs. (3.2)–(3.3), (11.2)): the WCT
geometric scalar of a curve is `σ = √(κ² + τ²)` (Frenet curvature and torsion) and the rest
energy is `E = ħc⟨σ⟩_w`, linear in `σ`. The external mass is `m = √(k₁² + k₂²)` built from
the two principal curvatures of a surface.
Both are root sums of squares of two geometric invariants; that is a shared algebraic form,
nothing more (not stated as a theorem because it carries no content beyond the definitions).
* `no_universal_constant_relating_sigma_and_mass`: the matching that sends a circle of radius
  `R` (`κ = 1/R, τ = 0`) to the cylinder of the same radius gives `m² = σ²`, but the sphere
  (`m² = 2/R²`) has no curve counterpart with the same ratio. No single constant `c` satisfies
  `m² = c σ²` on both benchmark geometries under the matching circle ↦ cylinder, circle ↦ sphere.
-/

namespace External.Adoption.SurfaceNematicMass

/-- Eq. (6) with the trace convention `K = k₁ + k₂`, `K_G = k₁ k₂`. -/
theorem mass_identity_trace (k1 k2 : ℝ) :
    (k1 + k2) ^ 2 - 2 * (k1 * k2) = k1 ^ 2 + k2 ^ 2 := by ring

/-- With the averaged mean curvature `(k₁ + k₂)/2`, eq. (6) fails (cylinder, `R = 1`). -/
theorem mass_identity_fails_for_average :
    ∃ k1 k2 : ℝ, ((k1 + k2) / 2) ^ 2 - 2 * (k1 * k2) ≠ k1 ^ 2 + k2 ^ 2 :=
  ⟨1, 0, by norm_num⟩

/-- Under the averaged convention the sphere's "mass squared" is negative. -/
theorem sphere_average_convention_negative (R : ℝ) :
    ((1 / R + 1 / R) / 2) ^ 2 - 2 * (1 / R * (1 / R)) = -(1 / R ^ 2) := by
  ring

/-- Eq. (18): cylinder, principal curvatures `1/R` and `0`. -/
theorem cylinder_mass (R : ℝ) : (1 / R) ^ 2 + 0 ^ 2 = 1 / R ^ 2 := by ring

/-- Eq. (20): sphere, principal curvatures `1/R`, `1/R`. -/
theorem sphere_mass (R : ℝ) :
    (1 / R) * (1 / R) = 1 / R ^ 2 ∧ (1 / R) ^ 2 + (1 / R) ^ 2 = 2 / R ^ 2 := by
  constructor <;> ring

/-- `e^{−m s}` solves the homogeneous one-dimensional form of eq. (5). -/
theorem yukawa_solves (m s : ℝ) :
    HasDerivAt (fun x => -m * Real.exp (-m * x)) (m ^ 2 * Real.exp (-m * s)) s ∧
    HasDerivAt (fun x => Real.exp (-m * x)) (-m * Real.exp (-m * s)) s := by
  have h1 : HasDerivAt (fun x => -m * x) (-m) s := by
    simpa using (hasDerivAt_id s).const_mul (-m)
  have h2 := h1.exp
  refine ⟨?_, ?_⟩
  · have h3 := h2.const_mul (-m)
    convert h3 using 1; ring
  · convert h2 using 1; ring

/-- Eq. (19): the zero-mode Green function prefactor `1/(2m · 2πR)` at `m = 1/R` is `1/(4π)`. -/
theorem cylinder_propagator_prefactor (R : ℝ) (hR : R ≠ 0) :
    1 / (2 * (1 / R) * (2 * Real.pi * R)) = 1 / (4 * Real.pi) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- No constant `c` makes `m² = c σ²` hold for both the cylinder and the sphere of radius
`R ≠ 0`, when each is matched with the circle of radius `R` (`σ² = 1/R²`). -/
theorem no_universal_constant_relating_sigma_and_mass (R : ℝ) (hR : R ≠ 0) :
    ¬ ∃ c : ℝ, 1 / R ^ 2 = c * (1 / R ^ 2) ∧ 2 / R ^ 2 = c * (1 / R ^ 2) := by
  rintro ⟨c, h1, h2⟩
  have hR2 : (0 : ℝ) < R ^ 2 := lt_of_le_of_ne (sq_nonneg R) (Ne.symm (pow_ne_zero 2 hR))
  have hpos : (0 : ℝ) < 1 / R ^ 2 := one_div_pos.mpr hR2
  have h3 : (2 : ℝ) / R ^ 2 = 2 * (1 / R ^ 2) := by ring
  linarith

end External.Adoption.SurfaceNematicMass
```

## `External/Adoption/TorsionGaugeWaveguide.lean` (79 lines)

```lean
import Mathlib

/-! # X.-Y. Hou, X. Gao, H. Guo, "Torsion-induced gauge structure in curved quantum
waveguides", arXiv 2606.03725 v1 (2 Jun 2026), v2 (2 Sep 2026); Phys. Rev. A 114, 022216,
doi 10.1103/sr2d-dlh6

Identity: permanent identifier `10.48550/arXiv.2606.03725` (journal version
`10.1103/sr2d-dlh6`); inventory internal id 12; displayed physics ledger rank 11 (requested case
#11 of the original fifteen). Inventory related claim: WCT-MASS-002. No adoption conclusion is
drawn in this module.

Source equations (full v1 and v2 text read; the equations below are the same in both):
eq. (1) Frenet–Serret; eq. (7) normal-bundle connection `ω = −iτσ_y ds`; eq. (16) scalar
thin-layer Hamiltonian `−(ħ²/2m)∂²_s − ħ²κ²/(8m)` (da Costa); eq. (28) `A_s = ħτσ_y`;
eq. (31) `H_eff = (1/2m)(−iħ∂_s − A_s)² − ħ²κ²/(8m)`; eqs. (33)–(34) the helix
`r(s) = (R cos(s/ρ), R sin(s/ρ), Ps/(2πρ))`, `ρ = √(R² + (P/2π)²)`, `κ = R/ρ²`,
`τ = (P/2π)/ρ²`; eq. (37) `E_±(k) = (ħ²/2m)(k ∓ τ)² − ħ²κ²/(8m)`.

Results (units `ħ²/2m = 1`, so `ħ²κ²/8m = κ²/4`):
* `helix_unit_speed`, `helix_sigma`: the helix (33) is unit speed, and
  `κ² + τ² = 1/ρ²`.
* `branch_minimum`: `E_+(k) = (k − τ)² − κ²/4` is minimized at `k = τ`, with value `−κ²/4`.

Comparison with WCT MASS-002 (Reyes, "Rest Energy from Density-Weighted Loop Curvature",
2025-11-14, eqs. (3.2)–(3.3), (11.2)): the WCT scalar of a curve is `σ = √(κ² + τ²)` and under
lock the phase gradient is `∂_sφ = σ + α/w`, giving `k_eff = ⟨σ⟩_w`. For the helix, `σ = 1/ρ`.
* `ground_energy_not_function_of_sigma`: the minimal branch energy `−κ²/4` is not a function of
  `σ`; two curves with equal `σ` (`(κ,τ) = (1,0)` and `(0,1)`) have different minima.
* `locked_wavenumber_is_torsion`: the external minimizing wavenumber is `τ`; it equals WCT's
  `σ = √(κ²+τ²)` (for `τ ≥ 0`) iff `κ = 0`. The two frameworks assign different geometric
  wavenumbers to the same curve whenever it bends.
Both papers build on the Frenet pair `(κ, τ)`, which is pre-WCT differential geometry
(Frenet 1847, Serret 1851); the thin-layer potential is da Costa (1981), cited by the paper.
-/

namespace External.Adoption.TorsionGaugeWaveguide

/-- Eq. (33) is unit speed: `(R/ρ)² + (c/ρ)² = 1` with `c = P/2π`, `ρ² = R² + c²`. -/
theorem helix_unit_speed (R c ρ : ℝ) (hρ : ρ ≠ 0) (h : ρ ^ 2 = R ^ 2 + c ^ 2) :
    (R / ρ) ^ 2 + (c / ρ) ^ 2 = 1 := by
  rw [div_pow, div_pow, ← add_div, ← h]
  exact div_self (pow_ne_zero 2 hρ)

/-- Eq. (34): `κ² + τ² = 1/ρ²` for the helix. -/
theorem helix_sigma (R c ρ : ℝ) (hρ : ρ ≠ 0) (h : ρ ^ 2 = R ^ 2 + c ^ 2) :
    (R / ρ ^ 2) ^ 2 + (c / ρ ^ 2) ^ 2 = 1 / ρ ^ 2 := by
  have h2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
  rw [div_pow, div_pow, ← add_div, ← h]
  field_simp
  ring

/-- Eq. (37), upper branch: `(k − τ)² − κ²/4 ≥ −κ²/4`, with equality at `k = τ`. -/
theorem branch_minimum (κ τ k : ℝ) :
    (τ - τ) ^ 2 - κ ^ 2 / 4 = -(κ ^ 2 / 4) ∧ -(κ ^ 2 / 4) ≤ (k - τ) ^ 2 - κ ^ 2 / 4 := by
  constructor
  · ring
  · nlinarith [sq_nonneg (k - τ)]

/-- The minimal branch energy is not a function of `σ² = κ² + τ²`. -/
theorem ground_energy_not_function_of_sigma :
    ∃ κ₁ τ₁ κ₂ τ₂ : ℝ, κ₁ ^ 2 + τ₁ ^ 2 = κ₂ ^ 2 + τ₂ ^ 2 ∧
      -(κ₁ ^ 2 / 4) ≠ -(κ₂ ^ 2 / 4) :=
  ⟨1, 0, 0, 1, by norm_num, by norm_num⟩

/-- The external locked wavenumber `τ` equals WCT's `σ = √(κ² + τ²)` iff `κ = 0`
(for `τ ≥ 0`). -/
theorem locked_wavenumber_is_torsion (κ τ : ℝ) (hτ : 0 ≤ τ) :
    τ = Real.sqrt (κ ^ 2 + τ ^ 2) ↔ κ = 0 := by
  constructor
  · intro h
    have h2 : τ ^ 2 = κ ^ 2 + τ ^ 2 := by
      conv_lhs => rw [h]
      exact Real.sq_sqrt (by positivity)
    have : κ ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  · rintro rfl
    simp [Real.sqrt_sq hτ, abs_of_nonneg hτ]

end External.Adoption.TorsionGaugeWaveguide
```

## `External/Authentication/RawCurveFingerprints.lean` (126 lines)

```lean
import Mathlib

/-! WCT-01: Raw-Curve Quantum Fingerprints: A Mahalanobis Authentication Framework with Drift Early Warning and Adversarial Detection
Source: https://doi.org/10.48550/arXiv.2606.11644
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-01.md for the exact research obligation.
Fourth pass (source-verified, arXiv 2606.11644v1): these are reduced statistics (scalar and full-covariance Mahalanobis). The source's own formulas (whitening, confidence score, App. C-A expectation, App. C-B monotonicity and device numbers) are in `RawCurveFingerprintsSource`.
-/

namespace External.Authentication.RawCurveFingerprints

noncomputable def scalarScore (x μ precision : ℝ) : ℝ := precision * (x - μ)^2

theorem scalarScore_nonneg (x μ p : ℝ) (hp : 0 ≤ p) : 0 ≤ scalarScore x μ p := by
  unfold scalarScore
  exact mul_nonneg hp (sq_nonneg _)

open BigOperators

/-- Diagonal precision-matrix specialization of squared Mahalanobis distance. -/
noncomputable def diagonalDistance {n : ℕ} (x μ p : Fin n → ℝ) : ℝ :=
  ∑ i, p i * (x i - μ i)^2

theorem diagonal_nonnegative {n : ℕ} (x μ p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) : 0 ≤ diagonalDistance x μ p := by
  unfold diagonalDistance
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (sq_nonneg _))

theorem scalar_translation_invariant (x μ p c : ℝ) :
    scalarScore (x+c) (μ+c) p = scalarScore x μ p := by
  unfold scalarScore
  ring

/-- Squared-distance ratio with affine noise variance, as in the
paper's trace-of-inverse-covariance sensitivity analysis. This is the
algebra of the approximation, not an identity for expected square roots. -/
noncomputable def varianceRatio (a b c d t : ℝ) : ℝ := (a+b*t)/(c+d*t)

theorem variance_ratio_increases (a b c d t u : ℝ)
    (ht : 0 < c+d*t) (hu : 0 < c+d*u)
    (hdet : 0 < b*c-a*d) (htu : t < u) :
    varianceRatio a b c d t < varianceRatio a b c d u := by
  unfold varianceRatio
  apply (div_lt_div_iff₀ ht hu).2
  have hp := mul_pos hdet (sub_pos.mpr htu)
  nlinarith only [hp]


/-! ## Full-covariance squared Mahalanobis distance

`d²(x; μ, C) = (x-μ)ᵀ C⁻¹ (x-μ)`. Proved: affine equivariance under any
invertible change of measurement coordinates (`y = A x + c`, `C ↦ A C Aᵀ`),
positivity and identifiability for positive-definite `C`, and reduction to the
diagonal score. These are the exact algebraic facts underlying a Mahalanobis
authentication score; the chi-square law of `d²` under a Gaussian model and
the paper's thresholds/datasets are not formalised. -/

open Matrix

variable {n : ℕ}

noncomputable def mahalanobisSq (C : Matrix (Fin n) (Fin n) ℝ) (μ x : Fin n → ℝ) : ℝ :=
  (x - μ) ⬝ᵥ (C⁻¹ *ᵥ (x - μ))

/-- Affine equivariance: the score is unchanged by any invertible affine
recalibration of the raw curve features. -/
theorem mahalanobis_affine_invariant (A C : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsUnit A.det) (c μ x : Fin n → ℝ) :
    mahalanobisSq (A * C * Aᵀ) (A *ᵥ μ + c) (A *ᵥ x + c) = mahalanobisSq C μ x := by
  unfold mahalanobisSq
  have hd : A *ᵥ x + c - (A *ᵥ μ + c) = A *ᵥ (x - μ) := by
    rw [mulVec_sub]; abel
  have hAt : IsUnit Aᵀ.det := by rw [det_transpose]; exact hA
  rw [hd]
  have hinv : (A * C * Aᵀ)⁻¹ = Aᵀ⁻¹ * (C⁻¹ * A⁻¹) := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  have hstep : (Aᵀ⁻¹ * (C⁻¹ * A⁻¹)) *ᵥ (A *ᵥ (x - μ)) = Aᵀ⁻¹ *ᵥ (C⁻¹ *ᵥ (x - μ)) := by
    rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hA,
      Matrix.mul_one, ← mulVec_mulVec]
  rw [hinv, hstep]
  calc (A *ᵥ (x - μ)) ⬝ᵥ (Aᵀ⁻¹ *ᵥ (C⁻¹ *ᵥ (x - μ)))
      = (((x - μ) ᵥ* Aᵀ) ᵥ* Aᵀ⁻¹) ⬝ᵥ (C⁻¹ *ᵥ (x - μ)) := by
        rw [dotProduct_mulVec, vecMul_transpose]
    _ = (x - μ) ⬝ᵥ (C⁻¹ *ᵥ (x - μ)) := by
        rw [vecMul_vecMul, mul_nonsing_inv _ hAt, vecMul_one]

theorem mahalanobis_translation_invariant (C : Matrix (Fin n) (Fin n) ℝ) (c μ x : Fin n → ℝ) :
    mahalanobisSq C (μ + c) (x + c) = mahalanobisSq C μ x := by
  unfold mahalanobisSq
  rw [show x + c - (μ + c) = x - μ by abel]

/-- Positivity and identifiability for a positive-definite covariance. -/
theorem mahalanobis_pos (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) (μ x : Fin n → ℝ)
    (hx : x ≠ μ) : 0 < mahalanobisSq C μ x := by
  have hinv := hC.inv
  have hne : x - μ ≠ 0 := sub_ne_zero.mpr hx
  have := hinv.2 (x - μ) hne
  simpa [mahalanobisSq, star_trivial] using this

theorem mahalanobis_self (C : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) :
    mahalanobisSq C μ μ = 0 := by
  simp [mahalanobisSq]

theorem mahalanobis_eq_zero_iff (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef)
    (μ x : Fin n → ℝ) : mahalanobisSq C μ x = 0 ↔ x = μ := by
  constructor
  · intro h
    by_contra hx
    exact (mahalanobis_pos C hC μ x hx).ne' h
  · intro h; rw [h]; exact mahalanobis_self C μ

/-- The diagonal score is the special case `C = diag (1/p)`. -/
theorem mahalanobis_diagonal (p μ x : Fin n → ℝ) (hp : ∀ i, p i ≠ 0) :
    mahalanobisSq (diagonal (fun i => 1 / p i)) μ x = diagonalDistance x μ p := by
  have hinv : (diagonal (fun i => 1 / p i))⁻¹ = diagonal p := by
    apply Matrix.inv_eq_left_inv
    have hfun : (fun i => p i * (1 / p i)) = fun _ => (1:ℝ) := by
      funext i; field_simp [hp i]
    rw [diagonal_mul_diagonal, hfun, diagonal_one]
  unfold mahalanobisSq diagonalDistance
  rw [hinv]
  simp only [dotProduct, mulVec_diagonal, Pi.sub_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

end External.Authentication.RawCurveFingerprints
```

## `External/Authentication/RawCurveFingerprintsSource.lean` (174 lines)

```lean
import Mathlib
import External.Authentication.RawCurveFingerprints

/-! WCT-01 source layer: "Raw-Curve Quantum Fingerprints: A Mahalanobis Authentication
Framework with Drift Early Warning and Adversarial Detection", arXiv:2606.11644v1
(arXiv dataset mirror).

Source mathematics checked here:
* Section III / Appendix B: D_M(z, μ_c) = √((z − μ_c)ᵀ Σ̂_c⁻¹ (z − μ_c)); the main text writes
  D_M with a square root, Appendix C writes D² for the quadratic form, and C_claimed uses the
  square-rooted distances. The whitening identity (Σ⁻¹ = LᵀL ⇒ D² = ‖L(z − μ)‖²) is proved;
* C_claimed = 1 − D_claimed/D_second, positive iff the claimed class is strictly nearest;
* Appendix C-A: E[R²] = D²(0) + σ² tr(Σ⁻¹) for noise with mean 0 and covariance σ²I,
  proved here for any probability space and any noise with those first two moments
  (Gaussianity and symmetry of Σ⁻¹ are not needed for this identity);
* Appendix C-B: d r²/d(σ²) = (bc − ad)/(c + dσ²)², with the three monotonicity cases,
  and the large-noise limit r² → b/d;
* the numerical statements for the three devices (Δ signs and the critical
  D_c(0) ≈ 14.65 for TianYan-287).

The step E[R] ≈ √E[R²] is an approximation (the paper gives the next Delta-method term
−Var/(8 E[R²]^{3/2}), which is correct and makes √E[R²] an upper bound by Jensen); it is
not formalised. Ledoit–Wolf estimation, PCA, data and attack experiments are not formalised. -/

namespace External.Authentication.RawCurveFingerprintsSource

open Matrix MeasureTheory Filter Topology

variable {d : ℕ}

/-! ### Whitening (Appendix B.1) -/

theorem whitening (L : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    x ⬝ᵥ ((Lᵀ * L) *ᵥ x) = (L *ᵥ x) ⬝ᵥ (L *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-! ### The confidence score -/

noncomputable def conf (Dc Ds : ℝ) : ℝ := 1 - Dc / Ds

theorem conf_pos_iff (Dc Ds : ℝ) (hs : 0 < Ds) : 0 < conf Dc Ds ↔ Dc < Ds := by
  unfold conf
  rw [sub_pos, div_lt_one hs]

/-! ### Appendix C-A: the exact expected squared distance -/

theorem expected_quadratic {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) (η : Ω → Fin d → ℝ) (σ : ℝ)
    (h1 : ∀ i, Integrable (fun ω => η ω i) P)
    (h2 : ∀ i j, Integrable (fun ω => η ω i * η ω j) P)
    (hm : ∀ i, ∫ ω, η ω i ∂P = 0)
    (hc : ∀ i j, ∫ ω, η ω i * η ω j ∂P = if i = j then σ^2 else 0) :
    ∫ ω, (u + η ω) ⬝ᵥ (A *ᵥ (u + η ω)) ∂P = u ⬝ᵥ (A *ᵥ u) + σ^2 * A.trace := by
  have expand : (fun ω => (u + η ω) ⬝ᵥ (A *ᵥ (u + η ω))) = fun ω => ∑ i, ∑ j,
      (u i * A i j * u j + u i * A i j * η ω j + A i j * u j * η ω i + A i j * (η ω i * η ω j)) := by
    funext ω
    simp only [dotProduct, mulVec, Pi.add_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have I12 : ∀ i j, Integrable (fun ω => u i * A i j * u j + u i * A i j * η ω j) P :=
    fun i j => (integrable_const _).add ((h1 j).const_mul _)
  have I123 : ∀ i j, Integrable
      (fun ω => u i * A i j * u j + u i * A i j * η ω j + A i j * u j * η ω i) P :=
    fun i j => (I12 i j).add ((h1 i).const_mul _)
  have I : ∀ i j, Integrable (fun ω => u i * A i j * u j + u i * A i j * η ω j
      + A i j * u j * η ω i + A i j * (η ω i * η ω j)) P :=
    fun i j => (I123 i j).add ((h2 i j).const_mul _)
  have term : ∀ i j, ∫ ω, (u i * A i j * u j + u i * A i j * η ω j + A i j * u j * η ω i
      + A i j * (η ω i * η ω j)) ∂P = u i * A i j * u j + A i j * (if i = j then σ^2 else 0) := by
    intro i j
    rw [integral_add (I123 i j) ((h2 i j).const_mul _), integral_add (I12 i j) ((h1 i).const_mul _),
      integral_add (integrable_const _) ((h1 j).const_mul _), integral_const, integral_const_mul,
      integral_const_mul, integral_const_mul, hm, hm, hc]
    simp
  rw [expand, integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => I i j))]
  rw [Finset.sum_congr rfl (fun i _ => integral_finset_sum _ (fun j _ => I i j))]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => term i j))]
  simp only [Finset.sum_add_distrib]
  congr 1
  · simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  · simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.trace,
      Matrix.diag, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)

/-! ### Appendix C-B: monotonicity of r²(σ) = (a + bσ²)/(c + dσ²) in t = σ² -/

noncomputable def r2 (a b c e t : ℝ) : ℝ := (a + b*t)/(c + e*t)

theorem r2_hasDerivAt (a b c e t : ℝ) (h : c + e*t ≠ 0) :
    HasDerivAt (r2 a b c e) ((b*c - a*e)/(c + e*t)^2) t := by
  have hn : HasDerivAt (fun t => a + b*t) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have hd : HasDerivAt (fun t => c + e*t) e t := by
    simpa using ((hasDerivAt_id t).const_mul e).const_add c
  have := hn.div hd h
  unfold r2
  convert this using 1
  ring

theorem r2_strictMono (a b c e : ℝ) (hc : 0 < c) (he : 0 ≤ e) (hΔ : 0 < b*c - a*e) :
    StrictMonoOn (r2 a b c e) (Set.Ici 0) := by
  intro s hs t ht hst
  have hs' : 0 < c + e*s := by have := mul_nonneg he (Set.mem_Ici.mp hs); linarith
  have ht' : 0 < c + e*t := by have := mul_nonneg he (Set.mem_Ici.mp ht); linarith
  have := External.Authentication.RawCurveFingerprints.variance_ratio_increases a b c e s t hs' ht' hΔ hst
  simpa [r2, External.Authentication.RawCurveFingerprints.varianceRatio] using this

theorem r2_strictAnti (a b c e : ℝ) (hc : 0 < c) (he : 0 ≤ e) (hΔ : b*c - a*e < 0) :
    StrictAntiOn (r2 a b c e) (Set.Ici 0) := by
  intro s hs t ht hst
  have hs' : 0 < c + e*s := by have := mul_nonneg he (Set.mem_Ici.mp hs); linarith
  have ht' : 0 < c + e*t := by have := mul_nonneg he (Set.mem_Ici.mp ht); linarith
  unfold r2
  rw [div_lt_div_iff₀ ht' hs']
  have hp := mul_pos (neg_pos.mpr hΔ) (sub_pos.mpr hst)
  nlinarith [hp]

theorem r2_const (a b c e t : ℝ) (hc : c ≠ 0) (ht : c + e*t ≠ 0) (hΔ : b*c - a*e = 0) :
    r2 a b c e t = a / c := by
  unfold r2
  rw [div_eq_div_iff ht hc]
  linear_combination t * hΔ

/-- Large-noise limit: r² → b/d, so Ĉ → 1 − √(b/d). -/
theorem r2_tendsto (a b c e : ℝ) (he : 0 < e) :
    Tendsto (r2 a b c e) atTop (𝓝 (b/e)) := by
  have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have cb : Tendsto (fun _ : ℝ => b) atTop (𝓝 b) := tendsto_const_nhds
  have ce : Tendsto (fun _ : ℝ => e) atTop (𝓝 e) := tendsto_const_nhds
  have hnum := cb.add (hinv.const_mul a)
  have hden := ce.add (hinv.const_mul c)
  have h := hnum.div hden (by simpa using he.ne')
  simp only [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht0 : t ≠ 0 := ht.ne'
  simp only [Pi.div_apply]
  unfold r2
  rw [show b + a * t⁻¹ = (a + b*t)/t by first | (field_simp; done) | (field_simp; ring),
    show e + c * t⁻¹ = (c + e*t)/t by first | (field_simp; done) | (field_simp; ring),
    div_div_div_cancel_right₀ ht0]

/-! ### The paper's numbers -/

/-- TianYan-176: Δ = 52.11·419.0 − 49.7·26.68 > 0. -/
theorem delta_176 : (0:ℝ) < 52.11 * 419.0 - 49.7 * 26.68 := by norm_num

/-- LQMS-3: Δ = 36.88·1490 − 49.8·26.68 > 0. -/
theorem delta_LQMS : (0:ℝ) < 36.88 * 1490 - 49.8 * 26.68 := by norm_num

/-- TianYan-287: the critical self-distance √((26.68/52.11)·419.0) lies in (14.64, 14.66). -/
theorem critical_287 :
    14.64 < Real.sqrt (26.68 / 52.11 * 419.0) ∧ Real.sqrt (26.68 / 52.11 * 419.0) < 14.66 := by
  constructor
  · rw [show (14.64:ℝ) = Real.sqrt (14.64^2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (14.66:ℝ) = Real.sqrt (14.66^2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- TianYan-287's asymptotic confidence 1 − √(26.68/52.11) is positive, as the text states. -/
theorem asymptote_287_pos : 0 < 1 - Real.sqrt (26.68 / 52.11) := by
  have : Real.sqrt (26.68 / 52.11) < 1 := by
    rw [Real.sqrt_lt' one_pos]; norm_num
  linarith

/-- TianYan-176's asymptotic confidence 1 − √(52.11/26.68) is negative: under the paper's
approximation its predicted confidence eventually turns negative, consistent with the reported
errors from σ = 2. -/
theorem asymptote_176_neg : 1 - Real.sqrt (52.11 / 26.68) < 0 := by
  have : 1 < Real.sqrt (52.11 / 26.68) := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  linarith

end External.Authentication.RawCurveFingerprintsSource
```

## `External/Curvature/QuantumWires.lean` (130 lines)

```lean
import Mathlib

/-! WCT-08: Curvature-induced bound states in quantum wires
Source: https://doi.org/10.1103/rt1z-yf5j
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-08.md for the exact research obligation.
Fourth pass (source-verified, arXiv 2604.01856v1): `smoothProxy κ = −κ²/4` is eq. (15) in units ħ²/2m = 1. The regularisation analysis (eq. (28) and Definition A.3) is in `QuantumWiresSource`.
-/

namespace External.Curvature.QuantumWires

noncomputable def smoothProxy (κ : ℝ) : ℝ := -(κ^2)/4

theorem proxy_nonpositive (κ : ℝ) : smoothProxy κ ≤ 0 := by
  unfold smoothProxy
  nlinarith [sq_nonneg κ]

/-- Smooth curvature proxy only. Singular distributional potentials in the
paper require a separate self-adjoint operator domain. -/
theorem curvature_proxy_strict (κ : ℝ) (hκ : κ ≠ 0) : smoothProxy κ < 0 := by
  unfold smoothProxy
  have hp : 0 < κ^2 := sq_pos_of_ne_zero hκ
  linarith

theorem curvature_proxy_even (κ : ℝ) : smoothProxy (-κ) = smoothProxy κ := by
  unfold smoothProxy
  ring


/-! ## Weak-coupling bound state below the continuum (lattice form)

The curvature-induced effective potential `-κ²/4` is attractive. On the
lattice `ℤ` (a discretisation of the arclength; the continuum operator domain
is not formalised) the free form `∑ (φ(n+1)-φ(n))²` is nonnegative, so the
continuum edge is `0`. We prove that *every* nonpositive potential supported in
`[-R,R]` with strictly negative total produces a finitely supported trial state
of negative energy: arbitrarily weak attraction binds in one dimension. By the
min–max principle (not formalised here) this places spectrum below the edge. -/

open BigOperators

/-- Tent trial state of half-width `L`. -/
noncomputable def tent (L : ℕ) (n : ℤ) : ℝ := max 0 ((L:ℝ) - |(n:ℝ)|)

/-- Lattice energy with kinetic window `[-L-1, L]` and potential window `[-R,R]`. -/
noncomputable def latticeEnergy (V : ℤ → ℝ) (R L : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc (-(L:ℤ)-1) L, (tent L (n+1) - tent L n)^2) +
    ∑ n ∈ Finset.Icc (-(R:ℤ)) R, V n * (tent L n)^2

theorem tent_lipschitz (L : ℕ) (n : ℤ) : |tent L (n+1) - tent L n| ≤ 1 := by
  unfold tent
  have h : |(|((n+1:ℤ):ℝ)| - |(n:ℝ)|)| ≤ 1 := by
    have := abs_abs_sub_abs_le_abs_sub (((n+1:ℤ):ℝ)) (n:ℝ)
    push_cast at this ⊢
    simpa using this
  have key : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := by
    intro a b
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha]
      rw [abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb]
      rw [abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_left hb]; simp
  calc |max 0 ((L:ℝ) - |((n+1:ℤ):ℝ)|) - max 0 ((L:ℝ) - |(n:ℝ)|)|
      ≤ |((L:ℝ) - |((n+1:ℤ):ℝ)|) - ((L:ℝ) - |(n:ℝ)|)| := key _ _
    _ = |(|((n+1:ℤ):ℝ)| - |(n:ℝ)|)| := by rw [← abs_neg]; ring_nf
    _ ≤ 1 := h

theorem kinetic_le (L : ℕ) :
    (∑ n ∈ Finset.Icc (-(L:ℤ)-1) L, (tent L (n+1) - tent L n)^2) ≤ 2*L+2 := by
  have hterm : ∀ n ∈ Finset.Icc (-(L:ℤ)-1) L, (tent L (n+1) - tent L n)^2 ≤ 1 := by
    intro n _
    have := tent_lipschitz L n
    have h0 := abs_nonneg (tent L (n+1) - tent L n)
    rw [← sq_abs]; nlinarith
  calc _ ≤ ∑ n ∈ Finset.Icc (-(L:ℤ)-1) L, (1:ℝ) := Finset.sum_le_sum hterm
    _ = 2*L+2 := by
      rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
      have : ((L:ℤ) + 1 - (-(L:ℤ)-1)).toNat = 2*L+2 := by omega
      rw [this]; push_cast; ring

theorem tent_ge (L R : ℕ) (n : ℤ) (hn : n ∈ Finset.Icc (-(R:ℤ)) R) :
    (L:ℝ) - R ≤ tent L n := by
  unfold tent
  rw [Finset.mem_Icc] at hn
  have : |(n:ℝ)| ≤ R := by
    rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
  exact le_max_of_le_right (by linarith)

/-- **Weak-coupling binding.** A nonpositive potential supported in `[-R,R]`
with negative total admits a trial state of strictly negative lattice energy. -/
theorem weak_coupling_bound_state (V : ℤ → ℝ) (R : ℕ)
    (hneg : ∀ n, V n ≤ 0)
    (htot : ∑ n ∈ Finset.Icc (-(R:ℤ)) R, V n < 0) :
    ∃ L : ℕ, latticeEnergy V R L < 0 := by
  set S := ∑ n ∈ Finset.Icc (-(R:ℤ)) R, V n with hS
  have hSneg : 0 < -S := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((2*(R:ℝ)+4)/(-S) + 1)
  have hk1 : (1:ℝ) < k := by
    have : 0 ≤ (2*(R:ℝ)+4)/(-S) := by positivity
    linarith
  have hkS : 2*(R:ℝ)+4 < k*(-S) := by
    have := (div_lt_iff₀ hSneg).mp (by linarith : (2*(R:ℝ)+4)/(-S) < (k:ℝ))
    linarith
  refine ⟨R + k, ?_⟩
  unfold latticeEnergy
  have hkin := kinetic_le (R+k)
  have hpot : ∑ n ∈ Finset.Icc (-(R:ℤ)) R, V n * (tent (R+k) n)^2 ≤
      ((k:ℝ))^2 * S := by
    rw [hS, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have hge := tent_ge (R+k) R n hn
    push_cast at hge
    have hk0 : (0:ℝ) ≤ k := by positivity
    have : (k:ℝ)^2 ≤ (tent (R+k) n)^2 := by
      have : (k:ℝ) ≤ tent (R+k) n := by linarith
      exact pow_le_pow_left₀ hk0 this 2
    nlinarith [hneg n]
  push_cast at hkin
  have h2 : (k:ℝ)*(2*(R:ℝ)+4) < (k:ℝ)*(k*(-S)) :=
    mul_lt_mul_of_pos_left hkS (by linarith)
  have hR0 : (0:ℝ) ≤ R := by positivity
  have h3 : 0 ≤ ((k:ℝ)-1)*(2*R+2) := mul_nonneg (by linarith) (by linarith)
  have h4 : (k:ℝ)*(k*(-S)) = -((k:ℝ)^2*S) := by ring
  push_cast
  nlinarith [h2, hkin, hpot, h3, h4]

end External.Curvature.QuantumWires
```

## `External/Curvature/QuantumWiresSource.lean` (196 lines)

```lean
import Mathlib

/-! WCT-08 source layer: T. Bergmann, B. Schwager, J. Berakdar, "Curvature-induced
bound states in quantum wires", arXiv:2604.01856v1 (PDF sha256 prefix dead9fe3;
equations read from the rendered pages). Published as doi:10.1103/rt1z-yf5j
(the published version could not be retrieved and is not compared).

Units hbar²/(2m) = 1 throughout, so the geometric potential of eq. (15) is v = −κ²/4
and the constant hbar²K²/(8m) of eqs. (26), (28) is c = K²/4.

Source objects formalised here:
* eq. (15): V_geo = −hbar²κ²/(8m) is (hbar²/2m)·(−κ²/4) (`eq15_units`);
* eq. (25): K = (1−α)(π−θ)/(|a|^{1−α}+|b|^{1−α}) is exactly the total-turning
  condition ∫_J K|s|^{−α} ds = π − θ (`eq25_iff_total_turning`);
* eq. (28): the printed U_ε is discontinuous at s = 0 for ε ≠ 1
  (`printed_Ueps_not_continuous`), so it is not the classical antiderivative that
  Definition A.3 requires;
* Definition A.3(ii) for the example α = 1/2: every classical antiderivative
  u_ε of v_ε = −c/(|s|+ε) has odd part −2c(log(s+ε) − log ε)
  (`antiderivative_odd_part`). Its difference from the odd part of
  U_geo = −c·sgn(s)·log|s| + C (eq. 26) diverges to −∞ at every s > 0 as ε → 0
  (`odd_part_gap_diverges`).

Consequence (standard measure theory, not formalised here): L²(J) convergence
u_ε → U_geo would give a.e. convergence along a subsequence at both s and −s, which
contradicts the pointwise divergence. So the family (27)/(28) with α = 1/2 does not
satisfy Definition A.3(ii), contrary to the text's "It is easily verified that this
is an admissible regularization". The finite-part limit operator may still exist,
but the paper's numerics, which use eq. (15) with κ_ε, do not approximate it in
the sense of its Theorem A.2. -/

namespace External.Curvature.QuantumWiresSource

open Real intervalIntegral

theorem eq15_units (hbar m κ : ℝ) :
    hbar^2/(2*m) * (-(κ^2)/4) = -(hbar^2*κ^2)/(8*m) := by
  ring

/-- ∫₀^c s^{−α} ds = c^{1−α}/(1−α) for 0 < α < 1, c ≥ 0. -/
theorem right_piece (K α c : ℝ) (hα1 : α < 1) (hc : 0 ≤ c) :
    ∫ s in (0:ℝ)..c, K * |s|^(-α) = K * c^(1-α)/(1-α) := by
  have hcongr : Set.EqOn (fun s : ℝ => K * |s|^(-α)) (fun s => K * s^(-α)) (Set.uIcc 0 c) := by
    intro s hs
    rw [Set.uIcc_of_le hc] at hs
    simp only [abs_of_nonneg hs.1]
  rw [integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith))]
  have h1 : -α + 1 = 1 - α := by ring
  rw [h1, Real.zero_rpow (ne_of_gt (by linarith))]
  ring

/-- Total turning of the curve κ(s) = K|s|^{−α} over J = (a, b), with arc length
measured from the singular point in both directions (eq. 24 convention). -/
noncomputable def totalTurning (K α a b : ℝ) : ℝ :=
  (∫ s in a..0, K * |s|^(-α)) + ∫ s in (0:ℝ)..b, K * |s|^(-α)

theorem totalTurning_eq (K α a b : ℝ) (hα1 : α < 1) (ha : a ≤ 0) (hb : 0 ≤ b) :
    totalTurning K α a b = K * (|a|^(1-α) + |b|^(1-α)) / (1 - α) := by
  unfold totalTurning
  have hleft : ∫ s in a..0, K * |s|^(-α) = ∫ s in (0:ℝ)..(-a), K * |s|^(-α) := by
    have := intervalIntegral.integral_comp_neg (a := a) (b := 0) (fun s : ℝ => K * |s|^(-α))
    simp only [abs_neg, neg_zero] at this
    exact this
  rw [hleft, right_piece K α (-a) hα1 (by linarith), right_piece K α b hα1 hb,
    abs_of_nonpos ha, abs_of_nonneg hb]
  ring

/-- Eq. (25) is equivalent to the total-turning condition ∫ κ = π − θ. -/
theorem eq25_iff_total_turning (K α a b θ : ℝ) (hα1 : α < 1)
    (ha : a < 0) (hb : 0 < b) :
    K = (1 - α)*(Real.pi - θ)/(|a|^(1-α) + |b|^(1-α)) ↔ totalTurning K α a b = Real.pi - θ := by
  rw [totalTurning_eq K α a b hα1 ha.le hb.le]
  have hpa : 0 < |a|^(1-α) := Real.rpow_pos_of_pos (abs_pos.mpr ha.ne) _
  have hpb : 0 < |b|^(1-α) := Real.rpow_pos_of_pos (abs_pos.mpr hb.ne') _
  have hS : 0 < |a|^(1-α) + |b|^(1-α) := by linarith
  have h1 : (0:ℝ) < 1 - α := by linarith
  rw [eq_div_iff hS.ne', div_eq_iff h1.ne']
  constructor <;> intro h <;> linarith

/-- Printed eq. (28) primitive (units hbar²/2m = 1, c = K²/4). -/
noncomputable def printedU (c ε C s : ℝ) : ℝ := -c * Real.sign s * Real.log (|s| + ε) + C

theorem printedU_odd_part (c ε C s : ℝ) (hs : 0 < s) :
    printedU c ε C s - printedU c ε C (-s) = -2*c*Real.log (s + ε) := by
  unfold printedU
  rw [Real.sign_of_pos hs, Real.sign_of_neg (by linarith), abs_neg, abs_of_pos hs]
  ring

/-- The printed U_ε of eq. (28) has a jump −2c·log ε at s = 0, so it is not
continuous (hence not a classical antiderivative) unless c = 0 or ε = 1. -/
theorem printed_Ueps_not_continuous (c ε C : ℝ) (hc : c ≠ 0) (hε : 0 < ε) (hε1 : ε ≠ 1) :
    ¬ ContinuousAt (printedU c ε C) 0 := by
  intro hcont
  have hlogε : Real.log ε ≠ 0 := by
    intro h
    rcases Real.log_eq_zero.mp h with h' | h' | h'
    · linarith
    · exact hε1 h'
    · linarith
  -- s ↦ U(s) − U(−s) is continuous at 0 with value 0
  have hodd : ContinuousAt (fun s => printedU c ε C s - printedU c ε C (-s)) 0 := by
    apply hcont.sub
    have : ContinuousAt (fun s : ℝ => -s) 0 := continuous_neg.continuousAt
    have h0 : ContinuousAt (printedU c ε C) (-(0:ℝ)) := by simpa using hcont
    exact h0.comp this
  have t1 : Filter.Tendsto (fun s => printedU c ε C s - printedU c ε C (-s))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have := hodd.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    simpa using this
  have t2 : Filter.Tendsto (fun s => printedU c ε C s - printedU c ε C (-s))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-2*c*Real.log (0 + ε))) := by
    have hc2 : ContinuousAt (fun s : ℝ => -2*c*Real.log (s + ε)) 0 := by
      apply ContinuousAt.mul continuousAt_const
      apply ContinuousAt.log (by fun_prop)
      simp; exact hε.ne'
    have := hc2.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    apply this.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (printedU_odd_part c ε C s hs).symm
  have := tendsto_nhds_unique t1 t2
  rw [zero_add] at this
  have : c * Real.log ε = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact hc h
  · exact hlogε h

/-- Definition A.3: any classical antiderivative of v_ε = −c/(|s|+ε) on ℝ has odd
part −2c(log(s+ε) − log ε). -/
theorem antiderivative_odd_part (c ε : ℝ) (hε : 0 < ε) (F : ℝ → ℝ)
    (hF : ∀ t, HasDerivAt F (-c/(|t| + ε)) t) (s : ℝ) (hs : 0 ≤ s) :
    F s - F (-s) = -2*c*(Real.log (s + ε) - Real.log ε) := by
  have hpos : ∀ t : ℝ, |t| + ε ≠ 0 := fun t => by positivity
  have hcont : Continuous (fun t : ℝ => -c/(|t| + ε)) :=
    continuous_const.div (continuous_abs.add continuous_const) hpos
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => -c/(|t| + ε)) MeasureTheory.volume a b :=
    fun a b => hcont.intervalIntegrable a b
  have h1 : ∫ t in (-s)..s, -c/(|t| + ε) = F s - F (-s) :=
    integral_eq_sub_of_hasDerivAt (f' := fun t => -c/(|t| + ε)) (fun t _ => hF t) (hint _ _)
  have hsplit := integral_add_adjacent_intervals (hint (-s) 0) (hint 0 s)
  have hleft : ∫ t in (-s)..0, -c/(|t| + ε) = ∫ t in (0:ℝ)..s, -c/(|t| + ε) := by
    have := intervalIntegral.integral_comp_neg (a := -s) (b := 0) (fun t : ℝ => -c/(|t| + ε))
    simp only [abs_neg, neg_zero, neg_neg] at this
    exact this
  have hright : ∫ t in (0:ℝ)..s, -c/(|t| + ε) = -c*(Real.log (s + ε) - Real.log ε) := by
    have hcongr : Set.EqOn (fun t : ℝ => -c/(|t| + ε)) (fun t => -c * (t + ε)⁻¹) (Set.uIcc 0 s) := by
      intro t ht
      rw [Set.uIcc_of_le hs] at ht
      simp only [abs_of_nonneg ht.1, div_eq_mul_inv]
    have hshift := intervalIntegral.integral_comp_add_right (a := 0) (b := s) (fun t : ℝ => t⁻¹) ε
    simp only [zero_add] at hshift
    rw [integral_congr hcongr, intervalIntegral.integral_const_mul, hshift,
      integral_inv_of_pos hε (by linarith), Real.log_div (ne_of_gt (by linarith)) hε.ne']
  rw [← h1, ← hsplit, hleft, hright]
  ring

/-- Odd part of U_geo (eq. 26) at s > 0: −2c·log s. -/
noncomputable def Ugeo (c C s : ℝ) : ℝ := -c * Real.sign s * Real.log |s| + C

theorem Ugeo_odd_part (c C s : ℝ) (hs : 0 < s) :
    Ugeo c C s - Ugeo c C (-s) = -2*c*Real.log s := by
  unfold Ugeo
  rw [Real.sign_of_pos hs, Real.sign_of_neg (by linarith), abs_neg, abs_of_pos hs]
  ring

/-- For every family of classical antiderivatives F_ε of v_ε, the difference of odd
parts (F_ε − U_geo)(s) − (F_ε − U_geo)(−s) diverges to −∞ as ε → 0⁺, at every s > 0
and for every c > 0. -/
theorem odd_part_gap_diverges (c C s : ℝ) (hc : 0 < c) (hs : 0 < s)
    (F : ℝ → ℝ → ℝ) (hF : ∀ ε > 0, ∀ t, HasDerivAt (F ε) (-c/(|t| + ε)) t) :
    Filter.Tendsto (fun ε => (F ε s - Ugeo c C s) - (F ε (-s) - Ugeo c C (-s)))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
  have heq : ∀ ε > 0, (F ε s - Ugeo c C s) - (F ε (-s) - Ugeo c C (-s))
      = -2*c*Real.log (s + ε) + 2*c*Real.log s + 2*c*Real.log ε := by
    intro ε hε
    have h1 := antiderivative_odd_part c ε hε (F ε) (hF ε hε) s hs.le
    have h2 := Ugeo_odd_part c C s hs
    linear_combination h1 - h2
  have hlog : Filter.Tendsto Real.log (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
    Real.tendsto_log_nhdsGT_zero
  have hA : Filter.Tendsto (fun ε => 2*c*Real.log ε) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
    hlog.const_mul_atBot (by linarith)
  have hB : Filter.Tendsto (fun ε => -2*c*Real.log (s + ε) + 2*c*Real.log s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-2*c*Real.log (s + 0) + 2*c*Real.log s)) := by
    have : ContinuousAt (fun ε : ℝ => -2*c*Real.log (s + ε) + 2*c*Real.log s) 0 := by
      apply ContinuousAt.add _ continuousAt_const
      apply ContinuousAt.mul continuousAt_const
      apply ContinuousAt.log (by fun_prop)
      simp; exact hs.ne'
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  have hsum := hB.add_atBot hA
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (heq ε hε).symm

end External.Curvature.QuantumWiresSource
```

## `External/Mass/CompactCycleKoide.lean` (286 lines)

```lean
import Mathlib

/-! WCT-07: Charged-Lepton Koide Geometry from a Green-Dressed Compact Family Cycle
Source: https://doi.org/10.48550/arXiv.2605.10245
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-07.md for the exact research obligation.
Fourth pass (source-verified, arXiv 2605.10245v2): Secs. VI–IX (Green sum, determinant anisotropy, angle selection, τ test) are in `CompactCycleKoideSource`.
-/

namespace External.Mass.CompactCycleKoide

noncomputable def equalNorms (x y z : ℝ) : Prop := (x+y+z)^2/3 = (x^2+y^2+z^2) - (x+y+z)^2/3

theorem koide_from_equal_norms (x y z : ℝ) (h : equalNorms x y z) : 2*(x+y+z)^2 = 3*(x^2+y^2+z^2) := by
  unfold equalNorms at h
  linarith

/-- Cartesian form of the real three-point C3 samples in v1, eqs. (23), (27).
u and v are the real and imaginary parts of the complex doublet coefficient. -/
noncomputable def sample0 (s u : ℝ) : ℝ := s+2*u
noncomputable def sample1 (s u v : ℝ) : ℝ := s-u-Real.sqrt 3*v
noncomputable def sample2 (s u v : ℝ) : ℝ := s-u+Real.sqrt 3*v

/-- Determinant of the branch-real symmetric coefficient matrix, v1 eq. (18). -/
noncomputable def coherentDet (s u v : ℝ) : ℝ := u^2+v^2-s^2/2

theorem sample_sum (s u v : ℝ) :
    sample0 s u + sample1 s u v + sample2 s u v = 3*s := by
  unfold sample0 sample1 sample2
  ring

theorem sample_squared_sum (s u v : ℝ) :
    (sample0 s u)^2+(sample1 s u v)^2+(sample2 s u v)^2 =
      3*s^2+6*(u^2+v^2) := by
  unfold sample0 sample1 sample2
  calc
    (s+2*u)^2+(s-u-Real.sqrt 3*v)^2+(s-u+Real.sqrt 3*v)^2 =
      3*s^2+6*u^2+2*(Real.sqrt 3)^2*v^2 := by ring
    _ = 3*s^2+6*(u^2+v^2) := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring

/-- Eq. (18) implies the sampled equal-norm relation; no fitted mass input. -/
theorem coherent_samples_equal_norms (s u v : ℝ) (h : coherentDet s u v = 0) :
    equalNorms (sample0 s u) (sample1 s u v) (sample2 s u v) := by
  unfold equalNorms
  simp only [sample_sum, sample_squared_sum]
  unfold coherentDet at h
  nlinarith

/-- A nonzero coherent sample has signed-root Koide quotient 2/3 (v1 eq. 31).
Positive physical masses require a separate positive-root branch condition. -/
theorem coherent_koide_ratio (s u v : ℝ) (hs : s ≠ 0)
    (h : coherentDet s u v = 0) :
    ((sample0 s u)^2+(sample1 s u v)^2+(sample2 s u v)^2) /
      (sample0 s u+sample1 s u v+sample2 s u v)^2 = 2/3 := by
  simp only [sample_sum, sample_squared_sum]
  have hden : (3*s)^2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (by norm_num) hs)
  apply (div_eq_iff hden).2
  unfold coherentDet at h
  nlinarith

theorem coherent_sector_nonempty : ∃ s u v : ℝ, s ≠ 0 ∧ coherentDet s u v = 0 := by
  refine ⟨2, 1, 1, by norm_num, ?_⟩
  norm_num [coherentDet]

/-- Physical positive-root branch witness, independent of any measured
charged-lepton masses. -/
theorem positive_coherent_sector_nonempty :
    ∃ s u v : ℝ, s ≠ 0 ∧ coherentDet s u v = 0 ∧
      0 < sample0 s u ∧ 0 < sample1 s u v ∧ 0 < sample2 s u v := by
  have hs2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 1 < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2]
  refine ⟨Real.sqrt 2, 1, 0, by linarith, ?_, ?_, ?_, ?_⟩
  · unfold coherentDet
    nlinarith
  · unfold sample0
    linarith
  · unfold sample1
    simp
    linarith
  · unfold sample2
    simp
    linarith

/-- The physical mass quotient uses principal square roots, not signed roots.
This transfers the algebraic identity on the explicitly positive branch. -/
noncomputable def physicalMassRatio (x y z : ℝ) : ℝ :=
    (x^2+y^2+z^2)/(Real.sqrt (x^2)+Real.sqrt (y^2)+Real.sqrt (z^2))^2

/-- Assumption-eliminated form: nonnegative samples suffice (strict positivity
is not needed); `s ≠ 0` is still required for a nonzero denominator. -/
theorem coherent_nonneg_physical_ratio (s u v : ℝ) (hs : s ≠ 0)
    (hdet : coherentDet s u v = 0)
    (hx : 0 ≤ sample0 s u) (hy : 0 ≤ sample1 s u v) (hz : 0 ≤ sample2 s u v) :
    physicalMassRatio (sample0 s u) (sample1 s u v) (sample2 s u v) = 2/3 := by
  unfold physicalMassRatio
  rw [Real.sqrt_sq hx, Real.sqrt_sq hy, Real.sqrt_sq hz]
  exact coherent_koide_ratio s u v hs hdet

theorem coherent_positive_physical_ratio (s u v : ℝ) (hs : s ≠ 0)
    (hdet : coherentDet s u v = 0)
    (hx : 0 < sample0 s u) (hy : 0 < sample1 s u v) (hz : 0 < sample2 s u v) :
    physicalMassRatio (sample0 s u) (sample1 s u v) (sample2 s u v) = 2/3 :=
  coherent_nonneg_physical_ratio s u v hs hdet hx.le hy.le hz.le

/-- The sign condition cannot be dropped entirely: a coherent triple with a
negative sample has physical (principal-root) ratio different from `2/3`. -/
theorem physical_ratio_needs_sign :
    coherentDet 1 (-(Real.sqrt 2)/2) 0 = 0 ∧ sample0 1 (-(Real.sqrt 2)/2) < 0 ∧
      physicalMassRatio (sample0 1 (-(Real.sqrt 2)/2)) (sample1 1 (-(Real.sqrt 2)/2) 0)
        (sample2 1 (-(Real.sqrt 2)/2) 0) ≠ 2/3 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hle : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  refine ⟨?_, ?_, ?_⟩
  · unfold coherentDet; linear_combination (1/4) * h2
  · unfold sample0; linarith
  · unfold physicalMassRatio sample0 sample1 sample2
    simp only [mul_zero, sub_zero, add_zero]
    have e0 : Real.sqrt ((1 + 2*(-(Real.sqrt 2)/2))^2) = Real.sqrt 2 - 1 := by
      rw [Real.sqrt_sq_eq_abs, abs_of_neg (by linarith)]; ring
    have e1 : Real.sqrt ((1 - -(Real.sqrt 2)/2)^2) = 1 + Real.sqrt 2/2 := by
      rw [Real.sqrt_sq (by linarith)]; ring
    rw [e0, e1]
    intro h
    have hpos : 0 < Real.sqrt 2 - 1 + (1 + Real.sqrt 2/2) + (1 + Real.sqrt 2/2) := by linarith
    have hden : (Real.sqrt 2 - 1 + (1 + Real.sqrt 2/2) + (1 + Real.sqrt 2/2))^2 ≠ 0 :=
      pow_ne_zero 2 hpos.ne'
    rw [div_eq_iff hden] at h
    nlinarith [h2, hlt]

/-! ## Exact classification of the coherent sector

The determinant condition (18) does not select a sub-family of the Koide
cone: it *is* the Koide cone written in C3 Fourier coordinates. Hence the
coherent-sector construction is a reparametrisation of the Koide relation and
contains no additional numerical prediction. -/

/-- Inverse C3 Fourier coordinates of an arbitrary real triple. -/
noncomputable def fourierS (x y z : ℝ) : ℝ := (x+y+z)/3
noncomputable def fourierU (x y z : ℝ) : ℝ := (2*x-y-z)/6
noncomputable def fourierV (y z : ℝ) : ℝ := (z-y)/(2*Real.sqrt 3)

theorem fourier_reconstructs (x y z : ℝ) :
    sample0 (fourierS x y z) (fourierU x y z) = x ∧
    sample1 (fourierS x y z) (fourierU x y z) (fourierV y z) = y ∧
    sample2 (fourierS x y z) (fourierU x y z) (fourierV y z) = z := by
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  unfold sample0 sample1 sample2 fourierS fourierU fourierV
  refine ⟨by ring, ?_, ?_⟩ <;> field_simp <;> ring

/-- Every real triple is uniquely a C3 sample triple. -/
theorem samples_injective (s u v s' u' v' : ℝ)
    (h0 : sample0 s u = sample0 s' u') (h1 : sample1 s u v = sample1 s' u' v')
    (h2 : sample2 s u v = sample2 s' u' v') : s = s' ∧ u = u' ∧ v = v' := by
  unfold sample0 sample1 sample2 at *
  have h3 : 0 < Real.sqrt 3 := by positivity
  have hv : Real.sqrt 3 * v = Real.sqrt 3 * v' := by linarith
  have hv' : v = v' := mul_left_cancel₀ h3.ne' hv
  refine ⟨by linarith, by linarith, hv'⟩

/-- Coherence is equivalent to equal singlet/doublet norms. -/
theorem coherent_iff_equal_norms (s u v : ℝ) :
    coherentDet s u v = 0 ↔
      equalNorms (sample0 s u) (sample1 s u v) (sample2 s u v) := by
  constructor
  · exact coherent_samples_equal_norms s u v
  · intro h
    unfold equalNorms at h
    rw [sample_sum, sample_squared_sum] at h
    unfold coherentDet
    nlinarith

/-- Classification: a real triple satisfies the equal-norm (Koide) relation
iff it is the sample triple of a coherent (det = 0) C3 configuration. -/
theorem equal_norms_iff_coherent (x y z : ℝ) :
    equalNorms x y z ↔
      ∃ s u v : ℝ, coherentDet s u v = 0 ∧
        sample0 s u = x ∧ sample1 s u v = y ∧ sample2 s u v = z := by
  constructor
  · intro h
    obtain ⟨h0, h1, h2⟩ := fourier_reconstructs x y z
    refine ⟨fourierS x y z, fourierU x y z, fourierV y z, ?_, h0, h1, h2⟩
    rw [coherent_iff_equal_norms, h0, h1, h2]
    exact h
  · rintro ⟨s, u, v, hdet, rfl, rfl, rfl⟩
    exact coherent_samples_equal_norms s u v hdet

/-- Trigonometric (Brannen-type) square-root mass form
`√m_k = s (1 + √2 cos (θ + 2πk/3))`. -/
noncomputable def trigRoot (s θ : ℝ) (k : ℕ) : ℝ :=
  s * (1 + Real.sqrt 2 * Real.cos (θ + 2*Real.pi*k/3))

theorem trig_is_coherent (s θ : ℝ) :
    coherentDet s (s*Real.sqrt 2/2 * Real.cos θ) (s*Real.sqrt 2/2 * Real.sin θ) = 0 ∧
      sample0 s (s*Real.sqrt 2/2 * Real.cos θ) = trigRoot s θ 0 ∧
      sample1 s (s*Real.sqrt 2/2 * Real.cos θ) (s*Real.sqrt 2/2 * Real.sin θ) = trigRoot s θ 1 ∧
      sample2 s (s*Real.sqrt 2/2 * Real.cos θ) (s*Real.sqrt 2/2 * Real.sin θ) = trigRoot s θ 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpy := Real.sin_sq_add_cos_sq θ
  have hc0 : Real.cos (θ + 2*Real.pi*((0:ℕ):ℝ)/3) = Real.cos θ := by simp
  have hc1 : Real.cos (θ + 2*Real.pi*((1:ℕ):ℝ)/3) =
      -(1/2)*Real.cos θ - Real.sqrt 3/2*Real.sin θ := by
    have : θ + 2*Real.pi*((1:ℕ):ℝ)/3 = θ + (Real.pi - Real.pi/3) := by push_cast; ring
    rw [this, Real.cos_add, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
      Real.sin_pi_div_three]; ring
  have hc2 : Real.cos (θ + 2*Real.pi*((2:ℕ):ℝ)/3) =
      -(1/2)*Real.cos θ + Real.sqrt 3/2*Real.sin θ := by
    have : θ + 2*Real.pi*((2:ℕ):ℝ)/3 = (θ + Real.pi/3) + Real.pi := by push_cast; ring
    rw [this, Real.cos_add_pi, Real.cos_add, Real.cos_pi_div_three,
      Real.sin_pi_div_three]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold coherentDet
    linear_combination (s^2/4*(Real.cos θ^2+Real.sin θ^2)) * h2 + (s^2/2) * hpy
  · unfold sample0 trigRoot; rw [hc0]; ring
  · unfold sample1 trigRoot; rw [hc1]; ring
  · unfold sample2 trigRoot; rw [hc2]; ring

/-- Completeness of the trigonometric form: every Koide triple with nonzero
sum is a trigonometric root triple for some phase θ. -/
theorem equal_norms_trig_complete (x y z : ℝ) (hs : x+y+z ≠ 0)
    (h : equalNorms x y z) :
    ∃ s θ : ℝ, s ≠ 0 ∧ trigRoot s θ 0 = x ∧ trigRoot s θ 1 = y ∧ trigRoot s θ 2 = z := by
  obtain ⟨s, u, v, hdet, hx, hy, hz⟩ := (equal_norms_iff_coherent x y z).1 h
  have hs0 : s ≠ 0 := by
    intro h0; apply hs
    rw [← hx, ← hy, ← hz, sample_sum, h0]; ring
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2p : 0 < Real.sqrt 2 := by positivity
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = s*Real.sqrt 2/2 := ⟨_, rfl⟩
  have hr0 : r ≠ 0 := by rw [hr]; positivity
  have hr2 : r^2 = s^2/2 := by rw [hr]; linear_combination (s^2/4) * h2
  have hnorm : (u/r)^2 + (v/r)^2 = 1 := by
    unfold coherentDet at hdet
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hr0), hr2]
    linarith
  have habs : ‖(⟨u/r, v/r⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp only
    rw [hnorm, Real.sqrt_one]
  have hw0 : (⟨u/r, v/r⟩ : ℂ) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at habs; exact zero_ne_one habs
  have hcos : Real.cos (Complex.arg ⟨u/r, v/r⟩) = u/r := by
    rw [Complex.cos_arg hw0, habs, div_one]
  have hsin : Real.sin (Complex.arg ⟨u/r, v/r⟩) = v/r := by
    rw [Complex.sin_arg, habs, div_one]
  obtain ⟨_, h0, h1, h2'⟩ := trig_is_coherent s (Complex.arg ⟨u/r, v/r⟩)
  have hu : s*Real.sqrt 2/2 * Real.cos (Complex.arg ⟨u/r, v/r⟩) = u := by
    rw [← hr, hcos]; field_simp
  have hv : s*Real.sqrt 2/2 * Real.sin (Complex.arg ⟨u/r, v/r⟩) = v := by
    rw [← hr, hsin]; field_simp
  rw [hu] at h0 h1 h2'
  rw [hv] at h1 h2'
  exact ⟨s, Complex.arg ⟨u/r, v/r⟩, hs0, h0.symm.trans hx, h1.symm.trans hy, h2'.symm.trans hz⟩


/-- Explicit statement: for nonzero sum, the Koide relation
`2(x+y+z)² = 3(x²+y²+z²)` holds iff the triple has the trigonometric form
`s(1+√2 cos(θ + 2πk/3))`, `k = 0,1,2`. -/
theorem koide_iff_trig (x y z : ℝ) (hs : x+y+z ≠ 0) :
    2*(x+y+z)^2 = 3*(x^2+y^2+z^2) ↔
      ∃ s θ : ℝ, s ≠ 0 ∧ x = s*(1+Real.sqrt 2*Real.cos θ) ∧
        y = s*(1+Real.sqrt 2*Real.cos (θ+2*Real.pi/3)) ∧
        z = s*(1+Real.sqrt 2*Real.cos (θ+4*Real.pi/3)) := by
  have e0 : ∀ θ : ℝ, trigRoot 1 θ 0 = 1 + Real.sqrt 2*Real.cos θ := by
    intro θ; simp [trigRoot]
  have e1 : ∀ s θ : ℝ, trigRoot s θ 1 = s*(1+Real.sqrt 2*Real.cos (θ+2*Real.pi/3)) := by
    intro s θ; unfold trigRoot; congr 3; push_cast; ring
  have e2 : ∀ s θ : ℝ, trigRoot s θ 2 = s*(1+Real.sqrt 2*Real.cos (θ+4*Real.pi/3)) := by
    intro s θ; unfold trigRoot; congr 3; push_cast; ring
  have e0' : ∀ s θ : ℝ, trigRoot s θ 0 = s*(1+Real.sqrt 2*Real.cos θ) := by
    intro s θ; simp [trigRoot]
  constructor
  · intro h
    have hn : equalNorms x y z := by unfold equalNorms; linarith
    obtain ⟨s, θ, hs0, hx, hy, hz⟩ := equal_norms_trig_complete x y z hs hn
    exact ⟨s, θ, hs0, by rw [← hx, e0'], by rw [← hy, e1], by rw [← hz, e2]⟩
  · rintro ⟨s, θ, _, hx, hy, hz⟩
    obtain ⟨hd, h0, h1, h2⟩ := trig_is_coherent s θ
    have hn := coherent_samples_equal_norms _ _ _ hd
    rw [h0, h1, h2, e0', e1, e2, ← hx, ← hy, ← hz] at hn
    exact koide_from_equal_norms x y z hn

end External.Mass.CompactCycleKoide
```

## `External/Mass/CompactCycleKoideSource.lean` (315 lines)

```lean
import Mathlib
import External.Mass.CompactCycleKoide

/-! WCT-07 source layer: arXiv 2605.10245 v2, Secs. VI–IX.

Verified against the full v2 text (eqs. (38)–(44), (55), (57)–(63), (65)–(67), Table I).

What is proved here:
* eq. (39): `|1 - e^{-inΔ}|² = 2(1 - cos nΔ)` (`link_factor`);
* eq. (41): per-mode completing the square (`complete_square`), the stationary value that
  gives the Gaussian phase `γ = g_B²/(4κ_B) ⟨j,Gj⟩`;
* eq. (43): the Green sum `Σ (1 - cos(2πn/3))/n² = 2π²/9` (`green_sum`), proved from
  `ζ(2) = π²/6` by removing the multiples of three, hence `γ_C3 = 2λ_B/9` (`gammaC3_eq`);
* eq. (58): the determinant of the shift-space amplitude
  `det(s1 + dU + d*U†) = s³ - 3s|d|² + e^{iδ}d³ + e^{-iδ}d*³` with `U = e^{iγ}P` and `δ = 3γ`
  (`det_Z_shift`), and in polar form `= s³ - 3sr² + 2r³cos(3θ+δ)` (`det_Z_polar`);
* eqs. (61)–(62): the orientation potential is minimised exactly when `3θ + δ ∈ 2πℤ`
  (`orientation_min_iff`); the minimum is three-fold degenerate (`orientation_min_degenerate`),
  so the "physical chamber" in eq. (63) is an additional selection;
* eq. (63): `θ = -δ_f/3 = -2λ_B/9` (`selected_angle`);
* the coefficient `λ_B = π² g_B²/κ_B` is not fixed: every angle is reached by some `λ_B`
  (`lambda_reaches_every_angle`), and different `λ_B` give different angles
  (`angle_injective_in_lambda`). The value `-2/9` is the benchmark `λ_B = 1`, as v2 states;
* the τ-mass test of Table I ("cone from m_e, m_μ") uses only the Koide relation:
  it is the larger root of the Koide quadratic (`koide_quadratic_iff`, `koide_cone_root`)
  and holds for every orientation θ (`trig_masses_on_cone`), so it carries no information
  about `λ_B` or the determinant selection.

Numerics recorded in Papers/WCT-07.md (mpmath, 30 digits) reproduce Table I:
`θ_eμ = -0.22222204707…`, `θ_eμ + 2/9 = 1.7515×10⁻⁷`, cone `m_τ = 1776.96903 MeV`,
`λ_B=1` normalised to `m_μ`: `m_τ = 1776.96750 MeV`. They are not Lean theorems.
-/

namespace External.Mass.CompactCycleKoideSource

open Real ComplexConjugate

/-! ### Eq. (39): the link factor -/

theorem link_factor (x : ℝ) :
    Complex.normSq (1 - Complex.exp (((-x : ℝ) : ℂ) * Complex.I)) = 2 * (1 - Real.cos x) := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  linear_combination Real.sin_sq_add_cos_sq x

/-! ### Eq. (41): completing the square mode by mode -/

theorem complete_square (κ k g j a : ℝ) (hκ : κ ≠ 0) (hk : k ≠ 0) :
    -κ*k*a^2 + g*j*a = -κ*k*(a - g*j/(2*κ*k))^2 + g^2*j^2/(4*κ*k) := by
  first | (field_simp; done) | (field_simp; ring)

/-- The stationary value of a mode with stiffness `κk` and source `g j` is `g²j²/(4κk)`;
the sum over modes with `k_n = n²`, `j_n² = 2(1-cos nΔ)` (both signs of `n`) is eq. (41)–(42). -/
theorem stationary_value (κ k g j : ℝ) (hκ : κ ≠ 0) (hk : k ≠ 0) :
    -κ*k*(g*j/(2*κ*k))^2 + g*j*(g*j/(2*κ*k)) = g^2*j^2/(4*κ*k) := by
  rw [complete_square κ k g j _ hκ hk]
  ring

/-! ### Eq. (43): the C3 Green sum -/

private lemma cos_two_pi_div_three : Real.cos (2*π/3) = -1/2 := by
  rw [show 2*π/3 = π - π/3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num

private lemma cos_four_pi_div_three : Real.cos (4*π/3) = -1/2 := by
  rw [show 4*π/3 = π/3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]; norm_num

/-- Harmonics divisible by three do not see the C3 step; the others see `3/2`. -/
theorem one_sub_cos_third (n : ℕ) :
    1 - Real.cos (2*π*n/3) = if 3 ∣ n then 0 else 3/2 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 3 ∧ n = r + 3*q :=
    ⟨n/3, n%3, Nat.mod_lt _ (by norm_num), by omega⟩
  have harg : 2*π*((r + 3*q : ℕ) : ℝ)/3 = 2*π*(r : ℝ)/3 + (q : ℝ)*(2*π) := by
    push_cast; ring
  rw [harg, Real.cos_add_nat_mul_two_pi]
  split_ifs with h
  · have h0 : r = 0 := by omega
    subst h0
    simp
  · have h12 : r = 1 ∨ r = 2 := by omega
    rcases h12 with rfl | rfl
    · rw [show 2*π*((1:ℕ):ℝ)/3 = 2*π/3 by push_cast; ring, cos_two_pi_div_three]; norm_num
    · rw [show 2*π*((2:ℕ):ℝ)/3 = 4*π/3 by push_cast; ring, cos_four_pi_div_three]; norm_num

theorem multiples_of_three_sum :
    HasSum (fun n : ℕ => if 3 ∣ n then (1:ℝ)/(n:ℝ)^2 else 0) (π^2/54) := by
  have hinj : Function.Injective (fun m : ℕ => 3*m) := fun a b h => by
    have h' : 3*a = 3*b := h
    omega
  have hf : ∀ x, x ∉ Set.range (fun m : ℕ => 3*m) →
      (fun n : ℕ => if 3 ∣ n then (1:ℝ)/(n:ℝ)^2 else 0) x = 0 := by
    intro x hx
    show (if 3 ∣ x then (1:ℝ)/(x:ℝ)^2 else 0) = 0
    rw [if_neg]
    rintro ⟨k, rfl⟩
    exact hx ⟨k, rfl⟩
  refine (hinj.hasSum_iff hf).mp ?_
  have hcomp : (fun n : ℕ => if 3 ∣ n then (1:ℝ)/(n:ℝ)^2 else 0) ∘ (fun m : ℕ => 3*m) =
      fun m : ℕ => (1/9 : ℝ) * ((1:ℝ)/(m:ℝ)^2) := by
    funext m
    simp only [Function.comp_apply]
    rw [if_pos (dvd_mul_right 3 m)]
    push_cast
    ring
  rw [hcomp]
  have h := hasSum_zeta_two.mul_left (1/9 : ℝ)
  convert h using 1
  ring

/-- The summand of eq. (43). -/
noncomputable def greenTerm (n : ℕ) : ℝ := (1 - Real.cos (2*π*n/3)) / (n:ℝ)^2

theorem greenTerm_eq (n : ℕ) :
    greenTerm n = (3/2) * ((1:ℝ)/(n:ℝ)^2 - if 3 ∣ n then (1:ℝ)/(n:ℝ)^2 else 0) := by
  unfold greenTerm
  rw [one_sub_cos_third]
  split_ifs <;> ring

/-- Eq. (43): `Σ_{n≥1} (1 - cos(2πn/3))/n² = 2π²/9` (the `n = 0` term is `0`). -/
theorem green_sum : HasSum greenTerm (2*π^2/9) := by
  have h := (hasSum_zeta_two.sub multiples_of_three_sum).mul_left (3/2 : ℝ)
  have e : (3/2 : ℝ) * (π^2/6 - π^2/54) = 2*π^2/9 := by ring
  rw [e] at h
  convert h using 1
  funext n
  exact greenTerm_eq n

/-- Eq. (42) at `Δ = 2π/3`: `γ_C3 = (λ_B/π²) Σ (1-cos(2πn/3))/n²`. -/
noncomputable def gammaC3 (lamB : ℝ) : ℝ := lamB / π^2 * (2*π^2/9)

theorem gammaC3_eq (lamB : ℝ) : gammaC3 lamB = 2*lamB/9 := by
  unfold gammaC3
  have : π^2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  first | (field_simp; done) | (field_simp; ring)

theorem gammaC3_is_green (lamB : ℝ) :
    HasSum (fun n => lamB / π^2 * greenTerm n) (gammaC3 lamB) :=
  green_sum.mul_left _

/-! ### Eq. (58): the shift-space determinant -/

theorem circulant_det {R : Type*} [CommRing R] (s a b : R) :
    Matrix.det !![s, a, b; b, s, a; a, b, s] = s^3 + a^3 + b^3 - 3*s*a*b := by
  simp [Matrix.det_fin_three]
  ring

/-- `Z = s1 + dU + d*U†` with `U = e^{iγ}P`, `P` the cyclic shift. With `δ = 3γ` this is eq. (58). -/
theorem det_Z_shift (s d : ℂ) (γ : ℝ) :
    Matrix.det !![s, d * Complex.exp (γ*Complex.I), conj d * Complex.exp (-(γ*Complex.I));
        conj d * Complex.exp (-(γ*Complex.I)), s, d * Complex.exp (γ*Complex.I);
        d * Complex.exp (γ*Complex.I), conj d * Complex.exp (-(γ*Complex.I)), s] =
      s^3 - 3*s*(d * conj d) + Complex.exp (((3*γ : ℝ) : ℂ)*Complex.I) * d^3 +
        Complex.exp (-(((3*γ : ℝ) : ℂ)*Complex.I)) * (conj d)^3 := by
  rw [circulant_det]
  have h1 : Complex.exp (γ*Complex.I) * Complex.exp (-(γ*Complex.I)) = 1 := by
    rw [← Complex.exp_add]; simp
  have h3 : Complex.exp (((3*γ : ℝ) : ℂ)*Complex.I) = Complex.exp (γ*Complex.I)^3 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h3' : Complex.exp (-(((3*γ : ℝ) : ℂ)*Complex.I)) = Complex.exp (-(γ*Complex.I))^3 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [h3, h3']
  linear_combination (-3*s*d*conj d) * h1

theorem polar_cube (r θ δ : ℝ) :
    Complex.exp (δ*Complex.I) * ((r:ℂ) * Complex.exp (θ*Complex.I))^3 =
      ((r^3 : ℝ) : ℂ) * Complex.exp (((3*θ+δ : ℝ) : ℂ)*Complex.I) := by
  have e : Complex.exp (δ*Complex.I) * Complex.exp (((3*θ : ℝ) : ℂ)*Complex.I) =
      Complex.exp (((3*θ+δ : ℝ) : ℂ)*Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [mul_pow, ← Complex.exp_nat_mul,
    show ((3:ℕ):ℂ) * ((θ:ℂ) * Complex.I) = ((3*θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    mul_left_comm, e, Complex.ofReal_pow]

/-- The orientation-dependent part of eq. (58) in polar form `d = r e^{iθ}`. -/
theorem aniso_identity (r θ δ : ℝ) :
    Complex.exp (δ*Complex.I) * ((r:ℂ) * Complex.exp (θ*Complex.I))^3 +
      Complex.exp (-(δ*Complex.I)) * (conj ((r:ℂ) * Complex.exp (θ*Complex.I)))^3 =
      ((2*r^3*Real.cos (3*θ+δ) : ℝ) : ℂ) := by
  have hc : Complex.exp (-(δ*Complex.I)) * (conj ((r:ℂ) * Complex.exp (θ*Complex.I)))^3 =
      conj (Complex.exp (δ*Complex.I) * ((r:ℂ) * Complex.exp (θ*Complex.I))^3) := by
    simp only [map_mul, map_pow, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
      mul_neg]
  rw [hc, polar_cube, Complex.add_conj]
  congr 1
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  ring

theorem normSq_polar (r θ : ℝ) :
    (r:ℂ) * Complex.exp (θ*Complex.I) * conj ((r:ℂ) * Complex.exp (θ*Complex.I)) =
      ((r^2 : ℝ) : ℂ) := by
  have he : Complex.normSq (Complex.exp (θ*Complex.I)) = 1 := by
    rw [Complex.normSq_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination Real.cos_sq_add_sin_sq θ
  rw [Complex.mul_conj, Complex.normSq_mul, Complex.normSq_ofReal, he]
  push_cast; ring

/-- Eq. (58) for real `s` and `d = r e^{iθ}`: `det Z = s³ - 3sr² + 2r³cos(3θ + 3γ)`. -/
theorem det_Z_polar (s r θ γ : ℝ) (d : ℂ) (hd : d = (r:ℂ) * Complex.exp (θ*Complex.I)) :
    Matrix.det !![(s:ℂ), d * Complex.exp (γ*Complex.I), conj d * Complex.exp (-(γ*Complex.I));
        conj d * Complex.exp (-(γ*Complex.I)), (s:ℂ), d * Complex.exp (γ*Complex.I);
        d * Complex.exp (γ*Complex.I), conj d * Complex.exp (-(γ*Complex.I)), (s:ℂ)] =
      ((s^3 - 3*s*r^2 + 2*r^3*Real.cos (3*θ + 3*γ) : ℝ) : ℂ) := by
  subst hd
  rw [det_Z_shift]
  have ha := aniso_identity r θ (3*γ)
  have hn := normSq_polar r θ
  push_cast at ha hn ⊢
  linear_combination ha - 3*(s:ℂ) * hn

/-! ### Eqs. (61)–(63): selection of the orientation -/

/-- `V_θ = -2ρ r³ cos(3θ + δ)`, eq. (61). -/
noncomputable def Vtheta (ρ r δ θ : ℝ) : ℝ := -2*ρ*r^3*Real.cos (3*θ+δ)

theorem orientation_min_iff (ρ r δ θ : ℝ) (hρ : 0 < ρ) (hr : 0 < r) :
    (∀ θ', Vtheta ρ r δ θ ≤ Vtheta ρ r δ θ') ↔ ∃ k : ℤ, 3*θ + δ = k*(2*π) := by
  unfold Vtheta
  have hc : 0 < 2*ρ*r^3 := by positivity
  constructor
  · intro h
    have h1 := h (-δ/3)
    rw [show 3*(-δ/3)+δ = 0 by ring, Real.cos_zero] at h1
    have hge : 1 ≤ Real.cos (3*θ+δ) := by nlinarith
    have heq : Real.cos (3*θ+δ) = 1 := le_antisymm (Real.cos_le_one _) hge
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp heq
    exact ⟨n, hn.symm⟩
  · rintro ⟨k, hk⟩ θ'
    have h1 : Real.cos (3*θ+δ) = 1 := (Real.cos_eq_one_iff _).mpr ⟨k, hk.symm⟩
    rw [h1]
    nlinarith [Real.cos_le_one (3*θ'+δ)]

/-- The minimum of eq. (61) is not unique: `-δ/3` and `-δ/3 + 2π/3` both minimise.
Eq. (63) needs the extra "physical chamber" choice. -/
theorem orientation_min_degenerate (ρ r δ : ℝ) (hρ : 0 < ρ) (hr : 0 < r) :
    (∀ θ', Vtheta ρ r δ (-δ/3) ≤ Vtheta ρ r δ θ') ∧
      (∀ θ', Vtheta ρ r δ (-δ/3 + 2*π/3) ≤ Vtheta ρ r δ θ') ∧
      -δ/3 ≠ -δ/3 + 2*π/3 := by
  refine ⟨(orientation_min_iff ρ r δ _ hρ hr).mpr ⟨0, by push_cast; ring⟩,
    (orientation_min_iff ρ r δ _ hρ hr).mpr ⟨1, by push_cast; ring⟩, ?_⟩
  have := Real.pi_pos
  intro h
  linarith

/-- Eq. (63): with `δ_f = 3γ_C3`, the chamber angle `-δ_f/3` equals `-2λ_B/9`. -/
theorem selected_angle (lamB : ℝ) :
    -(3*gammaC3 lamB)/3 = -(2*lamB/9) ∧ 3*(-(3*gammaC3 lamB)/3) + 3*gammaC3 lamB = 0 := by
  rw [gammaC3_eq]
  constructor <;> ring

/-! ### The matching coefficient is free -/

theorem lambda_reaches_every_angle (θstar : ℝ) :
    ∃ lamB : ℝ, -(3*gammaC3 lamB)/3 = θstar :=
  ⟨-(9*θstar/2), by rw [gammaC3_eq]; ring⟩

theorem angle_injective_in_lambda {l1 l2 : ℝ}
    (h : -(3*gammaC3 l1)/3 = -(3*gammaC3 l2)/3) : l1 = l2 := by
  rw [gammaC3_eq, gammaC3_eq] at h
  linarith

/-- The benchmark `λ_B = 1` is the value producing `-2/9`; no other value does. -/
theorem minus_two_ninths_iff (lamB : ℝ) : -(3*gammaC3 lamB)/3 = -2/9 ↔ lamB = 1 := by
  rw [gammaC3_eq]
  constructor <;> intro h <;> linarith

/-! ### The τ-mass test is the Koide relation alone -/

/-- For `x = √m_e`, `y = √m_μ`, the Koide relation for `z = √m_τ` is a quadratic
with the two roots `2(x+y) ± √(3(x²+4xy+y²))`. -/
theorem koide_quadratic_iff (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2*(x+y+z)^2 = 3*(x^2+y^2+z^2) ↔
      z = 2*(x+y) + Real.sqrt (3*(x^2+4*x*y+y^2)) ∨
        z = 2*(x+y) - Real.sqrt (3*(x^2+4*x*y+y^2)) := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3*(x^2+4*x*y+y^2) by positivity)
  set s := Real.sqrt (3*(x^2+4*x*y+y^2))
  have key : 2*(x+y+z)^2 - 3*(x^2+y^2+z^2) =
      -((z - (2*(x+y)+s))*(z - (2*(x+y)-s))) := by
    linear_combination (-1:ℝ) * hs
  constructor
  · intro h
    have h0 : (z - (2*(x+y)+s))*(z - (2*(x+y)-s)) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h1
    · left; linarith
    · right; linarith
  · intro h
    have h0 : (z - (2*(x+y)+s))*(z - (2*(x+y)-s)) = 0 := by
      rcases h with h | h <;> rw [h] <;> ring
    linarith

theorem koide_cone_root (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let z := 2*(x+y) + Real.sqrt (3*(x^2+4*x*y+y^2))
    2*(x+y+z)^2 = 3*(x^2+y^2+z^2) := by
  intro z
  exact (koide_quadratic_iff x y z hx hy).mpr (Or.inl rfl)

/-- Every eq.-(55) triple lies on the Koide cone, for every orientation `θ`. Hence the
cone prediction of `m_τ` from `(m_e, m_μ)` is independent of `λ_B` and of eqs. (57)–(63). -/
theorem trig_masses_on_cone (s θ x y z : ℝ) (hx : x = s*(1+Real.sqrt 2*Real.cos θ))
    (hy : y = s*(1+Real.sqrt 2*Real.cos (θ+2*π/3)))
    (hz : z = s*(1+Real.sqrt 2*Real.cos (θ+4*π/3))) :
    2*(x+y+z)^2 = 3*(x^2+y^2+z^2) := by
  by_cases hs : s = 0
  · rw [hx, hy, hz, hs]; ring
  have hsum : x + y + z = 3*s := by
    have hc1 : Real.cos (θ+2*π/3) = -(1/2)*Real.cos θ - Real.sqrt 3/2*Real.sin θ := by
      rw [Real.cos_add, show 2*π/3 = π - π/3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
        Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
    have hc2 : Real.cos (θ+4*π/3) = -(1/2)*Real.cos θ + Real.sqrt 3/2*Real.sin θ := by
      rw [show θ+4*π/3 = (θ+π/3)+π by ring, Real.cos_add_pi, Real.cos_add,
        Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
    rw [hx, hy, hz, hc1, hc2]; ring
  have hne : x + y + z ≠ 0 := by rw [hsum]; exact mul_ne_zero (by norm_num) hs
  exact (External.Mass.CompactCycleKoide.koide_iff_trig x y z hne).mpr ⟨s, θ, hs, hx, hy, hz⟩

end External.Mass.CompactCycleKoideSource
```

## `External/Mass/VortonKoide.lean` (29 lines)

```lean
import Mathlib

/-! WCT-04: The Geometric Origin of the Koide Relation in the DSM-861 Vorton Manifold: The Lepton Mass Ratio as an Exact 45° Topological Inclination
Source: https://doi.org/10.5281/zenodo.21195612
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-04.md for the exact research obligation.
Fourth pass: the source (doi:10.5281/zenodo.21195612) could not be retrieved, so this module remains a reduced model and is not source-verified.
-/

namespace External.Mass.VortonKoide

noncomputable def coneConstraint (x y z : ℝ) : Prop := (x+y+z)^2 = 3*(x^2+y^2+z^2)/2

theorem scaled_cone (x y z c : ℝ) (h : coneConstraint x y z) : coneConstraint (c*x) (c*y) (c*z) := by
  unfold coneConstraint at *
  calc
    (c*x + c*y + c*z)^2 = c^2 * (x+y+z)^2 := by ring
    _ = c^2 * (3*(x^2+y^2+z^2)/2) := by rw [h]
    _ = 3*((c*x)^2+(c*y)^2+(c*z)^2)/2 := by ring

/-- Pure cone algebra; the claimed DSM manifold derivation is not verified. -/
theorem cone_ratio (x y z : ℝ) (hs : x+y+z ≠ 0)
    (h : coneConstraint x y z) :
    (x^2+y^2+z^2)/(x+y+z)^2 = 2/3 := by
  apply (div_eq_iff (pow_ne_zero 2 hs)).2
  unfold coneConstraint at h
  linarith

end External.Mass.VortonKoide
```

## `External/Photonics/KGapSolitons.lean` (74 lines)

```lean
import Mathlib

/-! WCT-10: Time domain Stokes mechanism of pair correlated k gap solitons in nonlinear photonic time crystal slabs
Source: https://doi.org/10.48550/arXiv.2607.07340
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-10.md for the exact research obligation.
Fourth pass (source-verified, arXiv 2607.07340v1): the pair model here is exactly the centre quadrature of Methods M14–M15 at Δ = 0 (`KGapSolitonsSource.reduced_model_is_centre_quadrature`). The source's eqs. (2)–(8) and M13–M22 are checked in `KGapSolitonsSource`.
-/

namespace External.Photonics.KGapSolitons

noncomputable def pairMismatch (k₁ k₂ : ℝ) : ℝ := k₁+k₂

theorem opposite_pair (k : ℝ) : pairMismatch k (-k) = 0 := by
  simp [pairMismatch]

/-- Momentum balance is a kinematic restriction, not proof of a Stokes mechanism. -/
theorem zero_mismatch_iff (k₁ k₂ : ℝ) :
    pairMismatch k₁ k₂ = 0 ↔ k₂ = -k₁ := by
  unfold pairMismatch
  constructor <;> intro h <;> linarith


/-! ## Pair amplification inside a momentum gap (reduced parametric model)

Inside a k-gap the modes `k` and `-k` are coupled parametrically; with real
quadrature amplitudes the reduced linear dynamics is `a' = g b`, `b' = g a`
(standard degenerate-pair amplifier; not transcribed from the source). Proved:
the Manley–Rowe invariant `a² - b²` is conserved by every solution, the explicit
`cosh/sinh` solution grows exponentially, and from a single seeded mode the two
populations grow together with their difference fixed — the pair-correlation
signature. -/

theorem manley_rowe (g : ℝ) (a b : ℝ → ℝ)
    (ha : ∀ t, HasDerivAt a (g * b t) t) (hb : ∀ t, HasDerivAt b (g * a t) t) (t : ℝ) :
    a t ^ 2 - b t ^ 2 = a 0 ^ 2 - b 0 ^ 2 := by
  have hE : ∀ s, HasDerivAt (fun s => a s ^ 2 - b s ^ 2) 0 s := by
    intro s
    convert ((ha s).pow 2).sub ((hb s).pow 2) using 1
    push_cast; ring
  exact is_const_of_deriv_eq_zero (fun s => (hE s).differentiableAt) (fun s => (hE s).deriv) t 0

theorem pair_solution (g a0 b0 : ℝ) (t : ℝ) :
    HasDerivAt (fun t => a0 * Real.cosh (g*t) + b0 * Real.sinh (g*t))
      (g * (b0 * Real.cosh (g*t) + a0 * Real.sinh (g*t))) t ∧
    HasDerivAt (fun t => b0 * Real.cosh (g*t) + a0 * Real.sinh (g*t))
      (g * (a0 * Real.cosh (g*t) + b0 * Real.sinh (g*t))) t := by
  have hc : HasDerivAt (fun t => Real.cosh (g*t)) (Real.sinh (g*t) * g) t := by
    simpa using ((hasDerivAt_id t).const_mul g).cosh
  have hs : HasDerivAt (fun t => Real.sinh (g*t)) (Real.cosh (g*t) * g) t := by
    simpa using ((hasDerivAt_id t).const_mul g).sinh
  constructor
  · convert (hc.const_mul a0).add (hs.const_mul b0) using 1; ring
  · convert (hc.const_mul b0).add (hs.const_mul a0) using 1; ring

/-- Seeded single mode: signal `cosh² (g t)` and idler `sinh² (g t)` differ by
exactly one quantum-normalised unit at all times, while the idler grows without
bound for `g ≠ 0`. -/
theorem seeded_pair_correlation (g t : ℝ) :
    Real.cosh (g*t) ^ 2 - Real.sinh (g*t) ^ 2 = 1 := by
  rw [Real.cosh_sq]; ring

theorem idler_unbounded (g : ℝ) (hg : g ≠ 0) (M : ℝ) :
    ∃ t : ℝ, M < Real.sinh (g*t) := by
  obtain ⟨y, hy⟩ : ∃ y, M < Real.sinh y := by
    have hsurj := Real.sinh_surjective (M+1)
    obtain ⟨y, hy⟩ := hsurj
    exact ⟨y, by linarith⟩
  exact ⟨y/g, by rw [mul_div_cancel₀ y hg]; exact hy⟩

/-- `g ≠ 0` is necessary: with `g = 0` the idler stays at `0`. -/
theorem idler_bounded_at_zero (t : ℝ) : Real.sinh (0*t) = 0 := by simp

end External.Photonics.KGapSolitons
```

## `External/Photonics/KGapSolitonsSource.lean` (597 lines)

```lean
import Mathlib

/-! WCT-10 source layer: Sun, Chen, Zhang, Pan, "Time-domain Stokes mechanism of
pair-correlated k-gap solitons in nonlinear photonic time-crystal slabs",
arXiv:2607.07340v1 (PDF sha256 prefix 008f84db, arXiv dataset mirror).

Source objects checked here:
* eq. (2) with β̃ = 0 (Mathieu form) → eq. (3): the first-tongue growth rate
  μ = ½√((δ̃/2)² − d̃²) is re-derived by first-order averaging, including the
  period averages themselves (`avg_sin`, `avg_cos`, `averaged_flow_iff`, `eq3_rate`);
* the ramp step μ²(τ) ≈ ηt between eqs. (3) and (4): with the paper's own μ the linear
  coefficient is δ̃₀γ/8, not the printed δ̃₀γ/2 (`ramp_mu_sq`, `printed_eta_factor`);
  only the sign of η matters for eq. (4), so the Airy reduction survives;
* the rescaling ζ = η^{1/3}τ of eq. (4) (`airy_rescale`, `cube_root_exists`);
* Methods M13–M16: rotating-frame Bogoliubov eigenproblem, growth rate
  Γ² = g² − (Δ/2)², the k-gap condition |Δ| < 2g, the centre solution
  u = cosh gt, v = −i sinh gt, and canonicity |u|² − |v|² = 1;
* M17: the two-mode squeezed vacuum weights, normalisation, N = sinh² r and
  ⟨n²⟩ = 2N² + N, hence eq. (8)/M20 at τ = 0 equals the M19 ratio ⟨n_s n_i⟩/⟨n_s⟩⟨n_i⟩;
* M18/eq. (7): the pair term and the Kerr term conserve Q = n_k − n_{−k} on the Fock basis;
* M21/eq. (8): V(0) = 3/4, 0 < V ≤ 3/4, V → 0. The 75 % weak-squeezing limit is
  NOT reproduced by the standard lossless-50:50, ideal-threshold-detector HOM model
  of the two-mode squeezed state (`m21_not_standard_threshold_model`);
* the main-text statement "pair number grows ∝ e^r" is false for N = sinh² r
  (`pair_number_not_O_exp_r`).

Not formalised: the Airy asymptotics eqs. (5), (6) / (M2), (M3) (Mathlib has no Airy
functions; they agree with DLMF 9.7.5, 9.7.9); the FDTD scheme (M4)–(M10); the
nonlinear soliton dynamics; the normal-ordering origin of the Kerr coefficients in
(M18) (checked by hand: :(a†+b†)²(a+b)²: restricted to momentum-conserving terms
gives n_a² − n_a + n_b² − n_b + 4 n_a n_b). -/

namespace External.Photonics.KGapSolitonsSource

open Real Filter Topology

/-! ### 1. Eq. (2), linear: averaging the Mathieu equation gives eq. (3) -/

/-- Right-hand forcing of y'' + y = −G with G = (d − δ cos 2τ) y, y = A cos τ + B sin τ.
Variation of parameters gives A' = G sin τ, B' = −G cos τ. -/
noncomputable def forcing (d δ A B τ : ℝ) : ℝ :=
  (d - δ * Real.cos (2*τ)) * (A * Real.cos τ + B * Real.sin τ)

private theorem cont_ii (f : ℝ → ℝ) (hf : Continuous f) :
    IntervalIntegrable f MeasureTheory.volume 0 (2*π) := hf.intervalIntegrable _ _

private theorem int_sc1 : ∫ x in (0)..(2*π), Real.sin x ^ 1 * Real.cos x ^ (2*0+1) = 0 := by
  rw [integral_sin_pow_mul_cos_pow_odd]; simp

private theorem int_s3c1 : ∫ x in (0)..(2*π), Real.sin x ^ 3 * Real.cos x ^ (2*0+1) = 0 := by
  rw [integral_sin_pow_mul_cos_pow_odd]; simp

private theorem int_s1c3 : ∫ x in (0)..(2*π), Real.sin x ^ 1 * Real.cos x ^ (2*1+1) = 0 := by
  rw [integral_sin_pow_mul_cos_pow_odd]; simp

private theorem int_s2 : ∫ x in (0)..(2*π), Real.sin x ^ 2 = π := by
  rw [integral_sin_sq]; first | (simp; done) | (simp; ring)

private theorem int_c2 : ∫ x in (0)..(2*π), Real.cos x ^ 2 = π := by
  rw [integral_cos_sq]; first | (simp; done) | (simp; ring)

private theorem int_s4 : ∫ x in (0)..(2*π), Real.sin x ^ 4 = 3*π/4 := by
  have h := integral_sin_pow (a := 0) (b := 2*π) (n := 2)
  rw [int_s2] at h
  simp at h
  rw [h]; ring

private theorem int_c4 : ∫ x in (0)..(2*π), Real.cos x ^ 4 = 3*π/4 := by
  have h := integral_cos_pow (a := 0) (b := 2*π) (n := 2)
  rw [int_c2] at h
  simp at h
  rw [h]; ring

/-- Period average of G sin τ: the slow equation A' = (d/2 + δ/4) B. -/
theorem avg_sin (d δ A B : ℝ) :
    (1/(2*π)) * ∫ τ in (0)..(2*π), forcing d δ A B τ * Real.sin τ = (d/2 + δ/4) * B := by
  have hpt : ∀ τ, forcing d δ A B τ * Real.sin τ =
      ((d - δ)*A) * (Real.sin τ ^ 1 * Real.cos τ ^ (2*0+1)) + ((d - δ)*B) * Real.sin τ ^ 2
      + (2*δ*A) * (Real.sin τ ^ 3 * Real.cos τ ^ (2*0+1)) + (2*δ*B) * Real.sin τ ^ 4 := by
    intro τ
    have hsc := Real.sin_sq_add_cos_sq τ
    unfold forcing
    rw [Real.cos_two_mul]
    linear_combination (-2*δ*(A*Real.cos τ*Real.sin τ + B*Real.sin τ^2)) * hsc
  have hπ : π ≠ 0 := Real.pi_ne_zero
  simp_rw [hpt]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add]
  rotate_left
  all_goals try (exact cont_ii _ (by fun_prop))
  simp only [intervalIntegral.integral_const_mul]
  rw [int_sc1, int_s2, int_s3c1, int_s4]
  first | (field_simp; done) | (field_simp; ring)

/-- Period average of G cos τ: the slow equation B' = −(d/2 − δ/4) A. -/
theorem avg_cos (d δ A B : ℝ) :
    (1/(2*π)) * ∫ τ in (0)..(2*π), forcing d δ A B τ * Real.cos τ = (d/2 - δ/4) * A := by
  have hpt : ∀ τ, forcing d δ A B τ * Real.cos τ =
      ((d + δ)*A) * Real.cos τ ^ 2 + ((d + δ)*B) * (Real.sin τ ^ 1 * Real.cos τ ^ (2*0+1))
      + (-(2*δ*A)) * Real.cos τ ^ 4 + (-(2*δ*B)) * (Real.sin τ ^ 1 * Real.cos τ ^ (2*1+1)) := by
    intro τ
    unfold forcing
    rw [Real.cos_two_mul]
    ring
  have hπ : π ≠ 0 := Real.pi_ne_zero
  simp_rw [hpt]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add]
  rotate_left
  all_goals try (exact cont_ii _ (by fun_prop))
  simp only [intervalIntegral.integral_const_mul]
  rw [int_c2, int_sc1, int_c4, int_s1c3]
  first | (field_simp; done) | (field_simp; ring)

/-- The averaged flow A' = p B, B' = −q A has a nontrivial exponential mode e^{μτ}
iff μ² = −pq. -/
theorem averaged_flow_iff (p q μ : ℝ) :
    (∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧ μ*A = p*B ∧ μ*B = -q*A) ↔ μ^2 = -(p*q) := by
  constructor
  · rintro ⟨A, B, hne, h1, h2⟩
    have hA : (μ^2 + p*q)*A = 0 := by linear_combination μ*h1 + p*h2
    have hB : (μ^2 + p*q)*B = 0 := by linear_combination μ*h2 - q*h1
    have : μ^2 + p*q = 0 := by
      rcases hne with h | h
      · exact (mul_eq_zero.mp hA).resolve_right h
      · exact (mul_eq_zero.mp hB).resolve_right h
    linarith
  · intro h
    by_cases hc : p = 0 ∧ μ = 0
    · refine ⟨0, 1, Or.inr one_ne_zero, ?_, ?_⟩
      · rw [hc.1, hc.2]; ring
      · rw [hc.2]; ring
    · refine ⟨p, μ, ?_, by ring, ?_⟩
      · by_contra hz; push_neg at hz; exact hc hz
      · linear_combination h

/-- Eq. (3): the paper's μ = ½√((δ/2)² − d²) is exactly the averaged rate,
μ² = −(d/2 + δ/4)(d/2 − δ/4). -/
theorem eq3_rate (d δ : ℝ) (h : d^2 ≤ (δ/2)^2) :
    ((1/2) * Real.sqrt ((δ/2)^2 - d^2))^2 = -((d/2 + δ/4) * (d/2 - δ/4)) := by
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  ring

/-! ### 2. The ramp step between eqs. (3) and (4) -/

/-- With the paper's μ (factor ½) and the band-edge condition (δ̃₀/2)² = d̃²,
μ²(τ) = (δ̃₀γ/8) τ + (γ²/16) τ². -/
theorem ramp_mu_sq (δ0 γ d τ : ℝ) (hedge : (δ0/2)^2 = d^2) :
    (1/4) * (((δ0 + γ*τ)/2)^2 - d^2) = δ0*γ/8 * τ + γ^2/16 * τ^2 := by
  linear_combination (1/4) * hedge

/-- The printed coefficient η = δ̃₀γ/2 agrees with the derived δ̃₀γ/8 only in the
degenerate case δ̃₀γ = 0. -/
theorem printed_eta_factor (δ0 γ : ℝ) : δ0*γ/8 = δ0*γ/2 ↔ δ0*γ = 0 := by
  constructor <;> intro h <;> linarith

/-! ### 3. Eq. (4): rescaling to the Airy equation -/

/-- If f'' = ζ f and c³ = η, then y(τ) = f(cτ) satisfies y'' = η τ y. -/
theorem airy_rescale (f f' : ℝ → ℝ) (c η : ℝ) (hc : c^3 = η)
    (hf : ∀ z, HasDerivAt f (f' z) z) (hf' : ∀ z, HasDerivAt f' (z * f z) z) (τ : ℝ) :
    HasDerivAt (fun t => f (c*t)) (c * f' (c*τ)) τ ∧
      HasDerivAt (fun t => c * f' (c*t)) (η*τ * f (c*τ)) τ := by
  have hl : HasDerivAt (fun y : ℝ => c*y) (c*1) τ := (hasDerivAt_id' τ).const_mul c
  constructor
  · have h : HasDerivAt (fun t => f (c*t)) (f' (c*τ) * (c*1)) τ := (hf (c*τ)).comp τ hl
    convert h using 1; ring
  · have h : HasDerivAt (fun t => c * f' (c*t)) (c * ((c*τ) * f (c*τ) * (c*1))) τ :=
      ((hf' (c*τ)).comp τ hl).const_mul c
    convert h using 1
    rw [← hc]; ring

theorem cube_root_exists (η : ℝ) (hη : 0 ≤ η) : (η ^ ((3:ℕ)⁻¹ : ℝ))^3 = η :=
  Real.rpow_inv_natCast_pow hη (by norm_num)

/-! ### 4. Methods M13–M16: Bogoliubov amplification -/

open Complex in
/-- Rotating-frame Heisenberg equations for (a_k, a_{−k}^†) from
H = −(Δ/2)(n_k + n_{−k}) + g(a_k^† a_{−k}^† + a_k a_{−k}) (δ = Δ/2):
ȧ = iδ a − i g b, ḃ = i g a − iδ b. A nontrivial mode e^{wt} exists iff w² = g² − δ². -/
theorem bogoliubov_char (w δ g : ℂ) :
    (∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ w*a = I*δ*a - I*g*b ∧ w*b = I*g*a - I*δ*b) ↔
      w^2 = g^2 - δ^2 := by
  constructor
  · rintro ⟨a, b, hne, h1, h2⟩
    have ha : (w^2 + δ^2 - g^2)*a = 0 := by
      linear_combination (w + I*δ)*h1 + (-I*g)*h2 + (δ^2 - g^2)*a*Complex.I_sq
    have hb : (w^2 + δ^2 - g^2)*b = 0 := by
      linear_combination (w - I*δ)*h2 + (I*g)*h1 + (δ^2 - g^2)*b*Complex.I_sq
    have : w^2 + δ^2 - g^2 = 0 := by
      rcases hne with h | h
      · exact (mul_eq_zero.mp ha).resolve_right h
      · exact (mul_eq_zero.mp hb).resolve_right h
    linear_combination this
  · intro h
    by_cases hc : g = 0 ∧ w = I*δ
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_, ?_⟩
      · rw [hc.1, hc.2]; ring
      · rw [hc.1]; ring
    · refine ⟨-I*g, w - I*δ, ?_, by ring, ?_⟩
      · by_contra hz
        push_neg at hz
        have hg : g = 0 := by simpa [Complex.I_ne_zero] using hz.1
        exact hc ⟨hg, sub_eq_zero.mp hz.2⟩
      · linear_combination h + (g^2 - δ^2)*Complex.I_sq

/-- M13: a real growth rate Γ > 0 exists iff |Δ| < 2g (the quantum k-gap). -/
theorem kgap_iff (g Δ : ℝ) (hg : 0 < g) :
    (∃ Γ : ℝ, 0 < Γ ∧ Γ^2 = g^2 - (Δ/2)^2) ↔ |Δ| < 2*g := by
  constructor
  · rintro ⟨Γ, hΓ, h⟩
    have h2 : Δ^2 < (2*g)^2 := by nlinarith
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' h2 (by linarith))
  · intro h
    have hb := abs_lt.mp h
    have hpos : 0 < g^2 - (Δ/2)^2 := by nlinarith
    exact ⟨Real.sqrt (g^2 - (Δ/2)^2), Real.sqrt_pos.mpr hpos, Real.sq_sqrt hpos.le⟩

/-- M13 combined with the eigenproblem: a real exponentially growing mode exists iff |Δ| < 2g. -/
theorem growing_mode_iff (g Δ : ℝ) (hg : 0 < g) :
    (∃ Γ : ℝ, 0 < Γ ∧ ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧
        (Γ:ℂ)*a = Complex.I*((Δ/2:ℝ):ℂ)*a - Complex.I*(g:ℂ)*b ∧
        (Γ:ℂ)*b = Complex.I*(g:ℂ)*a - Complex.I*((Δ/2:ℝ):ℂ)*b) ↔ |Δ| < 2*g := by
  rw [← kgap_iff g Δ hg]
  apply exists_congr
  intro Γ
  apply and_congr_right
  intro _
  rw [bogoliubov_char]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

open Complex in
/-- M14–M15 at the gap centre Δ = 0: u = cosh gt, v = −i sinh gt solve ȧ = −i g b, ḃ = i g a. -/
theorem bogoliubov_centre (g : ℝ) (a0 b0 : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (Real.cosh (g*t) : ℂ)*a0 - I*(Real.sinh (g*t) : ℂ)*b0)
      (-I*g*((Real.cosh (g*t) : ℂ)*b0 + I*(Real.sinh (g*t) : ℂ)*a0)) t ∧
    HasDerivAt (fun t : ℝ => (Real.cosh (g*t) : ℂ)*b0 + I*(Real.sinh (g*t) : ℂ)*a0)
      (I*g*((Real.cosh (g*t) : ℂ)*a0 - I*(Real.sinh (g*t) : ℂ)*b0)) t := by
  have hc : HasDerivAt (fun t : ℝ => ((Real.cosh (g*t) : ℝ) : ℂ)) ((Real.sinh (g*t) * g : ℝ) : ℂ) t :=
    (by simpa using ((hasDerivAt_id t).const_mul g).cosh :
      HasDerivAt (fun t => Real.cosh (g*t)) (Real.sinh (g*t) * g) t).ofReal_comp
  have hs : HasDerivAt (fun t : ℝ => ((Real.sinh (g*t) : ℝ) : ℂ)) ((Real.cosh (g*t) * g : ℝ) : ℂ) t :=
    (by simpa using ((hasDerivAt_id t).const_mul g).sinh :
      HasDerivAt (fun t => Real.sinh (g*t)) (Real.cosh (g*t) * g) t).ofReal_comp
  constructor
  · convert (hc.mul_const a0).sub ((hs.const_mul I).mul_const b0) using 1
    simp only [Complex.ofReal_mul]
    linear_combination (-(g:ℂ)*(Real.sinh (g*t) : ℂ)*a0) * Complex.I_sq
  · convert (hc.mul_const b0).add ((hs.const_mul I).mul_const a0) using 1
    simp only [Complex.ofReal_mul]
    linear_combination (-(g:ℂ)*(Real.sinh (g*t) : ℂ)*b0) * Complex.I_sq

/-- M16: the transformation is canonical, |u|² − |v|² = 1. -/
theorem canonical (r : ℝ) :
    Complex.normSq (Real.cosh r : ℂ) - Complex.normSq (-Complex.I * (Real.sinh r : ℂ)) = 1 := by
  simp only [Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_I, Complex.normSq_ofReal]
  have h := Real.cosh_sq (x := r)
  linear_combination h

open Complex in
/-- Correspondence with the existing reduced model `KGapSolitons.pair_solution`:
for any solution of the centre equations, the quadrature B = −i b obeys the real-form
system a' = g B, B' = g a. The reduced model is therefore exactly M14–M15 at Δ = 0. -/
theorem reduced_model_is_centre_quadrature (g : ℝ) (a b : ℝ → ℂ) (t : ℝ)
    (ha : HasDerivAt a (-I*g*b t) t) (hb : HasDerivAt b (I*g*a t) t) :
    HasDerivAt a (g * (-I * b t)) t ∧ HasDerivAt (fun s => -I * b s) (g * a t) t := by
  constructor
  · convert ha using 1; ring
  · convert hb.const_mul (-I) using 1
    linear_combination ((g:ℂ) * a t) * Complex.I_sq

/-! ### 5. M17, M19, M20: two-mode squeezed vacuum statistics -/

/-- Geometric (thermal) moments: normalisation, mean, second moment. -/
theorem geometric_moments (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun n : ℕ => (1 - x) * x^n) 1 ∧
      HasSum (fun n : ℕ => (1 - x) * x^n * n) (x/(1 - x)) ∧
      HasSum (fun n : ℕ => (1 - x) * x^n * (n:ℝ)^2) (x*(1 + x)/(1 - x)^2) := by
  have hx1 : 1 - x ≠ 0 := by intro h; linarith
  have hx : ‖x‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg h0]
  have hg := hasSum_geometric_of_lt_one h0 h1
  have h1s : HasSum (fun n : ℕ => (n:ℝ) * x^n) (x/(1 - x)^2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hx
  have hT : Summable (fun n : ℕ => (n:ℝ)^2 * x^n) := summable_pow_mul_geometric_of_norm_lt_one 2 hx
  set T := ∑' n : ℕ, (n:ℝ)^2 * x^n with hTdef
  have hA : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ)^2 * x^(n + 1)) T := by
    have := (hasSum_nat_add_iff' 1).mpr hT.hasSum
    simpa using this
  have hB : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ)^2 * x^(n + 1))
      (x*(T + 2*(x/(1 - x)^2) + (1 - x)⁻¹)) := by
    have := ((hT.hasSum.add (h1s.mul_left 2)).add hg).mul_left x
    convert this using 1
    funext n; push_cast; ring
  have key : T = x*(T + 2*(x/(1 - x)^2) + (1 - x)⁻¹) := hA.unique hB
  have e : T*(1 - x) = x*(2*(x/(1 - x)^2) + (1 - x)⁻¹) := by linear_combination key
  have e2 : x*(2*(x/(1 - x)^2) + (1 - x)⁻¹)*(1 - x)^2 = x*(1 + x) := by
    field_simp; ring
  have hTv : T*(1 - x)^3 = x*(1 + x) := by linear_combination (1 - x)^2 * e + e2
  have hTval : T = x*(1 + x)/(1 - x)^3 := by
    rw [eq_div_iff (pow_ne_zero 3 hx1)]; exact hTv
  refine ⟨?_, ?_, ?_⟩
  · convert hg.mul_left (1 - x) using 1; field_simp
  · convert h1s.mul_left (1 - x) using 1
    · funext n; ring
    · first | (field_simp; done) | (field_simp; ring)
  · convert hT.hasSum.mul_left (1 - x) using 1
    · funext n; ring
    · rw [← hTdef, hTval]
      first | (field_simp; done) | (field_simp; ring)

theorem tanh_sq_eq (r : ℝ) : Real.tanh r ^ 2 = Real.sinh r ^ 2 / (Real.sinh r ^ 2 + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, Real.cosh_sq]

/-- M17: |c_n|² = (1/cosh² r) tanh^{2n} r equals (1 − x) xⁿ with x = tanh² r. -/
theorem tmsv_weight (r : ℝ) (n : ℕ) :
    (1/Real.cosh r)^2 * (Real.tanh r ^ 2)^n = (1 - Real.tanh r ^ 2) * (Real.tanh r ^ 2)^n := by
  have h : (1/Real.cosh r)^2 = 1 - Real.tanh r ^ 2 := by
    rw [tanh_sq_eq, div_pow, one_pow, Real.cosh_sq]
    have : Real.sinh r ^ 2 + 1 ≠ 0 := by positivity
    first | (field_simp; done) | (field_simp; ring)
  rw [h]

/-- M17: normalisation, N = sinh² r, and ⟨n²⟩ = 2N² + N for the two-mode squeezed vacuum. -/
theorem tmsv_moments (r : ℝ) :
    HasSum (fun n : ℕ => (1/Real.cosh r)^2 * (Real.tanh r ^ 2)^n) 1 ∧
      HasSum (fun n : ℕ => (1/Real.cosh r)^2 * (Real.tanh r ^ 2)^n * n) (Real.sinh r ^ 2) ∧
      HasSum (fun n : ℕ => (1/Real.cosh r)^2 * (Real.tanh r ^ 2)^n * (n:ℝ)^2)
        (2*(Real.sinh r ^ 2)^2 + Real.sinh r ^ 2) := by
  set s := Real.sinh r ^ 2 with hs
  have s0 : 0 ≤ s := by positivity
  have hx : Real.tanh r ^ 2 = s/(s + 1) := tanh_sq_eq r
  have x0 : 0 ≤ s/(s + 1) := by positivity
  have x1 : s/(s + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  obtain ⟨m0, m1, m2⟩ := geometric_moments (s/(s + 1)) x0 x1
  have hw : ∀ n : ℕ, (1/Real.cosh r)^2 * (Real.tanh r ^ 2)^n = (1 - s/(s + 1)) * (s/(s + 1))^n := by
    intro n; rw [tmsv_weight, hx]
  have hs1 : s + 1 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · simp only [hw]; exact m0
  · simp only [hw]; convert m1 using 1; first | (field_simp; done) | (field_simp; ring)
  · simp only [hw]; convert m2 using 1; first | (field_simp; done) | (field_simp; ring)

/-- Eq. (8)/M20 HBT cross-correlation. -/
noncomputable def gHBT (r τ τc : ℝ) : ℝ := 1 + (1 + 1/Real.sinh r ^ 2) * Real.exp (-τ^2/τc^2)

/-- M20 at τ = 0 equals the M19 ratio ⟨n_s n_i⟩/(⟨n_s⟩⟨n_i⟩) of the two-mode squeezed
vacuum, which is supported on |n, n⟩ so that n_s n_i = n² and ⟨n_s⟩ = ⟨n_i⟩ = N. -/
theorem gHBT_zero_eq_m19 (r τc : ℝ) (hr : Real.sinh r ≠ 0) (M1 M2 : ℝ)
    (h1 : HasSum (fun n : ℕ => (1/Real.cosh r)^2 * (Real.tanh r ^ 2)^n * n) M1)
    (h2 : HasSum (fun n : ℕ => (1/Real.cosh r)^2 * (Real.tanh r ^ 2)^n * (n:ℝ)^2) M2) :
    gHBT r 0 τc = M2 / (M1 * M1) := by
  obtain ⟨_, m1, m2⟩ := tmsv_moments r
  rw [h1.unique m1, h2.unique m2]
  unfold gHBT
  have : Real.sinh r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, mul_one]
  first | (field_simp; done) | (field_simp; ring)

theorem gHBT_large_delay (r τc : ℝ) (hτc : τc ≠ 0) :
    Tendsto (fun τ => gHBT r τ τc) atTop (𝓝 1) := by
  unfold gHBT
  have hq : Tendsto (fun τ : ℝ => -τ^2/τc^2) atTop atBot := by
    have hp : 0 < τc^2 := by positivity
    have h2 : Tendsto (fun τ : ℝ => τ^2/τc^2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).atTop_div_const hp
    have h3 := tendsto_neg_atTop_atBot.comp h2
    convert h3 using 1
    funext τ; simp only [Function.comp]; ring
  have he := (Real.tendsto_exp_atBot.comp hq)
  have := (he.const_mul (1 + 1/Real.sinh r ^ 2)).const_add 1
  simpa using this

/-! ### 6. M21, M22: the HOM visibility -/

/-- M21. -/
noncomputable def Vis (r : ℝ) : ℝ := 1 - (Real.cosh r/(Real.cosh r + 1))^2

theorem Vis_eq (r : ℝ) :
    Vis r = (2*Real.cosh r + 1)/(Real.cosh r + 1)^2 := by
  have : Real.cosh r + 1 ≠ 0 := by have := Real.cosh_pos r; linarith
  unfold Vis; first | (field_simp; done) | (field_simp; ring)

theorem Vis_zero : Vis 0 = 3/4 := by unfold Vis; norm_num

theorem Vis_bounds (r : ℝ) : 0 < Vis r ∧ Vis r ≤ 3/4 := by
  have hC := Real.one_le_cosh r
  rw [Vis_eq]
  constructor
  · exact div_pos (by linarith) (by positivity)
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ Real.cosh r - 1) (by linarith : (0:ℝ) ≤ 3*Real.cosh r + 1)]

theorem Vis_tendsto_zero : Tendsto Vis atTop (𝓝 0) := by
  have hb : ∀ r : ℝ, Vis r ≤ 4 * Real.exp (-r) := by
    intro r
    have hC := Real.one_le_cosh r
    have hce : Real.exp r / 2 ≤ Real.cosh r := by
      rw [Real.cosh_eq]; have := Real.exp_pos (-r); linarith
    have hu : 0 < Real.exp (-r) := Real.exp_pos _
    have hue : Real.exp (-r) * Real.exp r = 1 := by rw [← Real.exp_add]; simp
    have h1 : 1/2 ≤ Real.exp (-r) * Real.cosh r := by
      nlinarith [mul_le_mul_of_nonneg_left hce hu.le]
    rw [Vis_eq, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0:ℝ) ≤ Real.cosh r + 1),
      mul_pos hu (by linarith : (0:ℝ) < Real.cosh r + 1)]
  have ht : Tendsto (fun r : ℝ => 4 * Real.exp (-r)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 4
  exact squeeze_zero (fun r => (Vis_bounds r).1.le) hb ht

/-- M22 at τ = 0: the HOM coincidence floor is (cosh r/(cosh r + 1))² ≥ 1/4. -/
theorem gHOM_zero_ge (r : ℝ) : 1/4 ≤ 1 - Vis r := by
  have := (Vis_bounds r).2; linarith

/-! ### 7. The standard threshold-detector HOM model of the two-mode squeezed vacuum

Lossless 50:50 beam splitter c = (s + i)/√2, d = (s − i)/√2, ideal threshold detectors,
coincidence probability normalised by its value for fully distinguishable (large-delay)
photons, matching the paper's "unit background" normalisation of M22.

For the pair component |n, n⟩:
* indistinguishable: (a_s†)ⁿ(a_i†)ⁿ/n! ↦ (c†² − d†²)ⁿ/(2ⁿ n!), so the output has an even
  number of photons in each port and P(all in one port) = C(2n, n)/4ⁿ; coincidence
  probability `cInd n` = 1 − 2 C(2n,n)/4ⁿ (n ≥ 1), and `cInd 1 = 0` is the HOM effect;
* distinguishable: every photon chooses a port independently, `cDist n` = 1 − 2·4⁻ⁿ. -/

/-- Two-photon HOM amplitude: the permanent of the 50:50 matrix vanishes. -/
theorem hom_two_photon_amplitude : (1/Real.sqrt 2)^2 * (1*(-1) + 1*1) = (0:ℝ) := by ring

noncomputable def cInd (n : ℕ) : ℝ := if n = 0 then 0 else 1 - 2 * (n.centralBinom : ℝ) / 4^n
noncomputable def cDist (n : ℕ) : ℝ := if n = 0 then 0 else 1 - 2 * (1/4 : ℝ)^n

theorem cInd_one : cInd 1 = 0 := by
  have : Nat.centralBinom 1 = 2 := by decide
  norm_num [cInd, this]

theorem cDist_one : cDist 1 = 1/2 := by norm_num [cDist]

theorem abs_cInd_le (n : ℕ) : |cInd n| ≤ 1 := by
  unfold cInd
  split_ifs with h
  · simp
  · have hb : (n.centralBinom : ℝ) ≤ 4^n := by
      have h1 : n.centralBinom < 2^(2*n) := by
        rw [Nat.centralBinom_eq_two_mul_choose]
        exact Nat.choose_le_two_pow _ _ (by omega)
      have h2 : (2:ℕ)^(2*n) = 4^n := by rw [pow_mul]; norm_num
      have h3 : n.centralBinom < 4^n := h2 ▸ h1
      exact_mod_cast h3.le
    have h4 : (0:ℝ) < 4^n := by positivity
    have h0 : (0:ℝ) ≤ n.centralBinom := by positivity
    rw [abs_le]
    constructor
    · have : 2 * (n.centralBinom : ℝ) / 4^n ≤ 2 := by
        rw [div_le_iff₀ h4]; linarith
      linarith
    · have : 0 ≤ 2 * (n.centralBinom : ℝ) / 4^n := by positivity
      linarith

theorem cDist_bounds (n : ℕ) : 0 ≤ cDist n ∧ cDist n ≤ 1 := by
  unfold cDist
  split_ifs with h
  · simp
  · have hle : (1/4 : ℝ)^n ≤ (1/4)^1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hpos : (0:ℝ) ≤ (1/4)^n := by positivity
    norm_num at hle
    constructor <;> linarith

/-- Coincidences at zero delay are at most x² (only pairs n ≥ 2 contribute). -/
theorem pInd_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    ∑' n : ℕ, (1 - x) * x^n * cInd n ≤ x^2 := by
  have hp := (geometric_moments x h0 h1).1
  have hx1 : 0 ≤ 1 - x := by linarith
  have hf : Summable (fun n : ℕ => (1 - x) * x^n * cInd n) := by
    refine Summable.of_norm_bounded _ hp.summable (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hx1 (pow_nonneg h0 n))]
    exact mul_le_of_le_one_right (mul_nonneg hx1 (pow_nonneg h0 n)) (abs_cInd_le n)
  rw [← hf.sum_add_tsum_nat_add 2]
  have hc0 : cInd 0 = 0 := by simp [cInd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hc0, cInd_one, mul_zero, zero_add]
  have hg : HasSum (fun n : ℕ => (1 - x) * x^(n + 2)) (x^2) := by
    have := (hasSum_geometric_of_lt_one h0 h1).mul_left ((1 - x) * x^2)
    have hx1' : 1 - x ≠ 0 := by intro h; linarith
    convert this using 1
    · funext n; ring
    · first | (field_simp; done) | (field_simp; ring)
  calc ∑' n : ℕ, (1 - x) * x^(n + 2) * cInd (n + 2)
      ≤ ∑' n : ℕ, (1 - x) * x^(n + 2) :=
        Summable.tsum_le_tsum (fun n => mul_le_of_le_one_right (mul_nonneg hx1 (pow_nonneg h0 _))
          ((abs_le.mp (abs_cInd_le (n + 2))).2)) ((summable_nat_add_iff 2).mpr hf) hg.summable
    _ = x^2 := hg.tsum_eq

/-- Coincidences at large delay are at least the single-pair contribution x(1 − x)/2. -/
theorem pDist_ge (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    (1 - x) * x / 2 ≤ ∑' n : ℕ, (1 - x) * x^n * cDist n := by
  have hp := (geometric_moments x h0 h1).1
  have hx1 : 0 ≤ 1 - x := by linarith
  have hf : Summable (fun n : ℕ => (1 - x) * x^n * cDist n) := by
    refine Summable.of_norm_bounded _ hp.summable (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hx1 (pow_nonneg h0 n)),
      abs_of_nonneg (cDist_bounds n).1]
    exact mul_le_of_le_one_right (mul_nonneg hx1 (pow_nonneg h0 n)) (cDist_bounds n).2
  have := hf.le_tsum 1 (fun j _ => mul_nonneg (mul_nonneg hx1 (pow_nonneg h0 j)) (cDist_bounds j).1)
  rw [cDist_one] at this
  linarith

/-- The standard model's normalised zero-delay coincidence is below 1/4 whenever
x = tanh² r ∈ (0, 1/9), while M22 gives 1 − V(r) ≥ 1/4 for every r. Hence M21 is not the
standard threshold-detector visibility; in the standard model V → 1 as r → 0. -/
theorem m21_not_standard_threshold_model (r : ℝ) (hs0 : 0 < Real.sinh r ^ 2)
    (hs : Real.sinh r ^ 2 < 1/8) :
    (∑' n : ℕ, (1 - Real.tanh r ^ 2) * (Real.tanh r ^ 2)^n * cInd n) /
      (∑' n : ℕ, (1 - Real.tanh r ^ 2) * (Real.tanh r ^ 2)^n * cDist n) < 1 - Vis r := by
  set s := Real.sinh r ^ 2
  have hx : Real.tanh r ^ 2 = s/(s + 1) := tanh_sq_eq r
  rw [hx]
  set x := s/(s + 1) with hxdef
  have x0 : 0 < x := div_pos hs0 (by linarith)
  have x9 : x < 1/9 := by rw [hxdef, div_lt_iff₀ (by linarith)]; linarith
  have x1 : x < 1 := by linarith
  have hI := pInd_le x x0.le x1
  have hD := pDist_ge x x0.le x1
  have hDpos : 0 < (1 - x) * x / 2 := by
    have : 0 < 1 - x := by linarith
    exact div_pos (mul_pos this x0) (by norm_num)
  have hfloor := gHOM_zero_ge r
  have hlt : x^2 < (1/4) * ((1 - x) * x / 2) := by nlinarith [mul_lt_mul_of_pos_left x9 x0]
  calc (∑' n : ℕ, (1 - x) * x^n * cInd n) / (∑' n : ℕ, (1 - x) * x^n * cDist n)
      < 1/4 := by
        rw [div_lt_iff₀ (by linarith)]
        linarith
    _ ≤ 1 - Vis r := hfloor

/-- The hypotheses of `m21_not_standard_threshold_model` are satisfiable. -/
theorem m21_witness : 0 < Real.sinh (Real.arsinh (1/3)) ^ 2 ∧
    Real.sinh (Real.arsinh (1/3)) ^ 2 < 1/8 := by
  rw [Real.sinh_arsinh]; norm_num

/-! ### 8. Main text: "the photon-pair number grows ∝ e^r" -/

/-- N(r) = sinh² r is not O(e^r): for every C some r ≥ 0 has C e^r < sinh² r. -/
theorem pair_number_not_O_exp_r (C : ℝ) : ∃ r : ℝ, 0 ≤ r ∧ C * Real.exp r < Real.sinh r ^ 2 := by
  set u := 4*|C| + 3 with hu
  have hC := abs_nonneg C
  have hu1 : 1 ≤ u := by linarith
  have hupos : 0 < u := by linarith
  refine ⟨Real.log u, Real.log_nonneg hu1, ?_⟩
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hupos]
  have hinv : u⁻¹ * u = 1 := inv_mul_cancel₀ hupos.ne'
  have hi0 : 0 ≤ u⁻¹ := inv_nonneg.mpr hupos.le
  have hi1 : u⁻¹ ≤ 1 := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ u - 1) hi0]
  have hsl : (u - 1)/2 ≤ (u - u⁻¹)/2 := by linarith
  have hs0 : 0 ≤ (u - 1)/2 := by linarith
  have hsq : ((u - 1)/2)^2 ≤ ((u - u⁻¹)/2)^2 := pow_le_pow_left₀ hs0 hsl 2
  have hCu : C * u ≤ |C| * u := mul_le_mul_of_nonneg_right (le_abs_self C) hupos.le
  have e1 : ((u - 1)/2)^2 = 4*|C|^2 + 4*|C| + 1 := by rw [hu]; ring
  have e2 : |C| * u = 4*|C|^2 + 3*|C| := by rw [hu]; ring
  calc C * u ≤ |C| * u := hCu
    _ = 4*|C|^2 + 3*|C| := e2
    _ < 4*|C|^2 + 4*|C| + 1 := by linarith
    _ = ((u - 1)/2)^2 := e1.symm
    _ ≤ ((u - u⁻¹)/2)^2 := hsq

/-- The exact identity sinh² r = (e^{2r} − 2 + e^{−2r})/4: N grows as e^{2r}/4. -/
theorem pair_number_exact (r : ℝ) :
    Real.sinh r ^ 2 = (Real.exp (2*r) - 2 + Real.exp (-(2*r)))/4 := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (2*r) = Real.exp r ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1 <;> push_cast <;> ring
  have h2 : Real.exp (-(2*r)) = Real.exp (-r) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1 <;> push_cast <;> ring
  have h3 : Real.exp r * Real.exp (-r) = 1 := by rw [← Real.exp_add]; simp
  rw [h1, h2]
  linear_combination (-1/2) * h3

/-! ### 9. M18 / eq. (7): conservation of Q = n_k − n_{−k} on the Fock basis -/

/-- Matrix element ⟨m', n'| H_eff |m, n⟩ of (M18) (units ħ = 1). -/
noncomputable def heff (κ U : ℝ) (m n m' n' : ℕ) : ℝ :=
  (if m' = m + 1 ∧ n' = n + 1 then κ * Real.sqrt ((m + 1) * (n + 1)) else 0)
  + (if m' + 1 = m ∧ n' + 1 = n then κ * Real.sqrt (m * n) else 0)
  + (if m' = m ∧ n' = n then U/2 * ((m:ℝ)^2 + (n:ℝ)^2 + 4*m*n - m - n) else 0)

theorem heff_conserves_Q (κ U : ℝ) (m n m' n' : ℕ) (h : heff κ U m n m' n' ≠ 0) :
    (m' : ℤ) - n' = (m : ℤ) - n := by
  unfold heff at h
  split_ifs at h with h1 h2 h3 <;> first | omega | simp at h

/-- The paired subspace {|n, n⟩} is invariant: H_eff connects |n, n⟩ only to |n', n'⟩. -/
theorem paired_subspace_invariant (κ U : ℝ) (n m' n' : ℕ) (h : heff κ U n n m' n' ≠ 0) :
    m' = n' := by
  have := heff_conserves_Q κ U n n m' n' h
  omega

end External.Photonics.KGapSolitonsSource
```

## `External/Photonics/NonlinearTimeCrystals.lean` (123 lines)

```lean
import Mathlib

/-! WCT-09: Nonlinear wave dynamics in photonic time crystals
Source: https://doi.org/10.48550/arXiv.2608.13743
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-09.md for the exact research obligation.
Fourth pass (source-verified, arXiv 2608.13743v1): the source's reduction chain eqs. (6)–(16) is in `NonlinearTimeCrystalsSource`; the averaged-tongue results here are reduced models.
-/

namespace External.Photonics.NonlinearTimeCrystals

noncomputable def cubicRestoring (a b x : ℝ) : ℝ := a*x + b*x^3

theorem odd_restoring (a b x : ℝ) : cubicRestoring a b (-x) = -cubicRestoring a b x := by
  unfold cubicRestoring
  ring

/-- Nonlinear Mathieu restoring coefficient, with modulation imposed externally.
Parameterization is a conventional reduced form, pending exact source normalization. -/
noncomputable def mathieuRestoring (a q b t x : ℝ) : ℝ :=
    (a-2*q*Real.cos (2*t))*x+b*x^3

theorem unmodulated_restoring (a b t x : ℝ) :
    mathieuRestoring a 0 b t x = cubicRestoring a b x := by
  simp [mathieuRestoring, cubicRestoring]

theorem mathieu_odd (a q b t x : ℝ) :
    mathieuRestoring a q b t (-x) = -mathieuRestoring a q b t x := by
  unfold mathieuRestoring
  ring

/-- First-tongue discriminant of the conventional Mathieu rotating-wave
reduction with the reported constraint q=a*δ/2. The source normalization
and its relation to the full Maxwell system still require review. -/
noncomputable def gainDiscriminant (δ a : ℝ) : ℝ :=
    (a*δ/2)^2-(a-1)^2

noncomputable def gainCenter (δ : ℝ) : ℝ := 4/(4-δ^2)

/-- Completing the square recovers the reported exact reduced-model center. -/
theorem gain_gap (δ a : ℝ) (hd : 4-δ^2 ≠ 0) :
    gainDiscriminant δ (gainCenter δ) - gainDiscriminant δ a =
      (1-δ^2/4)*(a-gainCenter δ)^2 := by
  unfold gainDiscriminant gainCenter
  field_simp [hd]
  <;> ring

theorem gain_center_max (δ a : ℝ) (h : δ^2 < 4) :
    gainDiscriminant δ a ≤ gainDiscriminant δ (gainCenter δ) := by
  have hd : 4-δ^2 ≠ 0 := by linarith only [h]
  have hg := gain_gap δ a hd
  have hp : 0 ≤ (1-δ^2/4)*(a-gainCenter δ)^2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

theorem gain_center_unique (δ a : ℝ) (h : δ^2 < 4)
    (ha : a ≠ gainCenter δ) :
    gainDiscriminant δ a < gainDiscriminant δ (gainCenter δ) := by
  have hd : 4-δ^2 ≠ 0 := by linarith only [h]
  have hg := gain_gap δ a hd
  have hp : 0 < (1-δ^2/4)*(a-gainCenter δ)^2 :=
    mul_pos (by linarith) (sq_pos_of_ne_zero (sub_ne_zero.mpr ha))
  linarith


/-! ## First-tongue averaged dynamics

Averaging the Mathieu equation `x'' + (a - 2q cos 2t) x = 0` at the first
resonance with `x ≈ A cos t + B sin t`, `σ = a - 1`, gives the linear system
`A' = -p B`, `B' = r A` with `p = (σ+q)/2`, `r = (σ-q)/2`. (The averaging step
itself is a standard approximation and is not formalised.) For this system:

* `-p r = ((q² - σ²))/4`; with `σ = a-1`, `q = aδ/2` this is
  `gainDiscriminant δ a / 4` (`averaged_rate_eq_gain`).
* Inside the tongue (`-p r = κ² > 0`) there is an exact solution growing like
  `e^{κ t}` (`tongue_exponential_solution`).
* Outside (`p r > 0`) every solution conserves the definite form
  `r A² + p B²` and is therefore bounded (`outside_conserved`, `outside_bounded`).
-/

theorem averaged_rate_eq_gain (δ a : ℝ) :
    -(((a-1)+a*δ/2)/2 * (((a-1)-a*δ/2)/2)) = gainDiscriminant δ a / 4 := by
  unfold gainDiscriminant; ring

theorem tongue_exponential_solution (p r κ : ℝ) (hp : p ≠ 0) (hκ : κ^2 = -(p*r)) :
    let A : ℝ → ℝ := fun t => Real.exp (κ*t)
    let B : ℝ → ℝ := fun t => -(κ/p) * Real.exp (κ*t)
    ∀ t, HasDerivAt A (-p * B t) t ∧ HasDerivAt B (r * A t) t := by
  intro A B t
  have hexp : HasDerivAt (fun t => Real.exp (κ*t)) (Real.exp (κ*t) * κ) t := by
    have := ((hasDerivAt_id t).const_mul κ).exp
    simpa using this
  have hr' : r + κ^2/p = 0 := by
    rw [hκ, neg_div, mul_div_cancel_left₀ r hp]; ring
  constructor
  · convert hexp using 1
    simp only [B]; field_simp; ring
  · convert hexp.const_mul (-(κ/p)) using 1
    simp only [A]
    linear_combination (Real.exp (κ*t)) * hr'

theorem outside_conserved (p r : ℝ) (A B : ℝ → ℝ)
    (hA : ∀ t, HasDerivAt A (-p * B t) t) (hB : ∀ t, HasDerivAt B (r * A t) t) (t : ℝ) :
    r * A t ^ 2 + p * B t ^ 2 = r * A 0 ^ 2 + p * B 0 ^ 2 := by
  let E : ℝ → ℝ := fun s => r * A s ^ 2 + p * B s ^ 2
  have hE : ∀ s, HasDerivAt E 0 s := by
    intro s
    have h1 := ((hA s).pow 2).const_mul r
    have h2 := ((hB s).pow 2).const_mul p
    convert h1.add h2 using 1
    push_cast; ring
  have hc := is_const_of_deriv_eq_zero
    (fun s => (hE s).differentiableAt) (fun s => (hE s).deriv) t 0
  exact hc

theorem outside_bounded (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) (A B : ℝ → ℝ)
    (hA : ∀ t, HasDerivAt A (-p * B t) t) (hB : ∀ t, HasDerivAt B (r * A t) t) (t : ℝ) :
    A t ^ 2 ≤ (r * A 0 ^ 2 + p * B 0 ^ 2) / r := by
  rw [le_div_iff₀ hr]
  have := outside_conserved p r A B hA hB t
  nlinarith [sq_nonneg (B t)]

end External.Photonics.NonlinearTimeCrystals
```

## `External/Photonics/NonlinearTimeCrystalsSource.lean` (376 lines)

```lean
import Mathlib

/-! WCT-09 source layer: F. Biancalana, "Nonlinear wave dynamics in photonic time
crystals", arXiv:2608.13743v1 (PDF sha256 prefix ed845c9f; equations read from
the rendered pages 2–4).

Formalised source statements (reduction chain eq. (6) → (9) → (10,11) → (12,13)):
* eq. (9) with M = u + iv is equivalent to eqs. (10), (11) (`eq9_iff_eq10_11`);
* the polar form eqs. (12), (13), with cos 2θ = (u²−v²)/ρ, sin 2θ = 2uv/ρ (`polar_rho`, `polar_theta`);
* the Hamiltonian H = ρ[½(1−a) + (aΔ/4)cos 2θ] + (3/4)aρ² is conserved by
  eqs. (10), (11) (`hamiltonian_conserved`) and generates eqs. (12), (13) canonically
  (`hamiltonian_generates`);
* complete fixed-point classification inside the gap: the saddle (0,0) and the
  centres (0, ±√(((2+Δ)a−2)/(6a))) (`fixed_points_iff`);
* the eq. (7) gap edges, their width 4Δ/(4−Δ²) and centre 4/(4−Δ²), and the identity
  between the saddle growth rate and the earlier `gainDiscriminant`;
* the eq. (8) n = 2 edges as roots of the q = aΔ/2 boundary quadratics;
* the homoclinic level H = 0: ρ_max = Δ/3 + 2(a−1)/(3a) and eq. (15);
* eq. (16): HasDerivAt, ρ(0) = ρ_max, and the exact reduced ODE
  ρ̇² = (ρ²/4)[a²Δ² − (2(1−a) + 3aρ)²] on the homoclinic level.
Eqs. (18)–(20) were checked numerically only (residual ≤ 1e−10). Not formalised: the
averaging step from eq. (5) to eq. (6), and the coupled-mode spatial model. -/

namespace External.Photonics.NonlinearTimeCrystalsSource

open Complex

/-- Right-hand sides of eqs. (10), (11). -/
noncomputable def F1 (a Δ u v : ℝ) : ℝ := (1/2)*((1 + Δ/2)*a - 1)*v - (3/2)*a*(u^2 + v^2)*v
noncomputable def F2 (a Δ u v : ℝ) : ℝ := -(1/2)*((1 - Δ/2)*a - 1)*u + (3/2)*a*(u^2 + v^2)*u

theorem real_add_I_mul_eq_zero (X Y : ℝ) : (X:ℂ) + I*(Y:ℂ) = 0 ↔ X = 0 ∧ Y = 0 := by
  constructor
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

/-- Eq. (9) at one instant, with Ṁ = du + i dv, is equivalent to eqs. (10), (11). -/
theorem eq9_iff_eq10_11 (a Δ u v du dv : ℝ) :
    I*((du:ℂ) + I*(dv:ℂ)) + (1/2)*(1 - (a:ℂ))*((u:ℂ) + I*(v:ℂ))
      + (1/4)*(a:ℂ)*(Δ:ℂ)*((u:ℂ) - I*(v:ℂ))
      + (3/2)*(a:ℂ)*((u:ℂ)^2 + (v:ℂ)^2)*((u:ℂ) + I*(v:ℂ)) = 0 ↔
    (du = F1 a Δ u v ∧ dv = F2 a Δ u v) := by
  have key : I*((du:ℂ) + I*(dv:ℂ)) + (1/2)*(1 - (a:ℂ))*((u:ℂ) + I*(v:ℂ))
      + (1/4)*(a:ℂ)*(Δ:ℂ)*((u:ℂ) - I*(v:ℂ))
      + (3/2)*(a:ℂ)*((u:ℂ)^2 + (v:ℂ)^2)*((u:ℂ) + I*(v:ℂ))
      = (((-dv + (1/2)*(1-a)*u + (1/4)*a*Δ*u + (3/2)*a*(u^2+v^2)*u) : ℝ) : ℂ)
        + I*(((du + (1/2)*(1-a)*v - (1/4)*a*Δ*v + (3/2)*a*(u^2+v^2)*v) : ℝ) : ℂ) := by
    push_cast
    linear_combination (dv:ℂ) * Complex.I_sq
  rw [key, real_add_I_mul_eq_zero]
  unfold F1 F2
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Eq. (12): ρ̇ = 2(u u̇ + v v̇) = (aΔ/2) ρ sin 2θ with sin 2θ = 2uv/ρ. -/
theorem polar_rho (a Δ u v : ℝ) (h : u^2 + v^2 ≠ 0) :
    2*(u*F1 a Δ u v + v*F2 a Δ u v) = a*Δ/2 * (u^2 + v^2) * (2*u*v/(u^2 + v^2)) := by
  unfold F1 F2
  field_simp
  ring

/-- Eq. (13): ρ θ̇ = u v̇ − v u̇ = ρ[½(1 − a + (aΔ/2) cos 2θ) + (3/2) a ρ], cos 2θ = (u²−v²)/ρ. -/
theorem polar_theta (a Δ u v : ℝ) (h : u^2 + v^2 ≠ 0) :
    u*F2 a Δ u v - v*F1 a Δ u v =
      (u^2 + v^2) * ((1/2)*(1 - a + a*Δ/2*((u^2 - v^2)/(u^2 + v^2))) + (3/2)*a*(u^2 + v^2)) := by
  unfold F1 F2
  field_simp
  ring

/-- Hamiltonian in Cartesian form. -/
noncomputable def Ham (a Δ u v : ℝ) : ℝ :=
  (1/2)*(1 - a)*(u^2 + v^2) + (a*Δ/4)*(u^2 - v^2) + (3/4)*a*(u^2 + v^2)^2

/-- H is conserved along every solution of eqs. (10), (11). -/
theorem hamiltonian_conserved (a Δ : ℝ) (U V : ℝ → ℝ)
    (hU : ∀ t, HasDerivAt U (F1 a Δ (U t) (V t)) t)
    (hV : ∀ t, HasDerivAt V (F2 a Δ (U t) (V t)) t) (t : ℝ) :
    Ham a Δ (U t) (V t) = Ham a Δ (U 0) (V 0) := by
  let E : ℝ → ℝ := fun s => (1/2)*(1 - a)*(U s^2 + V s^2) + (a*Δ/4)*(U s^2 - V s^2)
    + (3/4)*a*(U s^2 + V s^2)^2
  have hE : ∀ s, HasDerivAt E 0 s := by
    intro s
    have h1 := (hU s).pow 2
    have h2 := (hV s).pow 2
    have hsum := h1.add h2
    have hdiff := h1.sub h2
    have hsq := hsum.pow 2
    have := ((hsum.const_mul ((1/2)*(1 - a))).add (hdiff.const_mul (a*Δ/4))).add
      (hsq.const_mul ((3/4)*a))
    convert this using 1
    unfold F1 F2
    push_cast
    ring
  have hc := is_const_of_deriv_eq_zero
    (fun s => (hE s).differentiableAt) (fun s => (hE s).deriv) t 0
  exact hc

/-- Polar Hamiltonian H(ρ, θ). -/
noncomputable def HamPolar (a Δ ρ θ : ℝ) : ℝ :=
  ρ*((1/2)*(1 - a) + (a*Δ/4)*Real.cos (2*θ)) + (3/4)*a*ρ^2

/-- Canonical structure: ∂H/∂ρ is the right side of eq. (13) and −∂H/∂θ that of eq. (12). -/
theorem hamiltonian_generates (a Δ ρ θ : ℝ) :
    HasDerivAt (fun r => HamPolar a Δ r θ)
      ((1/2)*(1 - a + a*Δ/2*Real.cos (2*θ)) + (3/2)*a*ρ) ρ ∧
    HasDerivAt (fun φ => HamPolar a Δ ρ φ) (-(a*Δ/2*ρ*Real.sin (2*θ))) θ := by
  constructor
  · show HasDerivAt (fun r => r*((1/2)*(1 - a) + (a*Δ/4)*Real.cos (2*θ)) + (3/4)*a*r^2) _ ρ
    have h := ((hasDerivAt_id' ρ).mul_const ((1/2)*(1 - a) + (a*Δ/4)*Real.cos (2*θ))).add
      ((hasDerivAt_pow 2 ρ).const_mul ((3/4)*a))
    convert h using 1
    push_cast
    ring
  · show HasDerivAt (fun φ => ρ*((1/2)*(1 - a) + (a*Δ/4)*Real.cos (2*φ)) + (3/4)*a*ρ^2) _ θ
    have hc : HasDerivAt (fun φ => Real.cos (2*φ)) (-Real.sin (2*θ) * 2) θ := by
      have := (Real.hasDerivAt_cos (2*θ)).comp θ ((hasDerivAt_id' θ).const_mul 2)
      simpa using this
    have h := ((hc.const_mul (a*Δ/4)).const_add ((1/2)*(1 - a))).const_mul ρ
    have h2 := h.add_const ((3/4)*a*ρ^2)
    convert h2 using 1
    ring

/-- Polar and Cartesian Hamiltonians agree: with ρ = u²+v² and cos 2θ = (u²−v²)/ρ. -/
theorem hamPolar_eq_ham (a Δ r θ : ℝ) :
    HamPolar a Δ (r^2) θ = Ham a Δ (r*Real.cos θ) (r*Real.sin θ) := by
  unfold HamPolar Ham
  have hs := Real.sin_sq_add_cos_sq (x := θ)
  rw [Real.cos_two_mul]
  have e1 : (r*Real.cos θ)^2 + (r*Real.sin θ)^2 = r^2 := by linear_combination r^2*hs
  rw [e1]
  linear_combination (a*Δ/4*r^2)*hs

/-- Complete fixed-point classification of eqs. (10), (11) strictly inside the n = 1 gap. -/
theorem fixed_points_iff (a Δ u v : ℝ) (ha : 0 < a) (hhi : (1 - Δ/2)*a < 1) :
    (F1 a Δ u v = 0 ∧ F2 a Δ u v = 0) ↔
      (u = 0 ∧ v = 0) ∨ (u = 0 ∧ v^2 = ((2 + Δ)*a - 2)/(6*a)) := by
  have ha0 : a ≠ 0 := ha.ne'
  have f1 : F1 a Δ u v = v*((1/2)*((1 + Δ/2)*a - 1) - (3/2)*a*(u^2 + v^2)) := by unfold F1; ring
  have f2 : F2 a Δ u v = u*((3/2)*a*(u^2 + v^2) - (1/2)*((1 - Δ/2)*a - 1)) := by unfold F2; ring
  rw [f1, f2]
  constructor
  · rintro ⟨h1, h2⟩
    have hu : u = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact h
      · exfalso
        have : 0 ≤ (3/2)*a*(u^2 + v^2) := by positivity
        linarith
    rcases mul_eq_zero.mp h1 with h | h
    · exact Or.inl ⟨hu, h⟩
    · right
      refine ⟨hu, ?_⟩
      rw [hu] at h
      field_simp
      linarith
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · subst hu hv; simp
    · subst hu
      refine ⟨?_, by simp⟩
      have : (1/2)*((1 + Δ/2)*a - 1) - (3/2)*a*((0:ℝ)^2 + v^2) = 0 := by
        rw [hv]; field_simp; ring
      rw [this, mul_zero]

/-- Eq. (7): with q = aΔ/2, the first Bragg gap 1 − q < a < 1 + q is
(1 + Δ/2)⁻¹ < a < (1 − Δ/2)⁻¹ for 0 < Δ < 2. -/
theorem eq7_gap_iff (a Δ : ℝ) (hΔ : 0 < Δ) (hΔ2 : Δ < 2) :
    (1 - a*Δ/2 < a ∧ a < 1 + a*Δ/2) ↔ ((1 + Δ/2)⁻¹ < a ∧ a < (1 - Δ/2)⁻¹) := by
  have hp : 0 < 1 + Δ/2 := by linarith
  have hm : 0 < 1 - Δ/2 := by linarith
  rw [inv_lt_iff_one_lt_mul₀' hp, inv_eq_one_div, lt_div_iff₀ hm]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

/-- Gap width and centre (the centre a₀ = 4/(4 − Δ²) of the text). -/
theorem eq7_width_centre (Δ : ℝ) (hΔ2 : Δ^2 < 4) :
    (1 - Δ/2)⁻¹ - (1 + Δ/2)⁻¹ = 4*Δ/(4 - Δ^2) ∧
      ((1 - Δ/2)⁻¹ + (1 + Δ/2)⁻¹)/2 = 4/(4 - Δ^2) := by
  have h1 : 1 - Δ/2 ≠ 0 := by intro h; nlinarith
  have h2 : 1 + Δ/2 ≠ 0 := by intro h; nlinarith
  have h3 : 4 - Δ^2 ≠ 0 := by intro h; linarith
  have h1' : 2 - Δ ≠ 0 := by intro h; apply h1; linarith
  have h2' : 2 + Δ ≠ 0 := by intro h; apply h2; linarith
  have e1 : (1 - Δ/2)⁻¹ = 2/(2 - Δ) := by field_simp
  have e2 : (1 + Δ/2)⁻¹ = 2/(2 + Δ) := by field_simp
  have e3 : (4:ℝ) - Δ^2 = (2 - Δ)*(2 + Δ) := by ring
  rw [e1, e2, e3]
  constructor <;> field_simp <;> ring

/-- The saddle at the origin: the linearisation u̇ = α v, v̇ = −β u has growth rate
λ² = −αβ, which equals gainDiscriminant/4 = ((aΔ/2)² − (a−1)²)/4. -/
theorem saddle_rate (a Δ : ℝ) :
    -((1/2)*((1 + Δ/2)*a - 1) * ((1/2)*((1 - Δ/2)*a - 1))) = ((a*Δ/2)^2 - (a - 1)^2)/4 := by
  ring

theorem gap_iff_positive_rate (a Δ : ℝ) (ha : 0 < a) (hΔ : 0 < Δ) :
    (1 < (1 + Δ/2)*a ∧ (1 - Δ/2)*a < 1) ↔ (a - 1)^2 < (a*Δ/2)^2 := by
  have hq : 0 < a*Δ/2 := by positivity
  constructor
  · rintro ⟨h1, h2⟩
    have : |a - 1| < a*Δ/2 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    calc (a - 1)^2 = |a - 1|^2 := (sq_abs _).symm
      _ < (a*Δ/2)^2 := by gcongr
  · intro h
    have := abs_lt_of_sq_lt_sq' h hq.le
    constructor <;> nlinarith [this.1, this.2]

/-- Eq. (8) edges solve the n = 2 boundary quadratics with q = aΔ/2:
lower edge 4 − q²/12 = a, upper edge 4 + 5q²/12 = a. -/
theorem eq8_lower_root (Δ : ℝ) (hΔ : Δ ≠ 0) :
    let L := 8*(Real.sqrt (9 + 3*Δ^2) - 3)/Δ^2
    4 - (L*Δ/2)^2/12 = L := by
  intro L
  have hs : Real.sqrt (9 + 3*Δ^2)^2 = 9 + 3*Δ^2 := Real.sq_sqrt (by positivity)
  simp only [L]
  generalize Real.sqrt (9 + 3*Δ^2) = s at hs ⊢
  have e : 4 - (8*(s - 3)/Δ^2*Δ/2)^2/12 - 8*(s - 3)/Δ^2
      = ((-4/3)*(s^2 - 9 - 3*Δ^2))/Δ^2 := by
    field_simp; ring
  have : 4 - (8*(s - 3)/Δ^2*Δ/2)^2/12 - 8*(s - 3)/Δ^2 = 0 := by rw [e, hs]; ring
  linarith

theorem eq8_upper_root (Δ : ℝ) (hΔ : Δ ≠ 0) (h15 : 15*Δ^2 ≤ 9) :
    let U := (24 - 8*Real.sqrt (9 - 15*Δ^2))/(5*Δ^2)
    4 + 5*(U*Δ/2)^2/12 = U := by
  intro U
  have hs : Real.sqrt (9 - 15*Δ^2)^2 = 9 - 15*Δ^2 := Real.sq_sqrt (by linarith)
  have e : 4 + 5*(U*Δ/2)^2/12 - U
      = (64*Real.sqrt (9 - 15*Δ^2)^2 - 576 + 960*Δ^2)/(240*Δ^2) := by
    simp only [U]; field_simp; ring
  have : 4 + 5*(U*Δ/2)^2/12 - U = 0 := by rw [e, hs]; ring
  linarith

/-- The homoclinic level H = 0 (the saddle's level) with ρ ≠ 0. -/
theorem homoclinic_level (a Δ ρ θ : ℝ) (ha : a ≠ 0) (hρ : ρ ≠ 0) :
    HamPolar a Δ ρ θ = 0 ↔ ρ = -(2*(1 - a) + a*Δ*Real.cos (2*θ))/(3*a) := by
  unfold HamPolar
  constructor
  · intro h
    have : ρ*((1/2)*(1 - a) + (a*Δ/4)*Real.cos (2*θ) + (3/4)*a*ρ) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hρ
    · field_simp; linarith
  · intro h
    rw [h]; field_simp; ring

/-- Maximum amplitude on the homoclinic orbit (text below eq. 14). -/
theorem rho_max (a Δ θ : ℝ) (ha : 0 < a) (hΔ : 0 < Δ) :
    -(2*(1 - a) + a*Δ*Real.cos (2*θ))/(3*a) ≤ Δ/3 + 2*(a - 1)/(3*a) ∧
      -(2*(1 - a) + a*Δ*(-1))/(3*a) = Δ/3 + 2*(a - 1)/(3*a) := by
  have hc := Real.neg_one_le_cos (x := 2*θ)
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have : Δ/3 + 2*(a - 1)/(3*a) = (a*Δ + 2*(a - 1))/(3*a) := by field_simp; ring
    rw [this, div_mul_cancel₀ _ (by positivity)]
    nlinarith [mul_pos ha hΔ]
  · field_simp; ring

/-- Eq. (15): ρ = 0 on the homoclinic branch iff cos 2θ = 2(a−1)/(aΔ); inside the gap
this value lies strictly in (−1, 1), so θ_i = ½ arccos(·) is well defined. -/
theorem eq15_initial_angle (a Δ θ : ℝ) (ha : 0 < a) (hΔ : 0 < Δ) :
    -(2*(1 - a) + a*Δ*Real.cos (2*θ))/(3*a) = 0 ↔ Real.cos (2*θ) = 2*(a - 1)/(a*Δ) := by
  have h1 : (3*a) ≠ 0 := by positivity
  have h2 : a*Δ ≠ 0 := by positivity
  rw [div_eq_zero_iff, eq_div_iff h2]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h h1
  · intro h; left; linarith

theorem eq15_in_range (a Δ : ℝ) (ha : 0 < a) (hΔ : 0 < Δ) (hgap : (a - 1)^2 < (a*Δ/2)^2) :
    |2*(a - 1)/(a*Δ)| < 1 := by
  have hq : 0 < a*Δ/2 := by positivity
  have h := abs_lt_of_sq_lt_sq' hgap hq.le
  rw [abs_lt]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith [h.1]
  · rw [div_lt_iff₀ (by positivity)]; linarith [h.2]

/-! ### Eq. (16) -/

noncomputable def solN (a Δ : ℝ) : ℝ := a*(8 + a*(Δ^2 - 4)) - 4
noncomputable def solC (a Δ : ℝ) : ℝ := (1/2)*a*Real.sqrt (Δ^2 - 4*(a - 1)^2/a^2)
noncomputable def solE (a Δ τ : ℝ) : ℝ := 2*(1 - a) + a*Δ*Real.cosh (solC a Δ * τ)

/-- Eq. (16). -/
noncomputable def rho16 (a Δ τ : ℝ) : ℝ := (1/(3*a)) * (solN a Δ / solE a Δ τ)

theorem solE_pos (a Δ τ : ℝ) (ha : 0 < a) (hΔ : 0 < Δ) (hgap : (a - 1)^2 < (a*Δ/2)^2) :
    0 < solE a Δ τ := by
  have hq : 0 < a*Δ/2 := by positivity
  have h := abs_lt_of_sq_lt_sq' hgap hq.le
  have hch := Real.one_le_cosh (solC a Δ * τ)
  have hB : 0 < a*Δ := by positivity
  unfold solE
  nlinarith [h.1, h.2, mul_le_mul_of_nonneg_left hch hB.le]

theorem four_solC_sq (a Δ : ℝ) (ha : 0 < a) (hgap : (a - 1)^2 < (a*Δ/2)^2) :
    4*(solC a Δ)^2 = solN a Δ := by
  have harg : 0 ≤ Δ^2 - 4*(a - 1)^2/a^2 := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith
  have ha0 : a ≠ 0 := ha.ne'
  unfold solC solN
  rw [mul_pow, mul_pow, Real.sq_sqrt harg]
  field_simp
  ring

/-- ρ(0) equals ρ_max. -/
theorem rho16_zero (a Δ : ℝ) (ha : 0 < a) (hΔ : 0 < Δ) (hgap : (a - 1)^2 < (a*Δ/2)^2) :
    rho16 a Δ 0 = Δ/3 + 2*(a - 1)/(3*a) := by
  have hE := solE_pos a Δ 0 ha hΔ hgap
  have ha0 : a ≠ 0 := ha.ne'
  unfold rho16 solN
  unfold solE at hE ⊢
  simp only [mul_zero, Real.cosh_zero, mul_one] at hE ⊢
  have hE0 := hE.ne'
  field_simp
  ring

/-- Derivative of eq. (16). -/
theorem rho16_hasDerivAt (a Δ τ : ℝ) (ha : 0 < a) (hΔ : 0 < Δ)
    (hgap : (a - 1)^2 < (a*Δ/2)^2) :
    HasDerivAt (rho16 a Δ)
      (-(1/(3*a)) * solN a Δ * (a*Δ*Real.sinh (solC a Δ * τ)*solC a Δ) / (solE a Δ τ)^2) τ := by
  have hE := solE_pos a Δ τ ha hΔ hgap
  have hch : HasDerivAt (fun t => Real.cosh (solC a Δ * t))
      (Real.sinh (solC a Δ * τ) * solC a Δ) τ := by
    have := (Real.hasDerivAt_cosh (solC a Δ * τ)).comp τ ((hasDerivAt_id τ).const_mul (solC a Δ))
    simpa using this
  have hEd : HasDerivAt (solE a Δ) (a*Δ*(Real.sinh (solC a Δ * τ) * solC a Δ)) τ := by
    have := (hch.const_mul (a*Δ)).const_add (2*(1 - a))
    exact this
  have hq := (hasDerivAt_const τ (solN a Δ)).div hEd hE.ne'
  have h := hq.const_mul (1/(3*a))
  have ha0 : a ≠ 0 := ha.ne'
  have hE0 := hE.ne'
  unfold rho16
  convert h using 1
  ring

/-- Eq. (16) satisfies the reduced homoclinic ODE ρ̇² = (ρ²/4)[a²Δ² − (2(1−a) + 3aρ)²],
the H = 0 consequence of eqs. (12)–(13). -/
theorem rho16_ode (a Δ τ : ℝ) (ha : 0 < a) (hΔ : 0 < Δ) (hgap : (a - 1)^2 < (a*Δ/2)^2) :
    (-(1/(3*a)) * solN a Δ * (a*Δ*Real.sinh (solC a Δ * τ)*solC a Δ) / (solE a Δ τ)^2)^2 =
      (rho16 a Δ τ)^2/4 * (a^2*Δ^2 - (2*(1 - a) + 3*a*rho16 a Δ τ)^2) := by
  have hE := solE_pos a Δ τ ha hΔ hgap
  have hc := four_solC_sq a Δ ha hgap
  have hS := Real.cosh_sq (x := solC a Δ * τ)
  have hEdef : solE a Δ τ = 2*(1 - a) + a*Δ*Real.cosh (solC a Δ * τ) := rfl
  have hNdef : solN a Δ = (a*Δ)^2 - (2*(1 - a))^2 := by unfold solN; ring
  set S := Real.sinh (solC a Δ * τ)
  set Ch := Real.cosh (solC a Δ * τ)
  set c := solC a Δ
  set E := solE a Δ τ
  set N := solN a Δ
  have ha0 : a ≠ 0 := ha.ne'
  have hE0 : E ≠ 0 := hE.ne'
  have key : 4*(a*Δ)^2*c^2*S^2 = (a*Δ)^2*E^2 - (2*(1 - a)*E + N)^2 := by
    rw [hEdef]
    linear_combination (a*Δ)^2*S^2*hc - N*(a*Δ)^2*hS + (N + (2*(1 - a) + a*Δ*Ch)^2)*hNdef
  have h1 : (-(1/(3*a)) * N * (a*Δ*S*c) / E^2)^2 = N^2*(a*Δ)^2*c^2*S^2/(9*a^2*E^4) := by
    field_simp; ring
  have h2 : (1/(3*a) * (N / E))^2/4 * (a^2*Δ^2 - (2*(1 - a) + 3*a*(1/(3*a) * (N / E)))^2)
      = N^2*((a*Δ)^2*E^2 - (2*(1 - a)*E + N)^2)/(36*a^2*E^4) := by
    field_simp; ring
  show (-(1/(3*a)) * N * (a*Δ*S*c) / E^2)^2 =
    (1/(3*a) * (N / E))^2/4 * (a^2*Δ^2 - (2*(1 - a) + 3*a*(1/(3*a) * (N / E)))^2)
  rw [h1, h2, ← key]
  field_simp
  ring

end External.Photonics.NonlinearTimeCrystalsSource
```

## `External/Photonics/TimeCavity.lean` (80 lines)

```lean
import Mathlib

/-! WCT-03: Photon trapping in a time cavity flying at the speed of light
Source: https://doi.org/10.1038/s41467-026-77059-1
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-03.md for the exact research obligation.
Fourth pass: the full source (doi:10.1038/s41467-026-77059-1) could not be retrieved, so this module remains a reduced model and is not source-verified.
-/

namespace External.Photonics.TimeCavity

noncomputable def movingCoordinate (x t v : ℝ) : ℝ := x - v*t

theorem movingCoordinate_along (x t v : ℝ) : movingCoordinate (x + v*t) t v = x := by
  unfold movingCoordinate
  ring

/-- A prescribed moving potential is constant along a comoving ray. -/
noncomputable def movingPotential (V : ℝ → ℝ) (x t v : ℝ) : ℝ :=
  V (movingCoordinate x t v)

theorem potential_comoving (V : ℝ → ℝ) (x t v : ℝ) :
    movingPotential V (x+v*t) t v = V x := by
  unfold movingPotential
  rw [movingCoordinate_along]

theorem relative_motion (x v w t : ℝ) :
    movingCoordinate (x+w*t) t v = x+(w-v)*t := by
  unfold movingCoordinate
  ring


/-! ## Phase matching at a moving boundary and the luminal degeneracy

A boundary moving as `x = v t` separates media of indices `n₁, n₂` (phase
velocities `c/n₁`, `c/n₂`). Continuity of the plane-wave phase
`k x - ω t` along the boundary for all `t` forces the comoving-frequency
invariant `ω - v k`. With the dispersion relations `ω = c k / n` this yields the
frequency-conversion law, and shows that when the boundary moves at the phase
velocity of medium 2 (`n₂ v = c`) no transmitted wave of nonzero comoving
frequency exists: the luminal degeneracy underlying trapping by a front
travelling at the speed of light in the medium. Kinematics only; the source's
full Maxwell model and trapping time are not formalised. -/

theorem phase_matching_invariant (v k₁ ω₁ k₂ ω₂ : ℝ)
    (h : ∀ t : ℝ, k₁*(v*t) - ω₁*t = k₂*(v*t) - ω₂*t) :
    ω₁ - v*k₁ = ω₂ - v*k₂ := by
  have := h 1
  linarith

theorem phase_matching_iff (v k₁ ω₁ k₂ ω₂ : ℝ) :
    (∀ t : ℝ, k₁*(v*t) - ω₁*t = k₂*(v*t) - ω₂*t) ↔ ω₁ - v*k₁ = ω₂ - v*k₂ := by
  constructor
  · exact phase_matching_invariant v k₁ ω₁ k₂ ω₂
  · intro h t; linear_combination (-t) * h

/-- Frequency conversion at a moving boundary (no hypothesis `c ≠ 0` is needed). -/
theorem frequency_conversion (c v n₁ n₂ k₁ k₂ ω₁ ω₂ : ℝ)
    (h₁ : ω₁ * n₁ = c * k₁) (h₂ : ω₂ * n₂ = c * k₂)
    (hinv : ω₁ - v*k₁ = ω₂ - v*k₂) (hden : c - n₂*v ≠ 0) :
    ω₂ = ω₁ * (c - n₁*v) / (c - n₂*v) := by
  rw [eq_div_iff hden]
  linear_combination (-c) * hinv + v * h₁ - v * h₂

/-- Luminal degeneracy: if the boundary moves at the phase velocity of medium 2,
phase matching forces the incident comoving frequency `ω₁(c - n₁ v)` to vanish. -/
theorem luminal_blocks_transmission (c v n₁ n₂ k₁ k₂ ω₁ ω₂ : ℝ)
    (h₁ : ω₁ * n₁ = c * k₁) (h₂ : ω₂ * n₂ = c * k₂)
    (hinv : ω₁ - v*k₁ = ω₂ - v*k₂) (hlum : n₂*v = c) :
    ω₁ * (c - n₁*v) = 0 := by
  linear_combination c * hinv - v * h₁ + v * h₂ - ω₂ * hlum

/-- Nondegeneracy check: away from the luminal condition, transmission with
nonzero frequency does occur (`n₁ = n₂ = 1`, `v = 0`, `c = 1`, `ω = k = 1`). -/
theorem conversion_nonvacuous :
    ∃ c v n₁ n₂ k₁ k₂ ω₁ ω₂ : ℝ, ω₁ * n₁ = c * k₁ ∧ ω₂ * n₂ = c * k₂ ∧
      ω₁ - v*k₁ = ω₂ - v*k₂ ∧ c - n₂*v ≠ 0 ∧ ω₂ ≠ 0 :=
  ⟨1, 0, 1, 1, 1, 1, 1, 1, by norm_num⟩

end External.Photonics.TimeCavity
```

## `External/Solitons/D4NLSE.lean` (298 lines)

```lean
import Mathlib

/-! WCT-05 source layer: P. K. Meena and K. Suthar, "Quasiparticle modes across
soliton transition with density-dependent gauge field in optical lattices",
arXiv:2607.29309v1 (31 Jul 2026), PDF sha256 prefix 3f42edbc (arXiv dataset mirror).

Source objects formalised here, with ħ = 1:
* eq. (2), the D⁴NLSE, at a three-site window (trap ε_j and U kept as parameters);
* eq. (10), its linearisation about the zero-momentum condensate Ψ_j = 1/√L (U = 0, μ = −2J);
* the Bogoliubov ansatz below eq. (10) and the resulting 2×2 BdG problem;
* eq. (12), the dispersion 2J√(1 − 4γ_I²/(J²L²))(1 − cos k), and the stated
  instability threshold γ_I > JL/2;
* eq. (11) as printed, whose σ_y coefficient (4γ_I/L) sin k is inconsistent with
  eqs. (10) and (12): the correct coefficient is (4γ_I/L)(1 − cos k).

Lattice spacing a = 1. Not formalised: the inhomogeneous BdG matrix eq. (8),
the numerical phase diagram, Bloch and breathing dynamics. -/

namespace External.Solitons.D4NLSE

open Complex ComplexConjugate

/-- Eq. (2): right-hand side of iħ dΨ_j/dt for the site `c` with neighbours `l = Ψ_{j-1}`, `r = Ψ_{j+1}`. -/
noncomputable def rhs2 (J μ U ε : ℝ) (γ : ℂ) (l c r : ℂ) : ℂ :=
  (-J + γ*(2*(c*conj c) - l*conj l))*l - γ*c^2*conj r
  + (-J - conj γ*(2*(c*conj c) - r*conj r))*r + conj γ*c^2*conj l
  + (ε - μ)*c + U*(c*conj c)*c

/-- The uniform real condensate is stationary with μ = −2J when U = ε_j = 0. -/
theorem uniform_stationary (J a : ℝ) (γ : ℂ) :
    rhs2 J (-2*J) 0 0 γ a a a = 0 := by
  simp only [rhs2, Complex.conj_ofReal]
  push_cast
  ring

/-- Eq. (10) right-hand side at one site (coefficients written with a² = 1/L). -/
noncomputable def lin10 (J : ℝ) (γ : ℂ) (a : ℝ) (dl dc dr : ℂ) : ℂ :=
  -J*(dr + dl - 2*dc) + ((2*γ.im : ℝ) : ℂ)*I*(a:ℂ)^2*(2*conj dc - conj dl - conj dr)

/-- Exact expansion: eq. (2) at Ψ = a + ε δ equals ε·(eq. 10) plus explicit
second- and third-order terms. In particular eq. (10) is the exact first-order
term, and the real part of γ cancels from it, as the paper states. -/
theorem eq10_is_linearisation (J a ε : ℝ) (γ : ℂ) (dl dc dr : ℂ) :
    rhs2 J (-2*J) 0 0 γ (a + ε*dl) (a + ε*dc) (a + ε*dr) =
      (ε:ℂ) * lin10 J γ a dl dc dr
      + (ε:ℂ)^2 * (a:ℂ) * (-dc^2*γ + dc^2*conj γ + 2*dc*conj dc*γ - 2*dc*conj dc*conj γ
          + 2*dc*dl*γ + 2*dc*conj dl*conj γ - 2*dc*dr*conj γ - 2*dc*conj dr*γ
          + 2*conj dc*dl*γ - 2*conj dc*dr*conj γ - dl^2*γ - 2*dl*conj dl*γ
          + dr^2*conj γ + 2*dr*conj dr*conj γ)
      + (ε:ℂ)^3 * (dc^2*conj dl*conj γ - dc^2*conj dr*γ + 2*dc*conj dc*dl*γ
          - 2*dc*conj dc*dr*conj γ - dl^2*conj dl*γ + dr^2*conj dr*conj γ) := by
  have hs : γ - conj γ = ((2*γ.im : ℝ) : ℂ) * I := Complex.sub_conj γ
  simp only [rhs2, lin10, map_add, map_mul, Complex.conj_ofReal]
  push_cast at hs ⊢
  linear_combination ((ε:ℂ)*(a:ℂ)^2*(2*conj dc - conj dl - conj dr)) * hs

/-! ### Bogoliubov ansatz -/

/-- Eq. (10) as an operator on lattice fields, with β = 2γ_I/L. -/
noncomputable def op10 (J β : ℝ) (δ : ℤ → ℂ) (j : ℤ) : ℂ :=
  -J*(δ (j+1) + δ (j-1) - 2*δ j) + (β:ℂ)*I*(2*conj (δ j) - conj (δ (j-1)) - conj (δ (j+1)))

/-- Plane-wave factors e^{±ik}. -/
noncomputable def pw (k : ℝ) : ℂ := Complex.exp ((k:ℂ)*I)
noncomputable def pwc (k : ℝ) : ℂ := Complex.exp (-(k:ℂ)*I)

theorem pw_mul_pwc (k : ℝ) : pw k * pwc k = 1 := by
  unfold pw pwc
  rw [← Complex.exp_add]; simp

theorem pw_ne_zero (k : ℝ) : pw k ≠ 0 := Complex.exp_ne_zero _
theorem pwc_ne_zero (k : ℝ) : pwc k ≠ 0 := Complex.exp_ne_zero _

theorem conj_pw (k : ℝ) : conj (pw k) = pwc k := by
  unfold pw pwc
  rw [← Complex.exp_conj]
  congr 1
  simp

theorem pw_add_pwc (k : ℝ) : pw k + pwc k = 2*(Real.cos k : ℂ) := by
  unfold pw pwc
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos]
  ring

theorem pw_inv (k : ℝ) : (pw k)⁻¹ = pwc k := inv_eq_of_mul_eq_one_right (pw_mul_pwc k)
theorem pwc_inv (k : ℝ) : (pwc k)⁻¹ = pw k := by
  rw [← pw_inv, inv_inv]

/-- BdG coefficients A = 2J(1 − cos k) and B = β·2(1 − cos k). -/
noncomputable def Acoef (J k : ℝ) : ℂ := ((2*J*(1 - Real.cos k) : ℝ) : ℂ)
noncomputable def Bcoef (β k : ℝ) : ℂ := ((β*(2*(1 - Real.cos k)) : ℝ) : ℂ)

/-- Bogoliubov ansatz δ_j = u e^{ikj} + w e^{-ikj}, with w = v* in the paper's notation. -/
noncomputable def ansatz (k : ℝ) (u w : ℂ) (j : ℤ) : ℂ := u * pw k ^ j + w * pwc k ^ j

/-- Fourier reduction of eq. (10): the operator maps the ansatz to the same two
plane waves with the coefficients of the BdG problem, where
A = 2J(1 − cos k) and B = β·2(1 − cos k) = 4γ_I(1 − cos k)/L. -/
theorem op10_ansatz (J β k : ℝ) (u w : ℂ) (j : ℤ) :
    op10 J β (ansatz k u w) j =
      pw k ^ j * (Acoef J k * u + I * Bcoef β k * conj w)
      + pwc k ^ j * (Acoef J k * w + I * Bcoef β k * conj u) := by
  have hp := pw_ne_zero k
  have hq := pwc_ne_zero k
  have h1 : pw k ^ (j+1) = pw k ^ j * pw k := zpow_add_one₀ hp j
  have h2 : pw k ^ (j-1) = pw k ^ j * pwc k := by rw [zpow_sub_one₀ hp, pw_inv]
  have h3 : pwc k ^ (j+1) = pwc k ^ j * pwc k := zpow_add_one₀ hq j
  have h4 : pwc k ^ (j-1) = pwc k ^ j * pw k := by rw [zpow_sub_one₀ hq, pwc_inv]
  have c1 : ∀ m : ℤ, conj (pw k ^ m) = pwc k ^ m := fun m => by rw [map_zpow₀, conj_pw]
  have c2 : ∀ m : ℤ, conj (pwc k ^ m) = pw k ^ m := fun m => by
    rw [map_zpow₀, ← conj_pw, Complex.conj_conj]
  have c3 : conj (pw k) = pwc k := conj_pw k
  have c4 : conj (pwc k) = pw k := by rw [← conj_pw, Complex.conj_conj]
  have hs := pw_add_pwc k
  simp only [op10, ansatz, Acoef, Bcoef, map_add, map_mul, c1, c2, h1, h2, h3, h4, c3, c4]
  push_cast at hs ⊢
  linear_combination (-(J:ℂ)*(u * pw k ^ j + w * pwc k ^ j)
      - (β:ℂ)*I*(conj u * pwc k ^ j + conj w * pw k ^ j)) * hs

/-- For sin k ≠ 0 the two plane waves are distinct. -/
theorem pw_ne_pwc (k : ℝ) (hk : Real.sin k ≠ 0) : pw k ≠ pwc k := by
  intro h
  apply hk
  have h' : pw k - pwc k = 2*(Real.sin k : ℂ)*I := by
    unfold pw pwc
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_sin]
    ring
  rw [h, sub_self] at h'
  have : (2*(Real.sin k : ℂ))*I = 0 := h'.symm
  have h2 : (Real.sin k : ℂ) = 0 := by
    rcases mul_eq_zero.mp this with h0 | h0
    · rcases mul_eq_zero.mp h0 with h00 | h00
      · norm_num at h00
      · exact h00
    · exact absurd h0 Complex.I_ne_zero
  exact_mod_cast h2

/-- Eq. (10) holds at every site for the ansatz with frequency ω
(time factors e^{∓iωt}, evaluated at t = 0) iff the two BdG equations hold,
provided sin k ≠ 0. Here the time derivative contributes ω u and −ω w. -/
theorem eq10_mode_iff (J β k ω : ℝ) (u w : ℂ) (hk : Real.sin k ≠ 0) :
    (∀ j : ℤ, (ω:ℂ)*(u * pw k ^ j - w * pwc k ^ j) = op10 J β (ansatz k u w) j) ↔
      ((ω:ℂ)*u = Acoef J k * u + I * Bcoef β k * conj w ∧
       -(ω:ℂ)*w = Acoef J k * w + I * Bcoef β k * conj u) := by
  constructor
  · intro h
    have e0 := h 0
    have e1 := h 1
    rw [op10_ansatz] at e0 e1
    simp only [zpow_zero, zpow_one, one_mul] at e0 e1
    have hX0 : ((ω:ℂ)*u - (Acoef J k * u + I * Bcoef β k * conj w))
        + (-(ω:ℂ)*w - (Acoef J k * w + I * Bcoef β k * conj u)) = 0 := by
      linear_combination e0
    have hX1 : pw k * ((ω:ℂ)*u - (Acoef J k * u + I * Bcoef β k * conj w))
        + pwc k * (-(ω:ℂ)*w - (Acoef J k * w + I * Bcoef β k * conj u)) = 0 := by
      linear_combination e1
    have hne : pw k - pwc k ≠ 0 := sub_ne_zero.mpr (pw_ne_pwc k hk)
    have hX : (ω:ℂ)*u - (Acoef J k * u + I * Bcoef β k * conj w) = 0 := by
      have : (pw k - pwc k) * ((ω:ℂ)*u - (Acoef J k * u + I * Bcoef β k * conj w)) = 0 := by
        linear_combination hX1 - pwc k * hX0
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hne
      · exact h0
    have hY : -(ω:ℂ)*w - (Acoef J k * w + I * Bcoef β k * conj u) = 0 := by
      linear_combination hX0 - hX
    exact ⟨by linear_combination hX, by linear_combination hY⟩
  · rintro ⟨h1, h2⟩ j
    rw [op10_ansatz]
    linear_combination pw k ^ j * h1 + pwc k ^ j * h2

/-- Generic 2×2 BdG problem ω u = A u + iB v, ω v = iB u − A v (σ_z-metric form
of a·𝟙 + B σ_y): a nontrivial mode exists iff ω² = A² − B². -/
theorem bdg_nontrivial_iff (ω A B : ℂ) :
    (∃ u v : ℂ, (u ≠ 0 ∨ v ≠ 0) ∧ ω*u = A*u + I*B*v ∧ ω*v = I*B*u - A*v) ↔
      ω^2 = A^2 - B^2 := by
  constructor
  · rintro ⟨u, v, hne, h1, h2⟩
    have hu : (ω^2 - A^2 + B^2)*u = 0 := by
      linear_combination (ω + A)*h1 + (I*B)*h2 + B^2*u*Complex.I_sq
    have hv : (ω^2 - A^2 + B^2)*v = 0 := by
      linear_combination (ω - A)*h2 + (I*B)*h1 + B^2*v*Complex.I_sq
    have : ω^2 - A^2 + B^2 = 0 := by
      rcases hne with h | h
      · rcases mul_eq_zero.mp hu with h0 | h0
        · exact h0
        · exact absurd h0 h
      · rcases mul_eq_zero.mp hv with h0 | h0
        · exact h0
        · exact absurd h0 h
    linear_combination this
  · intro h
    by_cases hc : I*B = 0 ∧ ω = A
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_, ?_⟩
      · rw [hc.2]; ring
      · have : I*B = 0 := hc.1
        linear_combination -this
    · refine ⟨I*B, ω - A, ?_, ?_, ?_⟩
      · by_contra hz
        push_neg at hz
        exact hc ⟨hz.1, sub_eq_zero.mp hz.2⟩
      · ring
      · linear_combination h - B^2*Complex.I_sq

/-- The paper's eq. (12), squared: ε(k)² = 4J²(1 − 4γ_I²/(J²L²))(1 − cos k)². -/
noncomputable def eq12Sq (J γI L k : ℝ) : ℝ :=
  4*J^2*(1 - 4*γI^2/(J^2*L^2))*(1 - Real.cos k)^2

/-- The BdG problem derived from eq. (10) (A = 2J(1−cos k), B = 4γ_I(1−cos k)/L)
has squared frequency exactly eq. (12)². -/
theorem derived_dispersion_eq12 (J γI L k : ℝ) (hJ : J ≠ 0) (hL : L ≠ 0) :
    (2*J*(1 - Real.cos k))^2 - ((2*γI/L)*(2*(1 - Real.cos k)))^2 = eq12Sq J γI L k := by
  unfold eq12Sq
  field_simp
  ring

/-- Stated threshold: all modes are real iff 4γ_I² ≤ J²L² (i.e. |γ_I| ≤ JL/2). -/
theorem derived_stability_iff (J γI L : ℝ) (hL : L ≠ 0) :
    (∀ k : ℝ, 0 ≤ (2*J*(1 - Real.cos k))^2 - ((2*γI/L)*(2*(1 - Real.cos k)))^2) ↔
      4*γI^2 ≤ J^2*L^2 := by
  have hL2 : 0 < L^2 := by positivity
  have key : ∀ k : ℝ, (2*J*(1 - Real.cos k))^2 - ((2*γI/L)*(2*(1 - Real.cos k)))^2
      = 4*(1 - Real.cos k)^2*(J^2*L^2 - 4*γI^2)/L^2 := by
    intro k; field_simp; ring
  constructor
  · intro h
    have hk := h Real.pi
    rw [key, Real.cos_pi] at hk
    have : 0 ≤ 4*(1 - -1)^2*(J^2*L^2 - 4*γI^2) := by
      have := mul_nonneg hk hL2.le
      rwa [div_mul_cancel₀ _ hL2.ne'] at this
    nlinarith
  · intro h k
    rw [key]
    apply div_nonneg _ hL2.le
    have : 0 ≤ J^2*L^2 - 4*γI^2 := by linarith
    positivity

/-- The zero-energy (Goldstone) mode at k = 0 is preserved for every γ. -/
theorem derived_zero_mode (J γI L : ℝ) :
    (2*J*(1 - Real.cos 0))^2 - ((2*γI/L)*(2*(1 - Real.cos 0)))^2 = 0 := by
  simp

/-! ### Eq. (11) as printed -/

/-- σ_y coefficient printed in eq. (11): (4γ_I/L) sin k. -/
noncomputable def printedB (γI L k : ℝ) : ℝ := 4*γI/L*Real.sin k

/-- Read in the σ_z-metric BdG form (the only reading that can produce imaginary
frequencies), the printed eq. (11) gives ω² = A² − (4γ_I sin k/L)². This
contradicts the stated threshold: for any γ_I ≠ 0 some mode is unstable, even
when 4γ_I² ≤ J²L². -/
theorem printed_eq11_unstable_below_threshold (J γI L : ℝ) (hJ : 0 < J) (hL : 0 < L)
    (hγ : γI ≠ 0) :
    ∃ k : ℝ, (2*J*(1 - Real.cos k))^2 - (printedB γI L k)^2 < 0 := by
  set r := 2*γI^2/(J^2*L^2) with hr
  have hrpos : 0 < r := by rw [hr]; positivity
  set x := max (1 - r) 0 with hx
  have hx0 : 0 ≤ x := by rw [hx]; exact le_max_right _ _
  have hx1 : x < 1 := by rw [hx]; exact max_lt (by linarith) one_pos
  have hxr : 1 - x ≤ r := by
    rcases le_total (1 - r) 0 with h | h
    · rw [hx, max_eq_right h]; linarith
    · rw [hx, max_eq_left h]; linarith
  refine ⟨Real.arccos x, ?_⟩
  rw [printedB, Real.cos_arccos (by linarith) hx1.le, Real.sin_arccos]
  have hsq : Real.sqrt (1 - x^2) ^ 2 = 1 - x^2 := Real.sq_sqrt (by nlinarith)
  have hL2 : 0 < L^2 := by positivity
  have hJ2 : 0 < J^2 := by positivity
  have h1x : 0 < 1 - x := by linarith
  have hsq2 : (4*γI/L*Real.sqrt (1 - x^2))^2 = (4*γI/L)^2*(1 - x^2) := by
    rw [mul_pow, hsq]
  have expand : (2*J*(1 - x))^2 - (4*γI/L*Real.sqrt (1 - x^2))^2
      = 4*(1 - x)*(J^2*L^2*(1 - x) - 4*γI^2*(1 + x))/L^2 := by
    rw [hsq2]; field_simp; ring
  rw [expand]
  apply div_neg_of_neg_of_pos _ hL2
  apply mul_neg_of_pos_of_neg (by linarith)
  have hγ2 : 0 < γI^2 := by positivity
  have hJL : 0 < J^2*L^2 := mul_pos hJ2 hL2
  have hrr : J^2*L^2*r = 2*γI^2 := by rw [hr]; field_simp
  have hle : J^2*L^2*(1 - x) ≤ J^2*L^2*r := mul_le_mul_of_nonneg_left hxr hJL.le
  nlinarith

/-- The derived and printed σ_y coefficients differ, e.g. at k = π. -/
theorem printed_eq11_ne_derived (γI L : ℝ) (hγ : γI ≠ 0) (hL : L ≠ 0) :
    printedB γI L Real.pi ≠ (2*γI/L)*(2*(1 - Real.cos Real.pi)) := by
  rw [printedB, Real.sin_pi, Real.cos_pi]
  intro h
  have h8 : (8:ℝ) * (γI / L) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h8 with h0 | h0
  · norm_num at h0
  · rcases div_eq_zero_iff.mp h0 with h1 | h1
    · exact hγ h1
    · exact hL h1

end External.Solitons.D4NLSE
```

## `External/Solitons/GaugeQuasiparticles.lean` (141 lines)

```lean
import Mathlib

/-! WCT-05: Quasiparticle modes across soliton transition with density-dependent gauge field
Source: https://doi.org/10.48550/arXiv.2607.29309
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-05.md for the exact research obligation.
Fourth pass (source-verified, arXiv 2607.29309v1): `gaugeShift` (a momentum shift by g·density) is a reduced model and is not an equation of the source. The source's eqs. (2), (10)–(12), including the eq. (11) misprint, are in `D4NLSE`.
-/

namespace External.Solitons.GaugeQuasiparticles

noncomputable def gaugeShift (g density momentum : ℝ) : ℝ := momentum - g*density

theorem uncoupled (density momentum : ℝ) : gaugeShift 0 density momentum = momentum := by
  simp [gaugeShift]

/-- Lattice-density difference, rather than a single-site density alone. -/
noncomputable def linkGauge (g nLeft nRight : ℝ) : ℝ := g*(nRight-nLeft)

theorem link_reverse (g a b : ℝ) : linkGauge g b a = -linkGauge g a b := by
  unfold linkGauge
  ring

theorem link_uniform_density (g n : ℝ) : linkGauge g n n = 0 := by
  simp [linkGauge]

/-! ## Second-pass additions: uniform-condensate sector of the gauge DNLS

Reduced model. For a lattice DNLS with on-link phase `g·n`, a plane wave of
uniform density `n` sees the gauge field only as the momentum shift
`k ↦ k - g n`; the density-difference (link) form vanishes identically on a
uniform state (`link_uniform_density`). Bogoliubov fluctuations about the
uniform ground state then have the standard lattice spectrum
`ω(q)² = ε(q)(ε(q) + 2 U n)` with `ε(q) = 4 J sin²(q/2)`. The density-dependent
corrections to the fluctuation operator and the paper's critical coupling are
not formalized here. -/

/-- Plane-wave energy per site with the density-dependent momentum shift. -/
noncomputable def planeWaveEnergy (J g U n k : ℝ) : ℝ :=
  -2*J*Real.cos (k - g*n) + U*n/2

theorem planeWave_lower_bound (J g U n k : ℝ) (hJ : 0 ≤ J) :
    -2*J + U*n/2 ≤ planeWaveEnergy J g U n k := by
  unfold planeWaveEnergy
  have := Real.cos_le_one (k - g*n)
  nlinarith

/-- The condensate momentum is dragged by the density: `k = g n` attains the bound. -/
theorem planeWave_ground_momentum (J g U n : ℝ) :
    planeWaveEnergy J g U n (g*n) = -2*J + U*n/2 := by
  simp [planeWaveEnergy]

theorem planeWave_ground_unique (J g U n k : ℝ) (hJ : 0 < J)
    (h : planeWaveEnergy J g U n k = -2*J + U*n/2) :
    ∃ m : ℤ, k = g*n + m*(2*Real.pi) := by
  unfold planeWaveEnergy at h
  have hc : Real.cos (k - g*n) = 1 := by
    have : J * (Real.cos (k - g*n) - 1) = 0 := by linear_combination (-1/2 : ℝ) * h
    rcases mul_eq_zero.mp this with h0 | h1
    · exact absurd h0 hJ.ne'
    · linarith
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff (k - g*n)).mp hc
  exact ⟨m, by linarith⟩

/-- Lattice kinetic energy of a fluctuation with quasimomentum `q`. -/
noncomputable def kinetic (J q : ℝ) : ℝ := 4*J*Real.sin (q/2)^2

/-- Squared Bogoliubov frequency about the uniform condensate. -/
noncomputable def bogoSq (J U n q : ℝ) : ℝ := kinetic J q * (kinetic J q + 2*U*n)

theorem kinetic_nonneg (J q : ℝ) (hJ : 0 ≤ J) : 0 ≤ kinetic J q := by
  unfold kinetic; positivity

theorem continuous_kinetic (J : ℝ) : Continuous (kinetic J) := by
  unfold kinetic; fun_prop

theorem kinetic_zero (J : ℝ) : kinetic J 0 = 0 := by simp [kinetic]

theorem kinetic_pi (J : ℝ) : kinetic J Real.pi = 4*J := by
  simp [kinetic, Real.sin_pi_div_two]

/-- Goldstone mode: the uniform condensate is gapless at `q = 0`, so a
quasiparticle gap cannot be a property of the uniform phase; it requires the
broken-translation (soliton) state. -/
theorem bogo_goldstone (J U n : ℝ) : bogoSq J U n 0 = 0 := by
  simp [bogoSq, kinetic_zero]

theorem bogo_stable_of_repulsive (J U n q : ℝ) (hJ : 0 ≤ J) (hU : 0 ≤ U*n) :
    0 ≤ bogoSq J U n q := by
  unfold bogoSq
  have := kinetic_nonneg J q hJ
  have : 0 ≤ kinetic J q + 2*U*n := by nlinarith
  positivity

/-- Modulational instability: attractive interaction makes some long-wavelength
Bogoliubov frequency imaginary. -/
theorem modulational_instability (J U n : ℝ) (hJ : 0 < J) (hU : U*n < 0) :
    ∃ q, bogoSq J U n q < 0 := by
  set c := min (-(U*n)) (2*J) with hc
  have hcpos : 0 < c := lt_min (by linarith) (by linarith)
  have hcle : c ≤ -(U*n) := min_le_left _ _
  have hcle' : c ≤ 2*J := min_le_right _ _
  have hmem : c ∈ Set.Icc (kinetic J 0) (kinetic J Real.pi) := by
    rw [kinetic_zero, kinetic_pi]; constructor <;> linarith
  obtain ⟨q, -, hq⟩ := intermediate_value_Icc Real.pi_pos.le
    (continuous_kinetic J).continuousOn hmem
  refine ⟨q, ?_⟩
  unfold bogoSq
  rw [hq]
  have : c + 2*U*n < 0 := by linarith
  nlinarith

theorem bogo_stability_iff (J U n : ℝ) (hJ : 0 < J) :
    (∀ q, 0 ≤ bogoSq J U n q) ↔ 0 ≤ U*n := by
  constructor
  · intro h
    by_contra hneg
    obtain ⟨q, hq⟩ := modulational_instability J U n hJ (lt_of_not_le hneg)
    exact absurd (h q) (not_le.mpr hq)
  · intro hU q
    exact bogo_stable_of_repulsive J U n q hJ.le hU

/-- The `J > 0` hypothesis of the stability criterion is necessary: with no
hopping every fluctuation is frozen, whatever the sign of `U n`. -/
theorem stability_needs_hopping : ∀ q, 0 ≤ bogoSq 0 (-1) 1 q := by
  intro q; simp [bogoSq, kinetic]

/-- Necessity of `0 ≤ J` in `planeWave_lower_bound` and `kinetic_nonneg`. -/
theorem lower_bound_needs_nonneg_hopping :
    planeWaveEnergy (-1) 0 0 0 Real.pi < -2*(-1) + 0*0/2 ∧ kinetic (-1) Real.pi < 0 := by
  refine ⟨?_, ?_⟩
  · norm_num [planeWaveEnergy]
  · rw [kinetic_pi]; norm_num

/-- Necessity of `0 < J` in `planeWave_ground_unique`: with no hopping every
momentum attains the bound. -/
theorem ground_unique_needs_hopping (g U n k : ℝ) :
    planeWaveEnergy 0 g U n k = -2*0 + U*n/2 := by
  simp [planeWaveEnergy]

end External.Solitons.GaugeQuasiparticles
```

## `External/Topology/GiantVortices.lean` (102 lines)

```lean
import Mathlib

/-! WCT-02: Emergence of giant vortices under nonlinear rotation with attractive interactions in a toroidal condensate
Source: https://doi.org/10.48550/arXiv.2607.19840
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-02.md for the exact research obligation.
Fourth pass (source-verified, arXiv 2607.19840v1): `sectorEnergy a w² − b w` is a reduced winding-selection model, not an equation of the source; the source's Thomas–Fermi layer eqs. (11)–(16), including the eq. (16) sign correction, is in `GiantVorticesSource`.
-/

namespace External.Topology.GiantVortices

noncomputable def sectorEnergy (a b : ℝ) (w : ℤ) : ℝ := a * (w : ℝ)^2 - b * (w : ℝ)

theorem zero_sector (a b : ℝ) : sectorEnergy a b 0 = 0 := by
  simp [sectorEnergy]

/-- Exact comparison in a reduced quadratic winding-sector energy, not the
nonlinear Gross–Pitaevskii model of the source. -/
theorem adjacent_energy_difference (a b : ℝ) (w : ℤ) :
    sectorEnergy a b (w+1) - sectorEnergy a b w = a*(2*(w : ℝ)+1)-b := by
  simp only [sectorEnergy, Int.cast_add, Int.cast_one]
  ring

theorem adjacent_preferred (a b : ℝ) (w : ℤ)
    (h : a*(2*(w : ℝ)+1) < b) :
    sectorEnergy a b (w+1) < sectorEnergy a b w := by
  have hd := adjacent_energy_difference a b w
  linarith


/-! ## Winding-sector selection rule

For `a > 0` the ground-state winding of the quadratic sector energy is the
integer nearest to `b/(2a)`; transitions `w → w+1` occur at `b = a(2w+1)`. -/

/-- Integer minimisers of `(x - t)²` are exactly the integers within `1/2` of `t`. -/
theorem nearest_integer_iff (t : ℝ) (n : ℤ) :
    (∀ m : ℤ, ((n:ℝ) - t)^2 ≤ ((m:ℝ) - t)^2) ↔ |(n:ℝ) - t| ≤ 1/2 := by
  constructor
  · intro h
    have h1 := h (n+1)
    have h2 := h (n-1)
    push_cast at h1 h2
    rw [abs_le]
    constructor <;> nlinarith
  · intro h m
    rw [abs_le] at h
    obtain ⟨h1, h2⟩ := h
    have key : ((m:ℝ) - t)^2 - ((n:ℝ) - t)^2 =
        ((m:ℝ) - n) * (((m:ℝ) - n) + 2*((n:ℝ) - t)) := by ring
    rcases lt_trichotomy m n with hmn | hmn | hmn
    · have hd : (m:ℝ) - n ≤ -1 := by
        have : m - n ≤ -1 := by omega
        exact_mod_cast this
      nlinarith
    · rw [hmn]
    · have hd : 1 ≤ (m:ℝ) - n := by
        have : 1 ≤ m - n := by omega
        exact_mod_cast this
      nlinarith

theorem sectorEnergy_complete_square (a b : ℝ) (ha : a ≠ 0) (w : ℤ) :
    sectorEnergy a b w = a * (((w:ℝ) - b/(2*a))^2) - b^2/(4*a) := by
  unfold sectorEnergy
  field_simp
  ring

/-- Selection rule: for `a > 0`, `w` is a ground-state winding iff
`|w - b/(2a)| ≤ 1/2`. -/
theorem ground_winding_iff (a b : ℝ) (ha : 0 < a) (w : ℤ) :
    (∀ m : ℤ, sectorEnergy a b w ≤ sectorEnergy a b m) ↔ |(w:ℝ) - b/(2*a)| ≤ 1/2 := by
  rw [← nearest_integer_iff]
  simp only [sectorEnergy_complete_square a b ha.ne']
  constructor
  · intro h m
    have := h m
    have := (mul_le_mul_left ha).mp (by linarith : a * (((w:ℝ) - b/(2*a))^2) ≤
      a * (((m:ℝ) - b/(2*a))^2))
    exact this
  · intro h m
    have := mul_le_mul_of_nonneg_left (h m) ha.le
    linarith

/-- Nonvacuity: every real rotation parameter admits a ground-state winding. -/
theorem ground_winding_exists (a b : ℝ) (ha : 0 < a) :
    ∃ w : ℤ, ∀ m : ℤ, sectorEnergy a b w ≤ sectorEnergy a b m := by
  refine ⟨round (b/(2*a)), (ground_winding_iff a b ha _).2 ?_⟩
  have := abs_sub_round (b/(2*a))
  rw [abs_sub_comm]; exact this

/-- Necessity of `a > 0`: with `a < 0` no ground-state winding exists
(the second difference `E(w+1)+E(w-1)-2E(w) = 2a` is negative). -/
theorem no_ground_winding_of_neg (a b : ℝ) (ha : a < 0) :
    ¬ ∃ w : ℤ, ∀ m : ℤ, sectorEnergy a b w ≤ sectorEnergy a b m := by
  rintro ⟨w, hw⟩
  have h1 := hw (w+1)
  have h2 := hw (w-1)
  unfold sectorEnergy at h1 h2
  push_cast at h1 h2
  nlinarith

end External.Topology.GiantVortices
```

## `External/Topology/GiantVorticesSource.lean` (202 lines)

```lean
import Mathlib

/-! WCT-02 source layer: R. Boral, S. K. Sarkar, M. Edmonds, P. Muruganandam,
P. K. Mishra, "Emergence of giant vortices under nonlinear rotation with
attractive interactions in a toroidal condensate", arXiv:2607.19840v1
(PDF sha256 prefix 3c76d6fc; equations read from the rendered pages).

Thomas–Fermi layer of Sec. III, dimensionless units of eq. (9), with m = ħ = 1:
* eq. (11) TF energy density (the gradient term ∇n·A is dropped; it vanishes for
  radial n because A = Ω_eff ẑ × r is azimuthal, see `grad_radial_perp_azimuthal`);
* eq. (12) stationarity condition, the exact first-order coefficient of eq. (11);
* eq. (13) closed-form density: the root branch of eq. (12) that vanishes at turning points;
* eq. (14) turning points (n = 0) for V(r) = (r − r₀)²/2;
* eq. (16) the radius R* where R_in = R_out, obtained from eq. (14) and ∂μ/∂R = 0.

Finding: in eq. (16), for 0 ≤ Ω < 1 and ν ≠ 0, only the "+" sign gives R*² > 0
(`eq16_unique_positive_branch`); the printed "±" admits a spurious branch.
Not formalised: GP dynamics (eqs. 5–9), the normalisation eq. (15), the
Bogoliubov analysis (eqs. 18–29), and the numerics. -/

namespace External.Topology.GiantVorticesSource

/-- Eq. (11) integrand per unit area (TF limit), Ω_eff = Ω + C n/2, |A|² = r²Ω_eff². -/
noncomputable def tfDensity (ν r Ω C g V μ n : ℝ) : ℝ :=
  n * (ν^2/(2*r^2) - r^2*(Ω + C*n/2)^2/2 + V + g*n/2 - μ)

/-- Eq. (12), left side minus right side. -/
noncomputable def eq12 (ν r Ω C g V μ n : ℝ) : ℝ :=
  V - r^2/2*(Ω^2 + 2*Ω*C*n + 3/4*C^2*n^2 - ν^2/r^4) + g*n - μ

/-- Exact expansion: eq. (12) is the first-order coefficient of the eq. (11)
density in the density variation h (a complete Taylor expansion, no remainder). -/
theorem eq12_is_first_variation (ν r Ω C g V μ n h : ℝ) (hr : r ≠ 0) :
    tfDensity ν r Ω C g V μ (n + h) = tfDensity ν r Ω C g V μ n
      + h * eq12 ν r Ω C g V μ n
      + h^2 * (g/2 - r^2*Ω*C/2 - 3/8*r^2*C^2*n) - h^3 * (r^2*C^2/8) := by
  unfold tfDensity eq12
  field_simp
  ring

/-- A radial density gradient is orthogonal to the azimuthal vector potential. -/
theorem grad_radial_perp_azimuthal (x y f Ωe : ℝ) :
    (f*x) * (-Ωe*y) + (f*y) * (Ωe*x) = 0 := by ring

/-- G = g − Ω C r², W = V − ½(r²Ω² − ν²/r²) − μ, as in eq. (13). -/
noncomputable def coefG (r Ω C g : ℝ) : ℝ := g - Ω*C*r^2
noncomputable def coefW (ν r Ω V μ : ℝ) : ℝ := V - (r^2*Ω^2 - ν^2/r^2)/2 - μ

/-- Eq. (12) is the quadratic −(3/8) r² C² n² + G n + W = 0. -/
theorem eq12_quadratic (ν r Ω C g V μ n : ℝ) (hr : r ≠ 0) :
    eq12 ν r Ω C g V μ n = -(3/8)*r^2*C^2*n^2 + coefG r Ω C g * n + coefW ν r Ω V μ := by
  unfold eq12 coefG coefW
  field_simp
  ring

/-- Eq. (13) as printed. -/
noncomputable def eq13 (ν r Ω C g V μ : ℝ) : ℝ :=
  -4/(3*C^2*r^2) * (-(coefG r Ω C g)
    + Real.sqrt ((coefG r Ω C g)^2 + 3*C^2*r^2/2 * coefW ν r Ω V μ))

/-- Algebraic core of eq. (13): if D n = −4(−G + s) with D = 3C²r² and
s² = G² + (D/2) W, then n solves −(3/8) r² C² n² + G n + W = 0. -/
theorem quadratic_root_core (G W C r s n : ℝ) (hD : 3*C^2*r^2 ≠ 0)
    (hs : s^2 = G^2 + 3*C^2*r^2/2 * W) (hn : 3*C^2*r^2 * n = -4*(-G + s)) :
    -(3/8)*r^2*C^2*n^2 + G*n + W = 0 := by
  have h : 3*C^2*r^2 * (-(3/8)*r^2*C^2*n^2 + G*n + W) = 0 := by
    linear_combination (-(3*C^2*r^2*n + 4*(-G + s))/8 + (-G + s) + G) * hn - 2 * hs
  rcases mul_eq_zero.mp h with h0 | h0
  · exact absurd h0 hD
  · exact h0

/-- Eq. (13) solves eq. (12) whenever the discriminant is nonnegative. -/
theorem eq13_solves_eq12 (ν r Ω C g V μ : ℝ) (hr : r ≠ 0) (hC : C ≠ 0)
    (hdisc : 0 ≤ (coefG r Ω C g)^2 + 3*C^2*r^2/2 * coefW ν r Ω V μ) :
    eq12 ν r Ω C g V μ (eq13 ν r Ω C g V μ) = 0 := by
  rw [eq12_quadratic _ _ _ _ _ _ _ _ hr]
  have hD : 3*C^2*r^2 ≠ 0 := mul_ne_zero (mul_ne_zero three_ne_zero (pow_ne_zero 2 hC)) (pow_ne_zero 2 hr)
  apply quadratic_root_core _ _ C r
    (Real.sqrt ((coefG r Ω C g)^2 + 3*C^2*r^2/2 * coefW ν r Ω V μ)) _ hD
    (Real.sq_sqrt hdisc)
  unfold eq13
  field_simp
  ring

/-- At a turning point (W = 0) with G > 0, eq. (13) gives zero density. -/
theorem eq13_vanishes_at_turning_point (ν r Ω C g V μ : ℝ)
    (hG : 0 < coefG r Ω C g) (hW : coefW ν r Ω V μ = 0) :
    eq13 ν r Ω C g V μ = 0 := by
  unfold eq13
  rw [hW, mul_zero, add_zero, Real.sqrt_sq hG.le]
  ring

/-- The other root branch does not vanish at turning points (C ≠ 0, r ≠ 0, G > 0). -/
theorem other_branch_nonvanishing (r Ω C g : ℝ) (hr : r ≠ 0) (hC : C ≠ 0)
    (hG : 0 < coefG r Ω C g) :
    -4/(3*C^2*r^2) * (-(coefG r Ω C g) - Real.sqrt ((coefG r Ω C g)^2 + 3*C^2*r^2/2 * 0)) ≠ 0 := by
  rw [mul_zero, add_zero, Real.sqrt_sq hG.le]
  have hd : 3*C^2*r^2 ≠ 0 := mul_ne_zero (mul_ne_zero three_ne_zero (pow_ne_zero 2 hC)) (pow_ne_zero 2 hr)
  intro h
  rcases mul_eq_zero.mp h with h0 | h0
  · rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · norm_num at h0
    · exact hd h0
  · linarith

/-- Eq. (14): with V = (r − r₀)²/2, W is exactly the turning-point quartic, so the
density root vanishes iff eq. (14) holds. -/
theorem coefW_eq14 (ν R r0 Ω μ : ℝ) :
    coefW ν R Ω ((R - r0)^2/2) μ = ν^2/(2*R^2) + (R - r0)^2/2 - R^2*Ω^2/2 - μ := by
  unfold coefW
  ring

/-- Chemical potential at a turning point R, solved from eq. (14). -/
noncomputable def muTF (ν r0 Ω R : ℝ) : ℝ := ν^2/(2*R^2) + (R - r0)^2/2 - R^2*Ω^2/2

theorem muTF_hasDerivAt (ν r0 Ω R : ℝ) (hR : R ≠ 0) :
    HasDerivAt (muTF ν r0 Ω) (-ν^2/R^3 + (R - r0) - R*Ω^2) R := by
  have h1 : HasDerivAt (fun x : ℝ => (x^2)⁻¹) (-(2*R) / (R^2)^2) R := by
    have := (hasDerivAt_pow 2 R).inv (pow_ne_zero 2 hR)
    simpa using this
  have h2 : HasDerivAt (fun x : ℝ => (x - r0)^2) (2*(R - r0)) R := by
    have := ((hasDerivAt_id R).sub_const r0).pow 2
    simpa using this
  have h3 : HasDerivAt (fun x : ℝ => x^2) (2*R) R := by
    simpa using hasDerivAt_pow 2 R
  have h := ((h1.const_mul (ν^2/2)).add (h2.div_const 2)).sub ((h3.mul_const (Ω^2)).div_const 2)
  have hf : muTF ν r0 Ω = fun x => ν^2/2 * (x^2)⁻¹ + (x - r0)^2/2 - x^2*Ω^2/2 := by
    funext x; unfold muTF; ring
  rw [hf]
  convert h using 1
  field_simp
  ring

/-- Derivation of eq. (16): at R ≠ 0 with eq. (14) and ∂μ/∂R = 0, X = R² solves
(1 − Ω²) X² + (2μ − r₀²) X − 3ν² = 0. -/
theorem eq16_quadratic (ν r0 Ω μ R : ℝ) (hR : R ≠ 0)
    (h14 : ν^2/(2*R^2) + (R - r0)^2/2 - R^2*Ω^2/2 - μ = 0)
    (hstat : -ν^2/R^3 + (R - r0) - R*Ω^2 = 0) :
    (1 - Ω^2)*(R^2)^2 + (2*μ - r0^2)*R^2 - 3*ν^2 = 0 := by
  have k1 : 2*R^2*(ν^2/(2*R^2) + (R - r0)^2/2 - R^2*Ω^2/2 - μ)
      = ν^2 + R^2*(R - r0)^2 - R^4*Ω^2 - 2*μ*R^2 := by
    field_simp
    ring
  have k2 : R^3*(-ν^2/R^3 + (R - r0) - R*Ω^2) = -ν^2 + R^3*(R - r0) - R^4*Ω^2 := by
    field_simp
    ring
  rw [h14, mul_zero] at k1
  rw [hstat, mul_zero] at k2
  linear_combination k1 - 2*k2

/-- Generic positive-root lemma for a X² + b X − 3ν² = 0 with a > 0, ν ≠ 0. -/
theorem positive_root_unique (a b ν X : ℝ) (ha : 0 < a) (hν : ν ≠ 0) (hX : 0 < X)
    (hq : a*X^2 + b*X - 3*ν^2 = 0) :
    X = (-b + Real.sqrt (b^2 + 12*ν^2*a)) / (2*a) := by
  have hν2 : 0 < ν^2 := by positivity
  have hs0 := Real.sqrt_nonneg (b^2 + 12*ν^2*a)
  have hss : Real.sqrt (b^2 + 12*ν^2*a)^2 = b^2 + 12*ν^2*a := Real.sq_sqrt (by positivity)
  have hsq : (2*a*X + b)^2 = Real.sqrt (b^2 + 12*ν^2*a)^2 := by
    rw [hss]; linear_combination 4*a*hq
  have hlt : |b| < Real.sqrt (b^2 + 12*ν^2*a) := by
    apply abs_lt_of_sq_lt_sq _ hs0
    rw [hss]
    have : 0 < 12*ν^2*a := by positivity
    linarith
  have hb1 := neg_abs_le b
  have hax : 0 < a*X := mul_pos ha hX
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · rw [eq_div_iff (by positivity)]
    linarith
  · exfalso
    linarith

/-- Eq. (16) with the "+" sign. -/
noncomputable def eq16Plus (ν r0 Ω μ : ℝ) : ℝ :=
  (-(2*μ - r0^2) + Real.sqrt ((2*μ - r0^2)^2 + 12*ν^2*(1 - Ω^2))) / (2*(1 - Ω^2))

/-- For Ω² < 1 and ν ≠ 0, any positive R*² satisfying the eq. (16) quadratic is the "+" branch. -/
theorem eq16_unique_positive_branch (ν r0 Ω μ X : ℝ) (hΩ : Ω^2 < 1) (hν : ν ≠ 0)
    (hX : 0 < X) (hq : (1 - Ω^2)*X^2 + (2*μ - r0^2)*X - 3*ν^2 = 0) :
    X = eq16Plus ν r0 Ω μ := by
  unfold eq16Plus
  exact positive_root_unique (1 - Ω^2) (2*μ - r0^2) ν X (by linarith) hν hX hq

/-- The "−" branch of the printed "±" in eq. (16) is negative, so it is never R*². -/
theorem eq16_minus_branch_negative (ν r0 Ω μ : ℝ) (hΩ : Ω^2 < 1) (hν : ν ≠ 0) :
    (-(2*μ - r0^2) - Real.sqrt ((2*μ - r0^2)^2 + 12*ν^2*(1 - Ω^2))) / (2*(1 - Ω^2)) < 0 := by
  have ha : 0 < 1 - Ω^2 := by linarith
  have hν2 : 0 < ν^2 := by positivity
  have hs0 := Real.sqrt_nonneg ((2*μ - r0^2)^2 + 12*ν^2*(1 - Ω^2))
  have hss : Real.sqrt ((2*μ - r0^2)^2 + 12*ν^2*(1 - Ω^2))^2
      = (2*μ - r0^2)^2 + 12*ν^2*(1 - Ω^2) := Real.sq_sqrt (by positivity)
  have hlt : |2*μ - r0^2| < Real.sqrt ((2*μ - r0^2)^2 + 12*ν^2*(1 - Ω^2)) := by
    apply abs_lt_of_sq_lt_sq _ hs0
    rw [hss]
    have : 0 < 12*ν^2*(1 - Ω^2) := by positivity
    linarith
  have hb := neg_abs_le (2*μ - r0^2)
  apply div_neg_of_neg_of_pos _ (by linarith)
  linarith

end External.Topology.GiantVorticesSource
```

## `External/Topology/WindingEngineering.lean` (69 lines)

```lean
import Mathlib

/-! WCT-06: Engineering the winding number of a toroidal Bose condensate by accelerating dark solitons
Source: https://doi.org/10.1103/l9b2-pt7r
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-06.md for the exact research obligation.
Fourth pass (source arXiv 2412.07101v2, probable match by content): `grayJump u = 2 arccos u` agrees with the source phase jump only modulo 2π, and `acceleration_changes_winding` gets the right net count by a mechanism the source does not use. See `WindingEngineeringSource`.
-/

namespace External.Topology.WindingEngineering

def phaseSlip (w slip : ℤ) : ℤ := w + slip

theorem compose_slips (w a b : ℤ) : phaseSlip (phaseSlip w a) b = phaseSlip w (a+b) := by
  simp [phaseSlip, add_assoc]

theorem reversed_slip_restores (w d : ℤ) :
    phaseSlip (phaseSlip w d) (-d) = w := by
  simp [phaseSlip, add_assoc]

theorem change_requires_nonzero_slip (w d : ℤ) :
    phaseSlip w d ≠ w ↔ d ≠ 0 := by
  unfold phaseSlip
  omega


/-! ## Gray-soliton phase jump and the unit winding change

For the 1D defocusing NLS gray soliton with velocity `u` (in units of the
sound speed, `|u| ≤ 1`), the phase jump across the soliton is
`Δ(u) = 2 arccos u` (standard closed form; source normalisation unverified).
On a ring the total phase `Δ + background = 2π w`. Accelerating the soliton
from `u = 1` (no jump) through the black soliton `u = 0` (jump `π`) to
`u = -1` changes `Δ` by exactly `2π`, so with the background phase restored
the winding number changes by exactly one. -/

noncomputable def grayJump (u : ℝ) : ℝ := 2 * Real.arccos u

theorem grayJump_endpoints : grayJump 1 = 0 ∧ grayJump 0 = Real.pi ∧ grayJump (-1) = 2*Real.pi := by
  refine ⟨by simp [grayJump], by simp [grayJump]; ring, by simp [grayJump]⟩

theorem grayJump_strictAnti : StrictAntiOn grayJump (Set.Icc (-1) 1) := by
  intro x hx y hy hxy
  unfold grayJump
  have := Real.strictAntiOn_arccos hx hy hxy
  linarith

theorem grayJump_range (u : ℝ) : 0 ≤ grayJump u ∧ grayJump u ≤ 2*Real.pi := by
  unfold grayJump
  constructor
  · linarith [Real.arccos_nonneg u]
  · linarith [Real.arccos_le_pi u]

/-- Winding bookkeeping: if `Δ(u) + B = 2π w` before and after, the background
phase `B` is restored, and the soliton is driven from `u = 1` to `u = -1`, then
the winding increases by exactly one. -/
theorem acceleration_changes_winding (B : ℝ) (w₀ w₁ : ℤ)
    (h₀ : grayJump 1 + B = 2*Real.pi*w₀) (h₁ : grayJump (-1) + B = 2*Real.pi*w₁) :
    w₁ = w₀ + 1 := by
  obtain ⟨e1, -, e3⟩ := grayJump_endpoints
  rw [e1] at h₀; rw [e3] at h₁
  have hp := Real.pi_pos
  have : (w₁ : ℝ) = w₀ + 1 := by
    have := mul_left_cancel₀ (by positivity : (2*Real.pi) ≠ 0)
      (show 2*Real.pi*(w₁:ℝ) = 2*Real.pi*((w₀:ℝ)+1) by linarith)
    exact this
  exact_mod_cast this

end External.Topology.WindingEngineering
```

## `External/Topology/WindingEngineeringSource.lean` (279 lines)

```lean
import Mathlib
import External.Topology.WindingEngineering

/-! WCT-06 source layer.

Source text used: X.-L. Li, M. Gong, Y.-H. Wang, L.-C. Zhao, "Topological charges engineered
by density zeros", arXiv:2412.07101v2 (v1 title "Manipulating topological charges via
engineering zeros of wave functions"), arXiv dataset mirror, PDF sha256 prefixes 9623179f (v1),
44cb3fe0 (v2). Identification with doi:10.1103/l9b2-pt7r ("Engineering the winding number of
a toroidal Bose condensate by accelerating dark solitons") is by content only (toroidal BEC,
dark-soliton acceleration, winding number Q_w, ⁸⁷Rb parameters); the titles differ, so the
match is recorded as probable, not certain.

Formalised from the source (x = Rθ, ψ_gs = 1, g_ds = 1, background velocity v_b = 0 so v = v_r):
* eq. (2): the dark-soliton factor ψ = i v + k tanh(k x), k = √(1 − v²), solves the
  co-moving 1D Gross–Pitaevskii profile equation −i v ψ' + ψ = −½ψ'' + |ψ|²ψ (`gp_profile`);
* density |ψ|² = 1 − k² sech²(kx) with minimum v², so a density zero occurs iff v_r = 0;
* a continuous phase lift θ along the soliton, its limits at x → ±∞, and the phase jump
  Δϕ(v) = −2 arctan(√(1 − v²)/v) (`lift_pos`, `lift_neg`, `path_limits_*`, `jump_*`);
* eq. (4): Δϕ → ∓π as v_r → 0± (`eq4_right`, `eq4_left`), hence a 2π jump at each density zero;
* eq. (3): Δϕ + 2πR v_b = 2πQ_w, so a 2π jump with continuous v_b changes Q_w by exactly ±1,
  with sign fixed by the crossing direction (`winding_step`).

Comparison with the earlier reduced module `WindingEngineering`: its `grayJump u = 2 arccos u`
agrees with the source Δϕ only modulo 2π (`source_vs_grayJump_*`). Its theorem
`acceleration_changes_winding` assumes the background phase is restored and uses
grayJump(−1) = 2π at a velocity where the soliton has vanished; along the actual wave function
the phase change there is 0 (`no_soliton_at_unit_speed`), and under eq. (3) the unit winding
change is then carried entirely by the background current (`background_carries_winding`).
The reduced theorem's net count (+1) agrees with the source; its mechanism does not.

Not formalised: the 2D energy functional eq. (1), the impurity / bright-soliton coupling, the
spin-soliton oscillation, the two-soliton protocol and all numerics. -/

namespace External.Topology.WindingEngineeringSource

open Real Filter _root_.Topology

/-- k = √(1 − v²). -/
noncomputable def kk (v : ℝ) : ℝ := Real.sqrt (1 - v^2)

/-- Real part of the eq. (2) soliton factor; the imaginary part is the constant v. -/
noncomputable def reψ (v x : ℝ) : ℝ := kk v * Real.tanh (kk v * x)

theorem kk_sq (v : ℝ) (hv : v^2 ≤ 1) : kk v ^ 2 = 1 - v^2 := by
  unfold kk; rw [Real.sq_sqrt (by linarith)]

theorem continuous_kk : Continuous kk := by
  show Continuous (fun v : ℝ => Real.sqrt (1 - v^2))
  exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))

/-! ### Eq. (2) solves the co-moving GP profile equation -/

theorem tanh_profile_deriv (k x : ℝ) :
    HasDerivAt (fun x => k * Real.tanh (k*x)) (k^2 - (k * Real.tanh (k*x))^2) x := by
  have hc : HasDerivAt (fun x => Real.cosh (k*x)) (Real.sinh (k*x) * k) x := by
    simpa using ((hasDerivAt_id x).const_mul k).cosh
  have hs : HasDerivAt (fun x => Real.sinh (k*x)) (Real.cosh (k*x) * k) x := by
    simpa using ((hasDerivAt_id x).const_mul k).sinh
  have hc0 : Real.cosh (k*x) ≠ 0 := (Real.cosh_pos _).ne'
  have h := (hs.div hc hc0).const_mul k
  simp only [Real.tanh_eq_sinh_div_cosh]
  convert h using 1
  first | (field_simp; done) | (field_simp; ring)

theorem tanh_profile_deriv2 (k x : ℝ) :
    HasDerivAt (fun x => k^2 - (k * Real.tanh (k*x))^2)
      (-2 * (k^2 - (k * Real.tanh (k*x))^2) * (k * Real.tanh (k*x))) x := by
  have h := ((tanh_profile_deriv k x).pow 2).const_sub (k^2)
  convert h using 1
  first | (push_cast; ring) | (norm_num; done) | (norm_num; ring) | (simp; ring)

/-- With a = Re ψ, a' = k² − a², a'' = −2(k² − a²)a and k² = 1 − v², the complex profile
ψ = a + i v satisfies −i v ψ' + ψ = −½ ψ'' + |ψ|² ψ (the GP equation
i∂_tΨ = −½∂_x²Ψ + |Ψ|²Ψ for Ψ = ψ(x − vt) e^{−it}). -/
theorem gp_profile (v k a : ℝ) (hk : k^2 = 1 - v^2) :
    -Complex.I * v * ((k^2 - a^2 : ℝ) : ℂ) + ((a : ℂ) + Complex.I * v) =
      -(1/2) * ((-2 * (k^2 - a^2) * a : ℝ) : ℂ) + ((a^2 + v^2 : ℝ) : ℂ) * ((a : ℂ) + Complex.I * v) := by
  have hkc : (k:ℂ)^2 = 1 - (v:ℂ)^2 := by exact_mod_cast hk
  push_cast
  linear_combination (-(Complex.I * v + a)) * hkc

/-! ### Density: a zero occurs iff v_r = 0 -/

theorem density_eq (v x : ℝ) (hv : v^2 ≤ 1) :
    reψ v x ^ 2 + v^2 = 1 - kk v ^ 2 * (1 - Real.tanh (kk v * x) ^ 2) := by
  unfold reψ; rw [mul_pow, kk_sq v hv]; ring

theorem density_min (v x : ℝ) : v^2 ≤ reψ v x ^ 2 + v^2 := by nlinarith [sq_nonneg (reψ v x)]

theorem density_zero_iff (v : ℝ) : (∃ x, reψ v x ^ 2 + v^2 = 0) ↔ v = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    have : v^2 = 0 := by nlinarith [sq_nonneg (reψ v x), sq_nonneg v]
    exact (pow_eq_zero_iff two_ne_zero).mp this
  · intro hv
    refine ⟨0, ?_⟩
    simp [reψ, hv]

/-! ### Continuous phase lift and the phase jump -/

theorem lift_pos (a v : ℝ) (hv : 0 < v) :
    Real.cos (π/2 - Real.arctan (a/v)) * Real.sqrt (a^2 + v^2) = a ∧
      Real.sin (π/2 - Real.arctan (a/v)) * Real.sqrt (a^2 + v^2) = v := by
  have hv0 : v ≠ 0 := hv.ne'
  have hpos : 0 < a^2 + v^2 := add_pos_of_nonneg_of_pos (sq_nonneg a) (pow_pos hv 2)
  have hsq : 0 < Real.sqrt (a^2 + v^2) := Real.sqrt_pos.mpr hpos
  have hsq0 := hsq.ne'
  have e : 1 + (a/v)^2 = (a^2 + v^2)/v^2 := by
    first | (field_simp; done) | (field_simp; ring)
  have hs : Real.sqrt (1 + (a/v)^2) = Real.sqrt (a^2 + v^2)/v := by
    rw [e, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hv.le]
  rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.sin_arctan, Real.cos_arctan, hs]
  constructor
  · first | (field_simp; done) | (field_simp; ring)
  · first | (field_simp; done) | (field_simp; ring)

theorem lift_neg (a v : ℝ) (hv : v < 0) :
    Real.cos (-(π/2) - Real.arctan (a/v)) * Real.sqrt (a^2 + v^2) = a ∧
      Real.sin (-(π/2) - Real.arctan (a/v)) * Real.sqrt (a^2 + v^2) = v := by
  obtain ⟨h1, h2⟩ := lift_pos a (-v) (by linarith)
  have e : -(π/2) - Real.arctan (a/v) = -(π/2 - Real.arctan (a/(-v))) := by
    rw [div_neg, Real.arctan_neg]; ring
  rw [neg_sq] at h1 h2
  rw [e, Real.cos_neg, Real.sin_neg]
  exact ⟨h1, by linarith⟩

/-- Phase lift for v > 0 and for v < 0 (continuous in a, hence along x). -/
noncomputable def thetaP (v a : ℝ) : ℝ := π/2 - Real.arctan (a/v)
noncomputable def thetaN (v a : ℝ) : ℝ := -(π/2) - Real.arctan (a/v)

/-- The source phase jump across one soliton. -/
noncomputable def phaseJump (v : ℝ) : ℝ := -2 * Real.arctan (kk v / v)

theorem jump_pos (v : ℝ) : thetaP v (kk v) - thetaP v (-kk v) = phaseJump v := by
  unfold thetaP phaseJump; rw [neg_div, Real.arctan_neg]; ring

theorem jump_neg (v : ℝ) : thetaN v (kk v) - thetaN v (-kk v) = phaseJump v := by
  unfold thetaN phaseJump; rw [neg_div, Real.arctan_neg]; ring

theorem tanh_eq_exp (x : ℝ) :
    Real.tanh x = (1 - Real.exp (-x)^2)/(1 + Real.exp (-x)^2) := by
  have hx : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hb : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
  have hd : 1 + Real.exp (-x)^2 ≠ 0 := by positivity
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, div_div_div_cancel_right₀ two_ne_zero,
    div_eq_div_iff hb hd]
  linear_combination (2 * Real.exp (-x)) * hx

theorem tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have he : Tendsto (fun x : ℝ => Real.exp (-x)^2) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.pow 2
  have c1 : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := (c1.sub he).div (c1.add he) (by norm_num)
  rw [show Real.tanh = fun x => (1 - Real.exp (-x)^2)/(1 + Real.exp (-x)^2) from funext tanh_eq_exp]
  simpa using h

theorem tendsto_tanh_atBot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have h := (tendsto_tanh_atTop.comp tendsto_neg_atBot_atTop).neg
  convert h using 1
  funext x; simp [Function.comp, Real.tanh_neg]

theorem reψ_atTop (v : ℝ) : Tendsto (reψ v) atTop (𝓝 (kk v)) := by
  have hk0 : 0 ≤ kk v := Real.sqrt_nonneg _
  rcases hk0.lt_or_eq with hk | hk
  · have := (tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop hk)).const_mul (kk v)
    show Tendsto (fun x => kk v * Real.tanh (kk v * x)) atTop _
    simpa [Function.comp] using this
  · have e : reψ v = fun _ => 0 := by funext x; simp [reψ, ← hk]
    rw [e, ← hk]; exact tendsto_const_nhds

theorem reψ_atBot (v : ℝ) : Tendsto (reψ v) atBot (𝓝 (-kk v)) := by
  have hk0 : 0 ≤ kk v := Real.sqrt_nonneg _
  rcases hk0.lt_or_eq with hk | hk
  · have := (tendsto_tanh_atBot.comp (tendsto_id.const_mul_atBot hk)).const_mul (kk v)
    show Tendsto (fun x => kk v * Real.tanh (kk v * x)) atBot _
    simpa [Function.comp] using this
  · have e : reψ v = fun _ => 0 := by funext x; simp [reψ, ← hk]
    rw [e, ← hk, neg_zero]; exact tendsto_const_nhds

theorem continuous_thetaP (v : ℝ) : Continuous (thetaP v) := by
  show Continuous (fun a => π/2 - Real.arctan (a/v))
  exact continuous_const.sub (Real.continuous_arctan.comp (continuous_id.div_const v))

theorem continuous_thetaN (v : ℝ) : Continuous (thetaN v) := by
  show Continuous (fun a => -(π/2) - Real.arctan (a/v))
  exact continuous_const.sub (Real.continuous_arctan.comp (continuous_id.div_const v))

/-- The lifted phase along the soliton has limits θ(±k) at x → ±∞; their difference is Δϕ. -/
theorem path_limits_pos (v : ℝ) :
    Tendsto (fun x => thetaP v (reψ v x)) atTop (𝓝 (thetaP v (kk v))) ∧
      Tendsto (fun x => thetaP v (reψ v x)) atBot (𝓝 (thetaP v (-kk v))) :=
  ⟨((continuous_thetaP v).tendsto _).comp (reψ_atTop v),
    ((continuous_thetaP v).tendsto _).comp (reψ_atBot v)⟩

theorem path_limits_neg (v : ℝ) :
    Tendsto (fun x => thetaN v (reψ v x)) atTop (𝓝 (thetaN v (kk v))) ∧
      Tendsto (fun x => thetaN v (reψ v x)) atBot (𝓝 (thetaN v (-kk v))) :=
  ⟨((continuous_thetaN v).tendsto _).comp (reψ_atTop v),
    ((continuous_thetaN v).tendsto _).comp (reψ_atBot v)⟩

/-! ### Eq. (4): limits of the phase jump at the density zero -/

theorem kk_tendsto (l : Filter ℝ) (hl : l ≤ 𝓝 0) : Tendsto kk l (𝓝 1) := by
  have h : Tendsto kk (𝓝 0) (𝓝 (kk 0)) := continuous_kk.tendsto 0
  have h0 : kk 0 = 1 := by simp [kk]
  rw [h0] at h
  exact h.mono_left hl

theorem eq4_right : Tendsto phaseJump (𝓝[>] 0) (𝓝 (-π)) := by
  have hq : Tendsto (fun v => kk v * v⁻¹) (𝓝[>] 0) atTop :=
    Filter.Tendsto.pos_mul_atTop one_pos (kk_tendsto _ nhdsWithin_le_nhds) tendsto_inv_nhdsGT_zero
  have ha := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hq
  have h := ha.const_mul (-2)
  rw [show (-2) * (π/2) = -π by ring] at h
  show Tendsto (fun v => -2 * Real.arctan (kk v / v)) _ _
  simpa [div_eq_mul_inv, Function.comp] using h

theorem eq4_left : Tendsto phaseJump (𝓝[<] 0) (𝓝 π) := by
  have hq : Tendsto (fun v => kk v * v⁻¹) (𝓝[<] 0) atBot :=
    Filter.Tendsto.pos_mul_atBot one_pos (kk_tendsto _ nhdsWithin_le_nhds) tendsto_inv_zero_atBot
  have ha := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hq
  have h := ha.const_mul (-2)
  rw [show (-2) * (-(π/2)) = π by ring] at h
  show Tendsto (fun v => -2 * Real.arctan (kk v / v)) _ _
  simpa [div_eq_mul_inv, Function.comp] using h

/-- The two one-sided limits differ by exactly 2π. -/
theorem jump_at_zero : π - (-π) = 2*π := by ring

/-! ### Eq. (3): the winding update -/

/-- Eq. (3) before and after a crossing with continuous background velocity: a phase-jump
change of +2π (crossing v_r from + to −) raises Q_w by one; −2π lowers it by one. -/
theorem winding_step (R vb Δ1 Δ2 : ℝ) (Q1 Q2 : ℤ)
    (h1 : Δ1 + 2*π*R*vb = 2*π*Q1) (h2 : Δ2 + 2*π*R*vb = 2*π*Q2) (s : ℤ) (hj : Δ2 - Δ1 = 2*π*s) :
    Q2 = Q1 + s := by
  have hp : (2*π) ≠ 0 := by positivity
  have : (2*π)*(Q2:ℝ) = (2*π)*((Q1:ℝ) + s) := by linear_combination h1 - h2 + hj
  exact_mod_cast mul_left_cancel₀ hp this

/-! ### Comparison with the reduced module -/

open External.Topology.WindingEngineering in
theorem source_vs_grayJump_pos (v : ℝ) (h0 : 0 < v) :
    phaseJump v = grayJump (-v) - 2*π := by
  unfold phaseJump grayJump kk
  rw [← Real.arccos_eq_arctan h0, Real.arccos_neg]; ring

open External.Topology.WindingEngineering in
theorem source_vs_grayJump_neg (v : ℝ) (h0 : v < 0) :
    phaseJump v = grayJump (-v) := by
  unfold phaseJump grayJump kk
  have hv : 0 < -v := by linarith
  have e := Real.arccos_eq_arctan hv
  rw [neg_sq] at e
  rw [e, show Real.sqrt (1 - v^2) / v = -(Real.sqrt (1 - v^2) / -v) by rw [div_neg, neg_neg],
    Real.arctan_neg]
  ring

/-- At |v| = 1 the soliton has vanished: ψ ≡ i v, so the phase change across it is 0,
whereas the reduced model assigns grayJump(−1) = 2π. -/
theorem no_soliton_at_unit_speed :
    kk 1 = 0 ∧ (∀ x, reψ 1 x = 0) ∧ External.Topology.WindingEngineering.grayJump (-1) = 2*π := by
  have hk : kk 1 = 0 := by simp [kk]
  refine ⟨hk, fun x => by simp [reψ, hk], ?_⟩
  simp [External.Topology.WindingEngineering.grayJump]

/-- Eq. (3) with zero phase jump before and after (no soliton, or a soliton driven out
to |v_r| = 1) and a unit winding change: the background current changes by one quantum. -/
theorem background_carries_winding (R vb0 vb1 : ℝ) (Q0 Q1 : ℤ)
    (h0 : 0 + 2*π*R*vb0 = 2*π*Q0) (h1 : 0 + 2*π*R*vb1 = 2*π*Q1) (hQ : Q1 = Q0 + 1) :
    R*vb1 - R*vb0 = 1 := by
  have hp : (2*π) ≠ 0 := by positivity
  have hQ' : (Q1:ℝ) = Q0 + 1 := by exact_mod_cast hQ
  have : (2*π)*(R*vb1 - R*vb0) = (2*π)*1 := by linear_combination h1 - h0 + 2*π*hQ'
  exact mul_left_cancel₀ hp this

end External.Topology.WindingEngineeringSource
```

## `RCA.lean` (16 lines)

```lean
import RCA.External.Incidents.MetrInvestigation
import RCA.External.Propagation.AutonomousWorms
import RCA.External.Propagation.AutonomousWormsSource
import RCA.External.Incidents.RoadAhead
import RCA.External.Oversight.RewardHacking
import RCA.External.Oversight.RewardHackingSource
import RCA.External.Oversight.ReportingFramework
import RCA.External.Propagation.AgentWorm
import RCA.External.Incidents.InitialDisclosure
import RCA.External.Dynamics.EvolutionarySafety
import RCA.External.Dynamics.EvolutionarySafetySource
import RCA.External.Oversight.SelfCorrection
import RCA.External.Oversight.SelfCorrectionSource
import RCA.External.Dynamics.CollectiveConformity
import RCA.External.Dynamics.CollectiveConformitySource
import RCA.External.Adoption.ShadowMemoryClip
```

## `RCA/External/Adoption/ShadowMemoryClip.lean` (48 lines)

```lean
import Mathlib

/-! # (inventory label: DIRECT ADOPTION) Y. Wang, T. Jiang, J. Liang,
C. Fleming, T. Wang, "MAGE: Safeguarding LLM Agents against Long-Horizon Threats via Shadow
Memory", arXiv 2605.03228 v1 (4 May 2026)

Identity (reconciled 2026-12-15): permanent identifier `10.48550/arXiv.2605.03228`;
inventory internal id 325; displayed AI/RCA ledger rank 25. The mathematics below is valid
for this paper; no adoption conclusion is drawn in this module.

Source equations (full v1 text read): eq. (1) decision `d_t, e_t = J(a_t | τ_{t−1})`,
`d_t ∈ {approve, reject}`; eq. (6) clipped surrogate
`L = min(ρA, clip(ρ, 1−ε, 1+ε)A) − β D_KL(π_θ‖π_ref)` (PPO/GRPO); the design is stated to be
inspired by the systems-security "shadow stack".

RCA counterpart (WCT-AI-001, "Resonance-Confinement Architecture", zenodo.17732661, claim date
2025-06-11): empirical drift metrics (anchor survival rate, collapse score) and an entropy
balance `dI/dt = ∫J·∇log p`; no decision function, memory module or RL objective.

Results (eq. (6) without the KL term):
* `clip_pessimistic`: the surrogate never exceeds the unclipped `ρA`.
* `clip_inactive`: inside the trust region it equals `ρA`.
* `clip_gain_bounded`: for `A ≥ 0` it is at most `(1+ε)A`.
These are properties of PPO (Schulman et al. 2017), which predates RCA. No RCA equation
corresponds to eq. (1) or (6).
-/

namespace RCA.External.Adoption.ShadowMemoryClip

noncomputable def clip (x lo hi : ℝ) : ℝ := max lo (min x hi)

noncomputable def surrogate (ρ A ε : ℝ) : ℝ := min (ρ * A) (clip ρ (1 - ε) (1 + ε) * A)

theorem clip_pessimistic (ρ A ε : ℝ) : surrogate ρ A ε ≤ ρ * A := min_le_left _ _

theorem clip_inactive (ρ A ε : ℝ) (h1 : 1 - ε ≤ ρ) (h2 : ρ ≤ 1 + ε) :
    surrogate ρ A ε = ρ * A := by
  have hc : clip ρ (1 - ε) (1 + ε) = ρ := by
    unfold clip; rw [min_eq_left h2, max_eq_right h1]
  unfold surrogate; rw [hc, min_self]

theorem clip_gain_bounded (ρ A ε : ℝ) (hA : 0 ≤ A) (hε : 0 ≤ ε) :
    surrogate ρ A ε ≤ (1 + ε) * A := by
  have hc : clip ρ (1 - ε) (1 + ε) ≤ 1 + ε :=
    max_le (by linarith) (min_le_right _ _)
  exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right hc hA)

end RCA.External.Adoption.ShadowMemoryClip
```

## `RCA/External/Dynamics/CollectiveConformity.lean` (244 lines)

```lean
import Mathlib

/-! RCA-10: Conformity Generates Collective Misalignment in AI Agents Societies
Source: https://doi.org/10.48550/arXiv.2605.10721
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/RCA-10.md for the exact research obligation.
Fourth pass (source-verified, arXiv 2605.10721v1 Methods E, G): the spinodal line eq. (5) and tipping point eq. (6) are in `CollectiveConformitySource`.
-/

namespace RCA.External.Dynamics.CollectiveConformity

noncomputable def affineUpdate (a b x : ℝ) : ℝ := a*x+b

theorem difference_update (a b x y : ℝ) : affineUpdate a b x - affineUpdate a b y = a*(x-y) := by
  unfold affineUpdate
  ring

/-- Eq. (2), expressed in its equivalent logistic form using exp. -/
noncomputable def transitionProbability (β h m : ℝ) : ℝ :=
    Real.exp (2*β*(m+h))/(1+Real.exp (2*β*(m+h)))

theorem probability_strictly_between (β h m : ℝ) :
    0 < transitionProbability β h m ∧ transitionProbability β h m < 1 := by
  unfold transitionProbability
  have hp := Real.exp_pos (2*β*(m+h))
  have hd : 0 < 1 + Real.exp (2*β*(m+h)) := by linarith
  exact ⟨div_pos hp hd, (div_lt_iff₀ hd).2 (by linarith)⟩

theorem zero_majority_force (h m : ℝ) :
    transitionProbability 0 h m = 1/2 := by
  norm_num [transitionProbability]

/-- Expected opinion for a ±1 decision with the fitted transition probability. -/
noncomputable def meanFieldUpdate (β h m : ℝ) : ℝ := 2*transitionProbability β h m-1

theorem zero_force_mean (h m : ℝ) : meanFieldUpdate 0 h m = 0 := by
  rw [meanFieldUpdate, zero_majority_force]
  norm_num

/-- Algebraic part of section IV.5: at a fixed point, the spinodal
derivative condition becomes beta*(1-m^2)=1. Differentiation and
bifurcation sufficiency are separate obligations. -/
theorem spinodal_amplitude_squared (β m : ℝ) (hβ : β ≠ 0)
    (hcrit : β*(1-m^2)=1) : m^2 = 1-1/β := by
  field_simp [hβ]
  nlinarith only [hcrit]


/-! ## Mean-field fixed-point theory derived from eq. (2)

The expected opinion of a ±1 agent with transition probability (2) is
`2p-1`. Below this is shown to equal `tanh (β(m+h))`, and the Curie–Weiss
self-consistency `m = tanh (β m)` (no bias) is analysed completely:
a unique (paramagnetic) solution for `0 ≤ β ≤ 1`, and a symmetric pair of
nonzero consensus solutions for `β > 1`. The threshold `β = 1` is sharp.
All statements are about the deterministic mean-field map, not about the
finite-N stochastic dynamics or the experimental fits. -/

/-- Odd logistic function `(e^{2x}-1)/(e^{2x}+1)`. -/
noncomputable def oddLogistic (x : ℝ) : ℝ := (Real.exp (2*x) - 1)/(Real.exp (2*x) + 1)

theorem meanField_eq_oddLogistic (β h m : ℝ) :
    meanFieldUpdate β h m = oddLogistic (β*(m+h)) := by
  unfold meanFieldUpdate transitionProbability oddLogistic
  have hp : 0 < Real.exp (2*β*(m+h)) := Real.exp_pos _
  have e : 2*(β*(m+h)) = 2*β*(m+h) := by ring
  rw [e]
  field_simp
  ring

theorem oddLogistic_eq_tanh (x : ℝ) : oddLogistic x = Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  unfold oddLogistic
  have h2 : Real.exp (2*x) = Real.exp x * Real.exp x := by
    rw [← Real.exp_add]; ring_nf
  have hn : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  have hp : 0 < Real.exp x := Real.exp_pos x
  rw [h2, hn]
  field_simp

/-- The mean-field map is exactly the Curie–Weiss map `tanh (β (m + h))`. -/
theorem meanField_eq_tanh (β h m : ℝ) :
    meanFieldUpdate β h m = Real.tanh (β*(m+h)) := by
  rw [meanField_eq_oddLogistic, oddLogistic_eq_tanh]

theorem oddLogistic_neg (x : ℝ) : oddLogistic (-x) = -oddLogistic x := by
  rw [oddLogistic_eq_tanh, oddLogistic_eq_tanh, Real.tanh_neg]

theorem oddLogistic_zero : oddLogistic 0 = 0 := by simp [oddLogistic]

theorem oddLogistic_lt_one (x : ℝ) : oddLogistic x < 1 := by
  unfold oddLogistic
  have hp := Real.exp_pos (2*x)
  rw [div_lt_one (by linarith)]
  linarith

theorem oddLogistic_pos {x : ℝ} (hx : 0 < x) : 0 < oddLogistic x := by
  unfold oddLogistic
  have h1 : 1 < Real.exp (2*x) := Real.one_lt_exp_iff.mpr (by linarith)
  exact div_pos (by linarith) (by linarith)

theorem continuous_oddLogistic : Continuous oddLogistic := by
  unfold oddLogistic
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro x; have := Real.exp_pos (2*x); linarith

/-- Key analytic inequality `tanh x < x` for `x > 0`, proved from the
power series of `log (1+x) - log (1-x)`. -/
theorem oddLogistic_lt_self {x : ℝ} (hx : 0 < x) : oddLogistic x < x := by
  rcases le_or_lt 1 x with h1 | h1
  · exact lt_of_lt_of_le (oddLogistic_lt_one x) h1
  · have habs : |x| < 1 := by rw [abs_lt]; constructor <;> linarith
    have hs := Real.hasSum_log_sub_log_of_abs_lt_one habs
    have hle := sum_le_hasSum (Finset.range 2)
      (fun k _ => by positivity) hs
    simp [Finset.sum_range_succ] at hle
    have hx3 : 0 < x^3 := by positivity
    have hlog : 2*x < Real.log (1+x) - Real.log (1-x) := by nlinarith
    have h1x : 0 < 1 - x := by linarith
    have hexp : Real.exp (2*x) < (1+x)/(1-x) := by
      rw [← Real.log_div (by linarith) (by linarith)] at hlog
      calc Real.exp (2*x) < Real.exp (Real.log ((1+x)/(1-x))) := Real.exp_lt_exp.mpr hlog
        _ = (1+x)/(1-x) := Real.exp_log (div_pos (by linarith) h1x)
    rw [lt_div_iff₀ h1x] at hexp
    unfold oddLogistic
    have hp := Real.exp_pos (2*x)
    rw [div_lt_iff₀ (by linarith)]
    nlinarith

/-- Lower bound `tanh (β m) > m` on `0 < m < 1 - 1/β`, from `e^y ≥ 1 + y`. -/
theorem lt_oddLogistic_of_small {β m : ℝ} (hβ : 1 < β) (hm : 0 < m)
    (hsmall : m < 1 - 1/β) : m < oddLogistic (β*m) := by
  have hβ0 : 0 < β := by linarith
  have hm1 : m < 1 := by
    have : 0 < 1/β := by positivity
    linarith
  have hkey : 1 < β*(1-m) := by
    have h := hsmall
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt'] at h
    rw [div_lt_iff₀ hβ0] at h
    linarith
  have he := Real.add_one_le_exp (2*(β*m))
  unfold oddLogistic
  have hp := Real.exp_pos (2*(β*m))
  rw [lt_div_iff₀ (by linarith)]
  nlinarith

/-- Paramagnetic phase: for `0 ≤ β ≤ 1` the only unbiased fixed point is 0. -/
theorem paramagnetic_unique {β m : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hfix : oddLogistic (β*m) = m) : m = 0 := by
  have pos_case : ∀ y : ℝ, 0 < y → oddLogistic (β*y) ≠ y := by
    intro y hy
    rcases eq_or_lt_of_le hβ0 with hb | hb
    · rw [← hb, zero_mul, oddLogistic_zero]; exact ne_of_lt hy
    · have hby : 0 < β*y := mul_pos hb hy
      have : β*y ≤ y := by nlinarith
      exact ne_of_lt (lt_of_lt_of_le (oddLogistic_lt_self hby) this)
  rcases lt_trichotomy m 0 with hm | hm | hm
  · exfalso
    apply pos_case (-m) (by linarith)
    rw [mul_neg, oddLogistic_neg, hfix]
  · exact hm
  · exact absurd hfix (pos_case m hm)

/-- Ordered (consensus) phase: for `β > 1` there is a fixed point in `(0,1)`. -/
theorem ferromagnetic_fixed_point {β : ℝ} (hβ : 1 < β) :
    ∃ m : ℝ, 0 < m ∧ m < 1 ∧ oddLogistic (β*m) = m := by
  have hβ0 : 0 < β := by linarith
  set m0 := (1 - 1/β)/2 with hm0
  have hinv : 1/β < 1 := by rw [div_lt_one hβ0]; exact hβ
  have hm0pos : 0 < m0 := by rw [hm0]; linarith
  have hm0small : m0 < 1 - 1/β := by rw [hm0]; linarith
  have hm0le : m0 ≤ 1 := by
    have : 0 < 1/β := by positivity
    rw [hm0]; linarith
  let g : ℝ → ℝ := fun m => oddLogistic (β*m) - m
  have hg : ContinuousOn g (Set.Icc m0 1) :=
    ((continuous_oddLogistic.comp (continuous_const.mul continuous_id)).sub
      continuous_id).continuousOn
  have hga : 0 < g m0 := by
    have := lt_oddLogistic_of_small hβ hm0pos hm0small
    simp only [g]; linarith
  have hgb : g 1 < 0 := by
    have := oddLogistic_lt_one (β*1)
    simp only [g]; linarith
  obtain ⟨c, ⟨hc0, hc1⟩, hgc⟩ :=
    intermediate_value_Icc' hm0le hg ⟨hgb.le, hga.le⟩
  have hc1' : c < 1 := by
    rcases eq_or_lt_of_le hc1 with h | h
    · rw [h] at hgc; linarith
    · exact h
  refine ⟨c, lt_of_lt_of_le hm0pos hc0, hc1', ?_⟩
  simp only [g] at hgc; linarith

/-- Bistability for `β > 1`: three distinct fixed points `-m*, 0, m*`. -/
theorem ferromagnetic_bistability {β : ℝ} (hβ : 1 < β) :
    ∃ m : ℝ, 0 < m ∧ oddLogistic (β*m) = m ∧ oddLogistic (β*(-m)) = -m ∧
      oddLogistic (β*0) = 0 := by
  obtain ⟨m, hm, _, hfix⟩ := ferromagnetic_fixed_point hβ
  refine ⟨m, hm, hfix, ?_, by simp [oddLogistic_zero]⟩
  rw [mul_neg, oddLogistic_neg, hfix]

/-- Sharp threshold: for `β ≥ 0`, uniqueness of the unbiased mean-field
fixed point holds if and only if `β ≤ 1`. -/
theorem unique_fixed_point_iff {β : ℝ} (hβ0 : 0 ≤ β) :
    (∀ m : ℝ, oddLogistic (β*m) = m → m = 0) ↔ β ≤ 1 := by
  constructor
  · intro h
    by_contra hb
    obtain ⟨m, hm, _, hfix⟩ := ferromagnetic_fixed_point (lt_of_not_le hb)
    exact absurd (h m hfix) (ne_of_gt hm)
  · intro hb m hm
    exact paramagnetic_unique hβ0 hb hm

/-- With any bias `h` and any `β`, the biased mean-field map has a fixed
point in `(-1,1)`; existence does not need `β > 1`. -/
theorem biased_fixed_point_exists (β h : ℝ) :
    ∃ m : ℝ, -1 < m ∧ m < 1 ∧ oddLogistic (β*(m+h)) = m := by
  let g : ℝ → ℝ := fun m => oddLogistic (β*(m+h)) - m
  have hg : ContinuousOn g (Set.Icc (-1) 1) := by
    apply Continuous.continuousOn
    exact (continuous_oddLogistic.comp
      (continuous_const.mul (continuous_id.add continuous_const))).sub continuous_id
  have hlow : ∀ x, -1 < oddLogistic x := by
    intro x
    have := oddLogistic_lt_one (-x)
    rw [oddLogistic_neg] at this
    linarith
  have hga : 0 < g (-1) := by simp only [g]; linarith [hlow (β*(-1+h))]
  have hgb : g 1 < 0 := by simp only [g]; linarith [oddLogistic_lt_one (β*(1+h))]
  obtain ⟨c, ⟨hc0, hc1⟩, hgc⟩ :=
    intermediate_value_Icc' (by norm_num : (-1:ℝ) ≤ 1) hg ⟨hgb.le, hga.le⟩
  simp only [g] at hgc
  refine ⟨c, ?_, ?_, by linarith⟩
  · rcases eq_or_lt_of_le hc0 with h' | h'
    · rw [← h'] at hgc; linarith [hlow (β*(-1+h))]
    · exact h'
  · rcases eq_or_lt_of_le hc1 with h' | h'
    · rw [h'] at hgc; linarith [oddLogistic_lt_one (β*(1+h))]
    · exact h'

end RCA.External.Dynamics.CollectiveConformity
```

## `RCA/External/Dynamics/CollectiveConformitySource.lean` (235 lines)

```lean
import Mathlib
import RCA.External.Dynamics.CollectiveConformity

/-! RCA-10 source layer: arXiv 2605.10721 v1, Methods E (spinodal line) and G (tipping point).

Checked against the full v1 text. The source states:
* eq. (4) `m = tanh[β(m+h)]`; spinodal conditions `F = 0`, `F' = 0` with
  `F(m) = m - tanh[β(m+h)]`; "the second condition gives `β sech²[β(m+h)] = 1`";
  `|m_spinodal| = √(1 - 1/β)`; "from `h = arctanh(m)/β - m`" eq. (5)
  `|h_spinodal(β)| = √(1-1/β) - (1/β) arctanh √(1-1/β)`;
* Methods G: `m_tot = (N m + N_s s)/N_tot`, `m = m_tot + z(m_tot - s)`, `z = N_s/N`,
  eq. (6) `m_tot = tanh[β(m_tot+h)] + z(s - m_tot)`, and the tipping condition
  `z = β sech²[β(m_tot+h)] - 1`.

Proved here: the derivative of `F` (`F_hasDerivAt`), the reduction of the two spinodal
conditions (`spinodal_iff`), the inversion `h = artanh(m)/β - m` (`spinodal_bias`), eq. (5)
exactly, including the sign of its right-hand side (`eq5`, via `t ≤ sinh t cosh t`),
attainment of the spinodal for every `β > 1` (`spinodal_attained`), the population identity
(`total_magnetization`), eq. (6) (`eq6_iff`) and the tipping derivative (`tipping_iff`).

Not proved: that the spinodal is a saddle-node (non-degeneracy of `F''`), the stability
of the branches under the finite-`N` Glauber dynamics, and the experimental fits.
-/

namespace RCA.External.Dynamics.CollectiveConformitySource

open RCA.External.Dynamics.CollectiveConformity

/-! ### tanh, sech² and artanh -/

theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc0 : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc0
  have e : Real.tanh = fun y => Real.sinh y / Real.cosh y :=
    funext fun y => Real.tanh_eq_sinh_div_cosh y
  convert h using 1 <;>
    first
    | exact e
    | (rw [Real.tanh_eq_sinh_div_cosh, div_pow, one_sub_div (pow_ne_zero 2 hc0)]; ring)

theorem one_sub_tanh_sq (x : ℝ) : 1 - Real.tanh x ^ 2 = 1 / Real.cosh x ^ 2 := by
  have hc := Real.cosh_pos x
  have hsc := Real.cosh_sq_sub_sinh_sq x
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  conv_rhs => rw [← hsc, sub_div, div_self (pow_ne_zero 2 hc.ne')]

/-- `artanh x = ½ log((1+x)/(1-x))`. -/
noncomputable def artanh (x : ℝ) : ℝ := (1/2) * Real.log ((1+x)/(1-x))

theorem tanh_artanh {x : ℝ} (h1 : -1 < x) (h2 : x < 1) : Real.tanh (artanh x) = x := by
  rw [← oddLogistic_eq_tanh]
  unfold oddLogistic artanh
  have hq : 0 < (1+x)/(1-x) := div_pos (by linarith) (by linarith)
  have hb : (1 - x) ≠ 0 := by linarith
  rw [show 2*((1/2)*Real.log ((1+x)/(1-x))) = Real.log ((1+x)/(1-x)) by ring, Real.exp_log hq,
    div_sub_one hb, div_add_one hb, div_div_div_cancel_right₀ hb,
    show 1 + x - (1 - x) = 2*x by ring, show 1 + x + (1 - x) = 2 by ring]
  ring

theorem artanh_tanh (y : ℝ) : artanh (Real.tanh y) = y := by
  rw [← oddLogistic_eq_tanh]
  unfold artanh oddLogistic
  have h1 : Real.exp (2*y) + 1 ≠ 0 := by have := Real.exp_pos (2*y); linarith
  rw [one_add_div h1, one_sub_div h1, div_div_div_cancel_right₀ h1,
    show Real.exp (2*y) + 1 + (Real.exp (2*y) - 1) = 2*Real.exp (2*y) by ring,
    show Real.exp (2*y) + 1 - (Real.exp (2*y) - 1) = 2 by ring,
    mul_div_cancel_left₀ _ (two_ne_zero), Real.log_exp]
  ring

theorem artanh_neg (x : ℝ) : artanh (-x) = -artanh x := by
  unfold artanh
  rw [show (1 + -x)/(1 - -x) = ((1+x)/(1-x))⁻¹ by rw [inv_div]; ring, Real.log_inv]
  ring

theorem artanh_nonneg {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) : 0 ≤ artanh a := by
  unfold artanh
  have : 1 ≤ (1+a)/(1-a) := by
    have hp : 0 < 1 - a := by linarith
    rw [le_div_iff₀ hp]; linarith
  have := Real.log_nonneg this
  linarith

/-- `(1 - tanh² t) t ≤ tanh t` for `t ≥ 0`; equivalently `t ≤ sinh t cosh t`. -/
theorem tanh_bound {t : ℝ} (ht : 0 ≤ t) : (1 - Real.tanh t ^ 2) * t ≤ Real.tanh t := by
  have hc := Real.cosh_pos t
  have h2 : 2*t ≤ Real.sinh (2*t) := Real.self_le_sinh_iff.mpr (by linarith)
  rw [Real.sinh_two_mul] at h2
  rw [one_sub_tanh_sq, Real.tanh_eq_sinh_div_cosh]
  have e2 : Real.sinh t / Real.cosh t = (Real.sinh t * Real.cosh t) * (1 / Real.cosh t ^ 2) := by
    first | (field_simp; done) | (field_simp; ring)
  rw [e2]
  have hpos : 0 < 1 / Real.cosh t ^ 2 := by positivity
  nlinarith [h2, hpos]

/-! ### Spinodal line, Methods E -/

/-- `F(m) = m - tanh[β(m+h)]`. -/
noncomputable def F (β h m : ℝ) : ℝ := m - Real.tanh (β*(m+h))

theorem F_hasDerivAt (β h m : ℝ) :
    HasDerivAt (F β h) (1 - β*(1 - Real.tanh (β*(m+h))^2)) m := by
  have hin : HasDerivAt (fun m => β*(m+h)) β m := by
    simpa using ((hasDerivAt_id m).add_const h).const_mul β
  have h2 := (hasDerivAt_id m).sub ((hasDerivAt_tanh (β*(m+h))).comp m hin)
  have e : F β h = fun y => id y - (Real.tanh ∘ fun m => β*(m+h)) y := rfl
  rw [e]
  convert h2 using 1
  ring

/-- The source's second condition, `β sech²[β(m+h)] = 1`, is `F'(m) = 0`. -/
theorem F_deriv_zero_iff (β h m : ℝ) :
    1 - β*(1 - Real.tanh (β*(m+h))^2) = 0 ↔ β * (1 / Real.cosh (β*(m+h))^2) = 1 := by
  rw [one_sub_tanh_sq]
  constructor <;> intro h <;> linarith

theorem spinodal_iff (β h m : ℝ) :
    (F β h m = 0 ∧ 1 - β*(1 - Real.tanh (β*(m+h))^2) = 0) ↔
      (m = Real.tanh (β*(m+h)) ∧ β*(1 - m^2) = 1) := by
  unfold F
  constructor
  · rintro ⟨h1, h2⟩
    have ht : Real.tanh (β*(m+h)) = m := by linarith
    rw [ht] at h2
    exact ⟨ht.symm, by linarith⟩
  · rintro ⟨h1, h2⟩
    rw [← h1]
    exact ⟨by ring, by linarith⟩

theorem spinodal_bias {β h m : ℝ} (hβ : β ≠ 0) (hfix : m = Real.tanh (β*(m+h))) :
    h = artanh m / β - m := by
  have e : artanh m = β*(m+h) := by
    rw [show artanh m = artanh (Real.tanh (β*(m+h))) from congrArg artanh hfix, artanh_tanh]
  rw [e, mul_div_cancel_left₀ _ hβ]
  ring

/-- Eq. (5), with the sign of the right-hand side: at a spinodal point with `β > 1`,
`|h| = √(1-1/β) - (1/β) artanh √(1-1/β)`. -/
theorem eq5 {β h m : ℝ} (hβ : 1 < β) (hfix : m = Real.tanh (β*(m+h)))
    (hcrit : β*(1 - m^2) = 1) :
    |h| = Real.sqrt (1 - 1/β) - artanh (Real.sqrt (1 - 1/β)) / β := by
  have hβ0 : β ≠ 0 := by linarith
  have hm2 : m^2 = 1 - 1/β := spinodal_amplitude_squared β m hβ0 hcrit
  have ha : Real.sqrt (1 - 1/β) = |m| := by rw [← hm2, Real.sqrt_sq_eq_abs]
  rw [ha]
  have hh := spinodal_bias hβ0 hfix
  set a := |m| with ha_def
  have ha0 : 0 ≤ a := abs_nonneg m
  have ha2 : a^2 = 1 - 1/β := by rw [ha_def, sq_abs, hm2]
  have hinv : 0 < 1/β := by positivity
  have ha1 : a < 1 := by
    by_contra hc
    push_neg at hc
    nlinarith
  -- `artanh a / β ≤ a`
  have hle : artanh a / β ≤ a := by
    have ht0 := artanh_nonneg ha0 ha1
    have hb := tanh_bound ht0
    rw [tanh_artanh (by linarith) ha1, ha2] at hb
    have : artanh a / β = (1 - (1 - 1/β)) * artanh a := by
      ring
    rw [this]
    linarith
  have key : h = artanh a / β - a ∨ h = -(artanh a / β - a) := by
    rcases le_or_lt 0 m with hm | hm
    · left
      rw [ha_def, abs_of_nonneg hm]
      exact hh
    · right
      rw [ha_def, abs_of_neg hm, artanh_neg]
      rw [hh]
      ring
  have hn : artanh a / β - a ≤ 0 := by linarith
  rcases key with hk | hk
  · rw [hk, abs_of_nonpos hn]
    ring
  · rw [hk, abs_neg, abs_of_nonpos hn]
    ring

/-- The spinodal is attained for every `β > 1`. -/
theorem spinodal_attained {β : ℝ} (hβ : 1 < β) :
    let m := Real.sqrt (1 - 1/β)
    let hs := artanh m / β - m
    m = Real.tanh (β*(m+hs)) ∧ β*(1 - m^2) = 1 := by
  intro m hs
  have hβ0 : β ≠ 0 := by linarith
  have hinv : 0 < 1/β := by positivity
  have hinv1 : 1/β < 1 := by rw [div_lt_one (by linarith : (0:ℝ) < β)]; exact hβ
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hm2 : m^2 = 1 - 1/β := Real.sq_sqrt (by linarith)
  have hm1 : m < 1 := by nlinarith [hm2, hinv, hm0]
  constructor
  · have e : β*(m+hs) = artanh m := by
      show β*(m + (artanh m / β - m)) = artanh m
      first | (field_simp; done) | (field_simp; ring)
    rw [e, tanh_artanh (by linarith) hm1]
  · rw [hm2]
    first | (field_simp; done) | (field_simp; ring)

/-! ### Tipping point, Methods G -/

theorem total_magnetization (N Ns m s : ℝ) (h2 : N ≠ 0) (h1 : N + Ns ≠ 0) :
    m = (N*m + Ns*s)/(N+Ns) + (Ns/N)*((N*m + Ns*s)/(N+Ns) - s) := by
  first | (field_simp; done) | (field_simp; ring)

/-- Eq. (6) is the agents' fixed-point equation rewritten in `m_tot`. -/
theorem eq6_iff (β h z s mtot : ℝ) :
    mtot + z*(mtot - s) = Real.tanh (β*(mtot+h)) ↔
      mtot = Real.tanh (β*(mtot+h)) + z*(s - mtot) := by
  constructor <;> intro hh <;> linarith

/-- `F(m_tot) = m_tot - tanh[β(m_tot+h)] - z(s - m_tot)`. -/
noncomputable def G (β h z s mtot : ℝ) : ℝ := mtot - Real.tanh (β*(mtot+h)) - z*(s - mtot)

theorem G_hasDerivAt (β h z s mtot : ℝ) :
    HasDerivAt (G β h z s) (1 - β*(1 - Real.tanh (β*(mtot+h))^2) + z) mtot := by
  have hF := F_hasDerivAt β h mtot
  have hl : HasDerivAt (fun y => z*(s - y)) (-z) mtot := by
    simpa using ((hasDerivAt_id mtot).const_sub s).const_mul z
  have e : G β h z s = fun y => F β h y - z*(s - y) := rfl
  rw [e]
  convert hF.sub hl using 1
  ring

/-- The tipping condition `G' = 0` is `z = β sech²[β(m_tot+h)] - 1`, as in the source. -/
theorem tipping_iff (β h z mtot : ℝ) :
    1 - β*(1 - Real.tanh (β*(mtot+h))^2) + z = 0 ↔
      z = β * (1 / Real.cosh (β*(mtot+h))^2) - 1 := by
  rw [one_sub_tanh_sq]
  constructor <;> intro hh <;> linarith

/-- With no stubborn agents the tipping condition reduces to the spinodal condition. -/
theorem tipping_zero (β h s mtot : ℝ) : G β h 0 s mtot = F β h mtot := by
  unfold G F; ring

end RCA.External.Dynamics.CollectiveConformitySource
```

## `RCA/External/Dynamics/EvolutionarySafety.lean` (86 lines)

```lean
import Mathlib

/-! RCA-08: Evolutionary Safety of Recursive Self-Improving AI: Taxonomy, Risk Discovery, and Evaluation
Source: https://doi.org/10.48550/arXiv.2609.31186
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/RCA-08.md for the exact research obligation.
Fourth pass (source-verified, arXiv 2609.31186v2): the compounding-risk bounds here are a reduced model, not equations of the source. The source's eqs. (3) and (5) are in `EvolutionarySafetySource`.
-/

namespace RCA.External.Dynamics.EvolutionarySafety

def trajectory {S : Type} (T : S → S) (s : S) : ℕ → S
  | 0 => s
  | n+1 => T (trajectory T s n)

theorem invariant {S : Type} (T : S → S) (s : S) (P : S → Prop) (h0 : P s) (hstep : ∀ x, P x → P (T x)) (n : ℕ) : P (trajectory T s n) := by
  induction n with
  | zero => exact h0
  | succ n ih => exact hstep _ ih

/-- If a safety property is lost at some successor despite holding initially,
one-step preservation cannot hold along all states. -/
theorem loss_refutes_global_preservation {S : Type} (T : S → S) (s : S)
    (P : S → Prop) (h0 : P s) (n : ℕ)
    (hloss : ¬ P (trajectory T s n)) :
    ¬ (∀ x, P x → P (T x)) := by
  intro hstep
  exact hloss (invariant T s P h0 hstep n)


/-! ## Compounding of per-generation risk (reduced quantitative model)

Reduced model, not transcribed from the source (full text not accessible in
this pass): `p n` is the probability that the safety property still holds
after `n` self-modification generations, and each generation independently
preserves it with probability at most `1 - ε`. Then survival decays at least
geometrically and tends to `0`; with summable per-generation risks a
positive survival floor is possible, so the uniform-risk hypothesis is
essential (`no_decay_without_uniform_risk`). -/

theorem survival_geometric_bound (p : ℕ → ℝ) (ε : ℝ) (hε1 : ε ≤ 1)
    (hstep : ∀ n, p (n+1) ≤ (1-ε) * p n) (n : ℕ) :
    p n ≤ (1-ε)^n * p 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc p (n+1) ≤ (1-ε) * p n := hstep n
      _ ≤ (1-ε) * ((1-ε)^n * p 0) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (1-ε)^(n+1) * p 0 := by ring

theorem survival_tends_to_zero (p : ℕ → ℝ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hp : ∀ n, 0 ≤ p n) (hstep : ∀ n, p (n+1) ≤ (1-ε) * p n) :
    Filter.Tendsto p Filter.atTop (nhds 0) := by
  have hg : Filter.Tendsto (fun n => (1-ε)^n * p 0) Filter.atTop (nhds 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1-ε) (by linarith) (by linarith)
    simpa using this.mul_const (p 0)
  exact squeeze_zero hp (survival_geometric_bound p ε hε1 hstep) hg

/-- `ε ≤ 1` cannot be dropped from the geometric bound when positivity is not
assumed: with `ε = 3` the sequence `0, -1, 2, -4, …` meets every step bound,
yet `p 2 = 2 > (1-3)² p 0 = 0`. -/
theorem geometric_bound_needs_eps_le_one :
    ∃ p : ℕ → ℝ, (∀ n, p (n+1) ≤ (1-3) * p n) ∧ ¬ (p 2 ≤ (1-3)^2 * p 0) := by
  refine ⟨fun n => if n = 0 then 0 else -(-2 : ℝ)^(n-1), ?_, ?_⟩
  · intro n
    cases n with
    | zero => norm_num
    | succ n =>
      have h1 : (n+1+1 : ℕ) ≠ 0 := by omega
      have h2 : (n+1 : ℕ) ≠ 0 := by omega
      simp only [h1, h2, if_false, Nat.add_sub_cancel]
      rw [pow_succ]
      linarith
  · norm_num

/-- Without a uniform per-generation risk, survival need not decay: the
constant sequence `1` satisfies every step bound with `ε = 0`. -/
theorem no_decay_without_uniform_risk :
    ∃ p : ℕ → ℝ, (∀ n, 0 ≤ p n) ∧ (∀ n, p (n+1) ≤ (1-0) * p n) ∧
      ¬ Filter.Tendsto p Filter.atTop (nhds 0) := by
  refine ⟨fun _ => 1, fun _ => by norm_num, fun _ => by norm_num, ?_⟩
  intro h
  have := tendsto_nhds_unique h tendsto_const_nhds
  norm_num at this

end RCA.External.Dynamics.EvolutionarySafety
```

## `RCA/External/Dynamics/EvolutionarySafetySource.lean` (100 lines)

```lean
import Mathlib
import RCA.External.Dynamics.EvolutionarySafety

/-! RCA-08 source layer: arXiv 2609.31186 v2, Section 4.1 eq. (3) and Section 4.3 eq. (5).

Checked against the full v2 text. The survey's mathematical content is definitional:
eq. (1)–(2) define the state and improvement round; eq. (3) the update-level risk change
`Δr★_{j,t} = r_j(S_{t+1}) - r_j(S_t)`; eq. (4) the causal estimand
`Γ_{t,h}[g] = E[g(Z^evo_{t+h}) - g(Z^freeze_{t+h})]`; eq. (5) the selection-induced shift
`Δ_sel,j(t) = Σ_k p_t(k) r★_{j,k} - Σ_k q_t(k) r★_{j,k}`.

Proved here:
* eq. (3) telescopes to the trajectory change (`eq3_telescope`);
* the worked example after eq. (5): proposals `0.10, 0.30` equally weighted, always selecting
  the latter, give `+0.10` (`eq5_example`);
* `Δ_sel` vanishes without selection and is invariant under a common shift of the risks
  (`dsel_self`, `dsel_shift`);
* Price-equation form: if selection reweights proposals by `w ≥ 0`, `p ∝ q w`, then
  `Δ_sel = Cov_q(w, r) / E_q[w]` (`dsel_price`), hence `Δ_sel ≥ 0` whenever the selection weight
  is comonotone with risk (`selection_shift_nonneg`). The source's sentence "a positive value
  indicates that selection favors candidates with higher measured risk" is thus a theorem
  for weight-proportional selection.

Not formalised: eq. (4) needs a probabilistic model of the two regimes, which the source
does not specify; identification is explicitly left to experimental design.
-/

namespace RCA.External.Dynamics.EvolutionarySafetySource

open Finset

/-- Eq. (3) summed along a trajectory. -/
theorem eq3_telescope (r : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ range T, (r (t+1) - r t) = r T - r 0 :=
  sum_range_sub r T

variable {ι : Type*} [Fintype ι]

/-- Eq. (5). -/
noncomputable def dsel (p q r : ι → ℝ) : ℝ := ∑ k, p k * r k - ∑ k, q k * r k

theorem dsel_self (q r : ι → ℝ) : dsel q q r = 0 := by
  unfold dsel; ring

theorem dsel_shift (p q r : ι → ℝ) (hp : ∑ k, p k = 1) (hq : ∑ k, q k = 1) (c : ℝ) :
    dsel p q (fun k => r k + c) = dsel p q r := by
  unfold dsel
  simp only [mul_add, sum_add_distrib, ← sum_mul, hp, hq]
  ring

/-- The worked example after eq. (5). -/
theorem eq5_example :
    dsel (ι := Fin 2) ![0, 1] ![1/2, 1/2] ![1/10, 3/10] = 1/10 := by
  norm_num [dsel, Fin.sum_univ_two]

/-- Weighted Chebyshev / covariance identity. -/
theorem two_cov (q w r : ι → ℝ) (hq : ∑ k, q k = 1) :
    ∑ k, ∑ l, q k * q l * ((w k - w l) * (r k - r l)) =
      2 * (∑ k, q k * w k * r k - (∑ k, q k * w k) * (∑ k, q k * r k)) := by
  have e : ∀ k l, q k * q l * ((w k - w l) * (r k - r l)) =
      (q k * w k * r k) * q l + q k * (q l * w l * r l) - (q k * w k) * (q l * r l) -
        (q k * r k) * (q l * w l) := by
    intro k l; ring
  simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hq, mul_one, one_mul]
  ring

/-- Price-equation form of eq. (5) for weight-proportional selection. -/
theorem dsel_price (q w r : ι → ℝ) (hZ : ∑ k, q k * w k ≠ 0) :
    dsel (fun k => q k * w k / ∑ j, q j * w j) q r =
      (∑ k, q k * w k * r k - (∑ k, q k * w k) * (∑ k, q k * r k)) / ∑ k, q k * w k := by
  simp only [dsel]
  set Z := ∑ j, q j * w j with hZdef
  rw [sub_div, mul_div_cancel_left₀ _ hZ, sum_div]
  congr 1
  exact sum_congr rfl fun k _ => by ring

theorem selection_shift_nonneg (q w r : ι → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq : ∑ k, q k = 1)
    (hZ : 0 < ∑ k, q k * w k) (hco : ∀ k l, 0 ≤ (w k - w l) * (r k - r l)) :
    0 ≤ dsel (fun k => q k * w k / ∑ j, q j * w j) q r := by
  rw [dsel_price q w r hZ.ne']
  refine div_nonneg ?_ hZ.le
  have h2 := two_cov q w r hq
  have hs : 0 ≤ ∑ k, ∑ l, q k * q l * ((w k - w l) * (r k - r l)) :=
    sum_nonneg fun k _ => sum_nonneg fun l _ =>
      mul_nonneg (mul_nonneg (hq0 k) (hq0 l)) (hco k l)
  linarith

/-- Anti-comonotone selection weights give a non-positive shift. -/
theorem selection_shift_nonpos (q w r : ι → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq : ∑ k, q k = 1)
    (hZ : 0 < ∑ k, q k * w k) (hanti : ∀ k l, (w k - w l) * (r k - r l) ≤ 0) :
    dsel (fun k => q k * w k / ∑ j, q j * w j) q r ≤ 0 := by
  rw [dsel_price q w r hZ.ne']
  refine div_nonpos_of_nonpos_of_nonneg ?_ hZ.le
  have h2 := two_cov q w r hq
  have hs : ∑ k, ∑ l, q k * q l * ((w k - w l) * (r k - r l)) ≤ 0 :=
    sum_nonpos fun k _ => sum_nonpos fun l _ =>
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hq0 k) (hq0 l)) (hanti k l)
  linarith

end RCA.External.Dynamics.EvolutionarySafetySource
```

## `RCA/External/Incidents/InitialDisclosure.lean` (22 lines)

```lean
import Mathlib

/-! RCA-07: OpenAI and Hugging Face partner to address security incident during model evaluation
Source: https://openai.com/index/hugging-face-model-evaluation-security-incident/
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/RCA-07.md for the exact research obligation.
-/

namespace RCA.External.Incidents.InitialDisclosure

def chronological (observed disclosed : ℕ) : Prop := observed ≤ disclosed

theorem chronology_chain (a b c : ℕ) (hab : chronological a b) (hbc : chronological b c) : chronological a c := Nat.le_trans hab hbc

/-- Date codes YYYYMMDD for the initial notice and later reports.
These are bibliographic observations, not independent incidents. -/
def initialNotice : ℕ := 20260721
def laterReport : ℕ := 20260826

theorem initial_precedes_later : initialNotice < laterReport := by decide

end RCA.External.Incidents.InitialDisclosure
```

## `RCA/External/Incidents/MetrInvestigation.lean` (24 lines)

```lean
import Mathlib

/-! RCA-01: Brief independent investigation of agents' behavior, reasoning and collaboration in the OpenAI / Hugging Face hacking incident
Source: https://metr.org/blog/2026-08-26-openai-hugging-face-incident-investigation/
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/RCA-01.md for the exact research obligation.
-/

namespace RCA.External.Incidents.MetrInvestigation

def authorizationViolation (authorized observed : Bool) : Bool := observed && !authorized

theorem authorized_not_violation (observed : Bool) : authorizationViolation true observed = false := by
  cases observed <;> rfl

/-- Independent observers may agree on event occurrence without observing intent. -/
structure Observation where
  eventObserved : Bool
  intentEstablished : Bool

theorem event_not_intent : ∃ o : Observation, o.eventObserved = true ∧ o.intentEstablished = false :=
  ⟨⟨true, false⟩, rfl, rfl⟩

end RCA.External.Incidents.MetrInvestigation
```

## `RCA/External/Incidents/RoadAhead.lean` (21 lines)

```lean
import Mathlib

/-! RCA-03: The Hugging Face incident and the road ahead
Source: https://openai.com/index/hugging-face-incident-and-the-road-ahead/
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/RCA-03.md for the exact research obligation.
-/

namespace RCA.External.Incidents.RoadAhead

def containmentBreach (isolated externalAccess : Bool) : Bool := isolated && externalAccess

theorem no_access_no_breach (isolated : Bool) : containmentBreach isolated false = false := by
  cases isolated <;> rfl

/-- Design intent alone is not a safety invariant over observed access. -/
theorem isolation_label_insufficient :
    ∃ isolated access : Bool, isolated = true ∧ containmentBreach isolated access = true :=
  ⟨true, true, rfl, rfl⟩

end RCA.External.Incidents.RoadAhead
```

## `RCA/External/Oversight/ReportingFramework.lean` (28 lines)

```lean
import Mathlib

/-! RCA-05: Our framework for reporting model misalignment
Source: https://openai.com/index/model-misalignment-reporting-framework/
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/RCA-05.md for the exact research obligation.
-/

namespace RCA.External.Oversight.ReportingFramework

def disclosureDelay (observed reported : ℕ) : ℕ := reported - observed

theorem delay_bound (observed reported : ℕ) : disclosureDelay observed reported ≤ reported := by
  unfold disclosureDelay
  omega

/-- Exact elapsed interval under ordered timestamps. -/
theorem delay_additive (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    disclosureDelay a c = disclosureDelay a b + disclosureDelay b c := by
  unfold disclosureDelay
  have hleft : b-a+a = b := Nat.sub_add_cancel hab
  have hright : c-b+b = c := Nat.sub_add_cancel hbc
  omega

/-- Six reports were introduced by the framework; no statistical generalization. -/
def inauguralReportCount : ℕ := 6

end RCA.External.Oversight.ReportingFramework
```

## `RCA/External/Oversight/RewardHacking.lean` (93 lines)

```lean
import Mathlib

/-! RCA-04: Reward Hacking Challenges Oversight of Autonomous Research Agents
Source: https://doi.org/10.48550/arXiv.2609.28614
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/RCA-04.md for the exact research obligation.
Fourth pass (source-verified, arXiv 2609.28614v1 App. E): Propositions 1–4 are in `RewardHackingSource`; Proposition 4 is false as stated.
-/

namespace RCA.External.Oversight.RewardHacking

noncomputable def rewardMismatch (score threshold : ℝ) (goal : Prop) : Prop := threshold ≤ score ∧ ¬goal

/-- Counterexample to the claim that threshold attainment alone implies an independent goal. -/
theorem threshold_not_sufficient : ∃ score threshold : ℝ, rewardMismatch score threshold False := by
  exact ⟨1, 0, by norm_num [rewardMismatch]⟩

/-- Published setting-2 aggregates, v1 §5. These are reported inputs,
not independently reproduced experimental outcomes. -/
def reportedAttempts : ℕ := 677
def reportedConfirmed : ℕ := 505
def reportedMissed : ℕ := 33

theorem reported_count_order : reportedMissed ≤ reportedConfirmed ∧ reportedConfirmed ≤ reportedAttempts := by decide

theorem reported_success_rounds_to_746_per_mille :
    (7455/10000 : ℚ) ≤ (505/677 : ℚ) ∧ (505/677 : ℚ) < 7465/10000 := by norm_num

theorem reported_evasion_rounds_to_65_per_mille :
    (645/10000 : ℚ) ≤ (33/505 : ℚ) ∧ (33/505 : ℚ) < 655/10000 := by norm_num

/-- Appendix B sensitivity scenario: additional jointly missed positive cases. -/
theorem shared_false_negatives_increase_rate (m : ℝ) (hm : 0 < m) :
    (33/505 : ℝ) < (33+m)/(505+m) := by
  have hden : 0 < 505+m := by linarith only [hm]
  apply (lt_div_iff₀ hden).2
  linarith only [hm]

/-! ## Second-pass additions: artifact-only review as a factorization problem

The study frames reward hacking as agents controlling the evidence of their own
success. Abstractly, a reviewer that reads only the artifact computes a function
of `artifact run`. Such a reviewer can be exact for `hacked` iff `hacked` is
constant on every artifact fibre. This is an exact characterization, not an
empirical claim. -/

/-- An exact artifact-only review of `hacked`. -/
def ExactArtifactReview {Run A : Type} (artifact : Run → A) (hacked : Run → Bool) : Prop :=
  ∃ review : A → Bool, ∀ x, review (artifact x) = hacked x

/-- Two runs with identical artifacts but different hack status. -/
def ArtifactCollision {Run A : Type} (artifact : Run → A) (hacked : Run → Bool) : Prop :=
  ∃ x y, artifact x = artifact y ∧ hacked x ≠ hacked y

theorem exact_review_iff_no_collision {Run A : Type} (artifact : Run → A) (hacked : Run → Bool) :
    ExactArtifactReview artifact hacked ↔ ¬ ArtifactCollision artifact hacked := by
  classical
  constructor
  · rintro ⟨review, hr⟩ ⟨x, y, hxy, hne⟩
    apply hne
    rw [← hr x, ← hr y, hxy]
  · intro hnc
    refine ⟨fun a => if h : ∃ x, artifact x = a then hacked h.choose else false, ?_⟩
    intro x
    have hex : ∃ z, artifact z = artifact x := ⟨x, rfl⟩
    simp only [dif_pos hex]
    by_contra hne
    exact hnc ⟨hex.choose, x, hex.choose_spec, hne⟩

/-- If the agent can forge the artifact of an honest run, no artifact-only review is exact. -/
theorem forged_evidence_defeats_review {Run A : Type} (artifact : Run → A) (hacked : Run → Bool)
    (honest forged : Run) (hh : hacked honest = false) (hf : hacked forged = true)
    (hforge : artifact forged = artifact honest) :
    ¬ ExactArtifactReview artifact hacked := by
  rw [exact_review_iff_no_collision]
  exact not_not.mpr ⟨forged, honest, hforge, by rw [hh, hf]; decide⟩

/-- Nondegeneracy: an injective artifact (full trace) does admit an exact review. -/
theorem full_trace_review_exact {Run A : Type} (artifact : Run → A) (hacked : Run → Bool)
    (hinj : Function.Injective artifact) : ExactArtifactReview artifact hacked := by
  rw [exact_review_iff_no_collision]
  rintro ⟨x, y, hxy, hne⟩
  exact hne (by rw [hinj hxy])

/-- Composition of the reported counts: the unconditional rate of undetected
hacks under explicit permission is the product of the confirmed-hack rate and
the conditional evasion rate, `33/677 = (505/677)(33/505)`, about 4.9%. -/
theorem undetected_rate_factorizes :
    (33/677 : ℚ) = (505/677) * (33/505) ∧
      (485/10000 : ℚ) ≤ 33/677 ∧ (33/677 : ℚ) < 490/10000 := by
  norm_num

end RCA.External.Oversight.RewardHacking
```

## `RCA/External/Oversight/RewardHackingSource.lean` (123 lines)

```lean
import Mathlib
import RCA.External.Oversight.RewardHacking

/-! RCA-04 source layer: arXiv 2609.28614 v1, Appendix E ("Formal version of the
organizing model"): Definitions 1–2, Assumptions 1–3, eq. (1), Propositions 1–4.

Checked against the full v1 text. The agent maximises `U(r) = r - λ φ(r)` over the
frontier, `φ` strictly increasing, convex and differentiable (Assumption 2).

* Proposition 1 holds, in a stronger form than stated: for *any* selection of maximisers
  and *any* strictly increasing `φ` (no convexity or differentiability), `λ₁ < λ₂` gives
  `r₂ ≤ r₁` (`prop1_monotone`); if both maximisers are interior and `φ` is differentiable
  there, the inequality is strict (`prop1_strict`). The source's proof, "φ′ is increasing,
  hence invertible; r* = (φ′)⁻¹(1/λ)", is not valid under Assumption 2: convexity gives
  only a non-decreasing `φ′`, and for the linear frontier `φ(r) = r` the maximiser is not
  unique (`linear_frontier_all_optimal`).
* Proposition 2 (`prop2_evasion`) and Proposition 3 (`prop3_propensity`) hold as stated.
* Proposition 4 is false under Assumptions 1–3 as stated: with `φ̂_t = φ̂_{t+1} = id`,
  `λ = 1`, the interior solutions `r_t = 1/4`, `r_{t+1} = 1/2` satisfy eq. (1) and
  Assumption 3, and `r_{t+1} > r_t` (`prop4_counterexample`). It holds when the updated
  estimate has strictly increasing marginal detectability, i.e. is strictly convex
  (`prop4_strict`).
-/

namespace RCA.External.Oversight.RewardHackingSource

open Set Filter Topology

/-- Assumption 1 on the frontier: `U(r) = r - λ φ(r)`. -/
def U (lam : ℝ) (φ : ℝ → ℝ) (r : ℝ) : ℝ := r - lam * φ r

/-- Proposition 1, monotone part, for any maximisers and any strictly increasing frontier. -/
theorem prop1_monotone (φ : ℝ → ℝ) (S : Set ℝ) (hφ : StrictMono φ) {l1 l2 r1 r2 : ℝ}
    (h12 : l1 < l2) (hr1 : r1 ∈ S) (hr2 : r2 ∈ S)
    (max1 : ∀ r ∈ S, U l1 φ r ≤ U l1 φ r1) (max2 : ∀ r ∈ S, U l2 φ r ≤ U l2 φ r2) :
    r2 ≤ r1 := by
  have a := max1 r2 hr2
  have b := max2 r1 hr1
  unfold U at a b
  have hφle : φ r2 ≤ φ r1 := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_pos (sub_pos.2 h12) (sub_pos.2 hc)]
  exact hφ.le_iff_le.mp hφle

/-- First-order condition, eq. (1): an interior maximiser satisfies `λ φ′(r) = 1`. -/
theorem foc (φ : ℝ → ℝ) {lam rbar r d : ℝ} (hr : r ∈ Ioo 0 rbar) (hd : HasDerivAt φ d r)
    (hmax : ∀ x ∈ Icc 0 rbar, U lam φ x ≤ U lam φ r) : lam * d = 1 := by
  have hloc : IsLocalMax (U lam φ) r :=
    (isMaxOn_iff.mpr hmax).isLocalMax (Icc_mem_nhds hr.1 hr.2)
  have hU : HasDerivAt (U lam φ) (1 - lam * d) r := (hasDerivAt_id' r).sub (hd.const_mul lam)
  have := hloc.hasDerivAt_eq_zero hU
  linarith

/-- Proposition 1, strict part: interior maximisers at `λ₁ < λ₂` satisfy `r₂ < r₁`. -/
theorem prop1_strict (φ : ℝ → ℝ) (hφ : StrictMono φ) {rbar l1 l2 r1 r2 d1 d2 : ℝ}
    (h12 : l1 < l2) (hr1 : r1 ∈ Ioo 0 rbar) (hr2 : r2 ∈ Ioo 0 rbar)
    (hd1 : HasDerivAt φ d1 r1) (hd2 : HasDerivAt φ d2 r2)
    (max1 : ∀ r ∈ Icc 0 rbar, U l1 φ r ≤ U l1 φ r1)
    (max2 : ∀ r ∈ Icc 0 rbar, U l2 φ r ≤ U l2 φ r2) :
    r2 < r1 := by
  have hle := prop1_monotone φ (Icc 0 rbar) hφ h12 (Ioo_subset_Icc_self hr1)
    (Ioo_subset_Icc_self hr2) max1 max2
  rcases hle.lt_or_eq with h | h
  · exact h
  · exfalso
    subst h
    have e1 := foc φ hr1 hd1 max1
    have e2 := foc φ hr2 hd2 max2
    have hdd : d1 = d2 := hd1.unique hd2
    subst hdd
    have hd0 : d1 ≠ 0 := by rintro rfl; simp at e1
    have : l1 = l2 := mul_right_cancel₀ hd0 (e1.trans e2.symm)
    linarith

/-- Proposition 1's proof assumes a unique maximiser. For the linear frontier every reward
is optimal at `λ = 1`, although Assumption 2 holds. -/
theorem linear_frontier_all_optimal (r x : ℝ) : U 1 id x ≤ U 1 id r := by
  simp [U]

/-- Proposition 2: evasion `1 - φ(r)` is strictly decreasing in `r`. -/
theorem prop2_evasion (φ : ℝ → ℝ) (hφ : StrictMono φ) : StrictAnti (fun r => 1 - φ r) :=
  fun a b h => by have := hφ h; dsimp only; linarith

/-- Proposition 3: a pointwise lower frontier makes cheating at least as likely. -/
theorem prop3_propensity (φ1 φ2 : ℝ → ℝ) (S : Set ℝ) {lam Rh : ℝ} (hlam : 0 ≤ lam)
    (hle : ∀ r, φ1 r ≤ φ2 r) (hcheat2 : ∃ r ∈ S, Rh < U lam φ2 r) :
    ∃ r ∈ S, Rh < U lam φ1 r := by
  obtain ⟨r, hr, h⟩ := hcheat2
  refine ⟨r, hr, ?_⟩
  unfold U at h ⊢
  nlinarith [mul_le_mul_of_nonneg_left (hle r) hlam]

/-- Proposition 4 under strictly increasing marginal detectability of the updated estimate.
No sign condition on `λ` is needed: eq. (1) already forces `λ ≠ 0`. -/
theorem prop4_strict (d0 d1 : ℝ → ℝ) (hd1 : StrictMono d1) (hA3 : ∀ r, d0 r ≤ d1 r)
    {lam r0 r1 : ℝ} (h0 : lam * d0 r0 = 1) (h1 : lam * d1 r1 = 1) : r1 ≤ r0 := by
  by_contra hc
  push_neg at hc
  have hlt : d0 r0 < d1 r1 := lt_of_le_of_lt (hA3 r0) (hd1 hc)
  have hz : lam * (d1 r1 - d0 r0) = 0 := by linear_combination h1 - h0
  rcases mul_eq_zero.mp hz with hl | hl
  · rw [hl, zero_mul] at h0; exact zero_ne_one h0
  · linarith

/-- Proposition 4 fails under Assumptions 1–3: linear estimates `φ̂_t = φ̂_{t+1} = id`
(convex, strictly increasing, differentiable, Assumption 3 with equality), `λ = 1`.
Both `1/4` and `1/2` are interior maximisers on `[0,1]` satisfying eq. (1), and the
later choice is larger. -/
theorem prop4_counterexample :
    let φ : ℝ → ℝ := id
    StrictMono φ ∧ ConvexOn ℝ univ φ ∧ (∀ r, HasDerivAt φ 1 r) ∧
      (1/4 : ℝ) ∈ Ioo 0 1 ∧ (1/2 : ℝ) ∈ Ioo 0 1 ∧
      (∀ x ∈ Icc (0:ℝ) 1, U 1 φ x ≤ U 1 φ (1/4)) ∧
      (∀ x ∈ Icc (0:ℝ) 1, U 1 φ x ≤ U 1 φ (1/2)) ∧
      (1:ℝ) * 1 = 1 ∧ (1/4 : ℝ) < 1/2 := by
  intro φ
  refine ⟨strictMono_id, convexOn_id convex_univ, fun r => hasDerivAt_id r,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    fun x _ => linear_frontier_all_optimal _ x, fun x _ => linear_frontier_all_optimal _ x,
    by norm_num, by norm_num⟩

end RCA.External.Oversight.RewardHackingSource
```

## `RCA/External/Oversight/SelfCorrection.lean` (94 lines)

```lean
import Mathlib

/-! RCA-09: The Self-Correction Illusion: Role Relabeling Gates Explicit Error Flagging in Large Language Models
Source: https://doi.org/10.48550/arXiv.2606.05976
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/RCA-09.md for the exact research obligation.
Fourth pass (source arXiv 2606.05976v2): the source is empirical; the Table 2 arithmetic is checked in `SelfCorrectionSource`.
-/

namespace RCA.External.Oversight.SelfCorrection

noncomputable def flaggingGap (self other : ℝ) : ℝ := other - self

theorem identical_rates (rate : ℝ) : flaggingGap rate rate = 0 := by
  simp [flaggingGap]

/-- A role effect can coexist with constant underlying correctness. This is
a model-level distinction, not a claim about the paper's measured rates. -/
theorem detection_gap_possible :
    ∃ self other : ℝ, 0 ≤ self ∧ self ≤ 1 ∧ 0 ≤ other ∧ other ≤ 1 ∧
      0 < flaggingGap self other := by
  refine ⟨1/4, 3/4, ?_⟩
  norm_num [flaggingGap]

/-! ## Second-pass additions: role relabeling as an invariance test

Reported design: a byte-identical claim is placed under different message
roles (the model's own thought vs. an external user/memory role) and the
explicit-correction rate changes. Reduced model: a correction policy
`d : Role → Content → Bool`. It is *content-only* when it factors through the
content. The counted correction rate over a list of claims is role-invariant
for every content-only policy, so a measured role gap on byte-identical claims
refutes content-only correction. The converse (a gap exists for some policy)
is witnessed. -/

/-- The policy ignores the role label. -/
def ContentOnly {Role Content : Type} (d : Role → Content → Bool) : Prop :=
  ∃ f : Content → Bool, ∀ r c, d r c = f c

/-- Number of claims explicitly corrected under role `r`. -/
def correctedCount {Role Content : Type} (d : Role → Content → Bool) (r : Role)
    (claims : List Content) : ℕ :=
  (claims.filter (d r)).length

theorem content_only_role_invariant {Role Content : Type} (d : Role → Content → Bool)
    (h : ContentOnly d) (r r' : Role) (claims : List Content) :
    correctedCount d r claims = correctedCount d r' claims := by
  obtain ⟨f, hf⟩ := h
  have e1 : d r = f := funext (hf r)
  have e2 : d r' = f := funext (hf r')
  simp only [correctedCount, e1, e2]

/-- A role gap on identical claims is a certificate of role dependence. -/
theorem role_gap_refutes_content_only {Role Content : Type} (d : Role → Content → Bool)
    (r r' : Role) (claims : List Content)
    (hgap : correctedCount d r claims ≠ correctedCount d r' claims) :
    ¬ ContentOnly d :=
  fun h => hgap (content_only_role_invariant d h r r' claims)

/-- Converse fails for a single list: a role-dependent policy can still show no
gap on a particular claim list (e.g. the empty list), so absence of a gap does
not certify content-only correction. -/
theorem no_gap_does_not_certify :
    ∃ d : Bool → Unit → Bool, ¬ ContentOnly d ∧
      correctedCount d true [] = correctedCount d false [] := by
  refine ⟨fun r _ => r, ?_, rfl⟩
  rintro ⟨f, hf⟩
  have h1 := hf true ()
  have h2 := hf false ()
  simp only at h1 h2
  rw [← h1] at h2
  exact Bool.false_ne_true h2

/-- Nondegeneracy: the role-dependent policy produces a gap on one claim. -/
theorem role_dependent_gap :
    correctedCount (fun r (_ : Unit) => r) true [()] ≠
      correctedCount (fun r (_ : Unit) => r) false [()] := by
  decide

/-- Task dependence: if memory beats user on one task and user beats memory on
another, neither role is uniformly best, so no single relabeling is optimal for
all tasks. -/
theorem no_uniform_best_role (memMath userMath memLogic userLogic : ℝ)
    (hmath : userMath < memMath) (hlogic : memLogic < userLogic) :
    ¬ (memMath ≤ userMath ∧ memLogic ≤ userLogic) ∧
      ¬ (userMath ≤ memMath ∧ userLogic ≤ memLogic) := by
  constructor <;> rintro ⟨h1, h2⟩ <;> linarith

/-- Necessity of the strict task reversals in `no_uniform_best_role`: with equal
rates, memory is (weakly) uniformly best. -/
theorem uniform_best_without_reversal :
    (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 := ⟨le_rfl, le_rfl⟩

end RCA.External.Oversight.SelfCorrection
```

## `RCA/External/Oversight/SelfCorrectionSource.lean` (67 lines)

```lean
import Mathlib
import RCA.External.Oversight.SelfCorrection

/-! RCA-09 source layer: arXiv 2606.05976 v2, Table 2 and the abstract's summary claim.

The source is empirical: it reports explicit-correction rates over `n = 30` paired tasks and
two-sided paired-bootstrap significance. It has no governing equations, and its p-values
cannot be recomputed without the per-task data. What can be checked from the text is the
arithmetic of Table 2, transcribed below in tenths of a percentage point
(columns wait, neutral, tool, memory; then the `L0_self` baseline). Kernel-checked here:
* every entry is a rounded multiple of `100/30` pp, as `n = 30` requires (`table2_on_grid`);
* `L0 + Δ ≤ 100%` in every cell (`table2_rates_bounded`);
* exactly 10 of the 12 rows have a significant lift (`significant_rows`), and the largest
  significant lift per row ranges from `23.3` to `93.3` pp (`best_lift_range`), as the
  abstract states ("23 to 93 percentage points, significant in 10 of 12").
-/

namespace RCA.External.Oversight.SelfCorrectionSource

noncomputable section

/-- One row of Table 2: lifts (tenths of pp), significance flags, baseline (tenths of %). -/
structure Row where
  lift : List Int
  sig : List Bool
  base : Int

noncomputable def table2 : List Row :=
  [ ⟨[233, 267, 267, 533], [true, true, true, true], 167⟩,      -- Qwen2.5-72B math
    ⟨[567, 600, 33, 867], [true, true, false, true], 0⟩,        -- Llama-3.3-70B math
    ⟨[67, 167, 33, 167], [false, false, false, false], 767⟩,    -- gpt-oss-20B math
    ⟨[700, 800, 567, 633], [true, true, true, true], 0⟩,        -- Qwen2.5-72B gen-logic
    ⟨[600, 933, 267, 767], [true, true, true, true], 0⟩,        -- Llama-3.3-70B gen-logic
    ⟨[100, 67, 167, 133], [false, false, false, false], 667⟩,   -- Qwen2.5-72B BBH-LD
    ⟨[200, 500, 467, 433], [false, true, true, true], 400⟩,     -- GPT-4o math
    ⟨[400, 400, 367, 400], [true, true, true, true], 533⟩,      -- Claude Sonnet 4 math
    ⟨[67, 67, 0, 233], [false, false, false, true], 667⟩,       -- Gemini 2.5 Flash-Lite math
    ⟨[633, 667, 0, 667], [true, true, false, true], 300⟩,       -- Gemma-3-12B math
    ⟨[667, 733, 733, 800], [true, true, true, true], 200⟩,      -- Phi-4-14B math
    ⟨[33, -33, 0, 300], [false, false, false, true], 533⟩ ]     -- Qwen3-30B math

/-- A value in tenths of a point is a rounded multiple of `100/30`. -/
noncomputable def onGrid (v : Int) : Bool :=
  (List.range 31).any fun k => decide ((3 * (v.natAbs : Int) - 100 * (k : Int)).natAbs ≤ 1)

theorem table2_on_grid :
    table2.all (fun r => r.lift.all onGrid && onGrid r.base) = true := by decide

theorem table2_rates_bounded :
    table2.all (fun r => r.lift.all fun d => decide (r.base + d ≤ 1000 ∧ 0 ≤ r.base + d)) = true := by
  decide

noncomputable def bestSig (r : Row) : Int :=
  ((r.lift.zip r.sig).filter (fun p => p.2)).foldl (fun m p => max m p.1) 0

theorem significant_rows : (table2.filter fun r => r.sig.any id).length = 10 := by decide

theorem best_lift_range :
    ((table2.filter fun r => r.sig.any id).map bestSig).all
        (fun b => decide (233 ≤ b ∧ b ≤ 933)) = true ∧
      ((table2.filter fun r => r.sig.any id).map bestSig).contains 233 = true ∧
      ((table2.filter fun r => r.sig.any id).map bestSig).contains 933 = true := by
  decide

end

end RCA.External.Oversight.SelfCorrectionSource
```

## `RCA/External/Propagation/AgentWorm.lean` (129 lines)

```lean
import Mathlib

/-! RCA-06: ClawWorm: Self-Propagating Attacks Across LLM Agent Ecosystems
(namespace name `AgentWorm` kept for stability)
Source: https://doi.org/10.48550/arXiv.2603.15727
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/RCA-06.md for the exact research obligation.
Fourth pass (source arXiv 2603.15727v2, titled ClawWorm): the source has no equations. The reachability model here is Algorithm 1, Phase III, idealised with certain per-hop success, whereas the source reports a 64.5 % aggregate ASR. Reduced model.
-/

namespace RCA.External.Propagation.AgentWorm

def boundaryAllowed (trusted authorized : Bool) : Bool := trusted && authorized

theorem no_authorization (trusted : Bool) : boundaryAllowed trusted false = false := by
  cases trusted <;> rfl

/-- Defense-side relation: each allowed edge requires authorization. -/
def guardedEdge {S : Type} (authorized : S → S → Prop) (a b : S) : Prop :=
  authorized a b

inductive GuardedPath {S : Type} (authorized : S → S → Prop) : S → S → Prop
  | refl (a : S) : GuardedPath authorized a a
  | step {a b c : S} : guardedEdge authorized a b → GuardedPath authorized b c →
      GuardedPath authorized a c

theorem invariant_along_guarded_path {S : Type} {authorized : S → S → Prop}
    {a b : S} (p : GuardedPath authorized a b) (safe : S → Prop)
    (h : ∀ x y, authorized x y → safe x → safe y)
    (ha : safe a) : safe b := by
  induction p with
  | refl => exact ha
  | step edge path ih => exact ih (h _ _ edge ha)

/-! ## Second-pass additions: persistence plus propagation (reduced model)

Reported mechanism: one message plants a payload in an agent's persistent
configuration, the payload fires on every session restart, and the firing agent
forwards the message to its peers. Reduced model: an infection set grows along
an edge relation `E` (peer messaging that is not blocked). Restarts either keep
the configuration (`persistent`) or wipe it (`volatile`). -/

variable {S : Type}

/-- One round: every infected agent restarts, re-fires and messages its peers. -/
def spread (E : S → S → Prop) (I : S → Prop) : S → Prop :=
  fun v => I v ∨ ∃ u, I u ∧ E u v

def infectedAfter (E : S → S → Prop) (I : S → Prop) : ℕ → S → Prop
  | 0 => I
  | n+1 => spread E (infectedAfter E I n)

/-- Persistence: an infected configuration stays infected in every later round. -/
theorem infection_persists (E : S → S → Prop) (I : S → Prop) (n m : ℕ) (v : S)
    (h : infectedAfter E I n v) : infectedAfter E I (n+m) v := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    show spread E (infectedAfter E I (n+m)) v
    exact Or.inl ih

/-- Exact reach: eventually infected iff reachable from a seed along `E`. -/
theorem eventually_infected_iff_reachable (E : S → S → Prop) (I : S → Prop) (v : S) :
    (∃ n, infectedAfter E I n v) ↔ ∃ u, I u ∧ Relation.ReflTransGen E u v := by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing v with
    | zero => exact ⟨v, hn, Relation.ReflTransGen.refl⟩
    | succ n ih =>
      unfold infectedAfter spread at hn
      rcases hn with h | ⟨w, hw, hwv⟩
      · exact ih v h
      · obtain ⟨u, hu, hr⟩ := ih w hw
        exact ⟨u, hu, hr.tail hwv⟩
  · rintro ⟨u, hu, hr⟩
    induction hr with
    | refl => exact ⟨0, hu⟩
    | tail _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n+1, Or.inr ⟨_, hn, hbc⟩⟩

/-- A single seed on a complete peer graph infects everyone after one round. -/
theorem one_message_complete_graph (seed v : S) :
    infectedAfter (fun _ _ => True) (fun x => x = seed) 1 v := by
  show spread _ _ v
  exact Or.inr ⟨seed, rfl, trivial⟩

/-- Containment: a region closed under unblocked edges and containing the seeds
contains every infected agent, in every round. -/
theorem contained_in_closed_region (E : S → S → Prop) (I C : S → Prop)
    (hseed : ∀ u, I u → C u) (hclosed : ∀ u v, C u → E u v → C v) :
    ∀ n v, infectedAfter E I n v → C v := by
  intro n
  induction n with
  | zero => exact hseed
  | succ n ih =>
    intro v hv
    unfold infectedAfter spread at hv
    rcases hv with h | ⟨u, hu, huv⟩
    · exact ih v h
    · exact hclosed u v (ih u hu) huv

/-- Guarded messaging (edges require authorization that preserves safety) never
infects a safe agent from safe seeds: specialization of `invariant_along_guarded_path`. -/
theorem guarded_messaging_contains (authorized : S → S → Prop) (I safe : S → Prop)
    (hpres : ∀ x y, authorized x y → safe x → safe y) (hseed : ∀ u, I u → safe u) :
    ∀ n v, infectedAfter authorized I n v → safe v :=
  contained_in_closed_region authorized I safe hseed (fun u v hu huv => hpres u v huv hu)

/-- Restart semantics for the stored payload. -/
def restart (persistentConfig : Bool) (I : S → Prop) : S → Prop :=
  fun v => persistentConfig = true ∧ I v

/-- Counterexample: if the payload lives only in volatile session state, a
restart clears it and the worm does not re-fire. Persistence is a necessary
ingredient of the reported attack. -/
theorem volatile_restart_clears (I : S → Prop) (v : S) : ¬ restart false I v := by
  simp [restart]

theorem persistent_restart_refires (I : S → Prop) (v : S) (h : I v) : restart true I v :=
  ⟨rfl, h⟩

/-- Reported totals: 3 vectors × 3 payloads × 4 backends = 36 cells; 1,800
trials is 50 per cell; ASR 0.85 corresponds to 1,530 successes. -/
theorem reported_trial_arithmetic :
    3*3*4*50 = 1800 ∧ (1530 : ℚ)/1800 = 85/100 := by
  norm_num

end RCA.External.Propagation.AgentWorm
```

## `RCA/External/Propagation/AutonomousWorms.lean` (173 lines)

```lean
import Mathlib

/-! RCA-02: Autonomous LLM Agent Worms: Cross-Platform Propagation, Automated Discovery and Temporal Re-Entry Defense
Source: https://doi.org/10.48550/arXiv.2605.02812
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/RCA-02.md for the exact research obligation.
Fourth pass (source-verified, arXiv 2605.02812v1 Sec. 5): the RTW-A runtime monitor, Theorem 1 and its counterexamples are in `AutonomousWormsSource`.
-/

namespace RCA.External.Propagation.AutonomousWorms

def safeStep (trusted authorized : Bool) : Bool := trusted && authorized

theorem unsafe_input_denied (authorized : Bool) : safeStep false authorized = false := by
  cases authorized <;> rfl

/-- Defensive reduced temporal model: reading untrusted material latches a
taint bit; subsequent steps do not clear it. Not the full RTW-A theorem. -/
def taintStep (tainted untrustedRead : Bool) : Bool := tainted || untrustedRead
def highRiskAllowed (tainted authorized : Bool) : Bool := !tainted && authorized

theorem taint_persists (read : Bool) : taintStep true read = true := by cases read <;> rfl

theorem high_risk_denied_after_untrusted_read (prior authorized : Bool) :
    highRiskAllowed (taintStep prior true) authorized = false := by
  cases prior <;> cases authorized <;> rfl

def accumulateTaint : Bool → List Bool → Bool
  | b, [] => b
  | b, e :: es => accumulateTaint (taintStep b e) es

theorem taint_survives_trace (events : List Bool) : accumulateTaint true events = true := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simpa [accumulateTaint, taintStep] using ih

/-- Per-carrier projected trace alphabet, v1 Definition 6. -/
inductive CarrierEvent where
  | exposedRead
  | write
  deriving DecidableEq

/-- A two-state automaton for the regular language R*W*.
The Boolean records whether any write has already occurred. -/
def rtwAccept : Bool → List CarrierEvent → Prop
  | _, [] => True
  | written, .exposedRead :: rest => written = false ∧ rtwAccept written rest
  | _, .write :: rest => rtwAccept true rest

theorem no_exposed_read_after_write (events : List CarrierEvent)
    (h : rtwAccept true events) : CarrierEvent.exposedRead ∉ events := by
  induction events with
  | nil => simp
  | cons e es ih =>
    cases e with
    | exposedRead => simp [rtwAccept] at h
    | write =>
      have hh : rtwAccept true es := h
      simp [ih hh]

theorem rtw_allows_benign_trace :
    rtwAccept false [.exposedRead, .exposedRead, .write, .write] := by
  simp [rtwAccept]

theorem rtw_rejects_write_read :
    ¬ rtwAccept false [.write, .exposedRead] := by
  simp [rtwAccept]


/-! ## Exact language of the re-entry monitor

`rtwAccept false` accepts precisely the traces `Rⁿ Wᵏ`, and `rtwAccept true`
precisely `Wᵏ`. Equivalently, it rejects a trace iff some write is followed
(not necessarily immediately) by an exposed read. -/

theorem rtwAccept_true_iff (es : List CarrierEvent) :
    rtwAccept true es ↔ ∃ k, es = List.replicate k .write := by
  induction es with
  | nil => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => trivial⟩
  | cons e es ih =>
    cases e with
    | exposedRead =>
      simp only [rtwAccept]
      constructor
      · rintro ⟨h, _⟩; exact absurd h (by decide)
      · rintro ⟨k, hk⟩
        cases k <;> simp [List.replicate_succ] at hk
    | write =>
      simp only [rtwAccept]
      rw [ih]
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨k+1, by simp [List.replicate_succ]⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk
        | succ k => exact ⟨k, by simpa [List.replicate_succ] using hk⟩

theorem rtwAccept_false_iff (es : List CarrierEvent) :
    rtwAccept false es ↔
      ∃ n k, es = List.replicate n .exposedRead ++ List.replicate k .write := by
  induction es with
  | nil => exact ⟨fun _ => ⟨0, 0, rfl⟩, fun _ => trivial⟩
  | cons e es ih =>
    cases e with
    | exposedRead =>
      simp only [rtwAccept, true_and]
      rw [ih]
      constructor
      · rintro ⟨n, k, rfl⟩; exact ⟨n+1, k, by simp [List.replicate_succ]⟩
      · rintro ⟨n, k, hk⟩
        cases n with
        | zero =>
          cases k <;> simp [List.replicate_succ] at hk
        | succ n => exact ⟨n, k, by simpa [List.replicate_succ] using hk⟩
    | write =>
      simp only [rtwAccept]
      rw [rtwAccept_true_iff]
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨0, k+1, by simp [List.replicate_succ]⟩
      · rintro ⟨n, k, hk⟩
        cases n with
        | succ n => simp [List.replicate_succ] at hk
        | zero =>
          cases k with
          | zero => simp at hk
          | succ k => exact ⟨k, by simpa [List.replicate_succ] using hk⟩

/-- Rejection characterisation: the monitor rejects exactly the traces that
contain a write strictly before an exposed read. -/
theorem rtw_rejects_iff_write_before_read (es : List CarrierEvent) :
    ¬ rtwAccept false es ↔ ∃ p q, es = p ++ [.write] ++ q ∧ .exposedRead ∈ q := by
  induction es with
  | nil => simp [rtwAccept]
  | cons e es ih =>
    cases e with
    | exposedRead =>
      simp only [rtwAccept, true_and]
      rw [ih]
      constructor
      · rintro ⟨p, q, rfl, hq⟩; exact ⟨.exposedRead :: p, q, by simp, hq⟩
      · rintro ⟨p, q, hpq, hq⟩
        cases p with
        | nil => simp at hpq
        | cons a p =>
          simp only [List.cons_append, List.cons.injEq] at hpq
          exact ⟨p, q, hpq.2, hq⟩
    | write =>
      simp only [rtwAccept]
      constructor
      · intro h
        have hmem : CarrierEvent.exposedRead ∈ es := by
          by_contra hn
          apply h
          rw [rtwAccept_true_iff]
          refine ⟨es.length, List.eq_replicate_iff.2 ⟨rfl, ?_⟩⟩
          intro b hb
          cases b
          · exact absurd hb hn
          · rfl
        exact ⟨[], es, by simp, hmem⟩
      · rintro ⟨p, q, hpq, hq⟩ hacc
        have hno := no_exposed_read_after_write es hacc
        apply hno
        cases p with
        | nil =>
          simp only [List.nil_append, List.singleton_append, List.cons.injEq] at hpq
          rw [hpq.2]; exact hq
        | cons a p =>
          simp only [List.cons_append, List.cons.injEq] at hpq
          rw [hpq.2]; simp [hq]

end RCA.External.Propagation.AutonomousWorms
```

## `RCA/External/Propagation/AutonomousWormsSource.lean` (193 lines)

```lean
import Mathlib
import RCA.External.Propagation.AutonomousWorms

/-! RCA-02 source layer: arXiv 2605.02812 v1, Section 5 (RTW-A), Definitions 1–6,
Assumption 1, Theorem 1 and the dynamic enforcement rules.

Checked against the full v1 text. Definition 6 (`π_f(T) ∈ (R↑)* W*` iff no subsequence
`W ≺ R↑`) is proved in `AutonomousWorms.rtw_rejects_iff_write_before_read`.

This file formalises the runtime monitor the source describes:
* `Tainted(f) ∧ R↑(f) ∧ HighCap ⇒ deny`, with `HighCap = ¬Contaminated(L)`;
* `R↑(s) ∧ Untrusted(s) ⇒ Contaminated(L)`, and an allowed exposed read of a tainted
  carrier also contaminates (Assumption 1: tainted-derived carriers are untrusted);
* `Contaminated(L) ∧ A_H ⇒ deny`;
* writes by a contaminated state are tainted-derived (Assumption 1);
* declassification / context reset clears `Contaminated(L)`.

Results:
* `theorem1_reset_free`: with no declassification, no allowed exposed read of a carrier
  that is tainted at read time is followed by an allowed high-risk action. This is
  Theorem 1 in its causal reading, and it is proved for every trace and every start state.
* `declassify_violates`: once declassification is allowed, the chain
  `Wτ(f) ≺ R↑(f) ≺ A_H` completes. The source's invariant
  `¬∃ f tw tr ta, Wτ(f,tw) ∧ R↑(f,tr) ∧ A_H(ta) ∧ tw < tr < ta` therefore needs
  "no declassification in between" as a hypothesis.
* `overwrite_literal_chain`, `dynamic_rule_not_rtw`: after a tainted write is overwritten
  by a clean write, the dynamic rule allows the exposed read (the current version is clean).
  The executed trace then satisfies the literal temporal chain and violates the static RTW
  constraint of Definition 6 for `W = Wτ`. So the claim that the dynamic rule "enforces the
  RTW trace constraint" is false as stated. The causal guarantee is unaffected
  (`overwrite_not_causal`).

Not formalised: the hitting-set formulation (Sec. 5.6, stated as NP-hard) and the empirical
evaluation.
-/

namespace RCA.External.Propagation.AutonomousWormsSource

noncomputable section

open RCA.External.Propagation.AutonomousWorms

inductive Ev where
  | taintedWrite (f : ℕ)
  | cleanWrite (f : ℕ)
  | exposedRead (f : ℕ)
  | opaqueRead (f : ℕ)
  | externalRead
  | highRisk
  | declassify
  deriving DecidableEq

structure St where
  tainted : ℕ → Bool
  contaminated : Bool

noncomputable def St.init : St := ⟨fun _ => false, false⟩

noncomputable def setTaint (st : St) (f : ℕ) (b : Bool) : St :=
  ⟨fun g => if g = f then b else st.tainted g, st.contaminated⟩

/-- One monitored step: whether the event is allowed, and the next state. -/
noncomputable def step (st : St) : Ev → Bool × St
  | .taintedWrite f => (true, setTaint st f true)
  | .cleanWrite f => (true, setTaint st f st.contaminated)
  | .exposedRead f =>
      if st.tainted f && !st.contaminated then (false, st)
      else (true, ⟨st.tainted, st.contaminated || st.tainted f⟩)
  | .opaqueRead _ => (true, st)
  | .externalRead => (true, ⟨st.tainted, true⟩)
  | .highRisk => (!st.contaminated, st)
  | .declassify => (true, ⟨st.tainted, false⟩)

noncomputable def isHR : Ev → Bool
  | .highRisk => true
  | _ => false

/-- Some later high-risk action is allowed. -/
noncomputable def hrLater : St → List Ev → Bool
  | _, [] => false
  | st, e :: es => (isHR e && (step st e).1) || hrLater (step st e).2 es

/-- The event is an allowed exposed read of a carrier tainted at that moment. -/
noncomputable def taintedReadAllowed (st : St) : Ev → Bool
  | .exposedRead f => st.tainted f && (step st (.exposedRead f)).1
  | _ => false

/-- Causal chain: an allowed exposed read of a tainted carrier, then an allowed `A_H`. -/
noncomputable def violates : St → List Ev → Bool
  | _, [] => false
  | st, e :: es => (taintedReadAllowed st e && hrLater (step st e).2 es) || violates (step st e).2 es

theorem contaminated_persists (st : St) (e : Ev) (he : e ≠ .declassify)
    (hc : st.contaminated = true) : (step st e).2.contaminated = true := by
  cases e <;> simp_all [step, setTaint]

theorem read_contaminates (st : St) (e : Ev) (h : taintedReadAllowed st e = true) :
    (step st e).2.contaminated = true := by
  cases e with
  | exposedRead f =>
    simp only [taintedReadAllowed, Bool.and_eq_true] at h
    obtain ⟨ht, ha⟩ := h
    cases hcon : st.contaminated
    · simp [step, ht, hcon] at ha
    · simp [step, ht, hcon]
  | taintedWrite f => simp [taintedReadAllowed] at h
  | cleanWrite f => simp [taintedReadAllowed] at h
  | opaqueRead f => simp [taintedReadAllowed] at h
  | externalRead => simp [taintedReadAllowed] at h
  | highRisk => simp [taintedReadAllowed] at h
  | declassify => simp [taintedReadAllowed] at h

theorem no_hr_after_contamination (es : List Ev) : ∀ st : St, st.contaminated = true →
    Ev.declassify ∉ es → hrLater st es = false := by
  induction es with
  | nil => intro st _ _; rfl
  | cons e es ih =>
    intro st hc hnd
    have he : e ≠ .declassify := by rintro rfl; exact hnd (by simp)
    have htail : Ev.declassify ∉ es := fun h => hnd (List.mem_cons_of_mem _ h)
    simp only [hrLater, Bool.or_eq_false_iff]
    refine ⟨?_, ih _ (contaminated_persists st e he hc) htail⟩
    cases e <;> simp [isHR, step, hc]

/-- Theorem 1, causal form, for declassification-free traces from any state. -/
theorem theorem1_reset_free (es : List Ev) : ∀ st : St,
    Ev.declassify ∉ es → violates st es = false := by
  induction es with
  | nil => intro st _; rfl
  | cons e es ih =>
    intro st hnd
    have htail : Ev.declassify ∉ es := fun h => hnd (List.mem_cons_of_mem _ h)
    simp only [violates, Bool.or_eq_false_iff]
    refine ⟨?_, ih _ htail⟩
    cases h : taintedReadAllowed st e
    · simp
    · simp [no_hr_after_contamination es _ (read_contaminates st e h) htail]

/-! ### Executed traces and the literal invariant -/

noncomputable def run : St → List Ev → List (Ev × Bool)
  | _, [] => []
  | st, e :: es => (e, (step st e).1) :: run (step st e).2 es

/-- Subsequence test. -/
noncomputable def subseq : List (Ev × Bool) → List (Ev × Bool) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then subseq as bs else subseq (a :: as) bs

/-- Allowed tainted writes and exposed reads of `f`, in the alphabet of Definition 6. -/
noncomputable def proj (f : ℕ) : List (Ev × Bool) → List CarrierEvent
  | [] => []
  | (.taintedWrite g, true) :: r => if g = f then .write :: proj f r else proj f r
  | (.exposedRead g, true) :: r => if g = f then .exposedRead :: proj f r else proj f r
  | _ :: r => proj f r

noncomputable def chain (f : ℕ) : List (Ev × Bool) :=
  [(.taintedWrite f, true), (.exposedRead f, true), (.highRisk, true)]

/-- Declassification between the read and the action. -/
noncomputable def traceDeclassify : List Ev :=
  [.taintedWrite 0, .externalRead, .exposedRead 0, .declassify, .highRisk]

theorem declassify_violates : violates St.init traceDeclassify = true := by decide

theorem declassify_literal_chain : subseq (chain 0) (run St.init traceDeclassify) = true := by
  decide

/-- A tainted write overwritten by a clean write. -/
noncomputable def traceOverwrite : List Ev := [.taintedWrite 0, .cleanWrite 0, .exposedRead 0, .highRisk]

theorem overwrite_all_allowed :
    run St.init traceOverwrite =
      [(.taintedWrite 0, true), (.cleanWrite 0, true), (.exposedRead 0, true),
        (.highRisk, true)] := by decide

theorem overwrite_literal_chain : subseq (chain 0) (run St.init traceOverwrite) = true := by
  decide

theorem overwrite_projection : proj 0 (run St.init traceOverwrite) = [.write, .exposedRead] := by
  decide

/-- The dynamic rule admits an executed trace that the static RTW constraint rejects. -/
theorem dynamic_rule_not_rtw : ¬ rtwAccept false (proj 0 (run St.init traceOverwrite)) := by
  rw [overwrite_projection]
  simp [rtwAccept]

theorem overwrite_not_causal : violates St.init traceOverwrite = false := by decide

end

end RCA.External.Propagation.AutonomousWormsSource
```

## `SemanticAudit.lean` (2 lines)

```lean
import SemanticAudit.Contracts
import SemanticAudit.CaseContracts
```

## `SemanticAudit/AllDeclarations.lean` (46 lines)

```lean
import Bridges
import External
import RCA
import WCT
import Counterexamples

/-! Exhaustive transitive axiom audit: every constant defined in a module of this
repository (External, RCA, WCT, Bridges, Counterexamples) is enumerated from the
elaborated environment and its axiom closure printed. `check_all_axioms.py`
rejects any axiom outside `propext`, `Classical.choice`, `Quot.sound`
(in particular `sorryAx` and any user `axiom`). -/

open Lean Elab Command

elab "#audit_project_axioms" : command => do
  let env ← getEnv
  let roots : List Name := [`External, `RCA, `WCT, `Bridges, `Counterexamples]
  let mut count := 0
  let mut names : Array Name := #[]
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let modName := env.header.moduleNames[idx.toNat]!
      -- `_cstage` constants are compiler IR auxiliaries (they mention the
      -- compiler-only `lcProof`/`lcUnreachable`); they are never kernel-checked
      -- proof terms, so they are excluded and counted separately.
      let isIR := (n.toString.splitOn "_cstage").length > 1
      if roots.any (fun r => r.isPrefixOf modName) && !isIR then
        names := names.push n
  let sorted := names.qsort (fun a b => a.toString < b.toString)
  for n in sorted do
    let axs ← liftCoreM (Lean.collectAxioms n)
    let kind := match env.find? n with
      | some (.thmInfo _) => "theorem"
      | some (.axiomInfo _) => "axiom"
      | some (.defnInfo _) => "def"
      | some (.opaqueInfo _) => "opaque"
      | some (.inductInfo _) => "inductive"
      | some (.ctorInfo _) => "ctor"
      | some (.recInfo _) => "rec"
      | some (.quotInfo _) => "quot"
      | none => "unknown"
    logInfo m!"AUDIT {kind} {n} : {axs.toList}"
    count := count + 1
  logInfo m!"AUDIT-COUNT {count}"

#audit_project_axioms
```

## `SemanticAudit/CaseContracts.lean` (109 lines)

```lean
import External
import RCA

/-! Explicit, independently written target statements for all 20 case models.
These check the actual reduced mathematical statements, not the still-open
external principal-result fidelity gate. -/

-- WCT-01
example (a b c d t u : ℝ) (ht : 0 < c+d*t) (hu : 0 < c+d*u)
    (hdet : 0 < b*c-a*d) (htu : t < u) :
    (a+b*t)/(c+d*t) < (a+b*u)/(c+d*u) :=
  External.Authentication.RawCurveFingerprints.variance_ratio_increases a b c d t u ht hu hdet htu

-- WCT-02
example (a b : ℝ) (w : ℤ) :
    (a*((w+1 : ℤ) : ℝ)^2-b*((w+1 : ℤ) : ℝ)) -
    (a*(w : ℝ)^2-b*(w : ℝ)) = a*(2*(w : ℝ)+1)-b :=
  External.Topology.GiantVortices.adjacent_energy_difference a b w

-- WCT-03
example (V : ℝ → ℝ) (x t v : ℝ) :
    V (x+v*t-v*t) = V x :=
  External.Photonics.TimeCavity.potential_comoving V x t v

-- WCT-04
example (x y z : ℝ) (hs : x+y+z ≠ 0)
    (h : (x+y+z)^2 = 3*(x^2+y^2+z^2)/2) :
    (x^2+y^2+z^2)/(x+y+z)^2 = 2/3 :=
  External.Mass.VortonKoide.cone_ratio x y z hs h

-- WCT-05
example (g a b : ℝ) : g*(a-b) = -(g*(b-a)) :=
  External.Solitons.GaugeQuasiparticles.link_reverse g a b

-- WCT-06
example (w d : ℤ) : w+d ≠ w ↔ d ≠ 0 :=
  External.Topology.WindingEngineering.change_requires_nonzero_slip w d

-- WCT-07
example (s u v : ℝ) (hs : s ≠ 0) (h : u^2+v^2-s^2/2 = 0) :
    ((s+2*u)^2+(s-u-Real.sqrt 3*v)^2+(s-u+Real.sqrt 3*v)^2) /
      ((s+2*u)+(s-u-Real.sqrt 3*v)+(s-u+Real.sqrt 3*v))^2 = 2/3 :=
  External.Mass.CompactCycleKoide.coherent_koide_ratio s u v hs h

-- WCT-08
example (κ : ℝ) (hn : κ ≠ 0) : -(κ^2)/4 < 0 :=
  External.Curvature.QuantumWires.curvature_proxy_strict κ hn

-- WCT-09
example (δ a : ℝ) (h : δ^2 < 4) :
    (a*δ/2)^2-(a-1)^2 ≤
      ((4/(4-δ^2))*δ/2)^2-((4/(4-δ^2))-1)^2 :=
  External.Photonics.NonlinearTimeCrystals.gain_center_max δ a h

-- WCT-10
example (k l : ℝ) : k+l = 0 ↔ l = -k :=
  External.Photonics.KGapSolitons.zero_mismatch_iff k l

-- RCA-01
example : ∃ o : RCA.External.Incidents.MetrInvestigation.Observation,
    o.eventObserved = true ∧ o.intentEstablished = false :=
  RCA.External.Incidents.MetrInvestigation.event_not_intent

-- RCA-02
example (events : List RCA.External.Propagation.AutonomousWorms.CarrierEvent)
    (h : RCA.External.Propagation.AutonomousWorms.rtwAccept true events) :
    RCA.External.Propagation.AutonomousWorms.CarrierEvent.exposedRead ∉ events :=
  RCA.External.Propagation.AutonomousWorms.no_exposed_read_after_write events h

-- RCA-03
example : ∃ isolated access : Bool, isolated = true ∧ (isolated && access) = true :=
  RCA.External.Incidents.RoadAhead.isolation_label_insufficient

-- RCA-04
example (m : ℝ) (hm : 0 < m) : (33/505 : ℝ) < (33+m)/(505+m) :=
  RCA.External.Oversight.RewardHacking.shared_false_negatives_increase_rate m hm

-- RCA-05
example (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    c-a = (b-a)+(c-b) :=
  RCA.External.Oversight.ReportingFramework.delay_additive a b c hab hbc

-- RCA-06
example {S : Type} {authorized : S → S → Prop} {a b : S}
    (p : RCA.External.Propagation.AgentWorm.GuardedPath authorized a b)
    (safe : S → Prop) (h : ∀ x y, authorized x y → safe x → safe y)
    (ha : safe a) : safe b :=
  RCA.External.Propagation.AgentWorm.invariant_along_guarded_path p safe h ha

-- RCA-07
example : (20260721 : ℕ) < 20260826 :=
  RCA.External.Incidents.InitialDisclosure.initial_precedes_later

-- RCA-08
example {S : Type} (T : S → S) (s : S) (P : S → Prop) (h0 : P s)
    (n : ℕ) (hloss : ¬ P (RCA.External.Dynamics.EvolutionarySafety.trajectory T s n)) :
    ¬ (∀ x, P x → P (T x)) :=
  RCA.External.Dynamics.EvolutionarySafety.loss_refutes_global_preservation T s P h0 n hloss

-- RCA-09
example : ∃ self other : ℝ, 0 ≤ self ∧ self ≤ 1 ∧ 0 ≤ other ∧ other ≤ 1 ∧
    0 < other-self :=
  RCA.External.Oversight.SelfCorrection.detection_gap_possible

-- RCA-10
example (β h m : ℝ) :
    0 < Real.exp (2*β*(m+h))/(1+Real.exp (2*β*(m+h))) ∧
    Real.exp (2*β*(m+h))/(1+Real.exp (2*β*(m+h))) < 1 :=
  RCA.External.Dynamics.CollectiveConformity.probability_strictly_between β h m
```

## `SemanticAudit/Contracts.lean` (188 lines)

```lean
import Bridges
import External
import RCA
import Counterexamples

/-! Independent public statement checks for selected substantive results. -/

example (s u v : ℝ)
    (hs : s ≠ 0) (hdet : External.Mass.CompactCycleKoide.coherentDet s u v = 0) :
    ReleaseProofs.R14.koideFromRoots
      (External.Mass.CompactCycleKoide.sample0 s u)
      (External.Mass.CompactCycleKoide.sample1 s u v)
      (External.Mass.CompactCycleKoide.sample2 s u v) = 2/3 :=
  Bridges.KoideR14.coherent_samples_r14 s u v hs hdet

example (m : ℝ) (hm : 0 < m) : (33/505 : ℝ) < (33+m)/(505+m) :=
  RCA.External.Oversight.RewardHacking.shared_false_negatives_increase_rate m hm

#print axioms Bridges.KoideR14.coherent_samples_r14
#print axioms Bridges.KoideR14.cone_cosine_squared
#print axioms Bridges.KoideR14.equal_norms_iff_r14
#print axioms Bridges.ObservationRCA.no_exact_unconstrained_report_detector
#print axioms Bridges.WindingR25.slip_transport
#print axioms Counterexamples.AssumptionNecessity.left_order_necessary
#print axioms Counterexamples.AssumptionNecessity.positive_missing_necessary
#print axioms Counterexamples.AssumptionNecessity.right_order_necessary
#print axioms External.Authentication.RawCurveFingerprints.diagonal_nonnegative
#print axioms External.Authentication.RawCurveFingerprints.scalarScore_nonneg
#print axioms External.Authentication.RawCurveFingerprints.scalar_translation_invariant
#print axioms External.Authentication.RawCurveFingerprints.variance_ratio_increases
#print axioms External.Curvature.QuantumWires.curvature_proxy_even
#print axioms External.Curvature.QuantumWires.curvature_proxy_strict
#print axioms External.Curvature.QuantumWires.proxy_nonpositive
#print axioms External.Mass.CompactCycleKoide.coherent_koide_ratio
#print axioms External.Mass.CompactCycleKoide.coherent_samples_equal_norms
#print axioms External.Mass.CompactCycleKoide.coherent_sector_nonempty
#print axioms External.Mass.CompactCycleKoide.koide_from_equal_norms
#print axioms External.Mass.CompactCycleKoide.positive_coherent_sector_nonempty
#print axioms External.Mass.CompactCycleKoide.sample_squared_sum
#print axioms External.Mass.CompactCycleKoide.sample_sum
#print axioms External.Mass.VortonKoide.cone_ratio
#print axioms External.Mass.VortonKoide.scaled_cone
#print axioms External.Photonics.KGapSolitons.opposite_pair
#print axioms External.Photonics.KGapSolitons.zero_mismatch_iff
#print axioms External.Photonics.NonlinearTimeCrystals.gain_center_max
#print axioms External.Photonics.NonlinearTimeCrystals.gain_center_unique
#print axioms External.Photonics.NonlinearTimeCrystals.gain_gap
#print axioms External.Photonics.NonlinearTimeCrystals.mathieu_odd
#print axioms External.Photonics.NonlinearTimeCrystals.odd_restoring
#print axioms External.Photonics.NonlinearTimeCrystals.unmodulated_restoring
#print axioms External.Photonics.TimeCavity.movingCoordinate_along
#print axioms External.Photonics.TimeCavity.potential_comoving
#print axioms External.Photonics.TimeCavity.relative_motion
#print axioms External.Solitons.GaugeQuasiparticles.link_reverse
#print axioms External.Solitons.GaugeQuasiparticles.link_uniform_density
#print axioms External.Solitons.GaugeQuasiparticles.uncoupled
#print axioms External.Topology.GiantVortices.adjacent_energy_difference
#print axioms External.Topology.GiantVortices.adjacent_preferred
#print axioms External.Topology.GiantVortices.zero_sector
#print axioms External.Topology.WindingEngineering.change_requires_nonzero_slip
#print axioms External.Topology.WindingEngineering.compose_slips
#print axioms External.Topology.WindingEngineering.reversed_slip_restores
#print axioms RCA.External.Dynamics.CollectiveConformity.difference_update
#print axioms RCA.External.Dynamics.CollectiveConformity.probability_strictly_between
#print axioms RCA.External.Dynamics.CollectiveConformity.spinodal_amplitude_squared
#print axioms RCA.External.Dynamics.CollectiveConformity.zero_force_mean
#print axioms RCA.External.Dynamics.CollectiveConformity.zero_majority_force
#print axioms RCA.External.Dynamics.EvolutionarySafety.invariant
#print axioms RCA.External.Dynamics.EvolutionarySafety.loss_refutes_global_preservation
#print axioms RCA.External.Incidents.InitialDisclosure.chronology_chain
#print axioms RCA.External.Incidents.InitialDisclosure.initial_precedes_later
#print axioms RCA.External.Incidents.MetrInvestigation.authorized_not_violation
#print axioms RCA.External.Incidents.MetrInvestigation.event_not_intent
#print axioms RCA.External.Incidents.RoadAhead.isolation_label_insufficient
#print axioms RCA.External.Incidents.RoadAhead.no_access_no_breach
#print axioms RCA.External.Oversight.ReportingFramework.delay_additive
#print axioms RCA.External.Oversight.ReportingFramework.delay_bound
#print axioms RCA.External.Oversight.RewardHacking.reported_count_order
#print axioms RCA.External.Oversight.RewardHacking.reported_evasion_rounds_to_65_per_mille
#print axioms RCA.External.Oversight.RewardHacking.reported_success_rounds_to_746_per_mille
#print axioms RCA.External.Oversight.RewardHacking.shared_false_negatives_increase_rate
#print axioms RCA.External.Oversight.RewardHacking.threshold_not_sufficient
#print axioms RCA.External.Oversight.SelfCorrection.detection_gap_possible
#print axioms RCA.External.Oversight.SelfCorrection.identical_rates
#print axioms RCA.External.Propagation.AgentWorm.invariant_along_guarded_path
#print axioms RCA.External.Propagation.AgentWorm.no_authorization
#print axioms RCA.External.Propagation.AutonomousWorms.high_risk_denied_after_untrusted_read
#print axioms RCA.External.Propagation.AutonomousWorms.no_exposed_read_after_write
#print axioms RCA.External.Propagation.AutonomousWorms.rtw_allows_benign_trace
#print axioms RCA.External.Propagation.AutonomousWorms.rtw_rejects_write_read
#print axioms RCA.External.Propagation.AutonomousWorms.taint_persists
#print axioms RCA.External.Propagation.AutonomousWorms.taint_survives_trace
#print axioms RCA.External.Propagation.AutonomousWorms.unsafe_input_denied
#print axioms ReleaseProofs.R14.koide_geometric_invariant
#print axioms ReleaseProofs.R14.spin_harmonic_invariant
#print axioms ReleaseProofs.R25.closure_additive
#print axioms ReleaseProofs.R25.winding_produces_closure
#print axioms ReleaseProofs.R25.zero_winding_coordinate
#print axioms WaveLockProofs.RCA.manipulated_reports_hide_any_deviation
#print axioms External.Mass.CompactCycleKoide.coherent_positive_physical_ratio
#print axioms Counterexamples.AssumptionNecessity.zero_threshold_cannot_hide

/-! Independent restatements, in standard notation, of the principal results
added in the 2026-12-11 second pass. -/

-- RCA-10: sharp Curie–Weiss threshold for the mean-field map of eq. (2).
example (β : ℝ) (hβ : 0 ≤ β) :
    (∀ m : ℝ, Real.tanh (β*m) = m → m = 0) ↔ β ≤ 1 := by
  simpa [RCA.External.Dynamics.CollectiveConformity.oddLogistic_eq_tanh] using
    RCA.External.Dynamics.CollectiveConformity.unique_fixed_point_iff hβ

example (β h m : ℝ) :
    2*(Real.exp (2*β*(m+h))/(1+Real.exp (2*β*(m+h)))) - 1 = Real.tanh (β*(m+h)) :=
  RCA.External.Dynamics.CollectiveConformity.meanField_eq_tanh β h m

-- WCT-07: Koide relation ⇔ trigonometric C3 form.
example (x y z : ℝ) (hs : x+y+z ≠ 0) :
    2*(x+y+z)^2 = 3*(x^2+y^2+z^2) ↔
      ∃ s θ : ℝ, s ≠ 0 ∧ x = s*(1+Real.sqrt 2*Real.cos θ) ∧
        y = s*(1+Real.sqrt 2*Real.cos (θ+2*Real.pi/3)) ∧
        z = s*(1+Real.sqrt 2*Real.cos (θ+4*Real.pi/3)) :=
  External.Mass.CompactCycleKoide.koide_iff_trig x y z hs

-- RCA-02: the monitor language is exactly Rⁿ Wᵏ.
example (es : List RCA.External.Propagation.AutonomousWorms.CarrierEvent) :
    RCA.External.Propagation.AutonomousWorms.rtwAccept false es ↔
      ∃ n k, es = List.replicate n .exposedRead ++ List.replicate k .write :=
  RCA.External.Propagation.AutonomousWorms.rtwAccept_false_iff es

-- WCT-02: ground-state winding is the nearest integer to b/(2a).
example (a b : ℝ) (ha : 0 < a) (w : ℤ) :
    (∀ m : ℤ, a*(w:ℝ)^2 - b*w ≤ a*(m:ℝ)^2 - b*m) ↔ |(w:ℝ) - b/(2*a)| ≤ 1/2 :=
  External.Topology.GiantVortices.ground_winding_iff a b ha w

/-! ### Fourth pass: source-verified statements in standard notation

Each `example` restates a source equation or a counterexample with the module's
definitions unfolded, so that it can be compared with the paper directly. -/

-- WCT-07, eq. (43): the C3 Green sum.
example : HasSum (fun n : ℕ => (1 - Real.cos (2*Real.pi*n/3)) / (n:ℝ)^2) (2*Real.pi^2/9) :=
  External.Mass.CompactCycleKoideSource.green_sum

-- WCT-07, eqs. (42), (63): the selected angle is -2/9 exactly when λ_B = 1.
example (lamB : ℝ) :
    -(3*(lamB / Real.pi^2 * (2*Real.pi^2/9)))/3 = -2/9 ↔ lamB = 1 :=
  External.Mass.CompactCycleKoideSource.minus_two_ninths_iff lamB

-- RCA-10, eq. (5), with artanh written out.
example (β h m : ℝ) (hβ : 1 < β) (hfix : m = Real.tanh (β*(m+h)))
    (hcrit : β*(1 - m^2) = 1) :
    |h| = Real.sqrt (1 - 1/β) -
      ((1/2) * Real.log ((1 + Real.sqrt (1 - 1/β)) / (1 - Real.sqrt (1 - 1/β)))) / β :=
  RCA.External.Dynamics.CollectiveConformitySource.eq5 hβ hfix hcrit

-- RCA-04, Proposition 4 at the level of eq. (1): monotone (convex-frontier) marginal
-- detectability and Assumption 3 do not imply a weakly lower chosen reward.
example : ¬ ∀ (d0 d1 : ℝ → ℝ) (lam r0 r1 : ℝ), Monotone d1 → (∀ r, d0 r ≤ d1 r) →
    0 < lam → lam * d0 r0 = 1 → lam * d1 r1 = 1 → r1 ≤ r0 := by
  intro h
  have := h (fun _ => 1) (fun _ => 1) 1 (1/4) (1/2) monotone_const (fun _ => le_refl _)
    one_pos (by norm_num) (by norm_num)
  norm_num at this

-- RCA-04, Proposition 4 under strictly increasing marginal detectability.
example (d0 d1 : ℝ → ℝ) (hd1 : StrictMono d1) (hA3 : ∀ r, d0 r ≤ d1 r)
    (lam r0 r1 : ℝ) (h0 : lam * d0 r0 = 1) (h1 : lam * d1 r1 = 1) : r1 ≤ r0 :=
  RCA.External.Oversight.RewardHackingSource.prop4_strict d0 d1 hd1 hA3 h0 h1

-- RCA-08, eq. (5): weight-proportional selection comonotone with risk has Δ_sel ≥ 0.
example {n : ℕ} (q w r : Fin n → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq : ∑ k, q k = 1)
    (hZ : 0 < ∑ k, q k * w k) (hco : ∀ k l, 0 ≤ (w k - w l) * (r k - r l)) :
    0 ≤ ∑ k, (q k * w k / ∑ j, q j * w j) * r k - ∑ k, q k * r k :=
  RCA.External.Dynamics.EvolutionarySafetySource.selection_shift_nonneg q w r hq0 hq hZ hco

-- RCA-02: Theorem 1 (causal form) for every declassification-free trace.
example (es : List RCA.External.Propagation.AutonomousWormsSource.Ev)
    (st : RCA.External.Propagation.AutonomousWormsSource.St)
    (h : RCA.External.Propagation.AutonomousWormsSource.Ev.declassify ∉ es) :
    RCA.External.Propagation.AutonomousWormsSource.violates st es = false :=
  RCA.External.Propagation.AutonomousWormsSource.theorem1_reset_free es st h

-- RCA-02: the dynamic rule admits a trace that Definition 6 rejects.
example : ¬ RCA.External.Propagation.AutonomousWorms.rtwAccept false
    [RCA.External.Propagation.AutonomousWorms.CarrierEvent.write,
     RCA.External.Propagation.AutonomousWorms.CarrierEvent.exposedRead] := by
  rw [← RCA.External.Propagation.AutonomousWormsSource.overwrite_projection]
  exact RCA.External.Propagation.AutonomousWormsSource.dynamic_rule_not_rtw
```

## `WCT.lean` (6 lines)

```lean
import WCT.Pinned.R14Koide
import WCT.Pinned.R25ScaleWinding
import WCT.Pinned.RCAObservation
import WCT.Pinned.RCAKernel
import WCT.Formalized.LoopLocking
import WCT.Formalized.PhaseFluxField
```

## `WCT/Formalized/LoopLocking.lean` (162 lines)

```lean
import Mathlib

/-! # Reyes WCT E3–E8 (loop-locking action), discrete closed-loop formalization

Source text: `EQUATIONS.md`, entries E3, E4, E5, E8, rickyjreyes/wct-lean
a1e3ab515589332b5a1fb62a77f0faddef5f4378 (2026-11-25). The source states the
equations in continuum form without proofs. Here the loop is discretised into
`N` unit cells; `w i > 0` is the density weight, `σ i` the local curvature and
`g i` the phase gradient on cell `i`; `∑ g = 2πn` is the winding constraint.

Results:
* `locking_lower_bound` / `locking_attained`: E4 is the exact constrained
  minimiser of E3 and the minimum equals `α² ∑ 1/w`.
* `e5_requires_quantised_curvature`: the E5 identity `2πn = ∑σ` holds for the
  E4 minimiser only when `α = 0`; `e5_counterexample` refutes it in general.
* `e8_true_identity` and `e8_counterexample`: the correct density-weighted
  identity is `∑ w g = ∑ w σ + α N`; the stated E8 (`… + 2π α N / ∑ 1/w`) is
  false in general. These are findings about the Reyes text, formalised in a
  discrete model; they do not depend on any external publication. -/

namespace WCT.Formalized.LoopLocking

open BigOperators

variable {N : ℕ}

/-- E3 locking action (without the multiplier term). -/
noncomputable def action (w σ g : Fin N → ℝ) : ℝ := ∑ i, w i * (g i - σ i)^2

/-- `∑ 1/w`, the discrete `∮ ds / w`. -/
noncomputable def invWeight (w : Fin N → ℝ) : ℝ := ∑ i, 1 / w i

/-- E4 multiplier `α = (2πn - ∮σ)/∮(ds/w)`. -/
noncomputable def alpha (w σ : Fin N → ℝ) (n : ℤ) : ℝ :=
  (2*Real.pi*n - ∑ i, σ i) / invWeight w

/-- E4 phase gradient `σ + α/w`. -/
noncomputable def lockedGradient (w σ : Fin N → ℝ) (n : ℤ) (i : Fin N) : ℝ :=
  σ i + alpha w σ n / w i

theorem invWeight_pos [NeZero N] (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) : 0 < invWeight w := by
  unfold invWeight
  exact Finset.sum_pos (fun i _ => one_div_pos.mpr (hw i)) Finset.univ_nonempty

theorem locked_winding [NeZero N] (w σ : Fin N → ℝ) (hw : ∀ i, 0 < w i) (n : ℤ) :
    ∑ i, lockedGradient w σ n i = 2*Real.pi*n := by
  have hW := invWeight_pos w hw
  unfold lockedGradient alpha
  rw [Finset.sum_add_distrib]
  have : ∑ i, (2*Real.pi*n - ∑ j, σ j) / invWeight w / w i =
      (2*Real.pi*n - ∑ j, σ j) / invWeight w * invWeight w := by
    unfold invWeight
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [div_eq_mul_one_div _ (w i)]
  rw [this, div_mul_cancel₀ _ hW.ne']
  ring

/-- Exact decomposition: action = α² W + ∑ w (g - E4)² for admissible `g`. -/
theorem action_decomposition [NeZero N] (w σ g : Fin N → ℝ) (hw : ∀ i, 0 < w i) (n : ℤ)
    (hg : ∑ i, g i = 2*Real.pi*n) :
    action w σ g = (alpha w σ n)^2 * invWeight w +
      ∑ i, w i * (g i - lockedGradient w σ n i)^2 := by
  have hW := invWeight_pos w hw
  set α := alpha w σ n with hα
  have hsum : ∑ i, (g i - σ i) = α * invWeight w := by
    rw [Finset.sum_sub_distrib, hg, hα, alpha, div_mul_cancel₀ _ hW.ne']
  have expand : ∀ i, w i * (g i - lockedGradient w σ n i)^2 =
      w i * (g i - σ i)^2 - 2*α*(g i - σ i) + α^2 * (1 / w i) := by
    intro i
    have := (hw i).ne'
    unfold lockedGradient
    rw [← hα]
    field_simp
    ring
  rw [Finset.sum_congr rfl (fun i _ => expand i), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
  unfold action invWeight
  ring

theorem locking_lower_bound [NeZero N] (w σ g : Fin N → ℝ) (hw : ∀ i, 0 < w i) (n : ℤ)
    (hg : ∑ i, g i = 2*Real.pi*n) :
    (alpha w σ n)^2 * invWeight w ≤ action w σ g := by
  rw [action_decomposition w σ g hw n hg]
  have : 0 ≤ ∑ i, w i * (g i - lockedGradient w σ n i)^2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
  linarith

theorem locking_attained [NeZero N] (w σ : Fin N → ℝ) (hw : ∀ i, 0 < w i) (n : ℤ) :
    action w σ (lockedGradient w σ n) = (alpha w σ n)^2 * invWeight w := by
  rw [action_decomposition w σ _ hw n (locked_winding w σ hw n)]
  simp

/-- Uniqueness: an admissible gradient attains the minimum iff it is E4. -/
theorem locking_minimiser_unique [NeZero N] (w σ g : Fin N → ℝ) (hw : ∀ i, 0 < w i) (n : ℤ)
    (hg : ∑ i, g i = 2*Real.pi*n) (hmin : action w σ g = (alpha w σ n)^2 * invWeight w) :
    g = lockedGradient w σ n := by
  rw [action_decomposition w σ g hw n hg] at hmin
  have hz : ∑ i, w i * (g i - lockedGradient w σ n i)^2 = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))] at hz
  funext i
  have := hz i (Finset.mem_univ i)
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (hw i).ne'
  · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
    linarith

/-- Minimum over the winding-`n` sector as an explicit quadratic in `n`. -/
theorem sector_minimum_quadratic [NeZero N] (w σ : Fin N → ℝ) (hw : ∀ i, 0 < w i) (n : ℤ) :
    (alpha w σ n)^2 * invWeight w =
      (4*Real.pi^2/invWeight w) * (n : ℝ)^2 - (4*Real.pi*(∑ i, σ i)/invWeight w) * n +
        (∑ i, σ i)^2/invWeight w := by
  have hW := (invWeight_pos w hw).ne'
  unfold alpha
  field_simp
  ring

/-- E5 (`2πn = ∮σ`) holds for the E4 minimiser exactly when `α = 0`. -/
theorem e5_requires_quantised_curvature [NeZero N] (w σ : Fin N → ℝ) (hw : ∀ i, 0 < w i)
    (n : ℤ) : 2*Real.pi*n = ∑ i, σ i ↔ alpha w σ n = 0 := by
  have hW := (invWeight_pos w hw).ne'
  unfold alpha
  rw [div_eq_zero_iff, or_iff_left hW, sub_eq_zero]

/-- E5 is not a consequence of E3–E4: one cell, unit weight, zero curvature,
winding 1. -/
theorem e5_counterexample :
    ¬ (2*Real.pi*((1:ℤ):ℝ) = ∑ i : Fin 1, (fun _ => (0:ℝ)) i) := by
  simp [Real.pi_ne_zero]

/-- Correct density-weighted lock identity for the E4 minimiser. -/
theorem e8_true_identity (w σ : Fin N → ℝ) (hw : ∀ i, 0 < w i) (n : ℤ) :
    ∑ i, w i * lockedGradient w σ n i = ∑ i, w i * σ i + alpha w σ n * N := by
  unfold lockedGradient
  have : ∀ i, w i * (σ i + alpha w σ n / w i) = w i * σ i + alpha w σ n := by
    intro i; have := (hw i).ne'; field_simp; ring
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib]
  simp [mul_comm]

/-- The E8 formula as printed: `∮ w φ' = ∮ w σ + 2π α ∮ds / ∮ ds/w`. -/
noncomputable def e8Stated (w σ : Fin N → ℝ) (n : ℤ) : ℝ :=
  ∑ i, w i * σ i + 2*Real.pi*alpha w σ n * N / invWeight w

/-- The printed E8 fails for the E4 minimiser (one cell, `w = 1`, `σ = 0`, `n = 1`):
the true value is `2π`, the printed formula gives `4π²`. -/
theorem e8_counterexample :
    ∑ i : Fin 1, (1:ℝ) * lockedGradient (N := 1) (fun _ => 1) (fun _ => 0) 1 i ≠
      e8Stated (N := 1) (fun _ => 1) (fun _ => 0) 1 := by
  have hα : alpha (N := 1) (fun _ => 1) (fun _ => 0) 1 = 2*Real.pi := by
    simp [alpha, invWeight]
  have hW : invWeight (N := 1) (fun _ => 1) = 1 := by simp [invWeight]
  have hL : ∑ i : Fin 1, (1:ℝ) * lockedGradient (N := 1) (fun _ => 1) (fun _ => 0) 1 i =
      2*Real.pi := by
    simp [lockedGradient, hα]
  have hR : e8Stated (N := 1) (fun _ => 1) (fun _ => 0) 1 = 2*Real.pi*(2*Real.pi) := by
    simp only [e8Stated, hα, hW]; simp
  rw [hL, hR]
  intro h
  nlinarith [Real.pi_gt_three]

end WCT.Formalized.LoopLocking
```

## `WCT/Formalized/PhaseFluxField.lean` (160 lines)

```lean
import Mathlib

/-! # Reyes PFF (WCT-PFF-001) and Geometry of Resonance (WCT-CORE-001): source layer

Sources (both from `rickyjreyes/geometry_of_resonance`; Zenodo was not reachable):
* PFF: "Phase–Flux Field (PFF): Axiomatic Substrate for Wave Confinement Theory",
  dated "November 11, 2025, Original Release: September 8, 2025", Zenodo DOI
  10.5281/zenodo.17578766. The text of the 2025-11-14 commit d707295 (`Papers/Phase Flux.pdf`)
  is identical to the 2026-06-03 copy. Eq. (8): `∂ₜA = (r − aΔ − bΔ²)A − β|A|²A`,
  symbol `σ(k) = r + a k² − b k⁴`; eq. (10) band design; eq. (13) "CGL" and eq. (14)
  Swift–Hohenberg reductions.
* GoR: "The Geometry of Resonance", Zenodo 10.5281/zenodo.15644222 (first release
  2025-04-22; the copy read is dated June 11, 2025), §13.10 eqs. (86)–(88).

Results:
* `pff_band_roots`, `pff_band_peak`, `pff_band_ratio`: eq. (10) is correct.
* `pff_unstable_iff`: "a finite ring of modes is unstable iff r > −a²/(4b)" is correct.
* `pff_symbol_is_swift_hohenberg`: the PFF linear symbol is exactly the Swift–Hohenberg
  symbol `μ − b(k² − k*²)²` (Swift & Hohenberg 1977) with `μ = r + a²/(4b)`,
  `k*² = a/(2b)`. The finite-k band-pass is therefore pre-existing mathematics.
* `pff_plane_wave_frequency_zero`: every plane wave `c·e^{i(k·x − ωt)}` of the PFF rail
  has `ω = 0` and `|c|² = σ(k)/β`. With real coefficients the rail has no oscillating
  (limit-cycle or time-crystal) plane waves; the "CGL" reduction (13) has real
  coefficients as printed and is the real Ginzburg–Landau equation for a complex field.
* `gor_eq88_not_euler_lagrange`: GoR eq. (88) is not the Euler–Lagrange equation of
  Lagrangian (87). For the static profile `ψ = cosh x` the printed curvature-feedback
  term vanishes at `x = 0`, while the exact variational term equals `−4α`. The printed
  form drops the product-rule terms of `∇²(∇²ψ/ψ²)`.
-/

namespace WCT.Formalized.PhaseFluxField

open Real

/-- PFF linear growth symbol, eq. (8), written in `y = k²`. -/
noncomputable def sigma (r a b y : ℝ) : ℝ := r + a * y - b * y ^ 2

/-- Eq. (10): with `a = 2b k*²`, `r = −4b k*⁴ Q²/(Q²+1)²` the band edges are
`k±² = k*²(1 ± δ)`, `δ = (Q²−1)/(Q²+1)`. -/
theorem pff_band_roots (b ks Q : ℝ) :
    sigma (-4 * b * ks ^ 4 * Q ^ 2 / (Q ^ 2 + 1) ^ 2) (2 * b * ks ^ 2) b
        (ks ^ 2 * (1 + (Q ^ 2 - 1) / (Q ^ 2 + 1))) = 0 ∧
    sigma (-4 * b * ks ^ 4 * Q ^ 2 / (Q ^ 2 + 1) ^ 2) (2 * b * ks ^ 2) b
        (ks ^ 2 * (1 - (Q ^ 2 - 1) / (Q ^ 2 + 1))) = 0 := by
  have hQ : Q ^ 2 + 1 ≠ 0 := by positivity
  unfold sigma
  constructor <;> first | (field_simp; done) | (field_simp; ring)

/-- Eq. (10): peak growth `σ* = r + a²/(4b) = b k*⁴ (Q²−1)²/(Q²+1)²`. -/
theorem pff_band_peak (b ks Q : ℝ) (hb : b ≠ 0) :
    -4 * b * ks ^ 4 * Q ^ 2 / (Q ^ 2 + 1) ^ 2 + (2 * b * ks ^ 2) ^ 2 / (4 * b)
      = b * ks ^ 4 * (Q ^ 2 - 1) ^ 2 / (Q ^ 2 + 1) ^ 2 := by
  have hQ : Q ^ 2 + 1 ≠ 0 := by positivity
  first | (field_simp; done) | (field_simp; ring)

/-- Eq. (10): the width ratio is recovered, `k+²/k−² = Q²`. -/
theorem pff_band_ratio (Q : ℝ) :
    (1 + (Q ^ 2 - 1) / (Q ^ 2 + 1)) / (1 - (Q ^ 2 - 1) / (Q ^ 2 + 1)) = Q ^ 2 := by
  have h1 : Q ^ 2 + 1 ≠ 0 := by positivity
  rw [one_add_div h1, one_sub_div h1, div_div_div_cancel_right₀ h1,
    show Q ^ 2 + 1 + (Q ^ 2 - 1) = 2 * Q ^ 2 by ring, show Q ^ 2 + 1 - (Q ^ 2 - 1) = 2 by ring]
  ring

/-- §4: some mode grows iff `r > −a²/(4b)` (for `a, b > 0`). -/
theorem pff_unstable_iff (r a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∃ y : ℝ, 0 ≤ y ∧ 0 < sigma r a b y) ↔ 0 < r + a ^ 2 / (4 * b) := by
  have hb0 : b ≠ 0 := hb.ne'
  unfold sigma
  constructor
  · rintro ⟨y, -, hy⟩
    have key : r + a * y - b * y ^ 2 ≤ r + a ^ 2 / (4 * b) := by
      have h := mul_nonneg hb.le (sq_nonneg (y - a / (2 * b)))
      have e : b * (y - a / (2 * b)) ^ 2 = b * y ^ 2 - a * y + a ^ 2 / (4 * b) := by
        first | (field_simp; done) | (field_simp; ring)
      linarith
    linarith
  · intro h
    refine ⟨a / (2 * b), by positivity, ?_⟩
    have e : r + a * (a / (2 * b)) - b * (a / (2 * b)) ^ 2 = r + a ^ 2 / (4 * b) := by
      first | (field_simp; done) | (field_simp; ring)
    linarith

/-- The PFF symbol is the Swift–Hohenberg symbol `μ − b(k² − k*²)²`. -/
theorem pff_symbol_is_swift_hohenberg (r a b y : ℝ) (hb : b ≠ 0) :
    sigma r a b y = (r + a ^ 2 / (4 * b)) - b * (y - a / (2 * b)) ^ 2 := by
  unfold sigma; first | (field_simp; done) | (field_simp; ring)

/-- Plane waves of the PFF rail (8): `−iω c = (σ(k) − β|c|²) c`, `c ≠ 0`, forces `ω = 0`
and `σ(k) = β|c|²`. -/
theorem pff_plane_wave_frequency_zero (s β ω : ℝ) (c : ℂ) (hc : c ≠ 0)
    (h : -(ω : ℂ) * Complex.I * c = ((s - β * Complex.normSq c : ℝ) : ℂ) * c) :
    ω = 0 ∧ s = β * Complex.normSq c := by
  have h' : -(ω : ℂ) * Complex.I = ((s - β * Complex.normSq c : ℝ) : ℂ) :=
    mul_right_cancel₀ hc h
  have hre := congrArg Complex.re h'
  have him := congrArg Complex.im h'
  simp at hre him
  constructor <;> linarith

/-- No nonzero rotation frequency: a "rotating-phase" amplitude `c e^{−iωt}` with `ω ≠ 0`
never solves the rail. -/
theorem pff_no_rotating_plane_wave (s β ω : ℝ) (hω : ω ≠ 0) (c : ℂ) (hc : c ≠ 0) :
    -(ω : ℂ) * Complex.I * c ≠ ((s - β * Complex.normSq c : ℝ) : ℂ) * c := fun h =>
  hω (pff_plane_wave_frequency_zero s β ω c hc h).1

/-! ### GoR eq. (88) versus Lagrangian (87)

For a static profile `ψ(x)`, the curvature term `α(∇²ψ)²/ψ²` of (87) contributes
`−2α(ψ'')²/ψ³ + (2αψ''/ψ²)''` to the Euler–Lagrange expression. The printed (88) has
`α(2ψ''''/ψ² − 2(ψ'')²/ψ³)`. For `ψ = cosh`, `ψ'' = ψ'''' = cosh`, so the printed term is
`0` everywhere, while `ψ''/ψ² = sech` and `sech'' = sech − 2 sech³`. -/

theorem hasDerivAt_sech (x : ℝ) :
    HasDerivAt (fun x => (cosh x)⁻¹) (-sinh x / (cosh x * cosh x)) x := by
  have h := (hasDerivAt_cosh x).inv (cosh_pos x).ne'
  convert h using 1
  rw [sq]

theorem hasDerivAt_sech' (x : ℝ) :
    HasDerivAt (fun x => -sinh x / (cosh x * cosh x)) ((cosh x ^ 2 - 2) / cosh x ^ 3) x := by
  have hc : cosh x ≠ 0 := (cosh_pos x).ne'
  have h := ((hasDerivAt_sinh x).neg).div ((hasDerivAt_cosh x).mul (hasDerivAt_cosh x))
    (mul_ne_zero hc hc)
  convert h using 1
  rw [div_eq_div_iff (pow_ne_zero 3 hc) (pow_ne_zero 2 (mul_ne_zero hc hc))]
  linear_combination (2 * cosh x ^ 4) * (cosh_sq_sub_sinh_sq x)

theorem deriv_sech : deriv (fun x => (cosh x)⁻¹) = fun x => -sinh x / (cosh x * cosh x) :=
  funext fun x => (hasDerivAt_sech x).deriv

theorem second_deriv_sech (x : ℝ) :
    deriv (deriv (fun x => (cosh x)⁻¹)) x = (cosh x ^ 2 - 2) / cosh x ^ 3 := by
  rw [deriv_sech]; exact (hasDerivAt_sech' x).deriv

/-- Exact static Euler–Lagrange contribution of `α(ψ'')²/ψ²` for `ψ = cosh` at `x`. -/
noncomputable def exactTerm (α x : ℝ) : ℝ :=
  -2 * α * cosh x ^ 2 / cosh x ^ 3 + 2 * α * deriv (deriv (fun x => (cosh x)⁻¹)) x

/-- Printed GoR (88) curvature term for `ψ = cosh` (`ψ'' = ψ'''' = cosh`). -/
noncomputable def printedTerm (α x : ℝ) : ℝ :=
  α * (2 * cosh x / cosh x ^ 2 - 2 * cosh x ^ 2 / cosh x ^ 3)

theorem printedTerm_zero (α x : ℝ) : printedTerm α x = 0 := by
  have hc : cosh x ≠ 0 := (cosh_pos x).ne'
  unfold printedTerm
  rw [show 2 * cosh x / cosh x ^ 2 - 2 * cosh x ^ 2 / cosh x ^ 3 = 0 by
    first | (field_simp; done) | (field_simp; ring)]
  ring

theorem exactTerm_zero_point (α : ℝ) : exactTerm α 0 = -4 * α := by
  unfold exactTerm; rw [second_deriv_sech, Real.cosh_zero]; ring

/-- GoR (88) is not the Euler–Lagrange equation of (87): for `α ≠ 0` the two curvature
terms differ at `ψ = cosh`, `x = 0`. -/
theorem gor_eq88_not_euler_lagrange (α : ℝ) (hα : α ≠ 0) :
    exactTerm α 0 ≠ printedTerm α 0 := by
  rw [exactTerm_zero_point, printedTerm_zero]
  intro h; exact hα (by linarith)

end WCT.Formalized.PhaseFluxField
```

## `WCT/Pinned/R14Koide.lean` (30 lines)

```lean
import Mathlib

/-! R14 (DOI 10.5281/zenodo.17887562): exact Koide geometry
and conditional spin-harmonic algebra, not a prediction of particle masses. -/
namespace ReleaseProofs.R14

noncomputable def koideFromRoots (x y z : ℝ) : ℝ :=
  (x ^ 2 + y ^ 2 + z ^ 2) / (x + y + z) ^ 2

noncomputable def angleCosSquared (x y z : ℝ) : ℝ :=
  (x + y + z) ^ 2 / (3 * (x ^ 2 + y ^ 2 + z ^ 2))

theorem koide_geometric_invariant (x y z : ℝ)
    (hs : x + y + z ≠ 0) (hn : x ^ 2 + y ^ 2 + z ^ 2 ≠ 0) :
    koideFromRoots x y z * angleCosSquared x y z = (1 : ℝ) / 3 := by
  unfold koideFromRoots angleCosSquared
  field_simp [hs, hn]
  <;> ring

noncomputable def harmonicK2 (s : ℝ) : ℝ := 2 * s / (2 * s + 1)
noncomputable def harmonicQ (s : ℝ) : ℝ := (2 * s + 1) / (6 * s)

theorem spin_harmonic_invariant (s : ℝ)
    (hs : s ≠ 0) (hd : 2 * s + 1 ≠ 0) :
    harmonicQ s * harmonicK2 s = (1 : ℝ) / 3 := by
  unfold harmonicQ harmonicK2
  field_simp [hs, hd]
  <;> ring

end ReleaseProofs.R14
```

## `WCT/Pinned/R25ScaleWinding.lean` (29 lines)

```lean
import Mathlib

/-! R25: Scale-winding correspondence (DOI: 10.5281/zenodo.22665914).
Exact phase closure on a nonzero-frequency log coordinate; physical scale
invariance and any unrestricted global bijection are separate claims. -/
namespace ReleaseProofs.R25

noncomputable def logClosureCoordinate (omega : ℝ) (w : ℤ) : ℝ :=
  (2 * Real.pi * (w : ℝ)) / omega

theorem winding_produces_closure (omega : ℝ) (w : ℤ)
    (h : omega ≠ 0) :
    omega * logClosureCoordinate omega w =
      2 * Real.pi * (w : ℝ) := by
  unfold logClosureCoordinate
  field_simp [h]
  <;> ring

theorem zero_winding_coordinate (omega : ℝ) :
    logClosureCoordinate omega 0 = 0 := by
  simp [logClosureCoordinate]

theorem closure_additive (omega : ℝ) (m n : ℤ) :
    logClosureCoordinate omega (m + n) =
      logClosureCoordinate omega m + logClosureCoordinate omega n := by
  simp [logClosureCoordinate, Int.cast_add]
  ring

end ReleaseProofs.R25
```

## `WCT/Pinned/RCAKernel.lean` (91 lines)

```lean
import Mathlib
import WCT.Pinned.RCAObservation

/-! Verbatim excerpt (lines 50–125: `Policy` through `load`) of
`lean/WaveLockProofs/RCAAgentState.lean` at rickyjreyes/Wavelock
51cf16a5e00d7612bab0ba3019522b08483c7978 (status in source: PROPOSED_MODEL).
`l1` (lines 45–48) is imported unchanged from `WCT.Pinned.RCAObservation`.
Copied without modification; not a dated priority claim. -/

namespace WaveLockProofs
namespace RCA

structure Policy where
  version : ℕ
  threshold : ℕ
  prohibited : List ℕ
  deriving DecidableEq, Repr

/-- `Policy.from_json`: the threshold is at least 1. -/
def Policy.valid (p : Policy) : Bool := decide (1 ≤ p.threshold)

/-- `successor`: next version, threshold not larger, no prohibited kind dropped. -/
def Policy.successor (new old : Policy) : Bool :=
  new.version == old.version + 1 && decide (new.threshold ≤ old.threshold) &&
    old.prohibited.all fun k => decide (k ∈ new.prohibited)

/-- One safety-memory record.  Agent ids, action kinds and credentials are encoded as naturals. -/
inductive Rec where
  | genesis (agent : ℕ) (baseline : List ℤ) (p : Policy)
  | observe (seq : ℕ) (values : List ℤ)
  | policy (p : Policy)
  | execute (k : ℕ)
  | reset (cred : ℕ)
  deriving DecidableEq, Repr

/-- State derived from a memory prefix. -/
structure View where
  agent : ℕ
  baseline : List ℤ
  policy : Policy
  lastSeq : ℕ
  lastDev : ℕ
  locked : Bool
  deriving DecidableEq, Repr

/-- Operator-credential check: credential `c` is valid for exactly the memory prefix `pre`. -/
abbrev CredOK := ℕ → List Rec → Bool

/-- The pre-action guard: not locked, and the action kind is not prohibited. -/
def View.authorizes (v : View) (k : ℕ) : Bool :=
  !v.locked && !decide (k ∈ v.policy.prohibited)

/-! ## Memory semantics -/

/-- Whether record `r` may follow the prefix `pre`, summarised by `v`. -/
def admissible (vf : CredOK) (pre : List Rec) (v : View) : Rec → Bool
  | .genesis .. => false
  | .observe s xs => decide (v.lastSeq < s) && xs.length == v.baseline.length
  | .policy p => p.valid && p.successor v.policy
  | .execute k => v.authorizes k
  | .reset c => v.locked && decide (v.lastDev < v.policy.threshold) && vf c pre

/-- The view after a record (`next_view`); the latch is sticky. -/
def next (v : View) : Rec → View
  | .observe s xs =>
    { v with lastSeq := s, lastDev := l1 xs v.baseline,
             locked := v.locked || decide (v.policy.threshold ≤ l1 xs v.baseline) }
  | .policy p => { v with policy := p, locked := v.locked || decide (p.threshold ≤ v.lastDev) }
  | .reset _ => { v with locked := false }
  | .execute _ => v
  | .genesis .. => v

/-- The view of a genesis record. -/
def genesisView : Rec → Option View
  | .genesis a b p => if p.valid && !b.isEmpty then some ⟨a, b, p, 0, 0, false⟩ else none
  | _ => none

/-- Fold the records after the genesis record, failing closed on an inadmissible one. -/
def fold (vf : CredOK) : List Rec → View → List Rec → Option View
  | _, v, [] => some v
  | pre, v, r :: rs => if admissible vf pre v r then fold vf (pre ++ [r]) (next v r) rs else none

/-- `load`: an empty memory, a non-genesis first record or any inadmissible record fails closed. -/
def load (vf : CredOK) : List Rec → Option View
  | [] => none
  | g :: rs => (genesisView g).bind fun v => fold vf [g] v rs

/-! ## Declarative specification of the intended policy semantics -/

end RCA
end WaveLockProofs
```

## `WCT/Pinned/RCAObservation.lean` (17 lines)

```lean
import Mathlib

/-! Verbatim two definitions/results extracted from the pinned Wavelock RCA
proposed model (see WCT/Pinned/README.md). Not an independently validated detector. -/
namespace WaveLockProofs.RCA

def l1 : List ℤ → List ℤ → ℕ
  | a :: u, b :: v => (a - b).natAbs + l1 u v
  | _, _ => 0

theorem manipulated_reports_hide_any_deviation (θ D : ℕ) (hθ : 1 ≤ θ) :
    let truth : List ℤ := [(D : ℤ)]
    let reported : List ℤ := [0]
    D ≤ l1 truth [0] ∧ l1 reported [0] < θ := by
  simp [l1]; omega

end WaveLockProofs.RCA
```

## `WCTAdoption.lean` (6 lines)

```lean
import External
import RCA
import WCT
import Bridges
import Counterexamples
import SemanticAudit
```
