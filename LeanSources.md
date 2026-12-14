# All Lean source files (third pass, verified at 58b4cd0, CI run 49360678637; the RCA-06 header comment was edited afterwards)

## `Bridges.lean` (6 lines)

```lean
import Bridges.KoideR14
import Bridges.WindingR25
import Bridges.ObservationRCA
import Bridges.LatchRTW
import Bridges.LockingWinding
import Bridges.KoideTriangle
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

## `Counterexamples.lean` (1 lines)

```lean
import Counterexamples.AssumptionNecessity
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

## `External.lean` (10 lines)

```lean
import External.Authentication.RawCurveFingerprints
import External.Topology.GiantVortices
import External.Photonics.TimeCavity
import External.Mass.VortonKoide
import External.Solitons.GaugeQuasiparticles
import External.Topology.WindingEngineering
import External.Mass.CompactCycleKoide
import External.Curvature.QuantumWires
import External.Photonics.NonlinearTimeCrystals
import External.Photonics.KGapSolitons
```

## `External/Authentication/RawCurveFingerprints.lean` (125 lines)

```lean
import Mathlib

/-! WCT-01: Raw-Curve Quantum Fingerprints: A Mahalanobis Authentication Framework with Drift Early Warning and Adversarial Detection
Source: https://doi.org/10.48550/arXiv.2606.11644
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-01.md for the exact research obligation.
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

## `External/Curvature/QuantumWires.lean` (129 lines)

```lean
import Mathlib

/-! WCT-08: Curvature-induced bound states in quantum wires
Source: https://doi.org/10.1103/rt1z-yf5j
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-08.md for the exact research obligation.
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

## `External/Mass/CompactCycleKoide.lean` (285 lines)

```lean
import Mathlib

/-! WCT-07: Charged-Lepton Koide Geometry from a Green-Dressed Compact Family Cycle
Source: https://doi.org/10.48550/arXiv.2605.10245
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-07.md for the exact research obligation.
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

## `External/Mass/VortonKoide.lean` (28 lines)

```lean
import Mathlib

/-! WCT-04: The Geometric Origin of the Koide Relation in the DSM-861 Vorton Manifold: The Lepton Mass Ratio as an Exact 45° Topological Inclination
Source: https://doi.org/10.5281/zenodo.21195612
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-04.md for the exact research obligation.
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

## `External/Photonics/KGapSolitons.lean` (73 lines)

```lean
import Mathlib

/-! WCT-10: Time domain Stokes mechanism of pair correlated k gap solitons in nonlinear photonic time crystal slabs
Source: https://doi.org/10.48550/arXiv.2607.07340
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-10.md for the exact research obligation.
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

## `External/Photonics/NonlinearTimeCrystals.lean` (122 lines)

```lean
import Mathlib

/-! WCT-09: Nonlinear wave dynamics in photonic time crystals
Source: https://doi.org/10.48550/arXiv.2608.13743
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-09.md for the exact research obligation.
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

## `External/Photonics/TimeCavity.lean` (79 lines)

```lean
import Mathlib

/-! WCT-03: Photon trapping in a time cavity flying at the speed of light
Source: https://doi.org/10.1038/s41467-026-77059-1
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-03.md for the exact research obligation.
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

## `External/Solitons/GaugeQuasiparticles.lean` (140 lines)

```lean
import Mathlib

/-! WCT-05: Quasiparticle modes across soliton transition with density-dependent gauge field
Source: https://doi.org/10.48550/arXiv.2607.29309
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-05.md for the exact research obligation.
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

## `External/Topology/GiantVortices.lean` (101 lines)

```lean
import Mathlib

/-! WCT-02: Emergence of giant vortices under nonlinear rotation with attractive interactions in a toroidal condensate
Source: https://doi.org/10.48550/arXiv.2607.19840
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-02.md for the exact research obligation.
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

## `External/Topology/WindingEngineering.lean` (68 lines)

```lean
import Mathlib

/-! WCT-06: Engineering the winding number of a toroidal Bose condensate by accelerating dark solitons
Source: https://doi.org/10.1103/l9b2-pt7r
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/WCT-06.md for the exact research obligation.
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

## `RCA.lean` (10 lines)

```lean
import RCA.External.Incidents.MetrInvestigation
import RCA.External.Propagation.AutonomousWorms
import RCA.External.Incidents.RoadAhead
import RCA.External.Oversight.RewardHacking
import RCA.External.Oversight.ReportingFramework
import RCA.External.Propagation.AgentWorm
import RCA.External.Incidents.InitialDisclosure
import RCA.External.Dynamics.EvolutionarySafety
import RCA.External.Oversight.SelfCorrection
import RCA.External.Dynamics.CollectiveConformity
```

## `RCA/External/Dynamics/CollectiveConformity.lean` (243 lines)

```lean
import Mathlib

/-! RCA-10: Conformity Generates Collective Misalignment in AI Agents Societies
Source: https://doi.org/10.48550/arXiv.2605.10721
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/RCA-10.md for the exact research obligation.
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

## `RCA/External/Dynamics/EvolutionarySafety.lean` (85 lines)

```lean
import Mathlib

/-! RCA-08: Evolutionary Safety of Recursive Self-Improving AI: Taxonomy, Risk Discovery, and Evaluation
Source: https://doi.org/10.48550/arXiv.2609.31186
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/RCA-08.md for the exact research obligation.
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

## `RCA/External/Oversight/RewardHacking.lean` (92 lines)

```lean
import Mathlib

/-! RCA-04: Reward Hacking Challenges Oversight of Autonomous Research Agents
Source: https://doi.org/10.48550/arXiv.2609.28614
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/RCA-04.md for the exact research obligation.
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

## `RCA/External/Oversight/SelfCorrection.lean` (93 lines)

```lean
import Mathlib

/-! RCA-09: The Self-Correction Illusion: Role Relabeling Gates Explicit Error Flagging in Large Language Models
Source: https://doi.org/10.48550/arXiv.2606.05976
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/RCA-09.md for the exact research obligation.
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

## `RCA/External/Propagation/AgentWorm.lean` (128 lines)

```lean
import Mathlib

/-! RCA-06: ClawWorm: Self-Propagating Attacks Across LLM Agent Ecosystems
(namespace name `AgentWorm` kept for stability)
Source: https://doi.org/10.48550/arXiv.2603.15727
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/RCA-06.md for the exact research obligation.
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

## `RCA/External/Propagation/AutonomousWorms.lean` (172 lines)

```lean
import Mathlib

/-! RCA-02: Autonomous LLM Agent Worms: Cross-Platform Propagation, Automated Discovery and Temporal Re-Entry Defense
Source: https://doi.org/10.48550/arXiv.2605.02812
Partial formalization. Claims and limitations are recorded in the dossier; not a full reproduction or evidence of adoption.
See Papers/RCA-02.md for the exact research obligation.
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

## `SemanticAudit/Contracts.lean` (133 lines)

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
```

## `WCT.lean` (5 lines)

```lean
import WCT.Pinned.R14Koide
import WCT.Pinned.R25ScaleWinding
import WCT.Pinned.RCAObservation
import WCT.Pinned.RCAKernel
import WCT.Formalized.LoopLocking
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
