import Mathlib
import WCT.Publications.ReyesManuscripts
import RCA.External.Cascades.ErrorCascade
import RCA.External.Dynamics.CollectiveConformity
import RCA.Registry

/-! # Recursive criticality ([RCA], 2025-06-11) versus error cascades and mean-field conformity

Reyes [RCA] Theorem 1: `E[A_t] = R_ψ^t A₀`, which is subcritical for `R_ψ < 1`, critical for
`R_ψ = 1` and supercritical (exponential runaway) for `R_ψ > 1`, "unless confined".

External:
* arXiv 2603.04474 (2026-03-04), linearised cascade `s(t+1) ≈ ((1 − δ)I + βA)s(t)` with growth
  factor `(1 − δ) + βρ(A)` and amplification iff `βρ(A) > δ`;
* arXiv 2605.10721 (2026-05-11), mean-field conformity `m ↦ tanh(β(m + h))`, with a unique
  fixed point iff `β ≤ 1` and bistability for `β > 1`.

Results:
* `reyes_subcritical`, `reyes_critical`, `reyes_supercritical`: the [RCA] trichotomy itself.
* `cascade_eigenmode_is_reyes`: along an eigenmode of `A` the linearised external cascade is
  **exactly** the Reyes recursion with `R_ψ = (1 − δ) + βλ`. `cascade_threshold` then gives
  `R_ψ > 1 ⟺ βλ > δ ⟺ βλ/δ > 1`.
* `cascade_nonlinear_bounded`, `reyes_runaway_exceeds_unit`: the external nonlinear state
  stays in `[0, 1]` while the Reyes supercritical recursion passes `1`. The linear runaway is
  only the early-stage approximation, and the external saturation `(1 − s)` plays the role of
  the [RCA] "confinement".
* `conformity_slope`: the linearisation of `m ↦ tanh(βm)` at `0` has slope `β`, so
  `R_ψ = β`. `conformity_threshold_coincides` shows that the external sharp fixed-point
  threshold `β ≤ 1` is exactly the Reyes non-runaway condition `R_ψ ≤ 1`.

Classification: PARTIAL for both papers. The linearisation and the threshold are EXACT under the
stated maps. The supercritical outcome differs: bounded saturation or bistability externally,
unbounded growth in the Reyes linear law. Classical antecedents with the complete threshold
construction: Galton–Watson branching (1874); Curie–Weiss mean field (1907); the SIS
network-epidemic threshold `β/δ > 1/ρ(A)` (Wang et al. 2003).
-/

namespace Bridges.Correspondence.CriticalityBridge

open RCA.External.Cascades.ErrorCascade
open Filter Topology Matrix

theorem reyes_subcritical (R A₀ : ℝ) (h0 : 0 ≤ R) (h1 : R < 1) :
    Tendsto (ReyesPub.expectedActivation R A₀) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const A₀
  simpa [ReyesPub.expectedActivation] using h

theorem reyes_critical (A₀ : ℝ) (t : ℕ) : ReyesPub.expectedActivation 1 A₀ t = A₀ := by
  simp [ReyesPub.expectedActivation]

theorem reyes_supercritical (R A₀ : ℝ) (h1 : 1 < R) (hA : 0 < A₀) :
    Tendsto (ReyesPub.expectedActivation R A₀) atTop atTop := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt h1).atTop_mul_const hA
  simpa [ReyesPub.expectedActivation] using h

theorem cascade_eigenmode_is_reyes {n : ℕ} (δ β lam A₀ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (hv : A *ᵥ v = lam • v) (t : ℕ) :
    (linearStep δ β A)^[t] (A₀ • v) =
      ReyesPub.expectedActivation ((1 - δ) + β * lam) A₀ t • v := by
  have hv' : A *ᵥ (A₀ • v) = lam • (A₀ • v) := by
    rw [Matrix.mulVec_smul, hv, smul_comm]
  rw [linearStep_iterate_eigen δ β lam A (A₀ • v) hv' t, smul_smul]
  rfl

theorem cascade_threshold (δ β lam : ℝ) (hδ : 0 < δ) :
    (1 < (1 - δ) + β * lam ↔ δ < β * lam) ∧ (δ < β * lam ↔ 1 < β * lam / δ) :=
  amplification_iff δ β lam hδ

theorem cascade_nonlinear_bounded (δ si f : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hs0 : 0 ≤ si)
    (hs1 : si ≤ 1) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) : update δ si f ≤ 1 :=
  (update_mem_unit δ si f hδ0 hδ1 hs0 hs1 hf0 hf1).2

theorem reyes_runaway_exceeds_unit (R A₀ : ℝ) (h1 : 1 < R) (hA : 0 < A₀) :
    ∃ t, 1 < ReyesPub.expectedActivation R A₀ t :=
  ((reyes_supercritical R A₀ h1 hA).eventually_gt_atTop 1).exists

/-- Linearisation of the conformity map at the paramagnetic point: slope `β`. -/
theorem conformity_slope (β : ℝ) : HasDerivAt (fun m => Real.tanh (β * m)) β 0 := by
  have hf : HasDerivAt (fun m : ℝ => β * m) β 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul β
  have hc : Real.cosh (β * 0) ≠ 0 := (Real.cosh_pos _).ne'
  have h := hf.sinh.div hf.cosh hc
  have e : (fun m => Real.tanh (β * m)) = fun m => Real.sinh (β * m) / Real.cosh (β * m) :=
    funext fun m => by rw [Real.tanh_eq_sinh_div_cosh]
  rw [e]
  convert h using 1
  simp

/-- The external sharp threshold equals the Reyes non-runaway condition with `R_ψ = β`
(for `β ≥ 0`): uniqueness of the unbiased fixed point holds iff the recursion with
`R_ψ = β` does not run away from `A₀ = 1`. -/
theorem conformity_threshold_coincides (β : ℝ) (hβ : 0 ≤ β) :
    (∀ m : ℝ, RCA.External.Dynamics.CollectiveConformity.oddLogistic (β * m) = m → m = 0) ↔
      ¬ Tendsto (ReyesPub.expectedActivation β 1) atTop atTop := by
  rw [RCA.External.Dynamics.CollectiveConformity.unique_fixed_point_iff hβ]
  constructor
  · intro hb hT
    have hbd : ∀ t, ReyesPub.expectedActivation β 1 t ≤ 1 := by
      intro t
      simp only [ReyesPub.expectedActivation, mul_one]
      exact pow_le_one₀ hβ hb
    obtain ⟨t, ht⟩ := (hT.eventually_gt_atTop 1).exists
    linarith [hbd t]
  · intro hT
    by_contra hb
    exact hT (reyes_supercritical β 1 (lt_of_not_le hb) one_pos)

/-- Fidelity: the manuscript transcription `E[A_t] = R^t A₀` agrees with the recursive registry
form `A_{t+1} = R A_t` (`RCA.Registry.rcaAmplitude`). -/
theorem expectedActivation_eq_registry (R A₀ : ℝ) (t : ℕ) :
    RCA.Registry.rcaAmplitude R A₀ t = ReyesPub.expectedActivation R A₀ t := by
  induction t with
  | zero => simp [RCA.Registry.rcaAmplitude, ReyesPub.expectedActivation]
  | succ t ih =>
    simp only [RCA.Registry.rcaAmplitude, ReyesPub.expectedActivation] at *
    rw [ih]
    ring

/-- [RCA] Theorem 4 load balance `L_{t+1} = L_t + R_prop − R_corr`: one step of the external
cascade update is one T4 step with `R_prop = (1 − s) f` (new adoption) and `R_corr = δ s`
(recovery). -/
theorem cascade_is_T4_step (δ s f : ℝ) :
    update δ s f = RCA.Registry.rcaLoad s (fun _ => (1 - s) * f) (fun _ => δ * s) 1 := by
  show _ = s + (1 - s) * f - δ * s
  unfold update
  ring

/-- T4 stability transfers: the external state decreases iff `R_prop < R_corr`. -/
theorem cascade_T4_stability (δ s f : ℝ) : update δ s f < s ↔ (1 - s) * f < δ * s := by
  unfold update
  constructor <;> intro h <;> linarith

end Bridges.Correspondence.CriticalityBridge
