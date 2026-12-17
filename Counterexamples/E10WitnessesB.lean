import Mathlib
import WCT.Registry
import Bridges.Correspondence.CurvedWire
import Bridges.Correspondence.TorsionWaveguide
import Bridges.Correspondence.CubicQuinticNLS

/-! # E10 third pass: the derivative and continuity premises

The remaining argued premises are derivative or continuity hypotheses. Each theorem below
removes the named premise from the statement of the named theorem (all other premises kept, as
hypotheses of the quantified statement) and shows the resulting statement is false.
`rescaled_constraints_general` weakens `0 < β` to the necessary `β ≠ 0 ∧ 1 + β ≠ 0`.
-/

namespace Counterexamples.E10WitnessesB

/-! ## CurvedWire.quasi_derivative_form -/

/-- Without `h2 : HasDerivAt dχ d2χ s` the statement fails: `χ = 0`, `dχ = id`, `u = 0`,
`d2χ = 0` (the true derivative of `dχ` is `1`). -/
theorem quasi_needs_h2 :
    ¬ ∀ (χ dχ u : ℝ → ℝ) (d2χ v s : ℝ), HasDerivAt χ (dχ s) s → HasDerivAt u v s →
      HasDerivAt (fun x => dχ x - u x * χ x) (d2χ - (v * χ s + u s * dχ s)) s := by
  intro H
  have h := H (fun _ => 0) (fun x => x) (fun _ => 0) 0 0 0
    (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ))) (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ)))
  have h' : HasDerivAt (fun x : ℝ => x) 0 0 := by simpa using h
  have := h'.unique (hasDerivAt_id' (x := (0 : ℝ)))
  norm_num at this

/-- Without `hu : HasDerivAt u v s` the statement fails: `χ = 1`, `dχ = 0`, `u = id`, `v = 0`. -/
theorem quasi_needs_hu :
    ¬ ∀ (χ dχ u : ℝ → ℝ) (d2χ v s : ℝ), HasDerivAt χ (dχ s) s → HasDerivAt dχ d2χ s →
      HasDerivAt (fun x => dχ x - u x * χ x) (d2χ - (v * χ s + u s * dχ s)) s := by
  intro H
  have h := H (fun _ => 1) (fun _ => 0) (fun x => x) 0 0 0
    (hasDerivAt_const (x := (0 : ℝ)) (c := (1 : ℝ))) (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ)))
  have h' : HasDerivAt (fun x : ℝ => -x) 0 0 := by simpa using h
  have := h'.unique ((hasDerivAt_id' (x := (0 : ℝ))).neg)
  norm_num at this

/-! ## TorsionWaveguide.projection_gives_covariant_derivative -/

/-- Without `hψ1` the statement fails in `V = ℝ`: `ψ₁ = id` with the wrong value `dψ₁ = 0`,
`χ₁ = 1`, `ψ₂ = χ₂ = 0`. -/
theorem projection_needs_psi1 :
    ¬ ∀ (ψ1 ψ2 : ℝ → ℝ) (χ1 χ2 : ℝ → ℝ) (s dψ1 dψ2 : ℝ) (dχ1 dχ2 : ℝ),
      HasDerivAt ψ2 dψ2 s → HasDerivAt χ1 dχ1 s → HasDerivAt χ2 dχ2 s →
      (inner (χ1 s) (χ1 s) : ℝ) = 1 → (inner (χ1 s) (χ2 s) : ℝ) = 0 →
      ∃ D, HasDerivAt (fun t => ψ1 t • χ1 t + ψ2 t • χ2 t) D s ∧
        (inner (χ1 s) D : ℝ) = dψ1 + ψ1 s * (inner (χ1 s) dχ1 : ℝ) +
          ψ2 s * (inner (χ1 s) dχ2 : ℝ) := by
  intro H
  obtain ⟨D, hD, hi⟩ := H (fun t => t) (fun _ => 0) (fun _ => 1) (fun _ => 0) 0 0 0 0 0
    (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ))) (hasDerivAt_const (x := (0 : ℝ)) (c := (1 : ℝ)))
    (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ))) (by simp [RCLike.inner_apply])
    (by simp [RCLike.inner_apply])
  have h1 : HasDerivAt (fun t : ℝ => t • (1 : ℝ) + (0 : ℝ) • (0 : ℝ)) 1 0 := by
    simpa using hasDerivAt_id' (x := (0 : ℝ))
  have hD1 := hD.unique h1
  subst hD1
  simp [RCLike.inner_apply] at hi

/-- Without `hψ2` the statement fails in `V = ℂ` (as a real inner product space): `χ₁ = 1`,
`χ₂ = i` (orthonormal), `ψ₁ = 0`, `ψ₂ = |·|`. Any derivative of `t ↦ |t| i` would make `|·|`
differentiable at `0`. -/
theorem projection_needs_psi2 :
    ¬ ∀ (ψ1 ψ2 : ℝ → ℝ) (χ1 χ2 : ℝ → ℂ) (s dψ1 dψ2 : ℝ) (dχ1 dχ2 : ℂ),
      HasDerivAt ψ1 dψ1 s → HasDerivAt χ1 dχ1 s → HasDerivAt χ2 dχ2 s →
      (inner (χ1 s) (χ1 s) : ℝ) = 1 → (inner (χ1 s) (χ2 s) : ℝ) = 0 →
      ∃ D, HasDerivAt (fun t => ψ1 t • χ1 t + ψ2 t • χ2 t) D s ∧
        (inner (χ1 s) D : ℝ) = dψ1 + ψ1 s * (inner (χ1 s) dχ1 : ℝ) +
          ψ2 s * (inner (χ1 s) dχ2 : ℝ) := by
  intro H
  obtain ⟨D, hD, -⟩ := H (fun _ => 0) (fun t => |t|) (fun _ => 1) (fun _ => Complex.I) 0 0 0 0 0
    (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ))) (hasDerivAt_const (x := (0 : ℝ)) (c := (1 : ℂ)))
    (hasDerivAt_const (x := (0 : ℝ)) (c := Complex.I)) (by simp [Complex.inner])
    (by simp [Complex.inner])
  have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hD
  have h3 : HasDerivAt (fun t : ℝ => |t|) (Complex.imCLM D) 0 := by
    convert h2 using 1
    funext t
    simp
  exact not_differentiableAt_abs_zero h3.differentiableAt

/-! ## WCT.Registry.twistAngle_hasDerivAt -/

/-- Without continuity of `τ` the statement fails: `τ = 1_{\{0\}}` integrates to `0`, so the
twist angle is constant, but `τ 0 = 1`. -/
theorem twistAngle_needs_continuity :
    ¬ ∀ (τ : ℝ → ℝ) (s : ℝ), HasDerivAt (WCT.Registry.twistAngle τ) (τ s) s := by
  intro H
  have hz : WCT.Registry.twistAngle (fun σ : ℝ => if σ = 0 then (1 : ℝ) else 0) =
      fun _ => (0 : ℝ) := by
    funext x
    unfold WCT.Registry.twistAngle
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_]
    · simp
    · filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_not_mem MeasureTheory.volume]
        with σ hσ _
      simp only [Set.mem_singleton_iff] at hσ
      simp [hσ]
  have h1 := H (fun σ : ℝ => if σ = 0 then (1 : ℝ) else 0) 0
  rw [hz] at h1
  have := h1.unique (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ)))
  norm_num at this

/-! ## CubicQuinticNLS.rescaled_constraints -/

/-- `0 < β` weakened to `β ≠ 0` and `1 + β ≠ 0`; both are needed
(`Counterexamples.BridgePremises.rescaled_needs_beta_ne_neg_one` covers `β = −1`). -/
theorem rescaled_constraints_general (β a2 L : ℝ) (hβ0 : β ≠ 0) (h1 : 1 + β ≠ 0)
    (ha : a2 = (1 + β) / (4 * β)) (hL : L = 9 * (1 + β) ^ 2 / (48 * β)) :
    a2 ^ 2 / L * β = 1 / 3 ∧ 1 + a2 ^ 2 / L * β - a2 / L * (1 + β) = 0 := by
  subst ha hL
  constructor
  · first | (field_simp; done) | (field_simp; ring)
  · first | (field_simp; done) | (field_simp; ring)

/-- `β = 0` breaks it (division by zero gives `0 ≠ 1/3`). -/
theorem rescaled_needs_beta_ne_zero :
    ¬ (((1 + 0) / (4 * 0) : ℝ) ^ 2 / (9 * (1 + 0) ^ 2 / (48 * 0)) * 0 = 1 / 3) := by norm_num

end Counterexamples.E10WitnessesB
