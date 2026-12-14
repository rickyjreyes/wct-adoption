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
