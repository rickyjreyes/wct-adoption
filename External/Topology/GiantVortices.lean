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
