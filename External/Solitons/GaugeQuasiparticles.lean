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
