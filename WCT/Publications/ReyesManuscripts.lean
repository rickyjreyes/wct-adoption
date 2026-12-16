import Mathlib

/-! # Reyes manuscript equations (not previously in any Reyes Lean repository)

These definitions transcribe equations that appear **only in the Reyes manuscripts**, not in the
14 pinned Lean repositories. Each carries the manuscript, its original release date, and the
equation number, so the correspondence audit can compare external results with the publication
record and not only with existing Lean code. Each transcription is literal up to notation:
- continuous loop averages are written as finite weighted sums over sample points
  (the discretisation is stated where it occurs);
- physical constants are kept as real parameters.
Nothing here is an external object.

Sources (text extracts audited in this pass):
* **[SOL]** R. J. Reyes, *Emergence of Effective Mass: Solenoidal Topology of Vibrational Energy*,
  original release 2025-10-27, App. D, eqs. (36)–(37) and the proof of Theorem D.2.
* **[REW]** R. J. Reyes, *Rest Energy from Density-Weighted Loop Curvature: A Covariant Locking
  Principle*, original release 2025-11-11 (revision 2026-06-03), Defs. 1.2, 1.5, Prop. 4,
  eq. (3.15).
* **[RCA]** R. J. Reyes, *Resonance-Confinement Architecture: A Physically Bounded Substrate for
  Safe Superintelligence*, original release 2025-06-11 (revision 2025-11-26), §3, Defs. 1–2,
  Theorem 1 (subcritical/critical/supercritical trichotomy of `E[A_t]`).
-/

namespace ReyesPub

/-! ## [SOL] Loop quantisation and the curvature form of the loop mass -/

/-- [SOL] Prop. D.1 with the geometric index: `k_n = 2πn/(L n_geo)`. -/
noncomputable def loopWavenumber (n : ℤ) (L ngeo : ℝ) : ℝ := 2 * Real.pi * n / (L * ngeo)

/-- [SOL] eq. (36): `m_n = ħ k_n / c`. -/
noncomputable def loopMass (hbar c : ℝ) (n : ℤ) (L ngeo : ℝ) : ℝ :=
  hbar * loopWavenumber n L ngeo / c

/-- [SOL] proof of Theorem D.2 / [REW] Def. 1.2: local geometric wavenumber
`k_geom = σ = √(κ² + τ²)`. -/
noncomputable def kgeom (κ τ : ℝ) : ℝ := Real.sqrt (κ ^ 2 + τ ^ 2)

/-- [SOL] eq. (37) on a curve of constant `(κ, τ)` (circle or helix), where `⟨k_geom⟩_Γ = k_geom`:
`m = (ħ/c) √(κ² + τ²)`. -/
noncomputable def curvatureMass (hbar c κ τ : ℝ) : ℝ := hbar / c * kgeom κ τ

/-- [SOL] proof of Theorem D.2: "equal counter-propagating populations cancel net linear momentum
while retaining energy, so `E/c²` behaves as a rest mass." Two massless populations with energies
`E₁, E₂ ≥ 0` moving in opposite directions carry momenta `E₁/c` and `−E₂/c`. Their invariant mass
squared is `M²c⁴ = (E₁ + E₂)² − (E₁/c − E₂/c)² c²`. -/
noncomputable def pairInvariantMassSqC4 (c E₁ E₂ : ℝ) : ℝ :=
  (E₁ + E₂) ^ 2 - (E₁ / c - E₂ / c) ^ 2 * c ^ 2

/-! ## [REW] Density-weighted locking with a gauge-covariant phase gradient -/

/-- [REW] Def. 1.5, discretised on `N` sample points: `⟨f⟩_w = Σ wᵢ fᵢ / Σ wᵢ`. -/
noncomputable def wavg {N : ℕ} (w f : Fin N → ℝ) : ℝ := (∑ i, w i * f i) / ∑ i, w i

/-- [REW] Prop. 4: the covariant longitudinal gradient `D_s φ = ∂_s φ + (q/ħ) A_s`
(spin term omitted), sampled pointwise; `coupling = q/ħ`. -/
noncomputable def covGrad {N : ℕ} (coupling : ℝ) (k A : Fin N → ℝ) : Fin N → ℝ :=
  fun i => k i + coupling * A i

/-- [REW] locking principle: `k_eff = ⟨D_s φ⟩_w`. -/
noncomputable def keff {N : ℕ} (coupling : ℝ) (w k A : Fin N → ℝ) : ℝ :=
  wavg w (covGrad coupling k A)

/-! ## [RCA] Recursive-activation trichotomy -/

/-- [RCA] Theorem 1: expected activation under recursion factor `R_ψ`: `E[A_t] = R_ψ^t A₀`. -/
noncomputable def expectedActivation (R A₀ : ℝ) (t : ℕ) : ℝ := R ^ t * A₀

end ReyesPub
