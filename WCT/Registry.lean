import Mathlib
import WCT.Formalized.LoopLocking

/-! # Reyes corpus: transcriptions used as correspondence targets

Each definition transcribes one Reyes corpus item verbatim, in the item's own variables.
Registry items are cited by their canonical id in
`rickyjreyes/geometry_of_resonance/WCT_FULL_EQUATION_LIST_CORRECTED.md` (revision 2.0,
2026-06-27). Paper items are cited by paper code and equation number, as listed in
`Correspondence/reyes_paper_items.json`.

These declarations are the Reyes side of the bridge theorems in `Bridges/Correspondence/`.
They are not external mathematics. -/

namespace WCT.Registry

/-- E1A: curvature-rate density `σ_dens = κ² + τ²`. -/
def sigmaDens (κ τ : ℝ) : ℝ := κ ^ 2 + τ ^ 2

/-- E1B: curvature spectral rate `σ = √(κ² + τ²)`. -/
noncomputable def sigma (κ τ : ℝ) : ℝ := Real.sqrt (κ ^ 2 + τ ^ 2)

/-- E6: `m = (ħ/c) k_eff`. -/
noncomputable def restMass (hbar c k : ℝ) : ℝ := hbar / c * k

/-- CLE9: `R = 1/σ⋆`. -/
noncomputable def lockRadius (σs : ℝ) : ℝ := 1 / σs

/-- E49 hypothesis: the gapped mode frequency `ω_j² = c² λ_j + Δ⋆_ω`. -/
def gapOmegaSq (c lam Δ : ℝ) : ℝ := c ^ 2 * lam + Δ

/-- E49 comparison relation: `ω² = c²k² + m²c⁴/ħ²`. -/
noncomputable def kgOmegaSq (hbar c k2 m : ℝ) : ℝ := c ^ 2 * k2 + m ^ 2 * c ^ 4 / hbar ^ 2

/-- E49: if the two dispersion laws agree on every mode, then `m_eff² = ħ² Δ⋆_ω / c⁴`.
Both directions are proved. -/
theorem e49_mass_gap (hbar c Δ m : ℝ) (hh : hbar ≠ 0) (hc : c ≠ 0) :
    (∀ lam : ℝ, gapOmegaSq c lam Δ = kgOmegaSq hbar c lam m) ↔ m ^ 2 = hbar ^ 2 / c ^ 4 * Δ := by
  unfold gapOmegaSq kgOmegaSq
  constructor
  · intro h
    have h0 := h 0
    simp only [mul_zero, zero_add] at h0
    rw [h0]
    first | (field_simp; done) | (field_simp; ring)
  · intro h lam
    rw [h]
    first | (field_simp; done) | (field_simp; ring)

/-- E58: band-selective Green kernel, as a function of `y = |k|²`. -/
noncomputable def bandGreen (r a ks2 y : ℝ) : ℝ := 1 / (r + a * (y - ks2) ^ 2)

/-- M6A / M7: the linear term `c₁(Δ + σ²)`. Its Fourier symbol at `y = |k|²` is
`c₁(σ² − y)`. -/
def m6aHelmholtzSymbol (c1 σ y : ℝ) : ℝ := c1 * (σ ^ 2 - y)

/-- Rest Energy paper (RE, Reyes 2025), eqs. (3.8)/(3.10): the gauge- and spin-covariant phase
gradient `D_s φ = ∂_s φ − (q/ħ) A_μ t^μ − s Ω_μ t^μ`. -/
noncomputable def covDeriv (q hbar A s Ω dφ : ℝ) : ℝ := dφ - q / hbar * A - s * Ω

/-- RE eq. (3.11): integrand of the covariant line action, `w (D_s φ − σ)²`. -/
noncomputable def covDensity (w q hbar A s Ω σ dφ : ℝ) : ℝ :=
  w * (covDeriv q hbar A s Ω dφ - σ) ^ 2

/-- RE Corollary 8 / eq. (F.1): the covariant minimiser is the E4 minimiser for the shifted
rate `σ̃ = σ + (q/ħ)A_s + s ω_s`. In the discrete loop model of `LoopLocking` this reads
`g_i = σ̃_i + α/w_i`. -/
noncomputable def covLockedGradient {N : ℕ} (w σ Ω : Fin N → ℝ) (s : ℝ) (n : ℤ) (i : Fin N) : ℝ :=
  WCT.Formalized.LoopLocking.lockedGradient w (fun j => σ j + s * Ω j) n i

/-- E11: the phase winding `(1/2π)∮∇θ` is an integer exactly when the phase factor
`e^{iθ}` returns to its starting value. With `θ₀, θ₁` the endpoint values of a continuous lift
of the phase along the loop, `∮∇θ = θ₁ − θ₀`. -/
theorem e11_winding_integer (θ0 θ1 : ℝ) :
    Complex.exp (θ1 * Complex.I) = Complex.exp (θ0 * Complex.I) ↔
      ∃ n : ℤ, θ1 - θ0 = 2 * Real.pi * n := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h := congrArg Complex.im hn
    simp at h
    linear_combination h
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h' : θ1 = θ0 + 2 * Real.pi * n := by linarith
    rw [h']; push_cast; ring

/-- LCF (Reyes, "Logarithmic Curvature Flow, Filament Localization, and the Geometric Origin of
the Lepton Mass Spectrum", 2026-03-10), eqs. (55)–(56) and (59)–(60): the periodic profile
`a + b cos(δ + 2πj/3)` sampled at three equally spaced phases. -/
noncomputable def sampledProfile (a b δ : ℝ) (j : ℕ) : ℝ :=
  a + b * Real.cos (δ + 2 * Real.pi * j / 3)

/-- LCF eqs. (78)/(83): the two-parameter Koide-saturated family
`m_j = μ (1 + √2 cos(δ + 2πj/3))²`. -/
noncomputable def koideCircleMass (μ δ : ℝ) (j : ℕ) : ℝ :=
  μ * (1 + Real.sqrt 2 * Real.cos (δ + 2 * Real.pi * j / 3)) ^ 2

/-- M7, pointwise right-hand side. `lap`, `shOp` and `rterm` stand for the values of `Δψ`,
`(Δ + k⋆²)²ψ` and `R^{−(2+n/p)}` at the point; `ncurv` is the value of `𝒩_curv[ψ]` and `ξ` the
noise sample:
`∂_tψ = 𝒩 + g|ψ|²ψ + c₁(Δ + σ²)ψ − c₂(Δ + k⋆²)²ψ + i c₃ m ψ + c₄ R^{−(2+n/p)} ψ + η ψ ξ`.
The registry requires `c₂ > 0`. -/
def m7Rhs (ncurv g c1 c2 c3 c4 σ m rterm η ξ ψ lap shOp : ℂ) : ℂ :=
  ncurv + g * (Complex.normSq ψ : ℂ) * ψ + c1 * (lap + σ ^ 2 * ψ) - c2 * shOp +
    Complex.I * c3 * m * ψ + c4 * rterm * ψ + η * ψ * ξ

/-- RE App. H–I, eq. (I.1): holonomy index `θ = ℓ + Φ/Φ₀ + sΓ_s` and locked momentum
`P = ħ k_eff = ħ θ/R` on a ring of radius `R`. -/
noncomputable def holonomyIndex (l Φ Φ0 s Γ : ℝ) : ℝ := l + Φ / Φ0 + s * Γ

noncomputable def reMomentum (hbar θ R : ℝ) : ℝ := hbar * (θ / R)

/-- CM5, homogeneous Fourier symbol of `δ̈ + c_s²k²δ = −k²Φ` for `δ ∝ e^{−iωt}`:
`−ω² + c_s²k²`. -/
def cm5Symbol (cs k ω : ℝ) : ℝ := -ω ^ 2 + cs ^ 2 * k ^ 2

/-! ### Solenoidal paper (SOL): Reyes, "Emergence of Effective Mass: Solenoidal Topology of
Vibrational Energy", in-text date 2025-10-27, first commit 2025-05-05 (geometry_of_resonance
2aef070). -/

/-- SOL App. B, eqs. (4)–(7): the Frenet–Serret equations `T' = κN`, `N' = −κT + τB`,
`B' = −τN`, stated for a frame of vector functions of arc length. -/
def frenetSerret {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T N B : ℝ → E) (κ τ : ℝ → ℝ) : Prop :=
  ∀ s, HasDerivAt T (κ s • N s) s ∧ HasDerivAt N ((-κ s) • T s + τ s • B s) s ∧
    HasDerivAt B ((-τ s) • N s) s

/-- SOL App. A.1, Step 2: helix `γ(φ) = (r cos φ, r sin φ, bφ)`, `b = p/2π`:
`κ = r/(r² + b²)`, `τ = b/(r² + b²)`, `L_turn = 2π√(r² + b²)`. -/
noncomputable def helixKappa (r b : ℝ) : ℝ := r / (r ^ 2 + b ^ 2)
noncomputable def helixTau (r b : ℝ) : ℝ := b / (r ^ 2 + b ^ 2)
noncomputable def helixTurnLength (r b : ℝ) : ℝ := 2 * Real.pi * Real.sqrt (r ^ 2 + b ^ 2)

/-- SOL App. B.2, eq. (12): the Frenet frame twist angle `Θ(s) = ∫₀ˢ τ(σ) dσ`. -/
noncomputable def twistAngle (τ : ℝ → ℝ) (s : ℝ) : ℝ := ∫ σ in (0 : ℝ)..s, τ σ

/-- SOL eq. (12) differentiated: for continuous torsion, `Θ' = τ`. -/
theorem twistAngle_hasDerivAt (τ : ℝ → ℝ) (hτ : Continuous τ) (s : ℝ) :
    HasDerivAt (twistAngle τ) (τ s) s :=
  (hτ.integral_hasStrictDerivAt 0 s).hasDerivAt

/-- SOL App. E: twist number of the Frenet ribbon, `Tw = (1/2π)∫₀ᴸ τ ds`, the twist term in
`Sl = Tw + Wr ∈ ℤ` (Călugăreanu–White–Fuller). -/
noncomputable def twistNumber (τ : ℝ → ℝ) (L : ℝ) : ℝ := (1 / (2 * Real.pi)) * twistAngle τ L

/-! ### PFF: Reyes, "Phase-Flux Field (PFF): Axiomatic Substrate for Wave Confinement Theory",
in-text 2025-11-11 (original release 2025-09-08), first commit 2025-11-14. -/

/-- PFF App. N: Wilczek–Zee connection of `N` near-degenerate confined modes `u_a`,
`A_ab(X) = i ∫ ū_a ∂_X u_b dx`. The mode inner product is passed as `ip`, and `du b X` is the
value of `∂_X u_b` at `X`. -/
def wzConnection {V : Type*} {n : ℕ} (ip : V → V → ℂ) (u du : Fin n → ℝ → V)
    (a b : Fin n) (X : ℝ) : ℂ :=
  Complex.I * ip (u a X) (du b X)

/-- PFF App. N, eq. (35): Fourier symbol of the covariant gradient `(∇_X − iA)a` on the
amplitude `a = e^{ikX} v`: `i(k v − A v)`. -/
noncomputable def pffCovSymbol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : ℂ) (v : Fin n → ℂ) : Fin n → ℂ :=
  fun i => Complex.I * (k * v i - A.mulVec v i)

/-! ### Band-pass registry items E12, E13 -/

/-- E12: growth rate `λ(k) = r + a|k|² − b|k|⁴` (registry: `a, b > 0`), written in `y = |k|²`
when needed. The coefficients are left general so that complexified instances can be
compared; the registry's sign conditions are stated separately wherever used. -/
def e12Rate {R : Type*} [CommRing R] (r a b k : R) : R := r + a * k ^ 2 - b * k ^ 4

/-- E13, pointwise right-hand side of `∂_tA = (r − aΔ − bΔ²)A − β|A|²A`; `lapA` and `bilapA`
are the values of `ΔA` and `Δ²A` at the point. -/
def e13Rhs (r a b β A lapA bilapA : ℂ) : ℂ :=
  r * A - a * lapA - b * bilapA - β * (Complex.normSq A : ℂ) * A

/-! ### D4 variational problem (geometry_of_resonance docs/d4_binding, 2026-10-23; frozen
review 2026-10-29) -/

/-- D4:eq, Fourier symbol of the linear part `(Δ + k²)²` on `e^{iξ·x}`: `(k² − |ξ|²)²`,
written in `y = |ξ|²`. -/
def d4Symbol (k y : ℝ) : ℝ := (k ^ 2 - y) ^ 2

/-- D4:eq, pointwise Euler–Lagrange residual `(Δ+k²)²u − β|u|²u + γ|u|⁴u − ωu`, with
`(Δ+k²)²u = Δ²u + 2k²Δu + k⁴u`; `lapU`, `bilapU` are the values of `Δu`, `Δ²u` at the point. -/
noncomputable def d4ELResidual (k β γ ω : ℝ) (u lapU bilapU : ℂ) : ℂ :=
  bilapU + 2 * k ^ 2 * lapU + k ^ 4 * u - β * (Complex.normSq u : ℂ) * u +
    γ * (Complex.normSq u : ℂ) ^ 2 * u - ω * u

/-- D4:H, the energy in terms of the scalar functionals: `H = D − 2k²K + k⁴M − (β/2)Q + (γ/3)S`. -/
noncomputable def d4Energy (k β γ M D K Q S : ℝ) : ℝ :=
  D - 2 * k ^ 2 * K + k ^ 4 * M - β / 2 * Q + γ / 3 * S

/-- D4:lower, the pointwise square completion
`−(β/2)r² + (γ/3)r³ = (γ/3)r(r − 3β/(4γ))² − (3β²/(16γ))r` for `γ ≠ 0`. -/
theorem d4_potential_square (β γ r : ℝ) (hγ : γ ≠ 0) :
    -(β / 2) * r ^ 2 + γ / 3 * r ^ 3 =
      γ / 3 * r * (r - 3 * β / (4 * γ)) ^ 2 - 3 * β ^ 2 / (16 * γ) * r := by
  first | (field_simp; done) | (field_simp; ring)

/-- D4:dilation, the scalar energy polynomial under mass-preserving dilation, `z = λ²`. -/
def d4DilationPoly (P B k M z : ℝ) : ℝ := P * z ^ 2 - B * z + k ^ 4 * M

/-- D4:dilation, eq. (3): the stationarity of the dilation polynomial at its minimizer,
`D − k²K − βQ/4 + γS/3 = 0` (written as the left-hand side). -/
noncomputable def d4Stationarity (k β γ D K Q S : ℝ) : ℝ := D - k ^ 2 * K - β * Q / 4 + γ * S / 3

/-- PFF §7 eq. (14): real Swift–Hohenberg reduction `∂_T w = μw − (∇² + k⋆²)²w − γ₃w³`,
pointwise, with `(∇² + k⋆²)²w = Δ²w + 2k⋆²Δw + k⋆⁴w`; `lapW`, `bilapW` the values of `Δw`, `Δ²w`. -/
def pffSHRhs (μ k γ3 w lapW bilapW : ℝ) : ℝ :=
  μ * w - (bilapW + 2 * k ^ 2 * lapW + k ^ 4 * w) - γ3 * w ^ 3

/-! ### HUB App. B (Hard Upper Bound on Spatial Dimensionality, in-text 2025-09-08; original
release 2025-08-13; first commit 2026-06-03 f925c77) -/

/-- HUB:B, the scaling exponents exactly as printed for `A_λ(x) = λ^η A(λx)`:
gradient `d − 2 + 2η`, bilaplacian `d − 4 + 2η`, nonlinear `d − (p+2)η`. -/
def hubStatedExponents (d p η : ℝ) : ℝ × ℝ × ℝ := (d - 2 + 2 * η, d - 4 + 2 * η, d - (p + 2) * η)

end WCT.Registry

