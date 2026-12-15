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
