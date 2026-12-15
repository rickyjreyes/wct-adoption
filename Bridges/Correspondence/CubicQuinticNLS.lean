import Mathlib
import WCT.Registry

/-! # Correspondence bridges: Zhang, Wang, Zhu, arXiv 2511.00471 v1, "Monotonicity Conjectures
and Sharp Stability for Solitons of the Cubic-Quintic NLS on ℝ³" (inventory: physics rank 147)

Item record: `Correspondence/papers/arXiv.2511.00471.json`. External objects are written in
terms of the scalar functionals `K = ∫|∇u|²`, `M = ∫|u|²`, `Q = ∫|u|⁴`, `S = ∫|u|⁶` of
eqs. (1.6), (1.7), (1.11), (1.17) and Propositions 2.1–2.3. Reyes objects: D4:H
(`WCT.Registry.d4Energy`), D4:lower (`d4_potential_square`), D4:dilation (`d4DilationPoly`,
`d4Stationarity`), D4:eq (`d4Symbol`). -/

noncomputable section

namespace Bridges.Correspondence.CubicQuinticNLS

open WCT.Registry

/-- Eq. (1.7): `E(u) = ∫ ½|∇u|² − ¼|u|⁴ + ⅙|u|⁶`. -/
def cqEnergy (K Q S : ℝ) : ℝ := K / 2 - Q / 4 + S / 6

/-- Eq. (1.17): Pohozaev functional `V(u) = ∫ |∇u|² + |u|⁶ − ¾|u|⁴`. -/
def pohozaevV (K Q S : ℝ) : ℝ := K + S - 3 / 4 * Q

/-- The potential part of (1.7) is the D4:H potential `−(β/2)Q + (γ/3)S` with `β = γ = 1/2`. -/
theorem cq_potential_is_d4 (k K Q S : ℝ) :
    cqEnergy K Q S - K / 2 = d4Energy k (1 / 2) (1 / 2) 0 0 0 Q S := by
  unfold cqEnergy d4Energy; ring

/-- Obstruction: the kinetic parts differ. The symbol `|ξ|²` of `−Δ` (eq. (1.2)) is not the
D4 symbol `(k² − |ξ|²)²` for any `k`. -/
theorem no_d4_symbol : ¬ ∃ k : ℝ, ∀ y : ℝ, y = d4Symbol k y := by
  rintro ⟨k, hk⟩
  have h0 := hk 0
  have h2 := hk 2
  unfold d4Symbol at h0 h2
  have h00 : (k ^ 2) ^ 2 = 0 := by rw [sub_zero] at h0; exact h0.symm
  have hk2 : k ^ 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp h00
  rw [hk2] at h2
  norm_num at h2

/-- Eq. (1.3) (Berestycki–Lions window): with `r = u²`, the reduced potential
`ω r/2 − r²/4 + r³/6` takes a negative value for some `r > 0` iff `ω < 3/16`. The proof is the
D4:lower completed square at `β = γ = 1/2`, whose constant is `3β²/(16γ) = 3/32 = (3/16)/2`. -/
theorem bl_window_via_d4 (ω : ℝ) :
    (∃ r > 0, ω / 2 * r - r ^ 2 / 4 + r ^ 3 / 6 < 0) ↔ ω < 3 / 16 := by
  constructor
  · rintro ⟨r, hr, h⟩
    have hsq := d4_potential_square (1 / 2) (1 / 2) r (by norm_num)
    by_contra hc
    push_neg at hc
    have h1 : 0 ≤ 1 / 2 / 3 * r * (r - 3 * (1 / 2) / (4 * (1 / 2))) ^ 2 := by positivity
    have h2 : 0 ≤ (ω / 2 - 3 / 32) * r := mul_nonneg (by linarith) hr.le
    nlinarith
  · intro hω
    refine ⟨3 / 4, by norm_num, ?_⟩
    nlinarith

/-- Eq. (1.17): `V` is the derivative at `λ = 1` of the energy along the mass-preserving
dilation `u_λ = λ^{3/2}u(λx)` on ℝ³, `E(u_λ) = ½λ²K − ¼λ³Q + ⅙λ⁶S`. -/
theorem pohozaev_is_dilation_derivative (K Q S : ℝ) :
    HasDerivAt (fun l : ℝ => K / 2 * l ^ 2 - Q / 4 * l ^ 3 + S / 6 * l ^ 6)
      (pohozaevV K Q S) 1 := by
  have h := (((hasDerivAt_pow 2 (1 : ℝ)).const_mul (K / 2)).sub
    ((hasDerivAt_pow 3 (1 : ℝ)).const_mul (Q / 4))).add
    ((hasDerivAt_pow 6 (1 : ℝ)).const_mul (S / 6))
  convert h using 1 <;>
    first
      | rfl
      | (unfold pohozaevV; norm_num; done)
      | (unfold pohozaevV; norm_num; ring)
      | (unfold pohozaevV; ring)

/-- D4:dilation, same construction: along `u_λ = λu(λx)` on ℝ², `H = P z² − B z + k⁴M` with
`z = λ²`, so `dH/dλ` at `λ = 1` is `4P − 2B`, which is `4 · d4Stationarity` for
`P = D + γS/3`, `B = 2k²K + βQ/2`. -/
theorem d4_dilation_derivative (k β γ M D K Q S : ℝ) :
    HasDerivAt (fun l : ℝ => d4DilationPoly (D + γ * S / 3) (2 * k ^ 2 * K + β * Q / 2) k M (l ^ 2))
      (4 * d4Stationarity k β γ D K Q S) 1 := by
  have h := (((hasDerivAt_pow 4 (1 : ℝ)).const_mul (D + γ * S / 3)).sub
    ((hasDerivAt_pow 2 (1 : ℝ)).const_mul (2 * k ^ 2 * K + β * Q / 2))).add
    (hasDerivAt_const (1 : ℝ) (k ^ 4 * M))
  convert h using 1 <;>
    first
      | rfl
      | (funext l; unfold d4DilationPoly; ring)
      | (unfold d4Stationarity; norm_num; done)
      | (unfold d4Stationarity; norm_num; ring)
      | (unfold d4Stationarity; ring)

/-- Proposition 2.1 (III) ⇒ Proposition 2.2 (I): from the Nehari identity
`K + ωM + S − Q = 0` and the Pohozaev identity `K/3 + S/3 − Q/4 = 0`, with `β = S/K`,
`E = (1 − β)K/6` and `M = (1 + β)K/(3ω)`. -/
theorem prop22_from_identities (K M Q S ω : ℝ) (hK : K ≠ 0) (hω : ω ≠ 0)
    (hN : K + ω * M + S - Q = 0) (hP : K / 3 + S / 3 - Q / 4 = 0) :
    cqEnergy K Q S = (1 - S / K) / 6 * K ∧ M = (S / K + 1) / (3 * ω) * K := by
  have hQ : Q = 4 * (K + S) / 3 := by linarith
  have hM : ω * M = (K + S) / 3 := by linarith
  constructor
  · unfold cqEnergy
    rw [hQ]
    first | (field_simp; done) | (field_simp; ring)
  · have hM' : M = (K + S) / (3 * ω) := by
      rw [eq_div_iff (mul_ne_zero three_ne_zero hω)]
      linear_combination 3 * hM
    rw [hM']
    first | (field_simp; done) | (field_simp; ring)

/-- The Pohozaev identity of Proposition 2.1 (III) is `V(P_ω) = 0` scaled by `1/3`. -/
theorem prop21_pohozaev_is_V (K Q S : ℝ) : K / 3 + S / 3 - Q / 4 = pohozaevV K Q S / 3 := by
  unfold pohozaevV; ring

/-- Proposition 2.3 / eq. (1.12): for `u = aP(λx)` on ℝ³, `β(u) = a⁴λ⁻²β` and
`V(u) = a²λ⁻¹K·(1 + a⁴λ⁻²β − a²λ⁻²(1+β))` (using `Q = 4K(1+β)/3`). With
`a² = (1+β)/(4β)` and `λ² = 9(1+β)²/(48β)` (i.e. `λ = 3(1+β)/(4√(3β))`): `β(R_ω) = 1/3` and
`V(R_ω) = 0`. -/
theorem rescaled_constraints (β a2 L : ℝ) (hβ : 0 < β) (ha : a2 = (1 + β) / (4 * β))
    (hL : L = 9 * (1 + β) ^ 2 / (48 * β)) :
    a2 ^ 2 / L * β = 1 / 3 ∧ 1 + a2 ^ 2 / L * β - a2 / L * (1 + β) = 0 := by
  have hβ0 : β ≠ 0 := hβ.ne'
  have h1 : (1 + β) ≠ 0 := by linarith
  subst ha hL
  constructor
  · first | (field_simp; done) | (field_simp; ring)
  · first | (field_simp; done) | (field_simp; ring)

end Bridges.Correspondence.CubicQuinticNLS
