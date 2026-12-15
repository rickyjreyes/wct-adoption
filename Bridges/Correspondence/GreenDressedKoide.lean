import Mathlib
import WCT.Registry
import WCT.Pinned.R14Koide
import External.Mass.CompactCycleKoideSource
import Bridges.Correspondence.KoideFlavon

/-! # Correspondence bridges: K. Shulga, arXiv 2605.10245, "Charged-Lepton Koide Geometry from
a Green-Dressed Compact Family Cycle" (accepted manuscript, J. Phys. G 53, 105001 (2026);
inventory: physics rank 7)

Item record: `Correspondence/papers/arXiv.2605.10245.json`. The source read is the latest
arXiv TeX (`lepton_prd_revision_clean.tex`, dated 2026-10-05); equations are cited by their
TeX labels. The Green sum, the shift determinant and the angle selection are already formalised
in `External.Mass.CompactCycleKoideSource` and are reused, not duplicated.

Reyes items: KO (2025-12-10) as `ReleaseProofs.R14`; LCF (2026-03-10) as
`WCT.Registry.sampledProfile` and `WCT.Registry.koideCircleMass`. -/

noncomputable section

namespace Bridges.Correspondence.GreenDressedKoide

open WCT.Registry ReleaseProofs.R14 Complex

/-! ## §I and §II: Koide ratio, antiperiodic doublet -/

/-- `eq:Koide`: the Koide ratio of a mass triplet. -/
def koideQ (m1 m2 m3 : ℝ) : ℝ :=
  (m1 + m2 + m3) / (Real.sqrt m1 + Real.sqrt m2 + Real.sqrt m3) ^ 2

/-- I02 bridge (EXACT with KO eq. (1)): for nonnegative masses, `eq:Koide` is
`koideFromRoots` of the square-root masses. -/
theorem koideQ_eq_r14 (m1 m2 m3 : ℝ) (h1 : 0 ≤ m1) (h2 : 0 ≤ m2) (h3 : 0 ≤ m3) :
    koideQ m1 m2 m3 = koideFromRoots (Real.sqrt m1) (Real.sqrt m2) (Real.sqrt m3) := by
  unfold koideQ koideFromRoots
  rw [Real.sq_sqrt h1, Real.sq_sqrt h2, Real.sq_sqrt h3]

/-- §I, Foot: `cos²` of the angle between `z` and `d̂ = (1,1,1)/√3`, `(z·d̂)²/|z|²`. -/
def footCosSq (x y z : ℝ) : ℝ := ((x + y + z) / Real.sqrt 3) ^ 2 / (x ^ 2 + y ^ 2 + z ^ 2)

/-- I03: Foot's angle is the R14 `angleCosSquared` (KO eq. (2) normalisation). -/
theorem footCosSq_eq_r14 (x y z : ℝ) : footCosSq x y z = angleCosSquared x y z := by
  unfold footCosSq angleCosSquared
  rw [div_pow, Real.sq_sqrt (by norm_num), div_div]

/-- I03 bridge (EQUIVALENT with KO eq. (2)): `Q = 2/3` iff Foot's angle is `π/4`
(`cos² = 1/2`), via R14 `Q · cos²θ = 1/3`. -/
theorem koide_iff_foot (x y z : ℝ) (hs : x + y + z ≠ 0) (hn : x ^ 2 + y ^ 2 + z ^ 2 ≠ 0) :
    koideFromRoots x y z = 2 / 3 ↔ footCosSq x y z = 1 / 2 := by
  rw [footCosSq_eq_r14]
  have h := koide_geometric_invariant x y z hs hn
  constructor
  · intro h1; rw [h1] at h; linarith
  · intro h2; rw [h2] at h; linarith

/-- `eq:antiperiodic`, `eq:lowestdoublet`: `ξ₊(φ) = e^{iφ/2}` changes sign after one turn. -/
theorem antiperiodic_mode (φ : ℝ) :
    Complex.exp (((φ + 2 * Real.pi) / 2 : ℝ) * I) = -Complex.exp (((φ / 2 : ℝ)) * I) := by
  rw [show (((φ + 2 * Real.pi) / 2 : ℝ) : ℂ) * I = ((φ / 2 : ℝ) : ℂ) * I + Real.pi * I by
    push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- `eq:sym2basis`: the symmetric products `ξ₊² = e^{iφ}`, `ξ₊ξ₋ = 1`, `ξ₋² = e^{−iφ}` are
periodic. -/
theorem sym_square (φ : ℝ) :
    Complex.exp (((φ / 2 : ℝ)) * I) ^ 2 = Complex.exp ((φ : ℂ) * I) ∧
      Complex.exp (((φ / 2 : ℝ)) * I) * Complex.exp (((-φ / 2 : ℝ)) * I) = 1 ∧
      Complex.exp (((-φ / 2 : ℝ)) * I) ^ 2 = Complex.exp (-(φ : ℂ) * I) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (((φ / 2 : ℝ) : ℂ) * I) = (φ : ℂ) * I by push_cast; ring]
  · rw [← Complex.exp_add,
      show ((φ / 2 : ℝ) : ℂ) * I + ((-φ / 2 : ℝ) : ℂ) * I = 0 by push_cast; ring,
      Complex.exp_zero]
  · rw [← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (((-φ / 2 : ℝ) : ℂ) * I) = -(φ : ℂ) * I by push_cast; ring]

/-! ## §III–IV: order parameter, coherent rank one, self-dual cone -/

/-- `eq:Zphi`: the real family form factor `Z(φ) = s + 2|d| cos(φ + θ)`, with `r = |d|`. -/
def formFactor (s r θ φ : ℝ) : ℝ := s + 2 * r * Real.cos (φ + θ)

/-- `eq:Qmatrix`: the branch-real sign-bilinear order parameter `[[d, s/√2], [s/√2, d*]]`. -/
def orderParam (s : ℝ) (d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![d, (s : ℂ) / (Real.sqrt 2 : ℂ); (s : ℂ) / (Real.sqrt 2 : ℂ), starRingEnd ℂ d]

/-- `eq:det-Q-sd`: `det Q = |d|² − s²/2`. -/
theorem det_orderParam (s : ℝ) (d : ℂ) :
    (orderParam s d).det = (normSq d : ℂ) - (s : ℂ) ^ 2 / 2 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [orderParam, Matrix.det_fin_two_of, mul_conj, div_mul_div_comm, ← pow_two, ← pow_two, h2]

/-- `eq:rank-one-condition` ⇔ `eq:selfdual-condition`: `det Q = 0 ⇔ s² = 2|d|²`. -/
theorem rank_one_iff_self_dual (s : ℝ) (d : ℂ) :
    (orderParam s d).det = 0 ↔ s ^ 2 = 2 * normSq d := by
  rw [det_orderParam, sub_eq_zero,
    show ((s : ℂ)) ^ 2 / 2 = ((s ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring, ofReal_inj]
  constructor <;> intro h <;> linarith

/-- `eq:branch-reality-spinor`–`eq:branch-real-s-d`: the coherent square of a branch-real spinor
`(q₊, q₊*)` has `d = q₊²`, `s = √2|q₊|²`, and satisfies the self-dual condition. -/
theorem branch_real_self_dual (q : ℂ) :
    (Real.sqrt 2 * normSq q) ^ 2 = 2 * normSq (q ^ 2) := by
  rw [map_pow, mul_pow, Real.sq_sqrt (by norm_num)]

/-- Hence the branch-real coherent square has rank one. -/
theorem branch_real_rank_one (q : ℂ) :
    (orderParam (Real.sqrt 2 * normSq q) (q ^ 2)).det = 0 :=
  (rank_one_iff_self_dual _ _).mpr (branch_real_self_dual q)

/-! ## Bridges to LCF (sampled profile and Koide-circle family) -/

/-- `eq:three-sampling-points`, I06 bridge (EXACT with LCF eq. (60)): the sample
`Z(2πa/3)` is the LCF sampled profile with `a = s`, `b = 2|d|`, `δ = θ`. -/
theorem formFactor_sample_is_lcf (s r θ : ℝ) (a : ℕ) :
    formFactor s r θ (2 * Real.pi * a / 3) = sampledProfile s (2 * r) θ a := by
  unfold formFactor sampledProfile
  rw [add_comm (2 * Real.pi * a / 3) θ]

/-- `eq:general-selfdual-spectrum`, I10 bridge (EXACT with LCF eqs. (78)/(83)):
`m_a = M[1 + √2 cos(2πa/3 + θ)]²` is the LCF family `μ(1 + √2 cos(δ + 2πj/3))²`. -/
theorem selfdual_spectrum_is_koide_circle (M θ : ℝ) (a : ℕ) :
    M * (1 + Real.sqrt 2 * Real.cos (2 * Real.pi * a / 3 + θ)) ^ 2 = koideCircleMass M θ a := by
  unfold koideCircleMass
  rw [add_comm (2 * Real.pi * a / 3) θ]

/-- `eq:masses-from-Z-samples` with `eq:kappa-sqrt-two`: on the self-dual cone (`s > 0`,
`s² = 2|d|²`) the quadratic overlap masses `c Z(φ_a)²` are the LCF family with `μ = c s²`. -/
theorem masses_from_samples (c s r θ : ℝ) (hs : 0 < s) (hr : 0 ≤ r) (hsd : s ^ 2 = 2 * r ^ 2)
    (a : ℕ) :
    c * formFactor s r θ (2 * Real.pi * a / 3) ^ 2 = koideCircleMass (c * s ^ 2) θ a := by
  have h2r : 2 * r = Real.sqrt 2 * s := by
    have e : 2 * r = Real.sqrt ((2 * r) ^ 2) := (Real.sqrt_sq (by linarith)).symm
    rw [e, show (2 * r) ^ 2 = 2 * s ^ 2 by rw [hsd]; ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq hs.le]
  unfold formFactor koideCircleMass
  rw [h2r, add_comm (2 * Real.pi * a / 3) θ]
  ring

/-! ## `eq:C3-trig-identities`, `eq:sampled-vector-sums`, Appendix A -/

/-- `eq:C3-trig-identities` (first) applied to `x_a = 1 + β cos(θ + 2πa/3)`: `Σ x_a = 3`. -/
theorem c3_sum (β θ : ℝ) :
    (1 + β * Real.cos θ) + (1 + β * Real.cos (θ + 2 * Real.pi / 3)) +
      (1 + β * Real.cos (θ + 4 * Real.pi / 3)) = 3 := by
  rw [KoideFlavon.cos_add_two_pi_div_three, KoideFlavon.cos_add_four_pi_div_three]; ring

/-- `eq:C3-trig-identities` (second): `Σ x_a² = 3 + 3β²/2`; at `β = √2` this is `6`. -/
theorem c3_sumsq (β θ : ℝ) :
    (1 + β * Real.cos θ) ^ 2 + (1 + β * Real.cos (θ + 2 * Real.pi / 3)) ^ 2 +
      (1 + β * Real.cos (θ + 4 * Real.pi / 3)) ^ 2 = 3 + 3 * β ^ 2 / 2 := by
  rw [KoideFlavon.cos_add_two_pi_div_three, KoideFlavon.cos_add_four_pi_div_three]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (3 / 2 * β ^ 2) * Real.sin_sq_add_cos_sq θ +
    (β ^ 2 * Real.sin θ ^ 2 / 2) * h3

/-- Appendix A: `Q_ℓ = 1/3 + β²/6` for `x_a = 1 + β cos(2πa/3 + θ)` (positive branch). -/
theorem appendixA_Q (β θ : ℝ) :
    koideFromRoots (1 + β * Real.cos θ) (1 + β * Real.cos (θ + 2 * Real.pi / 3))
      (1 + β * Real.cos (θ + 4 * Real.pi / 3)) = 1 / 3 + β ^ 2 / 6 := by
  unfold koideFromRoots
  rw [c3_sumsq, c3_sum]; ring

/-- `eq:Koide-from-selfdual-samples`: at `β = √2`, `Q = 6/9 = 2/3`. -/
theorem selfdual_Q (θ : ℝ) :
    koideFromRoots (1 + Real.sqrt 2 * Real.cos θ)
      (1 + Real.sqrt 2 * Real.cos (θ + 2 * Real.pi / 3))
      (1 + Real.sqrt 2 * Real.cos (θ + 4 * Real.pi / 3)) = 2 / 3 := by
  rw [appendixA_Q, Real.sq_sqrt (by norm_num)]; norm_num

/-- I17 bridge (EQUIVALENT with KO eqs. (42)–(45) and KO eq. (29)): the external deformed
Koide ratio `1/3 + β²/6` is the KO spin-harmonic ratio `Q(s) = (2s+1)/(6s)` under the
bijection `s = 1/β²` (`β > 0 ↔ s > 0`). -/
theorem appendixA_is_harmonicQ (β : ℝ) (hβ : β ≠ 0) :
    1 / 3 + β ^ 2 / 6 = harmonicQ (1 / β ^ 2) := by
  unfold harmonicQ
  have hb : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  first | (field_simp; done) | (field_simp; ring)

/-- Under the same map, the KO curvature harmonic `K(s)² = 2s/(2s+1)` equals Foot's
`cos²θ = 1/(3Q) = 2/(2 + β²)`. -/
theorem foot_cos_sq_is_harmonicK2 (β : ℝ) (hβ : β ≠ 0) :
    1 / (3 * (1 / 3 + β ^ 2 / 6)) = harmonicK2 (1 / β ^ 2) := by
  unfold harmonicK2
  have hb : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  have h1 : 3 * (1 / 3 + β ^ 2 / 6) ≠ 0 := by positivity
  have h2 : 2 * (1 / β ^ 2) + 1 ≠ 0 := by positivity
  first | (field_simp; done) | (field_simp; ring)

/-- The self-dual cone `β = √2` corresponds to the KO spin label `s = 1/2`, and only it. -/
theorem selfdual_iff_spin_half (β : ℝ) (hβ : 0 < β) : 1 / β ^ 2 = 1 / 2 ↔ β = Real.sqrt 2 := by
  constructor
  · intro h
    have hb : β ^ 2 = 2 := by
      have hb0 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ.ne'
      field_simp at h; linarith
    rw [← hb, Real.sqrt_sq hβ.le]
  · intro h; rw [h, Real.sq_sqrt (by norm_num)]

/-- Appendix A: with `s² = 2|d|²(1+η)`, `β² = 2/(1+η)` and
`Q_ℓ = 2/3 − η/3 + η²/(3(1+η))` exactly (the paper keeps `2/3 − η/3 + O(η²)`). -/
theorem appendixA_eta (η : ℝ) (hη : 1 + η ≠ 0) :
    1 / 3 + (2 / (1 + η)) / 6 = 2 / 3 - η / 3 + η ^ 2 / (3 * (1 + η)) := by
  first | (field_simp; done) | (field_simp; ring)

/-- Appendix A: the deformation parameter maps to the KO spin label as `s = (1+η)/2`. -/
theorem appendixA_eta_spin (η : ℝ) (hη : 0 < 1 + η) :
    1 / (2 / (1 + η)) = (1 + η) / 2 := by
  have : (1 + η) ≠ 0 := hη.ne'
  first | (field_simp; done) | (field_simp; ring)

/-- I07 bridge (EQUIVALENT with LCF eqs. (61)–(62), (70)): for `s ≠ 0` the three samples
`s + 2r cos(θ + 2πa/3)` satisfy Koide `Q = 2/3` iff the self-dual condition `s² = 2r²` holds. -/
theorem selfdual_iff_koide (s r θ : ℝ) (hs : s ≠ 0) :
    koideFromRoots (s + 2 * r * Real.cos θ) (s + 2 * r * Real.cos (θ + 2 * Real.pi / 3))
        (s + 2 * r * Real.cos (θ + 4 * Real.pi / 3)) = 2 / 3 ↔ s ^ 2 = 2 * r ^ 2 := by
  have hsum : (s + 2 * r * Real.cos θ) + (s + 2 * r * Real.cos (θ + 2 * Real.pi / 3)) +
      (s + 2 * r * Real.cos (θ + 4 * Real.pi / 3)) = 3 * s := by
    rw [KoideFlavon.cos_add_two_pi_div_three, KoideFlavon.cos_add_four_pi_div_three]; ring
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : (s + 2 * r * Real.cos θ) ^ 2 + (s + 2 * r * Real.cos (θ + 2 * Real.pi / 3)) ^ 2 +
      (s + 2 * r * Real.cos (θ + 4 * Real.pi / 3)) ^ 2 = 3 * s ^ 2 + 6 * r ^ 2 := by
    rw [KoideFlavon.cos_add_two_pi_div_three, KoideFlavon.cos_add_four_pi_div_three]
    linear_combination (6 * r ^ 2) * Real.sin_sq_add_cos_sq θ + (2 * r ^ 2 * Real.sin θ ^ 2) * h3
  unfold koideFromRoots
  rw [hsq, hsum]
  have h9 : (3 * s) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (by norm_num) hs)
  rw [div_eq_iff h9]
  constructor <;> intro h <;> linarith

end Bridges.Correspondence.GreenDressedKoide
