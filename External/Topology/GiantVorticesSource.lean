import Mathlib

/-! WCT-02 source layer: R. Boral, S. K. Sarkar, M. Edmonds, P. Muruganandam,
P. K. Mishra, "Emergence of giant vortices under nonlinear rotation with
attractive interactions in a toroidal condensate", arXiv:2607.19840v1
(PDF sha256 prefix 3c76d6fc; equations read from the rendered pages).

Thomas–Fermi layer of Sec. III, dimensionless units of eq. (9), with m = ħ = 1:
* eq. (11) TF energy density (the gradient term ∇n·A is dropped; it vanishes for
  radial n because A = Ω_eff ẑ × r is azimuthal, see `grad_radial_perp_azimuthal`);
* eq. (12) stationarity condition, the exact first-order coefficient of eq. (11);
* eq. (13) closed-form density: the root branch of eq. (12) that vanishes at turning points;
* eq. (14) turning points (n = 0) for V(r) = (r − r₀)²/2;
* eq. (16) the radius R* where R_in = R_out, obtained from eq. (14) and ∂μ/∂R = 0.

Finding: in eq. (16), for 0 ≤ Ω < 1 and ν ≠ 0, only the "+" sign gives R*² > 0
(`eq16_unique_positive_branch`); the printed "±" admits a spurious branch.
Not formalised: GP dynamics (eqs. 5–9), the normalisation eq. (15), the
Bogoliubov analysis (eqs. 18–29), and the numerics. -/

namespace External.Topology.GiantVorticesSource

/-- Eq. (11) integrand per unit area (TF limit), Ω_eff = Ω + C n/2, |A|² = r²Ω_eff². -/
noncomputable def tfDensity (ν r Ω C g V μ n : ℝ) : ℝ :=
  n * (ν^2/(2*r^2) - r^2*(Ω + C*n/2)^2/2 + V + g*n/2 - μ)

/-- Eq. (12), left side minus right side. -/
noncomputable def eq12 (ν r Ω C g V μ n : ℝ) : ℝ :=
  V - r^2/2*(Ω^2 + 2*Ω*C*n + 3/4*C^2*n^2 - ν^2/r^4) + g*n - μ

/-- Exact expansion: eq. (12) is the first-order coefficient of the eq. (11)
density in the density variation h (a complete Taylor expansion, no remainder). -/
theorem eq12_is_first_variation (ν r Ω C g V μ n h : ℝ) (hr : r ≠ 0) :
    tfDensity ν r Ω C g V μ (n + h) = tfDensity ν r Ω C g V μ n
      + h * eq12 ν r Ω C g V μ n
      + h^2 * (g/2 - r^2*Ω*C/2 - 3/8*r^2*C^2*n) - h^3 * (r^2*C^2/8) := by
  unfold tfDensity eq12
  field_simp
  ring

/-- A radial density gradient is orthogonal to the azimuthal vector potential. -/
theorem grad_radial_perp_azimuthal (x y f Ωe : ℝ) :
    (f*x) * (-Ωe*y) + (f*y) * (Ωe*x) = 0 := by ring

/-- G = g − Ω C r², W = V − ½(r²Ω² − ν²/r²) − μ, as in eq. (13). -/
noncomputable def coefG (r Ω C g : ℝ) : ℝ := g - Ω*C*r^2
noncomputable def coefW (ν r Ω V μ : ℝ) : ℝ := V - (r^2*Ω^2 - ν^2/r^2)/2 - μ

/-- Eq. (12) is the quadratic −(3/8) r² C² n² + G n + W = 0. -/
theorem eq12_quadratic (ν r Ω C g V μ n : ℝ) (hr : r ≠ 0) :
    eq12 ν r Ω C g V μ n = -(3/8)*r^2*C^2*n^2 + coefG r Ω C g * n + coefW ν r Ω V μ := by
  unfold eq12 coefG coefW
  field_simp
  ring

/-- Eq. (13) as printed. -/
noncomputable def eq13 (ν r Ω C g V μ : ℝ) : ℝ :=
  -4/(3*C^2*r^2) * (-(coefG r Ω C g)
    + Real.sqrt ((coefG r Ω C g)^2 + 3*C^2*r^2/2 * coefW ν r Ω V μ))

/-- Algebraic core of eq. (13): if D n = −4(−G + s) with D = 3C²r² and
s² = G² + (D/2) W, then n solves −(3/8) r² C² n² + G n + W = 0. -/
theorem quadratic_root_core (G W C r s n : ℝ) (hD : 3*C^2*r^2 ≠ 0)
    (hs : s^2 = G^2 + 3*C^2*r^2/2 * W) (hn : 3*C^2*r^2 * n = -4*(-G + s)) :
    -(3/8)*r^2*C^2*n^2 + G*n + W = 0 := by
  have h : 3*C^2*r^2 * (-(3/8)*r^2*C^2*n^2 + G*n + W) = 0 := by
    linear_combination (-(3*C^2*r^2*n + 4*(-G + s))/8 + (-G + s) + G) * hn - 2 * hs
  rcases mul_eq_zero.mp h with h0 | h0
  · exact absurd h0 hD
  · exact h0

/-- Eq. (13) solves eq. (12) whenever the discriminant is nonnegative. -/
theorem eq13_solves_eq12 (ν r Ω C g V μ : ℝ) (hr : r ≠ 0) (hC : C ≠ 0)
    (hdisc : 0 ≤ (coefG r Ω C g)^2 + 3*C^2*r^2/2 * coefW ν r Ω V μ) :
    eq12 ν r Ω C g V μ (eq13 ν r Ω C g V μ) = 0 := by
  rw [eq12_quadratic _ _ _ _ _ _ _ _ hr]
  have hD : 3*C^2*r^2 ≠ 0 := mul_ne_zero (mul_ne_zero three_ne_zero (pow_ne_zero 2 hC)) (pow_ne_zero 2 hr)
  apply quadratic_root_core _ _ C r
    (Real.sqrt ((coefG r Ω C g)^2 + 3*C^2*r^2/2 * coefW ν r Ω V μ)) _ hD
    (Real.sq_sqrt hdisc)
  unfold eq13
  field_simp
  ring

/-- At a turning point (W = 0) with G > 0, eq. (13) gives zero density. -/
theorem eq13_vanishes_at_turning_point (ν r Ω C g V μ : ℝ)
    (hG : 0 < coefG r Ω C g) (hW : coefW ν r Ω V μ = 0) :
    eq13 ν r Ω C g V μ = 0 := by
  unfold eq13
  rw [hW, mul_zero, add_zero, Real.sqrt_sq hG.le]
  ring

/-- The other root branch does not vanish at turning points (C ≠ 0, r ≠ 0, G > 0). -/
theorem other_branch_nonvanishing (r Ω C g : ℝ) (hr : r ≠ 0) (hC : C ≠ 0)
    (hG : 0 < coefG r Ω C g) :
    -4/(3*C^2*r^2) * (-(coefG r Ω C g) - Real.sqrt ((coefG r Ω C g)^2 + 3*C^2*r^2/2 * 0)) ≠ 0 := by
  rw [mul_zero, add_zero, Real.sqrt_sq hG.le]
  have hd : 3*C^2*r^2 ≠ 0 := mul_ne_zero (mul_ne_zero three_ne_zero (pow_ne_zero 2 hC)) (pow_ne_zero 2 hr)
  intro h
  rcases mul_eq_zero.mp h with h0 | h0
  · rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · norm_num at h0
    · exact hd h0
  · linarith

/-- Eq. (14): with V = (r − r₀)²/2, W is exactly the turning-point quartic, so the
density root vanishes iff eq. (14) holds. -/
theorem coefW_eq14 (ν R r0 Ω μ : ℝ) :
    coefW ν R Ω ((R - r0)^2/2) μ = ν^2/(2*R^2) + (R - r0)^2/2 - R^2*Ω^2/2 - μ := by
  unfold coefW
  ring

/-- Chemical potential at a turning point R, solved from eq. (14). -/
noncomputable def muTF (ν r0 Ω R : ℝ) : ℝ := ν^2/(2*R^2) + (R - r0)^2/2 - R^2*Ω^2/2

theorem muTF_hasDerivAt (ν r0 Ω R : ℝ) (hR : R ≠ 0) :
    HasDerivAt (muTF ν r0 Ω) (-ν^2/R^3 + (R - r0) - R*Ω^2) R := by
  have h1 : HasDerivAt (fun x : ℝ => (x^2)⁻¹) (-(2*R) / (R^2)^2) R := by
    have := (hasDerivAt_pow 2 R).inv (pow_ne_zero 2 hR)
    simpa using this
  have h2 : HasDerivAt (fun x : ℝ => (x - r0)^2) (2*(R - r0)) R := by
    have := ((hasDerivAt_id R).sub_const r0).pow 2
    simpa using this
  have h3 : HasDerivAt (fun x : ℝ => x^2) (2*R) R := by
    simpa using hasDerivAt_pow 2 R
  have h := ((h1.const_mul (ν^2/2)).add (h2.div_const 2)).sub ((h3.mul_const (Ω^2)).div_const 2)
  have hf : muTF ν r0 Ω = fun x => ν^2/2 * (x^2)⁻¹ + (x - r0)^2/2 - x^2*Ω^2/2 := by
    funext x; unfold muTF; ring
  rw [hf]
  convert h using 1
  field_simp
  ring

/-- Derivation of eq. (16): at R ≠ 0 with eq. (14) and ∂μ/∂R = 0, X = R² solves
(1 − Ω²) X² + (2μ − r₀²) X − 3ν² = 0. -/
theorem eq16_quadratic (ν r0 Ω μ R : ℝ) (hR : R ≠ 0)
    (h14 : ν^2/(2*R^2) + (R - r0)^2/2 - R^2*Ω^2/2 - μ = 0)
    (hstat : -ν^2/R^3 + (R - r0) - R*Ω^2 = 0) :
    (1 - Ω^2)*(R^2)^2 + (2*μ - r0^2)*R^2 - 3*ν^2 = 0 := by
  have k1 : 2*R^2*(ν^2/(2*R^2) + (R - r0)^2/2 - R^2*Ω^2/2 - μ)
      = ν^2 + R^2*(R - r0)^2 - R^4*Ω^2 - 2*μ*R^2 := by
    field_simp
    ring
  have k2 : R^3*(-ν^2/R^3 + (R - r0) - R*Ω^2) = -ν^2 + R^3*(R - r0) - R^4*Ω^2 := by
    field_simp
    ring
  rw [h14, mul_zero] at k1
  rw [hstat, mul_zero] at k2
  linear_combination k1 - 2*k2

/-- Generic positive-root lemma for a X² + b X − 3ν² = 0 with a > 0, ν ≠ 0. -/
theorem positive_root_unique (a b ν X : ℝ) (ha : 0 < a) (hν : ν ≠ 0) (hX : 0 < X)
    (hq : a*X^2 + b*X - 3*ν^2 = 0) :
    X = (-b + Real.sqrt (b^2 + 12*ν^2*a)) / (2*a) := by
  have hν2 : 0 < ν^2 := by positivity
  have hs0 := Real.sqrt_nonneg (b^2 + 12*ν^2*a)
  have hss : Real.sqrt (b^2 + 12*ν^2*a)^2 = b^2 + 12*ν^2*a := Real.sq_sqrt (by positivity)
  have hsq : (2*a*X + b)^2 = Real.sqrt (b^2 + 12*ν^2*a)^2 := by
    rw [hss]; linear_combination 4*a*hq
  have hlt : |b| < Real.sqrt (b^2 + 12*ν^2*a) := by
    apply abs_lt_of_sq_lt_sq _ hs0
    rw [hss]
    have : 0 < 12*ν^2*a := by positivity
    linarith
  have hb1 := neg_abs_le b
  have hax : 0 < a*X := mul_pos ha hX
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · rw [eq_div_iff (by positivity)]
    linarith
  · exfalso
    linarith

/-- Eq. (16) with the "+" sign. -/
noncomputable def eq16Plus (ν r0 Ω μ : ℝ) : ℝ :=
  (-(2*μ - r0^2) + Real.sqrt ((2*μ - r0^2)^2 + 12*ν^2*(1 - Ω^2))) / (2*(1 - Ω^2))

/-- For Ω² < 1 and ν ≠ 0, any positive R*² satisfying the eq. (16) quadratic is the "+" branch. -/
theorem eq16_unique_positive_branch (ν r0 Ω μ X : ℝ) (hΩ : Ω^2 < 1) (hν : ν ≠ 0)
    (hX : 0 < X) (hq : (1 - Ω^2)*X^2 + (2*μ - r0^2)*X - 3*ν^2 = 0) :
    X = eq16Plus ν r0 Ω μ := by
  unfold eq16Plus
  exact positive_root_unique (1 - Ω^2) (2*μ - r0^2) ν X (by linarith) hν hX hq

/-- The "−" branch of the printed "±" in eq. (16) is negative, so it is never R*². -/
theorem eq16_minus_branch_negative (ν r0 Ω μ : ℝ) (hΩ : Ω^2 < 1) (hν : ν ≠ 0) :
    (-(2*μ - r0^2) - Real.sqrt ((2*μ - r0^2)^2 + 12*ν^2*(1 - Ω^2))) / (2*(1 - Ω^2)) < 0 := by
  have ha : 0 < 1 - Ω^2 := by linarith
  have hν2 : 0 < ν^2 := by positivity
  have hs0 := Real.sqrt_nonneg ((2*μ - r0^2)^2 + 12*ν^2*(1 - Ω^2))
  have hss : Real.sqrt ((2*μ - r0^2)^2 + 12*ν^2*(1 - Ω^2))^2
      = (2*μ - r0^2)^2 + 12*ν^2*(1 - Ω^2) := Real.sq_sqrt (by positivity)
  have hlt : |2*μ - r0^2| < Real.sqrt ((2*μ - r0^2)^2 + 12*ν^2*(1 - Ω^2)) := by
    apply abs_lt_of_sq_lt_sq _ hs0
    rw [hss]
    have : 0 < 12*ν^2*(1 - Ω^2) := by positivity
    linarith
  have hb := neg_abs_le (2*μ - r0^2)
  apply div_neg_of_neg_of_pos _ (by linarith)
  linarith

end External.Topology.GiantVorticesSource
