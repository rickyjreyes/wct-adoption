import Mathlib

/-! # H.-X. Sun, L.-Y. Cheng, S.-G. Peng, Y.-Q. Li, P. Zou, "Finding the stable
mechanism of ring solitons in two-dimensional Fermi superfluids", arXiv 2511.03208
(v1 Nov 2025, v2 13 Jan 2026)

Identity (reconciled 2026-12-15): permanent identifier `10.48550/arXiv.2511.03208`;
inventory internal id 17; displayed physics ledger rank 16. The fifth pass filed this paper
as requested case #17; that was an identity error (requested #17 is a different paper; see
`Papers/IdentityReconciliation.md`). This paper is the correct record for requested rank
#16. The mathematics below is valid for this paper; no adoption conclusion is drawn in this
module.

The source is numerical (Bogoliubov–de Gennes spectra and time evolution); its analytic
content used here is the effective-particle statement that a ring of negative effective mass
`M < 0` sitting at a maximum of its free energy `F(R)` is dynamically stable.

Result (`negative_mass_at_maximum_oscillates`): for `M·R̈ = −F'(R)` linearized at `R₀`,
`δR̈ = −(F''(R₀)/M) δR`. With `F''(R₀) < 0` and `M < 0` the restoring frequency
`ω² = F''/M` is positive. This is a stability *at an energy maximum*: it rules out reading
"energy minimum ⇔ stability" as an unconditional criterion. The repository uses this as a
limiting counterexample for WCT statements that equate stable confinement with
minimal energy; it is not evidence of adoption.
-/

namespace External.Adoption.RingSolitonNegativeMass

theorem negative_mass_at_maximum_oscillates (M F2 : ℝ) (hM : M < 0) (hF : F2 < 0) :
    0 < F2 / M := div_pos_of_neg_of_neg hF hM

/-- With positive mass the same maximum is unstable. -/
theorem positive_mass_at_maximum_unstable (M F2 : ℝ) (hM : 0 < M) (hF : F2 < 0) :
    F2 / M < 0 := div_neg_of_neg_of_pos hF hM

end External.Adoption.RingSolitonNegativeMass
