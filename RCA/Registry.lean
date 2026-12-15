import Mathlib

/-! # Reyes RCA corpus objects used by correspondence bridges

Source: R. J. Reyes, "Resonance-Confinement Architecture: A Physically Bounded Substrate for
Safe Superintelligence" (zenodo 10.5281/zenodo.17732661; original release 2025-06-11, in-text
date of the version read 2025-11-26; first commit of the PDF to
rickyjreyes/geometry_of_resonance 2026-06-03, f925c77).

Each definition transcribes one displayed object. Nothing here is an external object. -/

namespace RCA.Registry

/-- RCA §26.3, eq. (71) (PSKL): one step of the gated evolution. A violation at `ψ_t` sends the
state to the collapse configuration `ψc`, and `ψc` is absorbing (`ψ_{t+k} = ψc` for all
`k ≥ 1`); otherwise the evolution law `F` applies. -/
def psklStep {Ψ : Type*} [DecidableEq Ψ] (F : Ψ → Ψ) (viol : Ψ → Prop) [DecidablePred viol]
    (ψc : Ψ) (ψ : Ψ) : Ψ :=
  if ψ = ψc then ψc else if viol ψ then ψc else F ψ

/-- RCA eq. (71), the trajectory `ψ_t` from `ψ₀`. -/
def psklRun {Ψ : Type*} [DecidableEq Ψ] (F : Ψ → Ψ) (viol : Ψ → Prop) [DecidablePred viol]
    (ψc ψ0 : Ψ) : ℕ → Ψ
  | 0 => ψ0
  | n + 1 => psklStep F viol ψc (psklRun F viol ψc ψ0 n)

/-- RCA §7.3, Theorem 4: the symbolic activation load `L_{t+1} = L_t + R_prop(t) − R_corr(t)`. -/
def rcaLoad (L0 : ℝ) (Rprop Rcorr : ℕ → ℝ) : ℕ → ℝ
  | 0 => L0
  | t + 1 => rcaLoad L0 Rprop Rcorr t + Rprop t - Rcorr t

/-- RCA eq. (71) irreversibility: once at `ψc`, the trajectory stays there. -/
theorem psklRun_absorbing {Ψ : Type*} [DecidableEq Ψ] (F : Ψ → Ψ) (viol : Ψ → Prop)
    [DecidablePred viol] (ψc ψ0 : Ψ) (n : ℕ) (h : psklRun F viol ψc ψ0 n = ψc) (k : ℕ) :
    psklRun F viol ψc ψ0 (n + k) = ψc := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [← add_assoc, psklRun, ih]
    simp [psklStep]

/-- RCA §2 (continuity law, eq. (1) and the sentence after it): the one-dimensional component
of the Schrödinger-type current `J = Im(ψ* ∇ψ)`; `dψ` is the value of `∂ₓψ` at the point.
(Textbook probability current; recorded here because the RCA paper states it.) -/
def rcaCurrent (ψ dψ : ℂ) : ℝ := (starRingEnd ℂ ψ * dψ).im

/-- RCA §2, proof of the criticality proposition: the coarse-grained active-unit recursion
`A_{t+1} = R_ψ A_t` (branching process with growth factor `R_ψ`). -/
def rcaAmplitude (R A0 : ℝ) : ℕ → ℝ
  | 0 => A0
  | t + 1 => R * rcaAmplitude R A0 t

/-- RCA §4.2 / §5.1 drift metric: Cosine Coherence (Content) Similarity between two embedding
vectors, `CCS(u, v) = u·v / (‖u‖‖v‖)`. -/
noncomputable def ccs {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  dotProduct u v / (Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v))

end RCA.Registry
