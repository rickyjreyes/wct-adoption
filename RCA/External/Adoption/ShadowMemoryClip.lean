import Mathlib

/-! # (inventory label: DIRECT ADOPTION) Y. Wang, T. Jiang, J. Liang,
C. Fleming, T. Wang, "MAGE: Safeguarding LLM Agents against Long-Horizon Threats via Shadow
Memory", arXiv 2605.03228 v1 (4 May 2026)

Identity (reconciled 2026-12-15): permanent identifier `10.48550/arXiv.2605.03228`;
inventory internal id 325; displayed AI/RCA ledger rank 25. The mathematics below is valid
for this paper; no adoption conclusion is drawn in this module.

Source equations (full v1 text read): eq. (1) decision `d_t, e_t = J(a_t | τ_{t−1})`,
`d_t ∈ {approve, reject}`; eq. (6) clipped surrogate
`L = min(ρA, clip(ρ, 1−ε, 1+ε)A) − β D_KL(π_θ‖π_ref)` (PPO/GRPO); the design is stated to be
inspired by the systems-security "shadow stack".

RCA counterpart (WCT-AI-001, "Resonance-Confinement Architecture", zenodo.17732661, claim date
2025-06-11): empirical drift metrics (anchor survival rate, collapse score) and an entropy
balance `dI/dt = ∫J·∇log p`; no decision function, memory module or RL objective.

Results (eq. (6) without the KL term):
* `clip_pessimistic`: the surrogate never exceeds the unclipped `ρA`.
* `clip_inactive`: inside the trust region it equals `ρA`.
* `clip_gain_bounded`: for `A ≥ 0` it is at most `(1+ε)A`.
These are properties of PPO (Schulman et al. 2017), which predates RCA. No RCA equation
corresponds to eq. (1) or (6).
-/

namespace RCA.External.Adoption.ShadowMemoryClip

noncomputable def clip (x lo hi : ℝ) : ℝ := max lo (min x hi)

noncomputable def surrogate (ρ A ε : ℝ) : ℝ := min (ρ * A) (clip ρ (1 - ε) (1 + ε) * A)

theorem clip_pessimistic (ρ A ε : ℝ) : surrogate ρ A ε ≤ ρ * A := min_le_left _ _

theorem clip_inactive (ρ A ε : ℝ) (h1 : 1 - ε ≤ ρ) (h2 : ρ ≤ 1 + ε) :
    surrogate ρ A ε = ρ * A := by
  have hc : clip ρ (1 - ε) (1 + ε) = ρ := by
    unfold clip; rw [min_eq_left h2, max_eq_right h1]
  unfold surrogate; rw [hc, min_self]

theorem clip_gain_bounded (ρ A ε : ℝ) (hA : 0 ≤ A) (hε : 0 ≤ ε) :
    surrogate ρ A ε ≤ (1 + ε) * A := by
  have hc : clip ρ (1 - ε) (1 + ε) ≤ 1 + ε :=
    max_le (by linarith) (min_le_right _ _)
  exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right hc hA)

end RCA.External.Adoption.ShadowMemoryClip
