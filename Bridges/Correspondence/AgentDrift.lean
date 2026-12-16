import Mathlib
import RCA.Registry

/-! # Correspondence checks: Rath, arXiv 2601.04170 v1, "Agent Drift: Quantifying Behavioral
Degradation in Multi-Agent LLM Systems Over Extended Interactions" (inventory: RCA rank 66)

Item record: `Correspondence/papers/arXiv.2601.04170.json`. The paper's only displayed
equation is the Agent Stability Index (ASI) of §2.2; its other quantitative content is
tabulated or plotted simulation output (Tables 1–2, Figures 1–3). External objects below are
written from §2.2 and from the printed table and figure coordinates. The Reyes object compared
is the RCA §4.2/§5.1 Cosine Coherence Score (`RCA.Registry.ccs`). -/

noncomputable section

namespace Bridges.Correspondence.AgentDrift

open RCA.Registry

/-! ## §2.2: output semantic similarity `C_sem` -/

/-- §2.2, `C_sem`: cosine similarity between two embedding vectors, written out as the
textbook formula `Σ uᵢvᵢ / (√(Σ uᵢ²) √(Σ vᵢ²))`. -/
def csem {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  (∑ i, u i * v i) / (Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, v i ^ 2))

/-- Bridge: the raw `C_sem` reading is the RCA Cosine Coherence Score. -/
theorem csem_eq_ccs {n : ℕ} (u v : Fin n → ℝ) : csem u v = ccs u v := by
  simp only [csem, ccs, dotProduct, sq]

/-- The raw cosine reading is not itself in `[0, 1]`: anti-parallel embeddings give `−1`.
§2.2 states that every component is "normalized to [0, 1]" without giving the map, so the
ASI input is `ccs` composed with an unspecified normalisation. -/
theorem csem_antiparallel :
    csem (n := 1) (fun _ => 1) (fun _ => -1) = -1 := by
  norm_num [csem, Finset.sum_const, Finset.card_univ]

/-! ## §2.2: the Agent Stability Index -/

/-- Category composite with the §2.2 weights 0.30 / 0.25 / 0.25 / 0.20. -/
def asiCat (r t i b : ℝ) : ℝ := 0.30 * r + 0.25 * t + 0.25 * i + 0.20 * b

/-- §2.2 displayed equation: ASI from the twelve normalised components, three per category
(response consistency `C`, tool usage `T`, inter-agent coordination `I`, behavioural
boundaries `B`). -/
def asi (C T I B : Fin 3 → ℝ) : ℝ :=
  0.30 * ((C 0 + C 1 + C 2) / 3) + 0.25 * ((T 0 + T 1 + T 2) / 3) +
    0.25 * ((I 0 + I 1 + I 2) / 3) + 0.20 * ((B 0 + B 1 + B 2) / 3)

theorem asi_eq_asiCat (C T I B : Fin 3 → ℝ) :
    asi C T I B = asiCat ((C 0 + C 1 + C 2) / 3) ((T 0 + T 1 + T 2) / 3)
      ((I 0 + I 1 + I 2) / 3) ((B 0 + B 1 + B 2) / 3) := by
  simp only [asi, asiCat]

/-- The weights sum to one: constant components give that constant. -/
theorem asi_const (c : ℝ) : asi (fun _ => c) (fun _ => c) (fun _ => c) (fun _ => c) = c := by
  simp only [asi]; ring

/-- With every component in `[0, 1]` the ASI lies in `[0, 1]`. -/
theorem asi_mem_unit (C T I B : Fin 3 → ℝ)
    (hC : ∀ k, 0 ≤ C k ∧ C k ≤ 1) (hT : ∀ k, 0 ≤ T k ∧ T k ≤ 1)
    (hI : ∀ k, 0 ≤ I k ∧ I k ≤ 1) (hB : ∀ k, 0 ≤ B k ∧ B k ≤ 1) :
    0 ≤ asi C T I B ∧ asi C T I B ≤ 1 := by
  obtain ⟨c0, c0'⟩ := hC 0; obtain ⟨c1, c1'⟩ := hC 1; obtain ⟨c2, c2'⟩ := hC 2
  obtain ⟨t0, t0'⟩ := hT 0; obtain ⟨t1, t1'⟩ := hT 1; obtain ⟨t2, t2'⟩ := hT 2
  obtain ⟨i0, i0'⟩ := hI 0; obtain ⟨i1, i1'⟩ := hI 1; obtain ⟨i2, i2'⟩ := hI 2
  obtain ⟨b0, b0'⟩ := hB 0; obtain ⟨b1, b1'⟩ := hB 1; obtain ⟨b2, b2'⟩ := hB 2
  unfold asi
  constructor <;> linarith

/-! ## Table 2: retention and drift reduction -/

/-- "ASI retention" is `ASI(200)/ASI(baseline)` with each row's own baseline; all five
printed percentages (71.3, 87.1, 89.4, 92.5, 94.7) round correctly. -/
theorem table2_retention :
    (0.7125 : ℝ) ≤ 0.67 / 0.94 ∧ (0.67 : ℝ) / 0.94 < 0.7135 ∧
    (0.8705 : ℝ) ≤ 0.81 / 0.93 ∧ (0.81 : ℝ) / 0.93 < 0.8715 ∧
    (0.8935 : ℝ) ≤ 0.84 / 0.94 ∧ (0.84 : ℝ) / 0.94 < 0.8945 ∧
    (0.9245 : ℝ) ≤ 0.86 / 0.93 ∧ (0.86 : ℝ) / 0.93 < 0.9255 ∧
    (0.9465 : ℝ) ≤ 0.89 / 0.94 ∧ (0.89 : ℝ) / 0.94 < 0.9475 := by
  norm_num

/-- "Drift reduction" `1 − ΔASI_strategy / ΔASI_control` (control drop 0.94 − 0.67) reproduces
the printed 51.9 / 63.0 / 70.4 / 81.5 % only when every strategy's drop is measured from the
control baseline 0.94. -/
theorem table2_reduction_control_baseline :
    (0.5185 : ℝ) ≤ 1 - (0.94 - 0.81) / (0.94 - 0.67) ∧
      1 - ((0.94 : ℝ) - 0.81) / (0.94 - 0.67) < 0.5195 ∧
    (0.6295 : ℝ) ≤ 1 - (0.94 - 0.84) / (0.94 - 0.67) ∧
      1 - ((0.94 : ℝ) - 0.84) / (0.94 - 0.67) < 0.6305 ∧
    (0.7035 : ℝ) ≤ 1 - (0.94 - 0.86) / (0.94 - 0.67) ∧
      1 - ((0.94 : ℝ) - 0.86) / (0.94 - 0.67) < 0.7045 ∧
    (0.8145 : ℝ) ≤ 1 - (0.94 - 0.89) / (0.94 - 0.67) ∧
      1 - ((0.94 : ℝ) - 0.89) / (0.94 - 0.67) < 0.8155 := by
  norm_num

/-- With the rows' own printed baselines (0.93 for EMC and ABA) the reductions are 55.6 % and
74.1 %, not the printed 51.9 % and 70.4 %: the retention and reduction columns use different
baselines for the same rows. -/
theorem table2_reduction_own_baseline :
    (0.5195 : ℝ) < 1 - (0.93 - 0.81) / (0.94 - 0.67) ∧
    (0.7045 : ℝ) < 1 - (0.93 - 0.86) / (0.94 - 0.67) := by
  norm_num

/-! ## Table 1: degradation column -/

/-- All six printed relative changes (−42.0, −24.9, +63.2, +216.1, +52.4, +487.5 %) round
correctly from the Baseline and Drifted columns. -/
theorem table1_degradation :
    (0.4195 : ℝ) ≤ 1 - 50.6 / 87.3 ∧ 1 - (50.6 : ℝ) / 87.3 < 0.4205 ∧
    (0.2485 : ℝ) ≤ 1 - 68.5 / 91.2 ∧ 1 - (68.5 : ℝ) / 91.2 < 0.2495 ∧
    (0.6315 : ℝ) ≤ 14.2 / 8.7 - 1 ∧ (14.2 : ℝ) / 8.7 - 1 < 0.6325 ∧
    (2.1605 : ℝ) ≤ 0.98 / 0.31 - 1 ∧ (0.98 : ℝ) / 0.31 - 1 < 2.1615 ∧
    (0.5235 : ℝ) ≤ 18900 / 12400 - 1 ∧ (18900 : ℝ) / 12400 - 1 < 0.5245 ∧
    (0.47 : ℝ) / 0.08 - 1 = 4.875 := by
  norm_num

/-! ## Figure 2: category trajectories under the ASI weights -/

/-- Figure 2 category scores combined with the §2.2 weights at interactions
0, 100, 200, 300, 400, 500. -/
theorem fig2_composite :
    asiCat 0.98 0.97 0.99 0.98 = 0.98 ∧ asiCat 0.92 0.89 0.90 0.86 = 0.8955 ∧
    asiCat 0.81 0.76 0.78 0.70 = 0.768 ∧ asiCat 0.69 0.64 0.67 0.57 = 0.6485 ∧
    asiCat 0.60 0.55 0.58 0.48 = 0.5585 ∧ asiCat 0.54 0.49 0.52 0.42 = 0.4985 := by
  norm_num [asiCat]

/-- On the Figure 2 composite the decline per 50 interactions is 0.042 over 0–100 and 0.045
over 300–400, not the 0.08 and 0.19 stated in §3.1, and the decline decelerates after 300
interactions (0.1195, 0.09, 0.06 per 100), contrary to the §3.3 reading of accelerated
degradation after 300. (The §3.1 rates may refer to a drifting subset; the figure is the
printed aggregate.) -/
theorem fig2_rates :
    (0.98 - 0.8955 : ℝ) / 2 < 0.08 ∧ (0.6485 - 0.5585 : ℝ) / 2 < 0.19 ∧
    (0.6485 - 0.5585 : ℝ) < 0.768 - 0.6485 ∧ (0.5585 - 0.4985 : ℝ) < 0.6485 - 0.5585 := by
  norm_num

/-- §3.3 states a 46 % decline for behavioural boundaries over 500 interactions; Figure 2
gives (0.98 − 0.42)/0.98 > 57 %. The response-consistency figure 45 % matches. -/
theorem fig2_declines :
    (0.57 : ℝ) < (0.98 - 0.42) / 0.98 ∧
    (0.445 : ℝ) ≤ (0.98 - 0.54) / 0.98 ∧ (0.98 - 0.54 : ℝ) / 0.98 < 0.455 := by
  norm_num

end Bridges.Correspondence.AgentDrift
