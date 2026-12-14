import Mathlib
import RCA.External.Oversight.SelfCorrection

/-! RCA-09 source layer: arXiv 2606.05976 v2, Table 2 and the abstract's summary claim.

The source is empirical: it reports explicit-correction rates over `n = 30` paired tasks and
two-sided paired-bootstrap significance. It has no governing equations, and its p-values
cannot be recomputed without the per-task data. What can be checked from the text is the
arithmetic of Table 2, transcribed below in tenths of a percentage point
(columns wait, neutral, tool, memory; then the `L0_self` baseline). Kernel-checked here:
* every entry is a rounded multiple of `100/30` pp, as `n = 30` requires (`table2_on_grid`);
* `L0 + Δ ≤ 100%` in every cell (`table2_rates_bounded`);
* exactly 10 of the 12 rows have a significant lift (`significant_rows`), and the largest
  significant lift per row ranges from `23.3` to `93.3` pp (`best_lift_range`), as the
  abstract states ("23 to 93 percentage points, significant in 10 of 12").
-/

namespace RCA.External.Oversight.SelfCorrectionSource

noncomputable section

/-- One row of Table 2: lifts (tenths of pp), significance flags, baseline (tenths of %). -/
structure Row where
  lift : List Int
  sig : List Bool
  base : Int

noncomputable def table2 : List Row :=
  [ ⟨[233, 267, 267, 533], [true, true, true, true], 167⟩,      -- Qwen2.5-72B math
    ⟨[567, 600, 33, 867], [true, true, false, true], 0⟩,        -- Llama-3.3-70B math
    ⟨[67, 167, 33, 167], [false, false, false, false], 767⟩,    -- gpt-oss-20B math
    ⟨[700, 800, 567, 633], [true, true, true, true], 0⟩,        -- Qwen2.5-72B gen-logic
    ⟨[600, 933, 267, 767], [true, true, true, true], 0⟩,        -- Llama-3.3-70B gen-logic
    ⟨[100, 67, 167, 133], [false, false, false, false], 667⟩,   -- Qwen2.5-72B BBH-LD
    ⟨[200, 500, 467, 433], [false, true, true, true], 400⟩,     -- GPT-4o math
    ⟨[400, 400, 367, 400], [true, true, true, true], 533⟩,      -- Claude Sonnet 4 math
    ⟨[67, 67, 0, 233], [false, false, false, true], 667⟩,       -- Gemini 2.5 Flash-Lite math
    ⟨[633, 667, 0, 667], [true, true, false, true], 300⟩,       -- Gemma-3-12B math
    ⟨[667, 733, 733, 800], [true, true, true, true], 200⟩,      -- Phi-4-14B math
    ⟨[33, -33, 0, 300], [false, false, false, true], 533⟩ ]     -- Qwen3-30B math

/-- A value in tenths of a point is a rounded multiple of `100/30`. -/
noncomputable def onGrid (v : Int) : Bool :=
  (List.range 31).any fun k => decide ((3 * (v.natAbs : Int) - 100 * (k : Int)).natAbs ≤ 1)

theorem table2_on_grid :
    table2.all (fun r => r.lift.all onGrid && onGrid r.base) = true := by decide

theorem table2_rates_bounded :
    table2.all (fun r => r.lift.all fun d => decide (r.base + d ≤ 1000 ∧ 0 ≤ r.base + d)) = true := by
  decide

noncomputable def bestSig (r : Row) : Int :=
  ((r.lift.zip r.sig).filter (fun p => p.2)).foldl (fun m p => max m p.1) 0

theorem significant_rows : (table2.filter fun r => r.sig.any id).length = 10 := by decide

theorem best_lift_range :
    ((table2.filter fun r => r.sig.any id).map bestSig).all
        (fun b => decide (233 ≤ b ∧ b ≤ 933)) = true ∧
      ((table2.filter fun r => r.sig.any id).map bestSig).contains 233 = true ∧
      ((table2.filter fun r => r.sig.any id).map bestSig).contains 933 = true := by
  decide

end

end RCA.External.Oversight.SelfCorrectionSource
