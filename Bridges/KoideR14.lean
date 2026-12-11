import External.Mass.CompactCycleKoide
import WCT.Pinned.R14Koide

namespace Bridges.KoideR14

open External.Mass.CompactCycleKoide ReleaseProofs.R14

/-- A scalar invariant equivalence, not equivalence of physical theories. -/
theorem equal_norms_iff_r14 (x y z : ℝ) (hs : x+y+z ≠ 0) :
    equalNorms x y z ↔ koideFromRoots x y z = 2/3 := by
  unfold equalNorms koideFromRoots
  rw [div_eq_iff (pow_ne_zero 2 hs)]
  constructor <;> intro h <;> linarith

theorem coherent_samples_r14 (s u v : ℝ) (hs : s ≠ 0)
    (hdet : coherentDet s u v = 0) :
    koideFromRoots (sample0 s u) (sample1 s u v) (sample2 s u v) = 2/3 := by
  exact coherent_koide_ratio s u v hs hdet

theorem cone_cosine_squared (x y z : ℝ) (hs : x+y+z ≠ 0)
    (hn : x^2+y^2+z^2 ≠ 0) (h : equalNorms x y z) :
    angleCosSquared x y z = 1/2 := by
  have hp := koide_geometric_invariant x y z hs hn
  rw [(equal_norms_iff_r14 x y z hs).1 h] at hp
  linarith

end Bridges.KoideR14
