module

public import E99Hoop.Block.Main
public import E99Hoop.Rim.ExampleRuns
public import E99Hoop.ShortRun.Main

@[expose] public section

/-!
# What Proposition 6.3 gives (Lean push HBLK)

* `rimPrice`: Theorem 6.1 from the wave certificate alone, by push HRIM's `ShortRun.rimPrice_of`.
* `blockPrice_real`: the hypotheses of Proposition 6.3 hold for real sets (push HFLAT's `Rim.Ex.exists_block_run`, regular hoops, not optima), so its bound speaks of something.

Rows proposed (the registry holds the reviewed verdict): none of its own.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Block

/-- **Theorem 6.1**: the wave certificate is all that is assumed. -/
theorem rimPrice (hw : ExistsWave 0.2044) : RimPrice 0.2044 := ShortRun.rimPrice_of hw (blockPrice hw)

/-- The bound of Proposition 6.3 on runs that exist, of any diameter. -/
theorem blockPrice_real (hw : ExistsWave 0.2044) : ∃ C : ℝ, ∀ ι : ℝ, 0 < ι → ι ≤ 1 / 100 → ∃ η₀ > 0, ∀ η τ₀ M : ℝ, 0 < η → η ≤ η₀ → GoodTilt τ₀ →
    NoCoincidence τ₀ → ∃ (A : Finset ℝ²) (H : Rim.RimData A) (a : ℤ) (N : ℕ), M ≤ H.D ∧ (min (w τ₀) (√3 * 0.2044) - C * (ι + √η)) * N ≤ H.cost ι a N :=
  Rim.Ex.blockPrice_applies (blockPrice hw)

end E99Hoop.Block
