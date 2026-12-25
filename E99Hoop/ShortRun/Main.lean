module

public import E99Hoop.ShortRun.LongStep
public import E99Hoop.ShortRun.StripMain
public import E99Hoop.ShortRun.Block
public import E99Hoop.ShortRun.Column
public import E99Hoop.ShortRun.RimPay
public import E99Hoop.ShortRun.FlatWindow
public import E99Hoop.ShortRun.FirstRun
public import E99Hoop.ShortRun.FewSides
public import E99Hoop.Price.Main
public import E99Hoop.Rim.RunLattice
public import E99Hoop.Rim.ShortRun
public import E99Hoop.Rim.StripLattice

@[expose] public section

/-!
# Theorem 6.1 from the wave functions and Proposition 6.3 (Lean push HRIM)

* `longStep`: case (T) of 6.7, `LongStep b` from the wave functions `ExistsWave b` alone;
* **`rimPrice_of_block`: `RimPrice b` from `ExistsWave b` and Proposition 6.3 (`Rim.BlockPrice b`)**, for every `b` with `0 < b` and `√3 b < 1`;
* `rimPrice_of`: the same for `b = 0.2044`, the form of the skeleton.

Rows proposed (the registry holds the reviewed verdict): none of its own; Theorem 6.1 of the text, conditional on Proposition 6.3 and the wave certificate.
-/

open Real

namespace E99Hoop

namespace ShortRun

theorem longStep {b : ℝ} (hb : 0 < b) (hw : ExistsWave b) : LongStep b :=
  longStep_of hb Rim.stripLattice flatWindow (rimPay_of (rimWindowPrice hw) Rim.stripLattice) (stripPrice_of hb (blockFlux hb (windowPrice hw)) columnVar)

/-- **Theorem 6.1** from the wave functions and Proposition 6.3. -/
theorem rimPrice_of_block {b : ℝ} (hb : 0 < b) (hb1 : √3 * b < 1) (hw : ExistsWave b) (hBP : Rim.BlockPrice b) : RimPrice b :=
  rimPrice_of_parts hb hb1 firstRun excFew sharpFew Rim.runLattice Rim.shortRun hBP (longStep hb hw)

theorem rimPrice_of (hw : ExistsWave 0.2044) (hBP : Rim.BlockPrice 0.2044) : RimPrice 0.2044 := by
  refine rimPrice_of_block (by norm_num) ?_ hw hBP
  have h : √3 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  linarith

end ShortRun

end E99Hoop
