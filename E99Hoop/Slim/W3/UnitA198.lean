module

public import E99Hoop.Slim.W3.RayN
public import E99Hoop.Slim.S04.JoinRay

@[expose] public section

/-! Written by a script; don't edit by hand. Table A, floor .198: the unit triangle up to 2.02 degrees by rays between the 10 levels
w = 70, 3034, 10436, 19137, 29387, 40026, 47350, 53590, 61518, 70620 (17 records). -/

open E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace E99Hoop.Slim.W3

def RUA : List Rec := [
  ⟨977956, 0, 81920, 0, 81920, 261857859547624⟩,
  ⟨977956, 0, 65536, 81920, 114688, 598564506620299⟩,
  ⟨987058, 0, 57344, 73728, 106496, 476718406462322⟩,
  ⟨987058, 0, 73728, 0, 73728, 207362549197519⟩,
  ⟨994986, 0, 65536, 0, 65536, 160063154646963⟩,
  ⟨994986, 0, 49152, 65536, 90112, 383453335785284⟩,
  ⟨1001226, 0, 40960, 57344, 81920, 305341747444538⟩,
  ⟨1001226, 0, 57344, 0, 57344, 98204445416375⟩,
  ⟨1008550, 0, 49152, 0, 57344, 173016940834305⟩,
  ⟨1008550, 0, 16384, 57344, 65536, 391992939431784⟩,
  ⟨1019189, 0, 32768, 0, 40960, 104275527102689⟩,
  ⟨1019189, 0, 16384, 40960, 49152, 265962896461941⟩,
  ⟨1029439, 0, 21108, 0, 26385, 71014920590037⟩,
  ⟨1029439, 0, 10554, 26385, 31662, 178039191935625⟩,
  ⟨1038140, 0, 12230, 0, 18345, 27930551884036⟩,
  ⟨1045542, 0, 3746, 0, 5619, 11142687831667⟩,
  ⟨1048506, 0, 70, 0, 105, 246000705036⟩]

theorem bA : raysB lA15 RUA 70 [] = true := by decide +kernel

def tA0 : BT := .l 63 0

theorem sA0 : unitB kAq (Cov_.insRecs RUA) 70 3034 tA0 = true := N.unitB_of_N N.kAN_up (by decide +kernel)

def tA1 : BT := .v 1 (.l 69 0) (.v 7827 (.l 69 0) (.l 69 0))

theorem sA1 : unitB kAq (Cov_.insRecs RUA) 3034 10436 tA1 = true := N.unitB_of_N N.kAN_up (by decide +kernel)

def tA2 : BT := .v 26385 (.v 1 (.u 2 (.l 59 0) (.o)) (.v 13193 (.u 13194 (.u 6597 (.v 6597 (.l 59 0) (.l 59 0)) (.l 59 0)) (.o)) (.l 59 0))) (.u 4642 (.l 45 0) (.o))

theorem sA2 : unitB kAq (Cov_.insRecs RUA) 10436 19137 tA2 = true := N.unitB_of_N N.kAN_up (by decide +kernel)

def tA3 : BT := .v 40960 (.v 1 (.u 2 (.l 65 0) (.o)) (.v 40517 (.v 20259 (.u 20260 (.u 10130 (.v 10130 (.u 5065 (.v 5065 (.u 2532 (.l 65 0) (.l 65 0)) (.l 65 0)) (.l 65 0)) (.l 65 0)) (.l 65 0)) (.o)) (.u 14693 (.l 65 0) (.l 65 0))) (.u 7128 (.l 65 26385) (.o)))) (.u 6242 (.l 64 0) (.o))

theorem sA3 : unitB kAq (Cov_.insRecs RUA) 19137 29387 tA3 = true := N.unitB_of_N N.kAN_up (by decide +kernel)

def tA4 : BT := .v 57344 (.v 1 (.u 2 (.l 61 0) (.o)) (.v 55788 (.v 27894 (.u 27895 (.u 13947 (.v 13947 (.u 6973 (.v 6974 (.v 3487 (.l 61 0) (.l 61 0)) (.l 61 0)) (.l 61 0)) (.l 61 0)) (.l 61 0)) (.o)) (.u 20013 (.l 61 0) (.l 61 0))) (.u 8503 (.l 61 40960) (.o)))) (.u 5391 (.l 63 0) (.o))

theorem sA4 : unitB kAq (Cov_.insRecs RUA) 29387 40026 tA4 = true := N.unitB_of_N N.kAN_up (by decide +kernel)

def tA5 : BT := .v 57344 (.v 1 (.l 76 0) (.v 28672 (.l 76 0) (.l 76 0))) (.u 27363 (.v 67836 (.l 58 0) (.u 6379 (.l 58 57344) (.o))) (.o))

theorem sA5 : unitB kAq (Cov_.insRecs RUA) 40026 47350 tA5 = true := N.unitB_of_N N.kAN_up (by decide +kernel)

def tA6 : BT := .v 65536 (.v 64901 (.v 1 (.l 58 0) (.v 32451 (.l 58 0) (.l 58 0))) (.u 30969 (.l 58 57344) (.o))) (.u 29699 (.l 62 0) (.o))

theorem sA6 : unitB kAq (Cov_.insRecs RUA) 47350 53590 tA6 = true := N.unitB_of_N N.kAN_up (by decide +kernel)

def tA7 : BT := .v 73728 (.v 1 (.l 62 0) (.v 36864 (.u 36865 (.u 18432 (.l 62 0) (.l 62 0)) (.o)) (.l 62 0))) (.u 37099 (.l 49 65536) (.o))

theorem sA7 : unitB kAq (Cov_.insRecs RUA) 53590 61518 tA7 = true := N.unitB_of_N N.kAN_up (by decide +kernel)

def tA8 : BT := .v 81920 (.v 1 (.u 2 (.l 62 0) (.o)) (.v 40960 (.u 40961 (.u 20480 (.v 20480 (.l 62 0) (.l 62 0)) (.l 62 0)) (.o)) (.l 62 0))) (.u 48021 (.l 50 73728) (.o))

theorem sA8 : unitB kAq (Cov_.insRecs RUA) 61518 70620 tA8 = true := N.unitB_of_N N.kAN_up (by decide +kernel)

variable (hR : ∀ r ∈ RUA, r.Claim (tablePhi (W15b198.tableA.map IntWave.toCoef)))

include hR in
/-- **All sorted shapes within 70620 of the unit triangle have the margin 0**, from 17 records of 10 levels. -/
theorem topA : Ray_.Top (tablePhi (W15b198.tableA.map IntWave.toCoef)) 70620 :=
  unit_step three_A15 hR sA8 (unit_step three_A15 hR sA7 (unit_step three_A15 hR sA6 (unit_step three_A15 hR sA5 (unit_step three_A15 hR sA4 (unit_step three_A15 hR sA3 (unit_step three_A15 hR sA2 (unit_step three_A15 hR sA1 (unit_step three_A15 hR sA0 (top_of_raysB lA15_is stepBounds_A15 hR (by decide) bA)))))))))

include hR in
/-- As a given box of W6's covering (`known_of_cov`). -/
theorem covA : Cov (tablePhi (W15b198.tableA.map IntWave.toCoef)) 977956 1048576 0 1572864 0 1572864 :=
  cov_of_top (w := 70620) (by decide) (topA hR) _ _ _ _ _

end E99Hoop.Slim.W3
