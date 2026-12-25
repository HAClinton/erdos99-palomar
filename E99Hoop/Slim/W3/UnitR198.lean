module

public import E99Hoop.Slim.W3.RayN
public import E99Hoop.Slim.S04.JoinRay

@[expose] public section

/-! Written by a script; don't edit by hand. Table R, floor .198: the unit triangle up to 1.88 degrees by rays between the 8 levels
w = 70, 9096, 19641, 29655, 38276, 46780, 56144, 65536 (16 records). -/

open E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace E99Hoop.Slim.W3

def RUR : List Rec := [
  ⟨983040, 49152, 81920, 49152, 81920, 72825465470976⟩,
  ⟨983040, 0, 16384, 0, 16384, 306007829905408⟩,
  ⟨983040, 0, 32768, 16384, 32768, 114108691120128⟩,
  ⟨983040, 0, 49152, 32768, 65536, 163689793585152⟩,
  ⟨983040, 0, 49152, 65536, 114688, 192002218000384⟩,
  ⟨983040, 0, 65536, 0, 98304, 304859170336858⟩,
  ⟨992432, 0, 65536, 0, 90112, 232214979967996⟩,
  ⟨1001796, 0, 50850, 0, 76275, 147550749288008⟩,
  ⟨1010300, 0, 49152, 0, 49152, 85501515838098⟩,
  ⟨1010300, 0, 32768, 49152, 65536, 221083023774056⟩,
  ⟨1018921, 0, 32768, 0, 40960, 108040294584456⟩,
  ⟨1018921, 0, 16384, 40960, 49152, 238399164508650⟩,
  ⟨1028935, 0, 10832, 27080, 32496, 168692972371960⟩,
  ⟨1028935, 0, 21664, 0, 27080, 73782519048439⟩,
  ⟨1039480, 0, 10916, 0, 16374, 28489843338129⟩,
  ⟨1048506, 0, 70, 0, 105, 264338567662⟩]

theorem bR : raysB lR15 RUR 70 [] = true := by decide +kernel

def tR0 : BT := .v 1 (.l 67 0) (.v 6822 (.u 6823 (.u 3411 (.l 67 0) (.l 67 0)) (.o)) (.l 67 0))

theorem sR0 : unitB kRq (Cov_.insRecs RUR) 70 9096 tR0 = true := N.unitB_of_N N.kRN_up (by decide +kernel)

def tR1 : BT := .v 27080 (.v 1 (.u 2 (.l 61 0) (.o)) (.v 13540 (.u 13541 (.u 6770 (.v 6770 (.u 3385 (.v 3385 (.u 1692 (.v 1693 (.l 61 0) (.l 61 0)) (.l 61 0)) (.l 61 0)) (.l 61 0)) (.l 61 0)) (.l 61 0)) (.o)) (.u 9820 (.l 61 0) (.l 61 0)))) (.u 4764 (.l 48 0) (.o))

theorem sR1 : unitB kRq (Cov_.insRecs RUR) 9096 19641 tR1 = true := N.unitB_of_N N.kRN_up (by decide +kernel)

def tR2 : BT := .v 40960 (.v 40886 (.v 1 (.u 2 (.l 64 0) (.o)) (.v 20443 (.u 20444 (.u 10222 (.v 10222 (.u 5111 (.l 64 0) (.l 64 0)) (.l 64 0)) (.l 64 0)) (.o)) (.l 64 0))) (.u 7194 (.l 64 27080) (.o))) (.u 7046 (.l 65 0) (.o))

theorem sR2 : unitB kRq (Cov_.insRecs RUR) 19641 29655 tR2 = true := N.unitB_of_N N.kRN_up (by decide +kernel)

def tR3 : BT := .v 49152 (.v 1 (.u 2 (.l 72 0) (.o)) (.v 24576 (.u 24577 (.u 12288 (.v 12288 (.l 72 0) (.l 72 0)) (.l 72 0)) (.o)) (.l 72 0))) (.u 16525 (.l 57 40960) (.o))

theorem sR3 : unitB kRq (Cov_.insRecs RUR) 29655 38276 tR3 = true := N.unitB_of_N N.kRN_up (by decide +kernel)

def tR4 : BT := .v 1 (.u 2 (.l 58 0) (.o)) (.v 60072 (.v 30036 (.u 30037 (.u 15018 (.v 15018 (.u 7509 (.l 58 0) (.l 58 0)) (.l 58 0)) (.l 58 0)) (.o)) (.l 58 0)) (.u 20197 (.l 58 49152) (.o)))

theorem sR4 : unitB kRq (Cov_.insRecs RUR) 38276 46780 tR4 = true := N.unitB_of_N N.kRN_up (by decide +kernel)

def tR5 : BT := .v 1 (.u 2 (.l 60 0) (.o)) (.v 42108 (.u 42109 (.u 21054 (.v 21054 (.l 60 0) (.l 60 0)) (.l 60 0)) (.o)) (.u 28072 (.l 60 0) (.l 60 0)))

theorem sR5 : unitB kRq (Cov_.insRecs RUR) 46780 56144 tR5 = true := N.unitB_of_N N.kRN_up (by decide +kernel)

def tR6 : BT := .v 49152 (.u 49153 (.v 16384 (.l 62 0) (.l 62 0)) (.o)) (.l 62 0)

theorem sR6 : unitB kRq (Cov_.insRecs RUR) 56144 65536 tR6 = true := N.unitB_of_N N.kRN_up (by decide +kernel)

variable (hR : ∀ r ∈ RUR, r.Claim (tablePhi (W15b198.tableR.map IntWave.toCoef)))

include hR in
/-- **All sorted shapes within 65536 of the unit triangle have the margin 0**, from 16 records of 8 levels. -/
theorem topR : Ray_.Top (tablePhi (W15b198.tableR.map IntWave.toCoef)) 65536 :=
  unit_step three_R15 hR sR6 (unit_step three_R15 hR sR5 (unit_step three_R15 hR sR4 (unit_step three_R15 hR sR3 (unit_step three_R15 hR sR2 (unit_step three_R15 hR sR1 (unit_step three_R15 hR sR0 (top_of_raysB lR15_is stepBounds_R15 hR (by decide) bR)))))))

include hR in
/-- As a given box of W6's covering (`known_of_cov`). -/
theorem covR : Cov (tablePhi (W15b198.tableR.map IntWave.toCoef)) 983040 1048576 0 1572864 0 1572864 :=
  cov_of_top (w := 65536) (by decide) (topR hR) _ _ _ _ _

end E99Hoop.Slim.W3
