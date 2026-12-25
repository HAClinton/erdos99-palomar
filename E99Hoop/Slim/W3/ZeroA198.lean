module

public import E99Hoop.Slim.W3.ZeroN
public import E99Hoop.Slim.S04.JoinRay

@[expose] public section

/-! Written by a script; don't edit by hand. Table A, floor .198: the box `a ≤ 5236`, `b₁, b₂ ≤ 4165` at the shape `(1, 1, √3)` by rays from the seven points of
the tiny box `[0, 88] × [0, 70]²`; the margin 0 on the border by S04's strips; 16 records. -/

open E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace E99Hoop.Slim.W3

def RZA : List Rec := [
  ⟨0, 0, 0, 70, 70, 1581485866288⟩,
  ⟨0, 70, 70, 0, 0, 1531020000560⟩,
  ⟨0, 70, 70, 70, 70, 5881686030944⟩,
  ⟨88, 0, 0, 0, 0, 327690567424⟩,
  ⟨88, 0, 0, 70, 70, 2127414459440⟩,
  ⟨88, 70, 70, 0, 0, 1934946237488⟩,
  ⟨88, 70, 70, 70, 70, 6230582999392⟩,
  ⟨0, 0, 8284, 4142, 8284, 11759433626183⟩,
  ⟨921, 0, 4190, 2095, 4190, 12775482658341⟩,
  ⟨2087, 0, 8284, 4142, 8284, 24556285736686⟩,
  ⟨3679, 0, 8284, 4142, 8284, 32023217101314⟩,
  ⟨4236, 0, 2118, 0, 2118, 11156817225040⟩,
  ⟨4830, 0, 4190, 2095, 4190, 31726486730488⟩,
  ⟨5271, 0, 2118, 0, 2118, 16613430250920⟩,
  ⟨5483, 0, 8284, 4142, 8284, 42693004077816⟩,
  ⟨6107, 0, 4189, 0, 4189, 14463197805100⟩]

def tinyA : Tiny := ⟨88, 70, 1581485866288, 1531020000560, 5881686030944, 327690567424, 2127414459440, 1934946237488, 6230582999392, 66529618203, 151274349781, 151274349781⟩

def zxA : ZT := .v 2082 (.u 2083 (.u 1041 (.v 1041 (.v 520 (.u 521 (.u 260 (.v 260 (.v 130 (.u 131 (.t) (.o)) (.t)) (.t)) (.v 260 (.t) (.t))) (.o)) (.u 520 (.v 780 (.t) (.t)) (.t))) (.v 1561 (.u 520 (.t) (.t)) (.t))) (.v 1041 (.u 1042 (.t) (.o)) (.t))) (.o)) (.u 2082 (.v 3123 (.u 1041 (.v 2602 (.t) (.t)) (.t)) (.u 1041 (.t) (.t))) (.v 3123 (.t) (.t)))

def zvA : ZT := .v 2082 (.u 2618 (.t) (.u 3927 (.t) (.t))) (.t)

def sxA : List Strip := [⟨4236, 5271, 2118, 0, 2118, 64⟩, ⟨4830, 6107, 4165, 2095, 4189, 64⟩]

def svA : List Strip := [⟨0, 921, 4165, 4142, 4190, 64⟩, ⟨921, 2087, 4165, 4142, 4190, 64⟩, ⟨2087, 3679, 4165, 4142, 8284, 64⟩, ⟨3679, 5483, 4165, 4142, 8284, 64⟩]

theorem zBA : zeroB lA15 kAq (Cov_.insRecs RZA) tinyA 5236 4165 zxA zvA sxA svA = true := N.zeroB_of_N N.kAN_up (by decide +kernel)

/-- **All sorted shapes with `a ≤ 5236`, `b₂ ≤ 4165` have the margin 0**, from 16 records. -/
theorem zeroA (hR : ∀ r ∈ RZA, r.Claim (tablePhi (W15b198.tableA.map IntWave.toCoef))) : Cov (tablePhi (W15b198.tableA.map IntWave.toCoef)) 0 5236 0 4165 0 4165 :=
  cov_of_zeroB three_A15 lA15_is stepBounds_A15 good_A15 deg4_A15 hR zBA

end E99Hoop.Slim.W3
