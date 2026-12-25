module

public import E99Hoop.Slim.W3.ZeroN
public import E99Hoop.Slim.S04.JoinRay

@[expose] public section

/-! Written by a script; don't edit by hand. Table R, floor .198: the box `a ≤ 4763`, `b₁, b₂ ≤ 4330` at the shape `(1, 1, √3)` by rays from the seven points of
the tiny box `[0, 88] × [0, 80]²`; the margin 0 on the border by S04's strips; 16 records. -/

open E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace E99Hoop.Slim.W3

def RZR : List Rec := [
  ⟨0, 0, 0, 80, 80, 1233729355776⟩,
  ⟨0, 80, 80, 0, 0, 1224334114816⟩,
  ⟨0, 80, 80, 80, 80, 2888902377472⟩,
  ⟨88, 0, 0, 0, 0, 334739013632⟩,
  ⟨88, 0, 0, 80, 80, 2007897210880⟩,
  ⟨88, 80, 80, 0, 0, 1589137899520⟩,
  ⟨88, 80, 80, 80, 80, 3253437726720⟩,
  ⟨0, 0, 8424, 4212, 8424, 4543001657344⟩,
  ⟨842, 0, 8424, 4212, 8424, 27101243637760⟩,
  ⟨2122, 0, 8424, 4212, 8424, 20671677595648⟩,
  ⟨3300, 0, 8424, 4212, 8424, 26109106192384⟩,
  ⟨4009, 0, 4332, 2166, 4332, 24348169601024⟩,
  ⟨4454, 0, 2227, 0, 2227, 13593571491840⟩,
  ⟨4790, 0, 8424, 4212, 8424, 33711198306304⟩,
  ⟨5404, 0, 4332, 2166, 4332, 31954556682240⟩,
  ⟨5716, 0, 2227, 0, 2227, 20250770800640⟩]

def tinyR : Tiny := ⟨88, 80, 1233729355776, 1224334114816, 2888902377472, 334739013632, 2007897210880, 1589137899520, 3253437726720, 66031420199, 195819554767, 195819554767⟩

def zxR : ZT := .v 2165 (.u 2166 (.u 1083 (.v 1082 (.u 541 (.v 541 (.v 270 (.t) (.t)) (.t)) (.v 541 (.u 542 (.t) (.o)) (.t))) (.v 1623 (.u 541 (.t) (.t)) (.t))) (.v 1082 (.o) (.v 1623 (.u 1624 (.t) (.o)) (.t)))) (.o)) (.u 2165 (.v 3247 (.u 1082 (.v 2706 (.t) (.t)) (.u 1623 (.t) (.t))) (.u 1082 (.t) (.t))) (.v 3247 (.u 3248 (.u 2706 (.t) (.t)) (.o)) (.u 3247 (.v 3788 (.t) (.t)) (.v 3788 (.t) (.t)))))

def zvR : ZT := .v 2165 (.u 2381 (.t) (.u 3572 (.t) (.t))) (.u 2381 (.t) (.u 3572 (.t) (.v 3247 (.t) (.t))))

def sxR : List Strip := [⟨4454, 5716, 2227, 0, 2227, 63⟩, ⟨4009, 5404, 4330, 2166, 4332, 64⟩]

def svR : List Strip := [⟨0, 842, 4330, 4212, 4332, 54⟩, ⟨842, 2122, 4330, 4212, 8424, 64⟩, ⟨2122, 3300, 4330, 4212, 8424, 64⟩, ⟨3300, 4790, 4330, 4212, 8424, 64⟩]

theorem zBR : zeroB lR15 kRq (Cov_.insRecs RZR) tinyR 4763 4330 zxR zvR sxR svR = true := N.zeroB_of_N N.kRN_up (by decide +kernel)

/-- **All sorted shapes with `a ≤ 4763`, `b₂ ≤ 4330` have the margin 0**, from 16 records. -/
theorem zeroR (hR : ∀ r ∈ RZR, r.Claim (tablePhi (W15b198.tableR.map IntWave.toCoef))) : Cov (tablePhi (W15b198.tableR.map IntWave.toCoef)) 0 4763 0 4330 0 4330 :=
  cov_of_zeroB three_R15 lR15_is stepBounds_R15 good_R15 deg4_R15 hR zBR

end E99Hoop.Slim.W3
