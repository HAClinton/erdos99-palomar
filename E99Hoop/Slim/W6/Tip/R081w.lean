module

public import E99Hoop.Slim.S08.LevGen
public import E99Hoop.Slim.S08.LevPart
public import E99Hoop.Slim.S02.K_R_m7_768
public import E99Hoop.Slim.S02.KFast
public import E99Hoop.Slim.S04.Dat.B7D
import E99Hoop.Slim.W6.Tip.R076w

@[expose] public section

/-!
# Levels of the chunk R081, each evaluated whole or in few parts

Written by a script; don't edit by hand. Layout m7_768; the needed levels: 1 of 5.
-/

open E99Hoop E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

namespace E99Hoop.Slim.W6.Tip

theorem R081_k2 : Slim.S02.Lev.headOK Slim.S02.KR_m7_768.l.P.con.st 36 3 ((R081.getD 2 []).map PanE.p) = true := by decide +kernel
theorem R081_k2_0 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 36 0 ((R081.getD 2 []).map PanE.p) = true := by decide +kernel
theorem R081_k2_1 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 36 1 ((R081.getD 2 []).map PanE.p) = true := by decide +kernel
theorem R081_k2_2 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 36 2 ((R081.getD 2 []).map PanE.p) = true := by decide +kernel

theorem R081_h2 : HoldL s24 24 W15b198.tableR ((R081.getD 2 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) R081_k2 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil R081_k2_0) R081_k2_1) R081_k2_2)

end E99Hoop.Slim.W6.Tip
