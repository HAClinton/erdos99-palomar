module

public import E99Hoop.Slim.S08.LevGen
public import E99Hoop.Slim.S08.LevPart
public import E99Hoop.Slim.S02.K_R_g9_768
public import E99Hoop.Slim.S02.KTip
public import E99Hoop.Slim.S04.Dat.B7D
import E99Hoop.Slim.S04.Dat.R066

@[expose] public section

/-!
# Levels of the chunk R082, each evaluated whole or in few parts

Written by a script; don't edit by hand. Layout g9_768; the needed levels: 1 of 6.
-/

open E99Hoop E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

namespace E99Hoop.Slim.W6.Tip

theorem R082_k5 : Slim.S02.Lev.headOK Slim.S02.KR_g9_768.l.P.con.st 19 3 ((R082.getD 5 []).map PanE.p) = true := by decide +kernel
theorem R082_k5_0 : Slim.S02.Lev.partOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ 19 0 ((R082.getD 5 []).map PanE.p) = true := by decide +kernel
theorem R082_k5_1 : Slim.S02.Lev.partOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ 19 1 ((R082.getD 5 []).map PanE.p) = true := by decide +kernel
theorem R082_k5_2 : Slim.S02.Lev.partOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ 19 2 ((R082.getD 5 []).map PanE.p) = true := by decide +kernel

theorem R082_h5 : HoldL s24 24 W15b198.tableR ((R082.getD 5 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R082_k5 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil R082_k5_0) R082_k5_1) R082_k5_2)

end E99Hoop.Slim.W6.Tip
