module

public import E99Hoop.Slim.S08.LevGen
public import E99Hoop.Slim.S02.K_R_g9_768
public import E99Hoop.Slim.S02.KTip
public import E99Hoop.Slim.S04.Dat.B5D

@[expose] public section

/-!
# Levels of the chunk R068, each evaluated whole

Written by a script; don't edit by hand. Layout g9_768; the needed levels: 5 of 12.
-/

open E99Hoop E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

namespace E99Hoop.Slim.W6.Tip

theorem R068_k0 : Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R068.getD 0 []).map PanE.p) = true := by decide +kernel
theorem R068_k1 : Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R068.getD 1 []).map PanE.p) = true := by decide +kernel
theorem R068_k2 : Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R068.getD 2 []).map PanE.p) = true := by decide +kernel
theorem R068_k3 : Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R068.getD 3 []).map PanE.p) = true := by decide +kernel
theorem R068_k4 : Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R068.getD 4 []).map PanE.p) = true := by decide +kernel

theorem R068_h0 : HoldL s24 24 W15b198.tableR ((R068.getD 0 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R068_k0
theorem R068_h1 : HoldL s24 24 W15b198.tableR ((R068.getD 1 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R068_k1
theorem R068_h2 : HoldL s24 24 W15b198.tableR ((R068.getD 2 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R068_k2
theorem R068_h3 : HoldL s24 24 W15b198.tableR ((R068.getD 3 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R068_k3
theorem R068_h4 : HoldL s24 24 W15b198.tableR ((R068.getD 4 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) R068_k4

end E99Hoop.Slim.W6.Tip
