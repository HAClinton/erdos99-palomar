module

public import E99Hoop.Slim.S08.LevGen
public import E99Hoop.Slim.S08.LevPart
public import E99Hoop.Slim.S02.K_R_m7_768
public import E99Hoop.Slim.S02.KFast
public import E99Hoop.Slim.S04.Dat.B7D
import E99Hoop.Slim.W6.Tip.R082w

@[expose] public section

/-!
# Levels of the chunk R085, each evaluated whole or in few parts

Written by a script; don't edit by hand. Layout m7_768; the needed levels: 9 of 9.
-/

open E99Hoop E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

namespace E99Hoop.Slim.W6.Tip

theorem R085_k0 : Slim.S02.Lev.headOK Slim.S02.KR_m7_768.l.P.con.st 25 2 ((R085.getD 0 []).map PanE.p) = true := by decide +kernel
theorem R085_k0_0 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 25 0 ((R085.getD 0 []).map PanE.p) = true := by decide +kernel
theorem R085_k0_1 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 25 1 ((R085.getD 0 []).map PanE.p) = true := by decide +kernel
theorem R085_k1 : Slim.S02.Lev.headOK Slim.S02.KR_m7_768.l.P.con.st 31 4 ((R085.getD 1 []).map PanE.p) = true := by decide +kernel
theorem R085_k1_0 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 31 0 ((R085.getD 1 []).map PanE.p) = true := by decide +kernel
theorem R085_k1_1 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 31 1 ((R085.getD 1 []).map PanE.p) = true := by decide +kernel
theorem R085_k1_2 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 31 2 ((R085.getD 1 []).map PanE.p) = true := by decide +kernel
theorem R085_k1_3 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 31 3 ((R085.getD 1 []).map PanE.p) = true := by decide +kernel
theorem R085_k2 : Slim.S02.Lev.headOK Slim.S02.KR_m7_768.l.P.con.st 25 2 ((R085.getD 2 []).map PanE.p) = true := by decide +kernel
theorem R085_k2_0 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 25 0 ((R085.getD 2 []).map PanE.p) = true := by decide +kernel
theorem R085_k2_1 : Slim.S02.Lev.partOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ 25 1 ((R085.getD 2 []).map PanE.p) = true := by decide +kernel
theorem R085_k3 : Slim.S02.Lev.panOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ ((R085.getD 3 []).map PanE.p) = true := by decide +kernel
theorem R085_k4 : Slim.S02.Lev.panOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ ((R085.getD 4 []).map PanE.p) = true := by decide +kernel
theorem R085_k5 : Slim.S02.Lev.panOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ ((R085.getD 5 []).map PanE.p) = true := by decide +kernel
theorem R085_k6 : Slim.S02.Lev.panOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ ((R085.getD 6 []).map PanE.p) = true := by decide +kernel
theorem R085_k7 : Slim.S02.Lev.panOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ ((R085.getD 7 []).map PanE.p) = true := by decide +kernel
theorem R085_k8 : Slim.S02.Lev.panOK Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ ((R085.getD 8 []).map PanE.p) = true := by decide +kernel

theorem R085_h0 : HoldL s24 24 W15b198.tableR ((R085.getD 0 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) R085_k0 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil R085_k0_0) R085_k0_1)
theorem R085_h1 : HoldL s24 24 W15b198.tableR ((R085.getD 1 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) R085_k1 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil R085_k1_0) R085_k1_1) R085_k1_2) R085_k1_3)
theorem R085_h2 : HoldL s24 24 W15b198.tableR ((R085.getD 2 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) R085_k2 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil R085_k2_0) R085_k2_1)
theorem R085_h3 : HoldL s24 24 W15b198.tableR ((R085.getD 3 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) R085_k3
theorem R085_h4 : HoldL s24 24 W15b198.tableR ((R085.getD 4 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) R085_k4
theorem R085_h5 : HoldL s24 24 W15b198.tableR ((R085.getD 5 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) R085_k5
theorem R085_h6 : HoldL s24 24 W15b198.tableR ((R085.getD 6 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) R085_k6
theorem R085_h7 : HoldL s24 24 W15b198.tableR ((R085.getD 7 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) R085_k7
theorem R085_h8 : HoldL s24 24 W15b198.tableR ((R085.getD 8 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) rfl (by decide +kernel) R085_k8

end E99Hoop.Slim.W6.Tip
