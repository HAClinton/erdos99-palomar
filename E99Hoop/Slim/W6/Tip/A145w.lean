module

public import E99Hoop.Slim.S08.LevGen
public import E99Hoop.Slim.S08.LevPart
public import E99Hoop.Slim.S02.K32_A_h9_768
public import E99Hoop.Slim.S02.KTip
public import E99Hoop.Slim.S04.Dat.B7D
import E99Hoop.Slim.S04.Dat.A123p6

@[expose] public section

/-!
# Levels of the chunk A145, each evaluated whole or in few parts

Written by a script; don't edit by hand. Layout h9_768_32; the needed levels: 2 of 2.
-/

open E99Hoop E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

namespace E99Hoop.Slim.W6.Tip

theorem A145_k0 : Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 10 9 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem A145_k0_0 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 10 0 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem A145_k0_1 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 10 1 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem A145_k0_2 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 10 2 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem A145_k0_3 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 10 3 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem A145_k0_4 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 10 4 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem A145_k0_5 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 10 5 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem A145_k0_6 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 10 6 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem A145_k0_7 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 10 7 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem A145_k0_8 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 10 8 ((A145.getD 0 []).map PanE.p) = true := by decide +kernel
theorem A145_k1 : Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 10 2 ((A145.getD 1 []).map PanE.p) = true := by decide +kernel
theorem A145_k1_0 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 10 0 ((A145.getD 1 []).map PanE.p) = true := by decide +kernel
theorem A145_k1_1 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 10 1 ((A145.getD 1 []).map PanE.p) = true := by decide +kernel

theorem A145_h0 : HoldL s32 32 W15b198.tableA ((A145.getD 0 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) A145_k0 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil A145_k0_0) A145_k0_1) A145_k0_2) A145_k0_3) A145_k0_4) A145_k0_5) A145_k0_6) A145_k0_7) A145_k0_8)
theorem A145_h1 : HoldL s32 32 W15b198.tableA ((A145.getD 1 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) A145_k1 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil A145_k1_0) A145_k1_1)

end E99Hoop.Slim.W6.Tip
