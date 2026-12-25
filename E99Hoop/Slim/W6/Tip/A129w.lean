module

public import E99Hoop.Slim.S08.LevGen
public import E99Hoop.Slim.S08.LevPart
public import E99Hoop.Slim.S02.KA32_m7_768
public import E99Hoop.Slim.S02.KRoom32
public import E99Hoop.Slim.S04.Dat.B7D
import E99Hoop.Slim.W6.Tip.A127w

@[expose] public section

/-!
# Levels of the chunk A129, each evaluated whole or in few parts

Written by a script; don't edit by hand. Layout m7_768_32; the needed levels: 3 of 3.
-/

open E99Hoop E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

namespace E99Hoop.Slim.W6.Tip

theorem A129_k0 : Slim.S02.Lev.headOK Slim.S02.KA32_m7_768.l.P.con.st 49 4 ((A129.getD 0 []).map PanE.p) = true := by decide +kernel
theorem A129_k0_0 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 49 0 ((A129.getD 0 []).map PanE.p) = true := by decide +kernel
theorem A129_k0_1 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 49 1 ((A129.getD 0 []).map PanE.p) = true := by decide +kernel
theorem A129_k0_2 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 49 2 ((A129.getD 0 []).map PanE.p) = true := by decide +kernel
theorem A129_k0_3 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 49 3 ((A129.getD 0 []).map PanE.p) = true := by decide +kernel
theorem A129_k1 : Slim.S02.Lev.headOK Slim.S02.KA32_m7_768.l.P.con.st 52 2 ((A129.getD 1 []).map PanE.p) = true := by decide +kernel
theorem A129_k1_0 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 52 0 ((A129.getD 1 []).map PanE.p) = true := by decide +kernel
theorem A129_k1_1 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 52 1 ((A129.getD 1 []).map PanE.p) = true := by decide +kernel
theorem A129_k2 : Slim.S02.Lev.headOK Slim.S02.KA32_m7_768.l.P.con.st 43 4 ((A129.getD 2 []).map PanE.p) = true := by decide +kernel
theorem A129_k2_0 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 43 0 ((A129.getD 2 []).map PanE.p) = true := by decide +kernel
theorem A129_k2_1 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 43 1 ((A129.getD 2 []).map PanE.p) = true := by decide +kernel
theorem A129_k2_2 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 43 2 ((A129.getD 2 []).map PanE.p) = true := by decide +kernel
theorem A129_k2_3 : Slim.S02.Lev.partOK Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ 43 3 ((A129.getD 2 []).map PanE.p) = true := by decide +kernel

theorem A129_h0 : HoldL s32 32 W15b198.tableA ((A129.getD 0 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) rfl (by decide +kernel) A129_k0 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil A129_k0_0) A129_k0_1) A129_k0_2) A129_k0_3)
theorem A129_h1 : HoldL s32 32 W15b198.tableA ((A129.getD 1 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) rfl (by decide +kernel) A129_k1 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil A129_k1_0) A129_k1_1)
theorem A129_h2 : HoldL s32 32 W15b198.tableA ((A129.getD 2 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) rfl (by decide +kernel) A129_k2 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil A129_k2_0) A129_k2_1) A129_k2_2) A129_k2_3)

end E99Hoop.Slim.W6.Tip
