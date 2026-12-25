module

public import E99Hoop.Slim.S08.LevGen
public import E99Hoop.Slim.S08.LevPart
public import E99Hoop.Slim.S02.K32_A_h9_768
public import E99Hoop.Slim.S02.KTip
public import E99Hoop.Slim.S04.Dat.B6D
public import E99Hoop.Slim.S04.Dat.A117p1
public import E99Hoop.Slim.S04.Dat.A117p2
public import E99Hoop.Slim.S04.Dat.A117p3
public import E99Hoop.Slim.S04.Dat.A117p4
public import E99Hoop.Slim.S04.Dat.A117p5
public import E99Hoop.Slim.S04.Dat.A117p6
public import E99Hoop.Slim.S04.Dat.A117p7
public import E99Hoop.Slim.S04.Dat.A117p8
public import E99Hoop.Slim.S04.Dat.A117p9
public import E99Hoop.Slim.S04.Dat.A117p10

@[expose] public section

/-! Written by `slimboard/S08/N1/mk_kern.py`; don't edit by hand. The kernel's theorems of the chunk A117: 4 levels of table A, layout h9_768_32,
in parts. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd

namespace E99Hoop.Slim.S04.Dat

namespace A117_

theorem k1 : Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 12 3 ((A117.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k2 : Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 12 3 ((A117.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k3 : Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 12 3 ((A117.getD 3 []).map PanE.p) = true := by decide +kernel
theorem h0 : HoldL s32 32 W15b198.tableA ((A117.getD 0 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k0
theorem h1 : HoldL s32 32 W15b198.tableA ((A117.getD 1 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k1 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k1_0) k1_1) k1_2)
theorem h2 : HoldL s32 32 W15b198.tableA ((A117.getD 2 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k2 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k2_0) k2_1) k2_2)
theorem h3 : HoldL s32 32 W15b198.tableA ((A117.getD 3 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k3 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k3_0) k3_1) k3_2)

end A117_

open A117_ in
theorem A117_holds : ∀ lev ∈ A117, HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩

end E99Hoop.Slim.S04.Dat
