module

public import E99Hoop.Slim.S08.LevGen
public import E99Hoop.Slim.S08.LevPart
public import E99Hoop.Slim.S02.K32_A_h9_768
public import E99Hoop.Slim.S02.KTip
public import E99Hoop.Slim.S04.Dat.B6D
public import E99Hoop.Slim.S04.Dat.A123p1
public import E99Hoop.Slim.S04.Dat.A123p2
public import E99Hoop.Slim.S04.Dat.A123p3
public import E99Hoop.Slim.S04.Dat.A123p4
public import E99Hoop.Slim.S04.Dat.A123p5
public import E99Hoop.Slim.S04.Dat.A123p6

@[expose] public section

/-! Written by `slimboard/S08/N1/mk_kern.py`; don't edit by hand. The kernel's theorems of the chunk A123: 4 levels of table A, layout h9_768_32,
in parts. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd

namespace E99Hoop.Slim.S04.Dat

namespace A123_

theorem k0 : Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 12 3 ((A123.getD 0 []).map PanE.p) = true := by decide +kernel
theorem h0 : HoldL s32 32 W15b198.tableA ((A123.getD 0 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k0 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k0_0) k0_1) k0_2)
theorem h1 : HoldL s32 32 W15b198.tableA ((A123.getD 1 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k1
theorem h2 : HoldL s32 32 W15b198.tableA ((A123.getD 2 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k2
theorem h3 : HoldL s32 32 W15b198.tableA ((A123.getD 3 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k3

end A123_

open A123_ in
theorem A123_holds : ∀ lev ∈ A123, HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩

end E99Hoop.Slim.S04.Dat
