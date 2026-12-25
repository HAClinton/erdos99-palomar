module

public import E99Hoop.Slim.S08.LevGen
public import E99Hoop.Slim.S08.LevPart
public import E99Hoop.Slim.S02.K32_A_h9_768
public import E99Hoop.Slim.S02.KTip
public import E99Hoop.Slim.S04.Dat.B6D
public import E99Hoop.Slim.S04.Dat.A112p1
public import E99Hoop.Slim.S04.Dat.A112p2
public import E99Hoop.Slim.S04.Dat.A112p3
public import E99Hoop.Slim.S04.Dat.A112p4
public import E99Hoop.Slim.S04.Dat.A112p5

@[expose] public section

/-! Written by `slimboard/S08/N1/mk_kern.py`; don't edit by hand. The kernel's theorems of the chunk A112: 5 levels of table A, layout h9_768_32,
in parts. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd

namespace E99Hoop.Slim.S04.Dat

namespace A112_

theorem errs : errsB kA15N32 A112.flatten = true := by decide +kernel

theorem h0 : HoldL s32 32 W15b198.tableA ((A112.getD 0 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k0
theorem h1 : HoldL s32 32 W15b198.tableA ((A112.getD 1 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k1
theorem h2 : HoldL s32 32 W15b198.tableA ((A112.getD 2 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k2
theorem h3 : HoldL s32 32 W15b198.tableA ((A112.getD 3 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k3
theorem h4 : HoldL s32 32 W15b198.tableA ((A112.getD 4 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k4

end A112_

open A112_ in
theorem A112_ok : ChunkG s32 32 W15b198.tableA kA15N32 A112 :=
  ⟨List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩, errs⟩

end E99Hoop.Slim.S04.Dat
