module

public import E99Hoop.Slim.S08.LevGen
public import E99Hoop.Slim.S08.LevPart
public import E99Hoop.Slim.S02.K32_A_h9_768
public import E99Hoop.Slim.S02.KTip
public import E99Hoop.Slim.S04.Dat.B6D
import E99Hoop.Slim.S04.Dat.A144p4

@[expose] public section

/-! Written by `slimboard/S08/N1/mk_kern.py`; don't edit by hand. The kernel's theorems of the chunk A107: 5 levels of table A, layout h9_768_32,
in parts. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd

namespace E99Hoop.Slim.S04.Dat

namespace A107_

theorem k0 : Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 6 5 ((A107.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_0 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 0 ((A107.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_1 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 1 ((A107.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_2 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 2 ((A107.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_3 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 3 ((A107.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k0_4 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 4 ((A107.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k1 : Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 6 5 ((A107.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_0 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 0 ((A107.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_1 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 1 ((A107.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_2 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 2 ((A107.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_3 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 3 ((A107.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k1_4 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 4 ((A107.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k2 : Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 6 5 ((A107.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_0 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 0 ((A107.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_1 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 1 ((A107.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_2 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 2 ((A107.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_3 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 3 ((A107.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k2_4 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 4 ((A107.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k3 : Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 6 5 ((A107.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_0 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 0 ((A107.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_1 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 1 ((A107.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_2 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 2 ((A107.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_3 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 3 ((A107.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k3_4 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 4 ((A107.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k4 : Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 6 5 ((A107.getD 4 []).map PanE.p) = true := by decide +kernel
theorem k4_0 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 0 ((A107.getD 4 []).map PanE.p) = true := by decide +kernel
theorem k4_1 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 1 ((A107.getD 4 []).map PanE.p) = true := by decide +kernel
theorem k4_2 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 2 ((A107.getD 4 []).map PanE.p) = true := by decide +kernel
theorem k4_3 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 3 ((A107.getD 4 []).map PanE.p) = true := by decide +kernel
theorem k4_4 : Slim.S02.Lev.partOK Slim.S02.K32A_h9_768.l.P Slim.S02.Kn.lpH9s Slim.S02.K32A_h9_768.glob Slim.S02.K32A_h9_768.circ 6 4 ((A107.getD 4 []).map PanE.p) = true := by decide +kernel
theorem errs : errsB kA15N32 A107.flatten = true := by decide +kernel

theorem h0 : HoldL s32 32 W15b198.tableA ((A107.getD 0 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k0 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k0_0) k0_1) k0_2) k0_3) k0_4)
theorem h1 : HoldL s32 32 W15b198.tableA ((A107.getD 1 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k1 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k1_0) k1_1) k1_2) k1_3) k1_4)
theorem h2 : HoldL s32 32 W15b198.tableA ((A107.getD 2 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k2 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k2_0) k2_1) k2_2) k2_3) k2_4)
theorem h3 : HoldL s32 32 W15b198.tableA ((A107.getD 3 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k3 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k3_0) k3_1) k3_2) k3_3) k3_4)
theorem h4 : HoldL s32 32 W15b198.tableA ((A107.getD 4 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k4 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k4_0) k4_1) k4_2) k4_3) k4_4)

end A107_

open A107_ in
theorem A107_ok : ChunkG s32 32 W15b198.tableA kA15N32 A107 :=
  ⟨List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩, errs⟩

end E99Hoop.Slim.S04.Dat
