module

public import E99Hoop.Slim.S08.LevGen
public import E99Hoop.Slim.S08.LevPart
public import E99Hoop.Slim.S02.K_R_g9_768
public import E99Hoop.Slim.S02.KTip
public import E99Hoop.Slim.S04.Dat.B5D
import E99Hoop.Slim.S04.Dat.R065

@[expose] public section

/-! Written by `slimboard/S08/N1/mk_kern.py`; don't edit by hand. The kernel's theorems of the chunk R067: 8 levels of table R, layout g9_768,
in parts. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

open E99Hoop E99Hoop.PairCert E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd

namespace E99Hoop.Slim.S04.Dat

namespace R067_

theorem k0 : Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R067.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k1 : Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R067.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k2 : Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R067.getD 2 []).map PanE.p) = true := by decide +kernel
theorem k3 : Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R067.getD 3 []).map PanE.p) = true := by decide +kernel
theorem k4 : Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R067.getD 4 []).map PanE.p) = true := by decide +kernel
theorem k5 : Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R067.getD 5 []).map PanE.p) = true := by decide +kernel
theorem k6 : Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R067.getD 6 []).map PanE.p) = true := by decide +kernel
theorem k7 : Slim.S02.Lev.panOK Slim.S02.KR_g9_768.l.P Slim.S02.Kn.lpG9 Slim.S02.KR_g9_768.glob Slim.S02.KR_g9_768.circ ((R067.getD 7 []).map PanE.p) = true := by decide +kernel
theorem h0 : HoldL s24 24 W15b198.tableR ((R067.getD 0 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k0
theorem h1 : HoldL s24 24 W15b198.tableR ((R067.getD 1 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k1
theorem h2 : HoldL s24 24 W15b198.tableR ((R067.getD 2 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k2
theorem h3 : HoldL s24 24 W15b198.tableR ((R067.getD 3 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k3
theorem h4 : HoldL s24 24 W15b198.tableR ((R067.getD 4 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k4
theorem h5 : HoldL s24 24 W15b198.tableR ((R067.getD 5 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k5
theorem h6 : HoldL s24 24 W15b198.tableR ((R067.getD 6 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k6
theorem h7 : HoldL s24 24 W15b198.tableR ((R067.getD 7 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_R Slim.S02.KR_g9_768.tab_ok (Slim.S02.Kn.levRoom_RG (J := 6) (by decide)) rfl (by decide +kernel) k7

end R067_

open R067_ in
theorem R067_holds : ∀ lev ∈ R067, HoldL s24 24 W15b198.tableR (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2, List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, List.forall_mem_cons.2 ⟨h5, List.forall_mem_cons.2 ⟨h6, List.forall_mem_cons.2 ⟨h7, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩

end E99Hoop.Slim.S04.Dat
