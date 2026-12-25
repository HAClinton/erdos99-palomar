module

public import E99Hoop.Slim.S02.K_R_m7_384
public import E99Hoop.Slim.S02.KFast
public import E99Hoop.Slim.S04.Dat.B2D
public import E99Hoop.Slim.W6.Low
public import E99Hoop.Slim.W6.Test
import E99Hoop.Slim.W6.Fast.R002f

@[expose] public section

/-!
# Levels of the chunk R020 with the faster test function

Written by a script; don't edit by hand. Layout m7_384, 14 levels, margins lowered by `cutM`.
-/

open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

namespace E99Hoop.Slim.W6.L

namespace R020f_

theorem k0 : W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).getD 0 []).map PanE.p) = true := by decide +kernel
theorem k1 : W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).getD 1 []).map PanE.p) = true := by decide +kernel
theorem k2 : W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).getD 2 []).map PanE.p) = true := by decide +kernel
theorem k3 : W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).getD 3 []).map PanE.p) = true := by decide +kernel
theorem k4 : W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).getD 4 []).map PanE.p) = true := by decide +kernel
theorem k5 : W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).getD 5 []).map PanE.p) = true := by decide +kernel
theorem k6 : W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).getD 6 []).map PanE.p) = true := by decide +kernel
theorem k7 : W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).getD 7 []).map PanE.p) = true := by decide +kernel
theorem k8 : W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).getD 8 []).map PanE.p) = true := by decide +kernel
theorem k9 : W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).getD 9 []).map PanE.p) = true := by decide +kernel
theorem k10 : W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).getD 10 []).map PanE.p) = true := by decide +kernel
theorem k11 : W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).getD 11 []).map PanE.p) = true := by decide +kernel
theorem k12 : W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).getD 12 []).map PanE.p) = true := by decide +kernel
theorem k13 : W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).getD 13 []).map PanE.p) = true := by decide +kernel
theorem lay : W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true := by decide +kernel
theorem turns : ∀ lev ∈ (low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n := by decide +kernel
theorem errs : errsB kR15N24 (low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])).flatten = true := by decide +kernel
theorem all : ∀ lev ∈ (low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, List.forall_mem_cons.2 ⟨k13, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end R020f_

/-- **The chunk**, no hypothesis. -/
theorem R020_f : ChunkOK W15b198.tableR kR15N24 (low (pick R020 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R020f_.lay rfl R020f_.all R020f_.turns R020f_.errs).toOK

end E99Hoop.Slim.W6.L
