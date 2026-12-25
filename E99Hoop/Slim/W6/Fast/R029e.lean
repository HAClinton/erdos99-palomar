module

public import E99Hoop.Slim.S02.K_R_m7_192
public import E99Hoop.Slim.S02.KFast
public import E99Hoop.Slim.S04.Dat.B2D
public import E99Hoop.Slim.W6.Low
public import E99Hoop.Slim.W6.Test
import E99Hoop.Slim.W6.Fast.R029f

@[expose] public section

/-!
# Levels of the chunk R029 with the faster test function

Written by a script; don't edit by hand. Layout m7_192, 12 levels, margins in force.
-/

open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

namespace E99Hoop.Slim.W6.L

namespace R029e_

theorem k0 : W5.panOKF test Slim.S02.KR_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_192.glob Slim.S02.KR_m7_192.circ (((pick R029 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).getD 0 []).map PanE.p) = true := by decide +kernel
theorem k1 : W5.panOKF test Slim.S02.KR_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_192.glob Slim.S02.KR_m7_192.circ (((pick R029 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).getD 1 []).map PanE.p) = true := by decide +kernel
theorem k2 : W5.panOKF test Slim.S02.KR_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_192.glob Slim.S02.KR_m7_192.circ (((pick R029 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).getD 2 []).map PanE.p) = true := by decide +kernel
theorem k3 : W5.panOKF test Slim.S02.KR_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_192.glob Slim.S02.KR_m7_192.circ (((pick R029 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).getD 3 []).map PanE.p) = true := by decide +kernel
theorem k4 : W5.panOKF test Slim.S02.KR_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_192.glob Slim.S02.KR_m7_192.circ (((pick R029 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).getD 4 []).map PanE.p) = true := by decide +kernel
theorem k5 : W5.panOKF test Slim.S02.KR_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_192.glob Slim.S02.KR_m7_192.circ (((pick R029 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).getD 5 []).map PanE.p) = true := by decide +kernel
theorem k6 : W5.panOKF test Slim.S02.KR_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_192.glob Slim.S02.KR_m7_192.circ (((pick R029 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).getD 6 []).map PanE.p) = true := by decide +kernel
theorem k7 : W5.panOKF test Slim.S02.KR_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_192.glob Slim.S02.KR_m7_192.circ (((pick R029 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).getD 7 []).map PanE.p) = true := by decide +kernel
theorem k8 : W5.panOKF test Slim.S02.KR_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_192.glob Slim.S02.KR_m7_192.circ (((pick R029 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).getD 8 []).map PanE.p) = true := by decide +kernel
theorem k9 : W5.panOKF test Slim.S02.KR_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_192.glob Slim.S02.KR_m7_192.circ (((pick R029 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).getD 9 []).map PanE.p) = true := by decide +kernel
theorem k10 : W5.panOKF test Slim.S02.KR_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_192.glob Slim.S02.KR_m7_192.circ (((pick R029 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).getD 10 []).map PanE.p) = true := by decide +kernel
theorem k11 : W5.panOKF test Slim.S02.KR_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_192.glob Slim.S02.KR_m7_192.circ (((pick R029 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]).getD 11 []).map PanE.p) = true := by decide +kernel
theorem lay : W5.layW Slim.S02.KR_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_192.glob = true := by decide +kernel
theorem turns : ∀ lev ∈ (pick R029 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_192.l.P.n := by decide +kernel
theorem all : ∀ lev ∈ (pick R029 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]), W5.panOKF test Slim.S02.KR_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_192.glob Slim.S02.KR_m7_192.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end R029e_

/-- **The levels of the chunk hold**, no hypothesis. Their errors are tested with the covering. -/
theorem R029_e : ∀ lev ∈ (pick R029 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]), HoldL s24 24 W15b198.tableR (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_R (W5.panF test_ok Slim.S02.KR_m7_192.tab_ok (Slim.S02.Kn.levRoom_RM (J := 4) (by decide)) R029e_.lay (R029e_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact R029e_.turns lev hm e h1

end E99Hoop.Slim.W6.L
