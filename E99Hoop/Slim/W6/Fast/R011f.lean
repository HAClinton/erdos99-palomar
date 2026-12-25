module

public import E99Hoop.Slim.S02.K_R_m7_768
public import E99Hoop.Slim.S02.KFast
public import E99Hoop.Slim.S04.Dat.R011D
public import E99Hoop.Slim.W6.Low
public import E99Hoop.Slim.W6.Test

@[expose] public section

/-!
# Levels of the chunk R011 with the faster test function

Written by a script; don't edit by hand. Layout m7_768, 10 levels, margins lowered by `cutM`.
-/

open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

namespace E99Hoop.Slim.W6.L

namespace R011f_

theorem k0 : W5.panOKF test Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ (((low (pick R011 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])).getD 0 []).map PanE.p) = true := by decide +kernel
theorem k1 : W5.panOKF test Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ (((low (pick R011 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])).getD 1 []).map PanE.p) = true := by decide +kernel
theorem k2 : W5.panOKF test Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ (((low (pick R011 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])).getD 2 []).map PanE.p) = true := by decide +kernel
theorem k3 : W5.panOKF test Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ (((low (pick R011 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])).getD 3 []).map PanE.p) = true := by decide +kernel
theorem k4 : W5.panOKF test Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ (((low (pick R011 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])).getD 4 []).map PanE.p) = true := by decide +kernel
theorem k5 : W5.panOKF test Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ (((low (pick R011 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])).getD 5 []).map PanE.p) = true := by decide +kernel
theorem k6 : W5.panOKF test Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ (((low (pick R011 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])).getD 6 []).map PanE.p) = true := by decide +kernel
theorem k7 : W5.panOKF test Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ (((low (pick R011 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])).getD 7 []).map PanE.p) = true := by decide +kernel
theorem k8 : W5.panOKF test Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ (((low (pick R011 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])).getD 8 []).map PanE.p) = true := by decide +kernel
theorem k9 : W5.panOKF test Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ (((low (pick R011 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])).getD 9 []).map PanE.p) = true := by decide +kernel
theorem lay : W5.layW Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob = true := by decide +kernel
theorem turns : ∀ lev ∈ (low (pick R011 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_768.l.P.n := by decide +kernel
theorem errs : errsB kR15N24 (low (pick R011 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])).flatten = true := by decide +kernel
theorem all : ∀ lev ∈ (low (pick R011 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])), W5.panOKF test Slim.S02.KR_m7_768.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_768.glob Slim.S02.KR_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end R011f_

/-- **The chunk**, no hypothesis. -/
theorem R011_f : ChunkOK W15b198.tableR kR15N24 (low (pick R011 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_768.tab_ok (Slim.S02.Kn.levRoom_RM (J := 6) (by decide)) R011f_.lay rfl R011f_.all R011f_.turns R011f_.errs).toOK

end E99Hoop.Slim.W6.L
