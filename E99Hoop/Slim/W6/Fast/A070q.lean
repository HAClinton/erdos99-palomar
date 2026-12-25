module

public import E99Hoop.Slim.S02.KA32_m7_384
public import E99Hoop.Slim.S02.KRoom32
public import E99Hoop.Slim.S04.Dat.B3D
public import E99Hoop.Slim.W6.Low
public import E99Hoop.Slim.W4.LevQ
import E99Hoop.Slim.W6.Fast.A052q

@[expose] public section

/-!
# Levels of the chunk A070 with the faster test function

Written by a script; don't edit by hand. Layout m7_384_32, 13 levels, margins in force.
-/

open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

namespace E99Hoop.Slim.W6.L

namespace A070q_

theorem k0 : W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]).getD 0 []).map PanE.p) = true := by decide +kernel
theorem k1 : W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]).getD 1 []).map PanE.p) = true := by decide +kernel
theorem k2 : W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]).getD 2 []).map PanE.p) = true := by decide +kernel
theorem k3 : W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]).getD 3 []).map PanE.p) = true := by decide +kernel
theorem k4 : W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]).getD 4 []).map PanE.p) = true := by decide +kernel
theorem k5 : W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]).getD 5 []).map PanE.p) = true := by decide +kernel
theorem k6 : W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]).getD 6 []).map PanE.p) = true := by decide +kernel
theorem k7 : W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]).getD 7 []).map PanE.p) = true := by decide +kernel
theorem k8 : W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]).getD 8 []).map PanE.p) = true := by decide +kernel
theorem k9 : W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]).getD 9 []).map PanE.p) = true := by decide +kernel
theorem k10 : W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]).getD 10 []).map PanE.p) = true := by decide +kernel
theorem k11 : W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]).getD 11 []).map PanE.p) = true := by decide +kernel
theorem k12 : W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (((pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]).getD 12 []).map PanE.p) = true := by decide +kernel
theorem lay : W4.Q.layQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob = true := by decide +kernel
theorem turns : ∀ lev ∈ (pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]), ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_384.l.P.n := by decide +kernel
theorem errs : errsB kA15N32 (pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]).flatten = true := by decide +kernel
theorem all : ∀ lev ∈ (pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]), W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, List.forall_mem_cons.2 ⟨k4, List.forall_mem_cons.2 ⟨k5, List.forall_mem_cons.2 ⟨k6, List.forall_mem_cons.2 ⟨k7, List.forall_mem_cons.2 ⟨k8, List.forall_mem_cons.2 ⟨k9, List.forall_mem_cons.2 ⟨k10, List.forall_mem_cons.2 ⟨k11, List.forall_mem_cons.2 ⟨k12, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end A070q_

/-- **The chunk**, no hypothesis. -/
theorem A070_q : ChunkG s32 32 W15b198.tableA kA15N32 (pick A070 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]) :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_384.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 5) (by decide)) A070q_.lay rfl A070q_.all A070q_.turns A070q_.errs)

end E99Hoop.Slim.W6.L
