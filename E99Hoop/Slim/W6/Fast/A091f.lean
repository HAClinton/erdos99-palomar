module

public import E99Hoop.Slim.S02.K_A_m7_192
public import E99Hoop.Slim.S02.KFast
public import E99Hoop.Slim.S04.Dat.B3D
public import E99Hoop.Slim.W6.Low
public import E99Hoop.Slim.W6.Test
import E99Hoop.Slim.W6.Fast.A085f

@[expose] public section

/-!
# Levels of the chunk A091 with the faster test function

Written by a script; don't edit by hand. Layout m7_192, 3 levels, margins lowered by `cutM`.
-/

open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

namespace E99Hoop.Slim.W6.L

namespace A091f_

theorem k0 : W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A091)).getD 0 []).map PanE.p) = true := by decide +kernel
theorem k1 : W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A091)).getD 1 []).map PanE.p) = true := by decide +kernel
theorem k2 : W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((low (A091)).getD 2 []).map PanE.p) = true := by decide +kernel
theorem lay : W5.layW Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob = true := by decide +kernel
theorem turns : ∀ lev ∈ (low (A091)), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_192.l.P.n := by decide +kernel
theorem errs : errsB kA15N24 (low (A091)).flatten = true := by decide +kernel
theorem all : ∀ lev ∈ (low (A091)), W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

end A091f_

/-- **The chunk**, no hypothesis. -/
theorem A091_f : ChunkOK W15b198.tableA kA15N24 (low (A091)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_A Slim.S02.KA_m7_192.tab_ok (Slim.S02.Kn.levRoom_AM (J := 4) (by decide)) A091f_.lay rfl A091f_.all A091f_.turns A091f_.errs).toOK

end E99Hoop.Slim.W6.L
