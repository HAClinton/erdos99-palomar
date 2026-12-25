module

public import E99Hoop.Slim.S02.K_R_m7_384
public import E99Hoop.Slim.S02.KFast
public import E99Hoop.Slim.S04.Dat.B2D
public import E99Hoop.Slim.W6.Low
public import E99Hoop.Slim.W6.Test
import E99Hoop.Slim.W6.Fast.R032f

@[expose] public section

/-!
# Levels of the chunk R036 with the faster test function

Written by a script; don't edit by hand. Layout m7_384, 4 levels, margins lowered by `cutM`.
-/

open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

namespace E99Hoop.Slim.W6.L

namespace R036f_

theorem k0 : W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R036)).getD 0 []).map PanE.p) = true := by decide +kernel
theorem k1 : W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R036)).getD 1 []).map PanE.p) = true := by decide +kernel
theorem k2 : W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R036)).getD 2 []).map PanE.p) = true := by decide +kernel
theorem k3 : W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (((low (R036)).getD 3 []).map PanE.p) = true := by decide +kernel
theorem lay : W5.layW Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob = true := by decide +kernel
theorem turns : ∀ lev ∈ (low (R036)), ∀ e ∈ lev, e.p.n = Slim.S02.KR_m7_384.l.P.n := by decide +kernel
theorem errs : errsB kR15N24 (low (R036)).flatten = true := by decide +kernel
theorem all : ∀ lev ∈ (low (R036)), W5.panOKF test Slim.S02.KR_m7_384.l.P Slim.S02.Kn.lpL Slim.S02.KR_m7_384.glob Slim.S02.KR_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, List.forall_mem_cons.2 ⟨k3, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩

end R036f_

/-- **The chunk**, no hypothesis. -/
theorem R036_f : ChunkOK W15b198.tableR kR15N24 (low (R036)) :=
  (W5.chunkF test_ok Slim.S02.KBnd.perm_R Slim.S02.KR_m7_384.tab_ok (Slim.S02.Kn.levRoom_RM (J := 5) (by decide)) R036f_.lay rfl R036f_.all R036f_.turns R036f_.errs).toOK

end E99Hoop.Slim.W6.L
