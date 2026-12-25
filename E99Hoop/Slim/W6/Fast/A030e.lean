module

public import E99Hoop.Slim.S02.K_A_m7_192
public import E99Hoop.Slim.S02.KFast
public import E99Hoop.Slim.S04.Dat.B2D
public import E99Hoop.Slim.W6.Low
public import E99Hoop.Slim.W6.Test
import E99Hoop.Slim.W6.Tip.A133w

@[expose] public section

/-!
# Levels of the chunk A030 with the faster test function

Written by a script; don't edit by hand. Layout m7_192, 3 levels, margins in force.
-/

open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

namespace E99Hoop.Slim.W6.L

namespace A030e_

theorem k0 : W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A030 [12, 13, 14]).getD 0 []).map PanE.p) = true := by decide +kernel
theorem k1 : W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A030 [12, 13, 14]).getD 1 []).map PanE.p) = true := by decide +kernel
theorem k2 : W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (((pick A030 [12, 13, 14]).getD 2 []).map PanE.p) = true := by decide +kernel
theorem lay : W5.layW Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob = true := by decide +kernel
theorem turns : ∀ lev ∈ (pick A030 [12, 13, 14]), ∀ e ∈ lev, e.p.n = Slim.S02.KA_m7_192.l.P.n := by decide +kernel
theorem all : ∀ lev ∈ (pick A030 [12, 13, 14]), W5.panOKF test Slim.S02.KA_m7_192.l.P Slim.S02.Kn.lpL Slim.S02.KA_m7_192.glob Slim.S02.KA_m7_192.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

end A030e_

/-- **The levels of the chunk hold**, no hypothesis. Their errors are tested with the covering. -/
theorem A030_e : ∀ lev ∈ (pick A030 [12, 13, 14]), HoldL s24 24 W15b198.tableA (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_A (W5.panF test_ok Slim.S02.KA_m7_192.tab_ok (Slim.S02.Kn.levRoom_AM (J := 4) (by decide)) A030e_.lay (A030e_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact A030e_.turns lev hm e h1

end E99Hoop.Slim.W6.L
