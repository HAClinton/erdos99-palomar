module

public import E99Hoop.Slim.S02.KA32_m7_768
public import E99Hoop.Slim.S02.KRoom32
public import E99Hoop.Slim.S04.Dat.B7D
public import E99Hoop.Slim.W6.Low
public import E99Hoop.Slim.W4.LevQ
import E99Hoop.Slim.W6.Fast.A138q

@[expose] public section

/-!
# Levels of the chunk A139 with the faster test function

Written by a script; don't edit by hand. Layout m7_768_32, 1 levels, margins in force.
-/

open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

namespace E99Hoop.Slim.W6.L

namespace A139q_

theorem k0 : W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (((pick A139 [0]).getD 0 []).map PanE.p) = true := by decide +kernel
theorem lay : W4.Q.layQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob = true := by decide +kernel
theorem turns : ∀ lev ∈ (pick A139 [0]), ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_768.l.P.n := by decide +kernel
theorem all : ∀ lev ∈ (pick A139 [0]), W4.Q.panOKQ Slim.S02.KA32_m7_768.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_768.glob Slim.S02.KA32_m7_768.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, fun _ h => absurd h List.not_mem_nil⟩

end A139q_

/-- **The levels of the chunk hold**, no hypothesis. Their errors are those near a tip and are tested with the covering. -/
theorem A139_q : ∀ lev ∈ (pick A139 [0]), HoldL s32 32 W15b198.tableA (lev.map PanE.p) := fun lev hm =>
  holdL_of Slim.S02.KBnd.perm_A (W4.Q.panQ Slim.S02.KA32_m7_768.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 6) (by decide)) A139q_.lay (A139q_.all lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact A139q_.turns lev hm e h1

end E99Hoop.Slim.W6.L
