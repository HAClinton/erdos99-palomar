module

public import E99Hoop.Slim.S02.KA32_m7_384
public import E99Hoop.Slim.S02.KRoom32
public import E99Hoop.Slim.S04.Dat.B3D
public import E99Hoop.Slim.W6.Low
public import E99Hoop.Slim.W4.LevQ
import E99Hoop.Slim.W6.Fast.A058q

@[expose] public section

/-!
# Levels of the chunk A090 with the faster test function

Written by a script; don't edit by hand. Layout m7_384_32, 3 levels, margins in force.
-/

open E99Hoop E99Hoop.Slim E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

namespace E99Hoop.Slim.W6.L

namespace A090q_

theorem k0 : W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A090.getD 0 []).map PanE.p) = true := by decide +kernel
theorem k1 : W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A090.getD 1 []).map PanE.p) = true := by decide +kernel
theorem k2 : W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ ((A090.getD 2 []).map PanE.p) = true := by decide +kernel
theorem lay : W4.Q.layQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob = true := by decide +kernel
theorem turns : ∀ lev ∈ A090, ∀ e ∈ lev, e.p.n = Slim.S02.KA32_m7_384.l.P.n := by decide +kernel
theorem errs : errsB kA15N32 A090.flatten = true := by decide +kernel
theorem all : ∀ lev ∈ A090, W4.Q.panOKQ Slim.S02.KA32_m7_384.l.P Slim.S02.Kn.lpL32 Slim.S02.KA32_m7_384.glob Slim.S02.KA32_m7_384.circ (lev.map PanE.p) = true :=
  List.forall_mem_cons.2 ⟨k0, List.forall_mem_cons.2 ⟨k1, List.forall_mem_cons.2 ⟨k2, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

end A090q_

/-- **The chunk**, no hypothesis. -/
theorem A090_q : ChunkG s32 32 W15b198.tableA kA15N32 A090 :=
  (W4.Q.chunkQ Slim.S02.KBnd.perm_A Slim.S02.KA32_m7_384.tab_ok (Slim.S02.Kn.levRoom32_AM (J := 5) (by decide)) A090q_.lay rfl A090q_.all A090q_.turns A090q_.errs)

end E99Hoop.Slim.W6.L
