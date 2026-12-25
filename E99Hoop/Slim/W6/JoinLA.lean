module

public import E99Hoop.Slim.W6.Low
public import E99Hoop.Slim.S08.LevGen
public import E99Hoop.Slim.S08.LevPart
public import E99Hoop.Slim.S08.LevPair
public import E99Hoop.Slim.S02.K32_A_h9_768
public import E99Hoop.Slim.S02.KTip
public import E99Hoop.Slim.S04.Dat.B6D
public import E99Hoop.Slim.S04.Dat.A113p3
public import E99Hoop.Slim.S04.Dat.A113p4
public import E99Hoop.Slim.S04.Dat.A113p5
public import E99Hoop.Slim.S04.Dat.A113p6
public import E99Hoop.Slim.S04.Dat.A113p7
public import E99Hoop.Slim.S04.Dat.A113p8
public import E99Hoop.Slim.S04.Dat.A113p9
public import E99Hoop.Slim.S04.Dat.A118p5
public import E99Hoop.Slim.S04.Dat.A121p1
public import E99Hoop.Slim.S04.Dat.A121p2
public import E99Hoop.Slim.S04.Dat.A121p3
public import E99Hoop.Slim.S04.Dat.B7D
public import E99Hoop.Slim.S04.Dat.A131p1
public import E99Hoop.Slim.S04.Dat.A131p2
public import E99Hoop.Slim.S04.Dat.A131p3
public import E99Hoop.Slim.S04.Dat.A132p8
public import E99Hoop.Slim.S04.Dat.A132p9
public import E99Hoop.Slim.S04.Dat.A132p10
public import E99Hoop.Slim.S04.Dat.A132p11
public import E99Hoop.Slim.S04.Dat.A132p12
public import E99Hoop.Slim.S04.Dat.A134p1
public import E99Hoop.Slim.S04.Dat.A134p2
public import E99Hoop.Slim.S04.Dat.A135p3
public import E99Hoop.Slim.S04.Dat.A136p4
public import E99Hoop.Slim.S04.Dat.A144p4

@[expose] public section

/-!
# The needed levels of trimmed chunks of table A

Written by a script; don't edit by hand.
-/

open E99Hoop E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd E99Hoop.Slim.S04.Dat

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 100000000
set_option Elab.async false

namespace E99Hoop.Slim.W6.L

open E99Hoop.Slim.S04.Dat.A113_ in
theorem A113_h2 : HoldL s32 32 W15b198.tableA ((A113.getD 2 []).map PanE.p) := HoldL.split 1 (holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k2) (holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k2b)

open E99Hoop.Slim.S04.Dat.A113_ in
theorem A113_h3 : HoldL s32 32 W15b198.tableA ((A113.getD 3 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k3

open E99Hoop.Slim.S04.Dat.A113_ in
theorem A113_h4 : HoldL s32 32 W15b198.tableA ((A113.getD 4 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k4

open E99Hoop.Slim.S04.Dat.A113_ in
theorem A113_h5 : HoldL s32 32 W15b198.tableA ((A113.getD 5 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k5

open E99Hoop.Slim.S04.Dat.A113_ in
theorem A113_h6 : HoldL s32 32 W15b198.tableA ((A113.getD 6 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k6

open E99Hoop.Slim.S04.Dat.A113_ in
theorem A113_h7 : HoldL s32 32 W15b198.tableA ((A113.getD 7 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k7

open E99Hoop.Slim.S04.Dat.A113_ in
theorem A113_h8 : HoldL s32 32 W15b198.tableA ((A113.getD 8 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k8

/-- The needed levels of the chunk A113: 7 of 10. -/
theorem A113_z : ∀ lev ∈ pick A113 [2, 3, 4, 5, 6, 7, 8], HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨A113_h2, List.forall_mem_cons.2 ⟨A113_h3, List.forall_mem_cons.2 ⟨A113_h4, List.forall_mem_cons.2 ⟨A113_h5, List.forall_mem_cons.2 ⟨A113_h6, List.forall_mem_cons.2 ⟨A113_h7, List.forall_mem_cons.2 ⟨A113_h8, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩

open E99Hoop.Slim.S04.Dat.A118_ in
theorem A118_h4 : HoldL s32 32 W15b198.tableA ((A118.getD 4 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k4

/-- The needed levels of the chunk A118: 1 of 5. -/
theorem A118_z : ∀ lev ∈ pick A118 [4], HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨A118_h4, fun _ h => absurd h List.not_mem_nil⟩

open E99Hoop.Slim.S04.Dat.A121_ in
theorem A121_h0 : HoldL s32 32 W15b198.tableA ((A121.getD 0 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k0

open E99Hoop.Slim.S04.Dat.A121_ in
theorem A121_h1 : HoldL s32 32 W15b198.tableA ((A121.getD 1 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k1

open E99Hoop.Slim.S04.Dat.A121_ in
theorem A121_h2 : HoldL s32 32 W15b198.tableA ((A121.getD 2 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k2

/-- The needed levels of the chunk A121: 3 of 5. -/
theorem A121_z : ∀ lev ∈ pick A121 [0, 1, 2], HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨A121_h0, List.forall_mem_cons.2 ⟨A121_h1, List.forall_mem_cons.2 ⟨A121_h2, fun _ h => absurd h List.not_mem_nil⟩⟩⟩

/-- The parts are all tests of the level. -/
theorem A131_k0 : Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 38 2 ((A131.getD 0 []).map PanE.p) = true := by decide +kernel

open E99Hoop.Slim.S04.Dat.A131_ in
theorem A131_h0 : HoldL s32 32 W15b198.tableA ((A131.getD 0 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) A131_k0 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k0_0) k0_1)

open E99Hoop.Slim.S04.Dat.A131_ in
theorem A131_h1 : HoldL s32 32 W15b198.tableA ((A131.getD 1 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k1

/-- The needed levels of the chunk A131: 2 of 3. -/
theorem A131_z : ∀ lev ∈ pick A131 [0, 1], HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨A131_h0, List.forall_mem_cons.2 ⟨A131_h1, fun _ h => absurd h List.not_mem_nil⟩⟩

/-- The parts are all tests of the level. -/
theorem A132_k2 : Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 13 5 ((A132.getD 2 []).map PanE.p) = true := by decide +kernel

open E99Hoop.Slim.S04.Dat.A132_ in
theorem A132_h2 : HoldL s32 32 W15b198.tableA ((A132.getD 2 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) A132_k2 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k2_0) k2_1) k2_2) k2_3) k2_4)

/-- The needed levels of the chunk A132: 1 of 3. -/
theorem A132_z : ∀ lev ∈ pick A132 [2], HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨A132_h2, fun _ h => absurd h List.not_mem_nil⟩

/-- The parts are all tests of the level. -/
theorem A134_k0 : Slim.S02.Lev.headOK Slim.S02.K32A_h9_768.l.P.con.st 18 2 ((A134.getD 0 []).map PanE.p) = true := by decide +kernel

open E99Hoop.Slim.S04.Dat.A134_ in
theorem A134_h0 : HoldL s32 32 W15b198.tableA ((A134.getD 0 []).map PanE.p) := holdL_parts Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) A134_k0 (Slim.S02.Lev.parts_snoc (Slim.S02.Lev.parts_snoc Slim.S02.Lev.parts_nil k0_0) k0_1)

/-- The needed levels of the chunk A134: 1 of 4. -/
theorem A134_z : ∀ lev ∈ pick A134 [0], HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨A134_h0, fun _ h => absurd h List.not_mem_nil⟩

open E99Hoop.Slim.S04.Dat.A135_ in
theorem A135_h2 : HoldL s32 32 W15b198.tableA ((A135.getD 2 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k2

/-- The needed levels of the chunk A135: 1 of 5. -/
theorem A135_z : ∀ lev ∈ pick A135 [2], HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨A135_h2, fun _ h => absurd h List.not_mem_nil⟩

open E99Hoop.Slim.S04.Dat.A136_ in
theorem A136_h3 : HoldL s32 32 W15b198.tableA ((A136.getD 3 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k3

/-- The needed levels of the chunk A136: 1 of 5. -/
theorem A136_z : ∀ lev ∈ pick A136 [3], HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨A136_h3, fun _ h => absurd h List.not_mem_nil⟩

open E99Hoop.Slim.S04.Dat.A144_ in
theorem A144_h3 : HoldL s32 32 W15b198.tableA ((A144.getD 3 []).map PanE.p) := holdL_pan Slim.S02.KBnd.perm_A Slim.S02.K32A_h9_768.tab_ok (Slim.S02.Kn.levRoom32_AH (J := 6) (by decide)) rfl (by decide +kernel) k3

/-- The needed levels of the chunk A144: 1 of 4. -/
theorem A144_z : ∀ lev ∈ pick A144 [3], HoldL s32 32 W15b198.tableA (lev.map PanE.p) :=
  List.forall_mem_cons.2 ⟨A144_h3, fun _ h => absurd h List.not_mem_nil⟩

end E99Hoop.Slim.W6.L
