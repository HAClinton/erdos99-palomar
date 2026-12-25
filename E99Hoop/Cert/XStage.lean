module

public import E99Hoop.Cert.XProd

@[expose] public section

/-!
# Stage 1: the products of the three corners hold the digits `Xint` (push PAIRCERT, helper B)

`XStage` as it stands in `Spec.lean` puts no bound on the number of waves, and its last part (`XBd`) needs one: every wave adds its own rounding errors.
`xStage_packs`: the first two parts, without any bound. `xStage9 : XStage9`: all of `XStage` for groups of at most nine waves, the condition that `TestStage` and `WavesOK` have anyway.
-/

set_option autoImplicit false

namespace E99Hoop.PairCert

/-- A table of chunks of triples and its digits `A p i z t`, … -/
def TabHolds (P : Par) (groups : List (List Wave)) (c : List (List (List Tr))) (A N I : ℕ → ℕ → ℕ → ℕ → ℤ) : Prop :=
  Shp groups c ∧ ∀ p < 5, ∀ i < waveNum groups p, ((c.getD p []).getD i []).length = P.nc ∧
    ∀ z < P.nc, TrHolds P (((c.getD p []).getD i []).getD z ⟨0, 0, 0⟩) (A p i z) (N p i z) (I p i z)

theorem addC_pack {P : Par} {groups : List (List Wave)} {c c' : List (List (List Tr))} {A N I A' N' I' : ℕ → ℕ → ℕ → ℕ → ℤ} (h : TabHolds P groups c A N I)
    (h' : TabHolds P groups c' A' N' I') :
    TabHolds P groups (addC c c') (fun p i z t => A p i z t + A' p i z t) (fun p i z t => N p i z t + N' p i z t) (fun p i z t => I p i z t + I' p i z t) := by
  obtain ⟨s1, h⟩ := h
  obtain ⟨s2, h'⟩ := h'
  obtain ⟨z1, z2⟩ := zip2 (groups := groups) (fun (u v : List Tr) => zipL addT u v) [] [] [] s1 s2
  refine ⟨z1, ?_⟩
  intro p hp i hi
  obtain ⟨l1, t1⟩ := h p hp i hi
  obtain ⟨l2, t2⟩ := h' p hp i hi
  have e : ((addC c c').getD p []).getD i [] = List.zipWith addT ((c.getD p []).getD i []) ((c'.getD p []).getD i []) := by
    rw [← zipL_eq]; exact z2 p hp i hi
  rw [e]
  refine ⟨by rw [List.length_zipWith, l1, l2, min_self], ?_⟩
  intro z hz
  rw [getD_zip' _ _ _ z (Tr.mk 0 0 0) (Tr.mk 0 0 0) (Tr.mk 0 0 0) (by omega) (by omega)]
  exact (t1 z hz).add (t2 z hz)

/-- The digits of `E` at a corner, turned. -/
def eC (P : Par) (ed : Dig) (C : Corner) (p i j : ℕ) : ℤ × ℤ := ed C.e p i ((j + C.rot) % P.n)

theorem eC_bd {P : Par} (h : P.Good) {groups : List (List Wave)} {ed : Dig} {C : Corner} (hE : EBd P groups (ed C.e)) {p i : ℕ} (hp : p < 5) (hi : i < waveNum groups p) :
    ∀ j < P.n, 16 * |(eC P ed C p i j).1| ≤ 17 * 2 ^ P.se ∧ 16 * |(eC P ed C p i j).2| ≤ 17 * 2 ^ P.se :=
  fun _ _ => hE p hp i hi _ (Nat.mod_lt _ h.n_pos)

/-- **The products of one corner.** -/
theorem cornerT_pack {P : Par} (h : P.Good) {groups : List (List Wave)} (hg : groups.length = 5) {T : Circ} {td ed : Dig} (hT : CircHolds P groups T td)
    (hB : CircBd P groups td) {Es : List (List (List (List Pr)))} {C : Corner} (hC : CornerFine P C) (hE : ETabHolds P groups (Es.getD C.e []) (ed C.e))
    (hEb : EBd P groups (ed C.e)) :
    TabHolds P groups (cornerT P.con (twice P.con T) groups Es C) (fun p i => dA P (Gint P td C p i) (eC P ed C p i)) (fun p i => dN P (Gint P td C p i) (eC P ed C p i))
      (fun p i => dI P (Gint P td C p i) (eC P ed C p i)) := by
  obtain ⟨s2, g2⟩ := cornerG_pack h hg hT hB hC
  have s1 : Shp groups (Es.getD C.e []) := ⟨hE.1, fun p hp => (hE.2 p hp).1⟩
  obtain ⟨z1, z2⟩ := zip2 (groups := groups) (fun (es : List Pr) (x : Pr) => prodC P.con x (turnE P.con C.rot es)) [] (Pr.mk 0 0) [] s1 s2
  have e0 : cornerT P.con (twice P.con T) groups Es C = zipL (fun (e : List (List Pr)) (g : List Pr) => zipL (fun (es : List Pr) (x : Pr) =>
      prodC P.con x (turnE P.con C.rot es)) e g) (Es.getD C.e []) (cornerG P.con (twice P.con T) groups C) := by rw [← nthL_eq]; rfl
  rw [e0]
  refine ⟨z1, ?_⟩
  intro p hp i hi
  rw [z2 p hp i hi]
  obtain ⟨t1, t2⟩ := turnE_pack h (e := ed C.e p i) ((hE.2 p hp).2 i hi) (hEb p hp i hi) hC.rot
  exact prodC_pack h (g := Gint P td C p i) (e := eC P ed C p i) (fun j _ => gint_one h hB hC hp hi j) (g2 p hp i hi) t1 t2

/-- **Stage 1, the first two parts,** for any number of waves. -/
theorem xStage_packs (P : Par) (groups : List (List Wave)) (T : Circ) (td : Dig) (Es : List (List (List (List Pr)))) (ed : Dig) (a : ℕ) (offs : List Off) (s : Shape)
    (h : P.Good) (hg : groups.length = 5) (hT : CircHolds P groups T td) (hB : CircBd P groups td) (hl : Es.length = offs.length)
    (hE : ∀ e < Es.length, ETabHolds P groups (Es.getD e []) (ed e) ∧ EBd P groups (ed e)) (hs : ShapeFits P a offs s) :
    (∀ C ∈ corners P.con a s, CornerGood P C) ∧ XTabHolds P groups (prods P T groups Es a s) (Xint P td ed (corners P.con a s)) := by
  obtain ⟨C0, C1, C2, eC3, hC⟩ := corners_fine h a offs s hs
  refine ⟨fun C hm => (hC C hm).1.toCornerGood, ?_⟩
  have ep : prods P T groups Es a s = addC (cornerT P.con (twice P.con T) groups Es C0) (addC (cornerT P.con (twice P.con T) groups Es C1)
      (cornerT P.con (twice P.con T) groups Es C2)) := by
    unfold prods
    rw [eC3]
    rfl
  rw [ep, eC3]
  rw [eC3] at hC
  obtain ⟨c0, i0⟩ := hC C0 (by simp)
  obtain ⟨c1, i1⟩ := hC C1 (by simp)
  obtain ⟨c2, i2⟩ := hC C2 (by simp)
  obtain ⟨t0, b0⟩ := hE C0.e (by omega)
  obtain ⟨t1, b1⟩ := hE C1.e (by omega)
  obtain ⟨t2, b2⟩ := hE C2.e (by omega)
  obtain ⟨s1, k⟩ := addC_pack (cornerT_pack h hg hT hB c0 t0 b0) (addC_pack (cornerT_pack h hg hT hB c1 t1 b1) (cornerT_pack h hg hT hB c2 t2 b2))
  refine ⟨s1.1, ?_⟩
  intro p hp
  refine ⟨s1.2 p hp, ?_⟩
  intro i hi
  obtain ⟨l1, k⟩ := k p hp i hi
  refine ⟨l1, ?_⟩
  intro z hz
  have cc := h.c_hi
  have d0 := d_bd (e := eC P ed C0 p i) (fun j _ => gint_one h hB c0 hp hi j) (eC_bd h b0 hp hi) hz
  have d1 := d_bd (e := eC P ed C1 p i) (fun j _ => gint_one h hB c1 hp hi j) (eC_bd h b1 hp hi) hz
  have d2 := d_bd (e := eC P ed C2 p i) (fun j _ => gint_one h hB c2 hp hi j) (eC_bd h b2 hp hi) hz
  obtain ⟨r1, r2⟩ := cutX_pack h (k z hz) (by
    intro t
    have x0 := d0 t
    have x1 := d1 t
    have x2 := d2 t
    dsimp only
    generalize dA P (Gint P td C0 p i) (eC P ed C0 p i) z t = A0 at *
    generalize dA P (Gint P td C1 p i) (eC P ed C1 p i) z t = A1 at *
    generalize dA P (Gint P td C2 p i) (eC P ed C2 p i) z t = A2 at *
    generalize dN P (Gint P td C0 p i) (eC P ed C0 p i) z t = N0 at *
    generalize dN P (Gint P td C1 p i) (eC P ed C1 p i) z t = N1 at *
    generalize dN P (Gint P td C2 p i) (eC P ed C2 p i) z t = N2 at *
    generalize dI P (Gint P td C0 p i) (eC P ed C0 p i) z t = I0 at *
    generalize dI P (Gint P td C1 p i) (eC P ed C1 p i) z t = I1 at *
    generalize dI P (Gint P td C2 p i) (eC P ed C2 p i) z t = I2 at *
    have e1 : A0 + (A1 + A2) - (N0 + (N1 + N2)) = (A0 - N0) + ((A1 - N1) + (A2 - N2)) := by ring
    have v1 := abs_add_le (A0 - N0) ((A1 - N1) + (A2 - N2))
    have v2 := abs_add_le (A1 - N1) (A2 - N2)
    have v3 := abs_add_le I0 (I1 + I2)
    have v4 := abs_add_le I1 I2
    rw [e1]
    constructor <;> linarith [x0.1, x0.2, x1.1, x1.2, x2.1, x2.2])
  refine ⟨r1.congr ?_, r2.congr ?_⟩
  · intro l hl'
    simp only [dA, dN, pr_diag cc hl', Xint, eC, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    congr 2
    ring
  · intro l hl'
    simp only [dI, pr_diag cc hl', Xint, eC, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    congr 2
    ring

/-- `XStage` for groups of at most nine waves. -/
def XStage9 : Prop :=
  ∀ (P : Par) (groups : List (List Wave)) (T : Circ) (td : Dig) (Es : List (List (List (List Pr)))) (ed : Dig) (a : ℕ) (offs : List Off) (s : Shape),
    P.Good → groups.length = 5 → (∀ g ∈ groups, g.length ≤ 9) → CircHolds P groups T td → CircBd P groups td → Es.length = offs.length →
    (∀ e < Es.length, ETabHolds P groups (Es.getD e []) (ed e) ∧ EBd P groups (ed e)) → ShapeFits P a offs s →
    (∀ C ∈ corners P.con a s, CornerGood P C) ∧ XTabHolds P groups (prods P T groups Es a s) (Xint P td ed (corners P.con a s)) ∧
      XBd P groups (Xint P td ed (corners P.con a s))

/-- **Stage 1.** -/
theorem xStage9 : XStage9 := by
  intro P groups T td Es ed a offs s h hg h9 hT hB hl hE hs
  obtain ⟨k1, k2⟩ := xStage_packs P groups T td Es ed a offs s h hg hT hB hl hE hs
  refine ⟨k1, k2, ?_⟩
  obtain ⟨C0, C1, C2, eC3, hC⟩ := corners_fine h a offs s hs
  rw [eC3] at hC ⊢
  refine xBd_of h hB ?_ C0 C1 C2 fun C hm => ⟨(hC C hm).1, (hE C.e (by rw [hl]; exact (hC C hm).2)).2⟩
  intro p hp
  unfold waveNum
  rw [List.getD_eq_getElem _ _ (by rw [hg]; exact hp)]
  exact h9 _ (List.getElem_mem _)

end E99Hoop.PairCert
