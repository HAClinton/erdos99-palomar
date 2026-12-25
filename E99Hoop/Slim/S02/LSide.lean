module

public import E99Hoop.Slim.S02.LevS
public import E99Hoop.Slim.S03.FrontW

@[expose] public section

/-!
# One side in the kernel function for a level: `sideStmt`

`half_cut`: the cut of `G` for any corner whose weights are at most `(20·2^sw + 64)/8` together; `halfP_pack`, `halfM_pack`: `halfP`, `halfM` hold `Gint` of the half corners;
`half_prod`: the products with `E`, turned back. Then the two ends together.
-/

set_option autoImplicit false

namespace E99Hoop.Slim.S02.Lev

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03

noncomputable section

namespace LSide

/-- What is used of a half corner. -/
structure HalfOK (P : Par) (C : Corner) : Prop where
  pos : ∀ nd ∈ C.pos, NodeOK P nd
  neg : ∀ nd ∈ C.neg, NodeOK P nd
  wt : 8 * ((C.pos.map Node.w).sum + (C.neg.map Node.w).sum) ≤ 20 * 2 ^ P.sw + 64
  rot : C.rot < P.n

/-- The half corners with a base direction `l`. -/
def cL (P : Par) (l B e rot : ℕ) : Corner :=
  ⟨(interp P.con (l + B)).1 ++ (interp P.con (l - B)).1, (interp P.con (l + B)).2 ++ (interp P.con (l - B)).2, e, rot⟩
def cR (P : Par) (l B e rot : ℕ) : Corner :=
  ⟨(interp P.con (l + B)).2 ++ (interp P.con (l - B)).2, (interp P.con (l + B)).1 ++ (interp P.con (l - B)).1, e, rot⟩

theorem half_ok {P : Par} (h : P.Good) (l B e : ℕ) {rot : ℕ} (hr : rot < P.n) : HalfOK P (cL P l B e rot) ∧ HalfOK P (cR P l B e rot) := by
  obtain ⟨a1, b1, c1, d1⟩ := interp_ok h (l + B)
  obtain ⟨a2, b2, c2, d2⟩ := interp_ok h (l - B)
  have p : ∀ nd ∈ (interp P.con (l + B)).1 ++ (interp P.con (l - B)).1, NodeOK P nd := fun nd hn => (List.mem_append.1 hn).elim (a1 nd) (a2 nd)
  have q : ∀ nd ∈ (interp P.con (l + B)).2 ++ (interp P.con (l - B)).2, NodeOK P nd := fun nd hn => (List.mem_append.1 hn).elim (b1 nd) (b2 nd)
  refine ⟨⟨p, q, ?_, hr⟩, ⟨q, p, ?_, hr⟩⟩
  · simp only [cL, List.map_append, List.sum_append]; omega
  · simp only [cR, List.map_append, List.sum_append]; omega

theorem sw_big {P : Par} (h : P.Good) : (1024 : ℤ) ≤ 2 ^ P.sw := by
  calc (1024 : ℤ) = 2 ^ 10 := by norm_num
    _ ≤ 2 ^ P.sw := pow_le_pow_right₀ (by norm_num) h.sw_lo
theorem sm_big {P : Par} (h : P.Good) : (1024 : ℤ) ≤ 2 ^ P.sm := by
  calc (1024 : ℤ) = 2 ^ 10 := by norm_num
    _ ≤ 2 ^ P.sm := pow_le_pow_right₀ (by norm_num) (by have := h.sm_lo; omega)

/-- One wave of a half corner: `|Re G| + |Im G| ≤ 2·2^sm`. -/
theorem half_gint {P : Par} (h : P.Good) {groups : List (List PairCert.Wave)} {td : Dig} (hB : CircBd P groups td) {C : Corner} (hC : HalfOK P C) {p i : ℕ} (hp : p < 5)
    (hi : i < waveNum groups p) (j : ℕ) : |(Gint P td C p i j).1| + |(Gint P td C p i j).2| ≤ 2 * 2 ^ P.sm := by
  have t1 := asum_total h hB j C.pos hC.pos
  have t2 := asum_total h hB j C.neg hC.neg
  have one : ∀ l : List Node, asum P td l p i j ≤ ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p), asum P td l p i j := fun l =>
    (Finset.single_le_sum (f := fun i => asum P td l p i j) (fun _ _ => asum_nonneg _ _ _ _ _ _) (Finset.mem_range.mpr hi)).trans
      (Finset.single_le_sum (f := fun p => ∑ i ∈ Finset.range (waveNum groups p), asum P td l p i j)
        (fun _ _ => Finset.sum_nonneg fun _ _ => asum_nonneg _ _ _ _ _ _) (Finset.mem_range.mpr hp))
  have a := gint_abs h td C p i j
  have hw : 8 * (((C.pos.map Node.w).sum : ℕ) + ((C.neg.map Node.w).sum : ℕ) : ℤ) ≤ 20 * 2 ^ P.sw + 64 := by exact_mod_cast hC.wt
  have hS := sw_big h
  have hM := sm_big h
  have hw' := mul_le_mul_of_nonneg_right hw (show (0 : ℤ) ≤ 2 ^ P.sm by positivity)
  have m1 := mul_le_mul_of_nonneg_right hS (show (0 : ℤ) ≤ 2 ^ P.sm by positivity)
  have m2 := mul_le_mul_of_nonneg_right hM (show (0 : ℤ) ≤ 2 ^ P.sw by positivity)
  refine le_of_mul_le_mul_right ?_ (show (0 : ℤ) < 2 ^ P.sw by positivity)
  linarith [one C.pos, one C.neg]

/-- **The cut** of `G`. -/
theorem half_cut {P : Par} (h : P.Good) {groups : List (List PairCert.Wave)} (hg : groups.length = 5) {td : Dig} (hB : CircBd P groups td) {C : Corner} (hC : HalfOK P C)
    (rot : ℕ) {y : ℕ} (hy : IsPack P.F (2 * kwOf groups * P.n) y (fun D => ndSum P (hh P groups td D) C.pos ((D % P.n + P.n - rot) % P.n) -
      ndSum P (hh P groups td D) C.neg ((D % P.n + P.n - rot) % P.n) + (3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1)))) :
    IsPack P.F (2 * kwOf groups * P.n) ((y >>> P.sw) &&& ((2 ^ (P.sm + 3) - 1) * rep P.F (2 * kwOf groups * P.n)))
      (wd groups P.n fun im p i j => part im (Gint P td C p i ((j + P.n - rot) % P.n)) + 3 * 2 ^ P.sm) := by
  have hM : (0 : ℤ) < 2 ^ P.sm := by positivity
  have hS := sw_big h
  have hM1 := sm_big h
  have hMS := mul_le_mul_of_nonneg_right hM1 (show (0 : ℤ) ≤ 2 ^ P.sw by positivity)
  have eS : (2 : ℤ) ^ P.sw = 2 * 2 ^ (P.sw - 1) := PairCert.pow_pred (by have := h.sw_lo; omega)
  have hS' : (0 : ℤ) < 2 ^ (P.sw - 1) := by positivity
  have hbig : (2 : ℤ) ^ (P.sw + (P.sm + 3)) = 8 * (2 ^ P.sm * 2 ^ P.sw) := by rw [pow_add, pow_add]; ring
  have hFF : (2 : ℤ) ^ (P.sw + (P.sm + 3)) ≤ 2 ^ P.F := pow_le_pow_right₀ (by norm_num) (by have := h.smsw; omega)
  have hw : 8 * (((C.pos.map Node.w).sum : ℕ) + ((C.neg.map Node.w).sum : ℕ) : ℤ) ≤ 20 * 2 ^ P.sw + 64 := by exact_mod_cast hC.wt
  have hw' := mul_le_mul_of_nonneg_left (hw.trans (show _ ≤ 32 * (2 : ℤ) ^ P.sw by linarith)) hM.le
  have key : ∀ D < 2 * kwOf groups * P.n,
      0 ≤ ndSum P (hh P groups td D) C.pos ((D % P.n + P.n - rot) % P.n) - ndSum P (hh P groups td D) C.neg ((D % P.n + P.n - rot) % P.n) +
        (3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1)) ∧
      ndSum P (hh P groups td D) C.pos ((D % P.n + P.n - rot) % P.n) - ndSum P (hh P groups td D) C.neg ((D % P.n + P.n - rot) % P.n) +
        (3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1)) < 2 ^ (P.sw + (P.sm + 3)) := by
    intro D hD
    have b1 := ndSum_bd h.n_pos (hh_bd slotStmt hg hB hD) ((D % P.n + P.n - rot) % P.n) C.pos hC.pos
    have b2 := ndSum_bd h.n_pos (hh_bd slotStmt hg hB hD) ((D % P.n + P.n - rot) % P.n) C.neg hC.neg
    generalize ndSum P (hh P groups td D) C.pos ((D % P.n + P.n - rot) % P.n) = a at b1 ⊢
    generalize ndSum P (hh P groups td D) C.neg ((D % P.n + P.n - rot) % P.n) = b at b2 ⊢
    rw [hbig]
    have a1 := le_abs_self a
    have a2 := neg_abs_le a
    have a3 := le_abs_self b
    have a4 := neg_abs_le b
    constructor <;> linarith
  refine (hy.mask h.F_pos (s := P.sw) (m := P.sm + 3) (fun D hD => (key D hD).1) (fun D hD => lt_of_lt_of_le (key D hD).2 hFF) (by have := h.smsw; omega)
    (fun D hD => (key D hD).2)).congr fun D _ => ?_
  rw [target_digit P groups td C rot D, ← Int.add_mul_ediv_right _ _ (show (2 : ℤ) ^ P.sw ≠ 0 by positivity)]
  congr 1
  ring

/-- What a direction gives: its number, and the sum of its weights. -/
theorem dir_pack {P : Par} (h : P.Good) {groups : List (List PairCert.Wave)} (hg : groups.length = 5) {T : Circ} {td : Dig} (hT : CircHolds P groups T td)
    (hB : CircBd P groups td) (β : ℕ) {rot : ℕ} (hr : rot < P.n) :
    IsPack P.F (2 * kwOf groups * P.n) (dirOf (conW P (kwOf groups)) P.con (tvOf P groups T) rot β).d
        (fun D => ndSum P (hh P groups td D) (interp P.con β).1 ((D % P.n + P.n - rot) % P.n) - ndSum P (hh P groups td D) (interp P.con β).2 ((D % P.n + P.n - rot) % P.n) +
          2 ^ P.sm * ((dirOf (conW P (kwOf groups)) P.con (tvOf P groups T) rot β).w : ℤ)) ∧
      8 * (dirOf (conW P (kwOf groups)) P.con (tvOf P groups T) rot β).w ≤ 10 * 2 ^ P.sw + 32 := by
  have d := dir_holds slotStmt (wideTStmt slotStmt) rotWStmt h hg hT hB β hr
  unfold DirHolds at d
  obtain ⟨-, -, -, -, k, -⟩ := d
  refine ⟨k, ?_⟩
  obtain ⟨-, -, ws, w8⟩ := interp_ok h β
  obtain ⟨a0, a1, b0, b1, hk⟩ : ∃ a0 a1 b0 b1 : Node, interp P.con β = ([a0, a1], [b0, b1]) := ⟨_, _, _, _, rfl⟩
  rw [dirOf_eq _ _ _ _ _ a0 a1 b0 b1 hk]
  rw [hk] at ws w8
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ws w8
  show 8 * (a0.w + a1.w + (b0.w + b1.w)) ≤ _
  omega

theorem halfP_eq (W : ConW) (K : Con) (TV : List Var) (rot l B : ℕ) : halfP W K TV rot l B =
    (((dirOf W K TV rot (l + B)).d + (dirOf W K TV rot (l - B)).d + (W.kg - W.bm * ((dirOf W K TV rot (l + B)).w + (dirOf W K TV rot (l - B)).w)) * W.d2) >>> K.sw) &&& W.mG := rfl
theorem halfM_eq (W : ConW) (K : Con) (TV : List Var) (rot l B : ℕ) : halfM W K TV rot l B =
    (((W.kg + W.bm * ((dirOf W K TV rot (l + B)).w + (dirOf W K TV rot (l - B)).w)) * W.d2 - ((dirOf W K TV rot (l + B)).d + (dirOf W K TV rot (l - B)).d)) >>> K.sw) &&& W.mG := rfl
theorem kg_eq (P : Par) (kw : ℕ) : (conW P kw).kg = 3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1) := rfl
theorem bm_eq (P : Par) (kw : ℕ) : (conW P kw).bm = 2 ^ P.sm := rfl

theorem halfP_pack {P : Par} (h : P.Good) {groups : List (List PairCert.Wave)} (hg : groups.length = 5) {T : Circ} {td : Dig} (hT : CircHolds P groups T td)
    (hB : CircBd P groups td) (l B e : ℕ) {rot : ℕ} (hr : rot < P.n) :
    IsPack P.F (2 * kwOf groups * P.n) (halfP (conW P (kwOf groups)) P.con (tvOf P groups T) rot l B)
      (wd groups P.n fun im p i j => part im (Gint P td (cL P l B e rot) p i ((j + P.n - rot) % P.n)) + 3 * 2 ^ P.sm) := by
  obtain ⟨ka, wa⟩ := dir_pack h hg hT hB (l + B) hr
  obtain ⟨kb, wb⟩ := dir_pack h hg hT hB (l - B) hr
  rw [halfP_eq, mG_eq, d2_eq, kg_eq, bm_eq, Par.con_sw]
  generalize dirOf (conW P (kwOf groups)) P.con (tvOf P groups T) rot (l + B) = da at *
  generalize dirOf (conW P (kwOf groups)) P.con (tvOf P groups T) rot (l - B) = db at *
  have hS : 1024 ≤ 2 ^ P.sw := by exact_mod_cast sw_big h
  have le : 2 ^ P.sm * (da.w + db.w) ≤ 3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1) := by
    have := Nat.mul_le_mul_left (2 ^ P.sm) (show da.w + db.w ≤ 3 * 2 ^ P.sw by omega)
    calc _ ≤ _ := this
      _ = 3 * 2 ^ P.sm * 2 ^ P.sw := by ring
      _ ≤ _ := Nat.le_add_right _ _
  refine half_cut h hg hB (half_ok h l B e hr).1 rot (((ka.add kb).add (const_pack h.F_pos _ _)).congr fun D _ => ?_)
  rw [Nat.cast_sub le]
  simp only [cL, ndSum_append]
  push_cast
  ring

theorem halfM_pack {P : Par} (h : P.Good) {groups : List (List PairCert.Wave)} (hg : groups.length = 5) {T : Circ} {td : Dig} (hT : CircHolds P groups T td)
    (hB : CircBd P groups td) (l B e : ℕ) {rot : ℕ} (hr : rot < P.n) :
    IsPack P.F (2 * kwOf groups * P.n) (halfM (conW P (kwOf groups)) P.con (tvOf P groups T) rot l B)
      (wd groups P.n fun im p i j => part im (Gint P td (cR P l B e rot) p i ((j + P.n - rot) % P.n)) + 3 * 2 ^ P.sm) := by
  obtain ⟨ka, wa⟩ := dir_pack h hg hT hB (l + B) hr
  obtain ⟨kb, wb⟩ := dir_pack h hg hT hB (l - B) hr
  rw [halfM_eq, mG_eq, d2_eq, kg_eq, bm_eq, Par.con_sw]
  generalize dirOf (conW P (kwOf groups)) P.con (tvOf P groups T) rot (l + B) = da at *
  generalize dirOf (conW P (kwOf groups)) P.con (tvOf P groups T) rot (l - B) = db at *
  have hok := (half_ok h l B e hr).2
  have hS := sw_big h
  have hM : (0 : ℤ) < 2 ^ P.sm := by positivity
  have hS' : (0 : ℤ) < 2 ^ (P.sw - 1) := by positivity
  have hw : 8 * ((((cR P l B e rot).pos.map Node.w).sum : ℕ) + (((cR P l B e rot).neg.map Node.w).sum : ℕ) : ℤ) ≤ 20 * 2 ^ P.sw + 64 := by exact_mod_cast hok.wt
  have hw' := mul_le_mul_of_nonneg_left (hw.trans (show _ ≤ 32 * (2 : ℤ) ^ P.sw by linarith)) hM.le
  have hMS := mul_pos hM (show (0 : ℤ) < 2 ^ P.sw by positivity)
  refine half_cut h hg hB hok rot (((const_pack h.F_pos _ _).sub (ka.add kb) fun D hD => ?_).congr fun D _ => ?_)
  · have b1 := ndSum_bd h.n_pos (hh_bd slotStmt hg hB hD) ((D % P.n + P.n - rot) % P.n) _ hok.pos
    have b2 := ndSum_bd h.n_pos (hh_bd slotStmt hg hB hD) ((D % P.n + P.n - rot) % P.n) _ hok.neg
    have a1 := neg_abs_le (ndSum P (hh P groups td D) (cR P l B e rot).pos ((D % P.n + P.n - rot) % P.n))
    have a2 := le_abs_self (ndSum P (hh P groups td D) (cR P l B e rot).neg ((D % P.n + P.n - rot) % P.n))
    have e1 : ndSum P (hh P groups td D) (cR P l B e rot).pos ((D % P.n + P.n - rot) % P.n) = _ := ndSum_append _ _ _ _ _
    have e2 : ndSum P (hh P groups td D) (cR P l B e rot).neg ((D % P.n + P.n - rot) % P.n) = _ := ndSum_append _ _ _ _ _
    push_cast
    linarith
  · simp only [cR, ndSum_append]
    push_cast
    ring

/-- **The products of a half corner**, turned back. -/
theorem half_prod {P : Par} (h : P.Good) {groups : List (List PairCert.Wave)} (hg : groups.length = 5) {td : Dig} (hB : CircBd P groups td)
    {Es : List (List (List (List Pr)))} {ed : Dig} {C : Corner} (hC : HalfOK P C) (hce : C.e < Es.length) (hE : ETabHolds P groups (Es.getD C.e []) (ed C.e))
    (hEb : EBd P groups (ed C.e)) {g : ℕ}
    (g4 : IsPack P.F (2 * kwOf groups * P.n) g (wd groups P.n fun im p i j => part im (Gint P td C p i ((j + P.n - C.rot) % P.n)) + 3 * 2 ^ P.sm)) :
    IsPack P.F (2 * kwOf groups * P.n) (rotW (conW P (kwOf groups)) (prodW (conW P (kwOf groups)) g (nthL (EW.mk List.nil 0) (ewsOf P groups Es) C.e)) C.rot)
      (wd groups P.n fun im p i j => part im (ProdW.zc P td ed C p i j) + 2 ^ (P.sm + P.se + 2)) := by
  have hn := h.n_pos
  obtain ⟨e5r, e5i⟩ := denseEStmt slotStmt P groups (Es.getD C.e []) (ed C.e) h hg hE hEb
  have gG : IsPack P.F (2 * kwOf groups * P.n) g
      (ProdW.dd (kwOf groups * P.n) (fun k => ProdW.sd groups P.n (fun p i j => (Gint P td C p i ((j + P.n - C.rot) % P.n)).1) k + 3 * 2 ^ P.sm)
        (fun k => ProdW.sd groups P.n (fun p i j => (Gint P td C p i ((j + P.n - C.rot) % P.n)).2) k + 3 * 2 ^ P.sm)) :=
    g4.congr fun D hD => by
      rw [ProdW.wd_dd groups hn _ hD]
      rfl
  obtain ⟨pp, pb⟩ := ProdW.prodW_pack mulWStmt h (kwOf groups) (d := denseE (conW P (kwOf groups)) P.con (Es.getD C.e []))
    (Er := ProdW.sd groups P.n (fun p i j => (ed C.e p i j).1)) (Ei := ProdW.sd groups P.n (fun p i j => (ed C.e p i j).2)) gG
    (fun k hk => by
      obtain ⟨hp, hi⟩ := ProdW.sl_idx slotStmt hg hn hk
      unfold ProdW.sd
      exact (half_gint h hB hC hp hi _).trans (by linarith [show (0 : ℤ) < 2 ^ P.sm by positivity])) e5r e5i
    (fun k hk => by
      obtain ⟨hp, hi⟩ := ProdW.sl_idx slotStmt hg hn hk
      unfold ProdW.sd
      exact hEb _ hp _ hi (k % P.n) (Nat.mod_lt _ hn))
  have pp' : IsPack P.F (2 * kwOf groups * P.n) (prodW (conW P (kwOf groups)) g (ewOf (conW P (kwOf groups)) (denseE (conW P (kwOf groups)) P.con (Es.getD C.e []))))
      (wd groups P.n (ProdW.zr P td ed C C.e C.rot)) := pp.congr fun D hD => by
    rw [ProdW.wd_dd groups hn _ hD]
    rfl
  have pb' : ∀ D < 2 * kwOf groups * P.n, 0 ≤ wd groups P.n (ProdW.zr P td ed C C.e C.rot) D ∧ wd groups P.n (ProdW.zr P td ed C C.e C.rot) D < 2 ^ P.F := fun D hD => by
    rw [ProdW.wd_dd groups hn _ hD]
    exact pb D hD
  have pr := rotWStmt P (kwOf groups) _ C.rot _ h pp' pb' hC.rot.le
  have e1 : nthL (EW.mk [] 0) (ewsOf P groups Es) C.e = ewOf (conW P (kwOf groups)) (denseE (conW P (kwOf groups)) P.con (Es.getD C.e [])) := by
    unfold ewsOf
    rw [nthL_eq, mapL_eq, ProdW.getD_map' _ _ _ [] _ hce]
  rw [e1]
  refine pr.congr fun D _ => ?_
  have e2 := ProdW.rot_back (Nat.mod_lt D hn) hC.rot.le
  show wd groups P.n (ProdW.zr P td ed C C.e C.rot) (D / P.n * P.n + (D % P.n + C.rot) % P.n) = _
  rw [ProdW.wd_rot groups hn _ D _ (Nat.mod_lt _ hn)]
  simp only [wd, ProdW.zr, ProdW.zc, e2]

theorem zc_half {P : Par} (h : P.Good) {groups : List (List PairCert.Wave)} {td ed : Dig} (hB : CircBd P groups td) {C : Corner} (hC : HalfOK P C)
    (hEb : EBd P groups (ed C.e)) {p i : ℕ} (hp : p < 5) (hi : i < waveNum groups p) (j : ℕ) (im : Bool) :
    -(34 * (2 ^ P.sm * 2 ^ P.se)) ≤ 16 * part im (ProdW.zc P td ed C p i j) ∧ 16 * part im (ProdW.zc P td ed C p i j) ≤ 34 * (2 ^ P.sm * 2 ^ P.se) := by
  have e := hEb p hp i hi ((j + C.rot) % P.n) (Nat.mod_lt _ h.n_pos)
  have r := prod_abs (g1 := (Gint P td C p i j).1) (g2 := (Gint P td C p i j).2) e.1 e.2
  have m := mul_le_mul_of_nonneg_right (half_gint h hB hC hp hi j) (show (0 : ℤ) ≤ 17 * 2 ^ P.se by positivity)
  exact ProdW.part_bd im _ _ (r.1.trans (by linarith)) (r.2.trans (by linarith))

theorem xint_two (P : Par) (td ed : Dig) (C0 C1 : Corner) (im : Bool) (p i j : ℕ) :
    part im (Xint P td ed [C0, C1] p i j) = (part im (ProdW.zc P td ed C0 p i j) + part im (ProdW.zc P td ed C1 p i j) + 2 ^ (P.sX - 1)) / 2 ^ P.sX := by
  cases im
  · show (Xint P td ed [C0, C1] p i j).1 = ((ProdW.zc P td ed C0 p i j).1 + (ProdW.zc P td ed C1 p i j).1 + 2 ^ (P.sX - 1)) / 2 ^ P.sX
    simp only [Xint, ProdW.zc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  · show (Xint P td ed [C0, C1] p i j).2 = ((ProdW.zc P td ed C0 p i j).2 + (ProdW.zc P td ed C1 p i j).2 + 2 ^ (P.sX - 1)) / 2 ^ P.sX
    simp only [Xint, ProdW.zc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem sideW_eq (W : ConW) (K : Con) (TV : List Var) (Es : List EW) (s : Sd) : sideW W K TV Es s =
    ((rotW W (prodW W (halfP W K TV (s.p1 / K.st) (Nat.shiftLeft (Nat.add (Nat.add s.p1 s.A) 3145728) K.ff) s.B) (nthL (EW.mk List.nil 0) Es s.e1)) (s.p1 / K.st) +
      rotW W (prodW W (halfM W K TV (s.p2 / K.st) (Nat.shiftLeft (Nat.sub (Nat.add s.p2 9437184) s.A) K.ff) s.B) (nthL (EW.mk List.nil 0) Es s.e2)) (s.p2 / K.st) + W.rnd) >>>
        W.sX) &&& W.mX := rfl

end LSide

open LSide in
/-- **A side:** the digits `Xint` of its two half corners, and their size. -/
theorem sideStmt : SideStmt := by
  intro P groups T td Es ed s h hg _ hT hB hE hs
  have hF := h.F_pos
  have rt : ∀ x : ℕ, x < 12582912 → x / P.st < P.n := fun x hx => Nat.div_lt_of_lt_mul (by rw [h.st_eq]; exact hx)
  have eP : cP P s = cL P (Nat.shiftLeft (Nat.add (Nat.add s.p1 s.A) 3145728) P.ff) s.B s.e1 (s.p1 / P.st) := by
    unfold cP cL
    rw [k_shl, Nat.shiftLeft_eq]
    rfl
  have eM : cM P s = cR P (Nat.shiftLeft (Nat.sub (Nat.add s.p2 9437184) s.A) P.ff) s.B s.e2 (s.p2 / P.st) := by
    unfold cM cR
    rw [k_shl, Nat.shiftLeft_eq]
    rfl
  have g0 := halfP_pack h hg hT hB (Nat.shiftLeft (Nat.add (Nat.add s.p1 s.A) 3145728) P.ff) s.B s.e1 (rt _ hs.p1)
  have g1 := halfM_pack h hg hT hB (Nat.shiftLeft (Nat.sub (Nat.add s.p2 9437184) s.A) P.ff) s.B s.e2 (rt _ hs.p2)
  have o0 := (half_ok h (Nat.shiftLeft (Nat.add (Nat.add s.p1 s.A) 3145728) P.ff) s.B s.e1 (rt _ hs.p1)).1
  have o1 := (half_ok h (Nat.shiftLeft (Nat.sub (Nat.add s.p2 9437184) s.A) P.ff) s.B s.e2 (rt _ hs.p2)).2
  rw [← eP] at g0 o0
  rw [← eM] at g1 o1
  have q0 := half_prod (C := cP P s) h hg hB o0 hs.e1 (hE _ hs.e1).1 (hE _ hs.e1).2 g0
  have q1 := half_prod (C := cM P s) h hg hB o1 hs.e2 (hE _ hs.e2).1 (hE _ hs.e2).2 g1
  have z0 := fun {p i : ℕ} (hp : p < 5) (hi : i < waveNum groups p) => zc_half (ed := ed) h hB o0 (hE _ hs.e1).2 hp hi
  have z1 := fun {p i : ℕ} (hp : p < 5) (hi : i < waveNum groups p) => zc_half (ed := ed) h hB o1 (hE _ hs.e2).2 hp hi
  have hXY : (0 : ℤ) < 2 ^ P.sm * 2 ^ P.se := by positivity
  have e4 : (2 : ℤ) ^ (P.sm + P.se + 2) = 4 * (2 ^ P.sm * 2 ^ P.se) := by rw [pow_add, pow_add]; ring
  have eXx : (2 : ℤ) ^ P.sX * 2 ^ P.sx = 2 * (2 ^ P.sm * 2 ^ P.se) := by rw [← pow_add, h.sX_add, pow_succ, pow_add]; ring
  have hsum : P.sX + (P.sx + 4) = P.sm + P.se + 5 := by have := h.sX_add; omega
  have e32 : (2 : ℤ) ^ (P.sX + (P.sx + 4)) = 32 * (2 ^ P.sm * 2 ^ P.se) := by rw [hsum, pow_add, pow_add]; ring
  have hsF : P.sX + (P.sx + 4) ≤ P.F := by have := h.smse; omega
  have hr0 : (0 : ℤ) < 2 ^ (P.sX - 1) := by positivity
  have hr2 : (2 : ℤ) ^ P.sX = 2 * 2 ^ (P.sX - 1) := PairCert.pow_pred (by have := h.sX_lo; omega)
  have hT0 : (0 : ℤ) < 2 ^ P.sX := by positivity
  have hx1 : (1 : ℤ) ≤ 2 ^ P.sx := one_le_pow₀ (by norm_num)
  have hTX : (2 : ℤ) ^ P.sX ≤ 2 ^ P.sX * 2 ^ P.sx := le_mul_of_one_le_right hT0.le hx1
  have prnd : IsPack P.F (2 * kwOf groups * P.n) (2 ^ (P.sX - 1) * rep P.F (2 * kwOf groups * P.n)) (fun _ => 2 ^ (P.sX - 1)) :=
    (const_pack hF _ (2 ^ (P.sX - 1))).congr fun _ _ => by norm_num
  have psum := ((q0.add q1).add prnd).congr (g := wd groups P.n fun im p i j =>
      part im (ProdW.zc P td ed (cP P s) p i j) + part im (ProdW.zc P td ed (cM P s) p i j) + 2 ^ (P.sX - 1) + 4 * 2 ^ P.sx * 2 ^ P.sX) fun D _ => by
    simp only [wd]
    rw [e4]
    linear_combination (-4 : ℤ) * eXx
  have bd : ∀ D < 2 * kwOf groups * P.n, 0 ≤ wd groups P.n (fun im p i j =>
      part im (ProdW.zc P td ed (cP P s) p i j) + part im (ProdW.zc P td ed (cM P s) p i j) + 2 ^ (P.sX - 1) + 4 * 2 ^ P.sx * 2 ^ P.sX) D ∧
      wd groups P.n (fun im p i j =>
      part im (ProdW.zc P td ed (cP P s) p i j) + part im (ProdW.zc P td ed (cM P s) p i j) + 2 ^ (P.sX - 1) + 4 * 2 ^ P.sx * 2 ^ P.sX) D < 2 ^ (P.sX + (P.sx + 4)) := by
    intro D hD
    obtain ⟨hp, hi⟩ := ProdW.wd_idx slotStmt hg hD
    obtain ⟨u0, v0⟩ := z0 hp hi (D % P.n) (decide (kwOf groups ≤ D / P.n))
    obtain ⟨u1, v1⟩ := z1 hp hi (D % P.n) (decide (kwOf groups ≤ D / P.n))
    simp only [wd]
    rw [e32]
    constructor <;> linarith
  have pm := IsPack.mask hF psum (fun D hD => (bd D hD).1) (fun D hD => lt_of_lt_of_le (bd D hD).2 (pow_le_pow_right₀ (by norm_num) hsF)) hsF (fun D hD => (bd D hD).2)
  constructor
  · rw [sideW_eq, ProdW.cw_rnd, ProdW.cw_sX, ProdW.cw_mX, Par.con_st, Par.con_ff]
    refine pm.congr fun D _ => ?_
    simp only [wd]
    rw [xint_two, Int.add_mul_ediv_right _ _ hT0.ne']
  · intro p hp i hi j _ im
    obtain ⟨u0, v0⟩ := z0 hp hi j im
    obtain ⟨u1, v1⟩ := z1 hp hi j im
    rw [xint_two]
    have l1 := add_le_add u0 u1
    have l2 := add_le_add v0 v1
    rw [← mul_add] at l1 l2
    generalize part im (ProdW.zc P td ed (cP P s) p i j) + part im (ProdW.zc P td ed (cM P s) p i j) = v at l1 l2 ⊢
    have d1 := Int.ediv_mul_le (v + 2 ^ (P.sX - 1)) hT0.ne'
    have d2 := Int.lt_ediv_add_one_mul_self (v + 2 ^ (P.sX - 1)) hT0
    generalize (v + 2 ^ (P.sX - 1)) / 2 ^ P.sX = E at d1 d2 ⊢
    rw [abs_le]
    constructor
    · exact Int.lt_add_one_iff.1 (lt_of_mul_lt_mul_right (a := (2 : ℤ) ^ P.sX) (by linarith) hT0.le)
    · exact le_of_mul_le_mul_right (a := (2 : ℤ) ^ P.sX) (by linarith) hT0

end

end E99Hoop.Slim.S02.Lev
