module

public import E99Hoop.Cert.XCorner

@[expose] public section

/-!
# Node sums and the cut of `G` (push PAIRCERT, helper B)

`nodeSum` on the doubled table is a row of `2n` digits; `cornerG` holds the digits `Gint` with the bias `2^(sm+2)`.
-/

set_option autoImplicit false

namespace E99Hoop.PairCert

/- ### Tables of tables -/

theorem getD_mapX {α β : Type} (f : α → β) (l : List α) (i : ℕ) (d : α) (d' : β) (hi : i < l.length) : (l.map f).getD i d' = f (l.getD i d) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi, List.getElem_map]

theorem getD_zip' {α β γ : Type} (f : α → β → γ) (l : List α) (m : List β) (i : ℕ) (d : α) (e : β) (d' : γ) (hi : i < l.length) (hj : i < m.length) :
    (List.zipWith f l m).getD i d' = f (l.getD i d) (m.getD i e) := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_zipWith]; exact lt_min hi hj), List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, List.getElem_zipWith]

/-- Five groups with the right number of waves. -/
def Shp {α : Type} (groups : List (List Wave)) (L : List (List α)) : Prop := L.length = 5 ∧ ∀ p < 5, (L.getD p []).length = waveNum groups p

theorem zip2 {α β γ : Type} {groups : List (List Wave)} (f : α → β → γ) (da : α) (db : β) (dc : γ) {A : List (List α)} {B : List (List β)}
    (hA : Shp groups A) (hB : Shp groups B) : Shp groups (zipL (fun (a : List α) (b : List β) => zipL f a b) A B) ∧
      ∀ p < 5, ∀ i < waveNum groups p, ((zipL (fun (a : List α) (b : List β) => zipL f a b) A B).getD p []).getD i dc = f ((A.getD p []).getD i da) ((B.getD p []).getD i db) := by
  have key : ∀ p < 5, (zipL (fun (a : List α) (b : List β) => zipL f a b) A B).getD p [] = List.zipWith f (A.getD p []) (B.getD p []) := by
    intro p hp
    rw [zipL_eq, getD_zip' _ A B p [] [] [] (by rw [hA.1]; exact hp) (by rw [hB.1]; exact hp), zipL_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [zipL_eq, List.length_zipWith, hA.1, hB.1]; rfl
  · intro p hp
    rw [key p hp, List.length_zipWith, hA.2 p hp, hB.2 p hp, min_self]
  · intro p hp i hi
    rw [key p hp]
    exact getD_zip' f _ _ i da db dc (by rw [hA.2 p hp]; exact hi) (by rw [hB.2 p hp]; exact hi)

/- ### Digits of the node sums -/

/-- The digit `j` (`j < 2n`) of a row of the doubled table read from the node on. -/
def dg (P : Par) (f : ℕ → ℕ → ℤ) (nd : Node) (j : ℕ) : ℤ := if nd.s / P.F + j < 2 * P.n then f nd.r ((j + nd.s / P.F) % P.n) + 2 ^ P.sm else 0

def nsum (P : Par) (f : ℕ → ℕ → ℤ) (l : List Node) (j : ℕ) : ℤ := (l.map fun nd : Node => (nd.w : ℤ) * dg P f nd j).sum

theorem dg_bd {P : Par} (h : P.Good) {f : ℕ → ℕ → ℤ} (hf : ∀ r < P.mm, ∀ j < P.n, 2 * |f r j| ≤ 2 ^ P.sm) {nd : Node} (hn : NodeOK P nd) (j : ℕ) :
    0 ≤ dg P f nd j ∧ 2 * dg P f nd j ≤ 3 * 2 ^ P.sm := by
  have h0 : (0 : ℤ) < 2 ^ P.sm := by positivity
  unfold dg
  split_ifs
  · have h1 := hf nd.r hn.1 ((j + nd.s / P.F) % P.n) (Nat.mod_lt _ h.n_pos)
    have h2 := abs_le.mp (le_refl |f nd.r ((j + nd.s / P.F) % P.n)|)
    constructor <;> linarith [h2.1, h2.2]
  · constructor <;> linarith

theorem nsum_bd {P : Par} (h : P.Good) {f : ℕ → ℕ → ℤ} (hf : ∀ r < P.mm, ∀ j < P.n, 2 * |f r j| ≤ 2 ^ P.sm) (j : ℕ) (l : List Node) (hl : ∀ nd ∈ l, NodeOK P nd) :
    0 ≤ nsum P f l j ∧ 2 * nsum P f l j ≤ 3 * 2 ^ P.sm * ((l.map Node.w).sum : ℕ) := by
  induction l with
  | nil => simp [nsum]
  | cons nd l ih =>
    obtain ⟨i1, i2⟩ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    obtain ⟨d1, d2⟩ := dg_bd h hf (hl nd List.mem_cons_self) j
    have hw : (0 : ℤ) ≤ nd.w := by positivity
    have e : nsum P f (nd :: l) j = nd.w * dg P f nd j + nsum P f l j := by simp [nsum]
    have m1 := mul_nonneg hw d1
    have m2 := mul_le_mul_of_nonneg_left d2 hw
    rw [e, List.map_cons, List.sum_cons]
    push_cast at i2 ⊢
    constructor
    · linarith
    · linarith

theorem nsum_low {P : Par} (h : P.Good) (f : ℕ → ℕ → ℤ) {j : ℕ} (hj : j < P.n) (l : List Node) (hl : ∀ nd ∈ l, NodeOK P nd) :
    nsum P f l j = ndSum P f l j + ((l.map Node.w).sum : ℕ) * 2 ^ P.sm := by
  induction l with
  | nil => simp [nsum, ndSum]
  | cons nd l ih =>
    have i1 := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    obtain ⟨_, s, hs, e⟩ := hl nd List.mem_cons_self
    have e1 : nd.s / P.F = s := by rw [e, Nat.mul_div_cancel_left _ h.F_pos]
    have e2 : dg P f nd j = f nd.r ((j + nd.s / P.F) % P.n) + 2 ^ P.sm := by unfold dg; rw [if_pos (by rw [e1]; omega)]
    have e3 : nsum P f (nd :: l) j = nd.w * dg P f nd j + nsum P f l j := by simp [nsum]
    have e4 : ndSum P f (nd :: l) j = nd.w * f nd.r ((j + nd.s / P.F) % P.n) + ndSum P f l j := by simp [ndSum]
    rw [e3, e4, i1, e2, List.map_cons, List.sum_cons]
    push_cast
    ring

/-- A row of the doubled table, read from a node on. -/
theorem node_row_pack {P : Par} (h : P.Good) {f : ℕ → ℕ → ℤ} (hf : ∀ r < P.mm, ∀ j < P.n, 2 * |f r j| ≤ 2 ^ P.sm) {nd : Node} (hn : NodeOK P nd) {x : ℕ}
    (hx : IsPack P.F P.n x (fun j => f nd.r j + 2 ^ P.sm)) :
    IsPack P.F (2 * P.n) (Nat.shiftRight (Nat.add x (Nat.shiftLeft x (P.F * P.n))) nd.s) (dg P f nd) := by
  have hn0 := h.n_pos
  have h1 : IsPack P.F (P.n + P.n) (x + x * 2 ^ (P.F * P.n)) (fun i => f nd.r (i % P.n) + 2 ^ P.sm) := by
    refine (hx.append hx).congr ?_
    intro i hi
    split_ifs with c
    · rw [Nat.mod_eq_of_lt c]
    · rw [Nat.mod_eq_sub_mod (not_lt.mp c), Nat.mod_eq_of_lt (by omega)]
  have hb : ∀ i : ℕ, 2 * |f nd.r (i % P.n)| ≤ 2 ^ P.sm := fun i => hf _ hn.1 _ (Nat.mod_lt _ hn0)
  have hp : (0 : ℤ) < 2 ^ P.sm := by positivity
  have hF : (2 : ℤ) ^ P.sm * 2 ≤ 2 ^ P.F := by
    rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by have := h.smsw; omega)
  obtain ⟨hr, s, hs, e⟩ := hn
  have h2 := h1.dropz (fun i _ => by have := neg_abs_le (f nd.r (i % P.n)); linarith [hb i]) (fun i _ => by have := le_abs_self (f nd.r (i % P.n)); linarith [hb i]) s
  have e1 : nd.s / P.F = s := by rw [e, Nat.mul_div_cancel_left _ h.F_pos]
  have e2 : Nat.shiftRight (Nat.add x (Nat.shiftLeft x (P.F * P.n))) nd.s = (x + x * 2 ^ (P.F * P.n)) >>> (P.F * s) := by
    rw [k_shr, k_add, k_shl, Nat.shiftLeft_eq, e]
  rw [e2, two_mul]
  refine h2.congr ?_
  intro i _
  unfold dg
  rw [e1, two_mul]
  by_cases c : s + i < P.n + P.n
  · rw [if_pos c, if_pos c, add_comm i s]
  · rw [if_neg c, if_neg c]

/-- The doubled table. -/
theorem twice_entry {P : Par} {groups : List (List Wave)} {T : Circ} {td : Dig} (hT : CircHolds P groups T td) {r : ℕ} (hr : r < P.mm) :
    Shp groups ((twice P.con T).getD r []) ∧ ∀ p < 5, ∀ i < waveNum groups p, (((twice P.con T).getD r []).getD p []).getD i ⟨0, 0⟩ =
      (fun x : Pr => Pr.mk (Nat.add x.re (Nat.shiftLeft x.re (P.F * P.n))) (Nat.add x.im (Nat.shiftLeft x.im (P.F * P.n)))) (((T.getD r []).getD p []).getD i ⟨0, 0⟩) := by
  obtain ⟨hl, hT⟩ := hT
  obtain ⟨h5, hT⟩ := hT r hr
  have e1 : (twice P.con T).getD r [] = (T.getD r []).map fun b : List Pr => b.map fun x : Pr =>
      Pr.mk (Nat.add x.re (Nat.shiftLeft x.re (P.F * P.n))) (Nat.add x.im (Nat.shiftLeft x.im (P.F * P.n))) := by
    unfold twice
    rw [mapL_eq, getD_mapX _ T r [] [] (by rw [hl]; exact hr), mapL_eq]
    simp only [mapL_eq]
    rfl
  have e2 : ∀ p < 5, ((twice P.con T).getD r []).getD p [] = ((T.getD r []).getD p []).map fun x : Pr =>
      Pr.mk (Nat.add x.re (Nat.shiftLeft x.re (P.F * P.n))) (Nat.add x.im (Nat.shiftLeft x.im (P.F * P.n))) := by
    intro p hp
    rw [e1, getD_mapX _ _ p [] [] (by rw [h5]; exact hp)]
  refine ⟨⟨by rw [e1, List.length_map, h5], ?_⟩, ?_⟩
  · intro p hp
    rw [e2 p hp, List.length_map, (hT p hp).1]
  · intro p hp i hi
    rw [e2 p hp, getD_mapX _ _ i (Pr.mk 0 0) (Pr.mk 0 0) (by rw [(hT p hp).1]; exact hi)]

/-- One part of the digits is at most half the scale. -/
theorem td_bd {P : Par} {groups : List (List Wave)} {td : Dig} (hB : CircBd P groups td) {p i : ℕ} (hp : p < 5) (hi : i < waveNum groups p) :
    ∀ r < P.mm, ∀ j < P.n, 2 * (|(td r p i j).1| + |(td r p i j).2|) ≤ 2 ^ P.sm := by
  intro r hr j hj
  refine le_trans ?_ (hB r hr j hj)
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h1 : |(td r p i j).1| + |(td r p i j).2| ≤ ∑ i ∈ Finset.range (waveNum groups p), (|(td r p i j).1| + |(td r p i j).2|) :=
    Finset.single_le_sum (f := fun i => |(td r p i j).1| + |(td r p i j).2|) (fun _ _ => by positivity) (Finset.mem_range.mpr hi)
  refine h1.trans ?_
  exact Finset.single_le_sum (f := fun p => ∑ i ∈ Finset.range (waveNum groups p), (|(td r p i j).1| + |(td r p i j).2|))
    (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_range.mpr hp)

/-- **Node sums.** -/
theorem nodeSum_pack {P : Par} (h : P.Good) {groups : List (List Wave)} (hg : groups.length = 5) {T : Circ} {td : Dig} (hT : CircHolds P groups T td)
    (hB : CircBd P groups td) (l : List Node) (hl : ∀ nd ∈ l, NodeOK P nd) :
    Shp groups (nodeSum (twice P.con T) groups l) ∧ ∀ p < 5, ∀ i < waveNum groups p,
      IsPack P.F (2 * P.n) (((nodeSum (twice P.con T) groups l).getD p []).getD i ⟨0, 0⟩).re (nsum P (fun r j => (td r p i j).1) l) ∧
        IsPack P.F (2 * P.n) (((nodeSum (twice P.con T) groups l).getD p []).getD i ⟨0, 0⟩).im (nsum P (fun r j => (td r p i j).2) l) := by
  induction l with
  | nil =>
    have e : nodeSum (twice P.con T) groups [] = groups.map fun g : List Wave => g.map fun _ : Wave => Pr.mk 0 0 := by
      change mapL _ groups = _
      rw [mapL_eq]
      simp only [mapL_eq]
    have e2 : ∀ p < 5, (nodeSum (twice P.con T) groups []).getD p [] = (groups.getD p []).map fun _ : Wave => Pr.mk 0 0 := by
      intro p hp
      rw [e, getD_mapX _ _ p [] [] (by rw [hg]; exact hp)]
    refine ⟨⟨by rw [e, List.length_map, hg], fun p hp => by rw [e2 p hp, List.length_map]; rfl⟩, ?_⟩
    intro p hp i hi
    rw [e2 p hp, getD_mapX _ _ i (Wave.mk 0 true) (Pr.mk 0 0) hi]
    exact ⟨zero_pack _ _, zero_pack _ _⟩
  | cons nd l ih =>
    obtain ⟨s1, i1⟩ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hn := hl nd List.mem_cons_self
    obtain ⟨s2, i2⟩ := twice_entry hT hn.1
    have e : nodeSum (twice P.con T) groups (nd :: l) = zipL (fun (a b : List Pr) => zipL (fun (x y : Pr) => Pr.mk (Nat.add (Nat.mul nd.w (Nat.shiftRight x.re nd.s)) y.re)
      (Nat.add (Nat.mul nd.w (Nat.shiftRight x.im nd.s)) y.im)) a b) ((twice P.con T).getD nd.r []) (nodeSum (twice P.con T) groups l) := by
      rw [← nthL_eq]; rfl
    obtain ⟨z1, z2⟩ := zip2 (groups := groups) (fun (x y : Pr) => Pr.mk (Nat.add (Nat.mul nd.w (Nat.shiftRight x.re nd.s)) y.re)
      (Nat.add (Nat.mul nd.w (Nat.shiftRight x.im nd.s)) y.im)) ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ s2 s1
    rw [e]
    refine ⟨z1, ?_⟩
    intro p hp i hi
    rw [z2 p hp i hi, i2 p hp i hi]
    obtain ⟨t1, t2⟩ := ((hT.2 nd.r hn.1).2 p hp).2 i hi
    have hb := td_bd hB hp hi
    have r1 := node_row_pack h (f := fun r j => (td r p i j).1) (fun r hr j hj => by have := hb r hr j hj; have := abs_nonneg (td r p i j).2; linarith) hn t1
    have r2 := node_row_pack h (f := fun r j => (td r p i j).2) (fun r hr j hj => by have := hb r hr j hj; have := abs_nonneg (td r p i j).1; linarith) hn t2
    refine ⟨((r1.smul nd.w).add (i1 p hp i hi).1).congr ?_, ((r2.smul nd.w).add (i1 p hp i hi).2).congr ?_⟩
    · intro j _; simp [nsum]
    · intro j _; simp [nsum]

/- ### The cut -/

/-- One digit of the cut, and its size. -/
theorem cut_digit (S M a b w : ℤ) (hS : 0 < S) (h1 : a - b = w) : (a + (M * 4 * (2 * S) + S) - b) / (2 * S) = (w + S) / (2 * S) + 4 * M := by
  have : a + (M * 4 * (2 * S) + S) - b = (w + S) + 4 * M * (2 * S) := by rw [← h1]; ring
  rw [this, Int.add_mul_ediv_right _ _ (by omega)]

theorem cutG_pack {P : Par} (h : P.Good) {f : ℕ → ℕ → ℤ} (hf : ∀ r < P.mm, ∀ j < P.n, 2 * |f r j| ≤ 2 ^ P.sm) {C : Corner} (hC : CornerFine P C) {p q : ℕ}
    (hp : IsPack P.F (2 * P.n) p (nsum P f C.pos)) (hq : IsPack P.F (2 * P.n) q (nsum P f C.neg)) :
    IsPack P.F P.n (cutG P.con p q) (fun j => (ndSum P f C.pos j - ndSum P f C.neg j + 2 ^ (P.sw - 1)) / 2 ^ P.sw + 2 ^ (P.sm + 2)) := by
  have hn0 := h.n_pos
  have hF := h.F_pos
  have b1 := fun j => nsum_bd h hf j C.pos hC.pos
  have b2 := fun j => nsum_bd h hf j C.neg hC.neg
  rw [← hC.bal] at b2
  have hw : (8 : ℤ) * ((C.pos.map Node.w).sum : ℕ) ≤ 21 * 2 ^ P.sw := by exact_mod_cast hC.wt8
  obtain ⟨sw, hsw⟩ : ∃ k : ℕ, P.sw = k + 1 := ⟨P.sw - 1, by have := h.sw_lo; omega⟩
  have hM : (0 : ℤ) < 2 ^ P.sm := by positivity
  have hS : (0 : ℤ) < 2 ^ sw := by positivity
  have hM1 : (1 : ℤ) ≤ 2 ^ P.sm := hM
  have eS : (2 : ℤ) ^ P.sw = 2 * 2 ^ sw := by rw [hsw, pow_succ]; ring
  have eM : (2 : ℤ) ^ (P.sm + 2) = 2 ^ P.sm * 4 := by rw [pow_add]; norm_num
  have hbig : (2 : ℤ) ^ (P.sw + (P.sm + 3)) = 2 ^ P.sm * 2 ^ sw * 16 := by rw [pow_add, pow_add, eS]; ring
  have hFF : (2 : ℤ) ^ (P.sw + (P.sm + 3)) ≤ 2 ^ P.F := pow_le_pow_right₀ (by norm_num) (by have := h.smsw; omega)
  rw [eS] at hw
  have hMW : (2 : ℤ) ^ P.sm * (8 * ((C.pos.map Node.w).sum : ℕ)) ≤ 2 ^ P.sm * (21 * (2 * 2 ^ sw)) := mul_le_mul_of_nonneg_left hw hM.le
  have hM8 : (16 : ℤ) ≤ 2 ^ P.sm := by
    calc (16 : ℤ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ P.sm := pow_le_pow_right₀ (by norm_num) (by have := h.sm_lo; omega)
  have hMS : 16 * (2 : ℤ) ^ sw ≤ 2 ^ P.sm * 2 ^ sw := mul_le_mul_of_nonneg_right hM8 hS.le
  have hMS0 : (0 : ℤ) < 2 ^ P.sm * 2 ^ sw := mul_pos hM hS
  have hk := const_pack hF (2 * P.n) (2 ^ (P.sm + 2) * 2 ^ P.sw + 2 ^ (P.sw - 1))
  have ek : ((2 ^ (P.sm + 2) * 2 ^ P.sw + 2 ^ (P.sw - 1) : ℕ) : ℤ) = 2 ^ P.sm * 4 * (2 * 2 ^ sw) + 2 ^ sw := by
    push_cast; rw [eM, eS, hsw, Nat.add_sub_cancel]
  rw [ek] at hk
  have lo : ∀ j : ℕ, 0 ≤ nsum P f C.pos j + (2 ^ P.sm * 4 * (2 * 2 ^ sw) + 2 ^ sw) - nsum P f C.neg j := by
    intro j; nlinarith [(b1 j).1, (b2 j).2]
  have up : ∀ j : ℕ, nsum P f C.pos j + (2 ^ P.sm * 4 * (2 * 2 ^ sw) + 2 ^ sw) - nsum P f C.neg j < 2 ^ (P.sw + (P.sm + 3)) := by
    intro j; rw [hbig]; nlinarith [(b1 j).2, (b2 j).1]
  have h1 := (hp.add hk).sub hq (fun j _ => by linarith [lo j])
  have h2 := h1.pick (k := 1) (c := P.n) (s := P.sw) (m := P.sm + 3) hF one_pos (fun j _ => lo j) (fun j _ => lt_of_lt_of_le (up j) hFF) (by omega)
    (by have := h.smsw; omega) (fun j _ => up _)
  rw [one_mul] at h2
  refine IsPack.congr (x := cutG P.con p q) h2 ?_
  intro j hj
  rw [one_mul, nsum_low h f hj _ hC.pos, nsum_low h f hj _ hC.neg, ← hC.bal, eS, eM, hsw, Nat.add_sub_cancel]
  rw [cut_digit (2 ^ sw) (2 ^ P.sm) _ _ (ndSum P f C.pos j - ndSum P f C.neg j) hS (by ring)]
  ring

/-- **`G` at a corner.** -/
theorem cornerG_pack {P : Par} (h : P.Good) {groups : List (List Wave)} (hg : groups.length = 5) {T : Circ} {td : Dig} (hT : CircHolds P groups T td)
    (hB : CircBd P groups td) {C : Corner} (hC : CornerFine P C) :
    Shp groups (cornerG P.con (twice P.con T) groups C) ∧ ∀ p < 5, ∀ i < waveNum groups p,
      IsPack P.F P.n (((cornerG P.con (twice P.con T) groups C).getD p []).getD i ⟨0, 0⟩).re (fun j => (Gint P td C p i j).1 + 2 ^ (P.sm + 2)) ∧
        IsPack P.F P.n (((cornerG P.con (twice P.con T) groups C).getD p []).getD i ⟨0, 0⟩).im (fun j => (Gint P td C p i j).2 + 2 ^ (P.sm + 2)) := by
  obtain ⟨s1, i1⟩ := nodeSum_pack h hg hT hB C.pos hC.pos
  obtain ⟨s2, i2⟩ := nodeSum_pack h hg hT hB C.neg hC.neg
  obtain ⟨z1, z2⟩ := zip2 (groups := groups) (fun (x y : Pr) => Pr.mk (cutG P.con x.re y.re) (cutG P.con x.im y.im)) ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ s1 s2
  refine ⟨z1, ?_⟩
  intro p hp i hi
  have e := z2 p hp i hi
  unfold cornerG
  rw [e]
  have hb := td_bd hB hp hi
  exact ⟨cutG_pack h (f := fun r j => (td r p i j).1) (fun r hr j hj => by have := hb r hr j hj; have := abs_nonneg (td r p i j).2; linarith) hC (i1 p hp i hi).1 (i2 p hp i hi).1,
    cutG_pack h (f := fun r j => (td r p i j).2) (fun r hr j hj => by have := hb r hr j hj; have := abs_nonneg (td r p i j).1; linarith) hC (i1 p hp i hi).2 (i2 p hp i hi).2⟩

end E99Hoop.PairCert
