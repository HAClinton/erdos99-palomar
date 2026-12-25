module

public import E99Hoop.Slim.S02.LPack
public import E99Hoop.Slim.S03.ProdW
public import E99Hoop.Cert.XNode

@[expose] public section

/-!
# The kernel function for a level: the integers of a level

`intStmt`: the pieces about packs joined, from `levOK … = true` to `TestInt` for every test.
-/

set_option autoImplicit false

namespace E99Hoop.Slim.S02.Lev

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03

namespace LInt

open LPack

/- ### Lists -/

theorem mapL_getD {α β : Type} (f : α → β) (l : List α) (i : ℕ) (d : α) (d' : β) (hi : i < l.length) : (mapL f l).getD i d' = f (l.getD i d) := by
  rw [mapL_eq]
  exact getD_mapX f l i d d' hi

theorem nth_map {α β : Type} (f : α → β) (l : List α) (i : ℕ) (d : α) (d' : β) (hi : i < l.length) : nthL d' (mapL f l) i = f (l.getD i d) := by
  rw [nthL_eq, mapL_getD f l i d d' hi]

theorem len_map {α β : Type} (f : α → β) (l : List α) : (mapL f l).length = l.length := by rw [mapL_eq, List.length_map]

theorem nth_lt {α β : Type} {f : α → β} {l : List α} {i : ℕ} {d' : β} (h : nthL d' (mapL f l) i ≠ d') : i < l.length := by
  by_contra hc
  apply h
  rw [nthL_eq, List.getD_eq_default _ _ (by rw [len_map]; omega)]

theorem all_mem {α : Type} {f : α → Bool} {l : List α} (h : allL f l = true) {x : α} (hx : x ∈ l) : f x = true := by
  rw [allL_eq, List.all_eq_true] at h
  exact h x hx

theorem getD_mem {α : Type} {l : List α} {i : ℕ} (d : α) (hi : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

/- ### The lanes of a double pack -/

variable {groups : List (List PairCert.Wave)} {n : ℕ}

theorem lane (hg : groups.length = 5) (hn : 0 < n) {p i j : ℕ} (hp : p < 5) (hi : i < waveNum groups p) (hj : j < n) (im : Bool) :
    ∃ D < 2 * kwOf groups * n, ∀ v : Bool → ℕ → ℕ → ℕ → ℤ, wd groups n v D = v im p i j := by
  obtain ⟨a, b⟩ := (slotStmt groups).1 p (by rw [hg]; exact hp) i hi
  have hN : ∀ e < 2 * kwOf groups, e * n + j < 2 * kwOf groups * n := fun e he => by
    calc e * n + j < e * n + n := Nat.add_lt_add_left hj _
      _ = (e + 1) * n := by ring
      _ ≤ _ := Nat.mul_le_mul_right n he
  have q1 : ∀ e, (e * n + j) / n = e := fun e => by rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, add_zero]
  have q2 : ∀ e, (e * n + j) % n = j := fun e => by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  cases im
  · refine ⟨(slot0 groups p + i) * n + j, hN _ (by omega), fun v => ?_⟩
    unfold wd
    rw [q1, q2, Nat.mod_eq_of_lt a, b, decide_eq_false (by omega)]
  · refine ⟨(kwOf groups + (slot0 groups p + i)) * n + j, hN _ (by omega), fun v => ?_⟩
    unfold wd
    rw [q1, q2, Nat.add_mod_left, Nat.mod_eq_of_lt a, b, decide_eq_true (by omega)]

theorem undig (z : ℕ → ℤ) : ∃ z' : ℕ → ℕ → ℕ → ℤ × ℤ, ∀ D < 2 * kwOf groups * n, wd groups n (fun im p i j => part im (z' p i j)) D = z D := by
  refine ⟨fun p i j => (z ((slot0 groups p + i) * n + j), z ((kwOf groups + (slot0 groups p + i)) * n + j)), fun D hD => ?_⟩
  have h1 : D / n < 2 * kwOf groups := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hD)
  have hk : 0 < kwOf groups := by have := Nat.zero_le (D / n); omega
  obtain ⟨-, -, s⟩ := (slotStmt groups).2.1 (D / n % kwOf groups) (Nat.mod_lt _ hk)
  unfold wd
  by_cases h : kwOf groups ≤ D / n
  · rw [decide_eq_true h]
    show z ((kwOf groups + (slot0 groups (waveAt2 groups (D / n % kwOf groups)).1 + (waveAt2 groups (D / n % kwOf groups)).2)) * n + D % n) = z D
    rw [s, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel' h, Nat.div_add_mod']
  · rw [decide_eq_false h]
    show z ((slot0 groups (waveAt2 groups (D / n % kwOf groups)).1 + (waveAt2 groups (D / n % kwOf groups)).2) * n + D % n) = z D
    rw [s, Nat.mod_eq_of_lt (by omega), Nat.div_add_mod']

theorem wd_all {R : ℤ → Prop} (hg : groups.length = 5) (hn : 0 < n) {v : Bool → ℕ → ℕ → ℕ → ℤ} (h : ∀ p < 5, ∀ i < waveNum groups p, ∀ j < n, ∀ im : Bool, R (v im p i j)) :
    ∀ D < 2 * kwOf groups * n, R (wd groups n v D) := fun _ hD =>
  h _ (ProdW.wd_idx slotStmt hg hD).1 _ (ProdW.wd_idx slotStmt hg hD).2 _ (Nat.mod_lt _ hn) _

theorem trn_wd (hn : 0 < n) (v : Bool → ℕ → ℕ → ℕ → ℤ) (s : ℕ) : trn n s (wd groups n v) = wd groups n (fun im p i j => v im p i ((j + s) % n)) := by
  funext D
  exact ProdW.wd_rot groups hn v D _ (Nat.mod_lt _ hn)

theorem ctD_wd (hn : 0 < n) (v : Bool → ℕ → ℕ → ℕ → ℤ) : ctD n (wd groups n v) = wd groups n (fun im p i j => ct6 n (v im p i) j) := by
  funext D
  unfold ctD
  rw [trn_wd hn, trn_wd hn]
  rfl

theorem recD_wd (hn : 0 < n) (v : Bool → ℕ → ℕ → ℕ → ℕ → ℤ) (r : List Tm) (D : ℕ) :
    recD n (fun s => wd groups n (fun im p i j => ct6 n (v im p i s) j)) r D = wd groups n (fun im p i j => rcV n (v im p i) r j) D := by
  unfold recD
  show _ = (r.map _).sum
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rw [trn_wd hn]
  rfl

/- ### The cut and the recipes in lanes -/

variable {P : Par} {l : LP}

theorem bR_cast (P : Par) (l : LP) (Dc : ℕ) : ((bR P l Dc : ℕ) : ℤ) = (l.kR : ℤ) + 56 * 2 ^ P.sx * Dc := by
  have h : bR P l Dc = l.kR + 56 * 2 ^ P.sx * Dc := rfl
  exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) h

theorem bR_le {Dc : ℕ} (hR : PackRoom P l Dc) : 32 * ((bR P l Dc : ℕ) : ℤ) ≤ 2 ^ P.F ∧ 40 * 2 ^ P.sx * (l.Wm : ℤ) ≤ ((bR P l Dc : ℕ) : ℤ) := by
  have S0 : (0 : ℤ) < 2 ^ P.sx := by positivity
  have a : (2 : ℤ) ^ P.sx * Dc ≤ 2 ^ P.sx * l.Wm := mul_le_mul_of_nonneg_left (by exact_mod_cast hR.Dc_le) S0.le
  have a1 : (96 : ℤ) * 2 ^ P.sx * l.Wm ≤ l.kR := by exact_mod_cast hR.kR_lo
  have a2 : (64 : ℤ) * l.kR ≤ 2 ^ P.F := by exact_mod_cast hR.kR_hi
  have a3 : (0 : ℤ) ≤ 2 ^ P.sx * Dc := by positivity
  rw [bR_cast]
  constructor <;> linarith

theorem cutZ (hK : CutStmt) (hG : P.Good) (hg : groups.length = 5) {Dc c up x : ℕ} (hR : PackRoom P l Dc)
    (hc : c = 1 ∧ up = (conN (conW P (kwOf groups)) P l Dc).up1 ∨ c = 3 ∧ up = (conN (conW P (kwOf groups)) P l Dc).up3) {X : Bool → ℕ → ℕ → ℕ → ℤ}
    (hx : IsPack P.F (2 * kwOf groups * P.n) x (fun D => wd groups P.n X D + ((c * bR P l Dc : ℕ) : ℤ)))
    (hX : ∀ D < 2 * kwOf groups * P.n, |wd groups P.n X D| ≤ ((c * bR P l Dc : ℕ) : ℤ))
    (hn : nodeC (conN (conW P (kwOf groups)) P l Dc) (cutQ (conN (conW P (kwOf groups)) P l Dc) l up x) = true) :
    ∃ z : ℕ → ℕ → ℕ → ℤ × ℤ, ZHolds P l groups (nodeZ (conN (conW P (kwOf groups)) P l Dc) (cutQ (conN (conW P (kwOf groups)) P l Dc) l up x)) z ∧
      ∀ p < 5, ∀ i < waveNum groups p, ∀ j < P.n, ∀ im : Bool, 2 * |2 ^ l.m1 * part im (z p i j) - X im p i j| ≤ 2 ^ l.m1 := by
  obtain ⟨z0, h1, h2⟩ := hK P (kwOf groups) l Dc c up x _ hG hR hc hx hX hn
  obtain ⟨z, hz⟩ := undig (groups := groups) (n := P.n) z0
  have h3 : ∀ p < 5, ∀ i < waveNum groups p, ∀ j < P.n, ∀ im : Bool,
      -2 ^ l.bw ≤ part im (z p i j) ∧ part im (z p i j) < 2 ^ l.bw ∧ 2 * |2 ^ l.m1 * part im (z p i j) - X im p i j| ≤ 2 ^ l.m1 := by
    intro p hp i hi j hj im
    obtain ⟨D, hD, hv⟩ := lane hg hG.n_pos hp hi hj im
    have h4 := h2 D hD
    rw [← hz D hD, hv, hv X] at h4
    exact h4
  refine ⟨z, ⟨h1.congr fun D hD => ?_, fun p hp i hi j hj im => ⟨(h3 p hp i hi j hj im).1, (h3 p hp i hi j hj im).2.1⟩⟩, fun p hp i hi j hj im => (h3 p hp i hi j hj im).2.2⟩
  rw [← hz D hD]
  rfl

/-- What is known of the pack of a recipe. -/
def RecP (P : Par) (l : LP) (groups : List (List PairCert.Wave)) (Dc : ℕ) (v : Bool → ℕ → ℕ → ℕ → ℕ → ℤ) (x : ℕ) (r : List Tm) : Prop :=
  IsPack P.F (2 * kwOf groups * P.n) x (fun D => wd groups P.n (fun im p i j => rcV P.n (v im p i) r j) D + ((bR P l Dc : ℕ) : ℤ)) ∧
    ∀ D < 2 * kwOf groups * P.n, |wd groups P.n (fun im p i j => rcV P.n (v im p i) r j) D| ≤ ((bR P l Dc : ℕ) : ℤ)

theorem recP (hRe : RecStmt) (hG : P.Good) {Dc : ℕ} (hR : PackRoom P l Dc) {v : Bool → ℕ → ℕ → ℕ → ℕ → ℤ} {xs : List ℕ}
    (hxs : ∀ i < xs.length, IsPack P.F (2 * kwOf groups * P.n) (xs.getD i 0) (fun D => wd groups P.n (fun im p i' j => ct6 P.n (v im p i' i) j) D + 56 * 2 ^ P.sx) ∧
      ∀ D < 2 * kwOf groups * P.n, |wd groups P.n (fun im p i' j => ct6 P.n (v im p i' i) j) D| ≤ 40 * 2 ^ P.sx)
    {r : List Tm} (hr : recOK l P.n xs.length Dc r = true) :
    RecP P l groups Dc v (recW (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l Dc) xs r) r := by
  obtain ⟨a, b⟩ := hRe P (kwOf groups) l Dc xs (fun s => wd groups P.n (fun im p i j => ct6 P.n (v im p i s) j)) r hG hR hxs hr
  refine ⟨a.congr fun D _ => by rw [recD_wd hG.n_pos, bR_cast], fun D hD => ?_⟩
  have h := b D hD
  rw [recD_wd hG.n_pos] at h
  exact h.trans (bR_le hR).2

/- ### The constants -/

theorem aOf_ge (μ z : ℕ) : μ * z ≤ 2 ^ 60 * aOf μ z := by
  have e : aOf μ z = μ * z / 2 ^ 60 + 1 := by
    show ((μ * z) >>> 60) + 1 = _
    rw [Nat.shiftRight_eq_div_pow]
  rw [e]
  generalize μ * z = m
  omega

theorem aOf_sum (μ a b c d : ℕ) : μ * (a + b + c + d) ≤ 2 ^ 60 * (aOf μ a + aOf μ b + aOf μ c + aOf μ d) := by
  have h1 := aOf_ge μ a
  have h2 := aOf_ge μ b
  have h3 := aOf_ge μ c
  have h4 := aOf_ge μ d
  rw [mul_add, mul_add, mul_add, mul_add, mul_add, mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4

theorem vint_add (ct sn : ℕ → ℤ) (a b : ℕ → ℕ → ℕ → ℤ × ℤ) (x y j : ℕ) :
    Vint groups ct sn (fun p i j => a p i j + b p i j) 1 x y j = Vint groups ct sn a 1 x y j + Vint groups ct sn b 1 x y j := by
  have h : ∀ p, Yint groups ct sn (fun p i j => a p i j + b p i j) p y j = Yint groups ct sn a p y j + Yint groups ct sn b p y j := fun p => by
    apply Prod.ext
    · simp only [Yint, Prod.fst_add, Prod.snd_add]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp only [Yint, Prod.fst_add, Prod.snd_add]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
  unfold Vint
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [h p]
  simp only [Prod.fst_add, Prod.snd_add]
  ring

theorem part_add (im : Bool) (a b : ℤ × ℤ) : part im (a + b) = part im a + part im b := by cases im <;> rfl

/- ### A test with its own transform -/

/-- The factor of the constants. -/
def muN (P : Par) (l : LP) : ℕ := Nat.mul (Nat.mul 6 (Nat.pow 2 (Nat.sub P.sx l.m1))) l.tt

variable {L : Lvl} {td : Dig} {ed : Dig} {xs : List ℕ}

theorem testA (hK : CutStmt) (hP : PosStmt) (hG : P.Good) (hgr : GrpOK groups) (hR : PackRoom P l L.Dc) (hT : TransRoom P l) (hθ : 4 * (thMax P l L.Dc + 1) ≤ 2 ^ P.F)
    (hrec : ∀ r, r ∈ L.rP ∨ r ∈ L.rM ∨ r ∈ L.rV → RecP P l groups L.Dc (sdV P td ed L) (recW (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l L.Dc) xs r) r) {d : Nd}
    (h : ndA (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l L.Dc) (cT P l (kwOf groups) 0)
      (dT P l groups 0 (Nat.sub (Nat.mul 5 (Nat.pow 2 (Nat.sub P.F 3))) (Nat.succ (thMax P l L.Dc)))) l (muN P l) P.n (Nat.add (Nat.mul L.Dc L.m) l.er)
      (mapL (kapR l.e1 (kapsOf P L)) L.rP) (mapL (kapR l.e1 (kapsOf P L)) L.rM) (mapL (kapR l.e1 (kapsOf P L)) L.rV)
      (mapL (recW (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l L.Dc) xs) L.rP) (mapL (recW (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l L.Dc) xs) L.rM)
      (mapL (recW (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l L.Dc) xs) L.rV) d = true) : TestInt P l L groups td ed d := by
  obtain ⟨a, q⟩ := and_iff.1 h
  obtain ⟨a1, a⟩ := and_iff.1 a
  obtain ⟨a2, a⟩ := and_iff.1 a
  obtain ⟨a3, a4⟩ := and_iff.1 a
  replace a1 := Nat.le_of_ble_eq_true a1
  replace a2 := Nat.le_of_ble_eq_true a2
  replace a3 := Nat.le_of_ble_eq_true a3
  replace a4 := Nat.le_of_ble_eq_true a4
  have x1 : d.x < L.rP.length := nth_lt (Nat.pos_iff_ne_zero.1 a2)
  have x2 : d.y < L.rM.length := nth_lt (Nat.pos_iff_ne_zero.1 a3)
  have x3 : d.v < L.rV.length := nth_lt (Nat.pos_iff_ne_zero.1 a4)
  obtain ⟨q1, q2⟩ := and_iff.1 q
  rw [nth_map _ _ _ [] _ x1] at a2
  rw [nth_map _ _ _ [] _ x2] at a3
  rw [nth_map _ _ _ [] _ x3] at a4
  rw [nth_map _ _ _ [] _ x1, nth_map _ _ _ [] _ x2, nth_map _ _ _ [] _ x3] at q1
  rw [nth_map _ _ _ [] _ x1, nth_map _ _ _ [] _ x2, nth_map _ _ _ [] _ x3, nth_map _ _ _ [] _ x1, nth_map _ _ _ [] _ x2, nth_map _ _ _ [] _ x3] at q2
  obtain ⟨p1, b1⟩ := hrec _ (Or.inl (getD_mem [] x1))
  obtain ⟨p2, b2⟩ := hrec _ (Or.inr (Or.inl (getD_mem [] x2)))
  obtain ⟨p3, b3⟩ := hrec _ (Or.inr (Or.inr (getD_mem [] x3)))
  obtain ⟨r1, -⟩ := bR_le hR
  have F1 : (0 : ℤ) < 2 ^ P.F := by positivity
  have p4 := (p1.add p2).add (rotz hG p3 (fun D hD => by have := abs_le.1 (b3 D hD); constructor <;> linarith) a1)
  rw [trn_wd hG.n_pos] at p4
  have e : ∀ D, wd groups P.n (fun im p i j => tsV P.n (sdV P td ed L im p i) L d j) D = wd groups P.n (fun im p i j => rcV P.n (sdV P td ed L im p i) (L.rP.getD d.x []) j) D +
      wd groups P.n (fun im p i j => rcV P.n (sdV P td ed L im p i) (L.rM.getD d.y []) j) D +
      wd groups P.n (fun im p i j => rcV P.n (sdV P td ed L im p i) (L.rV.getD d.v []) ((j + d.s) % P.n)) D := fun _ => rfl
  obtain ⟨z, hz, hc⟩ := cutZ (c := 3) (X := fun im p i j => tsV P.n (sdV P td ed L im p i) L d j) hK hG hgr.len hR (Or.inr ⟨rfl, rfl⟩)
    (p4.congr fun D _ => by rw [e]; push_cast; ring)
    (fun D hD => by
      have c1 := abs_le.1 (b1 D hD)
      have c2 := abs_le.1 (b2 D hD)
      have c3 : |trn P.n d.s (wd groups P.n (fun im p i j => rcV P.n (sdV P td ed L im p i) (L.rV.getD d.v []) j)) D| ≤ ((bR P l L.Dc : ℕ) : ℤ) := b3 _ (idx hG.n_pos hD d.s)
      rw [trn_wd hG.n_pos] at c3
      have c3 := abs_le.1 c3
      rw [e, abs_le]
      push_cast
      constructor <;> linarith) q1
  have M0 : (0 : ℤ) < 2 ^ l.m1 := by positivity
  exact ⟨x1, x2, x3, a1, a2, a3, a4, _, z, aOf_ge (muN P l) _, fun p hp i hi j hj im => (hc p hp i hi j hj im).trans (by linarith), hP P groups l _ _ _ z hG hgr hT hθ hz q2⟩

/- ### Tests with the tables of their recipes -/

/-- The start constant of the transform for a table. -/
def e0B (P : Par) (l : LP) : ℕ := Nat.add (Nat.mul 5 (Nat.pow 2 (Nat.sub P.F 3))) (Nat.pow 2 (Nat.sub (Nat.add l.m2 (Nat.div P.F 2)) 5))

theorem tabP (hK : CutStmt) (hTa : TabStmt) (hG : P.Good) (hgr : GrpOK groups) {Dc θ ac μ : ℕ} (hR : PackRoom P l Dc) (hT : TransRoom P l) (hTR : TabRoom P l)
    {v : Bool → ℕ → ℕ → ℕ → ℕ → ℤ} {ks : List ℕ} {r : List Tm}
    (hrec : RecP P l groups Dc v (recW (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l Dc) xs r) r)
    (h : (tabO (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l Dc) (cT P l (kwOf groups) l.ext) (cB P l θ ac) l (dT P l groups l.ext (e0B P l)) μ xs ks r).ok = true) :
    1 ≤ kapR l.e1 ks r ∧ ∃ z : ℕ → ℕ → ℕ → ℤ × ℤ,
      (∀ p < 5, ∀ i < waveNum groups p, ∀ j < P.n, ∀ im : Bool, 2 * |2 ^ l.m1 * part im (z p i j) - rcV P.n (v im p i) r j| ≤ 2 ^ l.m1) ∧
      TabHolds P l groups z (aOf μ (kapR l.e1 ks r))
        (tabO (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l Dc) (cT P l (kwOf groups) l.ext) (cB P l θ ac) l (dT P l groups l.ext (e0B P l)) μ xs ks r).T := by
  obtain ⟨a1, a⟩ := and_iff.1 h
  obtain ⟨a2, a⟩ := and_iff.1 a
  obtain ⟨a3, a4⟩ := and_iff.1 a
  obtain ⟨z, hz, hc⟩ := cutZ (c := 1) (X := fun im p i j => rcV P.n (v im p i) r j) hK hG hgr.len hR (Or.inl ⟨rfl, rfl⟩) (by rw [one_mul]; exact hrec.1) (by rw [one_mul]; exact hrec.2) a2
  exact ⟨Nat.le_of_ble_eq_true a1, z, hc, hTa P groups l _ _ θ ac z hG hgr hT hTR hz (Nat.le_of_ble_eq_true a3) a4⟩

theorem ok_lt {α : Type} {f : α → TabR} {l : List α} {i : ℕ} (h : (nthL (TabR.mk false 0) (mapL f l) i).ok = true) : i < l.length := by
  refine nth_lt (f := f) (d' := TabR.mk false 0) fun hc => ?_
  rw [hc] at h
  exact Bool.false_ne_true h

theorem testB (hK : CutStmt) (hTa : TabStmt) (hTr : TripStmt) (hG : P.Good) (hgr : GrpOK groups) (hR : PackRoom P l L.Dc) (hT : TransRoom P l) (hTR : TabRoom P l)
    (hrec : ∀ r, r ∈ L.rP ∨ r ∈ L.rM ∨ r ∈ L.rV → RecP P l groups L.Dc (sdV P td ed L) (recW (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l L.Dc) xs r) r) {d : Nd}
    {B : ConB} (hB : B = cB P l (thMax P l L.Dc) (aOf (muN P l) (Nat.add (Nat.mul L.Dc L.m) l.er))) {f : List Tm → TabR}
    (hf : f = tabO (conW P (kwOf groups)) (conN (conW P (kwOf groups)) P l L.Dc) (cT P l (kwOf groups) l.ext) B l (dT P l groups l.ext (e0B P l)) (muN P l) xs (kapsOf P L))
    (h : ndB (cT P l (kwOf groups) l.ext) B (mapL (fun r : List Tm => addC B (f r)) L.rP) (mapL f L.rM) (mapL f L.rV) d = true) : TestInt P l L groups td ed d := by
  obtain ⟨a, q⟩ := and_iff.1 h
  obtain ⟨a1, a⟩ := and_iff.1 a
  obtain ⟨a2, a⟩ := and_iff.1 a
  obtain ⟨a3, a4⟩ := and_iff.1 a
  have s1 : d.s ≤ l.ext := Nat.le_of_ble_eq_true a1
  have x1 := ok_lt a2
  have x2 := ok_lt a3
  have x3 := ok_lt a4
  rw [nth_map _ _ _ [] _ x1] at a2
  rw [nth_map _ _ _ [] _ x2] at a3
  rw [nth_map _ _ _ [] _ x3] at a4
  rw [nth_map _ _ _ [] _ x1, nth_map _ _ _ [] _ x2, nth_map _ _ _ [] _ x3] at q
  subst hf
  subst hB
  obtain ⟨k1, z1, c1, t1⟩ := tabP hK hTa hG hgr hR hT hTR (hrec _ (Or.inl (getD_mem [] x1))) a2
  obtain ⟨k2, z2, c2, t2⟩ := tabP hK hTa hG hgr hR hT hTR (hrec _ (Or.inr (Or.inl (getD_mem [] x2)))) a3
  obtain ⟨k3, z3, c3, t3⟩ := tabP hK hTa hG hgr hR hT hTR (hrec _ (Or.inr (Or.inr (getD_mem [] x3)))) a4
  refine ⟨x1, x2, x3, s1.trans hT.ext, k1, k2, k3, _, fun p i j => z1 p i j + z2 p i j + z3 p i ((j + d.s) % P.n), aOf_sum (muN P l) _ _ _ _, fun p hp i hi j hj im => ?_,
    fun x y j hx hy hj => ?_⟩
  · have e1 := c1 p hp i hi j hj im
    have e2 := c2 p hp i hi j hj im
    have e3 := c3 p hp i hi ((j + d.s) % P.n) (Nat.mod_lt _ hG.n_pos) im
    have e4 := abs_add_le ((2 ^ l.m1 * part im (z1 p i j) - rcV P.n (sdV P td ed L im p i) (L.rP.getD d.x []) j) +
      (2 ^ l.m1 * part im (z2 p i j) - rcV P.n (sdV P td ed L im p i) (L.rM.getD d.y []) j))
      (2 ^ l.m1 * part im (z3 p i ((j + d.s) % P.n)) - rcV P.n (sdV P td ed L im p i) (L.rV.getD d.v []) ((j + d.s) % P.n))
    have e5 := abs_add_le (2 ^ l.m1 * part im (z1 p i j) - rcV P.n (sdV P td ed L im p i) (L.rP.getD d.x []) j)
      (2 ^ l.m1 * part im (z2 p i j) - rcV P.n (sdV P td ed L im p i) (L.rM.getD d.y []) j)
    have e6 : 2 ^ l.m1 * part im (z1 p i j + z2 p i j + z3 p i ((j + d.s) % P.n)) - tsV P.n (sdV P td ed L im p i) L d j =
        (2 ^ l.m1 * part im (z1 p i j) - rcV P.n (sdV P td ed L im p i) (L.rP.getD d.x []) j) +
        (2 ^ l.m1 * part im (z2 p i j) - rcV P.n (sdV P td ed L im p i) (L.rM.getD d.y []) j) +
        (2 ^ l.m1 * part im (z3 p i ((j + d.s) % P.n)) - rcV P.n (sdV P td ed L im p i) (L.rV.getD d.v []) ((j + d.s) % P.n)) := by
      rw [part_add, part_add]
      unfold tsV
      ring
    beta_reduce
    rw [e6]
    linarith
  · have e := hTr P groups l z1 z2 z3 _ _ _ _ _ _ d.s _ _ hG hT hTR t1 t2 t3 s1 q x y j hx hy hj
    have e1 : Vz l groups (fun p i j => z1 p i j + z2 p i j + z3 p i ((j + d.s) % P.n)) x y j = Vz l groups z1 x y j + Vz l groups z2 x y j + Vz l groups z3 x y ((j + d.s) % P.n) := by
      unfold Vz
      rw [vint_add _ _ (fun p i j => z1 p i j + z2 p i j) (fun p i j => z3 p i ((j + d.s) % P.n)), vint_add]
      rfl
    rw [e1]
    exact e

/- ### The sides -/

theorem fits {tab : List Cs} {st sa ne : ℕ} {offs : List Off} {s : Sd} (hl : lenL offs = ne) (h : sdOK tab (Nat.add 20 P.ff) st sa offs s = true) : SdFits P ne s := by
  obtain ⟨a, b⟩ := and_iff.1 h
  obtain ⟨a1, a⟩ := and_iff.1 a
  obtain ⟨a2, a⟩ := and_iff.1 a
  obtain ⟨a3, -⟩ := and_iff.1 a
  obtain ⟨b, c⟩ := and_iff.1 b
  obtain ⟨b1, b2⟩ := and_iff.1 b
  obtain ⟨-, c⟩ := and_iff.1 c
  have c1 : Nat.ble (Nat.succ s.B) (Nat.mul 3 (Nat.pow 2 (Nat.add 20 P.ff))) = true := (and_iff.1 c).1
  rw [hl] at b1 b2
  exact ⟨Nat.le_of_ble_eq_true a1, Nat.le_of_ble_eq_true a2, Nat.le_of_ble_eq_true a3, Nat.le_of_succ_le (Nat.le_of_ble_eq_true c1), Nat.le_of_ble_eq_true b1, Nat.le_of_ble_eq_true b2⟩

theorem sides (hS : SideStmt) (hC : CtlStmt) {G : Glob} {circ : Circ} (hG : P.Good) (hgr : GrpOK G.groups) (hR : PackRoom P l L.Dc)
    (hCi : CircHolds P G.groups circ td) (hCb : CircBd P G.groups td)
    (hE : ∀ e < L.fs.length, ETabHolds P G.groups ((esL P G (offsOf P L)).getD e []) (ed e) ∧ EBd P G.groups (ed e))
    (hok : ∀ s ∈ sdsOf P L, SdFits P L.fs.length s)
    (hxs : xs = mapL (fun d : Sd => ctlT (conW P (kwOf G.groups)) (conN (conW P (kwOf G.groups)) P l L.Dc)
      (sideW (conW P (kwOf G.groups)) P.con (tvOf P G.groups circ) (ewsOf P G.groups (esL P G (offsOf P L))) d)) (sdsOf P L)) :
    ∀ i < xs.length, IsPack P.F (2 * kwOf G.groups * P.n) (xs.getD i 0) (fun D => wd G.groups P.n (fun im p i' j => ct6 P.n (sdV P td ed L im p i' i) j) D + 56 * 2 ^ P.sx) ∧
      ∀ D < 2 * kwOf G.groups * P.n, |wd G.groups P.n (fun im p i' j => ct6 P.n (sdV P td ed L im p i' i) j) D| ≤ 40 * 2 ^ P.sx := by
  intro i hi
  have hi' : i < (sdsOf P L).length := by rw [hxs, len_map] at hi; exact hi
  have hle : (esL P G (offsOf P L)).length = L.fs.length := by unfold esL offsOf; rw [len_map, len_map]
  have h9 : ∀ g ∈ G.groups, g.length ≤ 9 := fun g hg => by
    have h1 := hgr.even g hg
    have h2 := hgr.odd g hg
    have h3 := g.length_eq_length_filter_add fun w : PairCert.Wave => decide (w.q % 2 = 0)
    have h4 : (g.filter fun w : PairCert.Wave => !decide (w.q % 2 = 0)) = g.filter fun w : PairCert.Wave => decide (w.q % 2 = 1) :=
      List.filter_congr fun w _ => by
        rcases Nat.mod_two_eq_zero_or_one w.q with e | e <;> simp [e]
    rw [h4] at h3
    omega
  obtain ⟨a, b⟩ := hS P G.groups circ td (esL P G (offsOf P L)) ed ((sdsOf P L).getD i ⟨0, 0, 0, 0, 0, 0⟩) hG hgr.len h9 hCi hCb (by rw [hle]; exact hE)
    (by rw [hle]; exact hok _ (getD_mem _ hi'))
  have c := hC P (kwOf G.groups) _ l L.Dc (wd G.groups P.n fun im p i' j => sdV P td ed L im p i' i j) hG hR a (wd_all (R := fun z => |z| ≤ 3 * 2 ^ P.sx) hgr.len hG.n_pos b)
  rw [ctD_wd hG.n_pos] at c
  rw [hxs, mapL_getD _ _ i ⟨0, 0, 0, 0, 0, 0⟩ 0 hi']
  exact c

end LInt

open LPack LInt

/-- **The integers of a level.** -/
theorem intStmt (hS : SideStmt) (hC : CtlStmt) (hR : RecStmt) (hK : CutStmt) (hP : PosStmt) (hT : TabStmt) (hD : TripStmt) : IntStmt := by
  intro P G circ l L td ed hG hgr hRo hTr hTa hθ hCi hCb hE h
  have ek : lenL (flatL G.groups) = kwOf G.groups := (slotStmt G.groups).2.2
  have es : esW (conW P (kwOf G.groups)) P.con G (offsOf P L) = ewsOf P G.groups (esL P G (offsOf P L)) := by
    unfold esW ewsOf esL
    rw [mapL_eq, mapL_eq, mapL_eq, List.map_map]
    rfl
  unfold levOK at h
  rw [ek] at h
  obtain ⟨h1, h2⟩ := and_iff.1 h
  have h1 : levS P l L = true := h1
  refine ⟨h1, fun e he d hd => ?_⟩
  obtain ⟨xs, hxs⟩ : ∃ xs, xs = mapL (fun d : Sd => ctlT (conW P (kwOf G.groups)) (conN (conW P (kwOf G.groups)) P l L.Dc)
      (sideW (conW P (kwOf G.groups)) P.con (tvOf P G.groups circ) (esW (conW P (kwOf G.groups)) P.con G (offsOf P L)) d)) (sdsOf P L) := ⟨_, rfl⟩
  have h3 : @Nat.rec (fun _ => Bool) (runA (conW P (kwOf G.groups)) (conN (conW P (kwOf G.groups)) P l L.Dc) P l G.groups (muN P l) P.n xs (kapsOf P L) L)
      (fun _ _ => runB (conW P (kwOf G.groups)) (conN (conW P (kwOf G.groups)) P l L.Dc) P l G.groups (muN P l) P.n xs (kapsOf P L) L) L.md = true := by
    rw [hxs]
    exact h2
  rw [es] at hxs
  obtain ⟨-, b⟩ := and_iff.1 h1
  obtain ⟨b1, b⟩ := and_iff.1 b
  obtain ⟨b2, b⟩ := and_iff.1 b
  obtain ⟨b3, b4⟩ := and_iff.1 b
  have hl : xs.length = lenL L.sd := by rw [hxs, len_map, PackW.lenL_eq]; unfold sdsOf; rw [len_map]
  have hsd := sides hS hC hG hgr hRo hCi hCb hE (fun s hs => fits (by rw [PackW.lenL_eq]; unfold offsOf; rw [len_map]) (all_mem b1 hs)) hxs
  have hrec : ∀ r, r ∈ L.rP ∨ r ∈ L.rM ∨ r ∈ L.rV →
      RecP P l G.groups L.Dc (sdV P td ed L) (recW (conW P (kwOf G.groups)) (conN (conW P (kwOf G.groups)) P l L.Dc) xs r) r := fun r hr => by
    refine recP hR hG hRo hsd ?_
    rw [hl]
    rcases hr with hr | hr | hr
    · exact all_mem b2 hr
    · exact all_mem b3 hr
    · exact all_mem b4 hr
  cases hm : L.md with
  | zero =>
    rw [hm] at h3
    have h4 : runA (conW P (kwOf G.groups)) (conN (conW P (kwOf G.groups)) P l L.Dc) P l G.groups (muN P l) P.n xs (kapsOf P L) L = true := h3
    unfold runA at h4
    have h5 := all_mem h4 he
    have h6 := all_mem (l := e.nds) h5 hd
    exact testA hK hP hG hgr hRo hTr hθ hrec h6
  | succ m =>
    rw [hm] at h3
    have h4 : runB (conW P (kwOf G.groups)) (conN (conW P (kwOf G.groups)) P l L.Dc) P l G.groups (muN P l) P.n xs (kapsOf P L) L = true := h3
    unfold runB at h4
    have h5 := all_mem h4 he
    have h6 := all_mem (l := e.nds) h5 hd
    exact testB hK hT hD hG hgr hRo hTr hTa hrec rfl rfl h6

end E99Hoop.Slim.S02.Lev
