module

public import E99Hoop.Cert.TestBase

@[expose] public section

/-!
# The rows `Y_p` (push PAIRCERT, helper A)

`groupY_pack`: `groupY` makes from the chunks of one group the rows with the digits `Yint … p y j + kY` at the places `48 j + y`, `j < n + 3` (turns mod `n`).
-/

set_option autoImplicit false

namespace E99Hoop.PairCert

/- ### One chunk -/

theorem core_id (k : ℕ) (u v c s : ℕ → ℤ) (b t : ℤ) :
    ∑ i ∈ Finset.range k, ((u i + b) * (c i + t) + (v i + b) * (t + s i)) + 2 * (b * t) * k =
      ∑ i ∈ Finset.range k, (u i * c i + v i * s i) + (∑ i ∈ Finset.range k, (u i + b + (v i + b))) * t + b * ∑ i ∈ Finset.range k, (c i + t + (t + s i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    push_cast
    linear_combination ih

theorem chunk_core {P : Par} (hP : P.Good) (k : ℕ) {tre ng b : ℕ} (u v ci si : ℕ → ℕ → ℤ)
    (h1 : IsPack P.F (48 * P.c) tre (fun D => ∑ i ∈ Finset.range k, ((u i (D / 48) + P.bX) * (ci i (D % 48) + P.tt) + (v i (D / 48) + P.bX) * (P.tt + si i (D % 48)))))
    (h2 : IsPack (48 * P.F) P.c ng (fun l => ∑ i ∈ Finset.range k, (u i l + P.bX + (v i l + P.bX))))
    (h3 : IsPack P.F 48 b (fun y => ∑ i ∈ Finset.range k, (ci i y + P.tt + (P.tt + si i y))))
    (hpos : ∀ D < 48 * P.c, 0 ≤ ∑ i ∈ Finset.range k, (u i (D / 48) * ci i (D % 48) + v i (D / 48) * si i (D % 48)) + P.kY) :
    IsPack P.F (48 * P.c) (tre + rep (48 * P.F) P.c * ((P.kY + 2 * (P.bX * P.tt) * k) * rep P.F 48) - (ng * (P.tt * rep P.F 48) + rep (48 * P.F) P.c * (P.bX * b)))
      (fun D => ∑ i ∈ Finset.range k, (u i (D / 48) * ci i (D % 48) + v i (D / 48) * si i (D % 48)) + P.kY) := by
  have hF := hP.F_pos
  have r := rep_pack (w := 48 * P.F) (by omega) P.c
  have pa := r.nest (const_pack hF 48 (P.kY + 2 * (P.bX * P.tt) * k))
  have pn := h2.nest (const_pack hF 48 P.tt)
  have pb := r.nest (h3.smul P.bX)
  have key : ∀ D : ℕ, ∑ i ∈ Finset.range k, ((u i (D / 48) + P.bX) * (ci i (D % 48) + P.tt) + (v i (D / 48) + P.bX) * (P.tt + si i (D % 48))) +
      1 * ((P.kY + 2 * (P.bX * P.tt) * k : ℕ) : ℤ) - ((∑ i ∈ Finset.range k, (u i (D / 48) + P.bX + (v i (D / 48) + P.bX))) * P.tt +
        1 * (P.bX * ∑ i ∈ Finset.range k, (ci i (D % 48) + P.tt + (P.tt + si i (D % 48))))) =
      ∑ i ∈ Finset.range k, (u i (D / 48) * ci i (D % 48) + v i (D / 48) * si i (D % 48)) + P.kY := fun D => by
    have := core_id k (fun i => u i (D / 48)) (fun i => v i (D / 48)) (fun i => ci i (D % 48)) (fun i => si i (D % 48)) P.bX P.tt
    push_cast
    linear_combination this
  exact ((h1.add pa).sub (pn.add pb) fun D hD => by
    have := key D
    have := hpos D hD
    linarith).congr fun D _ => key D

/- ### The sum over the waves of a group -/

def foldT (nc : ℕ) (L : List (List Tr)) : List Tr := @List.rec (List Tr) (fun _ => List Tr) (copies (Tr.mk 0 0 0) nc) (fun u _ ih => zipL addT u ih) L

theorem foldT_spec (nc : ℕ) (L : List (List Tr)) (h : ∀ i < L.length, (L.getD i []).length = nc) :
    (foldT nc L).length = nc ∧ ∀ z < nc,
      ((((foldT nc L).getD z ⟨0, 0, 0⟩).re : ℕ) : ℤ) = ∑ i ∈ Finset.range L.length, ((((L.getD i []).getD z ⟨0, 0, 0⟩).re : ℕ) : ℤ) ∧
      ((((foldT nc L).getD z ⟨0, 0, 0⟩).ng : ℕ) : ℤ) = ∑ i ∈ Finset.range L.length, ((((L.getD i []).getD z ⟨0, 0, 0⟩).ng : ℕ) : ℤ) ∧
      ((((foldT nc L).getD z ⟨0, 0, 0⟩).im : ℕ) : ℤ) = ∑ i ∈ Finset.range L.length, ((((L.getD i []).getD z ⟨0, 0, 0⟩).im : ℕ) : ℤ) := by
  induction L with
  | nil =>
    have e : foldT nc [] = List.replicate nc (Tr.mk 0 0 0) := copies_eq _ _
    rw [e]
    refine ⟨by simp, fun z hz => ?_⟩
    have : (List.replicate nc (Tr.mk 0 0 0)).getD z ⟨0, 0, 0⟩ = ⟨0, 0, 0⟩ := by simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, hz]
    rw [this]
    simp
  | cons a L ih =>
    obtain ⟨i1, i2⟩ := ih fun i hi => by simpa using h (i + 1) (by simpa using hi)
    have ha : a.length = nc := by simpa using h 0 (by simp)
    have e : foldT nc (a :: L) = List.zipWith addT a (foldT nc L) := zipL_eq _ _ _
    rw [e]
    refine ⟨by simp [ha, i1], fun z hz => ?_⟩
    rw [getD_zipWith' addT a (foldT nc L) z ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ (by omega) (by omega)]
    obtain ⟨j1, j2, j3⟩ := i2 z hz
    simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_succ, List.getD_cons_zero, ← j1, ← j2, ← j3]
    refine ⟨?_, ?_, ?_⟩ <;> (simp only [addT, k_add]; push_cast; ring)

/- ### `groupY` -/

def chY (P : Par) (tr : Trig) (g : List Wave) (t : Tr) : Pr :=
  ⟨t.re + P.con.rc * ((P.con.kY + 2 * (P.con.bX * P.con.tt) * sumL (mapL (fun _ : Wave => 1) g)) * P.con.r48) -
      (t.ng * P.con.t48 + P.con.rc * (P.con.bX * sumL (mapL (fun w : Wave => nthL 0 tr.c w.q + rowS tr w) g))),
   t.im + P.con.rc * ((P.con.kY + 2 * (P.con.bX * P.con.tt) * sumL (mapL (fun _ : Wave => 1) g)) * P.con.r48) -
      (t.ng * P.con.t48 + P.con.rc * (P.con.bX * sumL (mapL (fun w : Wave => nthL 0 tr.c w.q + rowS' tr w) g)))⟩

def chunksY (P : Par) (tr : Trig) (g : List Wave) (x : List (List Tr)) : List Pr := mapL (chY P tr g) (foldT P.con.nc (zipL (waveY P.con tr) g x))

theorem groupY_eq (P : Par) (tr : Trig) (g : List Wave) (x : List (List Tr)) : groupY P.con tr g x =
    ⟨catL P.con.w48 (appL (mapL Pr.re (chunksY P tr g x)) [nthL 0 (mapL Pr.re (chunksY P tr g x)) 0 &&& P.con.m3]),
     catL P.con.w48 (appL (mapL Pr.im (chunksY P tr g x)) [nthL 0 (mapL Pr.im (chunksY P tr g x)) 0 &&& P.con.m3])⟩ := rfl

/-- The chunks one after the other and the first three turns again. -/
theorem row_pack {P : Par} (hP : P.Good) (l : List ℕ) (hl : l.length = P.nc) (h : ℕ → ℕ → ℤ)
    (hz : ∀ z < P.nc, IsPack P.F (48 * P.c) (l.getD z 0) (fun D => h (D % 48) (P.c * z + D / 48)))
    (h0 : ∀ y < 48, ∀ j < P.n, 0 ≤ h y j ∧ h y j < 2 ^ P.F) :
    IsPack P.F (48 * (P.n + 3)) (catL P.con.w48 (l ++ [l.getD 0 0 &&& P.con.m3])) (fun D => h (D % 48) (D / 48 % P.n)) := by
  have hc := hP.c_lo
  have hnc := hP.nc_pos
  have hn : P.n = P.c * P.nc := rfl
  have hcn : P.c ≤ P.n := Nat.le_mul_of_pos_right _ hnc
  have e1 : P.con.w48 = P.F * (48 * P.c) := by rw [P.con_w48]; ring
  have a := catL_pack (w := P.F) (c := 48 * P.c) (f := fun D => h (D % 48) (D / 48)) l fun z hz' => by
    refine (hz z (by omega)).congr fun D _ => ?_
    have e2 : (48 * P.c * z + D) % 48 = D % 48 := by rw [mul_assoc, Nat.mul_add_mod]
    have e3 : (48 * P.c * z + D) / 48 = P.c * z + D / 48 := by rw [mul_assoc, Nat.mul_add_div (by norm_num)]
    simp only [e2, e3]
  have hz0 := hz 0 hnc
  have dl : ∀ D < 48 * P.c, D / 48 < P.n := fun D hD => by omega
  have b := hz0.take (m := 144) (fun D hD => by simpa using (h0 (D % 48) (Nat.mod_lt _ (by norm_num)) (D / 48) (dl D hD)).1)
    (fun D hD => by simpa using (h0 (D % 48) (Nat.mod_lt _ (by norm_num)) (D / 48) (dl D hD)).2) (by omega)
  have e4 : 48 * P.c * l.length + 144 = 48 * (P.n + 3) := by rw [hl, hn]; ring
  have e5 : 48 * P.c * l.length = 48 * P.n := by rw [hl, hn]; ring
  have cc := (a.append b)
  rw [e4] at cc
  rw [catL_append, e1, P.con_m3, catL_cons, catL_nil, zero_mul, add_zero, mul_assoc P.F]
  refine cc.congr fun D hD => ?_
  by_cases hD' : D < 48 * P.c * l.length
  · rw [if_pos hD', Nat.mod_eq_of_lt (show D / 48 < P.n by omega)]
  · rw [if_neg hD', e5, mul_zero, zero_add]
    rw [e5] at hD'
    have e6 : D / 48 = P.n + (D - 48 * P.n) / 48 := by omega
    have e7 : (D - 48 * P.n) % 48 = D % 48 := by omega
    rw [e7, e6, Nat.add_mod_left, Nat.mod_eq_of_lt (show (D - 48 * P.n) / 48 < P.n by omega)]

section

variable {P : Par} {groups : List (List Wave)} {tr : Trig} {ct sn : ℕ → ℤ} {c : List (List (List Tr))} {X : ℕ → ℕ → ℕ → ℤ × ℤ}

theorem rowS_pack (hT : TrigHolds P tr ct sn) (w : Wave) (hq : w.q < 5) : IsPack P.F 48 (rowS tr w) (fun y => P.tt + -(w.sg * sn (w.q * y))) := by
  obtain ⟨-, h1, h2⟩ := hT w.q hq
  unfold rowS
  rw [nthL_eq]
  obtain ⟨q, up⟩ := w
  cases up
  · exact h1.congr fun y _ => by simp [Wave.sg]; ring
  · exact h2.congr fun y _ => by simp [Wave.sg]; ring

theorem rowS'_pack (hT : TrigHolds P tr ct sn) (w : Wave) (hq : w.q < 5) : IsPack P.F 48 (rowS' tr w) (fun y => P.tt + w.sg * sn (w.q * y)) := by
  obtain ⟨-, h1, h2⟩ := hT w.q hq
  unfold rowS'
  rw [nthL_eq]
  obtain ⟨q, up⟩ := w
  cases up
  · exact h2.congr fun y _ => by simp [Wave.sg]; ring
  · exact h1.congr fun y _ => by simp [Wave.sg]; ring

/-- The rows `Y_p` hold the digits `Yint + kY`. -/
theorem groupY_pack (hP : P.Good) (hT : TrigHolds P tr ct sn) (hX : XTabHolds P groups c X) (hq : ∀ g ∈ groups, ∀ w ∈ g, w.q < 5) (hg : groups.length = 5)
    {p : ℕ} (hp : p < 5) (hY : ∀ y < 48, ∀ j < P.n, |(Yint groups ct sn X p y j).1| < P.kY ∧ |(Yint groups ct sn X p y j).2| < P.kY) :
    IsPack P.F (48 * (P.n + 3)) (groupY P.con tr (groups.getD p []) (c.getD p [])).re (fun D => (Yint groups ct sn X p (D % 48) (D / 48 % P.n)).1 + P.kY) ∧
      IsPack P.F (48 * (P.n + 3)) (groupY P.con tr (groups.getD p []) (c.getD p [])).im (fun D => (Yint groups ct sn X p (D % 48) (D / 48 % P.n)).2 + P.kY) := by
  have hF := hP.F_pos
  obtain ⟨-, hX⟩ := hX
  obtain ⟨hxl, hX⟩ := hX p hp
  have hmem : groups.getD p [] ∈ groups := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hq := hq _ hmem
  unfold waveNum at hxl hX
  unfold Yint waveNum at hY ⊢
  set g := groups.getD p [] with hgdef
  set x := c.getD p [] with hxdef
  have hqi : ∀ i < g.length, (g.getD i ⟨0, true⟩).q < 5 := fun i hi => hq _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _)
  have eL : zipL (waveY P.con tr) g x = List.zipWith (waveY P.con tr) g x := zipL_eq _ _ _
  have lL : (List.zipWith (waveY P.con tr) g x).length = g.length := by simp [hxl]
  have gL : ∀ i < g.length, (List.zipWith (waveY P.con tr) g x).getD i [] = waveY P.con tr (g.getD i ⟨0, true⟩) (x.getD i []) := fun i hi =>
    getD_zipWith' _ _ _ _ _ _ _ hi (by omega)
  obtain ⟨f1, f2⟩ := foldT_spec P.nc (List.zipWith (waveY P.con tr) g x) fun i hi => by
    rw [lL] at hi
    rw [gL i hi, waveY, mapL_eq, List.length_map]
    exact (hX i hi).1
  rw [lL] at f2
  -- the numbers of the chunks
  have hch : (chunksY P tr g x).length = P.nc := by unfold chunksY; rw [mapL_eq, List.length_map, eL]; exact f1
  have hcz : ∀ z < P.nc, (chunksY P tr g x).getD z ⟨0, 0⟩ = chY P tr g ((foldT P.nc (List.zipWith (waveY P.con tr) g x)).getD z ⟨0, 0, 0⟩) := fun z hz => by
    unfold chunksY
    rw [mapL_eq, eL]
    exact getD_map' _ _ _ _ _ (by rw [P.con_nc, f1]; exact hz)
  have wv : ∀ i < g.length, ∀ z < P.nc, (waveY P.con tr (g.getD i ⟨0, true⟩) (x.getD i [])).getD z ⟨0, 0, 0⟩ =
      ⟨(cutX P.con ((x.getD i []).getD z ⟨0, 0, 0⟩)).re * tr.c.getD (g.getD i ⟨0, true⟩).q 0 + (cutX P.con ((x.getD i []).getD z ⟨0, 0, 0⟩)).im * rowS tr (g.getD i ⟨0, true⟩),
        (cutX P.con ((x.getD i []).getD z ⟨0, 0, 0⟩)).re + (cutX P.con ((x.getD i []).getD z ⟨0, 0, 0⟩)).im,
        (cutX P.con ((x.getD i []).getD z ⟨0, 0, 0⟩)).im * tr.c.getD (g.getD i ⟨0, true⟩).q 0 + (cutX P.con ((x.getD i []).getD z ⟨0, 0, 0⟩)).re * rowS' tr (g.getD i ⟨0, true⟩)⟩ :=
    fun i hi z hz => by
      unfold waveY
      rw [mapL_eq, getD_map' _ _ _ ⟨0, 0, 0⟩ _ (by rw [(hX i hi).1]; exact hz), nthL_eq]
      rfl
  have hone : sumL (mapL (fun _ : Wave => 1) g) = g.length := by rw [sumL_eq, mapL_eq]; simp
  have hS : ∀ r : Wave → ℕ, ∀ s : ℕ → ℕ → ℤ, (∀ i < g.length, IsPack P.F 48 (r (g.getD i ⟨0, true⟩)) (fun y => P.tt + s i y)) →
      IsPack P.F 48 (sumL (mapL (fun w : Wave => nthL 0 tr.c w.q + r w) g))
        (fun y => ∑ i ∈ Finset.range g.length, (ct ((g.getD i ⟨0, true⟩).q * y) + P.tt + (P.tt + s i y))) := fun r s hr => by
    refine sum_pack (x := fun i => nthL 0 tr.c (g.getD i ⟨0, true⟩).q + r (g.getD i ⟨0, true⟩)) ?_ fun i hi => ?_
    · rw [sumL_eq, mapL_eq, sum_cast, List.length_map]
      exact Finset.sum_congr rfl fun i hi => by rw [getD_map' _ _ _ ⟨0, true⟩ _ (Finset.mem_range.1 hi)]
    · simp only [nthL_eq]
      exact (hT _ (hqi i hi)).1.add (hr i hi)
  have dl : ∀ z < P.nc, ∀ D < 48 * P.c, P.c * z + D / 48 < P.n := fun z hz D hD => by
    have : P.c * z + P.c ≤ P.n := by
      calc P.c * z + P.c = P.c * (z + 1) := by ring
        _ ≤ P.c * P.nc := Nat.mul_le_mul_left _ hz
    omega
  have hfit : 2 * (P.kY : ℤ) < 2 ^ P.F := by
    have h1 := hP.y_fits
    have h2 : 2 * P.kY ≤ 2 ^ (P.sx + 8) * P.tt := by
      unfold Par.kY
      rw [pow_add, pow_add, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast lt_of_le_of_lt h2 h1
  rw [groupY_eq]
  simp only [appL_eq, mapL_eq, nthL_eq]
  constructor
  · refine row_pack hP _ (by rw [List.length_map, hch]) (fun y j => (∑ i ∈ Finset.range g.length, ((X p i j).1 * ct ((g.getD i ⟨0, true⟩).q * y) -
      (g.getD i ⟨0, true⟩).sg * (X p i j).2 * sn ((g.getD i ⟨0, true⟩).q * y))) + P.kY) (fun z hz => ?_) (fun y hy j hj => ?_)
    · rw [getD_map' _ _ _ ⟨0, 0⟩ _ (by rw [hch]; exact hz), hcz z hz]
      obtain ⟨g1, g2, -⟩ := f2 z hz
      have core := chunk_core hP g.length (fun i l => (X p i (P.c * z + l)).1) (fun i l => (X p i (P.c * z + l)).2) (fun i y => ct ((g.getD i ⟨0, true⟩).q * y))
        (fun i y => -((g.getD i ⟨0, true⟩).sg * sn ((g.getD i ⟨0, true⟩).q * y))) (sum_pack g1 fun i hi => by
          rw [gL i hi, wv i hi z hz]
          have x1 := (hX i hi).2 z hz
          exact (x1.1.nest (hT _ (hqi i hi)).1).add (x1.2.nest (rowS_pack hT _ (hqi i hi)))) (sum_pack g2 fun i hi => by
          rw [gL i hi, wv i hi z hz]
          have x1 := (hX i hi).2 z hz
          exact x1.1.add x1.2) (hS (rowS tr) _ fun i hi => rowS_pack hT _ (hqi i hi)) (fun D hD => by
          have := (abs_lt.1 (hY (D % 48) (Nat.mod_lt _ (by norm_num)) _ (dl z hz D hD)).1).1
          have e : ∀ i ∈ Finset.range g.length, (X p i (P.c * z + D / 48)).1 * ct ((g.getD i ⟨0, true⟩).q * (D % 48)) +
              (X p i (P.c * z + D / 48)).2 * -((g.getD i ⟨0, true⟩).sg * sn ((g.getD i ⟨0, true⟩).q * (D % 48))) =
              (X p i (P.c * z + D / 48)).1 * ct ((g.getD i ⟨0, true⟩).q * (D % 48)) -
              (g.getD i ⟨0, true⟩).sg * (X p i (P.c * z + D / 48)).2 * sn ((g.getD i ⟨0, true⟩).q * (D % 48)) := fun i _ => by ring
          rw [Finset.sum_congr rfl e]
          linarith)
      unfold chY
      rw [hone]
      exact core.congr fun D _ => by
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
    · have := abs_lt.1 (hY y hy j hj).1
      constructor <;> linarith [this.1, this.2]
  · refine row_pack hP _ (by rw [List.length_map, hch]) (fun y j => (∑ i ∈ Finset.range g.length, ((X p i j).2 * ct ((g.getD i ⟨0, true⟩).q * y) +
      (g.getD i ⟨0, true⟩).sg * (X p i j).1 * sn ((g.getD i ⟨0, true⟩).q * y))) + P.kY) (fun z hz => ?_) (fun y hy j hj => ?_)
    · rw [getD_map' _ _ _ ⟨0, 0⟩ _ (by rw [hch]; exact hz), hcz z hz]
      obtain ⟨-, g2, g3⟩ := f2 z hz
      have core := chunk_core hP g.length (fun i l => (X p i (P.c * z + l)).2) (fun i l => (X p i (P.c * z + l)).1) (fun i y => ct ((g.getD i ⟨0, true⟩).q * y))
        (fun i y => (g.getD i ⟨0, true⟩).sg * sn ((g.getD i ⟨0, true⟩).q * y)) (sum_pack g3 fun i hi => by
          rw [gL i hi, wv i hi z hz]
          have x1 := (hX i hi).2 z hz
          exact (x1.2.nest (hT _ (hqi i hi)).1).add (x1.1.nest (rowS'_pack hT _ (hqi i hi)))) (sum_pack g2 fun i hi => by
          rw [gL i hi, wv i hi z hz]
          have x1 := (hX i hi).2 z hz
          exact (x1.1.add x1.2).congr fun l _ => by ring) (hS (rowS' tr) _ fun i hi => rowS'_pack hT _ (hqi i hi)) (fun D hD => by
          have := (abs_lt.1 (hY (D % 48) (Nat.mod_lt _ (by norm_num)) _ (dl z hz D hD)).2).1
          have e : ∀ i ∈ Finset.range g.length, (X p i (P.c * z + D / 48)).2 * ct ((g.getD i ⟨0, true⟩).q * (D % 48)) +
              (X p i (P.c * z + D / 48)).1 * ((g.getD i ⟨0, true⟩).sg * sn ((g.getD i ⟨0, true⟩).q * (D % 48))) =
              (X p i (P.c * z + D / 48)).2 * ct ((g.getD i ⟨0, true⟩).q * (D % 48)) +
              (g.getD i ⟨0, true⟩).sg * (X p i (P.c * z + D / 48)).1 * sn ((g.getD i ⟨0, true⟩).q * (D % 48)) := fun i _ => by ring
          rw [Finset.sum_congr rfl e]
          linarith)
      unfold chY
      rw [hone]
      exact core.congr fun D _ => by
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
    · have := abs_lt.1 (hY y hy j hj).2
      constructor <;> linarith [this.1, this.2]

end

end E99Hoop.PairCert
