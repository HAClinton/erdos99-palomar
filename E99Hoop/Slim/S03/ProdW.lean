module

public import E99Hoop.Slim.S03.SpecW

@[expose] public section

/-!
# `X` of a shape in the wide kernel function

`xWStmt`: from the slots, the turn, the product through the bits, `G` of a corner and the dense table of `E` (hypotheses, proved in other files) to `XWStmt`:
the double pack `xW` holds the digits `Xint + 6·2^sx`.

The steps: `prodW_pack` (the products of one corner in the frame of its table of `E`, digit by digit, in the two halves of the double pack), `cornerP_pack`
(turned back by the corner's own turn: the term of `Xint` for the corner, plus `2^(sm+se+2)`), then the sum of the three corners, the rounding and the cut.
-/

set_option autoImplicit false

namespace E99Hoop.Slim.S03

open E99Hoop.PairCert

noncomputable section

namespace ProdW

/- ### The fields of `conW` that this file reads -/

theorem cw_hk (P : Par) (kw : ℕ) : (conW P kw).hk = P.F * (kw * P.n) := by
  have e : (conW P kw).hk = P.F * P.n * kw := rfl
  rw [e]; ring
theorem cw_lowK (P : Par) (kw : ℕ) : (conW P kw).lowK = 2 ^ (P.F * (kw * P.n)) - 1 := by
  have e : (conW P kw).lowK = 1 <<< (conW P kw).hk - 1 := rfl
  rw [e, cw_hk, Nat.shiftLeft_eq, Nat.one_mul]
theorem cw_cg (P : Par) (kw : ℕ) : (conW P kw).cg = 6 * 2 ^ P.sm * rep P.F (kw * P.n) := by
  have e : (conW P kw).cg = 6 * 2 ^ P.sm * repS P.F (kw * P.n) := rfl
  rw [e, repS_eq]
theorem cw_g3 (P : Par) (kw : ℕ) : (conW P kw).g3 = 3 * 2 ^ P.sm := rfl
theorem cw_se1 (P : Par) (kw : ℕ) : (conW P kw).se1 = P.se + 1 := rfl
theorem cw_nb (P : Par) (kw : ℕ) : (conW P kw).nb = P.se + 2 := rfl
theorem cw_kP (P : Par) (kw : ℕ) : (conW P kw).kP = 2 ^ (P.sm + P.se + 4) * rep P.F (2 * kw * P.n) := by
  have e : (conW P kw).kP = 2 ^ (P.sm + P.se + 4) * repS P.F (2 * kw * P.n) := rfl
  rw [e, repS_eq]
theorem cw_sX (P : Par) (kw : ℕ) : (conW P kw).sX = P.sX := rfl
theorem cw_rnd (P : Par) (kw : ℕ) : (conW P kw).rnd = 2 ^ (P.sX - 1) * rep P.F (2 * kw * P.n) := by
  have e : (conW P kw).rnd = 2 ^ (P.sX - 1) * repS P.F (2 * kw * P.n) := rfl
  rw [e, repS_eq]
theorem cw_mX (P : Par) (kw : ℕ) : (conW P kw).mX = (2 ^ (P.sx + 4) - 1) * rep P.F (2 * kw * P.n) := by
  have e : (conW P kw).mX = (2 ^ (P.sx + 4) - 1) * repS P.F (2 * kw * P.n) := rfl
  rw [e, repS_eq]

/- ### The functions, unfolded -/

theorem prodW_eq (W : ConW) (g : ℕ) (E : EW) : prodW W g E =
    mulW g (W.cg - g >>> W.hk + (g &&& W.lowK) <<< W.hk) E.ms + W.kP - ((g + (W.cg - g >>> W.hk + (g &&& W.lowK) <<< W.hk)) <<< W.se1 + E.ec) := rfl
theorem ewOf_ms (W : ConW) (d : Pr) : (ewOf W d).ms = mapL (fun b : ℕ => Pr.mk (maskOf W (dbl W d.re) b) (maskOf W (dbl W d.im) b)) (downL W.nb) := rfl
theorem ewOf_ec (W : ConW) (d : Pr) : (ewOf W d).ec = W.g3 * (dbl W d.re + dbl W d.im) := rfl
theorem dbl_eq (W : ConW) (x : ℕ) : dbl W x = x + x <<< W.hk := rfl
theorem xW_three (W : ConW) (K : Con) (TV : List Var) (Es : List EW) (c0 c1 c2 : CornerA) :
    xW W K TV Es [c0, c1, c2] = ((cornerP W K TV Es c0 + cornerP W K TV Es c1 + cornerP W K TV Es c2 + W.rnd) >>> W.sX) &&& W.mX := rfl

/-- The three corners: those of `cornersA` are those of `corners`. -/
theorem cornersA_eq (P : Par) (a : ℕ) (s : Shape) : ∃ (c0 c1 c2 : CornerA) (C0 C1 C2 : Corner), cornersA a s = [c0, c1, c2] ∧ corners P.con a s = [C0, C1, C2] ∧
    c0.pos < 12582912 ∧ c1.pos < 12582912 ∧ c2.pos < 12582912 ∧ c0.e = 0 ∧ c1.e = s.e2 ∧ c2.e = s.e3 ∧
    C0 = cornerOf P.con c0.pos c0.Al c0.Bl c0.Ac c0.Bc c0.e ∧ C1 = cornerOf P.con c1.pos c1.Al c1.Bl c1.Ac c1.Bc c1.e ∧
    C2 = cornerOf P.con c2.pos c2.Al c2.Bl c2.Ac c2.Bc c2.e := by
  refine ⟨_, _, _, _, _, _, rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · show (0 : ℕ) < 12582912
    norm_num
  · exact Nat.mod_lt _ (by norm_num)
  · exact Nat.mod_lt _ (by norm_num)

theorem getD_map' {α β : Type} (f : α → β) (l : List α) (k : ℕ) (d : α) (d' : β) (h : k < l.length) : (l.map f).getD k d' = f (l.getD k d) := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact h), List.getD_eq_getElem _ _ h, List.getElem_map]

/- ### Digits of single and double packs -/

/-- The digits of a single pack (`kw` slots of `n` digits) from a function of the wave and the turn. -/
def sd (groups : List (List PairCert.Wave)) (n : ℕ) (v : ℕ → ℕ → ℕ → ℤ) (k : ℕ) : ℤ := v (waveAt2 groups (k / n)).1 (waveAt2 groups (k / n)).2 (k % n)

/-- Two rows one after the other. -/
def dd (M : ℕ) (a b : ℕ → ℤ) (D : ℕ) : ℤ := if D < M then a D else b (D - M)

theorem dd_lo {M : ℕ} {a b : ℕ → ℤ} {D : ℕ} (h : D < M) : dd M a b D = a D := by
  unfold dd
  rw [if_pos h]
theorem dd_hi {M : ℕ} {a b : ℕ → ℤ} (k : ℕ) : dd M a b (M + k) = b k := by
  unfold dd
  rw [if_neg (by omega), Nat.add_sub_cancel_left]
theorem dd_split {M D : ℕ} (hD : D < M + M) : D < M ∨ ∃ k < M, D = M + k := by
  rcases Nat.lt_or_ge D M with h | h
  · exact Or.inl h
  · exact Or.inr ⟨D - M, by omega, by omega⟩

theorem pack_two {F kw n x : ℕ} {f : ℕ → ℤ} : IsPack F (2 * kw * n) x f ↔ IsPack F (kw * n + kw * n) x f := by
  rw [show 2 * kw * n = kw * n + kw * n by ring]

/-- A double pack in the form of its two halves. -/
theorem wd_dd (groups : List (List PairCert.Wave)) {n : ℕ} (hn : 0 < n) (v : Bool → ℕ → ℕ → ℕ → ℤ) {D : ℕ} (hD : D < 2 * kwOf groups * n) :
    wd groups n v D = dd (kwOf groups * n) (sd groups n (v false)) (sd groups n (v true)) D := by
  have hN : 2 * kwOf groups * n = kwOf groups * n + kwOf groups * n := by ring
  unfold wd dd sd
  by_cases hlt : D < kwOf groups * n
  · have h1 : D / n < kwOf groups := (Nat.div_lt_iff_lt_mul hn).2 hlt
    have h2 : ¬ kwOf groups ≤ D / n := by omega
    rw [if_pos hlt, Nat.mod_eq_of_lt h1, decide_eq_false h2]
  · have h1 : kwOf groups ≤ D / n := (Nat.le_div_iff_mul_le hn).2 (by omega)
    have h2 : D = n * kwOf groups + (D - kwOf groups * n) := by rw [Nat.mul_comm n]; omega
    have h3 : (D - kwOf groups * n) / n < kwOf groups := (Nat.div_lt_iff_lt_mul hn).2 (by omega)
    have h4 : D / n = kwOf groups + (D - kwOf groups * n) / n := by
      conv_lhs => rw [h2]
      rw [Nat.mul_add_div hn]
    have h5 : D % n = (D - kwOf groups * n) % n := by
      conv_lhs => rw [h2]
      rw [Nat.mul_add_mod]
    rw [if_neg hlt, decide_eq_true h1, h4, Nat.add_mod_left, Nat.mod_eq_of_lt h3, h5]

/-- A digit of a double pack at another turn of the same slot. -/
theorem wd_rot (groups : List (List PairCert.Wave)) {n : ℕ} (hn : 0 < n) (v : Bool → ℕ → ℕ → ℕ → ℤ) (D j : ℕ) (hj : j < n) :
    wd groups n v (D / n * n + j) = v (decide (kwOf groups ≤ D / n)) (waveAt2 groups (D / n % kwOf groups)).1 (waveAt2 groups (D / n % kwOf groups)).2 j := by
  have e1 : (D / n * n + j) / n = D / n := by rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, Nat.add_zero]
  have e2 : (D / n * n + j) % n = j := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  unfold wd
  rw [e1, e2]

/-- The wave of a digit of a single pack. -/
theorem sl_idx (h0 : SlotStmt) {groups : List (List PairCert.Wave)} (hg : groups.length = 5) {n k : ℕ} (hn : 0 < n) (hk : k < kwOf groups * n) :
    (waveAt2 groups (k / n)).1 < 5 ∧ (waveAt2 groups (k / n)).2 < waveNum groups (waveAt2 groups (k / n)).1 := by
  obtain ⟨a, b, -⟩ := (h0 groups).2.1 (k / n) ((Nat.div_lt_iff_lt_mul hn).2 hk)
  rw [hg] at a
  exact ⟨a, b⟩

/-- The wave of a digit of a double pack. -/
theorem wd_idx (h0 : SlotStmt) {groups : List (List PairCert.Wave)} (hg : groups.length = 5) {n D : ℕ} (hD : D < 2 * kwOf groups * n) :
    (waveAt2 groups (D / n % kwOf groups)).1 < 5 ∧ (waveAt2 groups (D / n % kwOf groups)).2 < waveNum groups (waveAt2 groups (D / n % kwOf groups)).1 := by
  have hk : 0 < kwOf groups := by
    rcases Nat.eq_zero_or_pos (kwOf groups) with e | e
    · rw [e] at hD
      simp at hD
    · exact e
  obtain ⟨a, b, -⟩ := (h0 groups).2.1 (D / n % kwOf groups) (Nat.mod_lt _ hk)
  rw [hg] at a
  exact ⟨a, b⟩

/-- Turned by `rot` and back. -/
theorem rot_back {j rot n : ℕ} (hj : j < n) (hr : rot ≤ n) : ((j + rot) % n + n - rot) % n = j := by
  rcases Nat.lt_or_ge (j + rot) n with h | h
  · rw [Nat.mod_eq_of_lt h, show j + rot + n - rot = j + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · have e : (j + rot) % n = j + rot - n := by rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [e, show j + rot - n + n - rot = j by omega, Nat.mod_eq_of_lt hj]

/- ### Arithmetic of one digit -/

theorem prod_arith {X Y gr gi er ei : ℤ} (hY : 0 < Y) (hG : |gr| + |gi| ≤ 3 * X) (hr : 16 * |er| ≤ 17 * Y) (hi : 16 * |ei| ≤ 17 * Y) :
    (0 ≤ gr + 3 * X ∧ gr + 3 * X ≤ 6 * X) ∧ (0 ≤ gi + 3 * X ∧ gi + 3 * X ≤ 6 * X) ∧ (0 ≤ er + 2 * Y ∧ er + 2 * Y < 4 * Y) ∧ (0 ≤ ei + 2 * Y ∧ ei + 2 * Y < 4 * Y) ∧
      16 * |gr * er - gi * ei| ≤ 51 * (X * Y) ∧ 16 * |gr * ei + gi * er| ≤ 51 * (X * Y) := by
  have a1 := le_abs_self gr
  have a2 := neg_abs_le gr
  have a3 := le_abs_self gi
  have a4 := neg_abs_le gi
  have a5 := abs_nonneg gr
  have a6 := abs_nonneg gi
  have b1 := le_abs_self er
  have b2 := neg_abs_le er
  have b3 := le_abs_self ei
  have b4 := neg_abs_le ei
  have r := prod_abs (g1 := gr) (g2 := gi) hr hi
  have m := mul_le_mul_of_nonneg_right hG (show (0 : ℤ) ≤ 17 * Y by linarith)
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith [r.1], by linarith [r.2]⟩

theorem mul_arith {X Y Fp u u' v v' : ℤ} (hX : 0 < X) (hY : 0 < Y) (hF : 64 * (X * Y) ≤ Fp) (hu : 0 ≤ u ∧ u ≤ 6 * X) (hu' : 0 ≤ u' ∧ u' ≤ 6 * X) (hv : 0 ≤ v ∧ v < 4 * Y)
    (hv' : 0 ≤ v' ∧ v' < 4 * Y) : 0 ≤ u ∧ u < Fp ∧ 0 ≤ u' ∧ u' < Fp ∧ 0 ≤ v ∧ v < 4 * Y ∧ 0 ≤ v' ∧ v' < 4 * Y ∧ u * v + u' * v' < Fp := by
  have hY1 : 1 ≤ Y := by omega
  have hXY : 0 < X * Y := mul_pos hX hY
  have hXle : X ≤ X * Y := le_mul_of_one_le_right hX.le hY1
  have p1 : u * v ≤ 6 * X * (4 * Y) := mul_le_mul hu.2 hv.2.le hv.1 (by linarith)
  have p2 : u' * v' ≤ 6 * X * (4 * Y) := mul_le_mul hu'.2 hv'.2.le hv'.1 (by linarith)
  refine ⟨hu.1, by linarith [hu.2], hu'.1, by linarith [hu'.2], hv.1, hv.2, hv'.1, hv'.2, by linarith⟩

theorem part_bd (im : Bool) (z : ℤ × ℤ) (B : ℤ) (h1 : 16 * |z.1| ≤ B) (h2 : 16 * |z.2| ≤ B) : -B ≤ 16 * part im z ∧ 16 * part im z ≤ B := by
  cases im
  · show -B ≤ 16 * z.1 ∧ 16 * z.1 ≤ B
    constructor <;> linarith [le_abs_self z.1, neg_abs_le z.1]
  · show -B ≤ 16 * z.2 ∧ 16 * z.2 ≤ B
    constructor <;> linarith [le_abs_self z.2, neg_abs_le z.2]

/- ### The products of one corner, in the frame of its table of `E` -/

/-- **`prodW`:** `g` holds `G + 3·2^sm` (real parts below, imaginary parts above), the two single packs of `d` hold `E + 2^(se+1)`; the result holds
`Re (G E) + 2^(sm+se+2)` below and `Im (G E) + 2^(sm+se+2)` above, and these digits are below `2^F`. -/
theorem prodW_pack (h3 : MulWStmt) {P : Par} (h : P.Good) (kw : ℕ) {g : ℕ} {d : Pr} {Gr Gi Er Ei : ℕ → ℤ}
    (hg : IsPack P.F (2 * kw * P.n) g (dd (kw * P.n) (fun k => Gr k + 3 * 2 ^ P.sm) (fun k => Gi k + 3 * 2 ^ P.sm)))
    (hGb : ∀ k < kw * P.n, |Gr k| + |Gi k| ≤ 3 * 2 ^ P.sm)
    (her : IsPack P.F (kw * P.n) d.re (fun k => Er k + 2 ^ (P.se + 1)))
    (hei : IsPack P.F (kw * P.n) d.im (fun k => Ei k + 2 ^ (P.se + 1)))
    (hEb : ∀ k < kw * P.n, 16 * |Er k| ≤ 17 * 2 ^ P.se ∧ 16 * |Ei k| ≤ 17 * 2 ^ P.se) :
    IsPack P.F (2 * kw * P.n) (prodW (conW P kw) g (ewOf (conW P kw) d))
        (dd (kw * P.n) (fun k => Gr k * Er k - Gi k * Ei k + 2 ^ (P.sm + P.se + 2)) (fun k => Gr k * Ei k + Gi k * Er k + 2 ^ (P.sm + P.se + 2))) ∧
      ∀ D < 2 * kw * P.n,
        0 ≤ dd (kw * P.n) (fun k => Gr k * Er k - Gi k * Ei k + 2 ^ (P.sm + P.se + 2)) (fun k => Gr k * Ei k + Gi k * Er k + 2 ^ (P.sm + P.se + 2)) D ∧
        dd (kw * P.n) (fun k => Gr k * Er k - Gi k * Ei k + 2 ^ (P.sm + P.se + 2)) (fun k => Gr k * Ei k + Gi k * Er k + 2 ^ (P.sm + P.se + 2)) D < 2 ^ P.F := by
  have hF := h.F_pos
  have hN : 2 * kw * P.n = kw * P.n + kw * P.n := by ring
  have hX : (0 : ℤ) < 2 ^ P.sm := by positivity
  have hY : (0 : ℤ) < 2 ^ P.se := by positivity
  have hXY : (0 : ℤ) < 2 ^ P.sm * 2 ^ P.se := mul_pos hX hY
  have hY1 : (1 : ℤ) ≤ 2 ^ P.se := by omega
  have hXle : (2 : ℤ) ^ P.sm ≤ 2 ^ P.sm * 2 ^ P.se := le_mul_of_one_le_right hX.le hY1
  have eY : (2 : ℤ) ^ (P.se + 1) = 2 * 2 ^ P.se := by rw [pow_succ]; ring
  have eY2 : (2 : ℤ) ^ (P.se + 2) = 4 * 2 ^ P.se := by rw [pow_add]; ring
  have e4 : (2 : ℤ) ^ (P.sm + P.se + 2) = 4 * (2 ^ P.sm * 2 ^ P.se) := by rw [pow_add, pow_add]; ring
  have e16 : (2 : ℤ) ^ (P.sm + P.se + 4) = 16 * (2 ^ P.sm * 2 ^ P.se) := by rw [pow_add, pow_add]; ring
  have e64 : (64 : ℤ) * (2 ^ P.sm * 2 ^ P.se) ≤ 2 ^ P.F := by
    have e : (2 : ℤ) ^ (P.sm + P.se + 6) = 64 * (2 ^ P.sm * 2 ^ P.se) := by rw [pow_add, pow_add]; ring
    rw [← e]
    exact pow_le_pow_right₀ (by norm_num) h.smse
  have bnd := fun (k : ℕ) (hk : k < kw * P.n) => prod_arith hY (hGb k hk) (hEb k hk).1 (hEb k hk).2
  -- the sizes of the result
  have bb : ∀ D < 2 * kw * P.n,
      0 ≤ dd (kw * P.n) (fun k => Gr k * Er k - Gi k * Ei k + 2 ^ (P.sm + P.se + 2)) (fun k => Gr k * Ei k + Gi k * Er k + 2 ^ (P.sm + P.se + 2)) D ∧
      dd (kw * P.n) (fun k => Gr k * Er k - Gi k * Ei k + 2 ^ (P.sm + P.se + 2)) (fun k => Gr k * Ei k + Gi k * Er k + 2 ^ (P.sm + P.se + 2)) D < 2 ^ P.F := by
    intro D hD
    rw [hN] at hD
    rcases dd_split hD with hlt | ⟨k, hk, rfl⟩
    · obtain ⟨-, -, -, -, z1, -⟩ := bnd D hlt
      have a1 := le_abs_self (Gr D * Er D - Gi D * Ei D)
      have a2 := neg_abs_le (Gr D * Er D - Gi D * Ei D)
      simp only [dd_lo hlt]
      rw [e4]
      constructor <;> linarith
    · obtain ⟨-, -, -, -, -, z2⟩ := bnd k hk
      have a1 := le_abs_self (Gr k * Ei k + Gi k * Er k)
      have a2 := neg_abs_le (Gr k * Ei k + Gi k * Er k)
      simp only [dd_hi]
      rw [e4]
      constructor <;> linarith
  refine ⟨?_, bb⟩
  replace her := her.congr (g := fun k => Er k + 2 * 2 ^ P.se) fun k _ => by rw [eY]
  replace hei := hei.congr (g := fun k => Ei k + 2 * 2 ^ P.se) fun k _ => by rw [eY]
  -- the two halves of `g`
  have gb : ∀ D < kw * P.n + kw * P.n, 0 ≤ dd (kw * P.n) (fun k => Gr k + 3 * 2 ^ P.sm) (fun k => Gi k + 3 * 2 ^ P.sm) D ∧
      dd (kw * P.n) (fun k => Gr k + 3 * 2 ^ P.sm) (fun k => Gi k + 3 * 2 ^ P.sm) D < 2 ^ P.F := by
    intro D hD
    rcases dd_split hD with hlt | ⟨k, hk, rfl⟩
    · obtain ⟨b1, -, -, -, -, -⟩ := bnd D hlt
      simp only [dd_lo hlt]
      constructor <;> linarith [b1.1, b1.2]
    · obtain ⟨-, b2, -, -, -, -⟩ := bnd k hk
      simp only [dd_hi]
      constructor <;> linarith [b2.1, b2.2]
  obtain ⟨A, B, eg, hA, pA, pB⟩ := (pack_two.1 hg).split_at (fun D hD => (gb D hD).1) (fun D hD => (gb D hD).2) (s := kw * P.n) (Nat.le_add_right _ _)
  have pA' : IsPack P.F (kw * P.n) A (fun k => Gr k + 3 * 2 ^ P.sm) := pA.congr fun k hk => dd_lo hk
  have pB' : IsPack P.F (kw * P.n) B (fun k => Gi k + 3 * 2 ^ P.sm) := by
    rw [Nat.add_sub_cancel] at pB
    exact pB.congr fun k _ => dd_hi k
  have egi : g >>> (P.F * (kw * P.n)) = B := by
    rw [Nat.shiftRight_eq_div_pow, eg, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hA, Nat.zero_add]
  have egr : g &&& (2 ^ (P.F * (kw * P.n)) - 1) = A := by
    rw [Nat.and_two_pow_sub_one_eq_mod, eg, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hA]
  -- `g'`: `6·2^sm - (G_im + 3·2^sm)` below, `G_re + 3·2^sm` above
  have c6 : ((6 * 2 ^ P.sm : ℕ) : ℤ) = 6 * 2 ^ P.sm := by norm_num
  have pcg : IsPack P.F (kw * P.n) (6 * 2 ^ P.sm * rep P.F (kw * P.n)) (fun _ => 6 * 2 ^ P.sm) := (const_pack hF (kw * P.n) (6 * 2 ^ P.sm)).congr fun _ _ => c6
  have pcB : IsPack P.F (kw * P.n) (6 * 2 ^ P.sm * rep P.F (kw * P.n) - B) (fun k => 6 * 2 ^ P.sm - (Gi k + 3 * 2 ^ P.sm)) :=
    pcg.sub pB' fun k hk => (bnd k hk).2.1.2
  have pg2 : IsPack P.F (2 * kw * P.n) (6 * 2 ^ P.sm * rep P.F (kw * P.n) - B + A * 2 ^ (P.F * (kw * P.n)))
      (dd (kw * P.n) (fun k => 6 * 2 ^ P.sm - (Gi k + 3 * 2 ^ P.sm)) (fun k => Gr k + 3 * 2 ^ P.sm)) := pack_two.2 (pcB.append pA')
  -- the table of `E` in both halves
  have per : IsPack P.F (2 * kw * P.n) (d.re + d.re * 2 ^ (P.F * (kw * P.n))) (dd (kw * P.n) (fun k => Er k + 2 * 2 ^ P.se) (fun k => Er k + 2 * 2 ^ P.se)) :=
    pack_two.2 (her.append her)
  have pei : IsPack P.F (2 * kw * P.n) (d.im + d.im * 2 ^ (P.F * (kw * P.n))) (dd (kw * P.n) (fun k => Ei k + 2 * 2 ^ P.se) (fun k => Ei k + 2 * 2 ^ P.se)) :=
    pack_two.2 (hei.append hei)
  -- the product through the bits
  have hm := h3 P kw (P.se + 2) g (6 * 2 ^ P.sm * rep P.F (kw * P.n) - B + A * 2 ^ (P.F * (kw * P.n))) (d.re + d.re * 2 ^ (P.F * (kw * P.n)))
    (d.im + d.im * 2 ^ (P.F * (kw * P.n))) _ _ _ _ h (by have := h.smse; omega) hg pg2 per pei (by
      intro D hD
      rw [hN] at hD
      rcases dd_split hD with hlt | ⟨k, hk, rfl⟩
      · obtain ⟨b1, b2, b3, b4, -, -⟩ := bnd D hlt
        have bu : 0 ≤ 6 * 2 ^ P.sm - (Gi D + 3 * 2 ^ P.sm) ∧ 6 * 2 ^ P.sm - (Gi D + 3 * 2 ^ P.sm) ≤ 6 * 2 ^ P.sm := ⟨by linarith [b2.2], by linarith [b2.1]⟩
        obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := mul_arith hX hY e64 b1 bu b3 b4
        simp only [dd_lo hlt]
        rw [eY2]
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · obtain ⟨b1, b2, b3, b4, -, -⟩ := bnd k hk
        obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := mul_arith hX hY e64 b2 b1 b3 b4
        simp only [dd_hi]
        rw [eY2]
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  -- the constants
  have c16 : ((2 ^ (P.sm + P.se + 4) : ℕ) : ℤ) = 16 * (2 ^ P.sm * 2 ^ P.se) := by push_cast; exact e16
  have c2 : ((2 ^ (P.se + 1) : ℕ) : ℤ) = 2 * 2 ^ P.se := by push_cast; exact eY
  have c3 : ((3 * 2 ^ P.sm : ℕ) : ℤ) = 3 * 2 ^ P.sm := by norm_num
  have pkP : IsPack P.F (2 * kw * P.n) (2 ^ (P.sm + P.se + 4) * rep P.F (2 * kw * P.n)) (fun _ => 16 * (2 ^ P.sm * 2 ^ P.se)) :=
    (const_pack hF (2 * kw * P.n) (2 ^ (P.sm + P.se + 4))).congr fun _ _ => c16
  have psh := (hg.add pg2).smul (2 ^ (P.se + 1))
  rw [Nat.mul_comm (2 ^ (P.se + 1))] at psh
  have pec := (per.add pei).smul (3 * 2 ^ P.sm)
  have pfin := (hm.add pkP).sub (psh.add pec) (by
    intro D hD
    rw [hN] at hD
    rcases dd_split hD with hlt | ⟨k, hk, rfl⟩
    · obtain ⟨-, -, -, -, z1, -⟩ := bnd D hlt
      have a2 := neg_abs_le (Gr D * Er D - Gi D * Ei D)
      simp only [dd_lo hlt]
      rw [c2, c3]
      linarith
    · obtain ⟨-, -, -, -, -, z2⟩ := bnd k hk
      have a2 := neg_abs_le (Gr k * Ei k + Gi k * Er k)
      simp only [dd_hi]
      rw [c2, c3]
      linarith)
  -- the number of `prodW`
  have eg' : (conW P kw).cg - g >>> (conW P kw).hk + (g &&& (conW P kw).lowK) <<< (conW P kw).hk =
      6 * 2 ^ P.sm * rep P.F (kw * P.n) - B + A * 2 ^ (P.F * (kw * P.n)) := by
    rw [cw_cg, cw_lowK, cw_hk, egi, egr, Nat.shiftLeft_eq]
  have eer : dbl (conW P kw) d.re = d.re + d.re * 2 ^ (P.F * (kw * P.n)) := by rw [dbl_eq, cw_hk, Nat.shiftLeft_eq]
  have eei : dbl (conW P kw) d.im = d.im + d.im * 2 ^ (P.F * (kw * P.n)) := by rw [dbl_eq, cw_hk, Nat.shiftLeft_eq]
  rw [prodW_eq, ewOf_ms, ewOf_ec, eg', eer, eei, cw_kP, cw_se1, cw_g3, cw_nb, Nat.shiftLeft_eq]
  refine pfin.congr fun D hD => ?_
  rw [hN] at hD
  rcases dd_split hD with hlt | ⟨k, hk, rfl⟩
  · simp only [dd_lo hlt]
    rw [c2, c3, e4]
    ring
  · simp only [dd_hi]
    rw [c2, c3, e4]
    ring

/- ### One corner -/

/-- The products of a corner in the frame of its table of `E`: `G` at the turn `j - rot`, `E` at the turn `j`; bias `2^(sm+se+2)`. -/
def zr (P : Par) (td ed : Dig) (C : Corner) (e rot : ℕ) (im : Bool) (p i j : ℕ) : ℤ :=
  part im ((Gint P td C p i ((j + P.n - rot) % P.n)).1 * (ed e p i j).1 - (Gint P td C p i ((j + P.n - rot) % P.n)).2 * (ed e p i j).2,
    (Gint P td C p i ((j + P.n - rot) % P.n)).1 * (ed e p i j).2 + (Gint P td C p i ((j + P.n - rot) % P.n)).2 * (ed e p i j).1) + 2 ^ (P.sm + P.se + 2)

/-- The term of `Xint` for one corner: `G·E`, real and imaginary part. -/
def zc (P : Par) (td ed : Dig) (C : Corner) (p i j : ℕ) : ℤ × ℤ :=
  ((Gint P td C p i j).1 * (ed C.e p i ((j + C.rot) % P.n)).1 - (Gint P td C p i j).2 * (ed C.e p i ((j + C.rot) % P.n)).2,
    (Gint P td C p i j).1 * (ed C.e p i ((j + C.rot) % P.n)).2 + (Gint P td C p i j).2 * (ed C.e p i ((j + C.rot) % P.n)).1)

theorem zc_bd {P : Par} (h : P.Good) {groups : List (List PairCert.Wave)} (td ed : Dig) (hB : CircBd P groups td) {C : Corner} (hC : CornerFine P C)
    (hEb : EBd P groups (ed C.e)) {p i : ℕ} (hp : p < 5) (hi : i < waveNum groups p) (j : ℕ) :
    16 * |(zc P td ed C p i j).1| ≤ 51 * (2 ^ P.sm * 2 ^ P.se) ∧ 16 * |(zc P td ed C p i j).2| ≤ 51 * (2 ^ P.sm * 2 ^ P.se) := by
  have g := gint_one h hB hC hp hi j
  have e := hEb p hp i hi ((j + C.rot) % P.n) (Nat.mod_lt _ h.n_pos)
  have r := prod_abs (g1 := (Gint P td C p i j).1) (g2 := (Gint P td C p i j).2) e.1 e.2
  have hY : (0 : ℤ) ≤ 17 * 2 ^ P.se := by positivity
  have m := mul_le_mul_of_nonneg_right g hY
  constructor
  · show 16 * |(Gint P td C p i j).1 * (ed C.e p i ((j + C.rot) % P.n)).1 - (Gint P td C p i j).2 * (ed C.e p i ((j + C.rot) % P.n)).2| ≤ _
    linarith [r.1]
  · show 16 * |(Gint P td C p i j).1 * (ed C.e p i ((j + C.rot) % P.n)).2 + (Gint P td C p i j).2 * (ed C.e p i ((j + C.rot) % P.n)).1| ≤ _
    linarith [r.2]

/-- **One corner:** `cornerP` holds the term of `Xint` for the corner, bias `2^(sm+se+2)`. -/
theorem cornerP_pack (h0 : SlotStmt) (h2 : RotWStmt) (h3 : MulWStmt) (h4 : CornerWStmt) (h5 : DenseEStmt) {P : Par} {groups : List (List PairCert.Wave)} {T : Circ}
    {td : Dig} {Es : List (List (List (List Pr)))} {ed : Dig} (h : P.Good) (hg : groups.length = 5) (h9 : ∀ g ∈ groups, g.length ≤ 9) (hT : CircHolds P groups T td)
    (hB : CircBd P groups td) (c : CornerA) (C : Corner) (hCC : C = cornerOf P.con c.pos c.Al c.Bl c.Ac c.Bc c.e) (hpos : c.pos < 12582912) (hce : c.e < Es.length)
    (hE : ETabHolds P groups (Es.getD c.e []) (ed c.e)) (hEb : EBd P groups (ed c.e)) :
    IsPack P.F (2 * kwOf groups * P.n) (cornerP (conW P (kwOf groups)) P.con (tvOf P groups T) (ewsOf P groups Es) c)
      (wd groups P.n fun im p i j => part im (zc P td ed C p i j) + 2 ^ (P.sm + P.se + 2)) := by
  have hn := h.n_pos
  have hf := cornerOf_fine h c.pos c.Al c.Bl c.Ac c.Bc c.e hpos
  rw [← hCC] at hf
  obtain ⟨hC, hCe⟩ := hf
  have hrot : C.rot = c.pos / P.st := by rw [hCC]; rfl
  have hr : c.pos / P.st < P.n := by rw [← hrot]; exact hC.rot
  have g4 := h4 P groups T td c h hg h9 hT hB hpos
  rw [← hCC] at g4
  obtain ⟨e5r, e5i⟩ := h5 P groups (Es.getD c.e []) (ed c.e) h hg hE hEb
  -- `G` in the two halves
  have gG : IsPack P.F (2 * kwOf groups * P.n) (cornerW (conW P (kwOf groups)) P.con (tvOf P groups T) c)
      (dd (kwOf groups * P.n) (fun k => sd groups P.n (fun p i j => (Gint P td C p i ((j + P.n - c.pos / P.st) % P.n)).1) k + 3 * 2 ^ P.sm)
        (fun k => sd groups P.n (fun p i j => (Gint P td C p i ((j + P.n - c.pos / P.st) % P.n)).2) k + 3 * 2 ^ P.sm)) :=
    g4.congr fun D hD => by
      rw [wd_dd groups hn _ hD]
      rfl
  have hGb : ∀ k < kwOf groups * P.n, |sd groups P.n (fun p i j => (Gint P td C p i ((j + P.n - c.pos / P.st) % P.n)).1) k| +
      |sd groups P.n (fun p i j => (Gint P td C p i ((j + P.n - c.pos / P.st) % P.n)).2) k| ≤ 3 * 2 ^ P.sm := by
    intro k hk
    obtain ⟨hp, hi⟩ := sl_idx h0 hg hn hk
    unfold sd
    exact gint_one h hB hC hp hi _
  have hEb' : ∀ k < kwOf groups * P.n, 16 * |sd groups P.n (fun p i j => (ed c.e p i j).1) k| ≤ 17 * 2 ^ P.se ∧
      16 * |sd groups P.n (fun p i j => (ed c.e p i j).2) k| ≤ 17 * 2 ^ P.se := by
    intro k hk
    obtain ⟨hp, hi⟩ := sl_idx h0 hg hn hk
    unfold sd
    exact hEb _ hp _ hi (k % P.n) (Nat.mod_lt _ hn)
  obtain ⟨pp, pb⟩ := prodW_pack h3 h (kwOf groups) (d := denseE (conW P (kwOf groups)) P.con (Es.getD c.e []))
    (Er := sd groups P.n (fun p i j => (ed c.e p i j).1)) (Ei := sd groups P.n (fun p i j => (ed c.e p i j).2)) gG hGb e5r e5i hEb'
  -- back to the digits of a double pack
  have pp' : IsPack P.F (2 * kwOf groups * P.n) (prodW (conW P (kwOf groups)) (cornerW (conW P (kwOf groups)) P.con (tvOf P groups T) c)
      (ewOf (conW P (kwOf groups)) (denseE (conW P (kwOf groups)) P.con (Es.getD c.e [])))) (wd groups P.n (zr P td ed C c.e (c.pos / P.st))) :=
    pp.congr fun D hD => by
      rw [wd_dd groups hn _ hD]
      rfl
  have pb' : ∀ D < 2 * kwOf groups * P.n, 0 ≤ wd groups P.n (zr P td ed C c.e (c.pos / P.st)) D ∧ wd groups P.n (zr P td ed C c.e (c.pos / P.st)) D < 2 ^ P.F := by
    intro D hD
    rw [wd_dd groups hn _ hD]
    exact pb D hD
  -- the turn
  have pr := h2 P (kwOf groups) _ (c.pos / P.st) _ h pp' pb' hr.le
  have e1 : nthL (EW.mk [] 0) (ewsOf P groups Es) c.e = ewOf (conW P (kwOf groups)) (denseE (conW P (kwOf groups)) P.con (Es.getD c.e [])) := by
    unfold ewsOf
    rw [nthL_eq, mapL_eq, getD_map' _ _ _ [] _ hce]
  have e0 : cornerP (conW P (kwOf groups)) P.con (tvOf P groups T) (ewsOf P groups Es) c =
      rotW (conW P (kwOf groups)) (prodW (conW P (kwOf groups)) (cornerW (conW P (kwOf groups)) P.con (tvOf P groups T) c)
        (nthL (EW.mk [] 0) (ewsOf P groups Es) c.e)) (c.pos / P.st) := rfl
  rw [e0, e1]
  refine pr.congr fun D hD => ?_
  have hj := Nat.mod_lt D hn
  have e2 := rot_back hj hr.le
  show wd groups P.n (zr P td ed C c.e (c.pos / P.st)) (D / P.n * P.n + (D % P.n + c.pos / P.st) % P.n) = _
  rw [wd_rot groups hn _ D _ (Nat.mod_lt _ hn)]
  simp only [wd, zr, zc, e2, hCe, hrot]

/- ### The three corners together -/

/-- The sum of the three terms, one part. -/
def xs3 (P : Par) (td ed : Dig) (C0 C1 C2 : Corner) (im : Bool) (p i j : ℕ) : ℤ :=
  part im (zc P td ed C0 p i j) + part im (zc P td ed C1 p i j) + part im (zc P td ed C2 p i j)

/-- The digit before the cut: the sum, the rounding, and the bias `3·2^(sm+se+2) = 6·2^sx·2^sX`. -/
def xv (P : Par) (td ed : Dig) (C0 C1 C2 : Corner) (im : Bool) (p i j : ℕ) : ℤ := xs3 P td ed C0 C1 C2 im p i j + 2 ^ (P.sX - 1) + 6 * 2 ^ P.sx * 2 ^ P.sX

theorem xint_part (P : Par) (td ed : Dig) (C0 C1 C2 : Corner) (im : Bool) (p i j : ℕ) :
    part im (Xint P td ed [C0, C1, C2] p i j) = (xs3 P td ed C0 C1 C2 im p i j + 2 ^ (P.sX - 1)) / 2 ^ P.sX := by
  cases im
  · show (Xint P td ed [C0, C1, C2] p i j).1 = ((zc P td ed C0 p i j).1 + (zc P td ed C1 p i j).1 + (zc P td ed C2 p i j).1 + 2 ^ (P.sX - 1)) / 2 ^ P.sX
    simp only [Xint, zc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    congr 1
    ring
  · show (Xint P td ed [C0, C1, C2] p i j).2 = ((zc P td ed C0 p i j).2 + (zc P td ed C1 p i j).2 + (zc P td ed C2 p i j).2 + 2 ^ (P.sX - 1)) / 2 ^ P.sX
    simp only [Xint, zc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    congr 1
    ring

theorem fin_digit (P : Par) (td ed : Dig) (C0 C1 C2 : Corner) (im : Bool) (p i j : ℕ) :
    xv P td ed C0 C1 C2 im p i j / 2 ^ P.sX = part im (Xint P td ed [C0, C1, C2] p i j) + 6 * 2 ^ P.sx := by
  unfold xv
  rw [xint_part, Int.add_mul_ediv_right _ _ (pow_ne_zero _ (by norm_num))]

end ProdW

/-- **`X` of a shape,** from the five earlier statements. -/
theorem xWStmt (h0 : SlotStmt) (h2 : RotWStmt) (h3 : MulWStmt) (h4 : CornerWStmt) (h5 : DenseEStmt) : XWStmt := by
  intro P groups T td Es ed a offs s h hg h9 hT hB hl hE hs
  obtain ⟨c0, c1, c2, C0, C1, C2, hcs, hCs, hp0, hp1, hp2, he0, he1, he2, hC0, hC1, hC2⟩ := ProdW.cornersA_eq P a s
  obtain ⟨-, -, -, -, hs2, hs3, hs0⟩ := hs
  have hF := h.F_pos
  have hn := h.n_pos
  have l0 : c0.e < Es.length := by rw [he0, hl]; exact hs0
  have l1 : c1.e < Es.length := by rw [he1, hl]; exact hs2
  have l2 : c2.e < Es.length := by rw [he2, hl]; exact hs3
  have q0 := ProdW.cornerP_pack h0 h2 h3 h4 h5 h hg h9 hT hB c0 C0 hC0 hp0 l0 (hE _ l0).1 (hE _ l0).2
  have q1 := ProdW.cornerP_pack h0 h2 h3 h4 h5 h hg h9 hT hB c1 C1 hC1 hp1 l1 (hE _ l1).1 (hE _ l1).2
  have q2 := ProdW.cornerP_pack h0 h2 h3 h4 h5 h hg h9 hT hB c2 C2 hC2 hp2 l2 (hE _ l2).1 (hE _ l2).2
  have f0 := cornerOf_fine h c0.pos c0.Al c0.Bl c0.Ac c0.Bc c0.e hp0
  have f1 := cornerOf_fine h c1.pos c1.Al c1.Bl c1.Ac c1.Bc c1.e hp1
  have f2 := cornerOf_fine h c2.pos c2.Al c2.Bl c2.Ac c2.Bc c2.e hp2
  rw [← hC0] at f0
  rw [← hC1] at f1
  rw [← hC2] at f2
  have b0 : EBd P groups (ed C0.e) := by rw [f0.2]; exact (hE _ l0).2
  have b1 : EBd P groups (ed C1.e) := by rw [f1.2]; exact (hE _ l1).2
  have b2 : EBd P groups (ed C2.e) := by rw [f2.2]; exact (hE _ l2).2
  have hX : (0 : ℤ) < 2 ^ P.sm := by positivity
  have hY : (0 : ℤ) < 2 ^ P.se := by positivity
  have hXY : (0 : ℤ) < 2 ^ P.sm * 2 ^ P.se := mul_pos hX hY
  have e4 : (2 : ℤ) ^ (P.sm + P.se + 2) = 4 * (2 ^ P.sm * 2 ^ P.se) := by rw [pow_add, pow_add]; ring
  have eXx : (2 : ℤ) ^ P.sX * 2 ^ P.sx = 2 * (2 ^ P.sm * 2 ^ P.se) := by rw [← pow_add, h.sX_add, pow_succ, pow_add]; ring
  have hsum : P.sX + (P.sx + 4) = P.sm + P.se + 5 := by have := h.sX_add; omega
  have e32 : (2 : ℤ) ^ (P.sX + (P.sx + 4)) = 32 * (2 ^ P.sm * 2 ^ P.se) := by rw [hsum, pow_add, pow_add]; ring
  have hsF : P.sX + (P.sx + 4) ≤ P.F := by have := h.smse; omega
  have hr2 : (2 : ℤ) ^ (P.sX - 1) ≤ 2 ^ P.sm * 2 ^ P.se := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by have := h.sX_add; have := h.sx_lo; omega)
  have hr0 : (0 : ℤ) < 2 ^ (P.sX - 1) := by positivity
  have crn : ((2 ^ (P.sX - 1) : ℕ) : ℤ) = 2 ^ (P.sX - 1) := by norm_num
  have prnd : IsPack P.F (2 * kwOf groups * P.n) (2 ^ (P.sX - 1) * rep P.F (2 * kwOf groups * P.n)) (fun _ => 2 ^ (P.sX - 1)) :=
    (const_pack hF (2 * kwOf groups * P.n) (2 ^ (P.sX - 1))).congr fun _ _ => crn
  -- the sum of the three corners and the rounding
  have psum := (((q0.add q1).add q2).add prnd).congr (g := wd groups P.n (ProdW.xv P td ed C0 C1 C2)) fun D _ => by
    simp only [wd, ProdW.xv, ProdW.xs3]
    rw [e4]
    linear_combination (-6 : ℤ) * eXx
  have bd : ∀ D < 2 * kwOf groups * P.n, 0 ≤ wd groups P.n (ProdW.xv P td ed C0 C1 C2) D ∧ wd groups P.n (ProdW.xv P td ed C0 C1 C2) D < 2 ^ (P.sX + (P.sx + 4)) := by
    intro D hD
    obtain ⟨hp, hi⟩ := ProdW.wd_idx h0 hg hD
    have z0 := ProdW.zc_bd h td ed hB f0.1 b0 hp hi (D % P.n)
    have z1 := ProdW.zc_bd h td ed hB f1.1 b1 hp hi (D % P.n)
    have z2 := ProdW.zc_bd h td ed hB f2.1 b2 hp hi (D % P.n)
    obtain ⟨u0, v0⟩ := ProdW.part_bd (decide (kwOf groups ≤ D / P.n)) _ _ z0.1 z0.2
    obtain ⟨u1, v1⟩ := ProdW.part_bd (decide (kwOf groups ≤ D / P.n)) _ _ z1.1 z1.2
    obtain ⟨u2, v2⟩ := ProdW.part_bd (decide (kwOf groups ≤ D / P.n)) _ _ z2.1 z2.2
    simp only [wd, ProdW.xv, ProdW.xs3]
    rw [e32]
    constructor <;> linarith
  -- the cut
  have pm := IsPack.mask hF psum (fun D hD => (bd D hD).1) (fun D hD => lt_of_lt_of_le (bd D hD).2 (pow_le_pow_right₀ (by norm_num) hsF)) hsF
    (fun D hD => (bd D hD).2)
  rw [hcs, hCs, ProdW.xW_three, ProdW.cw_rnd, ProdW.cw_sX, ProdW.cw_mX]
  refine pm.congr fun D _ => ?_
  simp only [wd]
  exact ProdW.fin_digit P td ed C0 C1 C2 _ _ _ _

end

end E99Hoop.Slim.S03
