module

public import E99Hoop.Slim.S03.SpecW

@[expose] public section

/-!
# The wide packs: the slots, the circle table, the turn

`slotStmt`, `wideTStmt`, `rotWStmt` of `SpecW.lean`, and the fields of `conW`. The lemmas of this file only stand in the namespace `PackW`.
-/

set_option autoImplicit false

namespace E99Hoop.Slim.S03

open E99Hoop.PairCert

/- ### The fields of `conW` -/

theorem conW_F (P : Par) (kw : ℕ) : (conW P kw).F = P.F := rfl
theorem conW_n (P : Par) (kw : ℕ) : (conW P kw).n = P.n := rfl
theorem conW_kw (P : Par) (kw : ℕ) : (conW P kw).kw = kw := rfl
theorem conW_fn (P : Par) (kw : ℕ) : (conW P kw).fn = P.F * P.n := rfl
theorem conW_hk (P : Par) (kw : ℕ) : (conW P kw).hk = P.F * P.n * kw := rfl
theorem conW_r2 (P : Par) (kw : ℕ) : (conW P kw).r2 = rep (P.F * P.n) (2 * kw) := repS_eq (P.F * P.n) (2 * kw)
theorem conW_d2 (P : Par) (kw : ℕ) : (conW P kw).d2 = rep P.F (2 * kw * P.n) := repS_eq P.F (2 * kw * P.n)
theorem conW_ones (P : Par) (kw : ℕ) : (conW P kw).ones = 2 ^ P.F - 1 := rfl
theorem conW_lowK_shl (P : Par) (kw : ℕ) : (conW P kw).lowK = 1 <<< (P.F * P.n * kw) - 1 := rfl
theorem conW_cc (P : Par) (kw : ℕ) : (conW P kw).cc = 2 ^ (P.sm + 1) * rep P.F (2 * kw * P.n) :=
  congrArg (fun z : ℕ => 2 ^ (P.sm + 1) * z) (repS_eq P.F (2 * kw * P.n))
theorem conW_bm (P : Par) (kw : ℕ) : (conW P kw).bm = 2 ^ P.sm := rfl
theorem conW_kg (P : Par) (kw : ℕ) : (conW P kw).kg = 3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1) := rfl
theorem conW_mG (P : Par) (kw : ℕ) : (conW P kw).mG = (2 ^ (P.sm + 3) - 1) * rep P.F (2 * kw * P.n) :=
  congrArg (fun z : ℕ => (2 ^ (P.sm + 3) - 1) * z) (repS_eq P.F (2 * kw * P.n))
theorem conW_cg (P : Par) (kw : ℕ) : (conW P kw).cg = 6 * 2 ^ P.sm * rep P.F (kw * P.n) :=
  congrArg (fun z : ℕ => 6 * 2 ^ P.sm * z) (repS_eq P.F (kw * P.n))
theorem conW_g3 (P : Par) (kw : ℕ) : (conW P kw).g3 = 3 * 2 ^ P.sm := rfl
theorem conW_se1 (P : Par) (kw : ℕ) : (conW P kw).se1 = P.se + 1 := rfl
theorem conW_nb (P : Par) (kw : ℕ) : (conW P kw).nb = P.se + 2 := rfl
theorem conW_kP (P : Par) (kw : ℕ) : (conW P kw).kP = 2 ^ (P.sm + P.se + 4) * rep P.F (2 * kw * P.n) :=
  congrArg (fun z : ℕ => 2 ^ (P.sm + P.se + 4) * z) (repS_eq P.F (2 * kw * P.n))
theorem conW_sX (P : Par) (kw : ℕ) : (conW P kw).sX = P.sX := rfl
theorem conW_rnd (P : Par) (kw : ℕ) : (conW P kw).rnd = 2 ^ (P.sX - 1) * rep P.F (2 * kw * P.n) :=
  congrArg (fun z : ℕ => 2 ^ (P.sX - 1) * z) (repS_eq P.F (2 * kw * P.n))
theorem conW_mX (P : Par) (kw : ℕ) : (conW P kw).mX = (2 ^ (P.sx + 4) - 1) * rep P.F (2 * kw * P.n) :=
  congrArg (fun z : ℕ => (2 ^ (P.sx + 4) - 1) * z) (repS_eq P.F (2 * kw * P.n))
theorem conW_q46 (P : Par) (kw : ℕ) : (conW P kw).q46 = 2 ^ (46 * P.F) - 1 := rfl
theorem conW_fL (P : Par) (kw : ℕ) : (conW P kw).fL = P.F * (P.n + 3) := rfl
theorem conW_fL8 (P : Par) (kw : ℕ) : (conW P kw).fL8 = 8 * (P.F * (P.n + 3)) := rfl
theorem conW_repL (P : Par) (kw : ℕ) : (conW P kw).repL = rep P.F (P.n + 3) := repS_eq P.F (P.n + 3)
theorem conW_lown_shl (P : Par) (kw : ℕ) : (conW P kw).lown = 1 <<< (P.F * P.n) - 1 := rfl
theorem conW_low3 (P : Par) (kw : ℕ) : (conW P kw).low3 = 2 ^ (3 * P.F) - 1 := rfl
theorem conW_lowL_shl (P : Par) (kw : ℕ) : (conW P kw).lowL = 1 <<< (P.F * (P.n + 3)) - 1 := rfl
theorem conW_cXL (P : Par) (kw : ℕ) : (conW P kw).cXL = 2 ^ (P.sx + 4) * rep P.F (P.n + 3) :=
  congrArg (fun z : ℕ => 2 ^ (P.sx + 4) * z) (repS_eq P.F (P.n + 3))
theorem conW_bX (P : Par) (kw : ℕ) : (conW P kw).bX = 6 * 2 ^ P.sx := rfl
theorem conW_cXb (P : Par) (kw : ℕ) : (conW P kw).cXb = 10 * 2 ^ P.sx := rfl
theorem conW_tt (P : Par) (kw : ℕ) : (conW P kw).tt = P.tt := rfl
theorem conW_kY (P : Par) (kw : ℕ) : (conW P kw).kY = P.kY := rfl
theorem conW_kYL (P : Par) (kw : ℕ) : (conW P kw).kYL = P.kY * rep P.F (P.n + 3) :=
  congrArg (fun z : ℕ => P.kY * z) (repS_eq P.F (P.n + 3))
theorem conW_tb2 (P : Par) (kw : ℕ) : (conW P kw).tb2 = 2 * P.tt * (6 * 2 ^ P.sx) := rfl
theorem conW_ok (P : Par) (kw : ℕ) : (conW P kw).ok = Nat.ble (2 ^ (P.sx + 10) * P.tt) (2 ^ P.F) := rfl

/-- `1 <<< k` is `2^k`. -/
theorem one_shl (k : ℕ) : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, Nat.one_mul]

theorem conW_lowK (P : Par) (kw : ℕ) : (conW P kw).lowK = 2 ^ (P.F * P.n * kw) - 1 := congrArg (fun z : ℕ => z - 1) (one_shl (P.F * P.n * kw))
theorem conW_lown (P : Par) (kw : ℕ) : (conW P kw).lown = 2 ^ (P.F * P.n) - 1 := congrArg (fun z : ℕ => z - 1) (one_shl (P.F * P.n))
theorem conW_lowL (P : Par) (kw : ℕ) : (conW P kw).lowL = 2 ^ (P.F * (P.n + 3)) - 1 := congrArg (fun z : ℕ => z - 1) (one_shl (P.F * (P.n + 3)))

namespace PackW

/- ### Lists -/

theorem flatL_eq {α : Type} (l : List (List α)) : flatL l = l.flatten := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show appL a (flatL l) = (a :: l).flatten
    rw [ih, appL_eq, List.flatten_cons]

theorem lenL_eq {α : Type} (l : List α) : lenL l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show lenL l + 1 = (a :: l).length
    rw [ih, List.length_cons]

theorem part_false (z : ℤ × ℤ) : part false z = z.1 := rfl
theorem part_true (z : ℤ × ℤ) : part true z = z.2 := rfl

theorem getD_app {α : Type} (l m : List α) (d : α) (k : ℕ) : (l ++ m).getD k d = if k < l.length then l.getD k d else m.getD (k - l.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append]
  by_cases hk : k < l.length
  · rw [if_pos hk, if_pos hk, List.getD_eq_getElem?_getD]
  · rw [if_neg hk, if_neg hk, List.getD_eq_getElem?_getD]

theorem getD_map' {α β : Type} (g : α → β) (l : List α) (d : α) (z : ℕ) : (l.map g).getD z (g d) = g (l.getD z d) := by
  induction l generalizing z with
  | nil => simp
  | cons a l ih =>
    cases z with
    | zero => rw [List.map_cons, List.getD_cons_zero, List.getD_cons_zero]
    | succ z =>
      rw [List.map_cons, List.getD_cons_succ, List.getD_cons_succ]
      exact ih z

theorem getD_range_map {α : Type} (g : ℕ → α) (d : α) (k i : ℕ) (hi : i < k) : ((List.range k).map g).getD i d = g i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- The lengths of the first `p + 1` lists. -/
theorem take_sum_succ {α : Type} (l : List (List α)) (p : ℕ) :
    ((l.take (p + 1)).map List.length).sum = ((l.take p).map List.length).sum + (l.getD p []).length := by
  induction l generalizing p with
  | nil => simp
  | cons a l ih =>
    cases p with
    | zero => simp
    | succ q =>
      have h := ih q
      rw [List.take_succ_cons, List.take_succ_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.getD_cons_succ, h]
      omega

theorem slot0_succ (groups : List (List PairCert.Wave)) (p : ℕ) : slot0 groups (p + 1) = slot0 groups p + (groups.getD p []).length :=
  take_sum_succ groups p

theorem slot0_zero (groups : List (List PairCert.Wave)) : slot0 groups 0 = 0 := by simp [slot0]

theorem slot0_length (groups : List (List PairCert.Wave)) : slot0 groups groups.length = kwOf groups := by
  show ((groups.take groups.length).map List.length).sum = (groups.map List.length).sum
  rw [List.take_length]

/-- The lists `f 0, …, f (m - 1)` one after the other: where the entry `i` of `f p` stands. -/
theorem flat_getD {α : Type} (f : ℕ → List α) (L T : ℕ → ℕ) (d : α) (m : ℕ) (hL : ∀ p, (f p).length = L p) (h0 : T 0 = 0)
    (hT : ∀ p < m, T (p + 1) = T p + L p) :
    ((List.range m).flatMap f).length = T m ∧
      ∀ p < m, ∀ i < L p, T p + i < T m ∧ ((List.range m).flatMap f).getD (T p + i) d = (f p).getD i d := by
  induction m with
  | zero => exact ⟨by simp [h0], fun p hp => absurd hp (Nat.not_lt_zero p)⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih fun p hp => hT p (by omega)
    have h3 := hT m (by omega)
    have e : (List.range (m + 1)).flatMap f = (List.range m).flatMap f ++ f m := by
      simp [List.range_succ, List.flatMap_append]
    rw [e]
    refine ⟨by rw [List.length_append, h1, hL, h3], fun p hp i hi => ?_⟩
    rw [getD_app, h1]
    by_cases hpm : p < m
    · obtain ⟨h4, h5⟩ := h2 p hpm i hi
      exact ⟨by omega, by rw [if_pos h4]; exact h5⟩
    · have hpe : p = m := by omega
      subst hpe
      exact ⟨by omega, by rw [if_neg (Nat.not_lt.2 (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]⟩

/-- Every place below `T m` is one of these. -/
theorem flat_surj (L T : ℕ → ℕ) (m : ℕ) (h0 : T 0 = 0) (hT : ∀ p < m, T (p + 1) = T p + L p) (σ : ℕ) (hσ : σ < T m) :
    ∃ p < m, ∃ i < L p, T p + i = σ := by
  induction m with
  | zero => rw [h0] at hσ; exact absurd hσ (Nat.not_lt_zero σ)
  | succ m ih =>
    by_cases h : σ < T m
    · obtain ⟨p, hp, i, hi, e⟩ := ih (fun p hp => hT p (by omega)) h
      exact ⟨p, by omega, i, hi, e⟩
    · have h3 := hT m (by omega)
      exact ⟨m, by omega, σ - T m, by omega, by omega⟩

/-- The entry `i` of the list `p`, in the list of all. -/
theorem flatten_getD {α : Type} (d : α) (l : List (List α)) (p i : ℕ) (hi : i < (l.getD p []).length) :
    l.flatten.getD (((l.take p).map List.length).sum + i) d = (l.getD p []).getD i d := by
  induction l generalizing p with
  | nil => simp at hi
  | cons a l ih =>
    cases p with
    | zero =>
      rw [List.getD_cons_zero] at hi
      rw [List.getD_cons_zero, List.flatten_cons, getD_app, List.take_zero]
      simp [hi]
    | succ q =>
      rw [List.getD_cons_succ] at hi
      have hlt : ¬ (a.length + ((l.take q).map List.length).sum + i < a.length) := by omega
      rw [List.getD_cons_succ, List.flatten_cons, getD_app, List.take_succ_cons, List.map_cons, List.sum_cons, if_neg hlt,
        show a.length + ((l.take q).map List.length).sum + i - a.length = ((l.take q).map List.length).sum + i by omega]
      exact ih q hi

/- ### Arithmetic of the slots -/

theorem divmod_unique {n D q j : ℕ} (hj : j < n) (h : D = n * q + j) : D / n = q ∧ D % n = j := by
  subst h
  have hn : 0 < n := by omega
  exact ⟨by rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hj, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]⟩

/-- The slot of a digit ends inside the pack. -/
theorem slot_top {n K D : ℕ} (hD : D < K * n) : n * (D / n) + n ≤ K * n := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; omega
    · exact h
  have h := (Nat.div_lt_iff_lt_mul hn).2 hD
  calc n * (D / n) + n = (D / n + 1) * n := by ring
    _ ≤ K * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)

/-- A digit moved down by `n - s` places: its place in the slot. -/
theorem shift_mod {n s i : ℕ} (hs : s ≤ n) (hi : n - s ≤ i) (hn : 0 < n) :
    (i - (n - s)) % n = if i % n + s < n then i % n + s else i % n + s - n := by
  have h1 := Nat.div_add_mod i n
  have h2 := Nat.mod_lt i hn
  by_cases hc : i % n + s < n
  · rw [if_pos hc]
    have hq : 0 < i / n := by
      rcases Nat.eq_zero_or_pos (i / n) with h0 | h0
      · rw [h0] at h1; omega
      · exact h0
    obtain ⟨q, hq'⟩ := Nat.exists_eq_add_of_lt hq
    have h3 : n * (i / n) = n * q + n := by rw [hq']; ring
    exact (divmod_unique (n := n) (D := i - (n - s)) (q := q) (j := i % n + s) hc (by omega)).2
  · rw [if_neg hc]
    exact (divmod_unique (n := n) (D := i - (n - s)) (q := i / n) (j := i % n + s - n) (by omega) (by omega)).2

/- ### Masks on whole digits -/

theorem toNat_ones (F : ℕ) : ((2 : ℤ) ^ F - 1).toNat = 2 ^ F - 1 := by
  have h1 : 1 ≤ 2 ^ F := Nat.one_le_two_pow
  have h : ((2 ^ F - 1 : ℕ) : ℤ) = 2 ^ F - 1 := by rw [Nat.cast_sub h1]; simp
  rw [← h, Int.toNat_natCast]

/-- `2^(F m) - 1` has `m` digits `2^F - 1`. -/
theorem ones_pack (F m : ℕ) : IsPack F m (2 ^ (F * m) - 1) (fun _ => 2 ^ F - 1) := by
  have h : ∀ k : ℕ, ∑ i ∈ Finset.range k, ((2 : ℤ) ^ F - 1) * 2 ^ (F * i) = 2 ^ (F * k) - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, Nat.mul_succ, pow_add]; ring
  have h1 : 1 ≤ 2 ^ (F * m) := Nat.one_le_two_pow
  have h2 : ((2 ^ (F * m) - 1 : ℕ) : ℤ) = 2 ^ (F * m) - 1 := by rw [Nat.cast_sub h1]; simp
  unfold IsPack
  rw [h2]
  exact (h m).symm

/-- The mask of the digits `< m` of every slot of `n` digits. -/
theorem lowm_pack {F n K m : ℕ} (hF : 0 < F) (hn : 0 < n) (hm : m ≤ n) :
    IsPack F (K * n) ((2 ^ (F * m) - 1) * rep (F * n) K) (fun D => if D % n < m then 2 ^ F - 1 else 0) := by
  have h1 : IsPack (n * F) K (rep (n * F) K) (fun _ => 1) := rep_pack (Nat.mul_pos hn hF) K
  have h2 : IsPack F n (2 ^ (F * m) - 1) (fun j => if j < m then 2 ^ F - 1 else 0) := (ones_pack F m).pad hm
  have h3 := h1.nest h2
  rw [Nat.mul_comm K n, Nat.mul_comm (2 ^ (F * m) - 1) (rep (F * n) K), Nat.mul_comm F n]
  exact h3.congr fun D _ => by simp only [one_mul]

/-- **A mask on whole digits:** the digits where the mask is full stay, the others become 0. -/
theorem pack_sel {F N x M : ℕ} {f : ℕ → ℤ} (c : ℕ → Prop) [DecidablePred c] (hF : 0 < F) (h : IsPack F N x f) (h0 : ∀ i < N, 0 ≤ f i)
    (h1 : ∀ i < N, f i < 2 ^ F) (hM : IsPack F N M (fun D => if c D then 2 ^ F - 1 else 0)) :
    IsPack F N (x &&& M) (fun D => if c D then f D else 0) := by
  have hp : (0 : ℤ) < 2 ^ F := by positivity
  have hm0 : ∀ i < N, (0 : ℤ) ≤ (if c i then 2 ^ F - 1 else 0) := fun i _ => by split_ifs <;> omega
  have hm1 : ∀ i < N, (if c i then 2 ^ F - 1 else 0) < (2 : ℤ) ^ F := fun i _ => by split_ifs <;> omega
  have hg0 : ∀ i < N, (0 : ℤ) ≤ (if c i then f i else 0) := fun i hi => by
    have := h0 i hi
    split_ifs <;> omega
  have hg1 : ∀ i < N, (if c i then f i else 0) < (2 : ℤ) ^ F := fun i hi => by
    have := h1 i hi
    split_ifs <;> omega
  have hE : x &&& M = ∑ i ∈ Finset.range N, (if c i then f i else 0).toNat * 2 ^ (F * i) := by
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_and, h.testBit hF h0 h1, hM.testBit hF hm0 hm1, natsum_bit hF _ N (fun i hi => IsPack.toNat_lt (hg1 i hi))]
    by_cases hb : b / F < N
    · have hd : decide (b / F < N) = true := decide_eq_true hb
      by_cases hc : c (b / F)
      · have e1 : ((if c (b / F) then (2 : ℤ) ^ F - 1 else 0).toNat).testBit (b % F) = true := by
          rw [if_pos hc, toNat_ones, Nat.testBit_two_pow_sub_one]
          exact decide_eq_true (Nat.mod_lt _ hF)
        have e2 : (if c (b / F) then f (b / F) else 0) = f (b / F) := if_pos hc
        simp only [e1, e2, hd, Bool.and_true, Bool.true_and]
      · have e1 : ((if c (b / F) then (2 : ℤ) ^ F - 1 else 0).toNat).testBit (b % F) = false := by
          rw [if_neg hc]; simp
        have e2 : (if c (b / F) then f (b / F) else 0) = 0 := if_neg hc
        simp only [e1, e2, hd, Bool.and_false, Bool.true_and]
        simp
    · have hd : decide (b / F < N) = false := decide_eq_false hb
      simp only [hd, Bool.false_and]
  rw [hE]
  exact (natsum_pack F N _).congr fun i hi => Int.toNat_of_nonneg (hg0 i hi)

/-- **The turn of every slot**, for the masks written out. -/
theorem rot_pack {F n K x s : ℕ} {f : ℕ → ℤ} (hF : 0 < F) (hn : 0 < n) (hx : IsPack F (K * n) x f) (h0 : ∀ D < K * n, 0 ≤ f D)
    (h1 : ∀ D < K * n, f D < 2 ^ F) (hs : s ≤ n) :
    IsPack F (K * n) (((x >>> (F * s)) &&& ((2 ^ (F * (n - s)) - 1) * rep (F * n) K)) + ((x &&& ((2 ^ (F * s) - 1) * rep (F * n) K)) <<< (F * (n - s))))
      (fun D => f (D / n * n + (D % n + s) % n)) := by
  have hp : (0 : ℤ) < 2 ^ F := by positivity
  -- the digits `≥ s` of every slot, moved down by `s`
  have hdz := hx.dropz h0 h1 s
  have hdz0 : ∀ i < K * n, (0 : ℤ) ≤ (if s + i < K * n then f (s + i) else 0) := fun i _ => by
    split_ifs with h
    · exact h0 _ h
    · exact le_rfl
  have hdz1 : ∀ i < K * n, (if s + i < K * n then f (s + i) else 0) < (2 : ℤ) ^ F := fun i _ => by
    split_ifs with h
    · exact h1 _ h
    · exact hp
  have hA := (pack_sel (fun D => D % n < n - s) hF hdz hdz0 hdz1 (lowm_pack hF hn (Nat.sub_le n s))).congr
    (g := fun D => if D % n + s < n then f (D + s) else 0) fun D hD => by
      by_cases hc : D % n + s < n
      · have c1 : D % n < n - s := by omega
        have c2 : s + D < K * n := by
          have h2 := slot_top hD
          have h3 := Nat.div_add_mod D n
          omega
        simp only [if_pos c1, if_pos c2, if_pos hc]
        rw [Nat.add_comm]
      · have c1 : ¬ D % n < n - s := by omega
        simp only [if_neg c1, if_neg hc]
  -- the digits `< s` of every slot, moved up by `n - s`
  have hlo := pack_sel (fun D => D % n < s) hF hx h0 h1 (lowm_pack hF hn hs)
  have hB := (((zero_pack F (n - s)).append hlo).trunc (Nat.le_add_left (K * n) (n - s)) (fun i hi1 hi2 => by
      by_cases h3 : i < n - s
      · simp only [if_pos h3]
      · have h4 : i - (n - s) < K * n := by omega
        have h5 := slot_top h4
        have h6 := Nat.div_add_mod (i - (n - s)) n
        have h7 : ¬ (i - (n - s)) % n < s := by omega
        simp only [if_neg h3, if_neg h7])).congr
    (g := fun D => if D % n + s < n then 0 else f (D + s - n)) fun i hi => by
      by_cases h3 : i < n - s
      · have h4 : i % n + s < n := by rw [Nat.mod_eq_of_lt (show i < n by omega)]; omega
        simp only [if_pos h3, if_pos h4]
      · have h8 := shift_mod hs (Nat.le_of_not_lt h3) hn
        by_cases hc : i % n + s < n
        · rw [if_pos hc] at h8
          have h7 : ¬ (i - (n - s)) % n < s := by omega
          simp only [if_neg h3, if_neg h7, if_pos hc]
        · rw [if_neg hc] at h8
          have h9 := Nat.mod_lt i hn
          have h7 : (i - (n - s)) % n < s := by omega
          simp only [if_neg h3, if_pos h7, if_neg hc]
          rw [show i - (n - s) = i + s - n by omega]
  have e : (x &&& ((2 ^ (F * s) - 1) * rep (F * n) K)) <<< (F * (n - s)) = 0 + (x &&& ((2 ^ (F * s) - 1) * rep (F * n) K)) * 2 ^ (F * (n - s)) := by
    rw [Nat.shiftLeft_eq, Nat.zero_add]
  rw [e]
  refine (hA.add hB).congr fun D hD => ?_
  have h3 := Nat.div_add_mod D n
  have h4 := Nat.mod_lt D hn
  by_cases hc : D % n + s < n
  · simp only [if_pos hc, add_zero]
    rw [Nat.mod_eq_of_lt hc, Nat.mul_comm (D / n) n]
    congr 1
    omega
  · simp only [if_neg hc, zero_add]
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hc), Nat.mod_eq_of_lt (show D % n + s - n < n by omega), Nat.mul_comm (D / n) n]
    congr 1
    omega

theorem lowm_eq (P : Par) (kw m : ℕ) : lowm (conW P kw) m = (2 ^ (P.F * m) - 1) * rep (P.F * P.n) (2 * kw) := by
  show (repS (P.F * P.n) (2 * kw)) <<< (P.F * m) - repS (P.F * P.n) (2 * kw) = (2 ^ (P.F * m) - 1) * rep (P.F * P.n) (2 * kw)
  rw [repS_eq, Nat.shiftLeft_eq, Nat.sub_mul, Nat.one_mul, Nat.mul_comm (rep (P.F * P.n) (2 * kw)) (2 ^ (P.F * m))]

/- ### A list of rows as a double pack -/

/-- **Rows of all waves as a double pack:** the real parts, then the imaginary parts, each row a slot. -/
theorem wide_pack {F n : ℕ} (groups : List (List PairCert.Wave)) (fl : List Pr) (hlen : fl.length = kwOf groups) (v : Bool → ℕ → ℕ → ℕ → ℤ)
    (h : ∀ σ < kwOf groups, IsPack F n (fl.getD σ ⟨0, 0⟩).re (fun j => v false (waveAt2 groups σ).1 (waveAt2 groups σ).2 j) ∧
      IsPack F n (fl.getD σ ⟨0, 0⟩).im (fun j => v true (waveAt2 groups σ).1 (waveAt2 groups σ).2 j)) :
    IsPack F (2 * kwOf groups * n) (catL (F * n) (fl.map Pr.re ++ fl.map Pr.im)) (wd groups n v) := by
  have hl : (fl.map Pr.re ++ fl.map Pr.im).length = 2 * kwOf groups := by
    rw [List.length_append, List.length_map, List.length_map, hlen]; omega
  have hp : IsPack F (n * (fl.map Pr.re ++ fl.map Pr.im).length) (catL (F * n) (fl.map Pr.re ++ fl.map Pr.im)) (wd groups n v) := by
    apply catL_pack
    intro z hz
    rw [hl] at hz
    rw [getD_app, List.length_map, hlen]
    by_cases hzk : z < kwOf groups
    · rw [if_pos hzk, show (fl.map Pr.re).getD z 0 = (fl.getD z ⟨0, 0⟩).re from getD_map' Pr.re fl ⟨0, 0⟩ z]
      refine (h z hzk).1.congr fun t ht => ?_
      obtain ⟨hq, hm⟩ := divmod_unique (n := n) (D := n * z + t) (q := z) (j := t) ht rfl
      have hd : decide (kwOf groups ≤ z) = false := decide_eq_false (by omega)
      unfold wd
      simp only [hq, hm, Nat.mod_eq_of_lt hzk, hd]
    · have hz' : z - kwOf groups < kwOf groups := by omega
      rw [if_neg hzk, show (fl.map Pr.im).getD (z - kwOf groups) 0 = (fl.getD (z - kwOf groups) ⟨0, 0⟩).im from getD_map' Pr.im fl ⟨0, 0⟩ _]
      refine (h _ hz').2.congr fun t ht => ?_
      obtain ⟨hq, hm⟩ := divmod_unique (n := n) (D := n * z + t) (q := z) (j := t) ht rfl
      have hd : decide (kwOf groups ≤ z) = true := decide_eq_true (by omega)
      have hmod : z % kwOf groups = z - kwOf groups := by rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hzk), Nat.mod_eq_of_lt hz']
      unfold wd
      simp only [hq, hm, hmod, hd]
  rw [hl, Nat.mul_comm n (2 * kwOf groups)] at hp
  exact hp

end PackW

open PackW

/-- **The slots:** the numbering of the waves and its inverse. -/
theorem slotStmt : SlotStmt := by
  unfold SlotStmt
  intro groups
  have h0 := slot0_zero groups
  have hk := slot0_length groups
  obtain ⟨-, hA⟩ := flat_getD (fun p : ℕ => (List.range (groups.getD p []).length).map fun i : ℕ => (p, i)) (fun p : ℕ => (groups.getD p []).length)
    (slot0 groups) ((0, 0) : ℕ × ℕ) groups.length (fun p => by simp) h0 (fun p _ => slot0_succ groups p)
  have hW : ∀ p < groups.length, ∀ i < (groups.getD p []).length, slot0 groups p + i < kwOf groups ∧ waveAt2 groups (slot0 groups p + i) = (p, i) := by
    intro p hp i hi
    obtain ⟨h1, h2⟩ := hA p hp i hi
    exact ⟨by rw [← hk]; exact h1, h2.trans (getD_range_map (fun i : ℕ => (p, i)) ((0, 0) : ℕ × ℕ) _ i hi)⟩
  refine ⟨hW, fun σ hσ => ?_, ?_⟩
  · obtain ⟨p, hp, i, hi, rfl⟩ := flat_surj (fun p : ℕ => (groups.getD p []).length) (slot0 groups) groups.length h0 (fun p _ => slot0_succ groups p) σ
      (by rw [hk]; exact hσ)
    rw [(hW p hp i hi).2]
    exact ⟨hp, hi, rfl⟩
  · show lenL (flatL groups) = (groups.map List.length).sum
    rw [lenL_eq, flatL_eq, List.length_flatten]

/-- **The circle table, wide.** -/
theorem wideTStmt (h0 : SlotStmt) : WideTStmt := by
  unfold WideTStmt
  intro P groups T td hG h5 hC r hr
  obtain ⟨-, hS2, -⟩ := h0 groups
  obtain ⟨hc5, hcp⟩ := hC.2 r hr
  have hpre : ∀ p ≤ 5, (((T.getD r []).take p).map List.length).sum = slot0 groups p := by
    intro p
    induction p with
    | zero => intro _; simp [slot0]
    | succ p ih =>
      intro hp
      rw [take_sum_succ, slot0_succ, ih (by omega), (hcp p (by omega)).1]
      rfl
  have hkw : slot0 groups 5 = kwOf groups := by rw [← h5]; exact slot0_length groups
  have hfl : (T.getD r []).flatten.length = kwOf groups := by
    rw [List.length_flatten, ← hkw, ← hpre 5 le_rfl, ← hc5, List.take_length]
  have hw : wideT (conW P (kwOf groups)) (T.getD r []) =
      catL (P.F * P.n) ((T.getD r []).flatten.map Pr.re ++ (T.getD r []).flatten.map Pr.im) := by
    show catL (P.F * P.n) (appL (mapL Pr.re (flatL (T.getD r []))) (mapL Pr.im (flatL (T.getD r [])))) = _
    rw [appL_eq, mapL_eq, mapL_eq, flatL_eq]
  rw [hw]
  refine wide_pack groups _ hfl (fun im p i j => part im (td r p i j) + 2 ^ P.sm) fun σ hσ => ?_
  obtain ⟨hp, hi, hsum⟩ := hS2 σ hσ
  have hp5 : (waveAt2 groups σ).1 < 5 := by omega
  obtain ⟨hlen, hpk⟩ := hcp _ hp5
  have hi' : (waveAt2 groups σ).2 < ((T.getD r []).getD (waveAt2 groups σ).1 []).length := by rw [hlen]; exact hi
  have e := flatten_getD (⟨0, 0⟩ : Pr) (T.getD r []) _ _ hi'
  rw [hpre _ hp5.le, hsum] at e
  rw [e]
  obtain ⟨a, b⟩ := hpk _ hi
  exact ⟨a.congr fun j _ => by simp only [part_false], b.congr fun j _ => by simp only [part_true]⟩

/-- **The turn:** every slot of a double pack turned by `s ≤ n` digits. -/
theorem rotWStmt : RotWStmt := by
  unfold RotWStmt
  intro P kw x s f hG hx hf hs
  have e : rotW (conW P kw) x s =
      ((x >>> (P.F * s)) &&& lowm (conW P kw) (P.n - s)) + ((x &&& lowm (conW P kw) s) <<< (P.F * (P.n - s))) := rfl
  rw [e, lowm_eq, lowm_eq]
  exact rot_pack hG.F_pos hG.n_pos hx (fun D hD => (hf D hD).1) (fun D hD => (hf D hD).2) hs

end E99Hoop.Slim.S03
