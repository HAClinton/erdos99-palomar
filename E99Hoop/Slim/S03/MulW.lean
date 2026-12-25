module

public import E99Hoop.Slim.S03.SpecW

@[expose] public section

/-!
# The product through the bits, and the table of `E` in wide form

`mulWStmt`: `mulW` with the masks of the bits `m - 1, …, 0` of two packs holds `u v + u' v'` digit by digit. The fold is the sum `Σ_b 2^b·((x land mask_b) + (x' land mask'_b))`;
each `x land mask_b` is the pack of the digits `u·bit_b(v)`; the sum over the bits gives `u v` in every digit, as an identity between numbers (no carry is looked at).

`denseEStmt`: every chunk of `E99Hoop/Cert`'s table of `E` (step 47) is made dense by `Nat.mod` (`IsPack.compress`), and `catL` joins the chunks of all waves.
-/

set_option autoImplicit false

namespace E99Hoop.Slim.S03

open E99Hoop.PairCert

namespace MulW

/- ### Bits of a pack of natural digits -/

theorem two_le_pow {F : ℕ} (hF : 0 < F) : 2 ≤ 2 ^ F := by
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ F := Nat.pow_le_pow_right (by norm_num) hF

/-- `land` of two packs, digit by digit. -/
theorem natsum_and {F : ℕ} (hF : 0 < F) (N : ℕ) (d e : ℕ → ℕ) (hd : ∀ i < N, d i < 2 ^ F) (he : ∀ i < N, e i < 2 ^ F) :
    (∑ i ∈ Finset.range N, d i * 2 ^ (F * i)) &&& (∑ i ∈ Finset.range N, e i * 2 ^ (F * i)) = ∑ i ∈ Finset.range N, (d i &&& e i) * 2 ^ (F * i) := by
  have hand : ∀ i < N, d i &&& e i < 2 ^ F := fun i hi => lt_of_le_of_lt Nat.and_le_left (hd i hi)
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_and, natsum_bit hF d N hd, natsum_bit hF e N he, natsum_bit hF (fun i => d i &&& e i) N hand]
  by_cases h : b / F < N <;> simp [h, Nat.testBit_and]

/-- The bit `b` of every digit, as a pack of digits 0 or 1. -/
theorem natsum_bitpick {F : ℕ} (hF : 0 < F) (N : ℕ) (d : ℕ → ℕ) (hd : ∀ i < N, d i < 2 ^ F) (b : ℕ) (hb : b < F) :
    ((∑ i ∈ Finset.range N, d i * 2 ^ (F * i)) >>> b) &&& rep F N = ∑ i ∈ Finset.range N, (d i / 2 ^ b % 2) * 2 ^ (F * i) := by
  have h2F := two_le_pow hF
  have hr : rep F N = ∑ i ∈ Finset.range N, (fun _ : ℕ => 1) i * 2 ^ (F * i) :=
    (rep_pack hF N).unique ((natsum_pack F N fun _ => 1).congr fun i _ => by norm_num)
  have h1 : ∀ i < N, (fun _ : ℕ => 1) i < 2 ^ F := fun i _ => by show 1 < 2 ^ F; omega
  have hbit : ∀ i < N, d i / 2 ^ b % 2 < 2 ^ F := fun i _ => lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) h2F
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, Nat.testBit_shiftRight, natsum_bit hF d N hd, hr, natsum_bit hF (fun _ : ℕ => 1) N h1, natsum_bit hF (fun i => d i / 2 ^ b % 2) N hbit]
  have h4 := Nat.div_add_mod t F
  by_cases hr0 : t % F = 0
  · have e0 : b + t = F * (t / F) + b := by omega
    have e1 : (b + t) / F = t / F := by rw [e0, Nat.mul_add_div hF, Nat.div_eq_of_lt hb, add_zero]
    have e2 : (b + t) % F = b := by rw [e0, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    have e3 : (d (t / F) / 2 ^ b % 2).testBit 0 = (d (t / F)).testBit b := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one, Nat.mod_mod]
    rw [e1, e2, hr0, e3]
    by_cases h : t / F < N <;> simp [h]
  · have hle : 2 ≤ 2 ^ (t % F) := two_le_pow (by omega)
    have e3 : (d (t / F) / 2 ^ b % 2).testBit (t % F) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) hle)
    have e4 : (1 : ℕ).testBit (t % F) = false := Nat.testBit_lt_two_pow (by omega)
    rw [e3, e4]
    simp

/-- The one fact on a digit: `a land (ones·bit) = a·bit`. -/
theorem and_bitmask {F a c : ℕ} (ha : a < 2 ^ F) (hc : c < 2) : a &&& ((2 ^ F - 1) * c) = a * c := by
  obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
  · simp
  · rw [mul_one, mul_one, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha]

theorem maskOf_eq (P : Par) (kw y b : ℕ) : maskOf (conW P kw) y b = (2 ^ P.F - 1) * ((y >>> b) &&& rep P.F (2 * kw * P.n)) := by
  show (2 ^ P.F - 1) * ((y >>> b) &&& repS P.F (2 * kw * P.n)) = _
  rw [repS_eq]

/-- `x land` the mask of the bit `b` of `y`: the pack of the digits of `x` where the bit is set. -/
theorem and_mask_sum (P : Par) (hF : 0 < P.F) (kw : ℕ) (a d : ℕ → ℕ) (ha : ∀ i < 2 * kw * P.n, a i < 2 ^ P.F) (hd : ∀ i < 2 * kw * P.n, d i < 2 ^ P.F)
    (b : ℕ) (hb : b < P.F) :
    (∑ i ∈ Finset.range (2 * kw * P.n), a i * 2 ^ (P.F * i)) &&& maskOf (conW P kw) (∑ i ∈ Finset.range (2 * kw * P.n), d i * 2 ^ (P.F * i)) b =
      ∑ i ∈ Finset.range (2 * kw * P.n), a i * (d i / 2 ^ b % 2) * 2 ^ (P.F * i) := by
  have hm : maskOf (conW P kw) (∑ i ∈ Finset.range (2 * kw * P.n), d i * 2 ^ (P.F * i)) b =
      ∑ i ∈ Finset.range (2 * kw * P.n), ((2 ^ P.F - 1) * (d i / 2 ^ b % 2)) * 2 ^ (P.F * i) := by
    rw [maskOf_eq, natsum_bitpick hF (2 * kw * P.n) d hd b hb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hmask : ∀ i < 2 * kw * P.n, (2 ^ P.F - 1) * (d i / 2 ^ b % 2) < 2 ^ P.F := fun i _ => by
    have h1 : d i / 2 ^ b % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have h2 : 0 < 2 ^ P.F := by positivity
    calc (2 ^ P.F - 1) * (d i / 2 ^ b % 2) ≤ (2 ^ P.F - 1) * 1 := Nat.mul_le_mul_left _ (by omega)
      _ < 2 ^ P.F := by omega
  rw [hm, natsum_and hF (2 * kw * P.n) a (fun i => (2 ^ P.F - 1) * (d i / 2 ^ b % 2)) ha hmask]
  refine Finset.sum_congr rfl fun i hi => ?_
  show (a i &&& ((2 ^ P.F - 1) * (d i / 2 ^ b % 2))) * 2 ^ (P.F * i) = _
  rw [and_bitmask (F := P.F) (a := a i) (c := d i / 2 ^ b % 2) (ha i (Finset.mem_range.1 hi)) (Nat.mod_lt _ (by norm_num))]

/- ### The sum over the bits -/

theorem bitsum (m v : ℕ) : ∑ b ∈ Finset.range m, 2 ^ b * (v / 2 ^ b % 2) = v % 2 ^ m := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ, Nat.mod_mul]

theorem mul_bits (m a v : ℕ) (hv : v < 2 ^ m) : ∑ b ∈ Finset.range m, 2 ^ b * (a * (v / 2 ^ b % 2)) = a * v := by
  have h := bitsum m v
  rw [Nat.mod_eq_of_lt hv] at h
  calc ∑ b ∈ Finset.range m, 2 ^ b * (a * (v / 2 ^ b % 2)) = a * ∑ b ∈ Finset.range m, 2 ^ b * (v / 2 ^ b % 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    _ = a * v := by rw [h]

/- ### The fold of `mulW` -/

/-- `mulW` with any first value. -/
def mulA (x x' : ℕ) (ms : List Pr) (acc : ℕ) : ℕ :=
  @List.rec Pr (fun _ => ℕ → ℕ) (fun acc => acc) (fun m _ ih acc => ih (Nat.add (Nat.add (Nat.add acc acc) (Nat.land x m.re)) (Nat.land x' m.im))) ms acc

theorem mulW_eq (x x' : ℕ) (ms : List Pr) : mulW x x' ms = mulA x x' ms 0 := rfl

theorem mulA_cons (x x' : ℕ) (m : Pr) (ms : List Pr) (acc : ℕ) : mulA x x' (m :: ms) acc = mulA x x' ms (acc + acc + (x &&& m.re) + (x' &&& m.im)) := rfl

theorem mulA_down (x x' : ℕ) (f : ℕ → Pr) (j acc : ℕ) :
    mulA x x' (mapL f (downL j)) acc = acc * 2 ^ j + ∑ b ∈ Finset.range j, 2 ^ b * ((x &&& (f b).re) + (x' &&& (f b).im)) := by
  induction j generalizing acc with
  | zero =>
    show acc = _
    simp
  | succ j ih =>
    have e : mapL f (downL (j + 1)) = f j :: mapL f (downL j) := rfl
    rw [e, mulA_cons, ih, Finset.sum_range_succ, pow_succ]
    ring

/- ### Lists of lists -/

theorem flatL_eq {α : Type} (l : List (List α)) : flatL l = l.flatten := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show appL a (flatL l) = a ++ l.flatten
    rw [appL_eq, ih]

theorem getD_mapW {α β : Type} (f : α → β) (d : α) (d' : β) : ∀ (l : List α) (i : ℕ), i < l.length → (l.map f).getD i d' = f (l.getD i d)
  | [], i, h => by simp at h
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => by
    show (l.map f).getD i d' = f (l.getD i d)
    exact getD_mapW f d d' l i (by simpa using h)

theorem map_takeW {α β : Type} (f : α → β) : ∀ (l : List α) (i : ℕ), (l.take i).map f = (l.map f).take i
  | _, 0 => by simp
  | [], _ + 1 => rfl
  | a :: l, i + 1 => by
    show f a :: (l.take i).map f = f a :: (l.map f).take i
    rw [map_takeW f l i]

theorem flatten_length {α : Type} (L : List (List α)) : L.flatten.length = (L.map List.length).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    show (a ++ L.flatten).length = a.length + (L.map List.length).sum
    rw [List.length_append, ih]

/-- The entry `i` of the list `p`, in the flattened list. -/
theorem flatten_getD {α : Type} (d : α) (L : List (List α)) (p i : ℕ) (hi : i < (L.getD p []).length) :
    L.flatten.getD (((L.take p).map List.length).sum + i) d = (L.getD p []).getD i d := by
  induction L generalizing p with
  | nil => simp at hi
  | cons a L ih =>
    cases p with
    | zero =>
      have hi' : i < a.length := hi
      show (a ++ L.flatten).getD (0 + i) d = a.getD i d
      rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append, if_pos hi']
    | succ p =>
      have hi' : i < (L.getD p []).length := hi
      have e : a.length + ((L.take p).map List.length).sum + i - a.length = ((L.take p).map List.length).sum + i := by omega
      show (a ++ L.flatten).getD (a.length + ((L.take p).map List.length).sum + i) d = (L.getD p []).getD i d
      rw [List.getD_eq_getElem?_getD, List.getElem?_append, if_neg (by omega), e, ← List.getD_eq_getElem?_getD]
      exact ih p hi'

theorem map_len_eq {α β : Type} : ∀ (A : List (List α)) (B : List (List β)), A.length = B.length →
    (∀ p < A.length, (A.getD p []).length = (B.getD p []).length) → A.map List.length = B.map List.length
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: A, b :: B, hl, h => by
    have h0 : a.length = b.length := h 0 (by simp)
    have ih := map_len_eq A B (by simpa using hl) fun p hp => h (p + 1) (by simpa using hp)
    show a.length :: A.map List.length = b.length :: B.map List.length
    rw [h0, ih]

theorem take_sum_const {α : Type} (c : ℕ) : ∀ (L : List (List α)), (∀ s < L.length, (L.getD s []).length = c) → ∀ s, s ≤ L.length →
    ((L.take s).map List.length).sum = c * s
  | [], _, s, hs => by
    have h : s = 0 := by simpa using hs
    subst h
    simp
  | _ :: _, _, 0, _ => by simp
  | a :: L, h, s + 1, hs => by
    have h0 : a.length = c := h 0 (by simp)
    have ih := take_sum_const c L (fun t ht => h (t + 1) (by simpa using ht)) s (by simpa using hs)
    show a.length + ((L.take s).map List.length).sum = c * (s + 1)
    rw [ih, h0]
    ring

theorem flatten_len_const {α : Type} (c : ℕ) : ∀ (L : List (List α)), (∀ s < L.length, (L.getD s []).length = c) → L.flatten.length = c * L.length
  | [], _ => by simp
  | a :: L, h => by
    have h0 : a.length = c := h 0 (by simp)
    have ih := flatten_len_const c L (fun t ht => h (t + 1) (by simpa using ht))
    show (a ++ L.flatten).length = c * (L.length + 1)
    rw [List.length_append, ih, h0]
    ring

/- ### The table of `E` -/

theorem denseE_re (P : Par) (kw : ℕ) (e : List (List (List Pr))) :
    (denseE (conW P kw) P.con e).re = catL (P.F * P.c) ((e.flatten.flatten).map fun x : Pr => Pr.re x % (2 ^ (46 * P.F) - 1)) := by
  show catL (P.F * P.c) (mapL (fun x : Pr => Pr.re x % (2 ^ (46 * P.F) - 1)) (flatL (flatL e))) = _
  rw [mapL_eq, flatL_eq, flatL_eq]

theorem denseE_im (P : Par) (kw : ℕ) (e : List (List (List Pr))) :
    (denseE (conW P kw) P.con e).im = catL (P.F * P.c) ((e.flatten.flatten).map fun x : Pr => Pr.im x % (2 ^ (46 * P.F) - 1)) := by
  show catL (P.F * P.c) (mapL (fun x : Pr => Pr.im x % (2 ^ (46 * P.F) - 1)) (flatL (flatL e))) = _
  rw [mapL_eq, flatL_eq, flatL_eq]

/-- A digit of `E` with its bias lies in `[0, 2^F)`. -/
theorem ebd_digit {se F : ℕ} (hse : se + 2 ≤ F) {z : ℤ} (h : 16 * |z| ≤ 17 * 2 ^ se) : 0 ≤ z + 2 ^ (se + 1) ∧ z + 2 ^ (se + 1) < 2 ^ F := by
  have h1 := neg_abs_le z
  have h2 := le_abs_self z
  have hA : (0 : ℤ) < 2 ^ se := by positivity
  have e1 : (2 : ℤ) ^ (se + 1) = 2 * 2 ^ se := by rw [pow_succ]; ring
  have e2 : (4 : ℤ) * 2 ^ se ≤ 2 ^ F := by
    calc (4 : ℤ) * 2 ^ se = 2 ^ (se + 2) := by rw [pow_add]; ring
      _ ≤ 2 ^ F := pow_le_pow_right₀ (by norm_num) hse
  rw [e1]
  constructor <;> linarith

/-- One part (`pr`) of the table: the chunks made dense and joined, wave after wave. -/
theorem dense_pack (h0 : SlotStmt) {P : Par} (hP : P.Good) {groups : List (List PairCert.Wave)} (hg : groups.length = 5) (e : List (List (List Pr)))
    (pr : Pr → ℕ) (dg : ℕ → ℕ → ℕ → ℤ) (heL : e.length = 5)
    (hlen : ∀ p < 5, (e.getD p []).length = waveNum groups p ∧ ∀ i < waveNum groups p, ((e.getD p []).getD i []).length = P.nc)
    (hpk : ∀ p < 5, ∀ i < waveNum groups p, ∀ z < P.nc,
      IsPack (47 * P.F) P.c (pr (((e.getD p []).getD i []).getD z ⟨0, 0⟩)) (fun t => dg p i (P.c * z + t)))
    (hbd : ∀ p < 5, ∀ i < waveNum groups p, ∀ j < P.n, 0 ≤ dg p i j ∧ dg p i j < 2 ^ P.F) :
    IsPack P.F (kwOf groups * P.n) (catL (P.F * P.c) ((e.flatten.flatten).map fun x : Pr => pr x % (2 ^ (46 * P.F) - 1)))
      (fun D => dg (waveAt2 groups (D / P.n)).1 (waveAt2 groups (D / P.n)).2 (D % P.n)) := by
  obtain ⟨-, hB, -⟩ := h0 groups
  have hF := hP.F_pos
  have hc := hP.c_pos
  have hnc := hP.nc_pos
  have hmap : e.map List.length = groups.map List.length :=
    map_len_eq e groups (heL.trans hg.symm) fun p hp => (hlen p (by omega)).1
  have hws : e.flatten.length = kwOf groups := by
    show e.flatten.length = (groups.map List.length).sum
    rw [flatten_length, hmap]
  have hslot : ∀ p, ((e.take p).map List.length).sum = slot0 groups p := fun p => by
    show ((e.take p).map List.length).sum = ((groups.take p).map List.length).sum
    rw [map_takeW, map_takeW, hmap]
  have hwave : ∀ σ < kwOf groups, e.flatten.getD σ [] = (e.getD (waveAt2 groups σ).1 []).getD (waveAt2 groups σ).2 [] := by
    intro σ hσ
    obtain ⟨h1, h2, h3⟩ := hB σ hσ
    have hp5 : (waveAt2 groups σ).1 < 5 := by omega
    have h4 : (waveAt2 groups σ).2 < (e.getD (waveAt2 groups σ).1 []).length := by
      rw [(hlen (waveAt2 groups σ).1 hp5).1]
      exact h2
    have h5 := flatten_getD ([] : List Pr) e (waveAt2 groups σ).1 (waveAt2 groups σ).2 h4
    rw [hslot, h3] at h5
    exact h5
  have hwl : ∀ σ < e.flatten.length, (e.flatten.getD σ []).length = P.nc := by
    intro σ hσ
    rw [hws] at hσ
    obtain ⟨h1, h2, h3⟩ := hB σ hσ
    have hp5 : (waveAt2 groups σ).1 < 5 := by omega
    rw [hwave σ hσ]
    exact (hlen (waveAt2 groups σ).1 hp5).2 (waveAt2 groups σ).2 h2
  have hchunk : ∀ σ < kwOf groups, ∀ z < P.nc, e.flatten.flatten.getD (P.nc * σ + z) (⟨0, 0⟩ : Pr) =
      ((e.getD (waveAt2 groups σ).1 []).getD (waveAt2 groups σ).2 []).getD z ⟨0, 0⟩ := by
    intro σ hσ z hz
    have hσ' : σ < e.flatten.length := by rw [hws]; exact hσ
    have h4 : z < (e.flatten.getD σ []).length := by rw [hwl σ hσ']; exact hz
    have h5 := flatten_getD (⟨0, 0⟩ : Pr) e.flatten σ z h4
    rw [take_sum_const P.nc e.flatten hwl σ hσ'.le, hwave σ hσ] at h5
    exact h5
  have hfl : e.flatten.flatten.length = P.nc * kwOf groups := by rw [flatten_len_const P.nc e.flatten hwl, hws]
  obtain ⟨cl, hcl⟩ : ∃ cl : List ℕ, cl = (e.flatten.flatten).map fun x : Pr => pr x % (2 ^ (46 * P.F) - 1) := ⟨_, rfl⟩
  rw [← hcl]
  have hll : cl.length = P.nc * kwOf groups := by rw [hcl, List.length_map, hfl]
  have H : ∀ t < cl.length, IsPack P.F P.c (cl.getD t 0)
      (fun s => dg (waveAt2 groups ((P.c * t + s) / P.n)).1 (waveAt2 groups ((P.c * t + s) / P.n)).2 ((P.c * t + s) % P.n)) := by
    intro t ht
    rw [hll] at ht
    have hσ : t / P.nc < kwOf groups := (Nat.div_lt_iff_lt_mul hnc).2 (by rw [mul_comm]; exact ht)
    have hz : t % P.nc < P.nc := Nat.mod_lt _ hnc
    have ht' : t = P.nc * (t / P.nc) + t % P.nc := (Nat.div_add_mod t P.nc).symm
    obtain ⟨h1, h2, h3⟩ := hB (t / P.nc) hσ
    have hp5 : (waveAt2 groups (t / P.nc)).1 < 5 := by omega
    have h6 := hchunk (t / P.nc) hσ (t % P.nc) hz
    rw [← ht'] at h6
    have e1 : cl.getD t 0 =
        pr (((e.getD (waveAt2 groups (t / P.nc)).1 []).getD (waveAt2 groups (t / P.nc)).2 []).getD (t % P.nc) ⟨0, 0⟩) % (2 ^ (46 * P.F) - 1) := by
      rw [hcl, getD_mapW (fun x : Pr => pr x % (2 ^ (46 * P.F) - 1)) (⟨0, 0⟩ : Pr) 0 e.flatten.flatten t (by rw [hfl]; exact ht), h6]
    rw [e1]
    have hj : ∀ i < P.c, P.c * (t % P.nc) + i < P.n := fun i hi => by
      have a1 : P.c * (t % P.nc) + P.c ≤ P.c * P.nc := by
        calc P.c * (t % P.nc) + P.c = P.c * (t % P.nc + 1) := by ring
          _ ≤ P.c * P.nc := Nat.mul_le_mul_left _ hz
      show _ < P.c * P.nc
      omega
    have hpk' := hpk (waveAt2 groups (t / P.nc)).1 hp5 (waveAt2 groups (t / P.nc)).2 h2 (t % P.nc) hz
    have hc1 := IsPack.compress (F := P.F) (c := P.c) (s := 46) hF hpk'
      (fun i hi => (hbd (waveAt2 groups (t / P.nc)).1 hp5 (waveAt2 groups (t / P.nc)).2 h2 (P.c * (t % P.nc) + i) (hj i hi)).1)
      (fun i hi => (hbd (waveAt2 groups (t / P.nc)).1 hp5 (waveAt2 groups (t / P.nc)).2 h2 (P.c * (t % P.nc) + i) (hj i hi)).2)
      (by have := hP.c_hi; omega)
    refine hc1.congr fun s hs => ?_
    have d0 : (P.c * t + s) / P.c = t := by rw [Nat.mul_add_div hc, Nat.div_eq_of_lt hs, add_zero]
    have d1 : (P.c * t + s) / P.n = t / P.nc := by
      show (P.c * t + s) / (P.c * P.nc) = t / P.nc
      rw [← Nat.div_div_eq_div_mul, d0]
    have d2 : (P.c * t + s) % P.n = P.c * (t % P.nc) + s := by
      have a1 := Nat.div_add_mod (P.c * t + s) P.n
      rw [d1] at a1
      have a2 : P.n * (t / P.nc) = P.c * (P.nc * (t / P.nc)) := by
        show P.c * P.nc * (t / P.nc) = _
        ring
      have a3 : P.c * t = P.c * (P.nc * (t / P.nc)) + P.c * (t % P.nc) := by rw [← mul_add, Nat.div_add_mod]
      omega
    show dg _ _ _ = dg _ _ _
    rw [d1, d2]
  have fin := catL_pack (w := P.F) (c := P.c)
    (f := fun D => dg (waveAt2 groups (D / P.n)).1 (waveAt2 groups (D / P.n)).2 (D % P.n)) cl H
  rw [hll] at fin
  have en : kwOf groups * P.n = P.c * (P.nc * kwOf groups) := by
    show kwOf groups * (P.c * P.nc) = _
    ring
  rw [en]
  exact fin

end MulW

/-- **The product through the bits.** -/
theorem mulWStmt : MulWStmt := by
  intro P kw m x x' y y' u u' v v' hP hm hx hx' hy hy' hbd
  have hF := hP.F_pos
  have hmF : (2 : ℕ) ^ m ≤ 2 ^ P.F := Nat.pow_le_pow_right (by norm_num) hm
  have hx1 : x = ∑ i ∈ Finset.range (2 * kw * P.n), (u i).toNat * 2 ^ (P.F * i) := hx.nat_form fun i hi => (hbd i hi).1
  have hx1' : x' = ∑ i ∈ Finset.range (2 * kw * P.n), (u' i).toNat * 2 ^ (P.F * i) := hx'.nat_form fun i hi => (hbd i hi).2.2.1
  have hy1 : y = ∑ i ∈ Finset.range (2 * kw * P.n), (v i).toNat * 2 ^ (P.F * i) := hy.nat_form fun i hi => (hbd i hi).2.2.2.2.1
  have hy1' : y' = ∑ i ∈ Finset.range (2 * kw * P.n), (v' i).toNat * 2 ^ (P.F * i) := hy'.nat_form fun i hi => (hbd i hi).2.2.2.2.2.2.1
  have ha : ∀ i < 2 * kw * P.n, (u i).toNat < 2 ^ P.F := fun i hi => IsPack.toNat_lt (hbd i hi).2.1
  have ha' : ∀ i < 2 * kw * P.n, (u' i).toNat < 2 ^ P.F := fun i hi => IsPack.toNat_lt (hbd i hi).2.2.2.1
  have hd : ∀ i < 2 * kw * P.n, (v i).toNat < 2 ^ m := fun i hi => IsPack.toNat_lt (hbd i hi).2.2.2.2.2.1
  have hd' : ∀ i < 2 * kw * P.n, (v' i).toNat < 2 ^ m := fun i hi => IsPack.toNat_lt (hbd i hi).2.2.2.2.2.2.2.1
  have hdF : ∀ i < 2 * kw * P.n, (v i).toNat < 2 ^ P.F := fun i hi => lt_of_lt_of_le (hd i hi) hmF
  have hdF' : ∀ i < 2 * kw * P.n, (v' i).toNat < 2 ^ P.F := fun i hi => lt_of_lt_of_le (hd' i hi) hmF
  have e0 : mulW x x' (mapL (fun b : ℕ => Pr.mk (maskOf (conW P kw) y b) (maskOf (conW P kw) y' b)) (downL m)) =
      ∑ b ∈ Finset.range m, 2 ^ b * ((x &&& maskOf (conW P kw) y b) + (x' &&& maskOf (conW P kw) y' b)) :=
    (MulW.mulA_down x x' (fun b : ℕ => Pr.mk (maskOf (conW P kw) y b) (maskOf (conW P kw) y' b)) m 0).trans (by simp only [zero_mul, zero_add])
  have key : ∑ b ∈ Finset.range m, 2 ^ b * ((x &&& maskOf (conW P kw) y b) + (x' &&& maskOf (conW P kw) y' b)) =
      ∑ i ∈ Finset.range (2 * kw * P.n), ((u i).toNat * (v i).toNat + (u' i).toNat * (v' i).toNat) * 2 ^ (P.F * i) := by
    calc ∑ b ∈ Finset.range m, 2 ^ b * ((x &&& maskOf (conW P kw) y b) + (x' &&& maskOf (conW P kw) y' b))
        = ∑ b ∈ Finset.range m, ∑ i ∈ Finset.range (2 * kw * P.n),
            (2 ^ b * ((u i).toNat * ((v i).toNat / 2 ^ b % 2)) + 2 ^ b * ((u' i).toNat * ((v' i).toNat / 2 ^ b % 2))) * 2 ^ (P.F * i) := by
          refine Finset.sum_congr rfl fun b hb' => ?_
          have hbF : b < P.F := lt_of_lt_of_le (Finset.mem_range.1 hb') hm
          have e1 : x &&& maskOf (conW P kw) y b =
              ∑ i ∈ Finset.range (2 * kw * P.n), (u i).toNat * ((v i).toNat / 2 ^ b % 2) * 2 ^ (P.F * i) := by
            rw [hx1, hy1]
            exact MulW.and_mask_sum P hF kw (fun i => (u i).toNat) (fun i => (v i).toNat) ha hdF b hbF
          have e2 : x' &&& maskOf (conW P kw) y' b =
              ∑ i ∈ Finset.range (2 * kw * P.n), (u' i).toNat * ((v' i).toNat / 2 ^ b % 2) * 2 ^ (P.F * i) := by
            rw [hx1', hy1']
            exact MulW.and_mask_sum P hF kw (fun i => (u' i).toNat) (fun i => (v' i).toNat) ha' hdF' b hbF
          rw [e1, e2, ← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i ∈ Finset.range (2 * kw * P.n), ∑ b ∈ Finset.range m,
            (2 ^ b * ((u i).toNat * ((v i).toNat / 2 ^ b % 2)) + 2 ^ b * ((u' i).toNat * ((v' i).toNat / 2 ^ b % 2))) * 2 ^ (P.F * i) := Finset.sum_comm
      _ = ∑ i ∈ Finset.range (2 * kw * P.n), ((u i).toNat * (v i).toNat + (u' i).toNat * (v' i).toNat) * 2 ^ (P.F * i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' := Finset.mem_range.1 hi
          rw [← Finset.sum_mul, Finset.sum_add_distrib, MulW.mul_bits m _ _ (hd i hi'), MulW.mul_bits m _ _ (hd' i hi')]
  rw [e0, key]
  refine (natsum_pack P.F (2 * kw * P.n) (fun i => (u i).toNat * (v i).toNat + (u' i).toNat * (v' i).toNat)).congr fun i hi => ?_
  obtain ⟨a1, -, a3, -, a5, -, a7, -, -⟩ := hbd i hi
  show (((u i).toNat * (v i).toNat + (u' i).toNat * (v' i).toNat : ℕ) : ℤ) = u i * v i + u' i * v' i
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Int.toNat_of_nonneg a1, Int.toNat_of_nonneg a3, Int.toNat_of_nonneg a5, Int.toNat_of_nonneg a7]

/-- **`E99Hoop/Cert`'s table of `E`, wide.** -/
theorem denseEStmt (h0 : SlotStmt) : DenseEStmt := by
  intro P groups e ed hP hg hT hBd
  obtain ⟨heL, hE⟩ := hT
  have hse : P.se + 2 ≤ P.F := by have := hP.smse; omega
  constructor
  · rw [MulW.denseE_re]
    exact MulW.dense_pack h0 hP hg e Pr.re (fun p i j => (ed p i j).1 + 2 ^ (P.se + 1)) heL
      (fun p hp => ⟨(hE p hp).1, fun i hi => ((hE p hp).2 i hi).1⟩)
      (fun p hp i hi z hz => (((hE p hp).2 i hi).2 z hz).1)
      (fun p hp i hi j hj => MulW.ebd_digit hse (hBd p hp i hi j hj).1)
  · rw [MulW.denseE_im]
    exact MulW.dense_pack h0 hP hg e Pr.im (fun p i j => (ed p i j).2 + 2 ^ (P.se + 1)) heL
      (fun p hp => ⟨(hE p hp).1, fun i hi => ((hE p hp).2 i hi).1⟩)
      (fun p hp i hi z hz => (((hE p hp).2 i hi).2 z hz).2)
      (fun p hp i hi j hj => MulW.ebd_digit hse (hBd p hp i hi j hj).2)

end E99Hoop.Slim.S03
