module

public import E99Hoop.Cert.Spec

@[expose] public section

/-!
# Packs: the arithmetic of rows of digits (push PAIRCERT, helper A)

`IsPack w n x f`: `x = Σ_(i<n) f i·2^(w i)`. Lists of the kernel are Mathlib's; sums, differences, masks (`pick`), products (`mul`), compression (`compress`),
chunks (`chunk`, `drop`), concatenation (`catL_pack`, `append`), nested rows (`nest`), tests of the top bits (`top_test`); the fields of `P.con`.
-/

set_option autoImplicit false

namespace E99Hoop.PairCert

/- ### Lists -/

theorem mapL_eq {α β : Type} (f : α → β) (l : List α) : mapL f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => show f a :: mapL f l = _; rw [ih]; rfl
theorem zipL_eq {α β γ : Type} (f : α → β → γ) (l : List α) (m : List β) : zipL f l m = List.zipWith f l m := by
  induction l generalizing m with
  | nil => cases m <;> rfl
  | cons a l ih =>
    cases m with
    | nil => rfl
    | cons b m => show f a b :: zipL f l m = _; rw [ih]; rfl
theorem sumL_eq (l : List ℕ) : sumL l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => show a + sumL l = _; rw [ih, List.sum_cons]
theorem allL_eq {α : Type} (f : α → Bool) (l : List α) : allL f l = l.all f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show @Bool.rec (fun _ => Bool) false (allL f l) (f a) = _
    rw [ih, List.all_cons]
    cases f a <;> rfl
theorem nthL_eq {α : Type} (d : α) (l : List α) (i : ℕ) : nthL d l i = l.getD i d := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => show nthL d l i = _; rw [ih]; rfl
theorem dropL_eq {α : Type} (l : List α) (i : ℕ) : dropL l i = l.drop i := by
  induction i generalizing l with
  | zero => rfl
  | succ i ih =>
    cases l with
    | nil => show dropL [] i = _; rw [ih]; simp
    | cons a l => show dropL l i = _; rw [ih]; rfl
theorem takeL_eq {α : Type} (l : List α) (i : ℕ) : takeL l i = l.take i := by
  induction i generalizing l with
  | zero => rfl
  | succ i ih =>
    cases l with
    | nil => rfl
    | cons a l => show a :: takeL l i = _; rw [ih]; rfl
theorem appL_eq {α : Type} (l m : List α) : appL l m = l ++ m := by
  induction l with
  | nil => rfl
  | cons a l ih => show a :: appL l m = _; rw [ih]; rfl
theorem rotL_eq {α : Type} (l : List α) (i : ℕ) : rotL l i = l.drop i ++ l.take i := by
  show appL (dropL l i) (takeL l i) = _
  rw [appL_eq, dropL_eq, takeL_eq]
theorem iota_eq (k n : ℕ) : iota k n = List.range' k n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => show k :: iota (k + 1) n = _; rw [ih]; rfl
theorem copies_eq {α : Type} (a : α) (n : ℕ) : copies a n = List.replicate n a := by
  induction n with
  | zero => rfl
  | succ n ih => show a :: copies a n = _; rw [ih]; rfl
theorem catL_nil (w : ℕ) : catL w [] = 0 := rfl
theorem catL_cons (w a : ℕ) (l : List ℕ) : catL w (a :: l) = a + catL w l * 2 ^ w := by
  show a + (catL w l) <<< w = _
  rw [Nat.shiftLeft_eq]
theorem catL_append (w : ℕ) (l m : List ℕ) : catL w (l ++ m) = catL w l + catL w m * 2 ^ (w * l.length) := by
  induction l with
  | nil => simp [catL_nil]
  | cons a l ih =>
    rw [List.cons_append, catL_cons, ih, catL_cons, List.length_cons, mul_add, pow_add]
    ring

/-- The entry `i` of a row turned by `q`. -/
theorem getD_rotL {α : Type} (d : α) (l : List α) (q i : ℕ) (hq : q ≤ l.length) (hi : i < l.length) :
    (rotL l q).getD i d = l.getD ((i + q) % l.length) d := by
  rw [rotL_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_drop]
  by_cases h : i < l.length - q
  · rw [if_pos h, List.getElem?_drop, Nat.mod_eq_of_lt (by omega), Nat.add_comm q i]
  · have h2 : (i + q) % l.length = i - (l.length - q) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [if_neg h, List.getElem?_take, if_pos (by omega), h2]

/- ### Packs -/

theorem natsum_lt {w : ℕ} (d : ℕ → ℕ) (n : ℕ) (hd : ∀ i < n, d i < 2 ^ w) : ∑ i ∈ Finset.range n, d i * 2 ^ (w * i) < 2 ^ (w * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih fun i hi => hd i (by omega)
    have h2 : (d n + 1) * 2 ^ (w * n) ≤ 2 ^ w * 2 ^ (w * n) := Nat.mul_le_mul_right _ (hd n (by omega))
    rw [Finset.sum_range_succ, mul_add, mul_one, pow_add, mul_comm (2 ^ (w * n)) (2 ^ w)]
    rw [add_mul] at h2
    omega

theorem natsum_bit {w : ℕ} (hw : 0 < w) (d : ℕ → ℕ) (n : ℕ) (hd : ∀ i < n, d i < 2 ^ w) (b : ℕ) :
    (∑ i ∈ Finset.range n, d i * 2 ^ (w * i)).testBit b = (decide (b / w < n) && (d (b / w)).testBit (b % w)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih fun i hi => hd i (by omega)
    have h2 := natsum_lt d n fun i hi => hd i (by omega)
    rw [Finset.sum_range_succ, add_comm, mul_comm (d n), Nat.testBit_two_pow_mul_add _ h2, h1]
    have h3 : b < w * n ↔ b / w < n := by rw [Nat.div_lt_iff_lt_mul hw, mul_comm]
    have h4 := Nat.div_add_mod b w
    by_cases h : b < w * n
    · rw [if_pos h]
      have h5 := h3.1 h
      simp [h5, Nat.lt_succ_of_lt h5]
    · rw [if_neg h]
      have h5 : ¬ b / w < n := fun h' => h (h3.2 h')
      by_cases h6 : b / w = n
      · rw [h6] at h4 ⊢
        have h7 : b - w * n = b % w := by omega
        simp [h7]
      · have h8 : ¬ b / w < n + 1 := by omega
        have h9 : w * (n + 1) ≤ w * (b / w) := Nat.mul_le_mul_left _ (by omega)
        have h10 : w ≤ b - w * n := by rw [mul_add] at h9; omega
        have h11 : (d n).testBit (b - w * n) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (hd n (by omega)) (Nat.pow_le_pow_right (by norm_num) h10))
        simp [h8, h11]

theorem natsum_pack (w n : ℕ) (d : ℕ → ℕ) : IsPack w n (∑ i ∈ Finset.range n, d i * 2 ^ (w * i)) (fun i => (d i : ℤ)) := by
  unfold IsPack; push_cast; rfl

theorem sum_range_split (n m : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (n + m), f i = ∑ i ∈ Finset.range n, f i + ∑ i ∈ Finset.range m, f (n + i) := by
  induction m with
  | zero => simp
  | succ m ih => rw [← add_assoc, Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

theorem sum_range_mul (s b : ℕ) (f : ℕ → ℤ) :
    ∑ t ∈ Finset.range (s * b), f t = ∑ j ∈ Finset.range b, ∑ i ∈ Finset.range s, f (s * j + i) := by
  induction b with
  | zero => simp
  | succ b ih => rw [mul_add, mul_one, sum_range_split, ih, Finset.sum_range_succ]

theorem rep_eq (w k : ℕ) : rep w k = (2 ^ (w * k) - 1) / (2 ^ w - 1) := rfl

/-- `rep w k` has all digits 1. -/
theorem rep_pack {w : ℕ} (hw : 0 < w) (k : ℕ) : IsPack w k (rep w k) (fun _ => 1) := by
  have h1 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have h : rep w k = ∑ i ∈ Finset.range k, 1 * 2 ^ (w * i) := by
    rw [rep_eq, pow_mul, ← Nat.geomSum_eq h1]
    exact Finset.sum_congr rfl fun i _ => by rw [pow_mul, one_mul]
  rw [h]
  exact natsum_pack w k fun _ => 1
/-- `a·rep w k` has all digits `a`. -/
theorem const_pack {w : ℕ} (hw : 0 < w) (k a : ℕ) : IsPack w k (a * rep w k) (fun _ => (a : ℤ)) := by
  have h := rep_pack hw k
  unfold IsPack at h ⊢
  push_cast
  rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem zero_pack (w n : ℕ) : IsPack w n 0 (fun _ => 0) := by
  simp [IsPack]

namespace IsPack

variable {w n x y : ℕ} {f g : ℕ → ℤ}

theorem congr (h : IsPack w n x f) (hfg : ∀ i < n, f i = g i) : IsPack w n x g := by
  unfold IsPack at h ⊢
  rw [h]
  exact Finset.sum_congr rfl fun i hi => by rw [hfg i (Finset.mem_range.1 hi)]
theorem add (h : IsPack w n x f) (h' : IsPack w n y g) : IsPack w n (x + y) (fun i => f i + g i) := by
  unfold IsPack at h h' ⊢
  push_cast
  rw [h, h', ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem smul (a : ℕ) (h : IsPack w n x f) : IsPack w n (a * x) (fun i => (a : ℤ) * f i) := by
  unfold IsPack at h ⊢
  push_cast
  rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem sub_of_le (h : IsPack w n x f) (h' : IsPack w n y g) (hd : y ≤ x) : IsPack w n (x - y) (fun i => f i - g i) := by
  unfold IsPack at h h' ⊢
  rw [Nat.cast_sub hd, h, h', ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The difference, when no digit of it is negative. -/
theorem sub (h : IsPack w n x f) (h' : IsPack w n y g) (hd : ∀ i < n, g i ≤ f i) : IsPack w n (x - y) (fun i => f i - g i) := by
  refine h.sub_of_le h' ?_
  unfold IsPack at h h'
  have : (y : ℤ) ≤ x := by
    rw [h, h']
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hd i (Finset.mem_range.1 hi)) (by positivity)
  exact_mod_cast this
/-- The number is determined by the digits. -/
theorem unique (h : IsPack w n x f) (h' : IsPack w n y f) : x = y := by
  unfold IsPack at h h'
  exact_mod_cast h.trans h'.symm
theorem nat_form (h : IsPack w n x f) (h0 : ∀ i < n, 0 ≤ f i) : x = ∑ i ∈ Finset.range n, (f i).toNat * 2 ^ (w * i) :=
  h.unique ((natsum_pack w n fun i => (f i).toNat).congr fun i hi => Int.toNat_of_nonneg (h0 i hi))

theorem toNat_lt {k : ℕ} {z : ℤ} (h1 : z < 2 ^ k) : z.toNat < 2 ^ k := by
  have h2 : (0 : ℤ) < 2 ^ k := by positivity
  have h3 : ((2 ^ k : ℕ) : ℤ) = 2 ^ k := by push_cast; rfl
  omega

theorem testBit (hw : 0 < w) (h : IsPack w n x f) (h0 : ∀ i < n, 0 ≤ f i) (h1 : ∀ i < n, f i < 2 ^ w) (b : ℕ) :
    x.testBit b = (decide (b / w < n) && (f (b / w)).toNat.testBit (b % w)) := by
  rw [h.nat_form h0]
  exact natsum_bit hw _ n (fun i hi => toNat_lt (h1 i hi)) b

/-- Fewer places, when the digits left out are 0. -/
theorem trunc {m : ℕ} (h : IsPack w m x f) (hn : n ≤ m) (hz : ∀ i, n ≤ i → i < m → f i = 0) : IsPack w n x f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold IsPack at h ⊢
  rw [h, sum_range_split, Finset.sum_eq_zero (s := Finset.range k), add_zero]
  intro i hi
  rw [hz (n + i) (by omega) (by have := Finset.mem_range.1 hi; omega), zero_mul]

theorem lt (h : IsPack w n x f) (h0 : ∀ i < n, 0 ≤ f i) (h1 : ∀ i < n, f i < 2 ^ w) : x < 2 ^ (w * n) := by
  rw [h.nat_form h0]
  exact natsum_lt _ n fun i hi => toNat_lt (h1 i hi)
/-- The ordinary digits. -/
theorem digit (h : IsPack w n x f) (h0 : ∀ i < n, 0 ≤ f i) (h1 : ∀ i < n, f i < 2 ^ w) {i : ℕ} (hi : i < n) :
    ((x / 2 ^ (w * i) % 2 ^ w : ℕ) : ℤ) = f i := by
  have hx := h.nat_form h0
  have hd : ∀ i < n, (f i).toNat < 2 ^ w := fun i hi => toNat_lt (h1 i hi)
  have key : x / 2 ^ (w * i) % 2 ^ w = (f i).toNat := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hi
    have hs : x = ∑ j ∈ Finset.range i, (f j).toNat * 2 ^ (w * j) +
        2 ^ (w * i) * ((f i).toNat + 2 ^ w * ∑ j ∈ Finset.range m, (f (i + 1 + j)).toNat * 2 ^ (w * j)) := by
      rw [hx, hm, show i + m + 1 = (i + 1) + m by ring]
      have h3 := sum_range_split (i + 1) m fun j => (((f j).toNat * 2 ^ (w * j) : ℕ) : ℤ)
      have h4 : ∑ j ∈ Finset.range (i + 1 + m), (f j).toNat * 2 ^ (w * j) =
          ∑ j ∈ Finset.range (i + 1), (f j).toNat * 2 ^ (w * j) + ∑ j ∈ Finset.range m, (f (i + 1 + j)).toNat * 2 ^ (w * (i + 1 + j)) := by
        exact_mod_cast h3
      rw [h4, Finset.sum_range_succ, add_assoc, mul_add, Finset.mul_sum, Finset.mul_sum, mul_comm ((f i).toNat)]
      congr 2
      exact Finset.sum_congr rfl fun j _ => by rw [mul_add, mul_add, pow_add, pow_add, mul_one]; ring
    rw [hs, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (natsum_lt _ i fun j hj => hd j (by omega)), zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd i hi)]
  rw [key, Int.toNat_of_nonneg (h0 i hi)]
/-- More places, with digits 0. -/
theorem pad (h : IsPack w n x f) {m : ℕ} (hm : n ≤ m) : IsPack w m x (fun i => if i < n then f i else 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold IsPack at h ⊢
  rw [h, sum_range_split, Finset.sum_eq_zero (s := Finset.range k), add_zero]
  · exact Finset.sum_congr rfl fun i hi => by beta_reduce; rw [if_pos (Finset.mem_range.1 hi)]
  · intro i _
    beta_reduce
    rw [if_neg (by omega), zero_mul]
/-- Two rows one after the other. -/
theorem append (h : IsPack w n x f) {m : ℕ} (h' : IsPack w m y g) : IsPack w (n + m) (x + y * 2 ^ (w * n)) (fun i => if i < n then f i else g (i - n)) := by
  unfold IsPack at h h' ⊢
  push_cast
  rw [h, h', sum_range_split, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.1 hi)]
  · exact Finset.sum_congr rfl fun i _ => by rw [if_neg (by omega), Nat.add_sub_cancel_left, mul_add, pow_add]; ring
theorem _root_.E99Hoop.PairCert.top_pack' {w b : ℕ} (hw : 0 < w) (hb : b < 2 ^ w) (c : ℕ) :
    IsPack w (c + 1) (2 ^ (w * c) - b * rep w c) (fun t => if t < c then -(b : ℤ) else 1) := by
  have h1 := const_pack hw c b
  have h2 : b * rep w c < 2 ^ (w * c) := h1.lt (fun _ _ => by positivity) fun _ _ => by exact_mod_cast hb
  unfold IsPack at h1 ⊢
  rw [Nat.cast_sub h2.le, h1, Finset.sum_range_succ]
  beta_reduce
  rw [if_neg (lt_irrefl c)]
  have h3 : ∑ i ∈ Finset.range c, (if i < c then -(b : ℤ) else 1) * 2 ^ (w * i) = -∑ i ∈ Finset.range c, (b : ℤ) * 2 ^ (w * i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.1 hi)]; ring
  rw [h3]
  push_cast
  ring

/-- A dense row made *signed with a last digit 1*. -/
theorem signed {c b : ℕ} (hw : 0 < w) (hb : b < 2 ^ w) (h : IsPack w c x f) :
    IsPack w (c + 1) (x + (2 ^ (w * c) - b * rep w c)) (fun t => if t < c then f t - b else 1) := by
  refine ((h.pad (Nat.le_succ c)).add (top_pack' hw hb c)).congr fun i hi => ?_
  by_cases hi' : i < c
  · simp only [if_pos hi']; ring
  · simp only [if_neg hi']; ring

/-- **Pick:** every `k`-th digit, bits `s … s + m - 1` of it. `k = 1`: a mask on every digit. -/
theorem pick {F N k c s m : ℕ} (hF : 0 < F) (hk : 0 < k) (h : IsPack F N x f) (h0 : ∀ i < N, 0 ≤ f i) (h1 : ∀ i < N, f i < 2 ^ F) (hc : k * (c - 1) < N)
    (hs : s + m ≤ F) (hd : ∀ i < c, f (k * i) < 2 ^ (s + m)) :
    IsPack (k * F) c ((x >>> s) &&& ((2 ^ m - 1) * rep (k * F) c)) (fun i => f (k * i) / 2 ^ s) := by
  have hkF : 0 < k * F := Nat.mul_pos hk hF
  have hki : ∀ i < c, k * i < N := fun i hi => lt_of_le_of_lt (Nat.mul_le_mul_left k (by omega)) hc
  have hmF : m ≤ k * F := le_trans (by omega) (Nat.le_mul_of_pos_left F hk)
  have hsm : ∀ i < c, f (k * i) / 2 ^ s < 2 ^ m := fun i hi => by
    apply Int.ediv_lt_of_lt_mul (by positivity)
    rw [← pow_add, add_comm m s]
    exact hd i hi
  have hs0 : ∀ i < c, 0 ≤ f (k * i) / 2 ^ s := fun i hi => Int.ediv_nonneg (h0 _ (hki i hi)) (by positivity)
  have hP := natsum_pack (k * F) c fun i => (f (k * i) / 2 ^ s).toNat
  have hE : (x >>> s) &&& ((2 ^ m - 1) * rep (k * F) c) = ∑ i ∈ Finset.range c, (f (k * i) / 2 ^ s).toNat * 2 ^ (k * F * i) := by
    apply Nat.eq_of_testBit_eq
    intro b
    have hmm : (2 ^ m - 1 : ℕ) < 2 ^ (k * F) := lt_of_lt_of_le (Nat.sub_lt (by positivity) one_pos) (Nat.pow_le_pow_right (by norm_num) hmF)
    rw [Nat.testBit_and, Nat.testBit_shiftRight, h.testBit hF h0 h1,
      (const_pack hkF c (2 ^ m - 1)).testBit hkF (fun _ _ => by positivity) (fun _ _ => by exact_mod_cast hmm),
      natsum_bit hkF _ c fun i hi => toNat_lt (lt_of_lt_of_le (hsm i hi) (pow_le_pow_right₀ (by norm_num) hmF))]
    by_cases hb : b / (k * F) < c
    · have h4 := Nat.div_add_mod b (k * F)
      set i := b / (k * F)
      set r := b % (k * F)
      have h5 : (f (k * i) / 2 ^ s).toNat = (f (k * i)).toNat / 2 ^ s := by
        obtain ⟨d, hd'⟩ := Int.eq_ofNat_of_zero_le (h0 _ (hki i hb))
        rw [hd']
        have : ((d : ℤ) / 2 ^ s) = ((d / 2 ^ s : ℕ) : ℤ) := by push_cast; rfl
        rw [this, Int.toNat_natCast, Int.toNat_natCast]
      rw [Int.toNat_natCast, Nat.testBit_two_pow_sub_one]
      by_cases hr : r < m
      · have h6 : s + b = F * (k * i) + (s + r) := by rw [← h4]; ring
        have h7 : (s + b) / F = k * i := by rw [h6, Nat.mul_add_div hF, Nat.div_eq_of_lt (by omega), add_zero]
        have h8 : (s + b) % F = s + r := by rw [h6, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [h7, h8, h5, Nat.testBit_div_two_pow]
        simp [hb, hr, hki i hb, Nat.add_comm]
      · have h9 : (f (k * i) / 2 ^ s).toNat.testBit r = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (toNat_lt (hsm i hb)) (Nat.pow_le_pow_right (by norm_num) (by omega)))
        rw [h9]
        simp [hr]
    · simp [hb]
  rw [hE]
  exact hP.congr fun i hi => Int.toNat_of_nonneg (hs0 i hi)
/-- A mask on every digit (`k = 1` of `pick`). -/
theorem mask {F c s m : ℕ} (hF : 0 < F) (h : IsPack F c x f) (h0 : ∀ i < c, 0 ≤ f i) (h1 : ∀ i < c, f i < 2 ^ F)
    (hs : s + m ≤ F) (hd : ∀ i < c, f i < 2 ^ (s + m)) :
    IsPack F c ((x >>> s) &&& ((2 ^ m - 1) * rep F c)) (fun i => f i / 2 ^ s) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have : rep F 0 = 0 := by simp [rep_eq]
    simp [this, IsPack]
  · have h2 := pick (k := 1) hF one_pos h h0 h1 (c := c) (by omega) hs fun i hi => by rw [one_mul]; exact hd i hi
    simpa only [one_mul] using h2

/-- **Product** of a dense row of `a` digits and a row of `b` digits with step `s ≥ a`. -/
theorem mul {F a b s : ℕ} {u v : ℕ → ℤ} (h : IsPack F a x u) (h' : IsPack (s * F) b y v) (hs : a ≤ s) (hs0 : 0 < s) :
    IsPack F (s * b) (x * y) (fun t => if t % s < a then u (t % s) * v (t / s) else 0) := by
  unfold IsPack at h h' ⊢
  push_cast
  rw [sum_range_mul, h', Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [sum_range_split, Finset.sum_eq_zero (s := Finset.range r), add_zero, h, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    have e1 : ((a + r) * j + i) % (a + r) = i := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have e2 : ((a + r) * j + i) / (a + r) = j := by rw [Nat.mul_add_div hs0, Nat.div_eq_of_lt (by omega), add_zero]
    rw [e1, e2, if_pos hi, show F * ((a + r) * j + i) = F * i + (a + r) * F * j by ring, pow_add]
    ring
  · intro i hi
    have hi := Finset.mem_range.1 hi
    have e1 : ((a + r) * j + (a + i)) % (a + r) = a + i := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [e1, if_neg (by omega), zero_mul]
/-- The product of rows of `c + 1` digits, `c < s`, up to the last place `(s + 1) c`. -/
theorem mulc {F c s : ℕ} {u v : ℕ → ℤ} (h : IsPack F (c + 1) x u) (h' : IsPack (s * F) (c + 1) y v) (hs : c < s) :
    IsPack F ((s + 1) * c + 1) (x * y) (fun t => if t % s ≤ c then u (t % s) * v (t / s) else 0) := by
  have h1 := mul h h' (s := s) (by omega) (by omega)
  refine (h1.congr (g := fun t => if t % s ≤ c then u (t % s) * v (t / s) else 0) fun i _ => ?_).trunc ?_ ?_
  · by_cases hi : i % s ≤ c
    · simp only [if_pos hi, if_pos (Nat.lt_succ_of_le hi)]
    · simp only [if_neg hi, if_neg (fun h' => hi (Nat.le_of_lt_succ h'))]
  · have : (s + 1) * c + 1 = s * c + (c + 1) := by ring
    rw [this, mul_add, mul_one]
    omega
  · intro i h2 h3
    have h4 : i = s * c + (i - s * c) := by
      have : (s + 1) * c = s * c + c := by ring
      omega
    have h5 : i - s * c < s := by rw [mul_add, mul_one] at h3; omega
    have h6 : i % s = i - s * c := by
      conv_lhs => rw [h4]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h5]
    have h7 : (s + 1) * c = s * c + c := by ring
    rw [h6, if_neg (by omega)]
/-- **Compress:** from step `s + 1` to step 1. -/
theorem compress {F c s : ℕ} (hF : 0 < F) (h : IsPack ((s + 1) * F) c x f) (h0 : ∀ i < c, 0 ≤ f i) (h1 : ∀ i < c, f i < 2 ^ F) (hs : c < s) :
    IsPack F c (x % (2 ^ (s * F) - 1)) f := by
  have hx := h.nat_form h0
  have hd : ∀ i < c, (f i).toNat < 2 ^ F := fun i hi => toNat_lt (h1 i hi)
  have hy := natsum_lt _ c hd
  set y := ∑ i ∈ Finset.range c, (f i).toNat * 2 ^ (F * i) with hydef
  have hM : y < 2 ^ (s * F) - 1 := by
    have e1 : 2 ^ (F * c) * 2 ≤ 2 ^ (s * F) := by
      rw [← pow_succ]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      calc F * c + 1 ≤ F * c + F := by omega
        _ = (c + 1) * F := by ring
        _ ≤ s * F := Nat.mul_le_mul_right F hs
    omega
  have hone : 2 ^ (s * F) ≡ 1 [MOD 2 ^ (s * F) - 1] := ((Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).2 dvd_rfl).symm
  have hmod : x ≡ y [MOD 2 ^ (s * F) - 1] := by
    rw [hx, hydef]
    clear hx hydef hM hy hd h h0 h1 hs
    induction c with
    | zero => rfl
    | succ c ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      refine ih.add (Nat.ModEq.mul_left _ ?_)
      have e2 : 2 ^ ((s + 1) * F * c) = (2 ^ (s * F)) ^ c * 2 ^ (F * c) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      rw [e2]
      simpa using (hone.pow c).mul_right (2 ^ (F * c))
  have hr : x % (2 ^ (s * F) - 1) = y := by
    rw [show x % (2 ^ (s * F) - 1) = y % (2 ^ (s * F) - 1) from hmod, Nat.mod_eq_of_lt hM]
  rw [hr]
  exact (natsum_pack F c _).congr fun i hi => Int.toNat_of_nonneg (h0 i hi)

theorem split_at (h : IsPack w n x f) (h0 : ∀ i < n, 0 ≤ f i) (h1 : ∀ i < n, f i < 2 ^ w) {s : ℕ} (hs : s ≤ n) :
    ∃ A B : ℕ, x = A + 2 ^ (w * s) * B ∧ A < 2 ^ (w * s) ∧ IsPack w s A f ∧ IsPack w (n - s) B (fun i => f (s + i)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  have hA := (natsum_pack w s fun i => (f i).toNat).congr fun i hi => Int.toNat_of_nonneg (h0 i (by omega))
  have hB := (natsum_pack w k fun i => (f (s + i)).toNat).congr fun i hi => Int.toNat_of_nonneg (h0 (s + i) (by omega))
  refine ⟨_, _, ?_, hA.lt (fun i hi => h0 i (by omega)) (fun i hi => h1 i (by omega)), hA, by rw [Nat.add_sub_cancel_left]; exact hB⟩
  have h2 := (hA.append hB).congr (g := f) fun i hi => by
    by_cases hi' : i < s
    · simp only [if_pos hi']
    · simp only [if_neg hi']; congr 1; omega
  rw [mul_comm (2 ^ (w * s))]
  exact h.unique h2

/-- `x` shifted right by `s` digits. -/
theorem drop (h : IsPack w n x f) (h0 : ∀ i < n, 0 ≤ f i) (h1 : ∀ i < n, f i < 2 ^ w) (s : ℕ) :
    IsPack w (n - s) (x >>> (w * s)) (fun i => f (s + i)) := by
  rw [Nat.shiftRight_eq_div_pow]
  rcases le_total s n with hs | hs
  · obtain ⟨A, B, e, hA, -, hB⟩ := h.split_at h0 h1 hs
    rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hA, zero_add]
    exact hB
  · rw [Nat.div_eq_of_lt (lt_of_lt_of_le (h.lt h0 h1) (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left w hs))), Nat.sub_eq_zero_of_le hs]
    simp [IsPack]
/-- The same with all `n` places kept, 0 at the end. -/
theorem dropz (h : IsPack w n x f) (h0 : ∀ i < n, 0 ≤ f i) (h1 : ∀ i < n, f i < 2 ^ w) (s : ℕ) :
    IsPack w n (x >>> (w * s)) (fun i => if s + i < n then f (s + i) else 0) := by
  refine ((h.drop h0 h1 s).pad (Nat.sub_le n s)).congr fun i _ => ?_
  by_cases hi : s + i < n
  · rw [if_pos hi, if_pos (by omega)]
  · rw [if_neg hi, if_neg (by omega)]
/-- The first `m` digits. -/
theorem take (h : IsPack w n x f) (h0 : ∀ i < n, 0 ≤ f i) (h1 : ∀ i < n, f i < 2 ^ w) {m : ℕ} (hm : m ≤ n) :
    IsPack w m (x &&& (2 ^ (w * m) - 1)) f := by
  obtain ⟨A, B, e, hA, hA', -⟩ := h.split_at h0 h1 hm
  rw [Nat.and_two_pow_sub_one_eq_mod, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hA]
  exact hA'
/-- **Chunk** `z` of `c` digits. -/
theorem chunk {c nc z : ℕ} (h : IsPack w (c * nc) x f) (h0 : ∀ i < c * nc, 0 ≤ f i) (h1 : ∀ i < c * nc, f i < 2 ^ w) (hz : z < nc) :
    IsPack w c ((x >>> (w * c * z)) &&& (2 ^ (w * c) - 1)) (fun l => f (c * z + l)) := by
  have h2 : c * z + c ≤ c * nc := by
    calc c * z + c = c * (z + 1) := by ring
      _ ≤ c * nc := Nat.mul_le_mul_left c hz
  rw [mul_assoc]
  exact (h.drop h0 h1 (c * z)).take (fun i hi => h0 _ (by omega)) (fun i hi => h1 _ (by omega)) (by omega)

/-- **Nest:** a row with step `k` times a dense row of `k` digits. -/
theorem nest {F k c X C : ℕ} (h : IsPack (k * F) c X f) (h' : IsPack F k C g) : IsPack F (k * c) (X * C) (fun D => f (D / k) * g (D % k)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : C = 0 := by simpa [IsPack] using h'
    simp [this, IsPack]
  · rw [mul_comm X C]
    refine (h'.mul h le_rfl hk).congr fun i _ => ?_
    rw [if_pos (Nat.mod_lt i hk), mul_comm]

/-- **Test of the top bits:** if the mask `2^(w-1)·rep w m` survives, every digit is at least `2^(w-1)`. -/
theorem top_test {m : ℕ} (hw : 0 < w) (h : IsPack w n x f) (h0 : ∀ i < n, 0 ≤ f i) (h1 : ∀ i < n, f i < 2 ^ w) (hm : m ≤ n)
    (ht : x &&& (2 ^ (w - 1) * rep w m) = 2 ^ (w - 1) * rep w m) : ∀ i < m, 2 ^ (w - 1) ≤ f i := by
  intro i hi
  have hb : ((2 ^ (w - 1) : ℕ) : ℤ) < 2 ^ w := by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h2 := congrArg (fun z : ℕ => z.testBit (w * i + (w - 1))) ht
  have e1 : (w * i + (w - 1)) / w = i := by rw [Nat.mul_add_div hw, Nat.div_eq_of_lt (by omega), add_zero]
  have e2 : (w * i + (w - 1)) % w = w - 1 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  simp only [Nat.testBit_and] at h2
  rw [(const_pack hw m (2 ^ (w - 1))).testBit hw (fun _ _ => by positivity) (fun _ _ => hb), h.testBit hw h0 h1, e1, e2, Int.toNat_natCast,
    Nat.testBit_two_pow_self] at h2
  have h3 : (f i).toNat.testBit (w - 1) = true := by simpa [hi, lt_of_lt_of_le hi hm] using h2
  have h4 := Nat.ge_two_pow_of_testBit h3
  have h5 := h0 i (by omega)
  have h6 : ((2 ^ (w - 1) : ℕ) : ℤ) ≤ ((f i).toNat : ℤ) := by exact_mod_cast h4
  rw [Int.toNat_of_nonneg h5] at h6
  exact_mod_cast h6

end IsPack

/-- **Concatenate** chunks of `c` digits. -/
theorem catL_pack {w c : ℕ} {f : ℕ → ℤ} (l : List ℕ) (h : ∀ z < l.length, IsPack w c (l.getD z 0) (fun t => f (c * z + t))) :
    IsPack w (c * l.length) (catL (w * c) l) f := by
  induction l generalizing f with
  | nil => simp [IsPack, catL_nil]
  | cons a l ih =>
    have h1 := h 0 (by simp)
    have h2 := ih (f := fun i => f (c + i)) fun z hz => by
      have h3 := h (z + 1) (by simpa using hz)
      rw [List.getD_cons_succ] at h3
      exact h3.congr fun i _ => by congr 1; ring
    rw [catL_cons, List.length_cons, show c * (l.length + 1) = c + c * l.length by ring]
    refine (h1.append h2).congr fun i _ => ?_
    by_cases hi : i < c
    · simp only [if_pos hi]; congr 1; ring
    · simp only [if_neg hi]; congr 1; omega

/-- `2^(w c) - b·rep w c`: the row of `-b` with a last digit 1. -/
theorem top_pack {w b : ℕ} (hw : 0 < w) (hb : b < 2 ^ w) (c : ℕ) : IsPack w (c + 1) (2 ^ (w * c) - b * rep w c) (fun t => if t < c then -(b : ℤ) else 1) := by
  exact top_pack' hw hb c

/- ### The numbers `P.con` -/

namespace Par

variable (P : Par)

theorem con_nn : P.con.nn = P.nn := rfl
theorem con_mm : P.con.mm = P.mm := rfl
theorem con_tau : P.con.tau = P.tau := rfl
theorem con_st : P.con.st = P.st := rfl
theorem con_ff : P.con.ff = P.ff := rfl
theorem con_FF : P.con.FF = P.F := rfl
theorem con_w6 : P.con.w6 = 6 * 2 ^ (3 * P.tau - P.sw) := rfl
theorem con_w2 : P.con.w2 = 2 * 2 ^ (3 * P.tau - P.sw) := rfl
theorem con_c : P.con.c = P.c := rfl
theorem con_nc : P.con.nc = P.nc := rfl
theorem con_nc3 : P.con.nc3 = P.nc / 3 := rfl
theorem con_fc : P.con.fc = P.F * P.c := rfl
theorem con_mc : P.con.mc = 2 ^ (P.F * P.c) - 1 := rfl
theorem con_r1 : P.con.r1 = rep P.F P.c := rfl
theorem con_rn : P.con.rn = rep P.F P.n := rfl
theorem con_su : P.con.su = P.su := rfl
theorem con_b1 : P.con.b1 = 2 ^ (P.su + 1) * rep P.F P.c := rfl
theorem con_topD : P.con.topD = 2 ^ (P.F * P.c) - 2 ^ (P.su + 1) * rep P.F P.c := rfl
theorem con_r46 : P.con.r46 = rep (46 * P.F) P.c := rfl
theorem con_m47 : P.con.m47 = (2 ^ P.F - 1) * rep (47 * P.F) P.c := by
  show (2 ^ (P.F * 1) - 1) * rep (47 * P.F) P.c = _
  rw [mul_one]
theorem con_topS : P.con.topS = 2 ^ (47 * P.F * P.c) - 2 ^ (P.su + 1) * rep (47 * P.F) P.c := by
  show 2 ^ (P.F * (47 * P.c)) - _ = _
  rw [show P.F * (47 * P.c) = 47 * P.F * P.c by ring]; rfl
theorem con_kpD : P.con.kpD = (2 ^ (P.su + 1) * 2 ^ P.su + 2 ^ (P.su - 1)) * rep P.F (48 * P.c + 1) := rfl
theorem con_m48D : P.con.m48D = (2 ^ (P.su + 2) - 1) * rep (48 * P.F) P.c := rfl
theorem con_q47 : P.con.q47 = 2 ^ (47 * P.F) - 1 := by
  show 2 ^ (P.F * 47) - 1 = _
  rw [mul_comm]
theorem con_mU : P.con.mU = (2 ^ (P.su + 2) - 1) * rep P.F P.n := rfl
theorem con_kU : P.con.kU = (2 ^ (P.su + 1) * 2 ^ (P.su + 1) + 2 ^ P.su) * rep P.F P.n := rfl
theorem con_r45 : P.con.r45 = rep (45 * P.F) P.c := rfl
theorem con_m46 : P.con.m46 = (2 ^ P.F - 1) * rep (46 * P.F) P.c := by
  show (2 ^ (P.F * 1) - 1) * rep (46 * P.F) P.c = _
  rw [mul_one]
theorem con_topQ : P.con.topQ = 2 ^ (46 * P.F * P.c) - 2 ^ (P.su + 1) * rep (46 * P.F) P.c := by
  show 2 ^ (P.F * (46 * P.c)) - _ = _
  rw [show P.F * (46 * P.c) = 46 * P.F * P.c by ring]; rfl
theorem con_kpE : P.con.kpE = (2 ^ (2 * P.su + 1) + 2 ^ (2 * P.su - P.se - 1)) * rep P.F (47 * P.c + 1) := rfl
theorem con_shE : P.con.shE = 2 * P.su - P.se := rfl
theorem con_m47E : P.con.m47E = (2 ^ (P.se + 2) - 1) * rep (47 * P.F) P.c := rfl
theorem con_topE : P.con.topE = 2 ^ (47 * P.F * P.c) - 2 ^ (P.se + 1) * rep (47 * P.F) P.c := by
  show 2 ^ (P.F * (47 * P.c)) - _ = _
  rw [show P.F * (47 * P.c) = 47 * P.F * P.c by ring]; rfl
theorem con_s47 : P.con.s47 = 47 * P.F := rfl
theorem con_fn : P.con.fn = P.F * P.n := rfl
theorem con_gk : P.con.gk = (2 ^ (P.sm + 2) * 2 ^ P.sw + 2 ^ (P.sw - 1)) * rep P.F (2 * P.n) := rfl
theorem con_sw : P.con.sw = P.sw := rfl
theorem con_mG : P.con.mG = (2 ^ (P.sm + 3) - 1) * rep P.F P.n := rfl
theorem con_topG : P.con.topG = 2 ^ (P.F * P.c) - 2 ^ (P.sm + 2) * rep P.F P.c := rfl
theorem con_kpX : P.con.kpX = (2 ^ (P.F - 2) + 2 ^ (P.sX - 1)) * rep P.F (48 * P.c + 1) := rfl
theorem con_shX : P.con.shX = P.sX := rfl
theorem con_m48X : P.con.m48X = (2 ^ (P.F - P.sX) - 1) * rep (48 * P.F) P.c := rfl
theorem con_bX : P.con.bX = P.bX := rfl
theorem con_tt : P.con.tt = P.tt := rfl
theorem con_t48 : P.con.t48 = P.tt * rep P.F 48 := rfl
theorem con_r48 : P.con.r48 = rep P.F 48 := rfl
theorem con_rc : P.con.rc = rep (48 * P.F) P.c := rfl
theorem con_kY : P.con.kY = P.kY := rfl
theorem con_k0 : P.con.k0 = P.k0 := rfl
theorem con_w48 : P.con.w48 = 48 * P.F * P.c := rfl
theorem con_s48 : P.con.s48 = 48 * P.F := rfl
theorem con_m3 : P.con.m3 = 2 ^ (P.F * 144) - 1 := rfl
theorem con_rA : P.con.rA = rep P.F (48 * (P.n + 3)) := rfl
theorem con_topA : P.con.topA = 2 ^ (P.F - 1) * rep P.F (48 * (P.n + 3)) := rfl
theorem con_top : P.con.top = 2 ^ (P.F - 1) * rep P.F (48 * P.n) := rfl

variable {P}

theorem Good.F_pos (h : P.Good) : 0 < P.F := by have := h.su_hi; omega
theorem Good.c_pos (h : P.Good) : 0 < P.c := by have := h.c_lo; omega
theorem Good.n_pos (h : P.Good) : 0 < P.n := Nat.mul_pos h.c_pos h.nc_pos

theorem top_pack2 {w e F : ℕ} (hF : e < F) (hw : F ≤ w) (c : ℕ) :
    IsPack w (c + 1) (2 ^ (w * c) - 2 ^ e * rep w c) (fun t => if t < c then -2 ^ e else 1) := by
  have h := top_pack (w := w) (b := 2 ^ e) (by omega) (Nat.pow_lt_pow_right (by norm_num) (by omega)) c
  exact h.congr fun i _ => by push_cast; rfl

/-- The signed rows: `-b` at every place and a last digit 1. -/
theorem Good.topD_pack (h : P.Good) : IsPack P.F (P.c + 1) P.con.topD (fun t => if t < P.c then -2 ^ (P.su + 1) else 1) := by
  rw [con_topD]
  exact top_pack2 (F := P.F) (by have := h.su_hi; omega) le_rfl _
theorem Good.topS_pack (h : P.Good) : IsPack (47 * P.F) (P.c + 1) P.con.topS (fun t => if t < P.c then -2 ^ (P.su + 1) else 1) := by
  rw [con_topS]
  exact top_pack2 (F := P.F) (by have := h.su_hi; omega) (by omega) _
theorem Good.topQ_pack (h : P.Good) : IsPack (46 * P.F) (P.c + 1) P.con.topQ (fun t => if t < P.c then -2 ^ (P.su + 1) else 1) := by
  rw [con_topQ]
  exact top_pack2 (F := P.F) (by have := h.su_hi; omega) (by omega) _
theorem Good.topE_pack (h : P.Good) : IsPack (47 * P.F) (P.c + 1) P.con.topE (fun t => if t < P.c then -2 ^ (P.se + 1) else 1) := by
  rw [con_topE]
  exact top_pack2 (F := P.F) (by have := h.su_hi; have := h.se_hi; omega) (by omega) _
theorem Good.topG_pack (h : P.Good) : IsPack P.F (P.c + 1) P.con.topG (fun t => if t < P.c then -2 ^ (P.sm + 2) else 1) := by
  rw [con_topG]
  exact top_pack2 (F := P.F) (by have := h.smsw; have := h.sw_lo; omega) le_rfl _

end Par

/- ### The operations of `Nat` as they stand in the kernel function -/

theorem k_add (a b : ℕ) : Nat.add a b = a + b := rfl
theorem k_sub (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem k_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem k_div (a b : ℕ) : Nat.div a b = a / b := rfl
theorem k_mod (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem k_pow (a b : ℕ) : Nat.pow a b = a ^ b := rfl
theorem k_land (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem k_shr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem k_shl (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
theorem k_succ (a : ℕ) : Nat.succ a = a + 1 := rfl

end E99Hoop.PairCert
