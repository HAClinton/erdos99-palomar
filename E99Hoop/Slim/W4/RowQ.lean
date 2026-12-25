module

public import E99Hoop.Slim.W4.PosQF
public import E99Hoop.Slim.W4.CombE

@[expose] public section

/-!
# The rows of the test for 32 positions a side

`rowQ_val`: the row of the waves of one parity is 64 above the blocks with `2^41 +` the exact sum of a digit times its scalars `clQ`. `rPar`, `iPar`: what the two halves give together;
`half_re`, `half_im`: their sum and difference over the two parities are the exact rows `reP`, `imP` at the positions `ypQ b l`. All bounds from the check `rowsQ`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

namespace E99Hoop.Slim.W4.Q

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 (lenL slot0)
open E99Hoop.Slim.S02.Lev
open E99Hoop.Slim.W4.H E99Hoop.Slim.W4.E

private theorem andB_iff {a b : Bool} : andB a b = true ↔ a = true ∧ b = true := LPack.and_iff
private theorem allL_mem {α : Type} (f : α → Bool) (l : List α) (h : allL f l = true) : ∀ x ∈ l, f x = true := by
  rw [allL_eq] at h; exact List.all_eq_true.1 h

/- ### 1. The rounded cosines and sines -/

/-- `32421 cos(11.25° k)`, rounded. -/
def cq (k : ℕ) : ℤ := ([32421, 31798, 29953, 26957, 22925, 18012, 12407, 6325, 0, -6325, -12407, -18012, -22925, -26957, -29953, -31798, -32421, -31798, -29953, -26957, -22925, -18012,
  -12407, -6325, 0, 6325, 12407, 18012, 22925, 26957, 29953, 31798] : List ℤ).getD (k % 32) 0
/-- `32421 sin(11.25° k)`, rounded. -/
def sq (k : ℕ) : ℤ := cq (k + 24)

theorem cq_mod (k : ℕ) : cq (k % 32) = cq k := by simp only [cq, Nat.mod_mod]
theorem sq_mod (k : ℕ) : sq (k % 32) = sq k := by
  rw [sq, sq, ← cq_mod (k % 32 + 24), ← cq_mod (k + 24)]; congr 1; omega
theorem cqN_eq (k : ℕ) : ctN 32421 32 k = cq k := by
  have h : ∀ r < 32, (csL 32421 32 r).1.z = cq r := by decide +kernel
  rw [← cq_mod]; exact h _ (Nat.mod_lt _ (by norm_num))
theorem sqN_eq (k : ℕ) : snN 32421 32 k = sq k := by
  have h : ∀ r < 32, (csL 32421 32 r).2.z = sq r := by decide +kernel
  rw [← sq_mod]; exact h _ (Nat.mod_lt _ (by norm_num))

/-- The scalar of a wave in the lane `l`. -/
def clQ (w : PairCert.Wave) (l : ℕ) : ℤ := if l ≤ 8 then cq (w.q * l) else if l ≤ 16 then (if w.up = true then sq (w.q * (l - 8)) else -sq (w.q * (l - 8))) else 0
theorem cQ_z {w : PairCert.Wave} (hq : w.q < 4) : (cQ w).z = pz 42 24 (clQ w) := by
  obtain ⟨q, up⟩ := w
  have h : ∀ q < 4, (cQ ⟨q, true⟩).z = pz 42 24 (clQ ⟨q, true⟩) ∧ (cQ ⟨q, false⟩).z = pz 42 24 (clQ ⟨q, false⟩) := by decide +kernel
  cases up
  · exact (h q hq).2
  · exact (h q hq).1

/-- The weight of a wave at the position `y`: `|cos| + |sin|`, as `rowsQ` looks it up. -/
def wtQ (w : PairCert.Wave) (y : ℕ) : ℕ := nthL 0 [32421, 38123, 42360, 44969, 45850, 44969, 42360, 38123] (Nat.mod (Nat.mul w.q y) 8)
/-- The position whose cosine a lane holds. -/
def lqQ (l : ℕ) : ℕ := if l ≤ 8 then l else l - 8
/-- What a digit's real part and its imaginary part count for in the lane `l` of the row of its own parity. -/
def cl0 (w : PairCert.Wave) (l : ℕ) : ℤ := if 16 < l then 0 else if l ≤ 8 then clQ w l else clQ w (l - 8)
def cl1 (w : PairCert.Wave) (l : ℕ) : ℤ := if 16 < l then 0 else if l = 0 then 0 else if l ≤ 8 then -clQ w (8 + l) else clQ w l

theorem clQ_le {w : PairCert.Wave} (hq : w.q < 4) {l : ℕ} (hl : l < 24) : |clQ w l| ≤ 2 ^ 15 ∧ |clQ w l| ≤ (wtQ w (lqQ l) : ℤ) ∧ |cl0 w l| + |cl1 w l| ≤ (wtQ w (lqQ l) : ℤ) := by
  obtain ⟨q, up⟩ := w
  have h : ∀ q < 4, ∀ up : Bool, ∀ l < 24, |clQ ⟨q, up⟩ l| ≤ 2 ^ 15 ∧ |clQ ⟨q, up⟩ l| ≤ (wtQ ⟨q, up⟩ (lqQ l) : ℤ) ∧ |cl0 ⟨q, up⟩ l| + |cl1 ⟨q, up⟩ l| ≤ (wtQ ⟨q, up⟩ (lqQ l) : ℤ) := by
    decide +kernel
  exact h q hq up l hl

/- ### 2. Sums over the waves of a group -/

theorem gsum_le {F : ℕ → PairCert.Wave → ℤ} {W : PairCert.Wave → ℕ} : ∀ (g : List PairCert.Wave) (s : ℕ), (∀ i w, w ∈ g → s ≤ i → i < s + g.length → |F i w| ≤ 2 ^ 22 * (W w : ℤ)) →
    |gsum F g s| ≤ 2 ^ 22 * ((sumL (mapL W g) : ℕ) : ℤ)
  | [], _, _ => by simp [gsum]
  | w :: g, s, h => by
    have h1 := gsum_le g (s + 1) fun i w' hw a b => h i w' (List.mem_cons_of_mem _ hw) (by omega) (by simp only [List.length_cons]; omega)
    have h2 := h s w List.mem_cons_self le_rfl (by simp only [List.length_cons]; omega)
    have e2 : sumL (mapL W (w :: g)) = W w + sumL (mapL W g) := rfl
    rw [gsum, e2, Nat.cast_add, mul_add]
    exact (abs_add_le _ _).trans (add_le_add h2 h1)

theorem txQ_cons (par : ℕ) (f : ℕ → ℕ) (h : PairCert.Wave → SI) (w : PairCert.Wave) (g : List PairCert.Wave) (s : ℕ) :
    txQ par f h (w :: g) s = if w.q % 2 = par then Tx.mk (f s) (h w) :: txQ par f h g (s + 1) else txQ par f h g (s + 1) := by
  have e : txQ par f h (w :: g) s = @Bool.rec (fun _ => List Tx) (txQ par f h g (s + 1)) (List.cons (Tx.mk (f s) (h w)) (txQ par f h g (s + 1))) (Nat.beq (w.q % 2) par) := rfl
  rw [e]
  by_cases hp : w.q % 2 = par
  · rw [if_pos hp, show Nat.beq (w.q % 2) par = true from (by rw [hp]; exact Nat.beq_refl par)]
  · rw [if_neg hp, show Nat.beq (w.q % 2) par = false from Bool.eq_false_iff.2 fun h => hp (Nat.eq_of_beq_eq_true h)]
theorem txQ_sum (par : ℕ) (f : ℕ → ℕ) (h : PairCert.Wave → SI) (φ : Tx → ℤ) : ∀ (g : List PairCert.Wave) (s : ℕ),
    ((txQ par f h g s).map φ).sum = gsum (fun i w => if w.q % 2 = par then φ ⟨f i, h w⟩ else 0) g s
  | [], _ => rfl
  | w :: g, s => by
    rw [txQ_cons, gsum, ← txQ_sum par f h φ g (s + 1)]
    split_ifs
    · rw [List.map_cons, List.sum_cons]
    · rw [zero_add]
theorem txQ_len (par : ℕ) (f : ℕ → ℕ) (h : PairCert.Wave → SI) : ∀ (g : List PairCert.Wave) (s : ℕ), (txQ par f h g s).length ≤ g.length
  | [], _ => le_rfl
  | w :: g, s => by
    have ih := txQ_len par f h g (s + 1)
    rw [txQ_cons]
    split_ifs
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega
theorem txQ_mem (par : ℕ) (f : ℕ → ℕ) (h : PairCert.Wave → SI) : ∀ (g : List PairCert.Wave) (s : ℕ), ∀ t ∈ txQ par f h g s, ∃ i, ∃ w ∈ g, i < s + g.length ∧ t = ⟨f i, h w⟩
  | [], _, t, ht => by simp [txQ] at ht
  | w :: g, s, t, ht => by
    have hr : t ∈ txQ par f h g (s + 1) → ∃ i, ∃ w' ∈ w :: g, i < s + (w :: g).length ∧ t = ⟨f i, h w'⟩ := fun h' => by
      obtain ⟨i, w', h1, h2, h3⟩ := txQ_mem par f h g (s + 1) t h'
      exact ⟨i, w', List.mem_cons_of_mem _ h1, by simp only [List.length_cons]; omega, h3⟩
    rw [txQ_cons] at ht
    split_ifs at ht
    · rcases List.mem_cons.1 ht with h' | h'
      · exact ⟨s, w, List.mem_cons_self, by simp only [List.length_cons]; omega, h'⟩
      · exact hr h'
    · exact hr ht

theorem gsum_shift (φ : PairCert.Wave → ℤ) (g : List PairCert.Wave) (s s' : ℕ) : gsum (fun _ w => φ w) g s = gsum (fun _ w => φ w) g s' := by rw [← map_gsum, ← map_gsum]

/- ### 3. The row of one parity -/

/-- The exact row. -/
def rowP (d : ℕ → ℕ → ℤ) (par e : ℕ) (g : List PairCert.Wave) (st j l : ℕ) : ℤ := gsum (fun i w => if w.q % 2 = par then d (2 * i + e) j * clQ w l else 0) g st

theorem pn_ite (n : ℕ) (p : Prop) [Decidable p] (A : ℕ → ℕ → ℤ) : (if p then pn n A else 0) = pn n fun j l => if p then A j l else 0 := by
  split_ifs
  · rfl
  · simp [pn, pz]

variable {n Z : ℕ} {u : ℕ → ℤ} {d : ℕ → ℕ → ℤ}

theorem rowQ_val (hn : 0 < n) (hZ : IsPack 32 (32 * n) Z u) (hu0 : ∀ i < 32 * n, 0 ≤ u i) (hu1 : ∀ i < 32 * n, u i < 2 ^ 23)
    (hd : ∀ k < 30, ∀ j < n, u (32 * j + k) = d k j + 2 ^ 22) {par e st : ℕ} {g : List PairCert.Wave} (he : e < 2) (hl : g.length ≤ 8) (hs : st + g.length ≤ 15) (hq : ∀ w ∈ g, w.q < 4) :
    ((rowQ (ceOf n) Z par e g st : ℕ) : ℤ) = 64 * 2 ^ (1024 * n) + pn n (fun j l => 2 ^ 41 + rowP d par e g st j l) := by
  have hbz : (((ceOf n).bz : ℕ) : ℤ) = pz 1024 n (fun _ => 2 ^ 22) := by
    have h : (ceOf n).bz = 4194304 * rep 1024 n := by
      show Nat.mul 4194304 (repR n n) = _
      rw [repR_eq]; rfl
    rw [h, pz_const (by norm_num), Nat.cast_mul]; norm_num
  have hdig : ∀ k < 30, ((digE (ceOf n).m0 Z k : ℕ) : ℤ) = pz 1024 n (fun j => u (32 * j + k)) := fun k hk =>
    digE_val hn hZ hu0 (fun i hi => (hu1 i hi).trans (by norm_num)) (by omega)
  have hc15 : ∀ w ∈ g, ∀ l, |clQ w l| ≤ 2 ^ 15 := fun w hw l => by
    by_cases h24 : l < 24
    · exact (clQ_le (hq w hw) h24).1
    · unfold clQ; rw [if_neg (by omega), if_neg (by omega)]; norm_num
  have hng : ∀ w ∈ g, (negS (cQ w)).z = pz 42 24 (fun l => -clQ w l) := fun w hw => by rw [negS_z, cQ_z (hq w hw), pz_neg]
  have l1 : ∀ t ∈ txQ par (fun _ : ℕ => (ceOf n).bz) (fun w : PairCert.Wave => negS (cQ w)) g 0, t.x * t.c.v ≤ 2 ^ 1005 * rep 1024 n := fun t ht => by
    obtain ⟨i, w, hw, -, rfl⟩ := txQ_mem _ _ _ g 0 t ht
    exact dig_le hbz (fun _ _ => ⟨by norm_num, by norm_num⟩) (hng w hw) (fun l => by rw [abs_neg]; exact hc15 w hw l)
  have l2 : ∀ t ∈ txQ par (fun i : ℕ => digE (ceOf n).m0 Z (Nat.add (Nat.mul 2 i) e)) cQ g st, t.x * t.c.v ≤ 2 ^ 1005 * rep 1024 n := fun t ht => by
    obtain ⟨i, w, hw, hi, rfl⟩ := txQ_mem _ _ _ g st t ht
    exact dig_le (hdig (2 * i + e) (by omega)) (fun j hj => ⟨hu0 _ (by omega), hu1 _ (by omega)⟩) (cQ_z (hq w hw)) (hc15 w hw)
  have n1 := txQ_len par (fun _ : ℕ => (ceOf n).bz) (fun w : PairCert.Wave => negS (cQ w)) g 0
  have n2 := txQ_len par (fun i : ℕ => digE (ceOf n).m0 Z (Nat.add (Nat.mul 2 i) e)) cQ g st
  have ha := a0E_ge n
  have hsum : ((rowQ (ceOf n) Z par e g st : ℕ) : ℤ) = ((ceOf n).a0 : ℤ) +
      ((txQ par (fun _ : ℕ => (ceOf n).bz) (fun w : PairCert.Wave => negS (cQ w)) g 0).map fun t : Tx => (t.x : ℤ) * t.c.z).sum +
      ((txQ par (fun i : ℕ => digE (ceOf n).m0 Z (Nat.add (Nat.mul 2 i) e)) cQ g st).map fun t : Tx => (t.x : ℤ) * t.c.z).sum := by
    show ((accX (txQ par (fun i : ℕ => digE (ceOf n).m0 Z (Nat.add (Nat.mul 2 i) e)) cQ g st)
      (accX (txQ par (fun _ : ℕ => (ceOf n).bz) (fun w : PairCert.Wave => negS (cQ w)) g 0) (ceOf n).a0) : ℕ) : ℤ) = _
    generalize 2 ^ 1005 * rep 1024 n = B at l1 l2 ha
    generalize txQ par (fun _ : ℕ => (ceOf n).bz) (fun w : PairCert.Wave => negS (cQ w)) g 0 = L1 at l1 n1 ⊢
    generalize txQ par (fun i : ℕ => digE (ceOf n).m0 Z (Nat.add (Nat.mul 2 i) e)) cQ g st = L2 at l2 n2 ⊢
    generalize (ceOf n).a0 = a0 at ha ⊢
    have h8 : L1.length * B ≤ 8 * B := Nat.mul_le_mul_right _ (n1.trans hl)
    have h9 : L2.length * B ≤ 8 * B := Nat.mul_le_mul_right _ (n2.trans hl)
    have h1 := accX_int (B := B) L1 a0 l1 (by omega)
    have h1' := h1.2
    have h2 := accX_int (B := B) L2 (accX L1 a0) l2 (by
      generalize accX L1 a0 = acc1 at h1' ⊢
      generalize L1.length * B = TB at h1' h8
      generalize L2.length * B = TC at h9 ⊢
      omega)
    rw [h2.1, h1.1]
  have s1 : ((txQ par (fun _ : ℕ => (ceOf n).bz) (fun w : PairCert.Wave => negS (cQ w)) g 0).map fun t : Tx => (t.x : ℤ) * t.c.z).sum =
      pn n fun _ l => gsum (fun _ w => if w.q % 2 = par then 2 ^ 22 * -clQ w l else 0) g st := by
    rw [txQ_sum, gsum_shift (fun w => if w.q % 2 = par then (((ceOf n).bz : ℕ) : ℤ) * (negS (cQ w)).z else 0) g 0 st, ← pn_gsum]
    exact gsum_congr g st fun i w hw _ _ => by rw [dig_mul hbz (hng w hw), pn_ite]
  have s2 : ((txQ par (fun i : ℕ => digE (ceOf n).m0 Z (Nat.add (Nat.mul 2 i) e)) cQ g st).map fun t : Tx => (t.x : ℤ) * t.c.z).sum =
      pn n fun j l => gsum (fun i w => if w.q % 2 = par then u (32 * j + (2 * i + e)) * clQ w l else 0) g st := by
    rw [txQ_sum, ← pn_gsum]
    refine gsum_congr g st fun i w hw _ hi => ?_
    have h3 := dig_mul (hdig (2 * i + e) (by omega)) (cQ_z (hq w hw))
    rw [← pn_ite]
    exact congrArg (fun t : ℤ => if w.q % 2 = par then t else 0) h3
  have hc := pn_const n (2 ^ 41)
  rw [hsum, s1, s2, a0E_val, pn_add, hc, add_assoc, add_assoc, ← pn_add]
  refine congrArg (fun t : ℤ => 64 * 2 ^ (1024 * n) + (2 ^ 41 * ((rep 42 24 : ℕ) * (rep 1024 n : ℕ)) + t)) ?_
  refine pn_congr fun j hj l _ => ?_
  rw [← gsum_add]
  refine gsum_congr g st fun i w _ _ hi => ?_
  rw [hd _ (by omega) j hj]
  split_ifs <;> ring

end E99Hoop.Slim.W4.Q
