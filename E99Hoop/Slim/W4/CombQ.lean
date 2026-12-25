module

public import E99Hoop.Slim.W4.RowQ

@[expose] public section

/-!
# The halves and the two parities put together, 32 positions a side

`reQ_val`, `imQ_val`: the rows of one parity from the halves; `halfQ_val`: the sum and the difference of the two parities; `half_re`, `half_im`: these are the exact rows `reP`, `imP` at the
position `ypQ b l`; `reP_eq`, `imP_eq`: the exact rows are the numbers of `Yint`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

namespace E99Hoop.Slim.W4.Q

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 (lenL slot0)
open E99Hoop.Slim.S02.Lev
open E99Hoop.Slim.W4.H E99Hoop.Slim.W4.E

variable {n : ℕ}

/- ### 1. The constants -/

theorem loQ_eq (n : ℕ) : (cqOf n).lo = 2 ^ (42 * 0) * (2 ^ (42 * 9) - 1) * rep 1024 n := by
  show Nat.sub (Nat.shiftLeft 1 378) 1 * repR n n = _
  rw [repR_eq, show Nat.sub (Nat.shiftLeft 1 378) 1 = 2 ^ (42 * 0) * (2 ^ (42 * 9) - 1) by decide +kernel]
theorem miQ_eq (n : ℕ) : (cqOf n).mi = 2 ^ (42 * 1) * (2 ^ (42 * 8) - 1) * rep 1024 n := by
  show Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 336) 1) 42 * repR n n = _
  rw [repR_eq, show Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 336) 1) 42 = 2 ^ (42 * 1) * (2 ^ (42 * 8) - 1) by decide +kernel]
theorem hiQ_eq (n : ℕ) : (cqOf n).hi = 2 ^ (42 * 9) * (2 ^ (42 * 8) - 1) * rep 1024 n := by
  show Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 336) 1) 378 * repR n n = _
  rw [repR_eq, show Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 336) 1) 378 = 2 ^ (42 * 9) * (2 ^ (42 * 8) - 1) by decide +kernel]

/-- `8` lanes, and `7` lanes, all one. -/
def o8 : ℤ := pz 42 8 fun _ => 1
def o7 : ℤ := pz 42 7 fun _ => 1

theorem kpQ_val (n : ℕ) : (((cqOf n).kp : ℕ) : ℤ) = pz 1024 n fun _ => 2 ^ 42 * (2 ^ 41 * o8) + 2 ^ 714 * (2 ^ 41 * o7) :=
  cst_val (κ := Nat.add (Nat.shiftLeft (Nat.mul 2199023255552 (repS 42 8)) 42) (Nat.shiftLeft (Nat.mul 2199023255552 (repS 42 7)) 714)) (by decide +kernel)
theorem knQ_val (n : ℕ) : (((cqOf n).kn : ℕ) : ℤ) = pz 1024 n fun _ => 2 ^ 378 * (2 ^ 41 * o8) :=
  cst_val (κ := Nat.shiftLeft (Nat.mul 2199023255552 (repS 42 8)) 378) (by decide +kernel)
theorem jpQ_val (n : ℕ) : (((cqOf n).jp : ℕ) : ℤ) = pz 1024 n fun _ => 2 ^ 378 * (2 ^ 41 * o8) + 2 ^ 714 * (2 ^ 41 * o7) :=
  cst_val (κ := Nat.add (Nat.shiftLeft (Nat.mul 2199023255552 (repS 42 8)) 378) (Nat.shiftLeft (Nat.mul 2199023255552 (repS 42 7)) 714)) (by decide +kernel)
theorem jnQ_val (n : ℕ) : (((cqOf n).jn : ℕ) : ℤ) = pz 1024 n fun _ => 2 ^ 42 * (2 ^ 41 * o8) :=
  cst_val (κ := Nat.shiftLeft (Nat.mul 2199023255552 (repS 42 8)) 42) (by decide +kernel)
theorem rdQ_val (n : ℕ) : (((cqOf n).rd : ℕ) : ℤ) = pn n fun _ _ => 2 ^ 16 :=
  cst_val (κ := Nat.mul 65536 (repS 42 24)) (t := pz 42 24 fun _ => 2 ^ 16) (by decide +kernel)
theorem tpD_val (n : ℕ) : (((cmD n).tp : ℕ) : ℤ) = pn n fun _ _ => 2 ^ 41 := by
  have e : (cmD n).tp = 2199023255552 * (rep 42 24 * rep 1024 n) := by
    show Nat.mul 2199023255552 (Nat.mul (repS 42 24) (repR n n)) = _
    rw [repS_eq, repR_eq]; rfl
  rw [e, pn_const, Nat.cast_mul, Nat.cast_mul]; norm_num

/- ### 2. The halves put together -/

theorem split9 (f : ℕ → ℤ) : pz 42 9 f = f 0 + 2 ^ 42 * pz 42 8 (fun i => f (1 + i)) := by
  simp only [pz, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring
theorem split24Q (f : ℕ → ℤ) : pz 42 24 f = f 0 + 2 ^ 42 * pz 42 8 (fun i => f (1 + i)) + 2 ^ 378 * pz 42 8 (fun i => f (9 + i)) + 2 ^ 714 * pz 42 7 (fun i => f (17 + i)) := by
  simp only [pz, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring
theorem c8 (c : ℤ) (g : ℕ → ℤ) : pz 42 8 (fun i => c + g i) = c * o8 + pz 42 8 g := by
  rw [pz_add]; congr 1
  rw [o8, ← pz_smul]; exact pz_congr fun _ _ => by ring

theorem blkQ_eq {a b r : ℕ → ℤ} {σ : ℤ} (h0 : r 0 = a 0) (h1 : ∀ y < 8, r (1 + y) = a (1 + y) + σ * b (9 + y)) (h2 : ∀ y < 8, r (9 + y) = a (1 + y) - σ * b (9 + y))
    (h3 : ∀ y < 7, r (17 + y) = 0) :
    pz 42 24 (fun l => 2 ^ 41 + r l) = pz 42 9 (fun l => 2 ^ 41 + a l) + 2 ^ 336 * (2 ^ 42 * pz 42 8 fun i => 2 ^ 41 + a (1 + i)) + 2 ^ 714 * (2 ^ 41 * o7) +
      σ * (2 ^ 42 * (pz 42 8 fun i => 2 ^ 41 + b (9 + i)) - 2 ^ 378 * (pz 42 8 fun i => 2 ^ 41 + b (9 + i))) - σ * (2 ^ 42 * (2 ^ 41 * o8) - 2 ^ 378 * (2 ^ 41 * o8)) := by
  rw [split24Q, split9]
  have e1 : pz 42 8 (fun i => 2 ^ 41 + r (1 + i)) = 2 ^ 41 * o8 + (pz 42 8 (fun i => a (1 + i)) + σ * pz 42 8 (fun i => b (9 + i))) := by
    rw [c8, ← pz_smul, ← pz_add]; exact congrArg _ (pz_congr h1)
  have e2 : pz 42 8 (fun i => 2 ^ 41 + r (9 + i)) = 2 ^ 41 * o8 + (pz 42 8 (fun i => a (1 + i)) - σ * pz 42 8 (fun i => b (9 + i))) := by
    rw [c8, ← pz_smul, ← pz_sub]; exact congrArg _ (pz_congr h2)
  have e3 : pz 42 7 (fun i => 2 ^ 41 + r (17 + i)) = 2 ^ 41 * o7 := by
    rw [o7, ← pz_smul]; exact pz_congr fun y hy => by rw [h3 y hy]; ring
  beta_reduce
  rw [e1, e2, e3, c8, c8, h0]
  ring

/-- A difference that isn't negative is the difference of whole numbers. -/
theorem natsub_val {p q : ℕ} {t : ℤ} (h : (p : ℤ) - (q : ℤ) = t) (h0 : 0 ≤ t) : ((p - q : ℕ) : ℤ) = t := by
  have hle : q ≤ p := by
    have : (q : ℤ) ≤ p := by linarith
    exact_mod_cast this
  rw [Nat.cast_sub hle, h]
theorem lanesQ (c : ℤ) {r : ℕ → ℕ → ℤ} (h : ∀ j < n, ∀ l < 24, 0 ≤ c + r j l) : 0 ≤ pn n fun j l => c + r j l := by
  have h2 : ∀ (w m : ℕ) (f : ℕ → ℤ), (∀ i < m, 0 ≤ f i) → 0 ≤ pz w m f := fun w m f h =>
    Finset.sum_nonneg fun i hi => mul_nonneg (h i (Finset.mem_range.1 hi)) (pow_nonneg (by norm_num) _)
  exact h2 1024 n _ fun j hj => h2 42 24 _ fun l hl => h j hj l hl

theorem hi_halfQ {x : ℕ} {G : ℤ} {b : ℕ → ℕ → ℤ} (hx : (x : ℤ) = G * 2 ^ (1024 * n) + pn n (fun j l => 2 ^ 41 + b j l)) (hb : ∀ j < n, ∀ l < 24, |b j l| ≤ 2 ^ 40) :
    ((x &&& (cqOf n).hi : ℕ) : ℤ) = pz 1024 n (fun j => 2 ^ 378 * pz 42 8 fun i => 2 ^ 41 + b j (9 + i)) ∧
      (((x &&& (cqOf n).hi) >>> 336 : ℕ) : ℤ) = pz 1024 n (fun j => 2 ^ 42 * pz 42 8 fun i => 2 ^ 41 + b j (9 + i)) := by
  have hB := bias_bd hb
  have p := land_blk hx hB (s := 9) (c := 8) (by norm_num)
  rw [← hiQ_eq] at p
  refine ⟨p, ?_⟩
  have hT0 : 0 ≤ pz 1024 n (fun j => 2 ^ 42 * pz 42 8 fun i => 2 ^ 41 + b j (9 + i)) := Finset.sum_nonneg fun j hj => mul_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i hi => mul_nonneg (hB j (Finset.mem_range.1 hj) _ (by have := Finset.mem_range.1 hi; omega)).1 (by positivity))) (by positivity)
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le hT0
  have h : (x &&& (cqOf n).hi) = 2 ^ 336 * t := by
    have h' : ((x &&& (cqOf n).hi : ℕ) : ℤ) = ((2 ^ 336 * t : ℕ) : ℤ) := by
      rw [p, Nat.cast_mul, ← ht, Nat.cast_pow, Nat.cast_ofNat, ← pz_smul]
      exact pz_congr fun j _ => by
        rw [← mul_assoc, ← pow_add]
    exact_mod_cast h'
  rw [h, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by positivity), ht]

section Comb

variable {U W : ℕ} {G G' : ℤ} {a b r : ℕ → ℕ → ℤ}

theorem reQ_val (hU : (U : ℤ) = G * 2 ^ (1024 * n) + pn n (fun j l => 2 ^ 41 + a j l)) (hW : (W : ℤ) = G' * 2 ^ (1024 * n) + pn n (fun j l => 2 ^ 41 + b j l))
    (ha : ∀ j < n, ∀ l < 24, |a j l| ≤ 2 ^ 40) (hb : ∀ j < n, ∀ l < 24, |b j l| ≤ 2 ^ 40) (hr : ∀ j < n, ∀ l < 24, |r j l| ≤ 2 ^ 40) (h0 : ∀ j < n, r j 0 = a j 0)
    (h1 : ∀ j < n, ∀ y < 8, r j (1 + y) = a j (1 + y) - b j (9 + y) ∧ r j (9 + y) = a j (1 + y) + b j (9 + y)) (h3 : ∀ j < n, ∀ y < 7, r j (17 + y) = 0) :
    ((reQ (cqOf n) U W : ℕ) : ℤ) = pn n fun j l => 2 ^ 41 + r j l := by
  have p1 := land_blk hU (bias_bd ha) (s := 0) (c := 9) (by norm_num)
  have p2 := land_blk hU (bias_bd ha) (s := 1) (c := 8) (by norm_num)
  rw [← loQ_eq] at p1
  rw [← miQ_eq] at p2
  obtain ⟨p3, p4⟩ := hi_halfQ hW hb
  have e : reQ (cqOf n) U W = ((U &&& (cqOf n).lo) + (U &&& (cqOf n).mi) <<< 336 + (W &&& (cqOf n).hi) + (cqOf n).kp) - ((W &&& (cqOf n).hi) >>> 336 + (cqOf n).kn) := rfl
  rw [e, Nat.shiftLeft_eq]
  refine natsub_val ?_ (lanesQ _ fun j hj l hl => (bias_bd hr j hj l hl).1)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, p1, p2, p3, p4, kpQ_val, knQ_val, mul_comm (pz 1024 n _) (2 ^ 336), ← pz_smul, ← pz_add,
    ← pz_add, ← pz_add, ← pz_add, ← pz_sub]
  refine pz_congr fun j hj => ?_
  rw [blkQ_eq (a := a j) (b := b j) (r := r j) (σ := -1) (h0 j hj) (fun y hy => by rw [(h1 j hj y hy).1]; ring) (fun y hy => by rw [(h1 j hj y hy).2]; ring) (h3 j hj)]
  simp only [Nat.zero_add, mul_zero, pow_zero, one_mul, mul_one]
  ring

theorem imQ_val (hU : (U : ℤ) = G * 2 ^ (1024 * n) + pn n (fun j l => 2 ^ 41 + a j l)) (hW : (W : ℤ) = G' * 2 ^ (1024 * n) + pn n (fun j l => 2 ^ 41 + b j l))
    (ha : ∀ j < n, ∀ l < 24, |a j l| ≤ 2 ^ 40) (hb : ∀ j < n, ∀ l < 24, |b j l| ≤ 2 ^ 40) (hr : ∀ j < n, ∀ l < 24, |r j l| ≤ 2 ^ 40) (h0 : ∀ j < n, r j 0 = b j 0)
    (h1 : ∀ j < n, ∀ y < 8, r j (1 + y) = b j (1 + y) + a j (9 + y) ∧ r j (9 + y) = b j (1 + y) - a j (9 + y)) (h3 : ∀ j < n, ∀ y < 7, r j (17 + y) = 0) :
    ((imQ (cqOf n) U W : ℕ) : ℤ) = pn n fun j l => 2 ^ 41 + r j l := by
  have p1 := land_blk hW (bias_bd hb) (s := 0) (c := 9) (by norm_num)
  have p2 := land_blk hW (bias_bd hb) (s := 1) (c := 8) (by norm_num)
  rw [← loQ_eq] at p1
  rw [← miQ_eq] at p2
  obtain ⟨p3, p4⟩ := hi_halfQ hU ha
  have e : imQ (cqOf n) U W = ((W &&& (cqOf n).lo) + (W &&& (cqOf n).mi) <<< 336 + (U &&& (cqOf n).hi) >>> 336 + (cqOf n).jp) - ((U &&& (cqOf n).hi) + (cqOf n).jn) := rfl
  rw [e, Nat.shiftLeft_eq]
  refine natsub_val ?_ (lanesQ _ fun j hj l hl => (bias_bd hr j hj l hl).1)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, p1, p2, p3, p4, jpQ_val, jnQ_val, mul_comm (pz 1024 n _) (2 ^ 336), ← pz_smul, ← pz_add,
    ← pz_add, ← pz_add, ← pz_add, ← pz_sub]
  refine pz_congr fun j hj => ?_
  rw [blkQ_eq (a := b j) (b := a j) (r := r j) (σ := 1) (h0 j hj) (fun y hy => by rw [(h1 j hj y hy).1]; ring) (fun y hy => by rw [(h1 j hj y hy).2]; ring) (h3 j hj)]
  simp only [Nat.zero_add, mul_zero, pow_zero, one_mul, mul_one]
  ring

/-- The two parities: their sum, or their difference, and the half for the cut. -/
theorem halfQ_val {A B : ℕ} {r0 r1 : ℕ → ℕ → ℤ} (hA : (A : ℤ) = pn n fun j l => 2 ^ 41 + r0 j l) (hB : (B : ℤ) = pn n fun j l => 2 ^ 41 + r1 j l) (f : Bool)
    (h : ∀ j < n, ∀ l < 24, |if f = true then r0 j l - r1 j l else r0 j l + r1 j l| ≤ 2 ^ 40) :
    ((halfQ (cqOf n) (cmD n) f A B : ℕ) : ℤ) = pn n fun j l => 2 ^ 41 + 2 ^ 16 + if f = true then r0 j l - r1 j l else r0 j l + r1 j l := by
  have h0 : 0 ≤ pn n fun j l => 2 ^ 41 + 2 ^ 16 + if f = true then r0 j l - r1 j l else r0 j l + r1 j l := lanesQ _ fun j hj l hl => by
    have := abs_le.1 (h j hj l hl)
    linarith [this.1]
  cases f
  · have e : halfQ (cqOf n) (cmD n) false A B = (A + B + (cqOf n).rd) - (cmD n).tp := rfl
    rw [e]
    refine natsub_val ?_ h0
    rw [Nat.cast_add, Nat.cast_add, hA, hB, rdQ_val, tpD_val, ← pn_add, ← pn_add, ← pn_sub]
    exact pn_congr fun j _ l _ => by simp only [Bool.false_eq_true, if_false]; ring
  · have e : halfQ (cqOf n) (cmD n) true A B = (A + (cmD n).tp + (cqOf n).rd) - B := rfl
    rw [e]
    refine natsub_val ?_ h0
    rw [Nat.cast_add, Nat.cast_add, hA, hB, rdQ_val, tpD_val, ← pn_add, ← pn_add, ← pn_sub]
    exact pn_congr fun j _ l _ => by simp only [if_true]; ring

end Comb

/- ### 3. The exact rows -/

/-- The row of one parity, real and imaginary part. -/
def rPar (d : ℕ → ℕ → ℤ) (par : ℕ) (g : List PairCert.Wave) (st j l : ℕ) : ℤ := gsum (fun i w => if w.q % 2 = par then d (2 * i + 0) j * cl0 w l + d (2 * i + 1) j * cl1 w l else 0) g st
def iPar (d : ℕ → ℕ → ℤ) (par : ℕ) (g : List PairCert.Wave) (st j l : ℕ) : ℤ := gsum (fun i w => if w.q % 2 = par then d (2 * i + 1) j * cl0 w l - d (2 * i + 0) j * cl1 w l else 0) g st

theorem cl_0 (w : PairCert.Wave) : cl0 w 0 = clQ w 0 ∧ cl1 w 0 = 0 := ⟨rfl, rfl⟩
theorem cl_lo (w : PairCert.Wave) {y : ℕ} (hy : y < 8) : cl0 w (1 + y) = clQ w (1 + y) ∧ cl1 w (1 + y) = -clQ w (9 + y) := by
  unfold cl0 cl1
  rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show 8 + (1 + y) = 9 + y by omega]
  exact ⟨rfl, rfl⟩
theorem cl_hi (w : PairCert.Wave) {y : ℕ} (hy : y < 8) : cl0 w (9 + y) = clQ w (1 + y) ∧ cl1 w (9 + y) = clQ w (9 + y) := by
  unfold cl0 cl1
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), show 9 + y - 8 = 1 + y by omega]
  exact ⟨rfl, rfl⟩
theorem cl_no (w : PairCert.Wave) (y : ℕ) : cl0 w (17 + y) = 0 ∧ cl1 w (17 + y) = 0 := by
  unfold cl0 cl1
  rw [if_pos (by omega), if_pos (by omega)]
  exact ⟨rfl, rfl⟩

variable {d : ℕ → ℕ → ℤ}

theorem rPar_0 (par : ℕ) (g : List PairCert.Wave) (st j : ℕ) : rPar d par g st j 0 = rowP d par 0 g st j 0 :=
  gsum_congr g st fun i w _ _ _ => by rw [(cl_0 w).1, (cl_0 w).2]; split_ifs <;> ring
theorem iPar_0 (par : ℕ) (g : List PairCert.Wave) (st j : ℕ) : iPar d par g st j 0 = rowP d par 1 g st j 0 :=
  gsum_congr g st fun i w _ _ _ => by rw [(cl_0 w).1, (cl_0 w).2]; split_ifs <;> ring
theorem rPar_1 (par : ℕ) (g : List PairCert.Wave) (st j : ℕ) {y : ℕ} (hy : y < 8) :
    rPar d par g st j (1 + y) = rowP d par 0 g st j (1 + y) - rowP d par 1 g st j (9 + y) ∧ rPar d par g st j (9 + y) = rowP d par 0 g st j (1 + y) + rowP d par 1 g st j (9 + y) := by
  constructor
  · unfold rPar rowP; rw [← gsum_sub]
    exact gsum_congr g st fun i w _ _ _ => by rw [(cl_lo w hy).1, (cl_lo w hy).2]; split_ifs <;> ring
  · unfold rPar rowP; rw [← gsum_add]
    exact gsum_congr g st fun i w _ _ _ => by rw [(cl_hi w hy).1, (cl_hi w hy).2]; split_ifs <;> ring
theorem iPar_1 (par : ℕ) (g : List PairCert.Wave) (st j : ℕ) {y : ℕ} (hy : y < 8) :
    iPar d par g st j (1 + y) = rowP d par 1 g st j (1 + y) + rowP d par 0 g st j (9 + y) ∧ iPar d par g st j (9 + y) = rowP d par 1 g st j (1 + y) - rowP d par 0 g st j (9 + y) := by
  constructor
  · unfold iPar rowP; rw [← gsum_add]
    exact gsum_congr g st fun i w _ _ _ => by rw [(cl_lo w hy).1, (cl_lo w hy).2]; split_ifs <;> ring
  · unfold iPar rowP; rw [← gsum_sub]
    exact gsum_congr g st fun i w _ _ _ => by rw [(cl_hi w hy).1, (cl_hi w hy).2]; split_ifs <;> ring
theorem gsum_zero (g : List PairCert.Wave) (s : ℕ) : gsum (fun _ _ => 0) g s = 0 := by
  rw [gsum_eq]; exact Finset.sum_const_zero
theorem rPar_no (par : ℕ) (g : List PairCert.Wave) (st j y : ℕ) : rPar d par g st j (17 + y) = 0 ∧ iPar d par g st j (17 + y) = 0 := by
  constructor
  · rw [← gsum_zero g st]; exact gsum_congr g st fun i w _ _ _ => by rw [(cl_no w y).1, (cl_no w y).2]; split_ifs <;> ring
  · rw [← gsum_zero g st]; exact gsum_congr g st fun i w _ _ _ => by rw [(cl_no w y).1, (cl_no w y).2]; split_ifs <;> ring

/-- The rows at the position `y`. -/
def reP (d : ℕ → ℕ → ℤ) (g : List PairCert.Wave) (st j y : ℕ) : ℤ :=
  gsum (fun i w => d (2 * i + 0) j * cq (w.q * y) - d (2 * i + 1) j * (if w.up = true then sq (w.q * y) else -sq (w.q * y))) g st
def imP (d : ℕ → ℕ → ℤ) (g : List PairCert.Wave) (st j y : ℕ) : ℤ :=
  gsum (fun i w => d (2 * i + 1) j * cq (w.q * y) + d (2 * i + 0) j * (if w.up = true then sq (w.q * y) else -sq (w.q * y))) g st
/-- The position of the lane `l` in the sum (`f` false) and in the difference. -/
def ypQ (f : Bool) (l : ℕ) : ℕ := if l ≤ 8 then (if f = true then l + 16 else l) else if f = true then 24 - l else 40 - l

theorem trigQ {w : PairCert.Wave} (hq : w.q < 4) (f : Bool) {l : ℕ} (hl : l < 16) :
    (if f = true ∧ w.q % 2 = 1 then -1 else 1) * cl0 w l = cq (w.q * ypQ f l) ∧
      (if f = true ∧ w.q % 2 = 1 then -1 else 1) * cl1 w l = -(if w.up = true then sq (w.q * ypQ f l) else -sq (w.q * ypQ f l)) := by
  obtain ⟨q, up⟩ := w
  have h : ∀ q < 4, ∀ up f : Bool, ∀ l < 16, (if f = true ∧ q % 2 = 1 then -1 else 1) * cl0 ⟨q, up⟩ l = cq (q * ypQ f l) ∧
      (if f = true ∧ q % 2 = 1 then -1 else 1) * cl1 ⟨q, up⟩ l = -(if up = true then sq (q * ypQ f l) else -sq (q * ypQ f l)) := by decide +kernel
  exact h q hq up f l hl

theorem half_re {g : List PairCert.Wave} (hq : ∀ w ∈ g, w.q < 4) (f : Bool) (st j : ℕ) {l : ℕ} (hl : l < 16) :
    (if f = true then rPar d 0 g st j l - rPar d 1 g st j l else rPar d 0 g st j l + rPar d 1 g st j l) = reP d g st j (ypQ f l) := by
  cases f
  · simp only [Bool.false_eq_true, if_false]
    unfold rPar reP; rw [← gsum_add]
    refine gsum_congr g st fun i w hw _ _ => ?_
    have t := trigQ (hq w hw) false hl
    simp only [Bool.false_eq_true, false_and, if_false, one_mul] at t
    rw [← t.1, ← neg_eq_iff_eq_neg.2 t.2]
    rcases Nat.mod_two_eq_zero_or_one w.q with h | h <;> simp [h]
  · simp only [if_true]
    unfold rPar reP; rw [← gsum_sub]
    refine gsum_congr g st fun i w hw _ _ => ?_
    have t := trigQ (hq w hw) true hl
    rw [← t.1, ← neg_eq_iff_eq_neg.2 t.2]
    rcases Nat.mod_two_eq_zero_or_one w.q with h | h
    · simp [h]
    · simp [h]; ring
theorem half_im {g : List PairCert.Wave} (hq : ∀ w ∈ g, w.q < 4) (f : Bool) (st j : ℕ) {l : ℕ} (hl : l < 16) :
    (if f = true then iPar d 0 g st j l - iPar d 1 g st j l else iPar d 0 g st j l + iPar d 1 g st j l) = imP d g st j (ypQ f l) := by
  cases f
  · simp only [Bool.false_eq_true, if_false]
    unfold iPar imP; rw [← gsum_add]
    refine gsum_congr g st fun i w hw _ _ => ?_
    have t := trigQ (hq w hw) false hl
    simp only [Bool.false_eq_true, false_and, if_false, one_mul] at t
    rw [← t.1, ← neg_eq_iff_eq_neg.2 t.2]
    rcases Nat.mod_two_eq_zero_or_one w.q with h | h <;> simp [h] <;> ring
  · simp only [if_true]
    unfold iPar imP; rw [← gsum_sub]
    refine gsum_congr g st fun i w hw _ _ => ?_
    have t := trigQ (hq w hw) true hl
    rw [← t.1, ← neg_eq_iff_eq_neg.2 t.2]
    rcases Nat.mod_two_eq_zero_or_one w.q with h | h
    · simp [h]; ring
    · simp [h]; ring

/- ### 4. The exact rows are the numbers of `Yint` -/

variable {gs : List (List PairCert.Wave)} {z : ℕ → ℕ → ℕ → ℤ × ℤ}

theorem reP_eq {p st : ℕ} (hz : ∀ i < waveNum gs p, ∀ j < n, d (2 * (st + i)) j = (z p i j).1 ∧ d (2 * (st + i) + 1) j = (z p i j).2) {y j : ℕ} (hj : j < n) :
    reP d (gs.getD p []) st j y = (Yint gs (ctN 32421 32) (snN 32421 32) z p y j).1 := by
  rw [reP, gsum_eq, Yint]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := hz i (Finset.mem_range.1 hi) j hj
  simp only [add_zero, h.1, h.2, cqN_eq, sqN_eq, Wave.sg]
  split_ifs <;> ring
theorem imP_eq {p st : ℕ} (hz : ∀ i < waveNum gs p, ∀ j < n, d (2 * (st + i)) j = (z p i j).1 ∧ d (2 * (st + i) + 1) j = (z p i j).2) {y j : ℕ} (hj : j < n) :
    imP d (gs.getD p []) st j y = (Yint gs (ctN 32421 32) (snN 32421 32) z p y j).2 := by
  rw [imP, gsum_eq, Yint]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := hz i (Finset.mem_range.1 hi) j hj
  simp only [add_zero, h.1, h.2, cqN_eq, sqN_eq, Wave.sg]
  split_ifs <;> ring

end E99Hoop.Slim.W4.Q
