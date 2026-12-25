module

public import E99Hoop.Slim.W4.RowE

@[expose] public section

/-!
# The two halves of the rows put together, and the cut

* `land_blk`: some lanes of every block; `reE_val`, `imE_val`: the rows at `y` and `-y` from the halves `[A | B']`, `[A' | B]`;
* `cutE_Ge`: the cut by `2^17`; `rel_re`, `rel_im`: these rows are the exact sums of `PosGS.lean` at the position `ylE l` of the lane `l`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

namespace E99Hoop.Slim.W4.E

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S02.Lev
open E99Hoop.Slim.W4.H

variable {n : ℕ}

/- ### 1. Some lanes of every block -/

theorem blk_bd {e : ℕ → ℤ} (he : ∀ y < 24, 0 ≤ e y ∧ e y < 2 ^ 42) : 0 ≤ pz 42 24 e ∧ pz 42 24 e < 2 ^ 1024 := by
  constructor
  · exact Finset.sum_nonneg fun y hy => mul_nonneg (he y (Finset.mem_range.1 hy)).1 (by positivity)
  · have h1 := abs_block fun y hy => abs_lt.2 ⟨by linarith [(he y hy).1], (he y hy).2⟩
    have h2 : (2 : ℤ) ^ 1008 ≤ 2 ^ 1024 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith [(abs_le.1 h1).2]

theorem land_blk {x : ℕ} {G : ℤ} {e : ℕ → ℕ → ℤ} (hx : (x : ℤ) = G * 2 ^ (1024 * n) + pn n e) (he : ∀ j < n, ∀ y < 24, 0 ≤ e j y ∧ e j y < 2 ^ 42) {s c : ℕ} (hs : s + c ≤ 24) :
    ((x &&& (2 ^ (42 * s) * (2 ^ (42 * c) - 1) * rep 1024 n) : ℕ) : ℤ) = pz 1024 n fun j => 2 ^ (42 * s) * pz 42 c fun i => e j (s + i) := by
  have hb0 : ∀ j < n, 0 ≤ pz 42 24 (e j) := fun j hj => (blk_bd (he j hj)).1
  have hb1 : ∀ j < n, pz 42 24 (e j) < 2 ^ 1024 := fun j hj => (blk_bd (he j hj)).2
  have hp0 : 0 ≤ pn n e := Finset.sum_nonneg fun j hj => mul_nonneg (hb0 j (Finset.mem_range.1 hj)) (by positivity)
  have hp1 : pn n e < 2 ^ (1024 * n) := (abs_lt.1 (abs_pn fun j hj y hy => abs_lt.2 ⟨by linarith [(he j hj y hy).1], (he j hj y hy).2⟩)).2
  have hP : IsPack 1024 n (x % 2 ^ (1024 * n)) (fun j => pz 42 24 (e j)) := by
    show ((x % 2 ^ (1024 * n) : ℕ) : ℤ) = pn n e
    rw [Int.natCast_mod, Nat.cast_pow, Nat.cast_ofNat, hx, add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hp0 hp1]
  have hμ1 : 2 ^ (42 * s) * (2 ^ (42 * c) - 1) < 2 ^ 1024 := by
    calc 2 ^ (42 * s) * (2 ^ (42 * c) - 1) < 2 ^ (42 * s) * 2 ^ (42 * c) := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (by positivity) one_pos) (by positivity)
      _ = 2 ^ (42 * (s + c)) := by rw [← pow_add]; congr 1; ring
      _ ≤ 2 ^ 1024 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hM : 2 ^ (42 * s) * (2 ^ (42 * c) - 1) * rep 1024 n < 2 ^ (1024 * n) :=
    (const_pack (w := 1024) (by norm_num) n _).lt (fun _ _ => Int.natCast_nonneg _) (fun _ _ => by exact_mod_cast hμ1)
  have h1 : x &&& (2 ^ (42 * s) * (2 ^ (42 * c) - 1) * rep 1024 n) = (x % 2 ^ (1024 * n)) &&& (2 ^ (42 * s) * (2 ^ (42 * c) - 1) * rep 1024 n) := by
    generalize 2 ^ (42 * s) * (2 ^ (42 * c) - 1) * rep 1024 n = M at hM
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow]
    by_cases hi : i < 1024 * n
    · simp [hi]
    · rw [Nat.testBit_lt_two_pow (hM.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)))]; simp
  have h2 := H.cut_blocks (s := 0) (by norm_num) (by rw [Nat.sub_zero]; exact hμ1) hP hb0 hb1
  rw [Nat.shiftRight_zero] at h2
  unfold IsPack at h2
  rw [h1, h2]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  beta_reduce
  rw [Nat.shiftRight_zero, LPack.and_shift]
  have hpj : IsPack 42 24 (pz 42 24 (e j)).toNat (e j) := Int.toNat_of_nonneg (hb0 j hj)
  have a1 := hpj.drop (fun i hi => (he j hj i hi).1) (fun i hi => (he j hj i hi).2) s
  have a2 := a1.take (m := c) (fun i hi => (he j hj _ (by omega)).1) (fun i hi => (he j hj _ (by omega)).2) (by omega)
  unfold IsPack at a2
  rw [Nat.cast_mul, a2, Nat.cast_pow, Nat.cast_ofNat]; rfl

/- ### 2. The constants -/

theorem lo_eq (n : ℕ) : (ceOf n).lo = 2 ^ (42 * 0) * (2 ^ (42 * 13) - 1) * rep 1024 n := by
  show Nat.sub (Nat.shiftLeft 1 546) 1 * repR n n = _
  rw [repR_eq, show Nat.sub (Nat.shiftLeft 1 546) 1 = 2 ^ (42 * 0) * (2 ^ (42 * 13) - 1) by decide +kernel]
theorem mi_eq (n : ℕ) : (ceOf n).mi = 2 ^ (42 * 1) * (2 ^ (42 * 11) - 1) * rep 1024 n := by
  show Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 462) 1) 42 * repR n n = _
  rw [repR_eq, show Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 462) 1) 42 = 2 ^ (42 * 1) * (2 ^ (42 * 11) - 1) by decide +kernel]
theorem hi_eq (n : ℕ) : (ceOf n).hi = 2 ^ (42 * 13) * (2 ^ (42 * 11) - 1) * rep 1024 n := by
  show Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 462) 1) 546 * repR n n = _
  rw [repR_eq, show Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 462) 1) 546 = 2 ^ (42 * 13) * (2 ^ (42 * 11) - 1) by decide +kernel]

/-- `11` lanes, all one. -/
def o11 : ℤ := pz 42 11 fun _ => 1

theorem cst_val {κ : ℕ} {t : ℤ} (h : (κ : ℤ) = t) : ((κ * repR n n : ℕ) : ℤ) = pz 1024 n fun _ => t := by
  rw [repR_eq, Nat.cast_mul, h, pz_const (by norm_num)]
theorem kp_val (n : ℕ) : (((ceOf n).kp : ℕ) : ℤ) = pz 1024 n fun _ => pz 42 24 (fun _ => 2 ^ 16) + 2 ^ 42 * (2 ^ 41 * o11) :=
  cst_val (κ := Nat.add (Nat.mul 65536 (repS 42 24)) (Nat.shiftLeft (Nat.mul 2199023255552 (repS 42 11)) 42)) (by decide +kernel)
theorem kn_val (n : ℕ) : (((ceOf n).kn : ℕ) : ℤ) = pz 1024 n fun _ => 2 ^ 546 * (2 ^ 41 * o11) :=
  cst_val (κ := Nat.shiftLeft (Nat.mul 2199023255552 (repS 42 11)) 546) (by decide +kernel)
theorem jp_val (n : ℕ) : (((ceOf n).jp : ℕ) : ℤ) = pz 1024 n fun _ => pz 42 24 (fun _ => 2 ^ 16) + 2 ^ 546 * (2 ^ 41 * o11) :=
  cst_val (κ := Nat.add (Nat.mul 65536 (repS 42 24)) (Nat.shiftLeft (Nat.mul 2199023255552 (repS 42 11)) 546)) (by decide +kernel)
theorem jn_val (n : ℕ) : (((ceOf n).jn : ℕ) : ℤ) = pz 1024 n fun _ => 2 ^ 42 * (2 ^ 41 * o11) :=
  cst_val (κ := Nat.shiftLeft (Nat.mul 2199023255552 (repS 42 11)) 42) (by decide +kernel)

/- ### 3. The halves put together -/

theorem split13 (f : ℕ → ℤ) : pz 42 13 f = f 0 + 2 ^ 42 * pz 42 11 (fun i => f (1 + i)) + 2 ^ 504 * f 12 := by
  simp only [pz, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring
theorem split24 (f : ℕ → ℤ) : pz 42 24 f = f 0 + 2 ^ 42 * pz 42 11 (fun i => f (1 + i)) + 2 ^ 504 * f 12 + 2 ^ 546 * pz 42 11 (fun i => f (13 + i)) := by
  simp only [pz, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring
theorem c11 (c : ℤ) (g : ℕ → ℤ) : pz 42 11 (fun i => c + g i) = c * o11 + pz 42 11 g := by
  rw [pz_add]; congr 1
  rw [o11, ← pz_smul]; exact pz_congr fun _ _ => by ring

/-- One block: `P` holds the lanes 0 … 12 of the first row, `Q` its lanes 1 … 11 moved up, `T` the lanes 13 … 23 of the second row. -/
theorem blk_eq {a b r : ℕ → ℤ} {σ : ℤ} (h0 : r 0 = a 0) (h12 : r 12 = a 12) (h1 : ∀ y < 11, r (1 + y) = a (1 + y) + σ * b (13 + y)) (h2 : ∀ y < 11, r (13 + y) = a (1 + y) - σ * b (13 + y)) :
    pz 42 24 (fun l => 2 ^ 41 + 2 ^ 16 + r l) = pz 42 13 (fun l => 2 ^ 41 + a l) + 2 ^ 504 * (2 ^ 42 * pz 42 11 fun i => 2 ^ 41 + a (1 + i)) + pz 42 24 (fun _ => 2 ^ 16) +
      σ * (2 ^ 42 * (pz 42 11 fun i => 2 ^ 41 + b (13 + i)) - 2 ^ 546 * (pz 42 11 fun i => 2 ^ 41 + b (13 + i))) - σ * (2 ^ 42 * (2 ^ 41 * o11) - 2 ^ 546 * (2 ^ 41 * o11)) := by
  rw [split24, split13, split24 (fun _ => 2 ^ 16)]
  have e1 : pz 42 11 (fun i => 2 ^ 41 + 2 ^ 16 + r (1 + i)) = (2 ^ 41 + 2 ^ 16) * o11 + (pz 42 11 (fun i => a (1 + i)) + σ * pz 42 11 (fun i => b (13 + i))) := by
    rw [c11, ← pz_smul, ← pz_add]; exact congrArg _ (pz_congr h1)
  have e2 : pz 42 11 (fun i => 2 ^ 41 + 2 ^ 16 + r (13 + i)) = (2 ^ 41 + 2 ^ 16) * o11 + (pz 42 11 (fun i => a (1 + i)) - σ * pz 42 11 (fun i => b (13 + i))) := by
    rw [c11, ← pz_smul, ← pz_sub]; exact congrArg _ (pz_congr h2)
  have e3 : pz 42 11 (fun _ => (2 : ℤ) ^ 16) = 2 ^ 16 * o11 := by rw [o11, ← pz_smul]; exact pz_congr fun _ _ => by ring
  beta_reduce
  rw [e1, e2, e3, c11, c11, h0, h12]
  ring

section Comb

variable {U W : ℕ} {G G' : ℤ} {a b r : ℕ → ℕ → ℤ}

theorem bias_bd {a : ℕ → ℕ → ℤ} (ha : ∀ j < n, ∀ l < 24, |a j l| ≤ 2 ^ 40) : ∀ j < n, ∀ l < 24, 0 ≤ 2 ^ 41 + a j l ∧ 2 ^ 41 + a j l < 2 ^ 42 := fun j hj l hl => by
  have h := abs_le.1 (ha j hj l hl)
  constructor <;> linarith [h.1, h.2]

/-- The upper half of a row, as a multiple of `2^504`. -/
theorem hi_half {x : ℕ} {G : ℤ} {b : ℕ → ℕ → ℤ} (hx : (x : ℤ) = G * 2 ^ (1024 * n) + pn n (fun j l => 2 ^ 41 + b j l)) (hb : ∀ j < n, ∀ l < 24, |b j l| ≤ 2 ^ 40) :
    ((x &&& (ceOf n).hi : ℕ) : ℤ) = pz 1024 n (fun j => 2 ^ 546 * pz 42 11 fun i => 2 ^ 41 + b j (13 + i)) ∧
      (((x &&& (ceOf n).hi) >>> 504 : ℕ) : ℤ) = pz 1024 n (fun j => 2 ^ 42 * pz 42 11 fun i => 2 ^ 41 + b j (13 + i)) := by
  have hB := bias_bd hb
  have p := land_blk hx hB (s := 13) (c := 11) (by norm_num)
  rw [← hi_eq] at p
  refine ⟨p, ?_⟩
  have hT0 : 0 ≤ pz 1024 n (fun j => 2 ^ 42 * pz 42 11 fun i => 2 ^ 41 + b j (13 + i)) := Finset.sum_nonneg fun j hj => mul_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i hi => mul_nonneg (hB j (Finset.mem_range.1 hj) _ (by have := Finset.mem_range.1 hi; omega)).1 (by positivity))) (by positivity)
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le hT0
  have h : (x &&& (ceOf n).hi) = 2 ^ 504 * t := by
    have h' : ((x &&& (ceOf n).hi : ℕ) : ℤ) = ((2 ^ 504 * t : ℕ) : ℤ) := by
      rw [p, Nat.cast_mul, ← ht, Nat.cast_pow, Nat.cast_ofNat, ← pz_smul]
      exact pz_congr fun j _ => by
        rw [← mul_assoc, ← pow_add]
    exact_mod_cast h'
  rw [h, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by positivity), ht]

/-- A difference of sums that isn't negative is the difference of whole numbers. -/
theorem sub_val {x A B C K H k : ℕ} {t : ℤ} (e : x = A + B * 2 ^ 504 + C + K - (H + k)) (h : (A : ℤ) + (B : ℤ) * (2 : ℤ) ^ 504 + (C : ℤ) + (K : ℤ) - ((H : ℤ) + (k : ℤ)) = t) (h0 : 0 ≤ t) :
    (x : ℤ) = t := by
  have c1 : ((A + B * 2 ^ 504 + C + K : ℕ) : ℤ) = (A : ℤ) + (B : ℤ) * (2 : ℤ) ^ 504 + (C : ℤ) + (K : ℤ) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have c2 : ((H + k : ℕ) : ℤ) = (H : ℤ) + (k : ℤ) := Nat.cast_add _ _
  have hle : H + k ≤ A + B * 2 ^ 504 + C + K := by
    have h1 : ((H + k : ℕ) : ℤ) ≤ ((A + B * 2 ^ 504 + C + K : ℕ) : ℤ) := by rw [c1, c2]; linarith
    exact_mod_cast h1
  rw [e, Nat.cast_sub hle, c1, c2, h]

theorem lanes_nonneg (hr : ∀ j < n, ∀ l < 24, |r j l| ≤ 2 ^ 40) : 0 ≤ pn n fun j l => 2 ^ 41 + 2 ^ 16 + r j l := by
  have h2 : ∀ (w m : ℕ) (f : ℕ → ℤ), (∀ i < m, 0 ≤ f i) → 0 ≤ pz w m f := fun w m f h =>
    Finset.sum_nonneg fun i hi => mul_nonneg (h i (Finset.mem_range.1 hi)) (pow_nonneg (by norm_num) _)
  refine h2 1024 n _ fun j hj => h2 42 24 _ fun l hl => ?_
  have h := abs_le.1 (hr j hj l hl)
  show (0 : ℤ) ≤ 2 ^ 41 + 2 ^ 16 + r j l
  linarith [h.1]

theorem reE_val (hU : (U : ℤ) = G * 2 ^ (1024 * n) + pn n (fun j l => 2 ^ 41 + a j l)) (hW : (W : ℤ) = G' * 2 ^ (1024 * n) + pn n (fun j l => 2 ^ 41 + b j l))
    (ha : ∀ j < n, ∀ l < 24, |a j l| ≤ 2 ^ 40) (hb : ∀ j < n, ∀ l < 24, |b j l| ≤ 2 ^ 40) (hr : ∀ j < n, ∀ l < 24, |r j l| ≤ 2 ^ 40)
    (h0 : ∀ j < n, r j 0 = a j 0 ∧ r j 12 = a j 12) (h1 : ∀ j < n, ∀ y < 11, r j (1 + y) = a j (1 + y) - b j (13 + y) ∧ r j (13 + y) = a j (1 + y) + b j (13 + y)) :
    ((reE (ceOf n) U W : ℕ) : ℤ) = pn n fun j l => 2 ^ 41 + 2 ^ 16 + r j l := by
  have p1 := land_blk hU (bias_bd ha) (s := 0) (c := 13) (by norm_num)
  have p2 := land_blk hU (bias_bd ha) (s := 1) (c := 11) (by norm_num)
  rw [← lo_eq] at p1
  rw [← mi_eq] at p2
  obtain ⟨p3, p4⟩ := hi_half hW hb
  have key : ((U &&& (ceOf n).lo : ℕ) : ℤ) + ((U &&& (ceOf n).mi : ℕ) : ℤ) * (2 : ℤ) ^ 504 + ((W &&& (ceOf n).hi : ℕ) : ℤ) + (((ceOf n).kp : ℕ) : ℤ) -
      ((((W &&& (ceOf n).hi) >>> 504 : ℕ) : ℤ) + (((ceOf n).kn : ℕ) : ℤ)) = pn n fun j l => 2 ^ 41 + 2 ^ 16 + r j l := by
    rw [p1, p2, p3, p4, kp_val, kn_val, mul_comm (pz 1024 n _) (2 ^ 504), ← pz_smul, ← pz_add, ← pz_add, ← pz_add, ← pz_add, ← pz_sub]
    refine pz_congr fun j hj => ?_
    rw [blk_eq (a := a j) (b := b j) (r := r j) (σ := -1) (h0 j hj).1 (h0 j hj).2 (fun y hy => by rw [(h1 j hj y hy).1]; ring) (fun y hy => by rw [(h1 j hj y hy).2]; ring)]
    simp only [Nat.zero_add, mul_zero, pow_zero, one_mul, mul_one]
    ring
  have h0' := lanes_nonneg hr
  have e : reE (ceOf n) U W = ((U &&& (ceOf n).lo) + (U &&& (ceOf n).mi) <<< 504 + (W &&& (ceOf n).hi) + (ceOf n).kp) - ((W &&& (ceOf n).hi) >>> 504 + (ceOf n).kn) := rfl
  rw [Nat.shiftLeft_eq] at e
  exact sub_val e key h0'

theorem imE_val (hU : (U : ℤ) = G * 2 ^ (1024 * n) + pn n (fun j l => 2 ^ 41 + a j l)) (hW : (W : ℤ) = G' * 2 ^ (1024 * n) + pn n (fun j l => 2 ^ 41 + b j l))
    (ha : ∀ j < n, ∀ l < 24, |a j l| ≤ 2 ^ 40) (hb : ∀ j < n, ∀ l < 24, |b j l| ≤ 2 ^ 40) (hr : ∀ j < n, ∀ l < 24, |r j l| ≤ 2 ^ 40)
    (h0 : ∀ j < n, r j 0 = b j 0 ∧ r j 12 = b j 12) (h1 : ∀ j < n, ∀ y < 11, r j (1 + y) = b j (1 + y) + a j (13 + y) ∧ r j (13 + y) = b j (1 + y) - a j (13 + y)) :
    ((imE (ceOf n) U W : ℕ) : ℤ) = pn n fun j l => 2 ^ 41 + 2 ^ 16 + r j l := by
  have p1 := land_blk hW (bias_bd hb) (s := 0) (c := 13) (by norm_num)
  have p2 := land_blk hW (bias_bd hb) (s := 1) (c := 11) (by norm_num)
  rw [← lo_eq] at p1
  rw [← mi_eq] at p2
  obtain ⟨p3, p4⟩ := hi_half hU ha
  have key : ((W &&& (ceOf n).lo : ℕ) : ℤ) + ((W &&& (ceOf n).mi : ℕ) : ℤ) * (2 : ℤ) ^ 504 + (((U &&& (ceOf n).hi) >>> 504 : ℕ) : ℤ) + (((ceOf n).jp : ℕ) : ℤ) -
      (((U &&& (ceOf n).hi : ℕ) : ℤ) + (((ceOf n).jn : ℕ) : ℤ)) = pn n fun j l => 2 ^ 41 + 2 ^ 16 + r j l := by
    rw [p1, p2, p3, p4, jp_val, jn_val, mul_comm (pz 1024 n _) (2 ^ 504), ← pz_smul, ← pz_add, ← pz_add, ← pz_add, ← pz_add, ← pz_sub]
    refine pz_congr fun j hj => ?_
    rw [blk_eq (a := b j) (b := a j) (r := r j) (σ := 1) (h0 j hj).1 (h0 j hj).2 (fun y hy => by rw [(h1 j hj y hy).1]; ring) (fun y hy => by rw [(h1 j hj y hy).2]; ring)]
    simp only [Nat.zero_add, mul_zero, pow_zero, one_mul, mul_one]
    ring
  have h0' := lanes_nonneg hr
  have e : imE (ceOf n) U W = ((W &&& (ceOf n).lo) + (W &&& (ceOf n).mi) <<< 504 + (U &&& (ceOf n).hi) >>> 504 + (ceOf n).jp) - ((U &&& (ceOf n).hi) + (ceOf n).jn) := rfl
  rw [Nat.shiftLeft_eq] at e
  exact sub_val e key h0'

end Comb

/- ### 4. The cut -/

theorem kf_val (hn : 0 < n) {g : ℕ} (hg : 1 ≤ g) : (((cmD n).kf g : ℕ) : ℤ) = g * 2 ^ (1024 * n) - 2 ^ 24 * ((rep 42 24 : ℕ) * (rep 1024 n : ℕ)) := by
  have hR := rep1024 n
  have e1 : (cmD n).kf g = g * 2 ^ (1024 * n) - 16777216 * (rep 42 24 * rep 1024 n) := by
    show Nat.sub (Nat.mul g (Nat.shiftLeft 1 (Nat.mul 1024 n))) (Nat.mul 16777216 (Nat.mul (repS 42 24) (repR n n))) = _
    rw [repS_eq, repR_eq]
    show g * (1 <<< (1024 * n)) - 16777216 * (rep 42 24 * rep 1024 n) = _
    rw [Nat.shiftLeft_eq, one_mul]
  have hle : 16777216 * (rep 42 24 * rep 1024 n) ≤ g * 2 ^ (1024 * n) := by
    have hr : 16777216 * rep 42 24 ≤ 2 ^ 1024 - 1 := by decide +kernel
    have h3 : ((16777216 * (rep 42 24 * rep 1024 n) : ℕ) : ℤ) ≤ ((g * 2 ^ (1024 * n) : ℕ) : ℤ) := by
      have h4 : ((16777216 * rep 42 24 : ℕ) : ℤ) ≤ 2 ^ 1024 - 1 := by
        have := (Nat.cast_le (α := ℤ)).2 hr
        rw [Nat.cast_sub (Nat.one_le_two_pow)] at this
        exact_mod_cast this
      have h5 : ((16777216 * rep 42 24 : ℕ) : ℤ) * (rep 1024 n : ℕ) ≤ (2 ^ 1024 - 1) * (rep 1024 n : ℕ) := mul_le_mul_of_nonneg_right h4 (Int.natCast_nonneg _)
      have h6 : (2 : ℤ) ^ (1024 * n) ≤ g * 2 ^ (1024 * n) := by
        have : (1 : ℤ) ≤ g := by exact_mod_cast hg
        nlinarith [(by positivity : (0 : ℤ) < 2 ^ (1024 * n))]
      have h7 : ((2 : ℤ) ^ 1024 - 1) * (rep 1024 n : ℕ) = 2 ^ (1024 * n) - 1 := by rw [← hR]; ring
      push_cast at h5 ⊢
      linarith
    exact_mod_cast h3
  rw [e1, Nat.cast_sub hle]
  push_cast; ring

theorem cutE_Ge (hn : 0 < n) {g : ℕ} (hg : 1 ≤ g) {x : ℕ} {r : ℕ → ℕ → ℤ} (hr : ∀ j < n, ∀ y < 24, |r j y| ≤ 2 ^ 40) (hx : (x : ℤ) = pn n fun j l => 2 ^ 41 + 2 ^ 16 + r j l) :
    Ge n (cutE (ceOf n) (cmD n) g x) g (fun j l => (r j l + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608 := by
  have he0 : ∀ j < n, ∀ y < 24, 0 ≤ 2 ^ 41 + 2 ^ 16 + r j y ∧ 2 ^ 41 + 2 ^ 16 + r j y < 2 ^ 42 := fun j hj y hy => by
    have := abs_le.1 (hr j hj y hy)
    constructor <;> linarith [this.1, this.2]
  refine ⟨?_, fun j hj y hy => ?_⟩
  · have hP : IsPack 1024 n x (fun j => pz 42 24 fun l => 2 ^ 41 + 2 ^ 16 + r j l) := hx
    have hml : (ceOf n).ml = 33554431 * rep 42 24 * rep 1024 n := by
      show Nat.mul (Nat.mul 33554431 (repS 42 24)) (repR n n) = _
      rw [repS_eq, repR_eq]; rfl
    have hm := H.cut_blocks (μ := 33554431 * rep 42 24) (s := 17) (by norm_num) (by decide +kernel) hP (fun j hj => (blk_bd (he0 j hj)).1) (fun j hj => (blk_bd (he0 j hj)).2)
    unfold IsPack at hm
    have e1 : cutE (ceOf n) (cmD n) g x = ((x >>> 17) &&& (33554431 * rep 42 24 * rep 1024 n)) + (cmD n).kf g := by
      show ((x >>> 17) &&& (ceOf n).ml) + (cmD n).kf g = _
      rw [hml]
    have hc := pn_const n (2 ^ 24)
    have e2 : ∑ j ∈ Finset.range n, (((pz 42 24 fun l => 2 ^ 41 + 2 ^ 16 + r j l).toNat >>> 17 &&& (33554431 * rep 42 24) : ℕ) : ℤ) * 2 ^ (1024 * j) =
        pn n (fun j y => (2 ^ 41 + 2 ^ 16 + r j y) / 2 ^ 17) :=
      Finset.sum_congr rfl fun j hj => by
        have hj := Finset.mem_range.1 hj
        have hp : IsPack 42 24 (pz 42 24 fun l => 2 ^ 41 + 2 ^ 16 + r j l).toNat (fun l => 2 ^ 41 + 2 ^ 16 + r j l) := Int.toNat_of_nonneg (blk_bd (he0 j hj)).1
        have h2 := hp.mask (s := 17) (m := 25) (by norm_num) (fun y hy => (he0 j hj y hy).1) (fun y hy => (he0 j hj y hy).2) (by norm_num) (fun y hy => (he0 j hj y hy).2)
        exact congrArg (· * (2 : ℤ) ^ (1024 * j)) h2
    have e3 : pn n (fun j y => (2 ^ 41 + 2 ^ 16 + r j y) / 2 ^ 17) = pn n (fun j y => (r j y + 2 ^ 16) / 2 ^ 17) + pn n (fun _ _ => 2 ^ 24) := by
      rw [← pn_add]
      refine pn_congr fun j hj y hy => ?_
      rw [show (2 : ℤ) ^ 41 + 2 ^ 16 + r j y = r j y + 2 ^ 16 + 2 ^ 24 * 2 ^ 17 by ring, Int.add_mul_ediv_right _ _ (by positivity)]
    rw [e1, Nat.cast_add, kf_val hn hg, hm, e2, e3, hc]
    ring
  · have h1 := abs_le.1 (hr j hj y hy)
    norm_num at h1 ⊢
    omega

/- ### 5. The lanes and the positions `y` -/

/-- The position of the lane `l`. -/
def ylE (l : ℕ) : ℕ := if l ≤ 12 then l else 36 - l

theorem trig0 : ∀ q < 4, snv (q * 0) = 0 ∧ snv (q * 12) = 0 := by decide
theorem trig24 : ∀ q < 4, ∀ y < 11, ctv (q * (23 - y)) = ctv (q * (1 + y)) ∧ snv (q * (23 - y)) = -snv (q * (1 + y)) := by decide

variable {d : ℕ → ℕ → ℤ}

theorem rvF (g : List PairCert.Wave) (s j y : ℕ) :
    rvN d (tNG false g s) j y = gsum (fun i w => d (2 * i) j * ctv (w.q * y) + d (2 * i + 1) j * (if w.up = true then -snv (w.q * y) else snv (w.q * y))) g s := by
  rw [rvN, tNG_F]
  simp only [fN_c, fN_s, Bool.false_eq_true, if_false]
theorem rvT (g : List PairCert.Wave) (s j y : ℕ) :
    rvN d (tNG true g s) j y = gsum (fun i w => d (2 * i + 1) j * ctv (w.q * y) + d (2 * i) j * (if notB w.up = true then -snv (w.q * y) else snv (w.q * y))) g s := by
  rw [rvN, tNG_T]
  simp only [fN_c, fN_s, Bool.false_eq_true, if_false]

theorem clE_lo (w : PairCert.Wave) {l : ℕ} (h : l ≤ 12) : clE w l = ctv (w.q * l) := by unfold clE; rw [if_pos h]
theorem clE_hi (w : PairCert.Wave) (y : ℕ) : clE w (13 + y) = if w.up = true then snv (w.q * (1 + y)) else -snv (w.q * (1 + y)) := by
  unfold clE; rw [if_neg (by omega), show 13 + y - 12 = 1 + y by omega]

theorem rel_re {g : List PairCert.Wave} (hq : ∀ w ∈ g, w.q < 4) (s j : ℕ) :
    (rvN d (tNG false g s) j (ylE 0) = rowX d 0 g s j 0 ∧ rvN d (tNG false g s) j (ylE 12) = rowX d 0 g s j 12) ∧
    ∀ y < 11, rvN d (tNG false g s) j (ylE (1 + y)) = rowX d 0 g s j (1 + y) - rowX d 1 g s j (13 + y) ∧
      rvN d (tNG false g s) j (ylE (13 + y)) = rowX d 0 g s j (1 + y) + rowX d 1 g s j (13 + y) := by
  refine ⟨⟨?_, ?_⟩, fun y hy => ⟨?_, ?_⟩⟩
  · rw [rvF]; unfold rowX
    refine gsum_congr g s fun i w hw _ _ => ?_
    rw [show ylE 0 = 0 from rfl, clE_lo w (by norm_num), (trig0 _ (hq w hw)).1, add_zero]
    split_ifs <;> ring
  · rw [rvF]; unfold rowX
    refine gsum_congr g s fun i w hw _ _ => ?_
    rw [show ylE 12 = 12 from rfl, clE_lo w (by norm_num), (trig0 _ (hq w hw)).2, add_zero]
    split_ifs <;> ring
  · rw [rvF]; unfold rowX
    rw [← gsum_sub]
    refine gsum_congr g s fun i w hw _ _ => ?_
    rw [show ylE (1 + y) = 1 + y by unfold ylE; rw [if_pos (by omega)], clE_lo w (by omega), clE_hi, add_zero]
    split_ifs <;> ring
  · rw [rvF]; unfold rowX
    rw [← gsum_add]
    refine gsum_congr g s fun i w hw _ _ => ?_
    have h := trig24 _ (hq w hw) y hy
    rw [show ylE (13 + y) = 23 - y by unfold ylE; rw [if_neg (by omega)]; omega, clE_lo w (by omega), clE_hi, h.1, h.2, add_zero]
    split_ifs <;> ring
theorem rel_im {g : List PairCert.Wave} (hq : ∀ w ∈ g, w.q < 4) (s j : ℕ) :
    (rvN d (tNG true g s) j (ylE 0) = rowX d 1 g s j 0 ∧ rvN d (tNG true g s) j (ylE 12) = rowX d 1 g s j 12) ∧
    ∀ y < 11, rvN d (tNG true g s) j (ylE (1 + y)) = rowX d 1 g s j (1 + y) + rowX d 0 g s j (13 + y) ∧
      rvN d (tNG true g s) j (ylE (13 + y)) = rowX d 1 g s j (1 + y) - rowX d 0 g s j (13 + y) := by
  refine ⟨⟨?_, ?_⟩, fun y hy => ⟨?_, ?_⟩⟩
  · rw [rvT]; unfold rowX
    refine gsum_congr g s fun i w hw _ _ => ?_
    rw [show ylE 0 = 0 from rfl, clE_lo w (by norm_num), (trig0 _ (hq w hw)).1]
    split_ifs <;> ring
  · rw [rvT]; unfold rowX
    refine gsum_congr g s fun i w hw _ _ => ?_
    rw [show ylE 12 = 12 from rfl, clE_lo w (by norm_num), (trig0 _ (hq w hw)).2]
    split_ifs <;> ring
  · rw [rvT]; unfold rowX
    rw [← gsum_add]
    refine gsum_congr g s fun i w hw _ _ => ?_
    rw [show ylE (1 + y) = 1 + y by unfold ylE; rw [if_pos (by omega)], clE_lo w (by omega), clE_hi, add_zero]
    cases w.up <;> simp [notB]
  · rw [rvT]; unfold rowX
    rw [← gsum_sub]
    refine gsum_congr g s fun i w hw _ _ => ?_
    have h := trig24 _ (hq w hw) y hy
    rw [show ylE (13 + y) = 23 - y by unfold ylE; rw [if_neg (by omega)]; omega, clE_lo w (by omega), clE_hi, h.1, h.2, add_zero]
    cases w.up
    · simp [notB]
    · simp [notB]; ring

end E99Hoop.Slim.W4.E
