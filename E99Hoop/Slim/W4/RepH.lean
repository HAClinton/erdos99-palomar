module

public import E99Hoop.Slim.W4.PosHF
public import E99Hoop.Slim.W4.PackG

@[expose] public section

/-!
# The constants without long divisions are the old ones

`repR_eq`, `dblN_eq`: the doublings give `rep`; `swD_eq`, `convD_eq`: the masks of the swaps and the change of order are those of `PosGF.lean`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

namespace E99Hoop.Slim.W4.H

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S02.Lev

/-- `rep w n` is the number `x` with `x (2^w - 1) = 2^(w n) - 1`. -/
theorem rep_unique {w n x : ℕ} (hw : 0 < w) (h : (x : ℤ) * (2 ^ w - 1) = 2 ^ (w * n) - 1) : x = rep w n := by
  have h1 := rep_mul hw n
  have h2 : (2 : ℤ) ^ w - 1 ≠ 0 := by
    have : (1 : ℤ) < 2 ^ w := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  have h3 : (x : ℤ) = (rep w n : ℕ) := mul_right_cancel₀ h2 (h.trans h1.symm)
  exact_mod_cast h3

theorem dblN_eq (k : ℕ) : ∀ (s x : ℕ), 0 < s → dblN k s x = x * rep s (2 ^ k) := by
  induction k with
  | zero =>
    intro s x hs
    have h : rep s (2 ^ 0) = 1 := (rep_unique (x := 1) hs (by push_cast; ring)).symm
    rw [h, mul_one]; rfl
  | succ k ih =>
    intro s x hs
    have e : dblN (k + 1) s x = dblN k (2 * s) (x + x * 2 ^ s) := by
      show dblN k (2 * s) (x + x <<< s) = _
      rw [Nat.shiftLeft_eq]
    rw [e, ih _ _ (by omega)]
    have h1 := rep_mul (w := 2 * s) (by omega) (2 ^ k)
    have h2 : (1 + 2 ^ s) * rep (2 * s) (2 ^ k) = rep s (2 ^ (k + 1)) := by
      refine rep_unique hs ?_
      push_cast
      have h3 : (2 : ℤ) ^ (2 * s) = 2 ^ s * 2 ^ s := by rw [two_mul, pow_add]
      have h4 : s * 2 ^ (k + 1) = 2 * s * 2 ^ k := by ring
      rw [h4, ← h1, h3]
      ring
    rw [← h2]; ring

/-- `rep 1024 n` by halving `n`. -/
theorem repR_eq' : ∀ (f n : ℕ), n ≤ f → repR f n = rep 1024 n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := by omega
    show 0 = _
    exact rep_unique (by norm_num) (by norm_num)
  | succ f ih =>
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · show 0 = _
      exact rep_unique (by norm_num) (by norm_num)
    · have hb : Nat.beq n 0 = false := by
        rcases h : Nat.beq n 0 with _ | _
        · rfl
        · have := Nat.eq_of_beq_eq_true h; omega
      have e : repR (f + 1) n = rep 1024 (n / 2) + rep 1024 (n / 2) * 2 ^ (1024 * (n / 2)) + n % 2 * 2 ^ (2048 * (n / 2)) := by
        have e1 : repR (f + 1) n = @Bool.rec (fun _ => Nat) (repR f (n / 2) + (repR f (n / 2)) <<< (1024 * (n / 2)) + n % 2 * (1 <<< (2048 * (n / 2)))) 0 (Nat.beq n 0) := rfl
        rw [e1, hb, ih (n / 2) (by omega)]
        show rep 1024 (n / 2) + (rep 1024 (n / 2)) <<< (1024 * (n / 2)) + n % 2 * (1 <<< (2048 * (n / 2))) = _
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
      rw [e]
      refine rep_unique (by norm_num) ?_
      have h1 := rep1024 (n / 2)
      have h2 : (2 : ℤ) ^ (2048 * (n / 2)) = 2 ^ (1024 * (n / 2)) * 2 ^ (1024 * (n / 2)) := by rw [← pow_add]; congr 1; ring
      have h3 : (2 : ℤ) ^ (1024 * n) = 2 ^ (1024 * (n / 2)) * 2 ^ (1024 * (n / 2)) * (2 ^ 1024) ^ (n % 2) := by
        rw [← pow_add, ← pow_mul, ← pow_add]; congr 1; omega
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, h2, h3]
      generalize ((rep 1024 (n / 2) : ℕ) : ℤ) = r at *
      generalize (2 : ℤ) ^ (1024 * (n / 2)) = H at *
      generalize (2 : ℤ) ^ 1024 = Q at *
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h]
      · rw [Nat.cast_zero, pow_zero]; linear_combination (1 + H) * h1
      · rw [Nat.cast_one, pow_one]; linear_combination (1 + H) * h1
theorem repR_eq (n : ℕ) : repR n n = rep 1024 n := repR_eq' n n le_rfl

theorem rep_nest {w a : ℕ} (hw : 0 < w) (ha : 0 < a) (b : ℕ) : rep w a * rep (w * a) b = rep w (a * b) := by
  have h1 := rep_mul hw a
  have h2 := rep_mul (Nat.mul_pos hw ha) b
  refine rep_unique hw ?_
  rw [Nat.cast_mul, ← mul_assoc w a b, ← h2, ← h1]
  ring

theorem blkN_eq {k q : ℕ} (hq : 0 < q) : blkN k q = ((1 <<< (64 * q) - 1) <<< (64 * q)) * rep (128 * q) (2 ^ k) := dblN_eq k (128 * q) _ (by omega)
theorem bitM_eq (n q : ℕ) : bitM n q = ((1 <<< (64 * q) - 1) <<< (64 * q)) * rep (128 * q) (8 * n / q) := by
  show Nat.mul (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 q)) 1) (Nat.mul 64 q)) (repS (Nat.mul 128 q) (Nat.div (Nat.mul 8 n) q)) = _
  rw [repS_eq]; rfl

theorem swD_eq {n p k : ℕ} (hn : 0 < n) (hp : 0 < p) (h : p * 2 ^ k = 8) : swD n p k = swOf n p := by
  have e1 : blkN k (Nat.mul n p) = bitM n (Nat.mul n p) := by
    show blkN k (n * p) = bitM n (n * p)
    rw [blkN_eq (Nat.mul_pos hn hp), bitM_eq, show 8 * n = n * p * 2 ^ k by rw [mul_assoc, h, mul_comm], Nat.mul_div_cancel_left _ (Nat.mul_pos hn hp)]
  have e2 : Nat.mul (blkN k p) (repR n n) = bitM n p := by
    show blkN k p * repR n n = bitM n p
    rw [blkN_eq hp, bitM_eq, repR_eq, show 8 * n = p * (2 ^ k * n) by rw [← mul_assoc, h], Nat.mul_div_cancel_left _ hp, ← rep_nest (by omega) (by positivity) n,
      show 128 * p * 2 ^ k = 1024 by (rw [mul_assoc, h]; norm_num), mul_assoc]
  unfold swD swOf
  rw [e1, e2]
theorem convD_eq {n : ℕ} (hn : 0 < n) (Z : ℕ) : convD n Z = convG n Z := by
  unfold convD convG
  rw [swD_eq hn (by norm_num) (by norm_num), swD_eq hn (by norm_num) (by norm_num), swD_eq hn (by norm_num) (by norm_num), swD_eq hn (by norm_num) (by norm_num)]

end E99Hoop.Slim.W4.H
