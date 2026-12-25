module

public import E99Hoop.Slim.W4.PackZ
public import E99Hoop.Slim.W4.PosGF

@[expose] public section

/-!
# The change of order in front of `posG`: masks of whole lanes and one masked swap

* `Lm N P M`: the number `M` has all bits of the lanes `D < N` with `P D`, none of the others (lanes of 64 bits); complement, meet, the regular masks `bitM`;
* `swap1_pack`: a masked swap, on the digits;
* `convOK n`: the arithmetic of the lane numbers for `n` turns, one kernel check for each `n`; `conv_pack`: what `convG` does to the lanes when it holds.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

namespace E99Hoop.Slim.W4

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S02.Lev

/- ### 1. Masks of whole lanes -/

/-- All bits of the lanes `D < N` with `P D`, no other bit. -/
def Lm (N : ℕ) (P : ℕ → Bool) (M : ℕ) : Prop := IsPack 64 N M fun D => if P D then 2 ^ 64 - 1 else 0

variable {N M M' x : ℕ} {P Q : ℕ → Bool} {g : ℕ → ℤ}

theorem Lm.congr (h : Lm N P M) (e : ∀ D < N, P D = Q D) : Lm N Q M := IsPack.congr h fun D hD => by rw [e D hD]

/-- A mask of whole lanes on a number of whole lanes. -/
theorem Lm.land (h : Lm N P M) (hx : IsPack 64 N x g) (h0 : ∀ D < N, 0 ≤ g D) (h1 : ∀ D < N, g D < 2 ^ 64) : IsPack 64 N (x &&& M) fun D => if P D then g D else 0 := by
  have hb : ∀ D < N, (0 : ℤ) ≤ (if P D then 2 ^ 64 - 1 else 0) := fun D _ => by split_ifs <;> norm_num
  have hb' : ∀ D < N, (if P D then (2 : ℤ) ^ 64 - 1 else 0) < 2 ^ 64 := fun D _ => by split_ifs <;> norm_num
  have hN := natsum_pack 64 N fun D => if P D then (g D).toNat else 0
  have e : x &&& M = ∑ i ∈ Finset.range N, (if P i then (g i).toNat else 0) * 2 ^ (64 * i) := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hlt : ∀ D < N, (if P D then (g D).toNat else 0) < 2 ^ 64 := fun D hD => by
      split_ifs
      · exact IsPack.toNat_lt (h1 D hD)
      · positivity
    rw [Nat.testBit_and, hx.testBit (by norm_num) h0 h1, IsPack.testBit (by norm_num) h hb hb', natsum_bit (by norm_num) _ N hlt]
    by_cases hi : i / 64 < N
    · simp only [hi, decide_true, Bool.true_and]
      by_cases hP : P (i / 64) = true
      · have hm : i % 64 < 64 := Nat.mod_lt _ (by norm_num)
        have e2 : ((2 : ℤ) ^ 64 - 1).toNat = 2 ^ 64 - 1 := by rw [show (2 : ℤ) ^ 64 - 1 = ((2 ^ 64 - 1 : ℕ) : ℤ) by norm_num, Int.toNat_natCast]
        simp only [hP, if_true]
        rw [e2, Nat.testBit_two_pow_sub_one]
        simp [hm]
      · simp only [hP, if_false, Bool.false_eq_true, Int.toNat_zero, Nat.zero_testBit, Bool.and_false]
    · simp only [hi, decide_false, Bool.false_and]
  rw [e]
  refine hN.congr fun D hD => ?_
  split_ifs
  · exact Int.toNat_of_nonneg (h0 D hD)
  · rfl

theorem Lm.meet (h : Lm N P M) (h' : Lm N Q M') : Lm N (fun D => P D && Q D) (M &&& M') := by
  refine IsPack.congr (h'.land h (fun D _ => by split_ifs <;> norm_num) (fun D _ => by split_ifs <;> norm_num)) fun D _ => ?_
  beta_reduce
  rcases hp : P D with _ | _ <;> rcases hq : Q D with _ | _ <;> simp
theorem fullL (N : ℕ) : IsPack 64 N (2 ^ (64 * N) - 1) fun _ => 2 ^ 64 - 1 := by
  have h := rep_mul (w := 64) (by norm_num) N
  have h2 := pz_const (w := 64) (by norm_num) N (2 ^ 64 - 1)
  show ((2 ^ (64 * N) - 1 : ℕ) : ℤ) = pz 64 N _
  rw [h2, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow]
  push_cast
  linarith
theorem Lm.full (N : ℕ) : Lm N (fun _ => true) (2 ^ (64 * N) - 1) := IsPack.congr (fullL N) fun _ _ => (if_pos rfl).symm
theorem Lm.compl (h : Lm N P M) : Lm N (fun D => !P D) (2 ^ (64 * N) - 1 - M) := by
  refine IsPack.congr (IsPack.sub (fullL N) h fun D _ => ?_) fun D _ => ?_
  · beta_reduce; split_ifs <;> norm_num
  · beta_reduce; rcases hp : P D with _ | _ <;> simp

/-- The lanes `q … 2 q - 1` of every `2 q`. -/
theorem bitM_Lm {n q c : ℕ} (hq : 0 < q) (hc : 8 * n = q * c) : Lm (16 * n) (fun D => decide (q ≤ D % (2 * q))) (bitM n q) := by
  have e : bitM n q = rep (2 * q * 64) c * (0 + (2 ^ (64 * q) - 1) * 2 ^ (64 * q)) := by
    show Nat.mul (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 q)) 1) (Nat.mul 64 q)) (repS (Nat.mul 128 q) (Nat.div (Nat.mul 8 n) q)) = _
    rw [repS_eq]
    show (((1 <<< (64 * q)) - 1) <<< (64 * q)) * rep (128 * q) (8 * n / q) = _
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, hc, Nat.mul_div_cancel_left _ hq, zero_add, mul_comm, show 128 * q = 2 * q * 64 by ring]
  have h1 : IsPack 64 (q + q) (0 + (2 ^ (64 * q) - 1) * 2 ^ (64 * q)) _ := (zero_pack 64 q).append (Lm.full q)
  rw [← two_mul] at h1
  have h2 := (rep_pack (w := 2 * q * 64) (by omega) c).nest h1
  show IsPack 64 (16 * n) (bitM n q) _
  rw [e, show 16 * n = 2 * q * c by rw [mul_assoc, ← hc]; ring]
  refine h2.congr fun D _ => ?_
  by_cases h : D % (2 * q) < q
  · have h' : ¬ q ≤ D % (2 * q) := by omega
    simp [h, h']
  · have h' : q ≤ D % (2 * q) := by omega
    simp [h, h']

/- ### 2. One swap -/

/-- The bit of `w` (a lane is `w n + t`), the bit of `D` modulo 16. -/
def wB (n p D : ℕ) : Bool := Nat.ble (n * p) (D % (2 * (n * p)))
def bB (p D : ℕ) : Bool := Nat.ble p (D % (2 * p))
/-- The lanes that go up, those that go down, and where the digit of a lane comes from. -/
def upB (n p D : ℕ) : Bool := !wB n p D && bB p D
def dnB (n p D : ℕ) : Bool := wB n p D && !bB p D
def srcB (n p D : ℕ) : ℕ := if upB n p D then D + p * (n - 1) else if dnB n p D then D - p * (n - 1) else D

/-- The arithmetic of one swap: a lane that goes up arrives, below `16 n`, where one goes down, and the other way round. -/
def SwOK (n p : ℕ) : Prop := (∀ D < 16 * n, upB n p D = true → D + p * (n - 1) < 16 * n ∧ dnB n p (D + p * (n - 1)) = true) ∧
  ∀ D < 16 * n, dnB n p D = true → p * (n - 1) ≤ D ∧ upB n p (D - p * (n - 1)) = true

theorem swap1_pack {n p c c' : ℕ} (hp : 0 < p) (hn : 0 < n) (hc : 8 * n = n * p * c) (hc' : 8 * n = p * c') (ok : SwOK n p) (hx : IsPack 64 (16 * n) x g)
    (h0 : ∀ D < 16 * n, 0 ≤ g D) (h1 : ∀ D < 16 * n, g D < 2 ^ 64) : IsPack 64 (16 * n) (swap1 (swOf n p) x) fun D => g (srcB n p D) := by
  set δ := p * (n - 1) with hδ
  have hW : Lm (16 * n) (wB n p) (bitM n (n * p)) := (bitM_Lm (Nat.mul_pos hn hp) hc).congr fun D _ => by
    unfold wB; rcases Nat.lt_or_ge (D % (2 * (n * p))) (n * p) with h | h
    · rw [decide_eq_false (by omega)]; exact (Bool.eq_false_iff.2 fun h' => by have := Nat.le_of_ble_eq_true h'; omega).symm
    · rw [decide_eq_true h]; exact (Nat.ble_eq_true_of_le h).symm
  have hB : Lm (16 * n) (bB p) (bitM n p) := (bitM_Lm hp hc').congr fun D _ => by
    unfold bB; rcases Nat.lt_or_ge (D % (2 * p)) p with h | h
    · rw [decide_eq_false (by omega)]; exact (Bool.eq_false_iff.2 fun h' => by have := Nat.le_of_ble_eq_true h'; omega).symm
    · rw [decide_eq_true h]; exact (Nat.ble_eq_true_of_le h).symm
  have hfull : Nat.sub (Nat.shiftLeft 1 (Nat.mul 1024 n)) 1 = 2 ^ (64 * (16 * n)) - 1 := by
    show (1 <<< (1024 * n)) - 1 = _
    rw [Nat.shiftLeft_eq, one_mul, show 64 * (16 * n) = 1024 * n by ring]
  have hup : Lm (16 * n) (upB n p) (swOf n p).up := by
    have h := hW.compl.meet hB
    show Lm (16 * n) _ (Nat.land (Nat.sub (Nat.sub (Nat.shiftLeft 1 (Nat.mul 1024 n)) 1) (bitM n (Nat.mul n p))) (bitM n p))
    rw [hfull]; exact h
  have hdn : Lm (16 * n) (dnB n p) (swOf n p).dn := by
    have h := hW.meet hB.compl
    show Lm (16 * n) _ (Nat.land (bitM n (Nat.mul n p)) (Nat.sub (Nat.sub (Nat.shiftLeft 1 (Nat.mul 1024 n)) 1) (bitM n p)))
    rw [hfull]; exact h
  have hm0 : Lm (16 * n) (fun D => !upB n p D && !dnB n p D) (swOf n p).m0 := by
    have hx1 : ∀ D, ¬ (upB n p D = true ∧ dnB n p D = true) := fun D => by unfold upB dnB; rcases wB n p D with _ | _ <;> simp
    have h : IsPack 64 (16 * n) (2 ^ (64 * (16 * n)) - 1 - (swOf n p).up - (swOf n p).dn)
        (fun D => (2 ^ 64 - 1 - (if upB n p D = true then 2 ^ 64 - 1 else 0) : ℤ) - (if dnB n p D = true then 2 ^ 64 - 1 else 0)) := by
      refine IsPack.sub (IsPack.sub (fullL (16 * n)) hup fun D _ => ?_) hdn fun D _ => ?_
      · beta_reduce; split_ifs <;> norm_num
      · beta_reduce
        by_cases hu : upB n p D = true
        · rw [if_pos hu, if_neg fun hd => hx1 D ⟨hu, hd⟩]; norm_num
        · rw [if_neg hu]; split_ifs <;> norm_num
    show Lm (16 * n) _ (Nat.sub (Nat.sub (Nat.sub (Nat.shiftLeft 1 (Nat.mul 1024 n)) 1) (swOf n p).up) (swOf n p).dn)
    rw [hfull]
    refine IsPack.congr h fun D _ => ?_
    beta_reduce
    by_cases hu : upB n p D = true
    · have hd : dnB n p D = false := by
        rcases hq : dnB n p D with _ | _
        · rfl
        · exact absurd ⟨hu, hq⟩ (hx1 D)
      rw [hu, hd]; norm_num
    · have hu' : upB n p D = false := by simpa using hu
      rcases hq : dnB n p D with _ | _ <;> rw [hu'] <;> norm_num
  have hd : (swOf n p).d = 64 * δ := rfl
  -- the three parts
  have a0 := hm0.land hx h0 h1
  have a1 := hup.land hx h0 h1
  have a2 := hdn.land hx h0 h1
  have b1 : ∀ D < 16 * n, (0 : ℤ) ≤ (if dnB n p D then g D else 0) := fun D hD => by split_ifs; exacts [h0 D hD, le_rfl]
  have b2 : ∀ D < 16 * n, (if dnB n p D then g D else 0) < (2 : ℤ) ^ 64 := fun D hD => by split_ifs; exacts [h1 D hD, by norm_num]
  have c1 := (zero_pack 64 δ).append a1
  have c0 := a0.pad (Nat.le_add_left (16 * n) δ)
  have c2 := (a2.dropz b1 b2 δ).pad (Nat.le_add_left (16 * n) δ)
  have e : swap1 (swOf n p) x = (x &&& (swOf n p).m0) + (0 + (x &&& (swOf n p).up) * 2 ^ (64 * δ)) + ((x &&& (swOf n p).dn) >>> (64 * δ)) := by
    show ((x &&& (swOf n p).m0) + ((x &&& (swOf n p).up) <<< (swOf n p).d)) + ((x &&& (swOf n p).dn) >>> (swOf n p).d) = _
    rw [hd, Nat.shiftLeft_eq, zero_add]
  have hs := (c0.add c1).add c2
  rw [← e] at hs
  -- lane by lane
  have key : ∀ D < δ + 16 * n, (if D < 16 * n then (if (!upB n p D && !dnB n p D) = true then g D else 0) else 0) +
      (if D < δ then 0 else (if upB n p (D - δ) = true then g (D - δ) else 0)) +
      (if D < 16 * n then (if δ + D < 16 * n then (if dnB n p (δ + D) = true then g (δ + D) else 0) else 0) else 0) = if D < 16 * n then g (srcB n p D) else 0 := by
    intro D hD
    have hx1 : ¬ (upB n p D = true ∧ dnB n p D = true) := by unfold upB dnB; cases wB n p D <;> simp
    -- the lane D is reached from below iff it goes down, from above iff it goes up
    have r1 : D < 16 * n → ((δ ≤ D ∧ upB n p (D - δ) = true) ↔ dnB n p D = true) := fun h => by
      constructor
      · rintro ⟨h2, h3⟩
        have := (ok.1 (D - δ) (by omega) h3).2
        rwa [show D - δ + p * (n - 1) = D by omega] at this
      · exact fun h2 => ok.2 D h h2
    have r2 : D < 16 * n → ((δ + D < 16 * n ∧ dnB n p (δ + D) = true) ↔ upB n p D = true) := fun h => by
      constructor
      · rintro ⟨h2, h3⟩
        have := (ok.2 (δ + D) h2 h3).2
        rwa [show δ + D - p * (n - 1) = D by omega] at this
      · intro h2
        have := ok.1 D h h2
        rwa [show D + p * (n - 1) = δ + D by omega] at this
    by_cases h : D < 16 * n
    · simp only [if_pos h]
      by_cases hu : upB n p D = true
      · have hdF : dnB n p D = false := by
          rcases hq : dnB n p D with _ | _
          · rfl
          · exact absurd ⟨hu, hq⟩ hx1
        obtain ⟨u1, u2⟩ := (r2 h).2 hu
        have hno : ¬ (δ ≤ D ∧ upB n p (D - δ) = true) := fun hc => by have := (r1 h).1 hc; rw [hdF] at this; exact Bool.false_ne_true this
        have hs2 : srcB n p D = δ + D := by unfold srcB; rw [if_pos hu]; omega
        rw [hs2, if_pos u1, if_pos u2]
        have : (if D < δ then (0 : ℤ) else (if upB n p (D - δ) = true then g (D - δ) else 0)) = 0 := by
          by_cases hD2 : D < δ
          · rw [if_pos hD2]
          · rw [if_neg hD2, if_neg fun hc => hno ⟨by omega, hc⟩]
        rw [this, hu]; simp
      · have huF : upB n p D = false := by simpa using hu
        have hno2 : (if δ + D < 16 * n then (if dnB n p (δ + D) = true then g (δ + D) else 0) else (0 : ℤ)) = 0 := by
          by_cases hD2 : δ + D < 16 * n
          · rw [if_pos hD2, if_neg fun hc => hu ((r2 h).1 ⟨hD2, hc⟩)]
          · rw [if_neg hD2]
        rw [hno2]
        by_cases hdT : dnB n p D = true
        · obtain ⟨v1, v2⟩ := (r1 h).2 hdT
          have hs2 : srcB n p D = D - δ := by unfold srcB; rw [if_neg hu, if_pos hdT]
          rw [hs2, if_neg (by omega : ¬ D < δ), if_pos v2, huF, hdT]; simp
        · have hdF : dnB n p D = false := by simpa using hdT
          have hs2 : srcB n p D = D := by unfold srcB; rw [if_neg hu, if_neg hdT]
          have : (if D < δ then (0 : ℤ) else (if upB n p (D - δ) = true then g (D - δ) else 0)) = 0 := by
            by_cases hD2 : D < δ
            · rw [if_pos hD2]
            · rw [if_neg hD2, if_neg fun hc => hdT ((r1 h).1 ⟨by omega, hc⟩)]
          rw [hs2, this, huF, hdF]; simp
    · simp only [if_neg h]
      by_cases hD2 : D < δ
      · rw [if_pos hD2]; ring
      · have : ¬ upB n p (D - δ) = true := fun hc => by have := (ok.1 (D - δ) (by omega) hc).1; omega
        rw [if_neg hD2, if_neg this]; ring
  have hs' := hs.congr (g := fun D => if D < 16 * n then g (srcB n p D) else 0) fun D hD => key D hD
  have ht := hs'.trunc (n := 16 * n) (by omega) fun i hi _ => if_neg (by omega)
  exact ht.congr fun D hD => if_pos hD

end E99Hoop.Slim.W4
