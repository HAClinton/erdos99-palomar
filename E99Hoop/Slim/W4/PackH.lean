module

public import E99Hoop.Slim.W4.RepH

@[expose] public section

/-!
# The finer test: one row, one cut by `2^17`

`rowD_val`, `cutD_val`: as `rowN_val`, `cutN_val` of `PackG.lean`, with the bias `2^41 + 2^16` and the cut by `2^17`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

namespace E99Hoop.Slim.W4.H

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S02.Lev

variable {n Z : ℕ} {u : ℕ → ℤ} {d : ℕ → ℕ → ℤ} {T : List Tn}

theorem cm_m0 (n : ℕ) : (cmD n).m0 = (cmOf n).m0 := by
  show Nat.mul 4294967295 (repR n n) = Nat.mul 4294967295 (repS 1024 n)
  rw [repR_eq, repS_eq]
theorem cm_zb (n : ℕ) : (cmD n).zb = (cmOf n).zb := by
  show Nat.mul 4194304 (Nat.mul (repS 32 30) (repR n n)) = Nat.mul 4194304 (Nat.mul (repS 32 30) (repS 1024 n))
  rw [repR_eq, repS_eq, repS_eq]
theorem cm_on (n : ℕ) : (cmD n).on = (cmOf n).on := by
  show Nat.mul (repS 42 24) (repR n n) = Nat.mul (repS 42 24) (repS 1024 n)
  rw [repR_eq, repS_eq, repS_eq]
theorem cm_tp (n : ℕ) : (cmD n).tp = (cmOf n).tp := by
  show Nat.mul 2199023255552 (Nat.mul (repS 42 24) (repR n n)) = Nat.mul 2199023255552 (Nat.mul (repS 42 24) (repS 1024 n))
  rw [repR_eq, repS_eq, repS_eq]

theorem a0_val (n : ℕ) : ((cmD n).a0 : ℤ) = 2 ^ 1024 * (64 * 2 ^ (1024 * n) + (2 ^ 41 + 2 ^ 16) * ((rep 42 24 : ℕ) * (rep 1024 n : ℕ))) := by
  have e : (cmD n).a0 = (64 * 2 ^ (1024 * n) + 2199023321088 * (rep 42 24 * rep 1024 n)) * 2 ^ 1024 := by
    show Nat.shiftLeft (Nat.add (Nat.mul 64 (Nat.shiftLeft 1 (Nat.mul 1024 n))) (Nat.mul 2199023321088 (Nat.mul (repS 42 24) (repR n n)))) 1024 = _
    rw [repR_eq, repS_eq]
    show ((64 * (1 <<< (1024 * n)) + 2199023321088 * (rep 42 24 * rep 1024 n)) <<< 1024 : ℕ) = _
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
  rw [e]
  generalize rep 42 24 = o
  generalize rep 1024 n = R
  generalize 1024 * n = m
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, mul_comm]
  norm_num
theorem a0_ge (n : ℕ) : 32 * (2 ^ 1024 * (2 ^ 1005 * rep 1024 n)) ≤ (cmD n).a0 := by
  have h1 := rep1024 n
  have hRp : (0 : ℤ) ≤ (rep 1024 n : ℕ) := Int.natCast_nonneg _
  have hop : (0 : ℤ) ≤ (rep 42 24 : ℕ) := Int.natCast_nonneg _
  have h2 := a0_val n
  have key : ((32 * (2 ^ 1024 * (2 ^ 1005 * rep 1024 n)) : ℕ) : ℤ) ≤ ((cmD n).a0 : ℤ) := by
    rw [h2, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    clear h2
    generalize ((rep 1024 n : ℕ) : ℤ) = R at *
    generalize ((rep 42 24 : ℕ) : ℤ) = o at *
    generalize (2 : ℤ) ^ (1024 * n) = U at *
    have h3 : (0 : ℤ) ≤ (2 ^ 41 + 2 ^ 16) * (o * R) := mul_nonneg (by norm_num) (mul_nonneg hop hRp)
    have h4 : (32 * 2 ^ 1005 : ℤ) ≤ 64 * (2 ^ 1024 - 1) := by norm_num
    have h5 : (32 * 2 ^ 1005 : ℤ) * R ≤ 64 * (2 ^ 1024 - 1) * R := mul_le_mul_of_nonneg_right h4 hRp
    have h6 : 64 * ((2 : ℤ) ^ 1024 - 1) * R = 64 * (U - 1) := by rw [← h1]; ring
    have h7 : (32 * 2 ^ 1005 : ℤ) * R ≤ 64 * U + (2 ^ 41 + 2 ^ 16) * (o * R) := by linarith
    calc 32 * ((2 : ℤ) ^ 1024 * (2 ^ 1005 * R)) = 2 ^ 1024 * (32 * 2 ^ 1005 * R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h7 (pow_nonneg (by norm_num) _)
  exact_mod_cast key

theorem row_acc (hn : 0 < n) (hZ : IsPack 32 (32 * n) Z u) (hu0 : ∀ i < 32 * n, 0 ≤ u i) (hu1 : ∀ i < 32 * n, u i < 2 ^ 23) (hT : T.length ≤ 16) (hk : ∀ t ∈ T, t.k < 30)
    (hq : ∀ t ∈ T, t.q < 4) : ((rowN (cmD n) Z T : ℕ) : ℤ) = ((cmD n).a0 : ℤ) + (((T.map flipT).map (teN (cmOf n).m0)).map (fun t => ((Nat.land (cmOf n).zb t.m : ℕ) : ℤ) * t.c.z)).sum +
      ((T.map (teN (cmOf n).m0)).map (fun t => ((Nat.land Z t.m : ℕ) : ℤ) * t.c.z)).sum := by
  have hzb := zb_pack hn
  have hzb0 : ∀ i < 32 * n, (0 : ℤ) ≤ (if i % 32 < 30 then 2 ^ 22 else 0) := fun i _ => by split_ifs <;> norm_num
  have hzb1 : ∀ i < 32 * n, (if i % 32 < 30 then (2 : ℤ) ^ 22 else 0) < 2 ^ 23 := fun i _ => by split_ifs <;> norm_num
  have l1 : ∀ t ∈ (T.map flipT).map (teN (cmOf n).m0), Nat.land (cmOf n).zb t.m * t.c.v ≤ 2 ^ 1024 * (2 ^ 1005 * rep 1024 n) := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
    exact te_leN hn hzb hzb0 hzb1 (t := flipT s') ((hk s' hs').trans (by norm_num)) (hq s' hs')
  have l2 : ∀ t ∈ T.map (teN (cmOf n).m0), Nat.land Z t.m * t.c.v ≤ 2 ^ 1024 * (2 ^ 1005 * rep 1024 n) := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact te_leN hn hZ hu0 hu1 ((hk s hs).trans (by norm_num)) (hq s hs)
  have hB32 := a0_ge n
  have e : rowN (cmD n) Z T = accT Z (T.map (teN (cmOf n).m0)) (accT (cmOf n).zb ((T.map flipT).map (teN (cmOf n).m0)) (cmD n).a0) := by
    unfold rowN
    rw [cm_m0, cm_zb, mapL_eq, mapL_eq, mapL_eq]
  have n1 : ((T.map flipT).map (teN (cmOf n).m0)).length = T.length := by rw [List.length_map, List.length_map]
  have n2 : (T.map (teN (cmOf n).m0)).length = T.length := List.length_map _
  rw [e]
  generalize 2 ^ 1024 * (2 ^ 1005 * rep 1024 n) = B at l1 l2 hB32
  generalize (T.map flipT).map (teN (cmOf n).m0) = L1 at l1 n1 ⊢
  generalize T.map (teN (cmOf n).m0) = L2 at l2 n2 ⊢
  generalize (cmD n).a0 = a0 at hB32 ⊢
  have h16 : T.length * B ≤ 16 * B := Nat.mul_le_mul_right _ hT
  have h1 := accT_int (Z := (cmOf n).zb) (B := B) L1 a0 l1 (by rw [n1]; omega)
  have h1' := h1.2
  rw [n1] at h1'
  have h2 := accT_int (Z := Z) (B := B) L2 (accT (cmOf n).zb L1 a0) l2 (by
    rw [n2]
    generalize accT (cmOf n).zb L1 a0 = acc1 at h1' ⊢
    generalize T.length * B = TB at h1' h16 ⊢
    omega)
  rw [h2.1, h1.1]

theorem rowD_val (hn : 0 < n) (hZ : IsPack 32 (32 * n) Z u) (hu0 : ∀ i < 32 * n, 0 ≤ u i) (hu1 : ∀ i < 32 * n, u i < 2 ^ 23)
    (hd : ∀ k < 30, ∀ j < n, u (32 * j + k) = d k j + 2 ^ 22) (hT : T.length ≤ 16) (hk : ∀ t ∈ T, t.k < 30) (hq : ∀ t ∈ T, t.q < 4) :
    ((rowN (cmD n) Z T : ℕ) : ℤ) = 2 ^ 1024 * (64 * 2 ^ (1024 * n) + pn n (fun j y => 2 ^ 41 + 2 ^ 16 + rvN d T j y)) := by
  have hc := pn_const n (2 ^ 41 + 2 ^ 16)
  have hsum : pn n (fun j y => (T.map fun t => -(2 ^ 22 * (fN t y).z)).sum) + pn n (fun j y => (T.map fun t => (d t.k j + 2 ^ 22) * (fN t y).z).sum) = pn n (rvN d T) := by
    rw [← pn_add]
    refine pn_congr fun j _ y _ => ?_
    rw [rvN, ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    ring
  rw [row_acc hn hZ hu0 hu1 hT hk hq, a0_val, row_neg hn hk hq, row_pos hn hZ hu0 hu1 hd hk hq, list_mul_sum, list_mul_sum, pn_list, pn_list, pn_add, hc]
  generalize (2 : ℤ) ^ 1024 = Q
  linear_combination Q * hsum

/-- A mask in every block after a shift by `s` bits. -/
theorem cut_blocks {n Y μ s : ℕ} (hs : s ≤ 1024) (hμ : μ < 2 ^ (1024 - s)) {B : ℕ → ℤ} (hY : IsPack 1024 n Y B) (h0 : ∀ j < n, 0 ≤ B j) (h1 : ∀ j < n, B j < 2 ^ 1024) :
    IsPack 1024 n ((Y >>> s) &&& (μ * rep 1024 n)) (fun j => (((B j).toNat >>> s &&& μ : ℕ) : ℤ)) := by
  have hμ' : μ < 2 ^ 1024 := hμ.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hN := natsum_pack 1024 n fun j => (B j).toNat >>> s &&& μ
  have e : (Y >>> s) &&& (μ * rep 1024 n) = ∑ i ∈ Finset.range n, ((B i).toNat >>> s &&& μ) * 2 ^ (1024 * i) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, natsum_bit (by norm_num) _ n (fun j _ => Nat.and_le_right.trans_lt hμ'),
      (const_pack (w := 1024) (by norm_num) n μ).testBit (by norm_num) (fun _ _ => Int.natCast_nonneg _) (fun _ _ => by exact_mod_cast hμ'), Nat.testBit_and,
      Nat.testBit_shiftRight, Int.toNat_natCast]
    by_cases hb : μ.testBit (i % 1024) = true
    · have hr : i % 1024 < 1024 - s := by
        by_contra hc
        rw [Nat.testBit_lt_two_pow (hμ.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hc)))] at hb
        exact Bool.false_ne_true hb
      rw [hY.testBit (by norm_num) h0 h1, show (s + i) / 1024 = i / 1024 by omega, show (s + i) % 1024 = s + i % 1024 by omega, hb]
      simp only [Bool.and_true]
      generalize decide (i / 1024 < n) = p
      generalize (B (i / 1024)).toNat.testBit (s + i % 1024) = q
      cases p <;> cases q <;> rfl
    · have hb' : μ.testBit (i % 1024) = false := by simpa using hb
      rw [hb']; simp only [Bool.and_false]
  rw [e]
  exact hN

theorem cutD_val (hn : 0 < n) {g : ℕ} (hg : 1 ≤ g) {x : ℕ} {r : ℕ → ℕ → ℤ} (hr : ∀ j < n, ∀ y < 24, |r j y| ≤ 2 ^ 40)
    (hx : (x : ℤ) = 2 ^ 1024 * (64 * 2 ^ (1024 * n) + pn n (fun j y => 2 ^ 41 + 2 ^ 16 + r j y))) :
    ((cutD (cmD n) g x : ℕ) : ℤ) = g * 2 ^ (1024 * n) + pn n (fun j y => (r j y + 2 ^ 16) / 2 ^ 17) := by
  set e : ℕ → ℕ → ℤ := fun j y => 2 ^ 41 + 2 ^ 16 + r j y with he
  have he0 : ∀ j < n, ∀ y < 24, 0 ≤ e j y ∧ e j y < 2 ^ 42 := fun j hj y hy => by
    have := abs_le.1 (hr j hj y hy)
    simp only [he]
    constructor <;> linarith [this.1, this.2]
  set B : ℕ → ℤ := fun j => if j < n then pz 42 24 (e j) else 64 with hB
  have hb0 : ∀ j < n, 0 ≤ pz 42 24 (e j) := fun j hj => Finset.sum_nonneg fun y hy => mul_nonneg (he0 j hj y (Finset.mem_range.1 hy)).1 (by positivity)
  have hb1 : ∀ j < n, pz 42 24 (e j) < 2 ^ 1024 := fun j hj => by
    have h1 := abs_block fun y hy => abs_lt.2 ⟨by linarith [(he0 j hj y hy).1], (he0 j hj y hy).2⟩
    have h2 : (2 : ℤ) ^ 1008 ≤ 2 ^ 1024 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith [(abs_le.1 h1).2]
  have hB0 : ∀ j < n + 1, 0 ≤ B j := fun j hj => by
    by_cases h : j < n
    · simp only [hB, if_pos h]; exact hb0 j h
    · simp only [hB, if_neg h]; norm_num
  have hB1 : ∀ j < n + 1, B j < 2 ^ 1024 := fun j hj => by
    by_cases h : j < n
    · simp only [hB, if_pos h]; exact hb1 j h
    · simp only [hB, if_neg h]; norm_num
  have hY : pz 1024 (n + 1) B = 64 * 2 ^ (1024 * n) + pn n e := by
    rw [pz, Finset.sum_range_succ, ← pz, add_comm]
    congr 1
    · simp only [hB, lt_irrefl, if_false]
    · exact pz_congr fun j hj => by simp only [hB, if_pos hj]
  have hY0 : 0 ≤ pz 1024 (n + 1) B := Finset.sum_nonneg fun i hi => mul_nonneg (hB0 i (Finset.mem_range.1 hi)) (by positivity)
  obtain ⟨Y, hYn⟩ := Int.eq_ofNat_of_zero_le hY0
  have hxY : x = 2 ^ 1024 * Y := by
    have : (x : ℤ) = ((2 ^ 1024 * Y : ℕ) : ℤ) := by rw [hx, ← hY, hYn, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact_mod_cast this
  have hYp : IsPack 1024 (n + 1) Y B := hYn.symm
  have hsh : x >>> 1041 = Y >>> 17 := by
    rw [hxY, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, show 2 ^ 1041 = 2 ^ 1024 * 2 ^ 17 by rw [← pow_add], Nat.mul_div_mul_left _ _ (by positivity)]
  have hu1 : rep 1024 (n + 1) = rep 1024 n + 2 ^ (1024 * n) := by
    have h1 := rep_pack (w := 1024) (by norm_num) (n + 1)
    have h2 := rep_pack (w := 1024) (by norm_num) n
    unfold IsPack at h1 h2
    have : ((rep 1024 (n + 1) : ℕ) : ℤ) = ((rep 1024 n + 2 ^ (1024 * n) : ℕ) : ℤ) := by
      rw [h1, Finset.sum_range_succ, ← h2]; push_cast; ring
    exact_mod_cast this
  have hml : (cmD n).ml = 33554431 * rep 42 24 * rep 1024 (n + 1) := by
    show Nat.mul 33554431 (Nat.mul (repS 42 24) (Nat.add (repR n n) (Nat.shiftLeft 1 (Nat.mul 1024 n)))) = _
    rw [repS_eq, repR_eq, hu1]
    show 33554431 * (rep 42 24 * (rep 1024 n + 1 <<< (1024 * n))) = _
    rw [Nat.shiftLeft_eq, one_mul]; ring
  have hm := cut_blocks (n := n + 1) (μ := 33554431 * rep 42 24) (s := 17) (by norm_num) (by decide +kernel) hYp hB0 hB1
  have hbl : ∀ j < n, (((B j).toNat >>> 17 &&& (33554431 * rep 42 24) : ℕ) : ℤ) = pz 42 24 (fun y => e j y / 2 ^ 17) := fun j hj => by
    have hp : IsPack 42 24 (B j).toNat (e j) := by
      show (((B j).toNat : ℕ) : ℤ) = pz 42 24 (e j)
      rw [Int.toNat_of_nonneg (hB0 j (by omega))]; simp only [hB, if_pos hj]
    have h2 := hp.mask (s := 17) (m := 25) (by norm_num) (fun y hy => (he0 j hj y hy).1) (fun y hy => (he0 j hj y hy).2) (by norm_num) (fun y hy => (he0 j hj y hy).2)
    exact h2
  have hlast : (((B n).toNat >>> 17 &&& (33554431 * rep 42 24) : ℕ) : ℤ) = 0 := by
    have h64 : (B n).toNat = 64 := by simp only [hB, lt_irrefl, if_false]; rfl
    rw [h64, show 64 >>> 17 = 0 from rfl, Nat.zero_and]; rfl
  have hR := rep1024 n
  have hkf : (((cmD n).kf g : ℕ) : ℤ) = g * 2 ^ (1024 * n) - 2 ^ 24 * ((rep 42 24 : ℕ) * (rep 1024 n : ℕ)) := by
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
  have e1 : cutD (cmD n) g x = ((Y >>> 17) &&& (33554431 * rep 42 24 * rep 1024 (n + 1))) + (cmD n).kf g := by
    show ((x >>> 1041) &&& (cmD n).ml) + (cmD n).kf g = _
    rw [hsh, hml]
  have hc := pn_const n (2 ^ 24)
  unfold IsPack at hm
  rw [e1, Nat.cast_add, hkf, hm, Finset.sum_range_succ]
  beta_reduce
  rw [hlast, zero_mul, add_zero]
  have e2 : ∑ j ∈ Finset.range n, (((B j).toNat >>> 17 &&& (33554431 * rep 42 24) : ℕ) : ℤ) * 2 ^ (1024 * j) = pn n (fun j y => e j y / 2 ^ 17) :=
    Finset.sum_congr rfl fun j hj => by rw [hbl j (Finset.mem_range.1 hj)]
  have e3 : pn n (fun j y => e j y / 2 ^ 17) = pn n (fun j y => (r j y + 2 ^ 16) / 2 ^ 17) + pn n (fun _ _ => 2 ^ 24) := by
    rw [← pn_add]
    refine pn_congr fun j hj y hy => ?_
    simp only [he]
    rw [show (2 : ℤ) ^ 41 + 2 ^ 16 + r j y = r j y + 2 ^ 16 + 2 ^ 24 * 2 ^ 17 by ring, Int.add_mul_ediv_right _ _ (by positivity)]
  rw [e2, e3, hc]
  ring

end E99Hoop.Slim.W4.H
