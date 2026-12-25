module

public import E99Hoop.Slim.S02.CircS
public import E99Hoop.Cert.SmallTab
public import E99Hoop.Cert.XNode

@[expose] public section

/-!
# The base rows of the circle table (piece 1)
-/

open Real

set_option autoImplicit false

namespace E99Hoop.Slim.S02

open E99Hoop.PairCert

/-- The two quotients of `cotD`: one is 0, the other a floor. -/
theorem b_quot (A S D : ℕ) : |(((A - S) * S / D : ℕ) : ℝ) - (((S - A) * S / D : ℕ) : ℝ) - ((A : ℝ) - (S : ℕ)) * (S : ℕ) / (D : ℕ)| ≤ 1 := by
  have f : ∀ m : ℕ, ((m / D : ℕ) : ℝ) ≤ (m : ℝ) / D ∧ (m : ℝ) / D < ((m / D : ℕ) : ℝ) + 1 := fun m => by
    have e : ((m / D : ℕ) : ℝ) = (⌊(m : ℝ) / D⌋₊ : ℝ) := by rw [Nat.floor_div_eq_div]
    rw [e]
    exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  rcases le_total A S with g | g
  · have z := f ((S - A) * S)
    rw [Nat.cast_mul, Nat.cast_sub g] at z
    rw [Nat.sub_eq_zero_of_le g, Nat.zero_mul, Nat.zero_div, Nat.cast_zero, show ((A : ℝ) - S) * S / D = -(((S : ℝ) - A) * S / D) by ring, abs_le]
    constructor <;> linarith [z.1, z.2]
  · have z := f ((A - S) * S)
    rw [Nat.cast_mul, Nat.cast_sub g] at z
    rw [Nat.sub_eq_zero_of_le g, Nat.zero_mul, Nat.zero_div, Nat.cast_zero, abs_le]
    constructor <;> linarith [z.1, z.2]

theorem b_cot {A B s L : ℕ} {c n : ℝ} (hcn : c ^ 2 + n ^ 2 = 1) (hA : |(A : ℝ) - 2 ^ s - 2 ^ s * c| ≤ 501 / 1000) (hB : |(B : ℝ) - 2 ^ s - 2 ^ s * n| ≤ 501 / 1000)
    (hn : n = 0 ∨ 1 ≤ n * 2 ^ L) (hs : 2 * L + 24 ≤ s) :
    |(((A - 2 ^ s) * 2 ^ s / (B - 2 ^ s) : ℕ) : ℝ) - (((2 ^ s - A) * 2 ^ s / (B - 2 ^ s) : ℕ) : ℝ) - 2 ^ s * (c / n)| ≤ 2 * 4 ^ L ∧
      |(((A - 2 ^ s) * 2 ^ s / (B - 2 ^ s) : ℕ) : ℝ) - (((2 ^ s - A) * 2 ^ s / (B - 2 ^ s) : ℕ) : ℝ)| ≤ 2 ^ (s + L + 1) := by
  have hT : (2 : ℝ) ^ 24 * (2 ^ L) ^ 2 ≤ 2 ^ s := by rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have L1 : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
  have S0 : (0 : ℝ) < 2 ^ s := by positivity
  have q := b_quot A (2 ^ s) (B - 2 ^ s)
  rw [show (4 : ℝ) ^ L = (2 ^ L) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num, show (2 : ℝ) ^ (s + L + 1) = 2 * (2 ^ s * 2 ^ L) by rw [pow_succ, pow_add]; ring]
  rcases hn with h0 | h1
  · have hB' : B ≤ 2 ^ s := by
      by_contra hc
      have h2 : (2 : ℝ) ^ s + 1 ≤ B := by exact_mod_cast Nat.succ_le_of_lt (not_le.1 hc)
      rw [h0, mul_zero, sub_zero] at hB
      linarith [(abs_le.1 hB).2]
    rw [Nat.sub_eq_zero_of_le hB', Nat.div_zero, Nat.div_zero, h0, div_zero, Nat.cast_zero, sub_zero, mul_zero, sub_zero, abs_zero]
    exact ⟨by positivity, by positivity⟩
  have L0 : (0 : ℝ) < 2 ^ L := by positivity
  have n0 : 0 < n := by
    by_contra hc
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hc)) L0.le]
  have D1 := (abs_le.1 hB).1
  have v3 : (2 : ℝ) ^ s ≤ 2 ^ s * (n * 2 ^ L) := le_mul_of_one_le_right S0.le h1
  have Sn : (2 : ℝ) ^ 24 * 2 ^ L ≤ 2 ^ s * n := le_of_mul_le_mul_right (by linarith) L0
  have hB' : 2 ^ s < B := by exact_mod_cast (by linarith : (2 : ℝ) ^ s < B)
  rw [Nat.cast_sub hB'.le, Nat.cast_pow, Nat.cast_ofNat] at q
  generalize (((A - 2 ^ s) * 2 ^ s / (B - 2 ^ s) : ℕ) : ℝ) = q1 at q ⊢
  generalize (((2 ^ s - A) * 2 ^ s / (B - 2 ^ s) : ℕ) : ℝ) = q2 at q ⊢
  generalize (2 : ℝ) ^ s = S at *
  generalize (2 : ℝ) ^ L = Λ at *
  have D0 : 0 < (B : ℝ) - S := by linarith
  have ST : 2 ^ 24 * Λ ≤ S := by nlinarith
  have c1 : |c| ≤ 1 := by nlinarith [sq_abs c, sq_nonneg n, abs_nonneg c]
  have t1 : |((A : ℝ) - S) * S / (B - S) - S * (c / n)| ≤ 76 / 100 * Λ ^ 2 := by
    have u : |((A : ℝ) - S - S * c) * n - c * (B - S - S * n)| ≤ 501 / 1000 * (3 / 2) := by
      have u1 : |c| + n ≤ 3 / 2 := by nlinarith [sq_abs c, sq_nonneg (|c| - n)]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos n0]
      nlinarith [mul_le_mul_of_nonneg_right hA n0.le, mul_le_mul_of_nonneg_left hB (abs_nonneg c)]
    have v1 : Λ * (B - S) ≤ Λ * (B - S) * (n * Λ) := le_mul_of_one_le_right (by positivity) h1
    have v2 : Λ * (S * n - 501 / 1000) ≤ Λ * (B - S) := mul_le_mul_of_nonneg_left (by linarith) L0.le
    rw [show ((A : ℝ) - S) * S / (B - S) - S * (c / n) = S * ((A - S - S * c) * n - c * (B - S - S * n)) / ((B - S) * n) by field_simp; ring, abs_div,
      abs_of_pos (mul_pos D0 n0), div_le_iff₀ (mul_pos D0 n0), abs_mul, abs_of_pos S0]
    linarith [mul_le_mul_of_nonneg_left u S0.le]
  have t2 : |S * (c / n)| ≤ S * Λ := by
    rw [abs_mul, abs_of_pos S0, abs_div, abs_of_pos n0]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ n0).2 (by linarith)) S0.le
  have t3 : |q1 - q2 - S * (c / n)| ≤ 2 * Λ ^ 2 := by
    have := abs_sub_le (q1 - q2) (((A : ℝ) - S) * S / (B - S)) (S * (c / n))
    nlinarith
  refine ⟨t3, ?_⟩
  have := abs_add_le (q1 - q2 - S * (c / n)) (S * (c / n))
  rw [sub_add_cancel] at this
  nlinarith [mul_le_mul_of_nonneg_right ST L0.le]

theorem b_sin {L x : ℕ} (hx : x < 2 * 2 ^ L) : Real.sin (3 * (2 * π * x / (12 * 2 ^ L : ℕ))) = 0 ∨ 1 ≤ Real.sin (3 * (2 * π * x / (12 * 2 ^ L : ℕ))) * 2 ^ L := by
  rcases Nat.eq_zero_or_pos x with h0 | h0
  · left; simp [h0]
  right
  have hx' : (x : ℝ) + 1 ≤ 2 * 2 ^ L := by exact_mod_cast hx
  have h0' : (1 : ℝ) ≤ x := by exact_mod_cast h0
  have L0 : (0 : ℝ) < 2 ^ L := by positivity
  push_cast
  generalize (2 : ℝ) ^ L = Λ at *
  have key : ∀ t : ℝ, 1 ≤ t → t ≤ Λ → 1 ≤ Real.sin (π * t / (2 * Λ)) * Λ := fun t h1 h2 => by
    have h3 := Real.mul_le_sin (x := π * t / (2 * Λ)) (by positivity) (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos])
    have e : 2 / π * (π * t / (2 * Λ)) * Λ = t := by field_simp
    linarith [mul_le_mul_of_nonneg_right h3 L0.le]
  have e : 3 * (2 * π * (x : ℝ) / (12 * Λ)) = π * x / (2 * Λ) := by field_simp; ring
  rw [e]
  rcases le_total (x : ℝ) Λ with h | h
  · exact key x h0' h
  · rw [← Real.sin_pi_sub, show π - π * x / (2 * Λ) = π * (2 * Λ - x) / (2 * Λ) by field_simp]
    exact key _ (by linarith) (by linarith)

theorem b_beq : ∀ x : ℕ, Nat.beq x x = true
  | 0 => rfl
  | x + 1 => b_beq x

/-- The digits of the two rows at `q x`. -/
theorem b_dig {Q : Par} {k : CP} (h : GoodF Q k) (q x : ℕ) {t : ℝ} (ht : (q : ℝ) = t) :
    (|((digN k.F0 (coR Q k) (Nat.mod (Nat.mul q x) Q.nn) : ℕ) : ℤ) - (Nat.pow 2 k.s : ℕ)| ≤ (Nat.pow 2 k.s : ℕ) ∧
      |((((digN k.F0 (coR Q k) (Nat.mod (Nat.mul q x) Q.nn) : ℕ) : ℤ) - (Nat.pow 2 k.s : ℕ) : ℤ) : ℝ) - 2 ^ k.s * Real.cos (t * (2 * π * x / Q.nn))| ≤ 501 / 1000) ∧
    (|((digN k.F0 (siR Q k) (Nat.mod (Nat.mul q x) Q.nn) : ℕ) : ℤ) - (Nat.pow 2 k.s : ℕ)| ≤ (Nat.pow 2 k.s : ℕ) ∧
      |((((digN k.F0 (siR Q k) (Nat.mod (Nat.mul q x) Q.nn) : ℕ) : ℤ) - (Nat.pow 2 k.s : ℕ) : ℤ) : ℝ) - 2 ^ k.s * Real.sin (t * (2 * π * x / Q.nn))| ≤ 501 / 1000) := by
  have hF := h.F0
  have hS : Nat.pow 2 k.s ≤ 2 ^ 100 := Nat.pow_le_pow_right (by norm_num) h.s_hi
  have hJ : Q.L ≤ 62 := h.L_hi.trans (by norm_num)
  obtain ⟨fc, fs, p1, p2, p3, p4⟩ := circle_spec (F := k.F0) (S := Nat.pow 2 k.s) (J := Q.L) (b := k.b0) (m := k.m0) (s := siR Q k) (c := coR Q k) (by omega) hJ h.b_lo h.b_hi h.b hS (by
    have t : ∀ x y : ℕ, andB (Nat.beq x x) (Nat.beq y y) = true := fun x y => by rw [b_beq, b_beq]; rfl
    exact t _ _)
  have p5 := p4 (501 / 1000) fun j hj => by
    have := parts_of_norm (pt_err (b := k.b0) hJ h.b_lo h.b_hi hj)
    exact ⟨(rnd_near this.1 hS).trans (by norm_num), (rnd_near this.2 hS).trans (by norm_num)⟩
  have b2 : 2 * ((Nat.pow 2 k.s : ℕ) : ℤ) < 2 ^ k.F0 := by
    have : 2 * 2 ^ k.s < 2 ^ k.F0 := by rw [← pow_succ']; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hy : Nat.mod (Nat.mul q x) Q.nn < 12 * 2 ^ Q.L := Nat.mod_lt _ h.good.nn_pos
  have hd : (q : ℝ) * x = Q.nn * ((q * x / Q.nn : ℕ) : ℝ) + ((Nat.mod (Nat.mul q x) Q.nn : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod (q * x) Q.nn).symm
  generalize Nat.mod (Nat.mul q x) Q.nn = y at *
  have n0 : (Q.nn : ℝ) ≠ 0 := by exact_mod_cast h.good.nn_pos.ne'
  have ang : t * (2 * π * x / Q.nn) = 2 * π * y / Q.nn + ((q * x / Q.nn : ℕ) : ℝ) * (2 * π) := by
    rw [← ht]
    field_simp
    linear_combination hd
  have eS : ((Nat.pow 2 k.s : ℕ) : ℝ) = 2 ^ k.s := Nat.cast_pow 2 k.s
  have p6 := p5 y hy
  rw [eS] at p6
  rw [ang, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi,
    dig_spec p1 (fun i _ => by have := (abs_le.1 (p3 i).1).1; linarith) (fun i _ => by have := (abs_le.1 (p3 i).1).2; linarith) hy,
    dig_spec p2 (fun i _ => by have := (abs_le.1 (p3 i).2).1; linarith) (fun i _ => by have := (abs_le.1 (p3 i).2).2; linarith) hy, add_sub_cancel_right, add_sub_cancel_right]
  exact ⟨⟨(p3 y).1, p6.1⟩, (p3 y).2, p6.2⟩

theorem b_entry {Q : Par} {k : CP} (h : GoodF Q k) {x m : ℕ} (hx : x < 2 * 2 ^ Q.L) (hm : m < 7) :
    |(((baseD k (coR Q k) (siR Q k) Q.nn x).getD m 0 : ℕ) : ℤ) - ((biases k).getD m 0 : ℕ)| ≤ ((biases k).getD m 0 : ℕ) ∧
      |(((((baseD k (coR Q k) (siR Q k) Q.nn x).getD m 0 : ℕ) : ℤ) - ((biases k).getD m 0 : ℕ) : ℤ) : ℝ) - 2 ^ k.s * bv (2 * π * x / Q.nn) m| ≤ if m = 0 then 2 * 4 ^ Q.L else 1 := by
  have w : ∀ {z : ℝ}, z ≤ 501 / 1000 → z ≤ 1 := fun h => h.trans (by norm_num)
  have g6 := b_dig h 6 x (t := 6) (by norm_num)
  have g12 := b_dig h 12 x (t := 12) (by norm_num)
  have g18 := b_dig h 18 x (t := 18) (by norm_num)
  interval_cases m
  · rw [if_pos rfl]
    obtain ⟨⟨-, a⟩, -, b⟩ := b_dig h 3 x (t := 3) (by norm_num)
    show |((cotD k (coR Q k) (siR Q k) (Nat.mod (Nat.mul 3 x) Q.nn) : ℕ) : ℤ) - ((2 ^ k.bc : ℕ) : ℤ)| ≤ ((2 ^ k.bc : ℕ) : ℤ) ∧
      |((((cotD k (coR Q k) (siR Q k) (Nat.mod (Nat.mul 3 x) Q.nn) : ℕ) : ℤ) - ((2 ^ k.bc : ℕ) : ℤ) : ℤ) : ℝ) -
        2 ^ k.s * (Real.cos (3 * (2 * π * x / Q.nn)) / Real.sin (3 * (2 * π * x / Q.nn)))| ≤ 2 * 4 ^ Q.L
    have e : ∀ y, cotD k (coR Q k) (siR Q k) y = 2 ^ k.bc + (digN k.F0 (coR Q k) y - 2 ^ k.s) * 2 ^ k.s / (digN k.F0 (siR Q k) y - 2 ^ k.s) -
        (2 ^ k.s - digN k.F0 (coR Q k) y) * 2 ^ k.s / (digN k.F0 (siR Q k) y - 2 ^ k.s) := fun y => by
      rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq]
      rfl
    have eS : ((Nat.pow 2 k.s : ℕ) : ℝ) = 2 ^ k.s := Nat.cast_pow 2 k.s
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, eS] at a b
    rw [e]
    obtain ⟨c1, c2⟩ := b_cot (Real.cos_sq_add_sin_sq _) a b (b_sin hx) (by have := h.h6; have := h.sm_lo; omega)
    rw [← h.bc] at c2
    generalize (digN k.F0 (coR Q k) (Nat.mod (Nat.mul 3 x) Q.nn) - 2 ^ k.s) * 2 ^ k.s / (digN k.F0 (siR Q k) (Nat.mod (Nat.mul 3 x) Q.nn) - 2 ^ k.s) = q1 at c1 c2 ⊢
    generalize (2 ^ k.s - digN k.F0 (coR Q k) (Nat.mod (Nat.mul 3 x) Q.nn)) * 2 ^ k.s / (digN k.F0 (siR Q k) (Nat.mod (Nat.mul 3 x) Q.nn) - 2 ^ k.s) = q2 at c1 c2 ⊢
    have le : q2 ≤ 2 ^ k.bc + q1 := by exact_mod_cast (by linarith [(abs_le.1 c2).1] : (q2 : ℝ) ≤ 2 ^ k.bc + q1)
    rw [show ((2 ^ k.bc + q1 - q2 : ℕ) : ℤ) - ((2 ^ k.bc : ℕ) : ℤ) = q1 - q2 by rw [Nat.cast_sub le, Nat.cast_add]; ring]
    exact ⟨by exact_mod_cast c2, by rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; exact c1⟩
  all_goals rw [if_neg (by norm_num)]
  · exact ⟨g6.1.1, w g6.1.2⟩
  · exact ⟨g6.2.1, w g6.2.2⟩
  · exact ⟨g12.1.1, w g12.1.2⟩
  · exact ⟨g12.2.1, w g12.2.2⟩
  · exact ⟨g18.1.1, w g18.1.2⟩
  · exact ⟨g18.2.1, w g18.2.2⟩

/-- **Piece 1.** The base rows of a class hold integers near the base values. -/
theorem base_spec {Q : Par} {k : CP} (h : GoodF Q k) {r : ℕ} (hr : r < Q.mm) :
    (baseQ Q k r).length = 7 ∧ ∃ d : ℕ → ℕ → ℤ, ∀ m < 7,
      IsPack Q.F (Q.n / 6) ((baseQ Q k r).getD m ⟨0, 0⟩).re (fun i => ((biases k).getD m 0 : ℕ) + d m i) ∧
        IsPack Q.F (Q.n / 6) ((baseQ Q k r).getD m ⟨0, 0⟩).im (fun i => ((biases k).getD m 0 : ℕ) - d m i) ∧
          ∀ i < Q.n / 6, |d m i| ≤ ((biases k).getD m 0 : ℕ) ∧ |(d m i : ℝ) - 2 ^ k.s * bv (nodeB Q r i) m| ≤ if m = 0 then 2 * 4 ^ Q.L else 1 := by
  refine ⟨by unfold baseQ baseR; beta_reduce; rw [zipL_eq, List.length_zipWith, len_iota]; rfl,
    fun m i => (((baseD k (coR Q k) (siR Q k) Q.nn (r + Q.mm * i)).getD m 0 : ℕ) : ℤ) - ((biases k).getD m 0 : ℕ), fun m hm => ?_⟩
  have hx : ∀ i < Q.n / 6, r + Q.mm * i < 2 * 2 ^ Q.L := fun i hi => by
    have e1 : 12 * 2 ^ Q.L = Q.mm * (6 * (Q.n / 6)) := by rw [Nat.mul_div_cancel' h.six]; exact h.good.nn_eq
    have e2 := Nat.mul_le_mul_left Q.mm (Nat.succ_le_of_lt hi)
    rw [Nat.mul_left_comm] at e1
    rw [Nat.mul_succ] at e2
    omega
  have en := fun i hi => b_entry h (hx i hi) hm
  have e : (baseQ Q k r).getD m ⟨0, 0⟩ = ⟨catL Q.F (mapL (fun i => (baseD k (coR Q k) (siR Q k) Q.nn (r + Q.mm * i)).getD m 0) (iota 0 (Q.n / 6))),
      2 * (biases k).getD m 0 * rep Q.F (Q.n / 6) - catL Q.F (mapL (fun i => (baseD k (coR Q k) (siR Q k) Q.nn (r + Q.mm * i)).getD m 0) (iota 0 (Q.n / 6)))⟩ := by
    unfold baseQ baseR
    beta_reduce
    rw [zipL_eq, getD_zip' _ _ (biases k) m 0 0 _ (by rw [len_iota]; exact hm) hm, getD_iota _ _ _ hm]
    simp only [mapL_eq, List.map_map, nthL_eq]
    rfl
  have p := catL_iota Q.F (Q.n / 6) (fun i => (baseD k (coR Q k) (siR Q k) Q.nn (r + Q.mm * i)).getD m 0)
  rw [e]
  refine ⟨p.congr fun i _ => by ring, ((const_pack h.good.F_pos _ (2 * (biases k).getD m 0)).sub p fun i hi => ?_).congr fun i _ => by push_cast; ring, en⟩
  have := (abs_le.1 (en i hi).1).2
  push_cast
  linarith

end E99Hoop.Slim.S02
