module

public import E99Hoop.Slim.W4.CombQ
public import E99Hoop.Slim.W4.ConvH

@[expose] public section

/-!
# The test for 32 positions a side is right

* `xOKQ_lt`: the 32 positions `x`; `rows_endQ`: from the seven cut rows to the value;
* `posQ_sound`: the test on a pack with the turn slow; **`posGQ_sound`**: the statement of `posGE_sound` for `posGQ`, `H = 16`, `tt = 32421`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

namespace E99Hoop.Slim.W4.Q

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 (lenL slot0 part kwOf)
open E99Hoop.Slim.S02.Lev
open E99Hoop.Slim.W4.H E99Hoop.Slim.W4.E

private theorem andB_iff {a b : Bool} : andB a b = true ↔ a = true ∧ b = true := LPack.and_iff
private theorem allL_mem {α : Type} (f : α → Bool) (l : List α) (h : allL f l = true) : ∀ x ∈ l, f x = true := by
  rw [allL_eq] at h; exact List.all_eq_true.1 h

variable {n : ℕ}

/- ### 1. The positions `x` -/

theorem xOKQ_eq (R R1 R2 R3 I1 I2 I3 : ℕ) : xOKQ (cmD n) R R1 R2 R3 I1 I2 I3 = xOKQ (cmOf n) R R1 R2 R3 I1 I2 I3 := by
  have h : okN (cmD n) = okN (cmOf n) := by funext x; unfold okN; rw [cm_tp]
  unfold xOKQ ok4N ok2N
  rw [h]

set_option maxHeartbeats 4000000 in
/-- The 32 positions `x`, for rows of 24 bits. -/
theorem xOKQ_lt {R R1 R2 R3 I1 I2 I3 : ℕ} {c0 : ℤ} {a0 a1 a2 a3 b1 b2 b3 : ℕ → ℕ → ℤ}
    (hR : Ge n R (32421 * 64) (fun j y => 32421 * a0 j y + c0) (-(32421 * 8388608) + 1374389534720) (32421 * 8388608 + 3023656976384))
    (h1 : Ge n R1 4 a1 (-8388608) 8388608) (h2 : Ge n R2 16 a2 (-8388608) 8388608) (h3 : Ge n R3 1 a3 (-8388608) 8388608)
    (k1 : Ge n I1 4 b1 (-8388608) 8388608) (k2 : Ge n I2 16 b2 (-8388608) 8388608) (k3 : Ge n I3 1 b3 (-8388608) 8388608)
    (ok : xOKQ (cmOf n) R R1 R2 R3 I1 I2 I3 = true) {j y : ℕ} (hj : j < n) (hy : y < 24) {x : ℕ} (hx : x < 32) :
    c0 + 32421 * a0 j y + (cq x * a1 j y + cq (2 * x) * a2 j y + cq (3 * x) * a3 j y) - (sq x * b1 j y + sq (2 * x) * b2 j y + sq (3 * x) * b3 j y) < 2 ^ 41 := by
  simp only [xOKQ, andB_iff] at ok
  obtain ⟨o0, o8, o1, o2, o3, o4, o5, o6, o7⟩ := ok
  have f0 := ok2N_lt (hR.add (h2.mul 32421)) ((h1.mul 32421).add (h3.mul 32421)) (by norm_num) o0 j hj y hy
  have f8 := ok2N_lt (hR.sub (h2.mul 32421) (by norm_num)) ((k1.mul 32421).sub (k3.mul 32421) (by norm_num)) (by norm_num) o8 j hj y hy
  have f1 := ok4N_lt (hR.add (h2.mul 29953)) ((h1.mul 31798).add (h3.mul 26957)) (k2.mul 12407) ((k1.mul 6325).add (k3.mul 18012)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) o1 j hj y hy
  have f2 := ok4N_lt (hR.add (h2.mul 22925)) ((h1.mul 29953).add (h3.mul 12407)) (k2.mul 22925) ((k1.mul 12407).add (k3.mul 29953)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) o2 j hj y hy
  have f3 := ok4N_lt (hR.add (h2.mul 12407)) ((h1.mul 26957).sub (h3.mul 6325) (by norm_num)) (k2.mul 29953) ((k1.mul 18012).add (k3.mul 31798)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) o3 j hj y hy
  have f4 := ok4N_lt hR ((h1.mul 22925).sub (h3.mul 22925) (by norm_num)) (k2.mul 32421) ((k1.mul 22925).add (k3.mul 22925)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) o4 j hj y hy
  have f5 := ok4N_lt (hR.sub (h2.mul 12407) (by norm_num)) ((h1.mul 18012).sub (h3.mul 31798) (by norm_num)) (k2.mul 29953) ((k1.mul 26957).add (k3.mul 6325)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) o5 j hj y hy
  have f6 := ok4N_lt (hR.sub (h2.mul 22925) (by norm_num)) ((h1.mul 12407).sub (h3.mul 29953) (by norm_num)) (k2.mul 22925) ((k1.mul 29953).sub (k3.mul 12407) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) o6 j hj y hy
  have f7 := ok4N_lt (hR.sub (h2.mul 29953) (by norm_num)) ((h1.mul 6325).sub (h3.mul 18012) (by norm_num)) (k2.mul 12407) ((k1.mul 31798).sub (k3.mul 26957) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) o7 j hj y hy
  simp only [Nat.cast_ofNat] at f0 f8 f1 f2 f3 f4 f5 f6 f7
  interval_cases x <;> norm_num [cq, sq] <;> linarith [f0.1, f0.2, f8.1, f8.2, f1.1.1, f1.1.2, f1.2.1, f1.2.2, f2.1.1, f2.1.2, f2.2.1, f2.2.2, f3.1.1, f3.1.2, f3.2.1, f3.2.2,
    f4.1.1, f4.1.2, f4.2.1, f4.2.2, f5.1.1, f5.1.2, f5.2.1, f5.2.2, f6.1.1, f6.1.2, f6.2.1, f6.2.2, f7.1.1, f7.1.2, f7.2.1, f7.2.2]

theorem scal_sumQ : ∀ x < 32, |cq 0| + (|cq x| + |sq x| + (|cq (2 * x)| + |sq (2 * x)|) + (|cq (3 * x)| + |sq (3 * x)|)) ≤ 162991 := by decide +kernel

set_option maxHeartbeats 1000000 in
/-- **The end of the test:** the exact rows `r`, `i` in, the value at the position `x` out. -/
theorem rows_endQ {a θ : ℕ} {r0 r1 r2 r3 i1 i2 i3 : ℕ → ℕ → ℤ} {N0 N1 N2 N3 M1 M2 M3 : ℕ}
    (R0 : Ge n N0 ((64 : ℕ) : ℤ) (fun j l => (r0 j l + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608) (R1 : Ge n N1 ((4 : ℕ) : ℤ) (fun j l => (r1 j l + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608)
    (R2 : Ge n N2 ((16 : ℕ) : ℤ) (fun j l => (r2 j l + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608) (R3 : Ge n N3 ((1 : ℕ) : ℤ) (fun j l => (r3 j l + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608)
    (I1 : Ge n M1 ((4 : ℕ) : ℤ) (fun j l => (i1 j l + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608) (I2 : Ge n M2 ((16 : ℕ) : ℤ) (fun j l => (i2 j l + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608)
    (I3 : Ge n M3 ((1 : ℕ) : ℤ) (fun j l => (i3 j l + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608) (hc1 : 1374389534720 ≤ c0Q a θ) (hc2 : c0Q a θ ≤ 3023656976384)
    (ok : xOKQ (cmOf n) (Nat.add (Nat.mul 32421 N0) (Nat.mul (c0Q a θ) (cmD n).on)) N1 N2 N3 M1 M2 M3 = true) {j l x : ℕ} (hj : j < n) (hl : l < 24) (hx : x < 32) :
    r0 j l * cq 0 + (r1 j l * cq x + i1 j l * -sq x) + (r2 j l * cq (2 * x) + i2 j l * -sq (2 * x)) + (r3 j l * cq (3 * x) + i3 j l * -sq (3 * x)) + 32421 * a ≤ θ := by
  have hK : (2 : ℤ) ^ 17 * (c0Q a θ : ℕ) ≥ 288230386833489920 + 32421 * a - θ - 131071 := by
    have e : c0Q a θ = (288230386833489920 + 32421 * a - θ) / 131072 := by
      show Nat.shiftRight (Nat.sub (Nat.add 288230386833489920 (Nat.mul 32421 a)) θ) 17 = _
      rw [Nat.shiftRight_eq, Nat.shiftRight_eq_div_pow]; rfl
    rw [e] at hc1 ⊢
    push_cast
    omega
  have hon : Ge n (Nat.mul (c0Q a θ) (cmD n).on) 0 (fun _ _ => (c0Q a θ : ℤ)) (c0Q a θ) (c0Q a θ) := by
    refine ⟨?_, fun _ _ _ _ => ⟨le_rfl, le_rfl⟩⟩
    have e : (cmD n).on = rep 42 24 * rep 1024 n := by
      show Nat.mul (repS 42 24) (repR n n) = _
      rw [repS_eq, repR_eq]; rfl
    rw [pn_const, Nat.mul_eq, Nat.cast_mul, e, Nat.cast_mul]; ring
  have hR := ((R0.mul 32421).add hon).mono (G' := 32421 * 64) (w' := fun j l => 32421 * ((r0 j l + 2 ^ 16) / 2 ^ 17) + (c0Q a θ : ℤ))
    (lo' := -(32421 * 8388608) + 1374389534720) (hi' := 32421 * 8388608 + 3023656976384) (by norm_num)
    (by have : (1374389534720 : ℤ) ≤ (c0Q a θ : ℕ) := by exact_mod_cast hc1
        norm_num; linarith)
    (by have : ((c0Q a θ : ℕ) : ℤ) ≤ 3023656976384 := by exact_mod_cast hc2
        norm_num; linarith) (fun _ _ _ _ => by norm_num)
  have fin := xOKQ_lt hR (R1.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl) (R2.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl)
    (R3.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl) (I1.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl)
    (I2.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl) (I3.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl) ok hj hl hx
  have c0' := cut_mulD (r0 j l) (cq 0)
  have c1 := cut_mulD (r1 j l) (cq x)
  have c2 := cut_mulD (i1 j l) (-sq x)
  have c3 := cut_mulD (r2 j l) (cq (2 * x))
  have c4 := cut_mulD (i2 j l) (-sq (2 * x))
  have c5 := cut_mulD (r3 j l) (cq (3 * x))
  have c6 := cut_mulD (i3 j l) (-sq (3 * x))
  have hs := scal_sumQ x hx
  rw [abs_neg] at c2 c4 c6
  have ct0 : cq 0 = 32421 := by decide
  beta_reduce at fin
  rw [ct0] at c0' hs ⊢
  generalize (r0 j l + 2 ^ 16) / 2 ^ 17 = A0 at c0' fin
  generalize (r1 j l + 2 ^ 16) / 2 ^ 17 = A1 at c1 fin
  generalize (i1 j l + 2 ^ 16) / 2 ^ 17 = B1 at c2 fin
  generalize (r2 j l + 2 ^ 16) / 2 ^ 17 = A2 at c3 fin
  generalize (i2 j l + 2 ^ 16) / 2 ^ 17 = B2 at c4 fin
  generalize (r3 j l + 2 ^ 16) / 2 ^ 17 = A3 at c5 fin
  generalize (i3 j l + 2 ^ 16) / 2 ^ 17 = B3 at c6 fin
  have c0'' : (32421 : ℤ) = |32421| := by norm_num
  rw [← c0''] at hs
  norm_num at c0' c1 c2 c3 c4 c5 c6 fin hK ⊢
  linarith [hs, c0', c1, c2, c3, c4, c5, c6, fin, hK]

/- ### 2. The check of the waves, and the rows of one group -/

variable {Z : ℕ} {u : ℕ → ℤ} {d : ℕ → ℕ → ℤ} {gs : List (List PairCert.Wave)}

/-- What `rowsQ` says. -/
theorem rowsQ_iff (hg : rowsQ gs = true) : ∃ g0 g1 g2 g3 : List PairCert.Wave, gs = [g0, g1, g2, g3, []] ∧ g0.length + g1.length + (g2.length + g3.length) ≤ 15 ∧
    ∀ p < 4, (gs.getD p []).length ≤ 8 ∧ (∀ w ∈ gs.getD p [], w.q < 4) ∧ ∀ y < 32, sumL (mapL (fun w : PairCert.Wave => wtQ w y) (gs.getD p [])) ≤ 262143 := by
  obtain ⟨⟨h5, h4, h15⟩, h⟩ := by simpa only [rowsQ, andB_iff] using hg
  have h5 : gs.length = 5 := by rw [← lenL_len]; exact Nat.eq_of_beq_eq_true h5
  obtain ⟨g0, g1, g2, g3, g4, rfl⟩ : ∃ a b c d e, gs = [a, b, c, d, e] := by
    match gs, h5 with
    | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
  have h4 : g4 = [] := by
    have : lenL g4 = 0 := Nat.eq_of_beq_eq_true h4
    rw [lenL_len] at this
    exact List.length_eq_zero_iff.1 this
  subst h4
  refine ⟨g0, g1, g2, g3, rfl, ?_, fun p hp => ?_⟩
  · have := Nat.le_of_ble_eq_true h15
    simp only [lenL_len] at this
    exact this
  · have h' := allL_mem _ _ h p (by rw [iota_eq]; exact List.mem_range'.2 ⟨p, hp, by omega⟩)
    obtain ⟨h8, hy⟩ := andB_iff.1 h'
    obtain ⟨h8, hq⟩ := andB_iff.1 h8
    rw [nthL_eq] at h8 hy hq
    refine ⟨by rw [← lenL_len]; exact Nat.le_of_ble_eq_true h8, fun w hw => Nat.lt_succ_of_le (Nat.le_of_ble_eq_true (allL_mem _ _ hq w hw)), fun y hy' => ?_⟩
    exact Nat.le_of_ble_eq_true (allL_mem _ _ hy y (by rw [iota_eq]; exact List.mem_range'.2 ⟨y, hy', by omega⟩))

theorem two_le {x y a b : ℤ} {W : ℕ} (hx : |x| ≤ 2 ^ 22) (hy : |y| ≤ 2 ^ 22) (h : |a| + |b| ≤ (W : ℤ)) : |x * a + y * b| ≤ 2 ^ 22 * (W : ℤ) ∧ |x * a - y * b| ≤ 2 ^ 22 * (W : ℤ) := by
  have h1 : |x * a| ≤ 2 ^ 22 * |a| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have h2 : |y * b| ≤ 2 ^ 22 * |b| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
  have h3 : 2 ^ 22 * |a| + 2 ^ 22 * |b| ≤ 2 ^ 22 * (W : ℤ) := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left h (by norm_num)
  exact ⟨(abs_add_le _ _).trans (by linarith), (abs_sub _ _).trans (by linarith)⟩

theorem trig_wt {w : PairCert.Wave} (hq : w.q < 4) {y : ℕ} (hy : y < 32) : |cq (w.q * y)| + |if w.up = true then sq (w.q * y) else -sq (w.q * y)| ≤ (wtQ w y : ℤ) := by
  obtain ⟨q, up⟩ := w
  have h : ∀ q < 4, ∀ up : Bool, ∀ y < 32, |cq (q * y)| + |if up = true then sq (q * y) else -sq (q * y)| ≤ (wtQ ⟨q, up⟩ y : ℤ) := by decide +kernel
  exact h q hq up y hy

theorem lqQ_lt {l : ℕ} (h : l < 24) : lqQ l < 32 := by unfold lqQ; split_ifs <;> omega

/-- Both rows of a group, cut, in the sum (`f` false) or the difference of the parities. -/
theorem pair_GeQ (hn : 0 < n) (hZ : IsPack 32 (32 * n) Z u) (hu0 : ∀ i < 32 * n, 0 ≤ u i) (hu1 : ∀ i < 32 * n, u i < 2 ^ 23)
    (hd : ∀ k < 30, ∀ j < n, u (32 * j + k) = d k j + 2 ^ 22) (f : Bool) {st m : ℕ} {g : List PairCert.Wave} (hm : 1 ≤ m) (hl : g.length ≤ 8) (hs : st + g.length ≤ 15)
    (hq : ∀ w ∈ g, w.q < 4) (hy : ∀ y < 32, sumL (mapL (fun w : PairCert.Wave => wtQ w y) g) ≤ 262143) :
    Ge n (cutE (ceOf n) (cmD n) m (halfQ (cqOf n) (cmD n) f (reQ (cqOf n) (rowQ (ceOf n) Z 0 0 g st) (rowQ (ceOf n) Z 0 1 g st))
          (reQ (cqOf n) (rowQ (ceOf n) Z 1 0 g st) (rowQ (ceOf n) Z 1 1 g st)))) m
        (fun j l => ((if f = true then rPar d 0 g st j l - rPar d 1 g st j l else rPar d 0 g st j l + rPar d 1 g st j l) + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608 ∧
      Ge n (cutE (ceOf n) (cmD n) m (halfQ (cqOf n) (cmD n) f (imQ (cqOf n) (rowQ (ceOf n) Z 0 0 g st) (rowQ (ceOf n) Z 0 1 g st))
          (imQ (cqOf n) (rowQ (ceOf n) Z 1 0 g st) (rowQ (ceOf n) Z 1 1 g st)))) m
        (fun j l => ((if f = true then iPar d 0 g st j l - iPar d 1 g st j l else iPar d 0 g st j l + iPar d 1 g st j l) + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608 := by
  have hdb : ∀ k < 30, ∀ j < n, |d k j| ≤ 2 ^ 22 := fun k hk j hj => by
    have h1 := hu0 (32 * j + k) (by omega)
    have h2 := hu1 (32 * j + k) (by omega)
    rw [hd k hk j hj] at h1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have big : ∀ {F : ℕ → PairCert.Wave → ℤ} {l : ℕ}, l < 24 → (∀ i w, w ∈ g → st ≤ i → i < st + g.length → |F i w| ≤ 2 ^ 22 * (wtQ w (lqQ l) : ℤ)) → |gsum F g st| ≤ 2 ^ 40 := fun {F l} hl' h => by
    have h1 := gsum_le (W := fun w : PairCert.Wave => wtQ w (lqQ l)) g st h
    have h2 : ((sumL (mapL (fun w : PairCert.Wave => wtQ w (lqQ l)) g) : ℕ) : ℤ) ≤ 262143 := by exact_mod_cast hy _ (lqQ_lt hl')
    calc _ ≤ _ := h1
      _ ≤ 2 ^ 22 * 262143 := by linarith
      _ ≤ 2 ^ 40 := by norm_num
  have w0 : ∀ w : PairCert.Wave, ∀ l, (0 : ℤ) ≤ 2 ^ 22 * (wtQ w (lqQ l) : ℤ) := fun w l => by positivity
  have hP : ∀ par, ∀ e < 2, ∀ j < n, ∀ l < 24, |rowP d par e g st j l| ≤ 2 ^ 40 := fun par e he j hj l hl' => big hl' fun i w hw _ hi => by
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul (hdb _ (by omega) j hj) (clQ_le (hq w hw) hl').2.1 (abs_nonneg _) (by norm_num)
    · rw [abs_zero]; exact w0 w l
  have hr1 : ∀ par, ∀ j < n, ∀ l < 24, |rPar d par g st j l| ≤ 2 ^ 40 := fun par j hj l hl' => big hl' fun i w hw _ hi => by
    split_ifs
    · exact (two_le (hdb _ (by omega) j hj) (hdb _ (by omega) j hj) (clQ_le (hq w hw) hl').2.2).1
    · rw [abs_zero]; exact w0 w l
  have hi1 : ∀ par, ∀ j < n, ∀ l < 24, |iPar d par g st j l| ≤ 2 ^ 40 := fun par j hj l hl' => big hl' fun i w hw _ hi => by
    split_ifs
    · exact (two_le (hdb _ (by omega) j hj) (hdb _ (by omega) j hj) (clQ_le (hq w hw) hl').2.2).2
    · rw [abs_zero]; exact w0 w l
  have hr2 : ∀ j < n, ∀ l < 24, |if f = true then rPar d 0 g st j l - rPar d 1 g st j l else rPar d 0 g st j l + rPar d 1 g st j l| ≤ 2 ^ 40 := fun j hj l hl' => by
    split_ifs
    · unfold rPar; rw [← gsum_sub]
      refine big hl' fun i w hw _ hi => ?_
      have t := (two_le (hdb (2 * i + 0) (by omega) j hj) (hdb (2 * i + 1) (by omega) j hj) (clQ_le (hq w hw) hl').2.2).1
      rcases Nat.mod_two_eq_zero_or_one w.q with h | h
      · rw [if_pos h, if_neg (by omega), sub_zero]; exact t
      · rw [if_neg (by omega), if_pos h, zero_sub, abs_neg]; exact t
    · unfold rPar; rw [← gsum_add]
      refine big hl' fun i w hw _ hi => ?_
      have t := (two_le (hdb (2 * i + 0) (by omega) j hj) (hdb (2 * i + 1) (by omega) j hj) (clQ_le (hq w hw) hl').2.2).1
      rcases Nat.mod_two_eq_zero_or_one w.q with h | h
      · rw [if_pos h, if_neg (by omega), add_zero]; exact t
      · rw [if_neg (by omega), if_pos h, zero_add]; exact t
  have hi2 : ∀ j < n, ∀ l < 24, |if f = true then iPar d 0 g st j l - iPar d 1 g st j l else iPar d 0 g st j l + iPar d 1 g st j l| ≤ 2 ^ 40 := fun j hj l hl' => by
    split_ifs
    · unfold iPar; rw [← gsum_sub]
      refine big hl' fun i w hw _ hi => ?_
      have t := (two_le (hdb (2 * i + 1) (by omega) j hj) (hdb (2 * i + 0) (by omega) j hj) (clQ_le (hq w hw) hl').2.2).2
      rcases Nat.mod_two_eq_zero_or_one w.q with h | h
      · rw [if_pos h, if_neg (by omega), sub_zero]; exact t
      · rw [if_neg (by omega), if_pos h, zero_sub, abs_neg]; exact t
    · unfold iPar; rw [← gsum_add]
      refine big hl' fun i w hw _ hi => ?_
      have t := (two_le (hdb (2 * i + 1) (by omega) j hj) (hdb (2 * i + 0) (by omega) j hj) (clQ_le (hq w hw) hl').2.2).2
      rcases Nat.mod_two_eq_zero_or_one w.q with h | h
      · rw [if_pos h, if_neg (by omega), add_zero]; exact t
      · rw [if_neg (by omega), if_pos h, zero_add]; exact t
  have hU : ∀ par, ((rowQ (ceOf n) Z par 0 g st : ℕ) : ℤ) = 64 * 2 ^ (1024 * n) + pn n (fun j l => 2 ^ 41 + rowP d par 0 g st j l) := fun par =>
    rowQ_val hn hZ hu0 hu1 hd (by norm_num) hl hs hq
  have hW : ∀ par, ((rowQ (ceOf n) Z par 1 g st : ℕ) : ℤ) = 64 * 2 ^ (1024 * n) + pn n (fun j l => 2 ^ 41 + rowP d par 1 g st j l) := fun par =>
    rowQ_val hn hZ hu0 hu1 hd (by norm_num) hl hs hq
  have vR : ∀ par, ((reQ (cqOf n) (rowQ (ceOf n) Z par 0 g st) (rowQ (ceOf n) Z par 1 g st) : ℕ) : ℤ) = pn n fun j l => 2 ^ 41 + rPar d par g st j l := fun par =>
    reQ_val (r := fun j l => rPar d par g st j l) (hU par) (hW par) (hP par 0 (by norm_num)) (hP par 1 (by norm_num)) (hr1 par) (fun j _ => rPar_0 par g st j)
      (fun j _ y hy => rPar_1 par g st j hy) (fun j _ y _ => (rPar_no par g st j y).1)
  have vI : ∀ par, ((imQ (cqOf n) (rowQ (ceOf n) Z par 0 g st) (rowQ (ceOf n) Z par 1 g st) : ℕ) : ℤ) = pn n fun j l => 2 ^ 41 + iPar d par g st j l := fun par =>
    imQ_val (r := fun j l => iPar d par g st j l) (hU par) (hW par) (hP par 0 (by norm_num)) (hP par 1 (by norm_num)) (hi1 par) (fun j _ => iPar_0 par g st j)
      (fun j _ y hy => iPar_1 par g st j hy) (fun j _ y _ => (rPar_no par g st j y).2)
  exact ⟨cutE_Ge hn hm hr2 (halfQ_val (vR 0) (vR 1) f hr2), cutE_Ge hn hm hi2 (halfQ_val (vI 0) (vI 1) f hi2)⟩

/- ### 3. The test -/

variable {a θ : ℕ} {z : ℕ → ℕ → ℕ → ℤ × ℤ}

/-- The lane of a position. -/
theorem lane_of {y : ℕ} (hy : y < 32) : ∃ f : Bool, ∃ l < 16, ypQ f l = y := by
  have h : ∀ y < 32, ∃ f : Bool, ∃ l < 16, ypQ f l = y := by decide
  exact h y hy

/-- **The test for 32 positions a side is right**, on a pack with the turn slow. -/
theorem posQ_sound (hn : 0 < n) (hg : rowsQ gs = true) (hZ : IsPack 32 (32 * n) Z u) (hu0 : ∀ i < 32 * n, 0 ≤ u i) (hu1 : ∀ i < 32 * n, u i < 2 ^ 23)
    (hd : ∀ k < 30, ∀ j < n, u (32 * j + k) = d k j + 2 ^ 22)
    (hz : ∀ p < 5, ∀ i < waveNum gs p, ∀ j < n, d (2 * (slot0 gs p + i)) j = (z p i j).1 ∧ d (2 * (slot0 gs p + i) + 1) j = (z p i j).2)
    (h : posQ n gs Z a θ = true) :
    ∀ x y j : ℕ, x < 32 → y < 32 → j < n → Vint gs (ctN 32421 32) (snN 32421 32) z 1 x y j + 32421 * a ≤ θ := by
  intro x y j hx hy hj
  obtain ⟨g0, g1, g2, g3, hgs, h15, hrow⟩ := rowsQ_iff hg
  have s0 : slot0 gs 0 = 0 := by simp [slot0]
  have s1 : slot0 gs 1 = g0.length := by simp [slot0, hgs]
  have s2 : slot0 gs 2 = g0.length + g1.length := by simp [slot0, hgs]
  have s3 : slot0 gs 3 = g0.length + g1.length + g2.length := by simp [slot0, hgs, add_assoc]
  have d0 : gs.getD 0 [] = g0 := by rw [hgs]; rfl
  have d1 : gs.getD 1 [] = g1 := by rw [hgs]; rfl
  have d2 : gs.getD 2 [] = g2 := by rw [hgs]; rfl
  have d3 : gs.getD 3 [] = g3 := by rw [hgs]; rfl
  have d4 : waveNum gs 4 = 0 := by rw [hgs]; rfl
  have n0 : nthL List.nil gs 0 = g0 := by rw [nthL_eq, d0]
  have n1 : nthL List.nil gs 1 = g1 := by rw [nthL_eq, d1]
  have n2 : nthL List.nil gs 2 = g2 := by rw [nthL_eq, d2]
  have n3 : nthL List.nil gs 3 = g3 := by rw [nthL_eq, d3]
  obtain ⟨w0, q0, y0⟩ := hrow 0 (by norm_num)
  obtain ⟨w1, q1, y1⟩ := hrow 1 (by norm_num)
  obtain ⟨w2, q2, y2⟩ := hrow 2 (by norm_num)
  obtain ⟨w3, q3, y3⟩ := hrow 3 (by norm_num)
  rw [d0] at w0 q0 y0; rw [d1] at w1 q1 y1; rw [d2] at w2 q2 y2; rw [d3] at w3 q3 y3
  obtain ⟨f, l, hl, hyl⟩ := lane_of hy
  have h' : andB (andB (Nat.ble 1374389534720 (c0Q a θ)) (Nat.ble (c0Q a θ) 3023656976384))
      (allL (fun b : Bool => xOKQ (cmD n)
        (Nat.add (Nat.mul 32421 (cutE (ceOf n) (cmD n) 64 (halfQ (cqOf n) (cmD n) b (reQ (cqOf n) (rowQ (ceOf n) Z 0 0 (nthL List.nil gs 0) 0) (rowQ (ceOf n) Z 0 1 (nthL List.nil gs 0) 0))
          (reQ (cqOf n) (rowQ (ceOf n) Z 1 0 (nthL List.nil gs 0) 0) (rowQ (ceOf n) Z 1 1 (nthL List.nil gs 0) 0))))) (Nat.mul (c0Q a θ) (cmD n).on))
        (cutE (ceOf n) (cmD n) 4 (halfQ (cqOf n) (cmD n) b (reQ (cqOf n) (rowQ (ceOf n) Z 0 0 (nthL List.nil gs 1) (lenL (nthL List.nil gs 0))) (rowQ (ceOf n) Z 0 1 (nthL List.nil gs 1) (lenL (nthL List.nil gs 0))))
          (reQ (cqOf n) (rowQ (ceOf n) Z 1 0 (nthL List.nil gs 1) (lenL (nthL List.nil gs 0))) (rowQ (ceOf n) Z 1 1 (nthL List.nil gs 1) (lenL (nthL List.nil gs 0))))))
        (cutE (ceOf n) (cmD n) 16 (halfQ (cqOf n) (cmD n) b (reQ (cqOf n) (rowQ (ceOf n) Z 0 0 (nthL List.nil gs 2) (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))))
            (rowQ (ceOf n) Z 0 1 (nthL List.nil gs 2) (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1)))))
          (reQ (cqOf n) (rowQ (ceOf n) Z 1 0 (nthL List.nil gs 2) (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))))
            (rowQ (ceOf n) Z 1 1 (nthL List.nil gs 2) (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1)))))))
        (cutE (ceOf n) (cmD n) 1 (halfQ (cqOf n) (cmD n) b
          (reQ (cqOf n) (rowQ (ceOf n) Z 0 0 (nthL List.nil gs 3) (Nat.add (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))) (lenL (nthL List.nil gs 2))))
            (rowQ (ceOf n) Z 0 1 (nthL List.nil gs 3) (Nat.add (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))) (lenL (nthL List.nil gs 2)))))
          (reQ (cqOf n) (rowQ (ceOf n) Z 1 0 (nthL List.nil gs 3) (Nat.add (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))) (lenL (nthL List.nil gs 2))))
            (rowQ (ceOf n) Z 1 1 (nthL List.nil gs 3) (Nat.add (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))) (lenL (nthL List.nil gs 2)))))))
        (cutE (ceOf n) (cmD n) 4 (halfQ (cqOf n) (cmD n) b (imQ (cqOf n) (rowQ (ceOf n) Z 0 0 (nthL List.nil gs 1) (lenL (nthL List.nil gs 0))) (rowQ (ceOf n) Z 0 1 (nthL List.nil gs 1) (lenL (nthL List.nil gs 0))))
          (imQ (cqOf n) (rowQ (ceOf n) Z 1 0 (nthL List.nil gs 1) (lenL (nthL List.nil gs 0))) (rowQ (ceOf n) Z 1 1 (nthL List.nil gs 1) (lenL (nthL List.nil gs 0))))))
        (cutE (ceOf n) (cmD n) 16 (halfQ (cqOf n) (cmD n) b (imQ (cqOf n) (rowQ (ceOf n) Z 0 0 (nthL List.nil gs 2) (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))))
            (rowQ (ceOf n) Z 0 1 (nthL List.nil gs 2) (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1)))))
          (imQ (cqOf n) (rowQ (ceOf n) Z 1 0 (nthL List.nil gs 2) (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))))
            (rowQ (ceOf n) Z 1 1 (nthL List.nil gs 2) (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1)))))))
        (cutE (ceOf n) (cmD n) 1 (halfQ (cqOf n) (cmD n) b
          (imQ (cqOf n) (rowQ (ceOf n) Z 0 0 (nthL List.nil gs 3) (Nat.add (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))) (lenL (nthL List.nil gs 2))))
            (rowQ (ceOf n) Z 0 1 (nthL List.nil gs 3) (Nat.add (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))) (lenL (nthL List.nil gs 2)))))
          (imQ (cqOf n) (rowQ (ceOf n) Z 1 0 (nthL List.nil gs 3) (Nat.add (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))) (lenL (nthL List.nil gs 2))))
            (rowQ (ceOf n) Z 1 1 (nthL List.nil gs 3) (Nat.add (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))) (lenL (nthL List.nil gs 2))))))))
        [false, true]) = true := h
  obtain ⟨hc, hall⟩ := andB_iff.1 h'
  obtain ⟨hc1, hc2⟩ := andB_iff.1 hc
  have hc1 := Nat.le_of_ble_eq_true hc1
  have hc2 := Nat.le_of_ble_eq_true hc2
  have hx' := allL_mem _ _ hall f (by cases f <;> simp)
  beta_reduce at hx'
  rw [xOKQ_eq, n0, n1, n2, n3, lenL_len, lenL_len, lenL_len] at hx'
  have P0 := pair_GeQ (m := 64) hn hZ hu0 hu1 hd f (st := 0) (by norm_num) w0 (by omega) q0 y0
  have P1 := pair_GeQ (m := 4) hn hZ hu0 hu1 hd f (st := g0.length) (by norm_num) w1 (by omega) q1 y1
  have P2 := pair_GeQ (m := 16) hn hZ hu0 hu1 hd f (st := g0.length + g1.length) (by norm_num) w2 (by omega) q2 y2
  have P3 := pair_GeQ (m := 1) hn hZ hu0 hu1 hd f (st := g0.length + g1.length + g2.length) (by norm_num) w3 (by omega) q3 y3
  have fin := rows_endQ P0.1 P1.1 P2.1 P3.1 P1.2 P2.2 P3.2 hc1 hc2 hx' hj (show l < 24 by omega) hx
  beta_reduce at fin
  rw [half_re q0 f 0 j hl, half_re q1 f _ j hl, half_re q2 f _ j hl, half_re q3 f _ j hl, half_im q1 f _ j hl, half_im q2 f _ j hl, half_im q3 f _ j hl, hyl] at fin
  have z0 := hz 0 (by norm_num)
  have z1 := hz 1 (by norm_num)
  have z2 := hz 2 (by norm_num)
  have z3 := hz 3 (by norm_num)
  rw [s0] at z0; rw [s1] at z1; rw [s2] at z2; rw [s3] at z3
  have e0 := reP_eq (y := y) z0 hj
  have e1 := reP_eq (y := y) z1 hj
  have e1' := imP_eq (y := y) z1 hj
  have e2 := reP_eq (y := y) z2 hj
  have e2' := imP_eq (y := y) z2 hj
  have e3 := reP_eq (y := y) z3 hj
  have e3' := imP_eq (y := y) z3 hj
  rw [d0] at e0; rw [d1] at e1 e1'; rw [d2] at e2 e2'; rw [d3] at e3 e3'
  rw [e0, e1, e1', e2, e2', e3, e3'] at fin
  have V : Vint gs (ctN 32421 32) (snN 32421 32) z 1 x y j =
      (Yint gs (ctN 32421 32) (snN 32421 32) z 0 y j).1 * cq 0 +
      ((Yint gs (ctN 32421 32) (snN 32421 32) z 1 y j).1 * cq x + (Yint gs (ctN 32421 32) (snN 32421 32) z 1 y j).2 * -sq x) +
      ((Yint gs (ctN 32421 32) (snN 32421 32) z 2 y j).1 * cq (2 * x) + (Yint gs (ctN 32421 32) (snN 32421 32) z 2 y j).2 * -sq (2 * x)) +
      ((Yint gs (ctN 32421 32) (snN 32421 32) z 3 y j).1 * cq (3 * x) + (Yint gs (ctN 32421 32) (snN 32421 32) z 3 y j).2 * -sq (3 * x)) := by
    have s00 : sq 0 = 0 := by decide
    have y4 : Yint gs (ctN 32421 32) (snN 32421 32) z 4 y j = (0, 0) := by simp only [Yint, d4, Finset.range_zero, Finset.sum_empty]
    rw [Vint, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, y4]
    simp only [cqN_eq, sqN_eq, zero_mul, one_mul, s00]
    ring
  rw [V]
  exact fin

/-- **The test for 32 positions a side on S02's packs is right:** the statement of `posGE_sound` for `posGQ`, with `H = 16` and `tt = 32421`. -/
theorem posGQ_sound (P : Par) (groups : List (List PairCert.Wave)) (l : LP) (Z a θ : ℕ) (z : ℕ → ℕ → ℕ → ℤ × ℤ) (hF : P.F = 64) (h16 : 16 ∣ P.n) (h0 : 0 < P.n)
    (hl : l.H = 16 ∧ l.tt = 32421 ∧ l.bw = 22) (hg : rowsQ groups = true) (hk : kwOf groups = 15) (hZ : ZHolds P l groups Z z) (h : posGQ P.n groups Z a θ = true) :
    ∀ x y j : ℕ, x < 2 * l.H → y < 2 * l.H → j < P.n → Vz l groups z x y j + l.tt * a ≤ θ := by
  obtain ⟨hH, htt, hbw⟩ := hl
  have e32 : 2 * l.H = 32 := by rw [hH]
  obtain ⟨g0, g1, g2, g3, hgs, -, -⟩ := rowsQ_iff hg
  obtain ⟨u, z', hu, hub, hz, hon⟩ := conv_data hF h16 h0 hbw (by rw [hgs]; rfl) hk hZ
  intro x y j hx hy hj
  unfold Vz
  rw [e32] at hx hy ⊢
  rw [htt]
  obtain ⟨j', hj', e⟩ := hon j hj
  have h' : posQ P.n groups (convG P.n Z) a θ = true := by rw [← convD_eq h0]; exact h
  have fin := posQ_sound (d := fun k j => u (32 * j + k) - 2 ^ 22) (z := z') h0 hg hu (fun i _ => (hub i).1) (fun i _ => (hub i).2) (fun k _ j _ => by ring) hz h' x y j' hx hy hj'
  have e2 : Vint groups (ctN 32421 32) (snN 32421 32) z' 1 x y j' = Vint groups (ctN 32421 32) (snN 32421 32) z 1 x y j := by
    simp only [Vint, Yint, e]
  rw [e2] at fin
  exact fin

end E99Hoop.Slim.W4.Q
