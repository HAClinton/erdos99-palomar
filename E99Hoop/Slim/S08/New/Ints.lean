module

public import E99Hoop.Slim.S08.New.Pack
public import E99Hoop.Slim.S08.New.Scan

@[expose] public section

/-!
# What the tests of the checker say at a slope between the two ends of the cell

`E t a b` is the mean of the values `a`, `b` at the two ends; `E_mono` takes an inequality of naturals at both ends to the means.
* `near_sound`: the sites taken out by a window, at most `near` many; every other site near a point of the window is high.
* `pair_sound`: (W2) for two windows, or for a window with itself.
-/

namespace E99Hoop.Slim.S07

open E99Hoop.Slim.S08

noncomputable section

/-- The mean of `a` and `b` with the weights `1 - t` and `t`. -/
def E (t : ℝ) (a b : ℕ) : ℝ := (1 - t) * a + t * b

/-- The difference of the points `p`, `q` is nearer than 1 to the site `(S, J)`. -/
def Nr (p q : ℕ × ℕ) (S J : ℤ) : Prop := ((p.1 : ℤ) - q.1 - S * K) ^ 2 + 3 * ((p.2 : ℤ) - q.2 - J * K) ^ 2 < 4398046511104

variable {r0 r1 M G : ℕ} {v w : Win} {t : ℝ} {p q : ℕ × ℕ} {S J : ℤ}

theorem mm {u x y : ℝ} (h : 0 ≤ u) (k : x ≤ y) : u * x ≤ u * y := mul_le_mul_of_nonneg_left k h

theorem E_mono (ht : 0 ≤ t ∧ t ≤ 1) {a b c d : ℕ} (h : a ≤ c) (h' : b ≤ d) : E t a b ≤ E t c d :=
  add_le_add (mm (sub_nonneg.2 ht.2) (Nat.cast_le.2 h)) (mm ht.1 (Nat.cast_le.2 h'))

theorem winsOK_sound {W : List Win} (h : winsOK r0 r1 M G W = true) :
    (∀ w ∈ W, winOK r0 r1 w (pk w.P) = true ∧ selfOK r0 r1 M G w (pk w.P) = true) ∧ W.Pairwise fun w v => twoOK r0 r1 M G v w (pk w.P) = true := by
  induction W with
  | nil => simp
  | cons w W ih =>
    have h : (winOK r0 r1 w (pk w.P) && (selfOK r0 r1 M G w (pk w.P) && (W.all (fun v => twoOK r0 r1 M G v w (pk w.P)) && winsOK r0 r1 M G W))) = true := h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨List.forall_mem_cons.2 ⟨⟨h.1, h.2.1⟩, (ih h.2.2.2).1⟩, List.pairwise_cons.2 ⟨h.2.2.1, (ih h.2.2.2).2⟩⟩

/-- The site, if the points are in boxes. -/
theorem box {a b c d a' b' c' d' : ℕ} {X Y : Prop} (h : Nr p q S J) (hp : a * K ≤ p.1 ∧ p.1 ≤ b * K ∧ c * K ≤ p.2 ∧ p.2 ≤ d * K ∧ X)
    (hq : a' * K ≤ q.1 ∧ q.1 ≤ b' * K ∧ c' * K ≤ q.2 ∧ q.2 ≤ d' * K ∧ Y) :
    a ≤ b ∧ a' ≤ b' ∧ c ≤ d ∧ c' ≤ d' ∧ (a : ℤ) - b' - 2 < S ∧ S < b - a' + 2 ∧ (c : ℤ) - d' - 2 < J ∧ J < d - c' + 2 := by
  have k {y z : ℤ} (h : y ^ 2 + 3 * z ^ 2 < 4398046511104) : (-2097152 < y ∧ y < 2097152) ∧ -2097152 < z ∧ z < 2097152 :=
    ⟨abs_lt.1 (abs_lt_of_sq_lt_sq (by nlinarith) (by simp)), abs_lt.1 (abs_lt_of_sq_lt_sq (by nlinarith) (by simp))⟩
  have := k h
  unfold K at *
  omega

theorem near_sound (ht : 0 ≤ t ∧ t ≤ 1) (h0 : r0 ≤ R) (h1 : r1 ≤ R) (h : winOK r0 r1 w (pk w.P) = true) :
    ∃ Z : Finset (ℤ × ℤ), Z.card ≤ near r0 r1 w (pk w.P) ∧ ∀ x ∉ Z, ∀ p ∈ w.P, Nr p (64 * K, 64 * K) (2 * x.1 + x.2) x.2 →
      R * E t w.hi0 w.hi1 ≤ K * (E t r0 r1 * (2 * x.1 + x.2) + R * x.2) := by
  classical
  obtain ⟨⟨-, -, a1, a2, a3, a4⟩, hs, -, hP⟩ := winOK_sound h h0 h1
  have bx {p : ℕ × ℕ} (hp : p ∈ w.P) {S J : ℤ} (hd : Nr p 0 S J) :=
    box (a' := 0) (b' := 0) (c' := 0) (d' := 0) (Y := True) hd (hP p hp) (by simp)
  obtain ⟨N, hN⟩ : ∃ N, 129 = N := ⟨_, rfl⟩
  refine ⟨((Finset.range N ×ˢ Finset.range N).filter fun n => (n.1 + 1 * n.2) % 2 = 0 ∧ (∃ p ∈ w.P, Nr p 0 n.1 n.2) ∧
      ¬ R * E t w.hi0 w.hi1 ≤ K * (E t r0 r1 * (n.1 - 64) + R * (n.2 - 64))).image fun n => (((n.1 : ℤ) - n.2) / 2, (n.2 : ℤ) - 64), ?_, fun x hx p hp hd => ?_⟩
  · unfold near
    refine Finset.card_image_le.trans (card_le_rows (M := 2) (G := 1) (l := w.xa - 2) (r := w.xb + 2) (j := w.ya - 1) (n := w.yb + 3 - w.ya) two_pos _ fun n hn => ?_)
    obtain ⟨-, hn, ⟨p, hp, hd⟩, hh⟩ := Finset.mem_filter.1 hn
    have b := bx hp hd
    refine ⟨by omega, by omega, by omega, by omega, hn, fun e => hh ?_, fun e => ?_, eq_false_of_ne_true fun e => ?_⟩
    · have k {r A : ℕ} (h : (R * A + 1048575) / K + 64 * (r + R) ≤ r * n.1 + R * n.2) : R * A + K * (64 * (r + R)) ≤ K * (r * n.1 + R * n.2) := by
        unfold K at *
        omega
      have := E_mono ht (k e.1) (k e.2)
      unfold E at *
      push_cast at this
      linarith
    · have := e.1
      unfold R at this
      omega
    · have := far_sound (x := n.1 * K) (y := n.2 * K) (sep_sound hs).1 e hp
      simp only [Nr, Prod.fst_zero, Prod.snd_zero] at hd
      push_cast at *
      linarith
  · have hd : Nr p 0 (2 * x.1 + x.2 + 64) (x.2 + 64) := by
      simp only [Nr, Prod.fst_zero, Prod.snd_zero] at *
      push_cast at *
      linarith
    have b := bx hp hd
    obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 2 * x.1 + x.2 + 64 by omega)
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x.2 + 64 by omega)
    by_contra hh
    refine hx (Finset.mem_image.2 ⟨(s, j), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (show s < N by omega),
      Finset.mem_range.2 (show j < N by omega)⟩, show (s + 1 * j) % 2 = 0 by omega, ⟨p, hp, by rwa [hs, hj] at hd⟩, fun e => hh ?_⟩,
      Prod.ext (show ((s : ℤ) - j) / 2 = x.1 by omega) (show (j : ℤ) - 64 = x.2 by omega)⟩)
    have hs : (2 * x.1 + x.2 + 64 : ℝ) = s := by exact_mod_cast hs
    have hj : (x.2 + 64 : ℝ) = j := by exact_mod_cast hj
    rw [← hs, ← hj] at e
    linarith

theorem pair_sound (ht : 0 ≤ t ∧ t ≤ 1) (hM : 2 ≤ M) (h0 : r0 ≤ R) (h1 : r1 ≤ R) (hv : winOK r0 r1 v (pk v.P) = true) (hw : winOK r0 r1 w (pk w.P) = true)
    (hp : p ∈ v.P) (hq : q ∈ w.P) (hd : Nr p q S J) (hc : (M : ℤ) ∣ S + G * J)
    (h : twoOK r0 r1 M G v w (pk w.P) = true ∨ v = w ∧ selfOK r0 r1 M G w (pk w.P) = true ∧ (0 < J ∨ J = 0 ∧ 0 < S)) :
    R * E t v.hi0 v.hi1 ≤ R * E t w.lo0 w.lo1 + K * (E t r0 r1 * S + R * J) ∨
      R * E t w.hi0 w.hi1 + K * (E t r0 r1 * S + R * J) ≤ R * E t v.lo0 v.lo1 := by
  obtain ⟨⟨-, -, a1, a2, a3, a4⟩, -, -, hV⟩ := winOK_sound hv h0 h1
  obtain ⟨⟨-, -, b1, b2, b3, b4⟩, hs, -, hW⟩ := winOK_sound hw h0 h1
  have x := box hd (hV p hp) (hW q hq)
  obtain ⟨s, es⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ S + 64 * M by omega)
  obtain ⟨j, ej⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ J + 64 * M by omega)
  obtain rfl : S = s - 64 * M := by omega
  obtain rfl : J = j - 64 * M := by omega
  by_contra hn
  rw [not_or] at hn
  push_cast at hn
  have key {l j0 n : ℕ} (h : pair r0 r1 M G v w (pk w.P) l j0 n = 0) (c1 : j0 ≤ j) (c2 : j < j0 + n) (c3 : l < s) : False := by
    unfold pair at h
    refine absurd (Nat.le_trans (card_le_rows (by omega) {(s, j)} fun _ e => ?_) h.le) (by simp)
    rw [Finset.mem_singleton.1 e]
    refine ⟨c1, c2, c3, show s < 64 * M + v.xb + 2 - w.xa by omega, Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.1 ?_), fun e => hn.1 ?_, fun e => hn.2 ?_,
      eq_false_of_ne_true fun e => ?_⟩
    · obtain ⟨k, hk⟩ := hc
      exact ⟨k + 64 + 64 * G, by push_cast; linear_combination hk⟩
    · have k {r A B : ℕ} (h : (R * A + (r + R) * (64 * M) * K - R * B + 1048575) / K ≤ r * s + R * j) :
          R * A + (r + R) * (64 * M) * K ≤ R * B + K * (r * s + R * j) := by
        unfold K at *
        omega
      have := E_mono ht (k e.1) (k e.2)
      unfold E at *
      push_cast at this
      linarith
    · have k {r A B : ℕ} (h : r * s + R * j ≤ (R * A + (r + R) * (64 * M) * K - R * B) / K) :
          R * B + K * (r * s + R * j) ≤ R * A + (r + R) * (64 * M) * K := by
        unfold K R at *
        omega
      have := E_mono ht (k e.1) (k e.2)
      unfold E at *
      push_cast at this
      linarith
    · have e := List.all_eq_true.1 e p hp
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq] at e
      have := far_sound (sep_sound hs).1 e.2.2 hq
      push_cast [Nat.cast_sub e.1, Nat.cast_sub e.2.1] at this
      unfold Nr at hd
      linarith
  simp only [twoOK, selfOK, Nat.beq_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Nat.succ_eq_add_one, Nat.add_eq_zero_iff] at h
  rcases h with h | ⟨rfl, h, hJ | hJ⟩
  · exact key h (by omega) (by omega) (by omega)
  · exact key h.2 (by omega) (by omega) (by omega)
  · exact key h.1 (by omega) (by omega) (by omega)

end

end E99Hoop.Slim.S07
