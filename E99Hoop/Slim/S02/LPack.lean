module

public import E99Hoop.Slim.S02.LevS
public import E99Hoop.Slim.S03.PackW

@[expose] public section

/-!
# The kernel function for a level: linear combinations of double packs, and the cut
-/

set_option autoImplicit false

namespace E99Hoop.Slim.S02.Lev

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03

namespace LPack

theorem and_iff {a b : Bool} : andB a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [andB]

theorem idx {n K D : ℕ} (hn : 0 < n) (hD : D < K * n) (s : ℕ) : D / n * n + (D % n + s) % n < K * n := by
  have h1 : D / n < K := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hD)
  calc D / n * n + (D % n + s) % n < D / n * n + n := Nat.add_lt_add_left (Nat.mod_lt _ hn) _
    _ = (D / n + 1) * n := by ring
    _ ≤ K * n := Nat.mul_le_mul_right _ h1

variable {P : Par} {kw : ℕ}

theorem turn (hG : P.Good) {x s : ℕ} {g : ℕ → ℤ} {b : ℤ} (hx : IsPack P.F (2 * kw * P.n) x (fun D => g D + b))
    (hb : ∀ D < 2 * kw * P.n, 0 ≤ g D + b ∧ g D + b < 2 ^ P.F) (hs : s ≤ P.n) :
    IsPack P.F (2 * kw * P.n) (rotW (conW P kw) x s) (fun D => trn P.n s g D + b) := rotWStmt P kw x s _ hG hx hb hs

theorem rotz (hG : P.Good) {x s : ℕ} {g : ℕ → ℤ} {b : ℤ} (hx : IsPack P.F (2 * kw * P.n) x (fun D => g D + b))
    (hb : ∀ D < 2 * kw * P.n, 0 ≤ g D + b ∧ g D + b < 2 ^ P.F) (hs : s ≤ P.n) :
    IsPack P.F (2 * kw * P.n) (rotZ (conW P kw) x s) (fun D => trn P.n s g D + b) := by
  cases s with
  | zero => exact hx.congr fun D _ => by unfold trn; rw [Nat.add_zero, Nat.mod_mod, Nat.div_add_mod']
  | succ s => exact turn hG hx hb hs

theorem room {l : LP} {Dc : ℕ} (hR : PackRoom P l Dc) : (128 : ℤ) * 2 ^ P.sx ≤ 2 ^ P.F := by
  calc (128 : ℤ) * 2 ^ P.sx = 2 ^ (P.sx + 7) := by rw [pow_add]; ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by have := hR.sx; omega)

end LPack

open LPack

/-- **The control value in the turn.** -/
theorem ctlStmt : CtlStmt := by
  intro P kw x l Dc g hG hR hx hg
  have S0 : (0 : ℤ) < 2 ^ P.sx := by positivity
  have r := room hR
  have hb : ∀ D < 2 * kw * P.n, 0 ≤ g D + 4 * 2 ^ P.sx ∧ g D + 4 * 2 ^ P.sx < 2 ^ P.F := fun D hD => by
    have := abs_le.1 (hg D hD)
    constructor <;> linarith
  have t : ∀ s D, D < 2 * kw * P.n → |trn P.n s g D| ≤ 3 * 2 ^ P.sx := fun s D hD => hg _ (idx hG.n_pos hD s)
  have e : ctlT (conW P kw) (conN (conW P kw) P l Dc) x =
      (8 * x + 2 ^ (P.sx + 5) * rep P.F (2 * kw * P.n)) - (rotW (conW P kw) x 1 + rotW (conW P kw) x (P.n - 1)) := by
    rw [← conW_d2]
    rfl
  rw [e]
  refine ⟨(((hx.smul 8).add (const_pack hG.F_pos _ (2 ^ (P.sx + 5)))).sub ((turn hG hx hb hG.n_pos).add (turn hG hx hb (Nat.sub_le _ 1))) fun D hD => ?_).congr fun D _ => ?_,
    fun D hD => ?_⟩
  · have a := abs_le.1 (hg D hD)
    have b := abs_le.1 (t 1 D hD)
    have c := abs_le.1 (t (P.n - 1) D hD)
    push_cast
    rw [pow_add]
    linarith
  · unfold ctD
    push_cast
    rw [pow_add]
    ring
  · have a := abs_le.1 (hg D hD)
    have b := abs_le.1 (t 1 D hD)
    have c := abs_le.1 (t (P.n - 1) D hD)
    unfold ctD
    rw [abs_le]
    constructor <;> linarith

namespace LPack

theorem sums (r : List Tm) : sumS false Tm.w r + sumS true Tm.w r = (r.map Tm.w).sum ∧ (sumS false Tm.w r : ℤ) - sumS true Tm.w r = (r.map Tm.z).sum := by
  induction r with
  | nil => exact ⟨rfl, rfl⟩
  | cons t r ih =>
    obtain ⟨i, s, b, w⟩ := t
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ← ih.1, ← ih.2]
    cases b
    · have e1 : sumS false Tm.w (⟨i, s, false, w⟩ :: r) = w + sumS false Tm.w r := rfl
      have e2 : sumS true Tm.w (⟨i, s, false, w⟩ :: r) = sumS true Tm.w r := rfl
      have e3 : Tm.z ⟨i, s, false, w⟩ = w := by simp [Tm.z]
      rw [e1, e2, e3]
      dsimp only
      push_cast
      constructor <;> ring
    · have e1 : sumS false Tm.w (⟨i, s, true, w⟩ :: r) = sumS false Tm.w r := rfl
      have e2 : sumS true Tm.w (⟨i, s, true, w⟩ :: r) = w + sumS true Tm.w r := rfl
      have e3 : Tm.z ⟨i, s, true, w⟩ = -w := by simp [Tm.z]
      rw [e1, e2, e3]
      dsimp only
      push_cast
      constructor <;> ring

/-- The loop of `recW`. -/
def run (W : ConW) (xs : List ℕ) (l : List Tm) : ℕ → ℕ :=
  @List.rec Tm (fun _ => Nat → Nat) (fun acc => acc)
    (fun t _ ih acc => ih (@Bool.rec (fun _ => Nat) (Nat.add acc (Nat.mul t.w (rotZ W (nthL 0 xs t.i) t.r))) (Nat.sub acc (Nat.mul t.w (rotZ W (nthL 0 xs t.i) t.r))) t.ng)) l

variable {P : Par} {kw : ℕ} {xs : List ℕ} {h : ℕ → ℕ → ℤ}

theorem recD_cons (n : ℕ) (t : Tm) (r : List Tm) (D : ℕ) : recD n h (t :: r) D = t.z * trn n t.r (h t.i) D + recD n h r D := by
  simp only [recD, List.map_cons, List.sum_cons]

theorem run_pack (hG : P.Good) (hF : (128 : ℤ) * 2 ^ P.sx ≤ 2 ^ P.F)
    (H : ∀ i < xs.length, IsPack P.F (2 * kw * P.n) (xs.getD i 0) (fun D => h i D + 56 * 2 ^ P.sx) ∧ ∀ D < 2 * kw * P.n, |h i D| ≤ 40 * 2 ^ P.sx) (r : List Tm) :
    ∀ (acc : ℕ) (f : ℕ → ℤ), (∀ t ∈ r, t.i < xs.length ∧ t.r ≤ P.n) → IsPack P.F (2 * kw * P.n) acc f →
      (∀ D < 2 * kw * P.n, 96 * 2 ^ P.sx * (((r.map Tm.w).sum : ℕ) : ℤ) ≤ f D) →
      IsPack P.F (2 * kw * P.n) (run (conW P kw) xs r acc) (fun D => f D + recD P.n h r D + 56 * 2 ^ P.sx * (r.map Tm.z).sum) := by
  have S0 : (0 : ℤ) < 2 ^ P.sx := by positivity
  induction r with
  | nil => intro acc f _ ha _; exact ha.congr fun D _ => by simp [recD]
  | cons t r ih =>
    intro acc f hr ha hf
    obtain ⟨hi, hs⟩ := hr t List.mem_cons_self
    obtain ⟨H1, H2⟩ := H t.i hi
    have hr' : ∀ t ∈ r, t.i < xs.length ∧ t.r ≤ P.n := fun t' ht => hr t' (List.mem_cons_of_mem _ ht)
    have hy := (rotz hG H1 (fun D hD => by have := abs_le.1 (H2 D hD); constructor <;> linarith) hs).smul t.w
    rw [← nthL_eq] at hy
    have hT : ∀ D < 2 * kw * P.n, 0 ≤ (t.w : ℤ) * (trn P.n t.r (h t.i) D + 56 * 2 ^ P.sx) ∧
        (t.w : ℤ) * (trn P.n t.r (h t.i) D + 56 * 2 ^ P.sx) + 96 * 2 ^ P.sx * (((r.map Tm.w).sum : ℕ) : ℤ) ≤ f D := fun D hD => by
      have a : |trn P.n t.r (h t.i) D| ≤ 40 * 2 ^ P.sx := H2 _ (idx hG.n_pos hD t.r)
      have a := abs_le.1 a
      have b := hf D hD
      rw [List.map_cons, List.sum_cons, Nat.cast_add] at b
      have w0 : (0 : ℤ) ≤ t.w := Nat.cast_nonneg _
      have c := mul_le_mul_of_nonneg_left (show trn P.n t.r (h t.i) D + 56 * 2 ^ P.sx ≤ 96 * 2 ^ P.sx by linarith) w0
      exact ⟨mul_nonneg w0 (by linarith), by linarith⟩
    have hS : (0 : ℤ) ≤ 96 * 2 ^ P.sx * (((r.map Tm.w).sum : ℕ) : ℤ) := by positivity
    obtain ⟨i, s, b, w⟩ := t
    cases b
    · refine (ih _ _ hr' (ha.add hy) fun D hD => ?_).congr fun D _ => ?_
      · have := hT D hD
        have := hf D hD
        rw [List.map_cons, List.sum_cons, Nat.cast_add] at this
        have w0 : (0 : ℤ) ≤ 96 * 2 ^ P.sx * (w : ℤ) := by positivity
        dsimp only at *
        linarith
      · rw [recD_cons, List.map_cons, List.sum_cons, show Tm.z ⟨i, s, false, w⟩ = w by simp [Tm.z]]
        ring
    · refine (ih _ _ hr' (ha.sub hy fun D hD => ?_) fun D hD => ?_).congr fun D _ => ?_
      · have := hT D hD
        linarith
      · have := hT D hD
        linarith
      · rw [recD_cons, List.map_cons, List.sum_cons, show Tm.z ⟨i, s, true, w⟩ = -w by simp [Tm.z]]
        ring

theorem recD_le (hG : P.Good) (H : ∀ i < xs.length, ∀ D < 2 * kw * P.n, |h i D| ≤ 40 * 2 ^ P.sx) {D : ℕ} (hD : D < 2 * kw * P.n) (r : List Tm) :
    (∀ t ∈ r, t.i < xs.length) → |recD P.n h r D| ≤ 40 * 2 ^ P.sx * (((r.map Tm.w).sum : ℕ) : ℤ) := by
  induction r with
  | nil => intro _; simp [recD]
  | cons t r ih =>
    intro hr
    have a : |trn P.n t.r (h t.i) D| ≤ 40 * 2 ^ P.sx := H _ (hr t List.mem_cons_self) _ (idx hG.n_pos hD t.r)
    have z : |t.z| = (t.w : ℤ) := by unfold Tm.z; split <;> simp
    have b := ih fun t' ht => hr t' (List.mem_cons_of_mem _ ht)
    rw [recD_cons, List.map_cons, List.sum_cons, Nat.cast_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, z]
    have c := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℤ) t.w)
    linarith

end LPack

/-- **A recipe.** -/
theorem recStmt : RecStmt := by
  intro P kw l Dc xs h r hG hR H hok
  obtain ⟨o1, o2⟩ := and_iff.1 hok
  obtain ⟨o3, o4⟩ := and_iff.1 o2
  rw [allL_eq, List.all_eq_true] at o1
  have hm : ∀ t ∈ r, t.i < xs.length ∧ t.r ≤ P.n := fun t ht => by
    have := and_iff.1 (o1 t ht)
    exact ⟨Nat.le_of_ble_eq_true this.1, Nat.le_of_ble_eq_true this.2⟩
  have b3 : sumS false Tm.w r = Dc + sumS true Tm.w r := Nat.eq_of_beq_eq_true o3
  have b4 : sumS false Tm.w r + sumS true Tm.w r ≤ l.Wm := Nat.le_of_ble_eq_true o4
  obtain ⟨s1, s2⟩ := sums r
  rw [s1] at b4
  have hz : (r.map Tm.z).sum = (Dc : ℤ) := by rw [← s2, b3]; push_cast; ring
  have b5 : (((r.map Tm.w).sum : ℕ) : ℤ) ≤ l.Wm := by exact_mod_cast b4
  have S0 : (0 : ℤ) < 2 ^ P.sx := by positivity
  have b6 := mul_le_mul_of_nonneg_left b5 S0.le
  have b7 : (96 : ℤ) * 2 ^ P.sx * l.Wm ≤ l.kR := by exact_mod_cast hR.kR_lo
  have e : recW (conW P kw) (conN (conW P kw) P l Dc) xs r = run (conW P kw) xs r (l.kR * rep P.F (2 * kw * P.n)) := by
    rw [← conW_d2]
    rfl
  rw [e]
  refine ⟨(run_pack hG (room hR) H r _ _ hm (const_pack hG.F_pos _ l.kR) fun D _ => by linarith).congr fun D _ => ?_, fun D hD => ?_⟩
  · rw [hz]
    ring
  · have := recD_le hG (fun i hi => (H i hi).2) hD r fun t ht => (hm t ht).1
    linarith

namespace LPack

theorem and_shift (q s M : ℕ) : q &&& (2 ^ s * M) = 2 ^ s * ((q >>> s) &&& M) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_shiftRight]
  by_cases h : s ≤ i
  · have := Nat.add_sub_cancel' h
    simp [h, this]
  · simp [h]

/-- **The cut** of a pack with the bias `b0`, and the test that its digits are small. -/
theorem cut {F N m b b0 x q : ℕ} {X : ℕ → ℤ} (m0 : 1 ≤ m) (mF : m ≤ F) (bF : b + 3 ≤ F) (hd : 2 ^ m ∣ b0) (hb : b0 ≤ 2 ^ (F - 3))
    (hx : IsPack F N x (fun D => X D + (b0 : ℤ))) (hX : ∀ D < N, |X D| ≤ b0)
    (hq : q = (((x + 2 ^ (m - 1) * rep F N) >>> m) &&& ((2 ^ (F - m) - 1) * rep F N)) + (2 ^ (F - 2) + 2 ^ b - b0 >>> m) * rep F N)
    (ht : q &&& ((2 ^ F - 2 ^ (b + 1)) * rep F N) = 2 ^ (F - 2) * rep F N) :
    ∃ z : ℕ → ℤ, IsPack F N (q - 2 ^ (F - 2) * rep F N) (fun D => z D + 2 ^ b) ∧ ∀ D < N, -2 ^ b ≤ z D ∧ z D < 2 ^ b ∧ 2 * |2 ^ m * z D - X D| ≤ 2 ^ m := by
  obtain ⟨c, rfl⟩ := hd
  have F0 : 0 < F := by omega
  have p0 : (1 : ℤ) ≤ 2 ^ (m - 1) := one_le_pow₀ (by norm_num)
  have T0 : (1 : ℤ) ≤ 2 ^ (F - 3) := one_le_pow₀ (by norm_num)
  have b0 : (0 : ℤ) < 2 ^ b := by positivity
  have c0 : (0 : ℤ) ≤ c := Nat.cast_nonneg _
  have pm : (2 : ℤ) ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
  have pF : (2 : ℤ) ^ F = 8 * 2 ^ (F - 3) := by rw [show (8 : ℤ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
  have pF2 : (2 : ℤ) ^ (F - 2) = 2 * 2 ^ (F - 3) := by rw [← pow_succ']; congr 1; omega
  have pb : (2 : ℤ) ^ b ≤ 2 ^ (F - 3) := pow_le_pow_right₀ (by norm_num) (by omega)
  have ph : (2 : ℤ) ^ (m - 1) ≤ 4 * 2 ^ (F - 3) := by
    calc (2 : ℤ) ^ (m - 1) ≤ 2 ^ (F - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 4 * 2 ^ (F - 3) := by rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have hb' : (2 : ℤ) ^ m * c ≤ 2 ^ (F - 3) := by exact_mod_cast hb
  have cT : (c : ℤ) ≤ 2 ^ (F - 3) := by nlinarith
  have es : (2 ^ m * c) >>> m = c := by rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by positivity)]
  have hX' : ∀ D < N, -(2 ^ m * c) ≤ X D ∧ X D ≤ 2 ^ m * c := fun D hD => by
    have := abs_le.1 (hX D hD)
    push_cast at this
    exact this
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℤ, z = fun D => (X D + 2 ^ (m - 1)) / 2 ^ m := ⟨_, rfl⟩
  have zf : ∀ D, z D * 2 ^ m ≤ X D + 2 ^ (m - 1) ∧ X D + 2 ^ (m - 1) < (z D + 1) * 2 ^ m := fun D => by
    rw [hz]
    exact ⟨Int.ediv_mul_le _ (by positivity), Int.lt_ediv_add_one_mul_self _ (by positivity)⟩
  have zb : ∀ D < N, 0 ≤ z D + 2 ^ b + 2 ^ (F - 2) ∧ z D + 2 ^ b + 2 ^ (F - 2) < 2 ^ F := fun D hD => by
    obtain ⟨a1, a2⟩ := zf D
    obtain ⟨a3, a4⟩ := hX' D hD
    have g1 : 0 ≤ z D + c := by
      by_contra hc
      have : z D + c + 1 ≤ 0 := by omega
      have := mul_nonneg_of_nonpos_of_nonpos (a := z D + c + 1) (b := -(2 ^ m)) this (by linarith)
      linarith
    have g2 : z D ≤ 2 ^ (F - 3) + 1 := by
      by_contra hc
      have h1 : 0 ≤ z D - 2 ^ (F - 3) - 2 := by omega
      have h2 := mul_nonneg h1 (by linarith : (0 : ℤ) ≤ 2 ^ (m - 1))
      have h3 := mul_nonneg (by linarith : (0 : ℤ) ≤ 2 ^ (m - 1) - 1) (by linarith : (0 : ℤ) ≤ 2 ^ (F - 3))
      rw [pm] at a1 a4 hb'
      linarith
    constructor <;> linarith
  have y0 : ∀ D < N, 0 ≤ X D + ((2 ^ m * c : ℕ) : ℤ) + ((2 ^ (m - 1) : ℕ) : ℤ) ∧ X D + ((2 ^ m * c : ℕ) : ℤ) + ((2 ^ (m - 1) : ℕ) : ℤ) < 2 ^ F := fun D hD => by
    have := hX' D hD
    push_cast
    constructor <;> linarith
  have p1 := (hx.add (const_pack F0 N (2 ^ (m - 1)))).mask (s := m) (m := F - m) F0 (fun D hD => (y0 D hD).1) (fun D hD => (y0 D hD).2) (by omega)
    (fun D hD => by rw [Nat.add_sub_cancel' mF]; exact (y0 D hD).2)
  have p3 : IsPack F N q (fun D => z D + 2 ^ b + 2 ^ (F - 2)) := by
    rw [hq]
    refine (p1.add (const_pack F0 N _)).congr fun D _ => ?_
    have hc : c ≤ 2 ^ (F - 2) + 2 ^ b := by
      have : (c : ℤ) ≤ 2 ^ (F - 2) + 2 ^ b := by linarith
      exact_mod_cast this
    rw [es, Nat.cast_sub hc, hz]
    push_cast
    rw [show X D + 2 ^ m * (c : ℤ) + 2 ^ (m - 1) = X D + 2 ^ (m - 1) + c * 2 ^ m by ring, Int.add_mul_ediv_right _ _ (by positivity)]
    ring
  have p4 := p3.mask (s := b + 1) (m := F - (b + 1)) F0 (fun D hD => (zb D hD).1) (fun D hD => (zb D hD).2) (by omega)
    (fun D hD => by rw [Nat.add_sub_cancel' (by omega)]; exact (zb D hD).2)
  have e1 : (2 ^ F - 2 ^ (b + 1)) * rep F N = 2 ^ (b + 1) * ((2 ^ (F - (b + 1)) - 1) * rep F N) := by
    have : 2 ^ F = 2 ^ (b + 1) * 2 ^ (F - (b + 1)) := by rw [← pow_add]; congr 1; omega
    rw [this, ← mul_assoc, Nat.mul_sub, mul_one]
  have e3 : 2 ^ (F - 2) * rep F N = 2 ^ (b + 1) * (2 ^ (F - 3 - b) * rep F N) := by
    rw [← mul_assoc, ← pow_add]
    congr 2
    omega
  rw [e1, and_shift, e3] at ht
  rw [Nat.eq_of_mul_eq_mul_left (by positivity) ht] at p4
  have p6 := const_pack F0 N (2 ^ (F - 3 - b))
  refine ⟨z, (p3.sub (const_pack F0 N (2 ^ (F - 2))) fun D hD => ?_).congr fun D _ => by push_cast; ring, fun D hD => ?_⟩
  all_goals
    have h1 := (p4.digit (fun D hD => Int.ediv_nonneg (zb D hD).1 (by positivity)) (fun D hD => (Int.ediv_le_self _ (zb D hD).1).trans_lt (zb D hD).2) hD).symm.trans
      (p6.digit (fun _ _ => by positivity) (fun _ _ => by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (by omega)) hD)
    have h2 := Int.ediv_mul_le (z D + 2 ^ b + 2 ^ (F - 2)) (b := 2 ^ (b + 1)) (by positivity)
    have h3 := Int.lt_ediv_add_one_mul_self (z D + 2 ^ b + 2 ^ (F - 2)) (b := 2 ^ (b + 1)) (by positivity)
    have h4 : (2 : ℤ) ^ (F - 3 - b) * 2 ^ (b + 1) = 2 ^ (F - 2) := by rw [← pow_add]; congr 1; omega
    have h5 : (2 : ℤ) ^ (b + 1) = 2 * 2 ^ b := pow_succ' _ _
    beta_reduce at h1
    rw [h1] at h2 h3
    push_cast at h2 h3 ⊢
  · linarith
  · obtain ⟨a1, a2⟩ := zf D
    refine ⟨by linarith, by linarith, ?_⟩
    have : |2 ^ m * z D - X D| ≤ 2 ^ (m - 1) := abs_le.2 ⟨by linarith, by linarith⟩
    linarith

end LPack

/-- **The cut** of one recipe, or of three together. -/
theorem cutStmt : CutStmt := by
  intro P kw l Dc c up x X hG hR hc hx hX hn
  have hb : c * bR P l Dc ≤ 2 ^ (P.F - 3) := by
    have a := Nat.mul_le_mul_left (2 ^ P.sx) hR.Dc_le
    have a1 := hR.kR_lo
    have a2 := hR.kR_hi
    have e : bR P l Dc = l.kR + 56 * 2 ^ P.sx * Dc := rfl
    have pF : 2 ^ P.F = 8 * 2 ^ (P.F - 3) := by
      rw [show 8 = 2 ^ 3 by norm_num, ← pow_add]
      congr 1
      have := hR.bw
      omega
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> linarith
  have h := cut (q := cutQ (conN (conW P kw) P l Dc) l up x) hR.m1_lo (by have := hR.m1_hi; have := hR.sx; omega) hR.bw (Dvd.dvd.mul_left hR.dvd c) hb hx hX
    (by
      rw [← conW_d2 P kw]
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [one_mul]
        rfl
      · rfl)
    (by
      rw [← conW_d2 P kw]
      exact Nat.eq_of_beq_eq_true hn)
  rw [← conW_d2 P kw] at h
  exact h

end E99Hoop.Slim.S02.Lev
