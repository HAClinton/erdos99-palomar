module

public import E99Hoop.Slim.W4.PosGS
public import E99Hoop.Slim.W4.SwapG
public import E99Hoop.Slim.S03.PackW

@[expose] public section

/-!
# The faster table function is right

* the lane `w n + 16 a + b` of S02's packs holds, after the four swaps, the digit of the lane `b n + 16 a + w` (`srcA`), for every `n = 16 m`;
* `fold_pack`, `convG_pack`, `split2`: the pack in front of the test;
* **`posGL_sound`**: the test on S02's packs, with the conclusion of `S02.Lev.PosStmt`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

namespace E99Hoop.Slim.W4

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 (lenL slot0 part kwOf wd waveAt2)
open E99Hoop.Slim.S02.Lev

/- ### 1. The lane numbers -/

/-- One swap on the numbers `w` and `b`, both below 16. -/
def swp (p w b : ℕ) : ℕ × ℕ :=
  if (!(Nat.ble p (w % (2 * p))) && Nat.ble p (b % (2 * p))) = true then (w + p, b - p)
  else if (Nat.ble p (w % (2 * p)) && !(Nat.ble p (b % (2 * p)))) = true then (w - p, b + p) else (w, b)

theorem swp_fin : ∀ p ∈ [1, 2, 4, 8], ∀ w < 16, ∀ b < 16, ((swp p w b).1 < 16 ∧ (swp p w b).2 < 16) ∧
    ((!(Nat.ble p (w % (2 * p))) && Nat.ble p (b % (2 * p))) = true → w + p < 16 ∧ p ≤ b ∧ (Nat.ble p ((w + p) % (2 * p)) && !(Nat.ble p ((b - p) % (2 * p)))) = true) ∧
    ((Nat.ble p (w % (2 * p)) && !(Nat.ble p (b % (2 * p)))) = true → p ≤ w ∧ b + p < 16 ∧ (!(Nat.ble p ((w - p) % (2 * p))) && Nat.ble p ((b + p) % (2 * p))) = true) := by
  decide +kernel
theorem swp_all : ∀ w < 16, ∀ b < 16, swp 1 (swp 2 (swp 4 (swp 8 w b).1 (swp 8 w b).2).1 (swp 4 (swp 8 w b).1 (swp 8 w b).2).2).1
    (swp 2 (swp 4 (swp 8 w b).1 (swp 8 w b).2).1 (swp 4 (swp 8 w b).1 (swp 8 w b).2).2).2 = (b, w) := by decide +kernel

theorem wB_eq {n p w r : ℕ} (hn : 0 < n) (hr : r < n) : wB n p (w * n + r) = Nat.ble p (w % (2 * p)) := by
  have e : (w * n + r) % (2 * (n * p)) = r + n * (w % (2 * p)) := by
    rw [show 2 * (n * p) = n * (2 * p) by ring, Nat.mod_mul, show w * n + r = r + n * w by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.add_mul_div_left _ _ hn,
      Nat.div_eq_of_lt hr, zero_add]
  unfold wB
  rw [e]
  generalize w % (2 * p) = v
  rcases Nat.lt_or_ge v p with h | h
  · have h1 : n * (v + 1) ≤ n * p := Nat.mul_le_mul_left n h
    have h2 : n * (v + 1) = n * v + n := by ring
    have h3 : ¬ n * p ≤ r + n * v := by omega
    have h4 : ¬ p ≤ v := by omega
    rw [Bool.eq_false_iff.2 fun h' => h3 (Nat.le_of_ble_eq_true h'), Bool.eq_false_iff.2 fun h' => h4 (Nat.le_of_ble_eq_true h')]
  · have h1 : n * p ≤ n * v := Nat.mul_le_mul_left n h
    rw [Nat.ble_eq_true_of_le (by omega : n * p ≤ r + n * v), Nat.ble_eq_true_of_le h]

variable {m : ℕ}

theorem bB_eq {p w a b : ℕ} (hp : p = 1 ∨ p = 2 ∨ p = 4 ∨ p = 8) : bB p (w * (16 * m) + 16 * a + b) = Nat.ble p (b % (2 * p)) := by
  have e : w * (16 * m) + 16 * a + b = 16 * (w * m + a) + b := by ring
  unfold bB
  rw [e]
  generalize w * m + a = K
  have h : (16 * K + b) % (2 * p) = b % (2 * p) := by rcases hp with rfl | rfl | rfl | rfl <;> omega
  rw [h]

theorem up_eq {p w a b : ℕ} (hp : p = 1 ∨ p = 2 ∨ p = 4 ∨ p = 8) (ha : a < m) (hb : b < 16) :
    upB (16 * m) p (w * (16 * m) + 16 * a + b) = (!(Nat.ble p (w % (2 * p))) && Nat.ble p (b % (2 * p))) := by
  unfold upB
  rw [bB_eq hp, show w * (16 * m) + 16 * a + b = w * (16 * m) + (16 * a + b) by ring, wB_eq (by omega) (by omega)]
theorem dn_eq {p w a b : ℕ} (hp : p = 1 ∨ p = 2 ∨ p = 4 ∨ p = 8) (ha : a < m) (hb : b < 16) :
    dnB (16 * m) p (w * (16 * m) + 16 * a + b) = (Nat.ble p (w % (2 * p)) && !(Nat.ble p (b % (2 * p)))) := by
  unfold dnB
  rw [bB_eq hp, show w * (16 * m) + 16 * a + b = w * (16 * m) + (16 * a + b) by ring, wB_eq (by omega) (by omega)]

theorem up_arith (hm : 0 < m) {p w a b : ℕ} (h : p ≤ b) : w * (16 * m) + 16 * a + b + p * (16 * m - 1) = (w + p) * (16 * m) + 16 * a + (b - p) := by
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 : p * (16 * m - 1) = p * (16 * m) - p := by rw [Nat.mul_sub, mul_one]
  have h2 : p ≤ p * (16 * m) := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : (w + p) * (16 * m) = w * (16 * m) + p * (16 * m) := by ring
  rw [h1, h3]
  omega
theorem dn_arith (hm : 0 < m) {p w a b : ℕ} (h : p ≤ w) :
    p * (16 * m - 1) ≤ w * (16 * m) + 16 * a + b ∧ w * (16 * m) + 16 * a + b - p * (16 * m - 1) = (w - p) * (16 * m) + 16 * a + (b + p) := by
  obtain ⟨w', rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 : p * (16 * m - 1) = p * (16 * m) - p := by rw [Nat.mul_sub, mul_one]
  have h2 : p ≤ p * (16 * m) := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : (p + w') * (16 * m) = p * (16 * m) + w' * (16 * m) := by ring
  rw [h1, h3, Nat.add_sub_cancel_left]
  constructor <;> omega

/-- Every lane in this form. -/
theorem lane_form {D : ℕ} (hD : D < 16 * (16 * m)) : ∃ w a b : ℕ, D = w * (16 * m) + 16 * a + b ∧ w < 16 ∧ a < m ∧ b < 16 := by
  have h1 := Nat.div_add_mod D (16 * m)
  have h2 : D % (16 * m) < 16 * m := Nat.mod_lt _ (by omega)
  have h3 : D / (16 * m) < 16 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hD)
  generalize D / (16 * m) = w at *
  generalize D % (16 * m) = r at *
  refine ⟨w, r / 16, r % 16, ?_, h3, by omega, by omega⟩
  rw [mul_comm w (16 * m)]
  omega

theorem swOK_of (hm : 0 < m) {p : ℕ} (hp : p = 1 ∨ p = 2 ∨ p = 4 ∨ p = 8) : SwOK (16 * m) p := by
  have hp' : p ∈ [1, 2, 4, 8] := by rcases hp with rfl | rfl | rfl | rfl <;> decide
  constructor
  · intro D hD hu
    obtain ⟨w, a, b, rfl, hw, ha, hb⟩ := lane_form hD
    rw [up_eq hp ha hb] at hu
    obtain ⟨h1, h2, h3⟩ := (swp_fin p hp' w hw b hb).2.1 hu
    rw [up_arith hm h2, dn_eq hp ha (by omega : b - p < 16)]
    have h4 : (w + p) * (16 * m) ≤ 15 * (16 * m) := Nat.mul_le_mul_right _ (by omega)
    exact ⟨by omega, h3⟩
  · intro D hD hu
    obtain ⟨w, a, b, rfl, hw, ha, hb⟩ := lane_form hD
    rw [dn_eq hp ha hb] at hu
    obtain ⟨h1, h2, h3⟩ := (swp_fin p hp' w hw b hb).2.2 hu
    have h4 := dn_arith hm (a := a) (b := b) h1
    rw [h4.2, up_eq hp ha h2]
    exact ⟨h4.1, h3⟩

theorem srcB_eq (hm : 0 < m) {p w a b : ℕ} (hp : p = 1 ∨ p = 2 ∨ p = 4 ∨ p = 8) (hw : w < 16) (ha : a < m) (hb : b < 16) :
    srcB (16 * m) p (w * (16 * m) + 16 * a + b) = (swp p w b).1 * (16 * m) + 16 * a + (swp p w b).2 := by
  have hp' : p ∈ [1, 2, 4, 8] := by rcases hp with rfl | rfl | rfl | rfl <;> decide
  have F := (swp_fin p hp' w hw b hb).2
  unfold srcB swp
  rw [up_eq hp ha hb, dn_eq hp ha hb]
  split_ifs with h1 h2
  · exact up_arith hm (F.1 h1).2.1
  · exact (dn_arith hm (F.2 h2).1).2
  · rfl

/-- **The four swaps:** `w` and `b` have changed places. -/
theorem srcA (hm : 0 < m) {w a b : ℕ} (hw : w < 16) (ha : a < m) (hb : b < 16) :
    srcB (16 * m) 1 (srcB (16 * m) 2 (srcB (16 * m) 4 (srcB (16 * m) 8 (w * (16 * m) + 16 * a + b)))) = b * (16 * m) + 16 * a + w := by
  have b8 := (swp_fin 8 (by decide) w hw b hb).1
  have b4 := (swp_fin 4 (by decide) _ b8.1 _ b8.2).1
  have b2 := (swp_fin 2 (by decide) _ b4.1 _ b4.2).1
  rw [srcB_eq hm (by norm_num) hw ha hb, srcB_eq hm (by norm_num) b8.1 ha b8.2, srcB_eq hm (by norm_num) b4.1 ha b4.2, srcB_eq hm (by norm_num) b2.1 ha b2.2]
  simp only [swp_all w hw b hb]

/- ### 2. The pack in front of the test -/

/-- The digits after the folding: the real part below, the imaginary part 32 bits above it. -/
def g0F (N : ℕ) (f : ℕ → ℤ) (D : ℕ) : ℤ := if D < N then f D + 2 ^ 32 * f (N + D) else 0

theorem fold_pack {n Z : ℕ} {f : ℕ → ℤ} (h : IsPack 64 (15 * n + 15 * n) Z f) (h0 : ∀ D < 15 * n + 15 * n, 0 ≤ f D) (h1 : ∀ D < 15 * n + 15 * n, f D < 2 ^ 64) :
    IsPack 64 (16 * n) (foldG n Z) (g0F (15 * n) f) := by
  have e : foldG n Z = (Z &&& (2 ^ (64 * (15 * n)) - 1)) + 2 ^ 32 * (Z >>> (64 * (15 * n))) := by
    show (Z &&& ((1 <<< (960 * n)) - 1)) + ((Z >>> (960 * n)) <<< 32) = _
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, show 64 * (15 * n) = 960 * n by ring, mul_comm (2 ^ 32)]
  rw [e]
  have a := h.take h0 h1 (Nat.le_add_right _ _)
  have b := h.drop h0 h1 (15 * n)
  rw [Nat.add_sub_cancel_left] at b
  refine ((a.add (b.smul (2 ^ 32))).pad (by omega : 15 * n ≤ 16 * n)).congr fun D _ => ?_
  simp only [g0F, Nat.cast_pow, Nat.cast_ofNat]

theorem g0F_bd {N : ℕ} {f : ℕ → ℤ} (h0 : ∀ D < N + N, 0 ≤ f D) (h1 : ∀ D < N + N, f D < 2 ^ 23) (D : ℕ) : 0 ≤ g0F N f D ∧ g0F N f D < 2 ^ 64 := by
  unfold g0F
  split_ifs with h
  · have a0 := h0 D (by omega); have a1 := h1 D (by omega); have b0 := h0 (N + D) (by omega); have b1 := h1 (N + D) (by omega)
    norm_num at *
    constructor <;> linarith
  · norm_num

theorem convG_pack (hm : 0 < m) {Z : ℕ} {f : ℕ → ℤ} (h : IsPack 64 (15 * (16 * m) + 15 * (16 * m)) Z f) (h0 : ∀ D < 15 * (16 * m) + 15 * (16 * m), 0 ≤ f D)
    (h1 : ∀ D < 15 * (16 * m) + 15 * (16 * m), f D < 2 ^ 23) :
    IsPack 64 (16 * (16 * m)) (convG (16 * m) Z) fun D => g0F (15 * (16 * m)) f (srcB (16 * m) 1 (srcB (16 * m) 2 (srcB (16 * m) 4 (srcB (16 * m) 8 D)))) := by
  have hb := g0F_bd h0 h1
  have hn : 0 < 16 * m := by omega
  have a := fold_pack h h0 fun D hD => (h1 D hD).trans (by norm_num)
  have a1 := swap1_pack (n := 16 * m) (p := 1) (c := 8) (c' := 8 * (16 * m)) (by norm_num) hn (by ring) (by ring) (swOK_of hm (by norm_num)) a (fun D _ => (hb D).1) (fun D _ => (hb D).2)
  have a2 := swap1_pack (n := 16 * m) (p := 2) (c := 4) (c' := 4 * (16 * m)) (by norm_num) hn (by ring) (by ring) (swOK_of hm (by norm_num)) a1 (fun D _ => (hb _).1) (fun D _ => (hb _).2)
  have a4 := swap1_pack (n := 16 * m) (p := 4) (c := 2) (c' := 2 * (16 * m)) (by norm_num) hn (by ring) (by ring) (swOK_of hm (by norm_num)) a2 (fun D _ => (hb _).1) (fun D _ => (hb _).2)
  exact swap1_pack (n := 16 * m) (p := 8) (c := 1) (c' := 16 * m) (by norm_num) hn (by ring) (by ring) (swOK_of hm (by norm_num)) a4 (fun D _ => (hb _).1) (fun D _ => (hb _).2)

/-- Lanes of 64 bits with two digits each are lanes of 32 bits. -/
theorem split2 {N x : ℕ} {lo hi : ℕ → ℤ} (h : IsPack 64 N x fun D => lo D + 2 ^ 32 * hi D) : IsPack 32 (2 * N) x fun i => if i % 2 = 0 then lo (i / 2) else hi (i / 2) := by
  unfold IsPack at h ⊢
  rw [h]
  clear h
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    beta_reduce
    rw [if_pos (by omega : 2 * N % 2 = 0), if_neg (by omega : ¬ (2 * N + 1) % 2 = 0), show 2 * N / 2 = N by omega, show (2 * N + 1) / 2 = N by omega,
      show 64 * N = 32 * (2 * N) by ring, show 32 * (2 * N + 1) = 32 * (2 * N) + 32 by ring, pow_add]
    ring

/- ### 3. The theorem -/

set_option maxHeartbeats 1000000 in
/-- **The faster table function is right:** the conclusion of `S02.Lev.PosStmt` for `posGL` on the same pack. -/
theorem posGL_sound (P : Par) (groups : List (List PairCert.Wave)) (l : LP) (Z a θ : ℕ) (z : ℕ → ℕ → ℕ → ℤ × ℤ) (hF : P.F = 64) (h16 : 16 ∣ P.n) (h0 : 0 < P.n)
    (hl : l.H = 12 ∧ l.tt = 32312 ∧ l.bw = 22) (hg : rowsN groups = true) (hk : kwOf groups = 15) (hZ : ZHolds P l groups Z z) (h : posGL P.n groups Z a θ = true) :
    ∀ x y j : ℕ, x < 2 * l.H → y < 2 * l.H → j < P.n → Vz l groups z x y j + l.tt * a ≤ θ := by
  obtain ⟨m, hm⟩ := h16
  obtain ⟨hH, htt, hbw⟩ := hl
  have e24 : 2 * l.H = 24 := by rw [hH]
  obtain ⟨hP, hb⟩ := hZ
  rw [hF, hk, hm, hbw] at hP
  rw [hbw, hm] at hb
  rw [hm] at h h0
  intro x y j hx hy hj
  unfold Vz
  rw [e24] at hx hy ⊢
  rw [htt]
  rw [hm] at hj
  have hm0 : 0 < m := by omega
  clear hm hF hH htt hbw e24 l P
  have hn : 0 < 16 * m := h0
  -- the slots of the waves
  obtain ⟨g0, g1, g2, g3, hgs, -, -⟩ := rowsN_iff hg
  have h5 : groups.length = 5 := by rw [hgs]; rfl
  obtain ⟨sl1, sl2, -⟩ := S03.slotStmt groups
  rw [hk] at sl1 sl2
  -- the digits of the pack
  set f : ℕ → ℤ := wd groups (16 * m) fun im p i j => part im (z p i j) + 2 ^ 22 with hf
  have hP' : IsPack 64 (15 * (16 * m) + 15 * (16 * m)) Z f := by
    rw [show 15 * (16 * m) + 15 * (16 * m) = 2 * 15 * (16 * m) by ring]; exact hP
  have hfD : ∀ D, f D = part (decide (15 ≤ D / (16 * m))) (z (waveAt2 groups (D / (16 * m) % 15)).1 (waveAt2 groups (D / (16 * m) % 15)).2 (D % (16 * m))) + 2 ^ 22 := fun D => by
    rw [hf]; unfold wd; rw [hk]
  have hfb : ∀ D, 0 ≤ f D ∧ f D < 2 ^ 23 := fun D => by
    obtain ⟨c1, c2, -⟩ := sl2 (D / (16 * m) % 15) (Nat.mod_lt _ (by norm_num))
    have h1 := hb _ (h5 ▸ c1) _ c2 (D % (16 * m)) (Nat.mod_lt _ hn) (decide (15 ≤ D / (16 * m)))
    rw [hfD]
    constructor <;> linarith [h1.1, h1.2]
  have hfv : ∀ p < 5, ∀ i < waveNum groups p, ∀ t < 16 * m, f ((slot0 groups p + i) * (16 * m) + t) = (z p i t).1 + 2 ^ 22 ∧
      f (15 * (16 * m) + ((slot0 groups p + i) * (16 * m) + t)) = (z p i t).2 + 2 ^ 22 := fun p hp i hi t ht => by
    obtain ⟨c1, c2⟩ := sl1 p (by omega) i hi
    have d1 : ∀ s, (s * (16 * m) + t) / (16 * m) = s := fun s => by rw [mul_comm s, Nat.mul_add_div hn, Nat.div_eq_of_lt ht, add_zero]
    have d2 : ∀ s, (s * (16 * m) + t) % (16 * m) = t := fun s => by rw [mul_comm s, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    have e1 : (slot0 groups p + i) % 15 = slot0 groups p + i := Nat.mod_eq_of_lt c1
    have e2 : (15 + (slot0 groups p + i)) % 15 = slot0 groups p + i := by rw [Nat.add_mod_left]; exact e1
    constructor
    · rw [hfD, d1, d2, e1, c2, decide_eq_false (by omega)]; rfl
    · rw [show 15 * (16 * m) + ((slot0 groups p + i) * (16 * m) + t) = (15 + (slot0 groups p + i)) * (16 * m) + t by ring, hfD, d1, d2, e2, c2, decide_eq_true (by omega)]; rfl
  -- the pack in front of the test
  have hc := convG_pack hm0 hP' (fun D _ => (hfb D).1) (fun D _ => (hfb D).2)
  set S : ℕ → ℕ := fun D => srcB (16 * m) 1 (srcB (16 * m) 2 (srcB (16 * m) 4 (srcB (16 * m) 8 D))) with hS
  have hc2 := split2 (N := 16 * (16 * m)) (lo := fun D => if S D < 15 * (16 * m) then f (S D) else 0) (hi := fun D => if S D < 15 * (16 * m) then f (15 * (16 * m) + S D) else 0)
    (hc.congr fun D _ => by
      show g0F (15 * (16 * m)) f (S D) = _
      unfold g0F
      split_ifs
      · rfl
      · norm_num)
  rw [show 2 * (16 * (16 * m)) = 32 * (16 * m) by ring] at hc2
  set u : ℕ → ℤ := fun i => if i % 2 = 0 then (fun D => if S D < 15 * (16 * m) then f (S D) else 0) (i / 2) else (fun D => if S D < 15 * (16 * m) then f (15 * (16 * m) + S D) else 0) (i / 2) with hu
  have hub : ∀ i, 0 ≤ u i ∧ u i < 2 ^ 23 := fun i => by
    simp only [hu]
    split_ifs
    · exact hfb _
    · norm_num
    · exact hfb _
    · norm_num
  -- the turns come in another order
  set π : ℕ → ℕ := fun j => 16 * (j % m) + j / m with hπ
  have hz : ∀ p < 5, ∀ i < waveNum groups p, ∀ j < 16 * m, u (32 * j + 2 * (slot0 groups p + i)) - 2 ^ 22 = (z p i (π j)).1 ∧ u (32 * j + (2 * (slot0 groups p + i) + 1)) - 2 ^ 22 = (z p i (π j)).2 := by
    intro p hp i hi j hj
    obtain ⟨c1, -⟩ := sl1 p (by omega) i hi
    have q1 : j / m < 16 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)
    have q2 : j % m < m := Nat.mod_lt _ hm0
    have hπj : π j < 16 * m := by simp only [hπ]; omega
    have q3 : 16 * j + (slot0 groups p + i) = j / m * (16 * m) + 16 * (j % m) + (slot0 groups p + i) := by
      have := Nat.div_add_mod j m
      calc 16 * j + (slot0 groups p + i) = 16 * (m * (j / m) + j % m) + (slot0 groups p + i) := by rw [this]
        _ = _ := by ring
    have hSj : S (16 * j + (slot0 groups p + i)) = (slot0 groups p + i) * (16 * m) + π j := by
      simp only [hS]
      rw [q3, srcA hm0 q1 q2 (by omega)]
      simp only [hπ]; ring
    have hlt : (slot0 groups p + i) * (16 * m) + π j < 15 * (16 * m) := by
      have : (slot0 groups p + i) * (16 * m) ≤ 14 * (16 * m) := Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨v1, v2⟩ := hfv p hp i hi (π j) hπj
    constructor
    · simp only [hu]
      rw [if_pos (by omega : (32 * j + 2 * (slot0 groups p + i)) % 2 = 0), show (32 * j + 2 * (slot0 groups p + i)) / 2 = 16 * j + (slot0 groups p + i) by omega, hSj, if_pos hlt, v1]
      ring
    · simp only [hu]
      rw [if_neg (by omega : ¬ (32 * j + (2 * (slot0 groups p + i) + 1)) % 2 = 0),
        show (32 * j + (2 * (slot0 groups p + i) + 1)) / 2 = 16 * j + (slot0 groups p + i) by omega, hSj, if_pos hlt, v2]
      ring
  have fin := posG_sound (d := fun k j => u (32 * j + k) - 2 ^ 22) (z := fun p i j => z p i (π j)) hn hg hc2 (fun i _ => (hub i).1) (fun i _ => (hub i).2) (fun k _ j _ => by ring) hz h
    x y (m * (j % 16) + j / 16) hx hy (by
      have h1 : j % 16 ≤ 15 := by omega
      have h2 : m * (j % 16) ≤ m * 15 := Nat.mul_le_mul_left _ h1
      omega)
  have hj' : π (m * (j % 16) + j / 16) = j := by
    have h1 : j / 16 < m := by omega
    simp only [hπ]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mul_add_div hm0, Nat.div_eq_of_lt h1]
    omega
  have e : Vint groups (ctN 32312 24) (snN 32312 24) (fun p i j => z p i (π j)) 1 x y (m * (j % 16) + j / 16) = Vint groups (ctN 32312 24) (snN 32312 24) z 1 x y (π (m * (j % 16) + j / 16)) := rfl
  rw [e, hj'] at fin
  exact fin

end E99Hoop.Slim.W4
