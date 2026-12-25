module

public import E99Hoop.Slim.W4.PosHS
public import E99Hoop.Slim.W4.ConvG

@[expose] public section

/-!
# The finer test on S02's packs

* `conv_data`: what the change of order makes of S02's packs, for any test on a pack with the turn slow;
* **`posGD_sound`**: the statement of `posGL_sound` for `posGD` (rows cut by `2^17`, constants without long divisions).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

namespace E99Hoop.Slim.W4.H

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 (lenL slot0 part kwOf wd waveAt2)
open E99Hoop.Slim.S02.Lev

set_option maxHeartbeats 1000000 in
/-- The pack in front of the test: digits side by side for every turn, the turns in another order. -/
theorem conv_data {P : Par} {groups : List (List PairCert.Wave)} {l : LP} {Z : ℕ} {z : ℕ → ℕ → ℕ → ℤ × ℤ} (hF : P.F = 64) (h16 : 16 ∣ P.n) (h0 : 0 < P.n)
    (hbw : l.bw = 22) (h5 : groups.length = 5) (hk : kwOf groups = 15) (hZ : ZHolds P l groups Z z) :
    ∃ (u : ℕ → ℤ) (z' : ℕ → ℕ → ℕ → ℤ × ℤ), IsPack 32 (32 * P.n) (convG P.n Z) u ∧ (∀ i, 0 ≤ u i ∧ u i < 2 ^ 23) ∧
      (∀ p < 5, ∀ i < waveNum groups p, ∀ j < P.n, u (32 * j + 2 * (slot0 groups p + i)) - 2 ^ 22 = (z' p i j).1 ∧ u (32 * j + (2 * (slot0 groups p + i) + 1)) - 2 ^ 22 = (z' p i j).2) ∧
      ∀ j < P.n, ∃ j' < P.n, ∀ p i, z' p i j' = z p i j := by
  obtain ⟨m, hm⟩ := h16
  obtain ⟨hP, hb⟩ := hZ
  rw [hF, hk, hm, hbw] at hP
  rw [hbw, hm] at hb
  rw [hm] at h0 ⊢
  have hm0 : 0 < m := by omega
  clear hm hF hbw l P
  have hn : 0 < 16 * m := h0
  obtain ⟨sl1, sl2, -⟩ := S03.slotStmt groups
  rw [hk] at sl1 sl2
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
  refine ⟨fun i => if i % 2 = 0 then (fun D => if S D < 15 * (16 * m) then f (S D) else 0) (i / 2) else (fun D => if S D < 15 * (16 * m) then f (15 * (16 * m) + S D) else 0) (i / 2),
    fun p i j => z p i (16 * (j % m) + j / m), hc2, fun i => ?_, ?_, fun j hj => ⟨m * (j % 16) + j / 16, ?_, fun p i => ?_⟩⟩
  · beta_reduce
    split_ifs
    · exact hfb _
    · norm_num
    · exact hfb _
    · norm_num
  · intro p hp i hi j hj
    obtain ⟨c1, -⟩ := sl1 p (by omega) i hi
    have q1 : j / m < 16 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)
    have q2 : j % m < m := Nat.mod_lt _ hm0
    have hπj : 16 * (j % m) + j / m < 16 * m := by omega
    have q3 : 16 * j + (slot0 groups p + i) = j / m * (16 * m) + 16 * (j % m) + (slot0 groups p + i) := by
      have := Nat.div_add_mod j m
      calc 16 * j + (slot0 groups p + i) = 16 * (m * (j / m) + j % m) + (slot0 groups p + i) := by rw [this]
        _ = _ := by ring
    have hSj : S (16 * j + (slot0 groups p + i)) = (slot0 groups p + i) * (16 * m) + (16 * (j % m) + j / m) := by
      simp only [hS]
      rw [q3, srcA hm0 q1 q2 (by omega)]
      ring
    have hlt : (slot0 groups p + i) * (16 * m) + (16 * (j % m) + j / m) < 15 * (16 * m) := by
      have : (slot0 groups p + i) * (16 * m) ≤ 14 * (16 * m) := Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨v1, v2⟩ := hfv p hp i hi _ hπj
    beta_reduce
    constructor
    · rw [if_pos (by omega : (32 * j + 2 * (slot0 groups p + i)) % 2 = 0), show (32 * j + 2 * (slot0 groups p + i)) / 2 = 16 * j + (slot0 groups p + i) by omega, hSj, if_pos hlt, v1]
      ring
    · rw [if_neg (by omega : ¬ (32 * j + (2 * (slot0 groups p + i) + 1)) % 2 = 0),
        show (32 * j + (2 * (slot0 groups p + i) + 1)) / 2 = 16 * j + (slot0 groups p + i) by omega, hSj, if_pos hlt, v2]
      ring
  · have h1 : j % 16 ≤ 15 := by omega
    have h2 : m * (j % 16) ≤ m * 15 := Nat.mul_le_mul_left _ h1
    omega
  · have h1 : j / 16 < m := by omega
    beta_reduce
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mul_add_div hm0, Nat.div_eq_of_lt h1, show 16 * (j / 16) + (j % 16 + 0) = j by omega]

/-- **The finer test on S02's packs is right:** the statement of `posGL_sound`, for `posGD`. -/
theorem posGD_sound (P : Par) (groups : List (List PairCert.Wave)) (l : LP) (Z a θ : ℕ) (z : ℕ → ℕ → ℕ → ℤ × ℤ) (hF : P.F = 64) (h16 : 16 ∣ P.n) (h0 : 0 < P.n)
    (hl : l.H = 12 ∧ l.tt = 32312 ∧ l.bw = 22) (hg : rowsN groups = true) (hk : kwOf groups = 15) (hZ : ZHolds P l groups Z z) (h : posGD P.n groups Z a θ = true) :
    ∀ x y j : ℕ, x < 2 * l.H → y < 2 * l.H → j < P.n → Vz l groups z x y j + l.tt * a ≤ θ := by
  obtain ⟨hH, htt, hbw⟩ := hl
  have e24 : 2 * l.H = 24 := by rw [hH]
  obtain ⟨g0, g1, g2, g3, hgs, -, -⟩ := rowsN_iff hg
  obtain ⟨u, z', hu, hub, hz, hon⟩ := conv_data hF h16 h0 hbw (by rw [hgs]; rfl) hk hZ
  intro x y j hx hy hj
  unfold Vz
  rw [e24] at hx hy ⊢
  rw [htt]
  obtain ⟨j', hj', e⟩ := hon j hj
  have h' : posD P.n groups (convG P.n Z) a θ = true := by rw [← convD_eq h0]; exact h
  have fin := posD_sound (d := fun k j => u (32 * j + k) - 2 ^ 22) (z := z') h0 hg hu (fun i _ => (hub i).1) (fun i _ => (hub i).2) (fun k _ j _ => by ring) hz h' x y j' hx hy hj'
  have e2 : Vint groups (ctN 32312 24) (snN 32312 24) z' 1 x y j' = Vint groups (ctN 32312 24) (snN 32312 24) z 1 x y j := by
    simp only [Vint, Yint, e]
  rw [e2] at fin
  exact fin

end E99Hoop.Slim.W4.H
