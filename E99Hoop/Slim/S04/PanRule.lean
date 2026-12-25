module

public import E99Hoop.Slim.S04.LevelStmt

@[expose] public section

/-!
# Three rules for panels

* `Pan_.exists_zero_in`: five zeros give a zero of the fourth derivative strictly between the outer two (`TurnH.Chain4.exists_zero` with the place kept);
* `Pan_.cubic_le`: on `[0, 3]` a function is at most the cubic through its values at `0, 1, 2, 3` plus `M/24`, when `|f''''| ≤ M` on `[0, 3]`;
* `rule_T2`, `rule_T3`: that cubic is a mean of the four rows of `rowsT2` on `[0, 2]`, of `rowsT3` on `[0, 3]` (Bernstein weights); `rule_raw`: one node.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound

set_option autoImplicit false

namespace E99Hoop.Slim.S04

noncomputable section

namespace Pan_

/-- Five zeros of a function give a zero of its fourth derivative strictly between the outer two. -/
theorem exists_zero_in {F F1 F2 F3 F4 : ℝ → ℝ} (h : TurnH.Chain4 F F1 F2 F3 F4) {a b c d f : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hdf : d < f) (ha : F a = 0) (hb : F b = 0) (hc : F c = 0) (hd : F d = 0) (hf : F f = 0) : ∃ x : ℝ, a < x ∧ x < f ∧ F4 x = 0 := by
  obtain ⟨p1, l1, u1, z1⟩ := TurnH.rolle h.d1 hab ha hb
  obtain ⟨p2, l2, u2, z2⟩ := TurnH.rolle h.d1 hbc hb hc
  obtain ⟨p3, l3, u3, z3⟩ := TurnH.rolle h.d1 hcd hc hd
  obtain ⟨p4, l4, u4, z4⟩ := TurnH.rolle h.d1 hdf hd hf
  obtain ⟨q1, m1, v1, y1⟩ := TurnH.rolle h.d2 (u1.trans l2) z1 z2
  obtain ⟨q2, m2, v2, y2⟩ := TurnH.rolle h.d2 (u2.trans l3) z2 z3
  obtain ⟨q3, m3, v3, y3⟩ := TurnH.rolle h.d2 (u3.trans l4) z3 z4
  obtain ⟨r1, n1, w1, x1⟩ := TurnH.rolle h.d3 (v1.trans m2) y1 y2
  obtain ⟨r2, n2, w2, x2⟩ := TurnH.rolle h.d3 (v2.trans m3) y2 y3
  obtain ⟨x, k1, k2, hx⟩ := TurnH.rolle h.d4 (w1.trans n2) x1 x2
  exact ⟨x, by linarith, by linarith, hx⟩

/-- The cubic with the values `a, b, c, d` at `0, 1, 2, 3`. -/
def cb (a b c d z : ℝ) : ℝ :=
  a + ((b - a) - (c - 2 * b + a) / 2 + (d - 3 * c + 3 * b - a) / 3) * z + ((c - 2 * b + a) / 2 - (d - 3 * c + 3 * b - a) / 2) * z ^ 2 +
    (d - 3 * c + 3 * b - a) / 6 * z ^ 3

/-- The product of the four distances to the nodes. -/
def wz (z : ℝ) : ℝ := z * (z - 1) * (z - 2) * (z - 3)

theorem wz_abs {z : ℝ} (h0 : 0 ≤ z) (h3 : z ≤ 3) : |wz z| ≤ 1 := by
  have e : wz z = (z ^ 2 - 3 * z + 1) ^ 2 - 1 := by
    rw [wz]
    ring
  have h1 : 0 ≤ z * (3 - z) := mul_nonneg h0 (by linarith)
  have h2 : z * (3 - z) ≤ 9 / 4 := by nlinarith [sq_nonneg (z - 3 / 2)]
  rw [e, abs_le]
  constructor
  · linarith [sq_nonneg (z ^ 2 - 3 * z + 1)]
  · nlinarith [mul_nonneg h1 (by linarith : 0 ≤ 9 / 4 - z * (3 - z))]

/-- The error of the cubic at a point where five zeros can be found. -/
theorem cubic_core {g G1 G2 G3 G4 : ℝ → ℝ} (h : TurnH.Chain4 g G1 G2 G3 G4) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ s : ℝ, 0 ≤ s → s ≤ 3 → |G4 s| ≤ M) {z : ℝ}
    (h0 : 0 ≤ z) (h3 : z ≤ 3) (hz : wz z ≠ 0)
    (hx : ∀ H H1 H2 H3 H4 : ℝ → ℝ, TurnH.Chain4 H H1 H2 H3 H4 → H 0 = 0 → H 1 = 0 → H 2 = 0 → H 3 = 0 → H z = 0 → ∃ x : ℝ, 0 < x ∧ x < 3 ∧ H4 x = 0) :
    g z ≤ cb (g 0) (g 1) (g 2) (g 3) z + 1 / 24 * M := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, g z - cb (g 0) (g 1) (g 2) (g 3) z = K * wz z :=
    ⟨(g z - cb (g 0) (g 1) (g 2) (g 3) z) / wz z, (div_mul_cancel₀ _ hz).symm⟩
  have hw := wz_abs h0 h3
  generalize ha : g 0 = a at *
  generalize hb : g 1 = b at *
  generalize hc : g 2 = c at *
  generalize hd : g 3 = d at *
  have hch := h.add (TurnH.chain4_poly (-a) (-((b - a) - (c - 2 * b + a) / 2 + (d - 3 * c + 3 * b - a) / 3) + 6 * K)
    (-((c - 2 * b + a) / 2 - (d - 3 * c + 3 * b - a) / 2) - 11 * K) (-((d - 3 * c + 3 * b - a) / 6) + 6 * K) (-K))
  obtain ⟨x, x0, x3, hx4⟩ := hx _ _ _ _ _ hch (by rw [ha]; ring) (by rw [hb]; ring) (by rw [hc]; ring) (by rw [hd]; ring)
    (by rw [cb, wz] at hK; linear_combination hK)
  have hx5 : G4 x + 24 * -K = 0 := hx4
  have h4 := abs_le.1 (hM x x0.le x3.le)
  have hKa : |K| ≤ M / 24 := abs_le.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩
  have h5 : K * wz z ≤ M / 24 * 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hKa hw (abs_nonneg _) (by linarith)
  linarith

/-- **The cubic through four nodes** bounds the function between the outer nodes, up to `M/24`; the fourth derivative is needed there only. -/
theorem cubic_le {g G1 G2 G3 G4 : ℝ → ℝ} (h : TurnH.Chain4 g G1 G2 G3 G4) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ s : ℝ, 0 ≤ s → s ≤ 3 → |G4 s| ≤ M) {z : ℝ}
    (h0 : 0 ≤ z) (h3 : z ≤ 3) : g z ≤ cb (g 0) (g 1) (g 2) (g 3) z + 1 / 24 * M := by
  have hw : ∀ {y : ℝ}, y ≠ 0 → y ≠ 1 → y ≠ 2 → y ≠ 3 → wz y ≠ 0 := fun k0 k1 k2 k3 =>
    mul_ne_zero (mul_ne_zero (mul_ne_zero k0 (sub_ne_zero.2 k1)) (sub_ne_zero.2 k2)) (sub_ne_zero.2 k3)
  rcases eq_or_ne z 0 with rfl | k0
  · rw [cb]
    linarith
  rcases eq_or_ne z 1 with rfl | k1
  · rw [cb]
    linarith
  rcases eq_or_ne z 2 with rfl | k2
  · rw [cb]
    linarith
  rcases eq_or_ne z 3 with rfl | k3
  · rw [cb]
    linarith
  have p0 : 0 < z := lt_of_le_of_ne h0 k0.symm
  have p3 : z < 3 := lt_of_le_of_ne h3 k3
  refine cubic_core h hM0 hM h0 h3 (hw k0 k1 k2 k3) fun H H1 H2 H3 H4 hH z0 z1 z2 z3 zz => ?_
  rcases lt_or_gt_of_ne k1 with p1 | p1
  · exact exists_zero_in hH p0 p1 (by norm_num) (by norm_num) z0 zz z1 z2 z3
  rcases lt_or_gt_of_ne k2 with p2 | p2
  · exact exists_zero_in hH (by norm_num) p1 p2 (by norm_num) z0 z1 zz z2 z3
  · exact exists_zero_in hH (by norm_num) (by norm_num) p2 p3 z0 z1 z2 zz z3

end Pan_

/-- **The cubic on `[0, 2]`.** -/
theorem rule_T2 : Rule rowsT2 0 2 (1 / 24) (31 / 9) 0 3 := by
  refine ⟨?_, ?_, by norm_num, ?_, ?_⟩
  · intro r hr
    simp only [rowsT2, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [Row.raw]
  · intro r hr
    simp only [rowsT2, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [Row.raw]
  · intro r hr
    simp only [rowsT2, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> norm_num [Row.raw]
  · intro f F1 F2 F3 F4 M s hf hM0 hM hr z z0 z2
    rw [rowsT2, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_singleton] at hr
    obtain ⟨r0, r1, r2, r3⟩ := hr
    simp only [Row.app, Row.raw, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg,
      Nat.cast_one, Nat.cast_ofNat] at r0 r1 r2 r3
    have k := Pan_.cubic_le hf hM0 (fun y h0 h3 => hM y (by simpa using h0) (by simpa using h3)) z0 (by linarith : z ≤ 3)
    have b : Pan_.cb (f 0) (f 1) (f 2) (f 3) z ≤ s :=
      le_trans (le_of_eq (by rw [Pan_.cb]; ring)) (TurnH.bernstein_le (t := z / 2) r0 r1 r2 r3 (by linarith) (by linarith))
    linarith

/-- **The cubic on `[0, 3]`.** -/
theorem rule_T3 : Rule rowsT3 0 3 (1 / 24) (17 / 3) 0 3 := by
  refine ⟨?_, ?_, by norm_num, ?_, ?_⟩
  · intro r hr
    simp only [rowsT3, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [Row.raw]
  · intro r hr
    simp only [rowsT3, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [Row.raw]
  · intro r hr
    simp only [rowsT3, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> norm_num [Row.raw]
  · intro f F1 F2 F3 F4 M s hf hM0 hM hr z z0 z3
    rw [rowsT3, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_cons, List.forall_mem_singleton] at hr
    obtain ⟨r0, r1, r2, r3⟩ := hr
    simp only [Row.app, Row.raw, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg,
      Nat.cast_one, Nat.cast_ofNat] at r0 r1 r2 r3
    have k := Pan_.cubic_le hf hM0 (fun y h0 h3 => hM y (by simpa using h0) (by simpa using h3)) z0 z3
    have b : Pan_.cb (f 0) (f 1) (f 2) (f 3) z ≤ s :=
      le_trans (le_of_eq (by rw [Pan_.cb]; ring)) (TurnH.bernstein_le (t := z / 3) r0 r1 r2 r3 (by linarith) (by linarith))
    linarith

/-- **One node.** -/
theorem rule_raw (j : ℤ) : Rule [.raw j] (j : ℝ) (j : ℝ) 0 1 j j := by
  refine ⟨?_, ?_, ⟨le_refl _, le_refl _⟩, ?_, ?_⟩
  · intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    simp [Row.raw]
  · intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    simp [Row.raw]
  · intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    simp [Row.raw]
  · intro f F1 F2 F3 F4 M s hf hM0 hM hr z z0 z1
    have r0 := hr _ (List.mem_singleton_self _)
    simp only [Row.app, Row.raw, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, Nat.cast_one] at r0
    have e : z = (j : ℝ) := le_antisymm z1 z0
    rw [e]
    linarith

end

end E99Hoop.Slim.S04
