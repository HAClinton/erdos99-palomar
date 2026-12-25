module

public import E99Hoop.Slim.W3.Stmt

@[expose] public section

/-!
# The interpolation at `0, l, 1`

* `exists_zero3`: four zeros of a function give a zero of its third derivative between them (Rolle three times);
* **`interp3 : Interp3Stmt`**.
-/

open Real E99Hoop.Sound

set_option autoImplicit false

namespace E99Hoop.Slim.W3

/-- Rolle, for a function with a derivative everywhere. -/
theorem rolle0 {f f' : ℝ → ℝ} (h : ∀ x : ℝ, HasDerivAt f (f' x) x) {a b : ℝ} (hab : a < b) (ha : f a = 0) (hb : f b = 0) :
    ∃ x : ℝ, a < x ∧ x < b ∧ f' x = 0 := by
  obtain ⟨c, hc, h0⟩ := exists_hasDerivAt_eq_zero hab (fun x _ => (h x).continuousAt.continuousWithinAt) (ha.trans hb.symm) fun x _ => h x
  exact ⟨c, hc.1, hc.2, h0⟩

/-- Four zeros of a function give a zero of its third derivative between them. -/
theorem exists_zero3 {F F1 F2 F3 F4 : ℝ → ℝ} (h : TurnH.Chain4 F F1 F2 F3 F4) {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ha : F a = 0) (hb : F b = 0) (hc : F c = 0) (hd : F d = 0) : ∃ x : ℝ, a < x ∧ x < d ∧ F3 x = 0 := by
  obtain ⟨p1, l1, u1, z1⟩ := rolle0 h.d1 hab ha hb
  obtain ⟨p2, l2, u2, z2⟩ := rolle0 h.d1 hbc hb hc
  obtain ⟨p3, l3, u3, z3⟩ := rolle0 h.d1 hcd hc hd
  obtain ⟨q1, m1, v1, y1⟩ := rolle0 h.d2 (u1.trans l2) z1 z2
  obtain ⟨q2, m2, v2, y2⟩ := rolle0 h.d2 (u2.trans l3) z2 z3
  obtain ⟨x, n1, w1, hx⟩ := rolle0 h.d3 (v1.trans m2) y1 y2
  exact ⟨x, l1.trans (m1.trans n1), w1.trans (v2.trans u3), hx⟩

/-- **The interpolation** (`Interp3Stmt`). -/
theorem interp3 : Interp3Stmt := by
  intro F F1 F2 F3 F4 M l hF h0 hl hl1 hM s hls hs1
  have hne : 1 - l ≠ 0 := (sub_pos.2 hl1).ne'
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = F l / l := ⟨_, rfl⟩
  have hAl : F l = A * l := by rw [hA, div_mul_cancel₀ _ hl.ne']
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = F 1 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (A - l * D) / (1 - l) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (D - A) / (1 - l) := ⟨_, rfl⟩
  have e1 : u + v * l = A := by
    rw [hu, hv]
    field_simp
    ring
  have e2 : u + v = D := by
    rw [hu, hv]
    field_simp
    ring
  have hQ : s * (((1 - s) * A + (s - l) * D) / (1 - l)) = u * s + v * s ^ 2 := by
    rw [hu, hv]
    ring
  rw [← hA, ← hD, hQ]
  rcases hls.eq_or_lt with rfl | hls
  · rw [hAl, ← e1]
    exact le_of_eq (by ring)
  rcases hs1.eq_or_lt with rfl | hs1
  · rw [← hD, ← e2]
    exact le_of_eq (by ring)
  have hs : 0 < s := hl.trans hls
  have hw : 0 < s * (s - l) * (1 - s) := mul_pos (mul_pos hs (sub_pos.2 hls)) (sub_pos.2 hs1)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, F s - (u * s + v * s ^ 2) = c * (s * (s - l) * (1 - s)) :=
    ⟨(F s - (u * s + v * s ^ 2)) / (s * (s - l) * (1 - s)), (div_mul_cancel₀ _ hw.ne').symm⟩
  have hW := hF.add (TurnH.chain4_poly 0 (-u + c * l) (-v - c * (1 + l)) c 0)
  obtain ⟨z, z0, z1, hz⟩ := exists_zero3 hW hl hls hs1 (by rw [h0]; ring) (by rw [hAl, ← e1]; ring) (by linear_combination hc)
    (by rw [← hD, ← e2]; ring)
  have h3 : -M ≤ F3 z := (abs_le.1 (hM z z0.le z1.le)).1
  have h4 : c ≤ M / 6 := by linarith only [h3, hz]
  have h5 := mul_le_mul_of_nonneg_right h4 hw.le
  linarith only [hc, h5]

end E99Hoop.Slim.W3
