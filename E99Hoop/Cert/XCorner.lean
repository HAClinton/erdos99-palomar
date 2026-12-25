module

public import E99Hoop.Cert.Pack

@[expose] public section

/-!
# The corners of a shape are good (push PAIRCERT, helper B)

`interp` gives four nodes whose signed weights add up to `2^sw`; `cornerOf` puts four of them together: the positive and the negative weights have the same sum,
at most `21/8·2^sw` (a little more than `5/2`), every node is one of the table, and the corner is turned by less than `n` steps.
-/

set_option autoImplicit false

namespace E99Hoop.PairCert

/-- A node of the table: class below `mm`, shifted by whole digits. -/
def NodeOK (P : Par) (nd : Node) : Prop := nd.r < P.mm ∧ ∃ s < P.n, nd.s = P.F * s

/-- `CornerGood` with the sharper sum of the weights. -/
structure CornerFine (P : Par) (C : Corner) : Prop extends CornerGood P C where
  wt8 : 8 * (C.pos.map Node.w).sum ≤ 21 * 2 ^ P.sw

theorem Par.Good.nn_eq {P : Par} (h : P.Good) : P.nn = P.mm * P.n := (Nat.div_mul_cancel h.nodes).symm
theorem Par.Good.nn_pos {P : Par} (_ : P.Good) : 0 < P.nn := by unfold Par.nn; positivity
theorem Par.Good.mm_pos {P : Par} (h : P.Good) : 0 < P.mm := by
  have h1 : 0 < P.mm * P.n := h.nn_eq ▸ h.nn_pos
  exact Nat.pos_of_mul_pos_right h1
theorem Par.Good.st_eq {P : Par} (h : P.Good) : P.st * P.n = 12582912 := by
  have h1 : P.st * P.n = 12 * 2 ^ 20 := Nat.div_mul_cancel h.turns
  rw [h1]; norm_num

theorem nodeAt_ok {P : Par} (h : P.Good) (i w : ℕ) : NodeOK P (nodeAt P.con i w) ∧ (nodeAt P.con i w).w = w := by
  refine ⟨⟨Nat.mod_lt _ h.mm_pos, (i % P.nn) / P.mm, ?_, rfl⟩, rfl⟩
  apply Nat.div_lt_of_lt_mul
  rw [← h.nn_eq]
  exact Nat.mod_lt _ h.nn_pos

/-- The three weights, as numbers: `D = 2^tau`, `A S = D^3`. -/
theorem weights_arith (A S D t : ℕ) (hA : 0 < A) (hS : A * S = D ^ 3) (ht : t ≤ D) :
    (D + t) * t * (2 * D - t) / (2 * A) ≤ S + (t * (D - t) * (2 * D - t) / (6 * A) + 1) + ((D + t) * t * (D - t) / (6 * A) + 1) ∧
      8 * ((t * (D - t) * (2 * D - t) / (6 * A) + 1) + ((D + t) * t * (D - t) / (6 * A) + 1)) ≤ S + 16 := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, D = t + d := ⟨D - t, by omega⟩
  have e1 : t + d - t = d := by omega
  have e2 : 2 * (t + d) - t = t + 2 * d := by omega
  rw [e1, e2]
  set M0 : ℕ := t * d * (t + 2 * d) with hM0
  set M3 : ℕ := (t + d + t) * t * d with hM3
  set M2 : ℕ := (t + d + t) * t * (t + 2 * d) with hM2
  have a0 : 6 * A * (M0 / (6 * A)) ≤ M0 := Nat.mul_div_le _ _
  have a3 : 6 * A * (M3 / (6 * A)) ≤ M3 := Nat.mul_div_le _ _
  have a2 : 2 * A * (M2 / (2 * A)) ≤ M2 := Nat.mul_div_le _ _
  have b0 : M0 < 6 * A * (M0 / (6 * A) + 1) := Nat.lt_mul_div_succ _ (by omega)
  have b3 : M3 < 6 * A * (M3 / (6 * A) + 1) := Nat.lt_mul_div_succ _ (by omega)
  have k1 : 3 * M2 ≤ 6 * (A * S) + M0 + M3 := by
    rw [hS, hM0, hM3, hM2]
    have : 6 * (t + d) ^ 3 + t * d * (t + 2 * d) + (t + d + t) * t * d = 3 * ((t + d + t) * t * (t + 2 * d)) + 3 * (d * (t + d + t) * (t + 2 * d)) := by ring
    omega
  have k2 : 4 * (M0 + M3) ≤ 3 * (A * S) := by
    rw [hS, hM0, hM3]
    zify
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ t + d by positivity) (sq_nonneg ((t : ℤ) - d))]
  constructor
  · refine le_of_mul_le_mul_left (a := 6 * A) ?_ (by omega)
    calc 6 * A * (M2 / (2 * A)) = 3 * (2 * A * (M2 / (2 * A))) := by ring
      _ ≤ 3 * M2 := Nat.mul_le_mul_left 3 a2
      _ ≤ 6 * (A * S) + M0 + M3 := k1
      _ ≤ 6 * (A * S) + 6 * A * (M0 / (6 * A) + 1) + 6 * A * (M3 / (6 * A) + 1) := by omega
      _ = 6 * A * (S + (M0 / (6 * A) + 1) + (M3 / (6 * A) + 1)) := by ring
  · have : 8 * (M0 / (6 * A) + M3 / (6 * A)) ≤ S := by
      refine le_of_mul_le_mul_left (a := 6 * A) ?_ (by omega)
      calc 6 * A * (8 * (M0 / (6 * A) + M3 / (6 * A))) = 8 * (6 * A * (M0 / (6 * A)) + 6 * A * (M3 / (6 * A))) := by ring
        _ ≤ 8 * (M0 + M3) := by omega
        _ ≤ 6 * (A * S) := by omega
        _ = 6 * A * S := by ring
    omega

/-- What `interp` gives. -/
theorem interp_ok {P : Par} (h : P.Good) (β : ℕ) :
    (∀ nd ∈ (interp P.con β).1, NodeOK P nd) ∧ (∀ nd ∈ (interp P.con β).2, NodeOK P nd) ∧
      ((interp P.con β).1.map Node.w).sum = 2 ^ P.sw + ((interp P.con β).2.map Node.w).sum ∧ 8 * ((interp P.con β).2.map Node.w).sum ≤ 2 ^ P.sw + 16 := by
  have hD : β % 2 ^ P.tau ≤ 2 ^ P.tau := (Nat.mod_lt _ (by positivity)).le
  have hS : 2 ^ (3 * P.tau - P.sw) * 2 ^ P.sw = (2 ^ P.tau) ^ 3 := by
    rw [← pow_add, ← pow_mul]; congr 1; have := h.tau_sw; omega
  obtain ⟨w1, w2⟩ := weights_arith (2 ^ (3 * P.tau - P.sw)) (2 ^ P.sw) (2 ^ P.tau) (β % 2 ^ P.tau) (by positivity) hS hD
  set u2 : ℕ := (2 ^ P.tau + β % 2 ^ P.tau) * (β % 2 ^ P.tau) * (2 * 2 ^ P.tau - β % 2 ^ P.tau) / (2 * 2 ^ (3 * P.tau - P.sw)) with hu2
  set u0 : ℕ := β % 2 ^ P.tau * (2 ^ P.tau - β % 2 ^ P.tau) * (2 * 2 ^ P.tau - β % 2 ^ P.tau) / (6 * 2 ^ (3 * P.tau - P.sw)) + 1 with hu0
  set u3 : ℕ := (2 ^ P.tau + β % 2 ^ P.tau) * (β % 2 ^ P.tau) * (2 ^ P.tau - β % 2 ^ P.tau) / (6 * 2 ^ (3 * P.tau - P.sw)) + 1 with hu3
  have key : ∃ i0 i1 i2 i3 : ℕ, interp P.con β = ([nodeAt P.con i1 (2 ^ P.sw + u0 + u3 - u2), nodeAt P.con i2 u2], [nodeAt P.con i0 u0, nodeAt P.con i3 u3]) :=
    ⟨_, _, _, _, rfl⟩
  obtain ⟨i0, i1, i2, i3, hk⟩ := key
  rw [hk]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro nd hnd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl | rfl
    · exact (nodeAt_ok h _ _).1
    · exact (nodeAt_ok h _ _).1
  · intro nd hnd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl | rfl
    · exact (nodeAt_ok h _ _).1
    · exact (nodeAt_ok h _ _).1
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, (nodeAt_ok h _ _).2]
    omega
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, (nodeAt_ok h _ _).2]
    omega

theorem cornerOf_fine {P : Par} (h : P.Good) (pos Al Bl Ac Bc e' : ℕ) (hpos : pos < 12582912) :
    CornerFine P (cornerOf P.con pos Al Bl Ac Bc e') ∧ (cornerOf P.con pos Al Bl Ac Bc e').e = e' := by
  have key : ∃ x1 x2 x3 x4 : ℕ, cornerOf P.con pos Al Bl Ac Bc e' =
      Corner.mk (appL (interp P.con x1).1 (appL (interp P.con x2).1 (appL (interp P.con x3).2 (interp P.con x4).2)))
        (appL (interp P.con x1).2 (appL (interp P.con x2).2 (appL (interp P.con x3).1 (interp P.con x4).1))) e' (pos / P.st) := ⟨_, _, _, _, rfl⟩
  obtain ⟨x1, x2, x3, x4, hk⟩ := key
  rw [hk]
  refine ⟨?_, rfl⟩
  obtain ⟨a1, b1, c1, d1⟩ := interp_ok h x1
  obtain ⟨a2, b2, c2, d2⟩ := interp_ok h x2
  obtain ⟨a3, b3, c3, d3⟩ := interp_ok h x3
  obtain ⟨a4, b4, c4, d4⟩ := interp_ok h x4
  have hsw : 1024 ≤ 2 ^ P.sw := by
    calc 1024 = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ P.sw := Nat.pow_le_pow_right (by norm_num) h.sw_lo
  have hrot : pos / P.st < P.n := by
    apply Nat.div_lt_of_lt_mul
    rw [h.st_eq]; exact hpos
  simp only [appL_eq]
  refine ⟨⟨?_, ?_, ?_, ?_, hrot⟩, ?_⟩
  · intro nd hnd
    simp only [List.mem_append] at hnd
    rcases hnd with hh | hh | hh | hh
    · exact a1 nd hh
    · exact a2 nd hh
    · exact b3 nd hh
    · exact b4 nd hh
  · intro nd hnd
    simp only [List.mem_append] at hnd
    rcases hnd with hh | hh | hh | hh
    · exact b1 nd hh
    · exact b2 nd hh
    · exact a3 nd hh
    · exact a4 nd hh
  · simp only [List.map_append, List.sum_append]; omega
  · simp only [List.map_append, List.sum_append]; omega
  · simp only [List.map_append, List.sum_append]; omega

/-- **The three corners.** -/
theorem corners_fine {P : Par} (h : P.Good) (a : ℕ) (offs : List Off) (s : Shape) (hs : ShapeFits P a offs s) :
    ∃ C0 C1 C2 : Corner, corners P.con a s = [C0, C1, C2] ∧ (∀ C ∈ corners P.con a s, CornerFine P C ∧ C.e < offs.length) := by
  obtain ⟨_, _, _, _, h2, h3, h0⟩ := hs
  refine ⟨_, _, _, rfl, ?_⟩
  intro C hC
  have hC' := hC
  change C ∈ [_, _, _] at hC'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC'
  rcases hC' with rfl | rfl | rfl
  · have q := cornerOf_fine h 0 (6291456 - (1048576 + a + s.b1 + (1048576 + a + s.b2))) s.B3 (1048576 + a + s.b2) s.B2 0 (by norm_num)
    exact ⟨q.1, h0⟩
  · have q := cornerOf_fine h (2 * (6291456 - (1048576 + a + s.b1 + (1048576 + a + s.b2))) % 12582912) (1048576 + a + s.b1) s.B1
      (6291456 - (1048576 + a + s.b1 + (1048576 + a + s.b2))) s.B3 s.e2 (Nat.mod_lt _ (by norm_num))
    exact ⟨q.1, h2⟩
  · have q := cornerOf_fine h (2 * (6291456 - (1048576 + a + s.b1 + (1048576 + a + s.b2)) + (1048576 + a + s.b1)) % 12582912) (1048576 + a + s.b2) s.B2
      (1048576 + a + s.b1) s.B1 s.e3 (Nat.mod_lt _ (by norm_num))
    exact ⟨q.1, h3⟩

end E99Hoop.PairCert
