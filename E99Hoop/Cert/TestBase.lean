module

public import E99Hoop.Cert.Pack

@[expose] public section

/-!
# The six tests, digit by digit (push PAIRCERT, helper A)

`test_sound`: if `test` passes on a row `w` of digits `W D ∈ [0, 2k0]`, `D < 48(n + 3)`, then the six control values are `≤ t` (or the two quick tests hold) at every place `D < 48 n`.
-/

set_option autoImplicit false

namespace E99Hoop.PairCert

/- ### Sums over lists -/

theorem sum_cast (l : List ℕ) : ((l.sum : ℕ) : ℤ) = ∑ p ∈ Finset.range l.length, ((l.getD p 0 : ℕ) : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, List.length_cons, Finset.sum_range_succ']
    rw [Nat.cast_add, ih]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

theorem getD_map' {α β : Type} (f : α → β) (l : List α) (p : ℕ) (d : α) (d' : β) (h : p < l.length) : (l.map f).getD p d' = f (l.getD p d) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]

theorem getD_zipWith' {α β γ : Type} (f : α → β → γ) (l : List α) (m : List β) (p : ℕ) (a : α) (b : β) (d : γ) (h : p < l.length) (h' : p < m.length) :
    (List.zipWith f l m).getD p d = f (l.getD p a) (m.getD p b) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem h, List.getElem?_eq_getElem h']

/-- A sum of packs. -/
theorem sum_pack {w n k X : ℕ} {x : ℕ → ℕ} {G : ℕ → ℕ → ℤ} (hX : (X : ℤ) = ∑ i ∈ Finset.range k, (x i : ℤ)) (h : ∀ i < k, IsPack w n (x i) (G i)) :
    IsPack w n X (fun D => ∑ i ∈ Finset.range k, G i D) := by
  unfold IsPack at h ⊢
  rw [hX, Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.1 hi), Finset.sum_comm]
  exact Finset.sum_congr rfl fun D _ => by rw [Finset.sum_mul]

/- ### The tests -/

theorem land_top {a b T : ℕ} (h : (a &&& b) &&& T = T) : a &&& T = T ∧ b &&& T = T := by
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;> have h1 := congrArg (fun z : ℕ => z.testBit i) h <;>
    simp only [Nat.testBit_and] at h1 ⊢ <;> revert h1 <;> cases a.testBit i <;> cases b.testBit i <;> cases T.testBit i <;> simp

/-- One test: the row `z` has the digits `2^(F-1) + e D`, `|e D| < 2^(F-1)`; the mask survives on the first `M` places. -/
theorem tested {F N M z : ℕ} {g e : ℕ → ℤ} (hF : 0 < F) (hM : M ≤ N) (h : IsPack F N z g) (hg : ∀ D < N, g D = 2 ^ (F - 1) + e D)
    (hb : ∀ D < N, -(2 ^ (F - 1)) ≤ e D ∧ e D < 2 ^ (F - 1)) (ht : z &&& (2 ^ (F - 1) * rep F M) = 2 ^ (F - 1) * rep F M) : ∀ D < M, 0 ≤ e D := by
  intro D hD
  have h2 : (2 : ℤ) ^ F = 2 * 2 ^ (F - 1) := by
    conv_lhs => rw [show F = (F - 1) + 1 by omega]
    rw [pow_succ]; ring
  have h3 := h.top_test hF (fun i hi => by rw [hg i hi]; have := hb i hi; linarith [this.1]) (fun i hi => by rw [hg i hi, h2]; have := hb i hi; linarith [this.2]) hM ht D hD
  rw [hg D (by omega)] at h3
  linarith


theorem test_or (K : Con) (t t1 t6 w : ℕ) (h : test K t t1 t6 w = true) : quick K t1 t6 w = true ∨ full K t w = true := by
  have h' : @Bool.rec (fun _ => Bool) (full K t w) true (quick K t1 t6 w) = true := h
  cases hq : quick K t1 t6 w
  · rw [hq] at h'; exact Or.inr h'
  · exact Or.inl rfl

section

variable {P : Par} (hP : P.Good) {t w : ℕ} {W : ℕ → ℤ} (hw : IsPack P.F (48 * (P.n + 3)) w W) (h0 : ∀ D < 48 * (P.n + 3), 0 ≤ W D)
  (h1 : ∀ D < 48 * (P.n + 3), W D ≤ 2 * (P.k0 : ℤ)) (ht : t ≤ 2 * P.k0)

include hP in
theorem room : 81 * (2 * (P.k0 : ℤ)) < 2 ^ (P.F - 1) := by exact_mod_cast hP.tests

include hP in
theorem room' : (2 : ℤ) ^ P.F = 2 * 2 ^ (P.F - 1) := by
  have := hP.F_pos
  conv_lhs => rw [show P.F = (P.F - 1) + 1 by omega]
  rw [pow_succ]; ring

include hP hw h0 h1 in
/-- The row moved by `s` places. -/
theorem moved (s : ℕ) : ∃ W' : ℕ → ℤ, IsPack P.F (48 * (P.n + 3)) (w >>> (P.F * s)) W' ∧ (∀ D < 48 * (P.n + 3), 0 ≤ W' D ∧ W' D ≤ 2 * (P.k0 : ℤ)) ∧
    ∀ D, D + s < 48 * (P.n + 3) → W' D = W (D + s) := by
  have hr := room hP
  have hr' := room' hP
  refine ⟨_, hw.dropz h0 (fun D hD => by have := h1 D hD; have := h0 D hD; linarith) s, fun D _ => ?_, fun D hD => ?_⟩
  · by_cases h : s + D < 48 * (P.n + 3)
    · simp only [if_pos h]; exact ⟨h0 _ h, h1 _ h⟩
    · simp only [if_neg h]; exact ⟨le_rfl, by positivity⟩
  · simp only [if_pos (show s + D < 48 * (P.n + 3) by omega)]; rw [add_comm]

include hP hw h0 h1 ht in
theorem quick_sound (h : quick P.con (P.con.topA + t * P.con.rA) (P.con.topA + 6 * t * P.con.rA) w = true) :
    ∀ D < 48 * P.n, W D ≤ t ∧ 8 * W (D + 48) - W D - W (D + 96) ≤ 6 * t := by
  have hF := hP.F_pos
  have hr := room hP
  have hr' := room' hP
  have ht' : (t : ℤ) ≤ 2 * (P.k0 : ℤ) := by exact_mod_cast ht
  have ht0 : (0 : ℤ) ≤ t := by positivity
  obtain ⟨W1, p1, b1, e1⟩ := moved hP hw h0 h1 48
  obtain ⟨W2, p2, b2, e2⟩ := moved hP hw h0 h1 96
  have h' : ((P.con.topA + t * P.con.rA - w) &&& (P.con.topA + 6 * t * P.con.rA + w + w >>> (2 * P.con.s48) - 8 * w >>> P.con.s48)) &&& P.con.top = P.con.top :=
    Nat.eq_of_beq_eq_true h
  rw [P.con_s48, show 2 * (48 * P.F) = P.F * 96 by ring, show 48 * P.F = P.F * 48 by ring, P.con_topA, P.con_rA, P.con_top] at h'
  obtain ⟨a1, a2⟩ := land_top h'
  have cA := const_pack hF (48 * (P.n + 3)) (2 ^ (P.F - 1))
  have ct := const_pack hF (48 * (P.n + 3)) t
  have c6 := const_pack hF (48 * (P.n + 3)) (6 * t)
  push_cast at cA ct c6
  have q1 := (cA.add ct).sub hw fun D hD => by have := h0 D hD; have := h1 D hD; linarith
  have q2 := (((cA.add c6).add hw).add p2).sub (p1.smul 8) fun D hD => by
    have := h0 D hD; have := b1 D hD; have := b2 D hD; push_cast; linarith
  have r1 := tested (e := fun D => t - W D) hF (by omega) q1 (fun D _ => by ring) (fun D hD => by have := h0 D hD; have := h1 D hD; constructor <;> linarith) a1
  have r2 := tested (e := fun D => 6 * t + W D + W2 D - 8 * W1 D) hF (by omega) q2 (fun D _ => by push_cast; ring) (fun D hD => by
    have := h0 D hD; have := h1 D hD; have := b1 D hD; have := b2 D hD; constructor <;> linarith) a2
  intro D hD
  have s1 := r1 D hD
  have s2 := r2 D hD
  rw [e1 D (by omega), e2 D (by omega)] at s2
  constructor <;> linarith

include hP hw h0 h1 ht in
theorem full_sound (h : full P.con t w = true) : ∀ D < 48 * P.n, Six t (W D) (W (D + 48)) (W (D + 96)) (W (D + 144)) := by
  have hF := hP.F_pos
  have hr := room hP
  have hr' := room' hP
  have ht' : (t : ℤ) ≤ 2 * (P.k0 : ℤ) := by exact_mod_cast ht
  have ht0 : (0 : ℤ) ≤ t := by positivity
  obtain ⟨W1, p1, b1, e1⟩ := moved hP hw h0 h1 48
  obtain ⟨W2, p2, b2, e2⟩ := moved hP hw h0 h1 96
  obtain ⟨W3, p3, b3, e3⟩ := moved hP hw h0 h1 144
  have h' : ∀ w1 w2 w3 : ℕ, w >>> P.con.s48 = w1 → w >>> (2 * P.con.s48) = w2 → w >>> (3 * P.con.s48) = w3 →
      (((P.con.topA + t * P.con.rA - w) &&& (P.con.topA + 36 * t * P.con.rA + (w + w3) + w - (6 * (w1 + w2) + 27 * w1))) &&&
        ((P.con.topA + 72 * t * P.con.rA + 4 * (w + w3) + w - (27 * (w1 + w2) + 27 * w1)) &&& (P.con.topA + 16 * t * P.con.rA + (w + w3) - 9 * (w1 + w2)))) &&&
      (((P.con.topA + 72 * t * P.con.rA + 4 * (w + w3) + w3 - (27 * (w1 + w2) + 27 * w2)) &&&
        (P.con.topA + 36 * t * P.con.rA + (w + w3) + w3 - (6 * (w1 + w2) + 27 * w2))) &&& P.con.top) = P.con.top := by
    rintro _ _ _ rfl rfl rfl
    exact Nat.eq_of_beq_eq_true h
  have h2 := h' _ _ _ (by rw [P.con_s48, show 48 * P.F = P.F * 48 by ring]) (by rw [P.con_s48, show 2 * (48 * P.F) = P.F * 96 by ring])
    (by rw [P.con_s48, show 3 * (48 * P.F) = P.F * 144 by ring])
  rw [P.con_topA, P.con_rA, P.con_top, ← Nat.and_assoc] at h2
  obtain ⟨a14, a56⟩ := land_top h2
  obtain ⟨a12, a34⟩ := land_top a14
  obtain ⟨a1, a2⟩ := land_top a12
  obtain ⟨a3, a4⟩ := land_top a34
  obtain ⟨a5, a6⟩ := land_top a56
  have cA := const_pack hF (48 * (P.n + 3)) (2 ^ (P.F - 1))
  have c1 := const_pack hF (48 * (P.n + 3)) t
  have c16 := const_pack hF (48 * (P.n + 3)) (16 * t)
  have c36 := const_pack hF (48 * (P.n + 3)) (36 * t)
  have c72 := const_pack hF (48 * (P.n + 3)) (72 * t)
  push_cast at cA c1 c16 c36 c72
  have pA := p1.add p2
  have pS := hw.add p3
  have bd : ∀ D < 48 * (P.n + 3), 0 ≤ W D ∧ W D ≤ 2 * (P.k0 : ℤ) ∧ 0 ≤ W1 D ∧ W1 D ≤ 2 * (P.k0 : ℤ) ∧ 0 ≤ W2 D ∧ W2 D ≤ 2 * (P.k0 : ℤ) ∧ 0 ≤ W3 D ∧
      W3 D ≤ 2 * (P.k0 : ℤ) := fun D hD => ⟨h0 D hD, h1 D hD, (b1 D hD).1, (b1 D hD).2, (b2 D hD).1, (b2 D hD).2, (b3 D hD).1, (b3 D hD).2⟩
  have q1 := (cA.add c1).sub hw fun D hD => by obtain ⟨x0, y0, x1, y1, x2, y2, x3, y3⟩ := bd D hD; linarith
  have q2 := (((cA.add c36).add pS).add hw).sub ((pA.smul 6).add (p1.smul 27)) fun D hD => by
    obtain ⟨x0, y0, x1, y1, x2, y2, x3, y3⟩ := bd D hD; push_cast; linarith
  have q3 := (((cA.add c72).add (pS.smul 4)).add hw).sub ((pA.smul 27).add (p1.smul 27)) fun D hD => by
    obtain ⟨x0, y0, x1, y1, x2, y2, x3, y3⟩ := bd D hD; push_cast; linarith
  have q4 := ((cA.add c16).add pS).sub (pA.smul 9) fun D hD => by obtain ⟨x0, y0, x1, y1, x2, y2, x3, y3⟩ := bd D hD; push_cast; linarith
  have q5 := (((cA.add c72).add (pS.smul 4)).add p3).sub ((pA.smul 27).add (p2.smul 27)) fun D hD => by
    obtain ⟨x0, y0, x1, y1, x2, y2, x3, y3⟩ := bd D hD; push_cast; linarith
  have q6 := (((cA.add c36).add pS).add p3).sub ((pA.smul 6).add (p2.smul 27)) fun D hD => by
    obtain ⟨x0, y0, x1, y1, x2, y2, x3, y3⟩ := bd D hD; push_cast; linarith
  have r1 := tested (e := fun D => t - W D) hF (by omega) q1 (fun D _ => by ring)
    (fun D hD => by obtain ⟨x0, y0, x1, y1, x2, y2, x3, y3⟩ := bd D hD; constructor <;> linarith) a1
  have r2 := tested (e := fun D => 36 * t - (-2 * W D + 33 * W1 D + 6 * W2 D - W3 D)) hF (by omega) q2 (fun D _ => by push_cast; ring)
    (fun D hD => by obtain ⟨x0, y0, x1, y1, x2, y2, x3, y3⟩ := bd D hD; constructor <;> linarith) a2
  have r3 := tested (e := fun D => 72 * t - (-5 * W D + 54 * W1 D + 27 * W2 D - 4 * W3 D)) hF (by omega) q3 (fun D _ => by push_cast; ring)
    (fun D hD => by obtain ⟨x0, y0, x1, y1, x2, y2, x3, y3⟩ := bd D hD; constructor <;> linarith) a3
  have r4 := tested (e := fun D => 16 * t - (-W D + 9 * W1 D + 9 * W2 D - W3 D)) hF (by omega) q4 (fun D _ => by push_cast; ring)
    (fun D hD => by obtain ⟨x0, y0, x1, y1, x2, y2, x3, y3⟩ := bd D hD; constructor <;> linarith) a4
  have r5 := tested (e := fun D => 72 * t - (-4 * W D + 27 * W1 D + 54 * W2 D - 5 * W3 D)) hF (by omega) q5 (fun D _ => by push_cast; ring)
    (fun D hD => by obtain ⟨x0, y0, x1, y1, x2, y2, x3, y3⟩ := bd D hD; constructor <;> linarith) a5
  have r6 := tested (e := fun D => 36 * t - (-W D + 6 * W1 D + 33 * W2 D - 2 * W3 D)) hF (by omega) q6 (fun D _ => by push_cast; ring)
    (fun D hD => by obtain ⟨x0, y0, x1, y1, x2, y2, x3, y3⟩ := bd D hD; constructor <;> linarith) a6
  intro D hD
  have s1 := r1 D hD
  have s2 := r2 D hD
  have s3 := r3 D hD
  have s4 := r4 D hD
  have s5 := r5 D hD
  have s6 := r6 D hD
  rw [e1 D (by omega), e2 D (by omega), e3 D (by omega)] at s2 s3 s4 s5 s6
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end

/-- **The test on a row of values:** the digits at the place `48 j + y` are `V y (j mod n) + k0`, `|V| ≤ k0`; then the six control values at every turn are `≤ t - k0`. -/
theorem test_six {P : Par} (hP : P.Good) {t w : ℕ} (V : ℕ → ℕ → ℤ) (hw : IsPack P.F (48 * (P.n + 3)) w (fun D => V (D % 48) (D / 48 % P.n) + P.k0))
    (hV : ∀ y < 48, ∀ j < P.n, |V y j| ≤ P.k0) (ht : t ≤ 2 * P.k0)
    (h : test P.con t (P.con.topA + t * P.con.rA) (P.con.topA + 6 * t * P.con.rA) w = true) :
    ∀ y < 48, ∀ j < P.n, Six ((t : ℤ) - P.k0) (V y j) (V y ((j + 1) % P.n)) (V y ((j + 2) % P.n)) (V y ((j + 3) % P.n)) := by
  have hn := hP.n_pos
  have b : ∀ D : ℕ, 0 ≤ V (D % 48) (D / 48 % P.n) + P.k0 ∧ V (D % 48) (D / 48 % P.n) + P.k0 ≤ 2 * (P.k0 : ℤ) := fun D => by
    have := abs_le.1 (hV (D % 48) (Nat.mod_lt _ (by norm_num)) (D / 48 % P.n) (Nat.mod_lt _ hn))
    constructor <;> linarith [this.1, this.2]
  have dig : ∀ y < 48, ∀ j k : ℕ, V ((48 * j + y + 48 * k) % 48) ((48 * j + y + 48 * k) / 48 % P.n) = V y ((j + k) % P.n) := fun y hy j k => by
    rw [show (48 * j + y + 48 * k) % 48 = y by omega, show (48 * j + y + 48 * k) / 48 = j + k by omega]
  have dig0 : ∀ y < 48, ∀ j < P.n, V ((48 * j + y) % 48) ((48 * j + y) / 48 % P.n) = V y j := fun y hy j hj => by
    have := dig y hy j 0
    rwa [mul_zero, add_zero, add_zero, Nat.mod_eq_of_lt hj] at this
  intro y hy j hj
  rcases test_or _ _ _ _ _ h with hq | hf
  · have q := quick_sound hP hw (fun D _ => (b D).1) (fun D _ => (b D).2) ht hq
    have q' : ∀ i < P.n, V y i + P.k0 ≤ t ∧ 8 * (V y ((i + 1) % P.n) + P.k0) - (V y i + P.k0) - (V y ((i + 2) % P.n) + P.k0) ≤ 6 * t := fun i hi => by
      have := q (48 * i + y) (by omega)
      have e1 := dig y hy i 1
      have e2 := dig y hy i 2
      simp only [mul_one, show 48 * 2 = 96 from rfl] at e1 e2
      simpa only [dig0 y hy i hi, e1, e2] using this
    have m : ∀ k : ℕ, (j + k) % P.n < P.n := fun k => Nat.mod_lt _ hn
    have a0 := q' j hj
    have a1 := q' _ (m 1)
    have a2 := (q' _ (m 2)).1
    have a3 := (q' _ (m 3)).1
    rw [Nat.mod_add_mod, Nat.mod_add_mod, show j + 1 + 1 = j + 2 by ring, show j + 1 + 2 = j + 3 by ring] at a1
    obtain ⟨a0, c0⟩ := a0
    obtain ⟨a1, c1⟩ := a1
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · have q := full_sound hP hw (fun D _ => (b D).1) (fun D _ => (b D).2) ht hf (48 * j + y) (by omega)
    have e1 := dig y hy j 1
    have e2 := dig y hy j 2
    have e3 := dig y hy j 3
    simp only [mul_one, show 48 * 2 = 96 from rfl, show 48 * 3 = 144 from rfl] at e1 e2 e3
    simp only [dig0 y hy j hj, e1, e2, e3] at q
    obtain ⟨u1, u2, u3, u4, u5, u6⟩ := q
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end E99Hoop.PairCert
