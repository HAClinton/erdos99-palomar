module

public import E99Hoop.Cert.XNode

@[expose] public section

/-!
# The size of `G` and of `X` (push PAIRCERT, helper B)

`Σ_waves (|Re G| + |Im G|) ≤ 21/8·2^sm + (number of waves)`, for one wave at most `3·2^sm`; three corners give `XBd`, as soon as there are at most 45 waves.
-/

set_option autoImplicit false

namespace E99Hoop.PairCert

/-- `|Re| + |Im|` of the digit that a node reads. -/
def nv (P : Par) (td : Dig) (p i j : ℕ) (nd : Node) : ℤ := |(td nd.r p i ((j + nd.s / P.F) % P.n)).1| + |(td nd.r p i ((j + nd.s / P.F) % P.n)).2|

def asum (P : Par) (td : Dig) (l : List Node) (p i j : ℕ) : ℤ := (l.map fun nd : Node => (nd.w : ℤ) * nv P td p i j nd).sum

theorem nv_nonneg (P : Par) (td : Dig) (p i j : ℕ) (nd : Node) : 0 ≤ nv P td p i j nd := by unfold nv; positivity

theorem asum_cons (P : Par) (td : Dig) (nd : Node) (l : List Node) (p i j : ℕ) : asum P td (nd :: l) p i j = nd.w * nv P td p i j nd + asum P td l p i j := by
  simp [asum]

theorem asum_nonneg (P : Par) (td : Dig) (l : List Node) (p i j : ℕ) : 0 ≤ asum P td l p i j := by
  induction l with
  | nil => simp [asum]
  | cons nd l ih => rw [asum_cons]; exact add_nonneg (mul_nonneg (by positivity) (nv_nonneg _ _ _ _ _ _)) ih

theorem ndSum_abs (P : Par) (td : Dig) (l : List Node) (p i j : ℕ) :
    |ndSum P (fun r j => (td r p i j).1) l j| + |ndSum P (fun r j => (td r p i j).2) l j| ≤ asum P td l p i j := by
  induction l with
  | nil => simp [ndSum, asum]
  | cons nd l ih =>
    have e : ∀ f : ℕ → ℕ → ℤ, ndSum P f (nd :: l) j = nd.w * f nd.r ((j + nd.s / P.F) % P.n) + ndSum P f l j := fun f => by simp [ndSum]
    have hw : (0 : ℤ) ≤ nd.w := by positivity
    rw [e, e, asum_cons]
    have a1 := abs_add_le ((nd.w : ℤ) * (td nd.r p i ((j + nd.s / P.F) % P.n)).1) (ndSum P (fun r j => (td r p i j).1) l j)
    have a2 := abs_add_le ((nd.w : ℤ) * (td nd.r p i ((j + nd.s / P.F) % P.n)).2) (ndSum P (fun r j => (td r p i j).2) l j)
    rw [abs_mul, abs_of_nonneg hw] at a1 a2
    unfold nv
    rw [mul_add]
    linarith

theorem asum_total {P : Par} (h : P.Good) {groups : List (List Wave)} {td : Dig} (hB : CircBd P groups td) (j : ℕ) (l : List Node) (hl : ∀ nd ∈ l, NodeOK P nd) :
    2 * ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p), asum P td l p i j ≤ ((l.map Node.w).sum : ℕ) * 2 ^ P.sm := by
  induction l with
  | nil => simp [asum]
  | cons nd l ih =>
    have i1 := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hw : (0 : ℤ) ≤ nd.w := by positivity
    have b : 2 * ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p), nv P td p i j nd ≤ 2 ^ P.sm :=
      hB nd.r (hl nd List.mem_cons_self).1 ((j + nd.s / P.F) % P.n) (Nat.mod_lt _ h.n_pos)
    have b' := mul_le_mul_of_nonneg_left b hw
    simp only [asum_cons, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [List.map_cons, List.sum_cons]
    push_cast at i1 ⊢
    linarith

theorem round_abs (v S : ℤ) (hS : 0 < S) : |(v + S) / (2 * S)| * (2 * S) ≤ |v| + S := by
  have h1 : (v + S) / (2 * S) * (2 * S) ≤ v + S := Int.ediv_mul_le _ (by omega)
  have h2 : v + S < ((v + S) / (2 * S) + 1) * (2 * S) := Int.lt_ediv_add_one_mul_self _ (by omega)
  have h3 := le_abs_self v
  have h4 := neg_abs_le v
  rcases abs_cases ((v + S) / (2 * S)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith

theorem pow_pred {k : ℕ} (hk : 0 < k) : (2 : ℤ) ^ k = 2 * 2 ^ (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]; ring

theorem gint_abs {P : Par} (h : P.Good) (td : Dig) (C : Corner) (p i j : ℕ) :
    (|(Gint P td C p i j).1| + |(Gint P td C p i j).2|) * 2 ^ P.sw ≤ asum P td C.pos p i j + asum P td C.neg p i j + 2 ^ P.sw := by
  have hs : (0 : ℤ) < 2 ^ (P.sw - 1) := by positivity
  have e := pow_pred (k := P.sw) (by have := h.sw_lo; omega)
  have a1 := round_abs (ndSum P (fun r j => (td r p i j).1) C.pos j - ndSum P (fun r j => (td r p i j).1) C.neg j) _ hs
  have a2 := round_abs (ndSum P (fun r j => (td r p i j).2) C.pos j - ndSum P (fun r j => (td r p i j).2) C.neg j) _ hs
  have b1 := abs_sub (ndSum P (fun r j => (td r p i j).1) C.pos j) (ndSum P (fun r j => (td r p i j).1) C.neg j)
  have b2 := abs_sub (ndSum P (fun r j => (td r p i j).2) C.pos j) (ndSum P (fun r j => (td r p i j).2) C.neg j)
  have c1 := ndSum_abs P td C.pos p i j
  have c2 := ndSum_abs P td C.neg p i j
  unfold Gint
  dsimp only
  rw [add_mul, e]
  linarith

theorem asum_corner {P : Par} (h : P.Good) {groups : List (List Wave)} {td : Dig} (hB : CircBd P groups td) {C : Corner} (hC : CornerFine P C) (j : ℕ) :
    8 * ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p), (asum P td C.pos p i j + asum P td C.neg p i j) ≤ 21 * 2 ^ P.sm * 2 ^ P.sw := by
  have t1 := asum_total h hB j C.pos hC.pos
  have t2 := asum_total h hB j C.neg hC.neg
  rw [← hC.bal] at t2
  have hw : (8 : ℤ) * ((C.pos.map Node.w).sum : ℕ) ≤ 21 * 2 ^ P.sw := by exact_mod_cast hC.wt8
  have hM : (0 : ℤ) ≤ 2 ^ P.sm := by positivity
  have hw' := mul_le_mul_of_nonneg_right hw hM
  simp only [Finset.sum_add_distrib]
  linarith

/-- One wave. -/
theorem gint_one {P : Par} (h : P.Good) {groups : List (List Wave)} {td : Dig} (hB : CircBd P groups td) {C : Corner} (hC : CornerFine P C) {p i : ℕ} (hp : p < 5)
    (hi : i < waveNum groups p) (j : ℕ) : |(Gint P td C p i j).1| + |(Gint P td C p i j).2| ≤ 3 * 2 ^ P.sm := by
  have t := asum_corner h hB hC j
  have n0 : ∀ p i : ℕ, 0 ≤ asum P td C.pos p i j + asum P td C.neg p i j := fun p i => add_nonneg (asum_nonneg _ _ _ _ _ _) (asum_nonneg _ _ _ _ _ _)
  have s1 : asum P td C.pos p i j + asum P td C.neg p i j ≤ ∑ i ∈ Finset.range (waveNum groups p), (asum P td C.pos p i j + asum P td C.neg p i j) :=
    Finset.single_le_sum (f := fun i => asum P td C.pos p i j + asum P td C.neg p i j) (fun _ _ => n0 _ _) (Finset.mem_range.mpr hi)
  have s2 := Finset.single_le_sum (f := fun p => ∑ i ∈ Finset.range (waveNum groups p), (asum P td C.pos p i j + asum P td C.neg p i j))
    (fun _ _ => Finset.sum_nonneg fun _ _ => n0 _ _) (Finset.mem_range.mpr hp)
  have a := gint_abs h td C p i j
  have hS : (0 : ℤ) < 2 ^ P.sw := by positivity
  have hM8 : (8 : ℤ) ≤ 2 ^ P.sm := by
    calc (8 : ℤ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ P.sm := pow_le_pow_right₀ (by norm_num) (by have := h.sm_lo; omega)
  have hMS := mul_le_mul_of_nonneg_right hM8 hS.le
  refine le_of_mul_le_mul_right ?_ hS
  linarith

/-- All waves. -/
theorem gint_all {P : Par} (h : P.Good) {groups : List (List Wave)} {td : Dig} (hB : CircBd P groups td) (h9 : ∀ p < 5, waveNum groups p ≤ 9) {C : Corner}
    (hC : CornerFine P C) (j : ℕ) :
    8 * ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p), (|(Gint P td C p i j).1| + |(Gint P td C p i j).2|) ≤ 21 * 2 ^ P.sm + 360 := by
  have t := asum_corner h hB hC j
  have hS : (0 : ℤ) < 2 ^ P.sw := by positivity
  refine le_of_mul_le_mul_right ?_ hS
  have k1 : (∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p), (|(Gint P td C p i j).1| + |(Gint P td C p i j).2|)) * 2 ^ P.sw ≤
      ∑ p ∈ Finset.range 5, (∑ i ∈ Finset.range (waveNum groups p), (asum P td C.pos p i j + asum P td C.neg p i j) + 9 * 2 ^ P.sw) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.sum_mul]
    have k2 : ∑ i ∈ Finset.range (waveNum groups p), (|(Gint P td C p i j).1| + |(Gint P td C p i j).2|) * 2 ^ P.sw ≤
        ∑ i ∈ Finset.range (waveNum groups p), ((asum P td C.pos p i j + asum P td C.neg p i j) + 2 ^ P.sw) := Finset.sum_le_sum fun i _ => gint_abs h td C p i j
    refine k2.trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : ((waveNum groups p : ℕ) : ℤ) ≤ 9 := by exact_mod_cast h9 p (Finset.mem_range.mp hp)
    have := mul_le_mul_of_nonneg_right this hS.le
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at k1
  push_cast at k1
  linarith

/-- A product of two complex digits. -/
theorem prod_abs {g1 g2 e1 e2 V : ℤ} (h1 : 16 * |e1| ≤ V) (h2 : 16 * |e2| ≤ V) :
    16 * |g1 * e1 - g2 * e2| ≤ (|g1| + |g2|) * V ∧ 16 * |g1 * e2 + g2 * e1| ≤ (|g1| + |g2|) * V := by
  have a := abs_sub (g1 * e1) (g2 * e2)
  have b := abs_add_le (g1 * e2) (g2 * e1)
  rw [abs_mul, abs_mul] at a b
  have p1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg g1)
  have p2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg g2)
  have p3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg g1)
  have p4 := mul_le_mul_of_nonneg_left h1 (abs_nonneg g2)
  constructor <;> linarith

theorem Par.Good.sX_add {P : Par} (h : P.Good) : P.sX + P.sx = P.sm + P.se + 1 := by have := h.sx_hi; unfold Par.sX; omega
theorem Par.Good.sX_lo {P : Par} (h : P.Good) : 3 ≤ P.sX := by have := h.sx_hi; have := h.sX_add; omega

/-- **`XBd`** for three good corners and at most nine waves in a group. -/
theorem xBd_of {P : Par} (h : P.Good) {groups : List (List Wave)} {td ed : Dig} (hB : CircBd P groups td) (h9 : ∀ p < 5, waveNum groups p ≤ 9) (C0 C1 C2 : Corner)
    (hC : ∀ C ∈ [C0, C1, C2], CornerFine P C ∧ EBd P groups (ed C.e)) : XBd P groups (Xint P td ed [C0, C1, C2]) := by
  intro j _
  obtain ⟨c0, e0⟩ := hC C0 (by simp)
  obtain ⟨c1, e1⟩ := hC C1 (by simp)
  obtain ⟨c2, e2⟩ := hC C2 (by simp)
  have g0 := gint_all h hB h9 c0 j
  have g1 := gint_all h hB h9 c1 j
  have g2 := gint_all h hB h9 c2 j
  have hn := h.n_pos
  have hX : (0 : ℤ) < 2 ^ P.sX := by positivity
  have hE : (0 : ℤ) < 2 ^ P.se := by positivity
  have hM : (0 : ℤ) < 2 ^ P.sm := by positivity
  have hx : (0 : ℤ) < 2 ^ P.sx := by positivity
  have eX : (2 : ℤ) ^ P.sX * 2 ^ P.sx = 2 * (2 ^ P.sm * 2 ^ P.se) := by rw [← pow_add, h.sX_add, pow_succ, pow_add]; ring
  have hM20 : (1048576 : ℤ) ≤ 2 ^ P.sm := by
    calc (1048576 : ℤ) = 2 ^ 20 := by norm_num
      _ ≤ 2 ^ P.sm := pow_le_pow_right₀ (by norm_num) h.sm_lo
  have hx16 : (65536 : ℤ) ≤ 2 ^ P.sx := by
    calc (65536 : ℤ) = 2 ^ 16 := by norm_num
      _ ≤ 2 ^ P.sx := pow_le_pow_right₀ (by norm_num) h.sx_lo
  have q1 := mul_le_mul_of_nonneg_right hM20 hE.le
  have q2 := mul_le_mul_of_nonneg_left hx16 hX.le
  have one : ∀ p < 5, ∀ i < waveNum groups p, (|(Xint P td ed [C0, C1, C2] p i j).1| + |(Xint P td ed [C0, C1, C2] p i j).2|) * (16 * 2 ^ P.sX) ≤
      ((|(Gint P td C0 p i j).1| + |(Gint P td C0 p i j).2|) + (|(Gint P td C1 p i j).1| + |(Gint P td C1 p i j).2|) +
        (|(Gint P td C2 p i j).1| + |(Gint P td C2 p i j).2|)) * (34 * 2 ^ P.se) + 16 * 2 ^ P.sX := by
    intro p hp i hi
    have m0 := e0 p hp i hi ((j + C0.rot) % P.n) (Nat.mod_lt _ hn)
    have m1 := e1 p hp i hi ((j + C1.rot) % P.n) (Nat.mod_lt _ hn)
    have m2 := e2 p hp i hi ((j + C2.rot) % P.n) (Nat.mod_lt _ hn)
    have r0 := prod_abs (g1 := (Gint P td C0 p i j).1) (g2 := (Gint P td C0 p i j).2) m0.1 m0.2
    have r1 := prod_abs (g1 := (Gint P td C1 p i j).1) (g2 := (Gint P td C1 p i j).2) m1.1 m1.2
    have r2 := prod_abs (g1 := (Gint P td C2 p i j).1) (g2 := (Gint P td C2 p i j).2) m2.1 m2.2
    have hs : (0 : ℤ) < 2 ^ (P.sX - 1) := by positivity
    have e := pow_pred (k := P.sX) (by have := h.sX_lo; omega)
    unfold Xint
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    generalize (Gint P td C0 p i j).1 = a0 at *
    generalize (Gint P td C0 p i j).2 = b0 at *
    generalize (Gint P td C1 p i j).1 = a1 at *
    generalize (Gint P td C1 p i j).2 = b1 at *
    generalize (Gint P td C2 p i j).1 = a2 at *
    generalize (Gint P td C2 p i j).2 = b2 at *
    generalize (ed C0.e p i ((j + C0.rot) % P.n)).1 = x0 at *
    generalize (ed C0.e p i ((j + C0.rot) % P.n)).2 = y0 at *
    generalize (ed C1.e p i ((j + C1.rot) % P.n)).1 = x1 at *
    generalize (ed C1.e p i ((j + C1.rot) % P.n)).2 = y1 at *
    generalize (ed C2.e p i ((j + C2.rot) % P.n)).1 = x2 at *
    generalize (ed C2.e p i ((j + C2.rot) % P.n)).2 = y2 at *
    have u1 := round_abs (a0 * x0 - b0 * y0 + (a1 * x1 - b1 * y1 + (a2 * x2 - b2 * y2))) _ hs
    have u2 := round_abs (a0 * y0 + b0 * x0 + (a1 * y1 + b1 * x1 + (a2 * y2 + b2 * x2))) _ hs
    have v1 := abs_add_le (a0 * x0 - b0 * y0) (a1 * x1 - b1 * y1 + (a2 * x2 - b2 * y2))
    have v2 := abs_add_le (a1 * x1 - b1 * y1) (a2 * x2 - b2 * y2)
    have v3 := abs_add_le (a0 * y0 + b0 * x0) (a1 * y1 + b1 * x1 + (a2 * y2 + b2 * x2))
    have v4 := abs_add_le (a1 * y1 + b1 * x1) (a2 * y2 + b2 * x2)
    rw [e]
    linarith [r0.1, r0.2, r1.1, r1.2, r2.1, r2.2]
  have tot : (∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p), (|(Xint P td ed [C0, C1, C2] p i j).1| + |(Xint P td ed [C0, C1, C2] p i j).2|)) * (16 * 2 ^ P.sX) ≤
      (∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p), (|(Gint P td C0 p i j).1| + |(Gint P td C0 p i j).2|) +
        ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p), (|(Gint P td C1 p i j).1| + |(Gint P td C1 p i j).2|) +
          ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p), (|(Gint P td C2 p i j).1| + |(Gint P td C2 p i j).2|)) * (34 * 2 ^ P.se) + 5 * (9 * (16 * 2 ^ P.sX)) := by
    have k1 : ∀ p ∈ Finset.range 5, (∑ i ∈ Finset.range (waveNum groups p), (|(Xint P td ed [C0, C1, C2] p i j).1| + |(Xint P td ed [C0, C1, C2] p i j).2|)) * (16 * 2 ^ P.sX) ≤
        (∑ i ∈ Finset.range (waveNum groups p), ((|(Gint P td C0 p i j).1| + |(Gint P td C0 p i j).2|) + (|(Gint P td C1 p i j).1| + |(Gint P td C1 p i j).2|) +
          (|(Gint P td C2 p i j).1| + |(Gint P td C2 p i j).2|))) * (34 * 2 ^ P.se) + 9 * (16 * 2 ^ P.sX) := by
      intro p hp
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum fun i hi => one p (Finset.mem_range.mp hp) i (Finset.mem_range.mp hi)).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have : ((waveNum groups p : ℕ) : ℤ) ≤ 9 := by exact_mod_cast h9 p (Finset.mem_range.mp hp)
      have := mul_le_mul_of_nonneg_right this (show (0 : ℤ) ≤ 16 * 2 ^ P.sX by positivity)
      linarith
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum k1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [Finset.sum_add_distrib]
    exact le_of_eq (by push_cast; ring)
  refine le_of_mul_le_mul_right (tot.trans ?_) (show (0 : ℤ) < 16 * 2 ^ P.sX by positivity)
  have g3 := mul_le_mul_of_nonneg_right (add_le_add (add_le_add g0 g1) g2) hE.le
  have eX' : 15 * (2 : ℤ) ^ P.sx * (16 * 2 ^ P.sX) = 480 * (2 ^ P.sm * 2 ^ P.se) := by linarith
  rw [eX']
  linarith

end E99Hoop.PairCert
