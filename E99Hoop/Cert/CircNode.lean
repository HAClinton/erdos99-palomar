module

public import E99Hoop.Cert.CircExp

@[expose] public section

/-!
# The numbers of a node of the circle tables (push PAIRCERT, task H)

`NodeOK nd β`: what the kernel function `nodeX` computes for the direction `β`: the powers of `exp(2πi cos β)`, `exp((2πi/√3) sin β)`, `exp(3iβ)`, `4 sin 3β` and `3|sin 3β|`,
each with its error in units of `2^-100`. `nodeX_ok`: it holds for `β = 2πx/(12·2^L)`.
-/

open Real

set_option autoImplicit false
set_option exponentiation.threshold 100000

namespace E99Hoop.PairCert.CT

noncomputable section

attribute [local irreducible] rM rX rY mm toP toN expCS ckA2 ckB2 uu Nat.shiftLeft

/-- `exp(ix)` -/
def ex (x : ℝ) : ℂ := Complex.exp ((x : ℝ) * Complex.I)

theorem norm_ex (x : ℝ) : ‖ex x‖ = 1 := Complex.norm_exp_ofReal_mul_I x
theorem norm_ex_le (x : ℝ) : ‖ex x‖ ≤ 1 := (norm_ex x).le
theorem ex_mul (x y : ℝ) : ex x * ex y = ex (x + y) := by
  unfold ex
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
theorem ex_zero : ex 0 = 1 := by simp [ex]
theorem ex_parts (x : ℝ) : ex x = ((Real.cos x : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * Complex.I := by
  rw [ex, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

theorem Ax.mex {x y e f n m : ℕ} {a b c : ℝ} (h : Ax x e (ex a) n) (k : Ax y f (ex b) m) (hn : n ≤ 2 ^ 50) (hm : m ≤ 2 ^ 50) (hc : a + b = c) :
    Ax (PairCert.mm x y) (e + f) (ex c) (n + m + 1) := (h.mm k (norm_ex_le a) (norm_ex_le b) hn hm).congr (by rw [ex_mul, hc])

/-- What a node must be. -/
structure NodeOK (nd : Nd) (β : ℝ) : Prop where
  A : ∀ p ≤ 4, Ax (nthL 0 nd.A p) 360 (ex (2 * π * Real.cos β * p)) 130000
  B : ∀ h ≤ 12, Ax (nthL 0 nd.B h) 540 (ex (2 * π / √3 * Real.sin β * ((h : ℝ) - 6))) 130000
  u0 : Ax nd.u0 630 (ex (3 * β * (-7))) 20000
  u1 : Ax nd.u1 630 (ex (3 * β * (-5))) 20000
  u2 : Ax nd.u2 630 (ex (3 * β * (-3))) 20000
  u3 : Ax nd.u3 630 (ex (3 * β * (-1))) 20000
  u4 : Ax nd.u4 630 (ex (3 * β * 1)) 20000
  u5 : Ax nd.u5 630 (ex (3 * β * 3)) 20000
  u6 : Ax nd.u6 630 (ex (3 * β * 5)) 20000
  u7 : Ax nd.u7 630 (ex (3 * β * 7)) 20000
  W : Ax nd.W 1551 ((4 * Real.sin (3 * β) : ℝ) : ℂ) 9000
  T : abs ((nd.T : ℝ) / 2 ^ 1551 - 3 * |Real.sin (3 * β)|) ≤ 4000 * u100
  ok : nd.ok = true → 1 / 2 ^ 14 ≤ |Real.sin (3 * β)|

/- ### The powers -/

theorem all5 {P : ℕ → ℕ → Prop} {x0 x1 x2 x3 x4 : ℕ} (h0 : P 0 x0) (h1 : P 1 x1) (h2 : P 2 x2) (h3 : P 3 x3) (h4 : P 4 x4) :
    ∀ p ≤ 4, P p (nthL 0 [x0, x1, x2, x3, x4] p) := by
  intro p hp
  interval_cases p
  exacts [h0, h1, h2, h3, h4]

theorem all13 {P : ℕ → ℕ → Prop} {x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 m : ℕ} (h0 : P 0 x0) (h1 : P 1 x1) (h2 : P 2 x2) (h3 : P 3 x3) (h4 : P 4 x4) (h5 : P 5 x5)
    (h6 : P 6 m) (h7 : P 7 y5) (h8 : P 8 y4) (h9 : P 9 y3) (h10 : P 10 y2) (h11 : P 11 y1) (h12 : P 12 y0) :
    ∀ p ≤ 12, P p (nthL 0 (appL [x0, x1, x2, x3, x4, x5] (List.cons m (revL [y0, y1, y2, y3, y4, y5]))) p) := by
  intro p hp
  interval_cases p
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

theorem powA_eq (a : ℕ) : powA a = [Nat.pow 2 360, Nat.shiftLeft a 270, Nat.shiftLeft (mm a a) 180, Nat.shiftLeft (mm (mm a a) a) 90, mm (mm a a) (mm a a)] := rfl

/-- The six powers. -/
def pw (b : ℕ) (k : ℕ) : ℕ := match k with
  | 0 => mm (mm (mm b b) b) (mm (mm b b) b)
  | 1 => Nat.shiftLeft (mm (mm (mm b b) (mm b b)) b) 90
  | 2 => Nat.shiftLeft (mm (mm b b) (mm b b)) 180
  | 3 => Nat.shiftLeft (mm (mm b b) b) 270
  | 4 => Nat.shiftLeft (mm b b) 360
  | _ => Nat.shiftLeft b 450

theorem powB_eq (b : ℕ) : powB b = [pw b 0, pw b 1, pw b 2, pw b 3, pw b 4, pw b 5] := rfl

theorem powA_ap {a : ℕ} {x : ℝ} (h : Ax a 90 (ex x) 21000) : ∀ p ≤ 4, Ax (nthL 0 (powA a) p) 360 (ex (x * p)) 130000 := by
  have h2 := h.mex h (by norm_num) (by norm_num) (show x + x = x * 2 by ring)
  have h3 := h2.mex h (by norm_num) (by norm_num) (show x * 2 + x = x * 3 by ring)
  have h4 := h2.mex h2 (by norm_num) (by norm_num) (show x * 2 + x * 2 = x * 4 by ring)
  rw [powA_eq]
  refine all5 (P := fun p y => Ax y 360 (ex (x * (p : ℕ))) 130000) ?_ ?_ ?_ ?_ ?_
  · exact ((Ax.one 360).congr (by simp [ex_zero])).mono (by norm_num)
  · exact ((h.shl 270).congr (by simp)).mono (by norm_num)
  · exact ((h2.shl 180).congr (by norm_num)).mono (by norm_num)
  · exact ((h3.shl 90).congr (by norm_num)).mono (by norm_num)
  · exact (h4.congr (by norm_num)).mono (by norm_num)

theorem powB_ap {b : ℕ} {x : ℝ} (h : Ax b 90 (ex x) 21000) : ∀ k < 6, Ax (pw b k) 540 (ex (x * (6 - k))) 130000 := by
  have h2 := h.mex h (by norm_num) (by norm_num) (show x + x = x * 2 by ring)
  have h3 := h2.mex h (by norm_num) (by norm_num) (show x * 2 + x = x * 3 by ring)
  have h4 := h2.mex h2 (by norm_num) (by norm_num) (show x * 2 + x * 2 = x * 4 by ring)
  have h5 := h4.mex h (by norm_num) (by norm_num) (show x * 4 + x = x * 5 by ring)
  have h6 := h3.mex h3 (by norm_num) (by norm_num) (show x * 3 + x * 3 = x * 6 by ring)
  intro k hk
  interval_cases k
  · exact (h6.congr (by norm_num)).mono (by norm_num)
  · exact ((h5.shl 90).congr (by norm_num)).mono (by norm_num)
  · exact ((h4.shl 180).congr (by norm_num)).mono (by norm_num)
  · exact ((h3.shl 270).congr (by norm_num)).mono (by norm_num)
  · exact ((h2.shl 360).congr (by norm_num)).mono (by norm_num)
  · exact ((h.shl 450).congr (by norm_num)).mono (by norm_num)

theorem listB_ap {b b' : ℕ} {x : ℝ} (h : Ax b 90 (ex x) 21000) (h' : Ax b' 90 (ex (-x)) 21000) :
    ∀ k ≤ 12, Ax (nthL 0 (appL (powB b') (List.cons (Nat.pow 2 540) (revL (powB b)))) k) 540 (ex (x * ((k : ℝ) - 6))) 130000 := by
  have p := powB_ap h
  have n := powB_ap h'
  rw [powB_eq, powB_eq]
  refine all13 (P := fun k y => Ax y 540 (ex (x * (((k : ℕ) : ℝ) - 6))) 130000) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (n 0 (by norm_num)).congr (by congr 1; push_cast; ring)
  · exact (n 1 (by norm_num)).congr (by congr 1; push_cast; ring)
  · exact (n 2 (by norm_num)).congr (by congr 1; push_cast; ring)
  · exact (n 3 (by norm_num)).congr (by congr 1; push_cast; ring)
  · exact (n 4 (by norm_num)).congr (by congr 1; push_cast; ring)
  · exact (n 5 (by norm_num)).congr (by congr 1; push_cast; ring)
  · exact ((Ax.one 540).congr (by rw [← ex_zero]; congr 1; push_cast; ring)).mono (by norm_num)
  · exact (p 5 (by norm_num)).congr (by congr 1; push_cast; ring)
  · exact (p 4 (by norm_num)).congr (by congr 1; push_cast; ring)
  · exact (p 3 (by norm_num)).congr (by congr 1; push_cast; ring)
  · exact (p 2 (by norm_num)).congr (by congr 1; push_cast; ring)
  · exact (p 1 (by norm_num)).congr (by congr 1; push_cast; ring)
  · exact (p 0 (by norm_num)).congr (by congr 1; push_cast; ring)

/- ### The quadrants -/

/-- `m` stands for `x`, scale `2^90`. -/
def Near (m : ℕ) (x : ℝ) : Prop := |(m : ℝ) / 2 ^ 90 - x| ≤ 1025 * u100

theorem trig_quad (φ : ℝ) (q : ℕ) (hq : q < 4) :
    (q = 0 ∧ Real.cos (φ + q * (π / 2)) = Real.cos φ ∧ Real.sin (φ + q * (π / 2)) = Real.sin φ) ∨
    (q = 1 ∧ Real.cos (φ + q * (π / 2)) = -Real.sin φ ∧ Real.sin (φ + q * (π / 2)) = Real.cos φ) ∨
    (q = 2 ∧ Real.cos (φ + q * (π / 2)) = -Real.cos φ ∧ Real.sin (φ + q * (π / 2)) = -Real.sin φ) ∨
    (q = 3 ∧ Real.cos (φ + q * (π / 2)) = Real.sin φ ∧ Real.sin (φ + q * (π / 2)) = -Real.cos φ) := by
  interval_cases q
  · left; simp
  · right; left
    rw [show φ + ((1 : ℕ) : ℝ) * (π / 2) = φ + π / 2 by push_cast; ring, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    exact ⟨rfl, rfl, rfl⟩
  · right; right; left
    rw [show φ + ((2 : ℕ) : ℝ) * (π / 2) = φ + π by push_cast; ring, Real.cos_add_pi, Real.sin_add_pi]
    exact ⟨rfl, rfl, rfl⟩
  · right; right; right
    rw [show φ + ((3 : ℕ) : ℝ) * (π / 2) = φ + π / 2 + π by push_cast; ring, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, neg_neg]
    exact ⟨rfl, rfl, rfl⟩

/-- `exp(±i κ x)` with the sign from the quadrant. -/
theorem sel_ap {K m : ℕ} {κ X x : ℝ} (hK : |(K : ℝ) * u100 - κ| ≤ 500 * u100) (h0 : 0 ≤ κ) (h1 : κ ≤ 2 * π) (hm : Near m X) (hX0 : 0 ≤ X) (hX1 : X ≤ 1)
    {b : Bool} (hb : x = if b then -X else X) :
    Ax (sel b (toP (expCS (Nat.shiftRight (Nat.mul K m) 90))) (toN (expCS (Nat.shiftRight (Nat.mul K m) 90)))) 90 (ex (κ * x)) 21000 ∧
      Ax (sel b (toN (expCS (Nat.shiftRight (Nat.mul K m) 90))) (toP (expCS (Nat.shiftRight (Nat.mul K m) 90)))) 90 (ex (-(κ * x))) 21000 := by
  obtain ⟨p, n⟩ := expP_ap hK h0 h1 hX0 hX1 hm
  cases b
  · have : x = X := by simpa using hb
    subst this
    exact ⟨p, n⟩
  · have : x = -X := by simpa using hb
    subst this
    exact ⟨n.congr (by rw [ex, mul_neg]), p.congr (by rw [ex, mul_neg, neg_neg])⟩

theorem near_cx {c s : ℕ} {φ : ℝ} (hc : Near c (Real.cos φ)) (hs : Near s (Real.sin φ)) :
    ‖((c : ℂ) + (s : ℂ) * Complex.I) / 2 ^ 90 - ex φ‖ ≤ (2050 : ℕ) * u100 := by
  have e : ((c : ℂ) + (s : ℂ) * Complex.I) / 2 ^ 90 - ex φ = (((c : ℝ) / 2 ^ 90 - Real.cos φ : ℝ) : ℂ) + (((s : ℝ) / 2 ^ 90 - Real.sin φ : ℝ) : ℂ) * Complex.I := by
    rw [ex_parts]
    push_cast
    ring
  rw [e]
  refine (norm_le_two hc hs).trans (le_of_eq ?_)
  push_cast
  ring

theorem ex_quad (φ : ℝ) (q : ℕ) : ex (φ + q * (π / 2)) = ex φ * Complex.I ^ q := by
  rw [← ex_mul]
  congr 1
  rw [ex, show ((((q : ℝ) * (π / 2) : ℝ)) : ℂ) * Complex.I = (q : ℂ) * ((π / 2 : ℂ) * Complex.I) by push_cast; ring, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]

/-- `v = exp(iθ)` and `w = exp(-iθ)`. -/
theorem vw_ap {c s q : ℕ} {φ θ : ℝ} (hc : Near c (Real.cos φ)) (hs : Near s (Real.sin φ)) (hθ : ex θ = ex (φ + q * (π / 2))) :
    Ax (mm (Nat.add c (Nat.mul s rX)) (Nat.pow rX q)) 90 (ex θ) 2050 ∧ Ax (mm (Nat.add c (Nat.mul s rY)) (Nat.pow rY q)) 90 (ex (-θ)) 2050 := by
  have h := near_cx hc hs
  have hI : ‖Complex.I ^ q‖ = 1 := by rw [norm_pow, Complex.norm_I, one_pow]
  have h1 : ‖((c : ℂ) + (s : ℂ) * Complex.I) * Complex.I ^ q / 2 ^ 90 - ex θ‖ ≤ (2050 : ℕ) * u100 := by
    rw [hθ, ex_quad, show ((c : ℂ) + (s : ℂ) * Complex.I) * Complex.I ^ q / 2 ^ 90 - ex φ * Complex.I ^ q =
      (((c : ℂ) + (s : ℂ) * Complex.I) / 2 ^ 90 - ex φ) * Complex.I ^ q by ring, norm_mul, hI, mul_one]
    exact h
  have hcj : ex (-θ) = (starRingEnd ℂ) (ex θ) := by
    unfold ex
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  refine ⟨⟨_, ((Cx.nat c).add ((Cx.nat s).mul Cx.X)).mm (Cx.X.pow q), h1⟩, ⟨_, ((Cx.nat c).add ((Cx.nat s).mul Cx.Y)).mm (Cx.Y.pow q), ?_⟩⟩
  have e : ((c : ℂ) + (s : ℂ) * (-Complex.I)) * (-Complex.I) ^ q / 2 ^ 90 - ex (-θ) =
      (starRingEnd ℂ) (((c : ℂ) + (s : ℂ) * Complex.I) * Complex.I ^ q / 2 ^ 90 - ex θ) := by
    rw [hcj]
    simp only [map_sub, map_div₀, map_mul, map_add, map_pow, Complex.conj_I, Complex.conj_ofNat, Complex.conj_natCast]
  rw [e, Complex.norm_conj]
  exact h1

/- ### The node -/

theorem mm_le (x y : ℕ) : mm x y ≤ rM := (mm_lt x y).le

theorem two_X_le : Nat.mul 2 rX ≤ rM := by
  have h := rX_pos
  have h2 : 2 ≤ rX := by
    rw [rX_eq]
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ 1800 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  rw [rM_eq]
  exact (Nat.mul_le_mul_right _ h2).trans (Nat.le_succ _)

theorem W_ap {v w : ℕ} {θ : ℝ} (hv : Ax v 90 (ex θ) 2050) (hw : Ax w 90 (ex (-θ)) 2050) (hwM : w ≤ rM) :
    Ax (Nat.shiftLeft (mm (Nat.add v (Nat.sub rM w)) (Nat.sub rM (Nat.mul 2 rX))) 1461) 1551 ((4 * Real.sin θ : ℝ) : ℂ) 9000 := by
  obtain ⟨a, a1, a2⟩ := hv
  obtain ⟨b, b1, b2⟩ := hw
  have h1 : Ax (mm (Nat.add v (Nat.sub rM w)) (Nat.sub rM (Nat.mul 2 rX))) 90 ((4 * Real.sin θ : ℝ) : ℂ) 9000 := by
    refine ⟨_, (a1.add (b1.neg hwM)).mm (((Cx.nat 2).mul Cx.X).neg two_X_le), ?_⟩
    have e : (a + -b) * -(((2 : ℕ) : ℂ) * Complex.I) / 2 ^ 90 - ((4 * Real.sin θ : ℝ) : ℂ) = ((a / 2 ^ 90 - ex θ) - (b / 2 ^ 90 - ex (-θ))) * (-(2 * Complex.I)) := by
      rw [ex_parts, ex_parts, Real.cos_neg, Real.sin_neg]
      push_cast
      have := Complex.I_mul_I
      linear_combination (-4 * Complex.sin θ) * this
    have hn : ‖-(2 * Complex.I)‖ = 2 := by rw [norm_neg, norm_mul, Complex.norm_I, mul_one]; norm_num
    rw [e, norm_mul, hn]
    have := norm_sub_le (a / 2 ^ 90 - ex θ) (b / 2 ^ 90 - ex (-θ))
    have hu := u100_pos
    push_cast at a2 b2 ⊢
    linarith
  exact h1.shl 1461

theorem T_ap {m : ℕ} {S : ℝ} (hm : Near m |S|) : abs (((Nat.shiftLeft (Nat.mul 3 m) 1461 : ℕ) : ℝ) / 2 ^ 1551 - 3 * |S|) ≤ 4000 * u100 := by
  have e : (Nat.shiftLeft (Nat.mul 3 m) 1461 : ℕ) = 3 * m * 2 ^ 1461 := Nat.shiftLeft_eq _ _
  have e2 : (2 : ℝ) ^ 1551 = 2 ^ 90 * 2 ^ 1461 := by rw [← pow_add]
  have h0 : (2 : ℝ) ^ 1461 ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [e, e2, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_mul_right _ _ h0]
  push_cast
  have h1 : 3 * (m : ℝ) / 2 ^ 90 - 3 * |S| = 3 * ((m : ℝ) / 2 ^ 90 - |S|) := by ring
  rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  unfold Near at hm
  have hu := u100_pos
  linarith

theorem ok_ap {m : ℕ} {S : ℝ} (hm : Near m |S|) (h : Nat.ble (Nat.pow 2 77) m = true) : 1 / 2 ^ 14 ≤ |S| := by
  have h1 : 2 ^ 77 ≤ m := Nat.le_of_ble_eq_true h
  have h2 : (2 : ℝ) ^ 77 ≤ m := by exact_mod_cast h1
  have h3 : (2 : ℝ) ^ 77 / 2 ^ 90 ≤ (m : ℝ) / 2 ^ 90 := by gcongr
  have h4 := (abs_le.1 hm).2
  have h5 : (2 : ℝ) ^ 77 / 2 ^ 90 - 1025 * u100 ≥ 1 / 2 ^ 14 := by unfold u100; norm_num
  linarith

theorem nodeQ_ok {c s q c3 s3 q3 : ℕ} {φ φ3 β : ℝ} (hc : Near c (Real.cos φ)) (hs : Near s (Real.sin φ)) (hq : q < 4) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ π / 2)
    (hβ : β = φ + q * (π / 2)) (hc3 : Near c3 (Real.cos φ3)) (hs3 : Near s3 (Real.sin φ3)) (hq3 : q3 < 4) (h30 : 0 ≤ φ3) (h31 : φ3 ≤ π / 2) (m : ℕ)
    (hβ3 : 3 * β = φ3 + q3 * (π / 2) + m * (2 * π)) : NodeOK (nodeQ c s q c3 s3 q3) β := by
  have hp := Real.pi_pos
  have c0 : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hφ1⟩
  have s0 : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith)
  have c1 := Real.cos_le_one φ
  have s1 := Real.sin_le_one φ
  have c30 : 0 ≤ Real.cos φ3 := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h31⟩
  have s30 : 0 ≤ Real.sin φ3 := Real.sin_nonneg_of_nonneg_of_le_pi h30 (by linarith)
  -- `A` and `B`
  have hκ0 : 0 ≤ 2 * π / √3 := by positivity
  have hA : Ax (sel (Nat.beq (Nat.div (Nat.succ q) 2) 1) (toP (expCS (Nat.shiftRight (Nat.mul ckA2 (sel (Nat.beq (Nat.mod q 2) 1) c s)) 90)))
      (toN (expCS (Nat.shiftRight (Nat.mul ckA2 (sel (Nat.beq (Nat.mod q 2) 1) c s)) 90)))) 90 (ex (2 * π * Real.cos β)) 21000 := by
    rw [hβ]
    rcases trig_quad φ q hq with ⟨rfl, e, -⟩ | ⟨rfl, e, -⟩ | ⟨rfl, e, -⟩ | ⟨rfl, e, -⟩
    · exact (sel_ap (b := false) pi_near (by linarith) le_rfl hc c0 c1 (by rw [e]; rfl)).1
    · exact (sel_ap (b := true) pi_near (by linarith) le_rfl hs s0 s1 (by rw [e]; rfl)).1
    · exact (sel_ap (b := true) pi_near (by linarith) le_rfl hc c0 c1 (by rw [e]; rfl)).1
    · exact (sel_ap (b := false) pi_near (by linarith) le_rfl hs s0 s1 (by rw [e]; rfl)).1
  have hB : Ax (sel (Nat.ble 2 q) (toP (expCS (Nat.shiftRight (Nat.mul ckB2 (sel (Nat.beq (Nat.mod q 2) 1) s c)) 90)))
      (toN (expCS (Nat.shiftRight (Nat.mul ckB2 (sel (Nat.beq (Nat.mod q 2) 1) s c)) 90)))) 90 (ex (2 * π / √3 * Real.sin β)) 21000 ∧
      Ax (sel (Nat.ble 2 q) (toN (expCS (Nat.shiftRight (Nat.mul ckB2 (sel (Nat.beq (Nat.mod q 2) 1) s c)) 90)))
      (toP (expCS (Nat.shiftRight (Nat.mul ckB2 (sel (Nat.beq (Nat.mod q 2) 1) s c)) 90)))) 90 (ex (-(2 * π / √3 * Real.sin β))) 21000 := by
    rw [hβ]
    rcases trig_quad φ q hq with ⟨rfl, -, e⟩ | ⟨rfl, -, e⟩ | ⟨rfl, -, e⟩ | ⟨rfl, -, e⟩
    · exact sel_ap (b := false) kB_near hκ0 kappa_le hs s0 s1 (by rw [e]; rfl)
    · exact sel_ap (b := false) kB_near hκ0 kappa_le hc c0 c1 (by rw [e]; rfl)
    · exact sel_ap (b := true) kB_near hκ0 kappa_le hs s0 s1 (by rw [e]; rfl)
    · exact sel_ap (b := true) kB_near hκ0 kappa_le hc c0 c1 (by rw [e]; rfl)
  -- `u`
  have hper : ex (3 * β) = ex (φ3 + q3 * (π / 2)) := by
    rw [hβ3, ← ex_mul]
    have : ex ((m : ℝ) * (2 * π)) = 1 := by
      rw [ex, show (((m : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I = (m : ℂ) * (2 * π * Complex.I) by push_cast; ring]
      exact Complex.exp_nat_mul_two_pi_mul_I m
    rw [this, mul_one]
  have hsin : Real.sin (3 * β) = Real.sin (φ3 + q3 * (π / 2)) := by rw [hβ3, Real.sin_add_nat_mul_two_pi]
  obtain ⟨hv, hw⟩ := vw_ap hc3 hs3 hper
  have hwM := mm_le (Nat.add c3 (Nat.mul s3 rY)) (Nat.pow rY q3)
  have hm : Near (sel (Nat.beq (Nat.mod q3 2) 1) s3 c3) |Real.sin (3 * β)| := by
    rw [hsin]
    rcases trig_quad φ3 q3 hq3 with ⟨rfl, -, e⟩ | ⟨rfl, -, e⟩ | ⟨rfl, -, e⟩ | ⟨rfl, -, e⟩
    · rw [e, abs_of_nonneg s30]; exact hs3
    · rw [e, abs_of_nonneg c30]; exact hc3
    · rw [e, abs_neg, abs_of_nonneg s30]; exact hs3
    · rw [e, abs_neg, abs_of_nonneg c30]; exact hc3
  have v2 := hv.mex hv (by norm_num) (by norm_num) (show 3 * β + 3 * β = 3 * β * 2 by ring)
  have v4 := v2.mex v2 (by norm_num) (by norm_num) (show 3 * β * 2 + 3 * β * 2 = 3 * β * 4 by ring)
  have w2 := hw.mex hw (by norm_num) (by norm_num) (show -(3 * β) + -(3 * β) = 3 * β * (-2) by ring)
  have w4 := w2.mex w2 (by norm_num) (by norm_num) (show 3 * β * (-2) + 3 * β * (-2) = 3 * β * (-4) by ring)
  exact {
    A := powA_ap hA
    B := listB_ap hB.1 hB.2
    u0 := ((w4.mex w2 (by norm_num) (by norm_num) rfl).mex hw (by norm_num) (by norm_num) (by ring)).mono (by norm_num)
    u1 := ((w4.mex hw (by norm_num) (by norm_num) (by ring)).shl 180).mono (by norm_num)
    u2 := ((w2.mex hw (by norm_num) (by norm_num) (by ring)).shl 360).mono (by norm_num)
    u3 := ((hw.shl 540).congr (by congr 1; ring)).mono (by norm_num)
    u4 := ((hv.shl 540).congr (by congr 1; ring)).mono (by norm_num)
    u5 := ((v2.mex hv (by norm_num) (by norm_num) (by ring)).shl 360).mono (by norm_num)
    u6 := ((v4.mex hv (by norm_num) (by norm_num) (by ring)).shl 180).mono (by norm_num)
    u7 := ((v4.mex v2 (by norm_num) (by norm_num) rfl).mex hv (by norm_num) (by norm_num) (by ring)).mono (by norm_num)
    W := W_ap hv hw hwM
    T := T_ap hm
    ok := fun h => ok_ap hm h }

/-- From the scale `2^160` to `2^90`. -/
theorem near_of {m : ℕ} {x : ℝ} (h : |(m : ℝ) * uu - x| ≤ 512 * uu) : Near (Nat.shiftRight m 70) x := by
  have e : (Nat.shiftRight m 70 : ℕ) = m / 2 ^ 70 := Nat.shiftRight_eq_div_pow _ _
  unfold Near
  rw [e]
  have k1 := Nat.div_mul_le_self m (2 ^ 70)
  have k2 := Nat.lt_div_mul_add (a := m) (b := 2 ^ 70) (by positivity)
  have c1 : ((m / 2 ^ 70 : ℕ) : ℝ) * 2 ^ 70 ≤ (m : ℝ) := by exact_mod_cast k1
  have c2 : (m : ℝ) < ((m / 2 ^ 70 : ℕ) : ℝ) * 2 ^ 70 + 2 ^ 70 := by exact_mod_cast k2
  generalize ((m / 2 ^ 70 : ℕ) : ℝ) = N at *
  have h1 := abs_le.1 h
  unfold uu at h1
  unfold u100
  have e2 : (m : ℝ) * (1 / 2 ^ 160) = m / 2 ^ 70 / 2 ^ 90 := by rw [div_div, ← pow_add]; ring
  rw [e2] at h1
  have d1 : N ≤ m / 2 ^ 70 := by rw [le_div_iff₀ (by positivity)]; exact c1
  have d2 : (m : ℝ) / 2 ^ 70 ≤ N + 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have d3 : N / 2 ^ 90 ≤ m / 2 ^ 70 / 2 ^ 90 := by gcongr
  have d4 : (m : ℝ) / 2 ^ 70 / 2 ^ 90 ≤ (N + 1) / 2 ^ 90 := by gcongr
  rw [add_div] at d4
  have g1 : (1 : ℝ) / 2 ^ 90 + 512 * (1 / 2 ^ 160) ≤ 1025 * (1 / 2 ^ 100) := by norm_num
  have g0 : (0 : ℝ) < 1 / 2 ^ 90 := by positivity
  generalize (512 : ℝ) * (1 / 2 ^ 160) = E1 at *
  generalize (1025 : ℝ) * (1 / 2 ^ 100) = E2 at *
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2]

/-- **The numbers of a node.** -/
theorem nodeX_ok {L x : ℕ} (hL : L ≤ 62) (hx : x < 12 * 2 ^ L) : NodeOK (nodeX L x) (2 * π * x / (12 * 2 ^ L : ℕ)) := by
  have hQ : 0 < 3 * 2 ^ L := by positivity
  have hp := Real.pi_pos
  have h2 : (0 : ℝ) < 2 ^ L := by positivity
  have red : ∀ z : ℕ, z < 12 * 2 ^ L → Near (Nat.shiftRight (csGo (tabAt L) (z % (3 * 2 ^ L))).c 70) (Real.cos (π / 6 * ((z % (3 * 2 ^ L) : ℕ) / 2 ^ L))) ∧
      Near (Nat.shiftRight (csGo (tabAt L) (z % (3 * 2 ^ L))).s 70) (Real.sin (π / 6 * ((z % (3 * 2 ^ L) : ℕ) / 2 ^ L))) ∧ z / (3 * 2 ^ L) < 4 ∧
      0 ≤ π / 6 * ((z % (3 * 2 ^ L) : ℕ) / 2 ^ L : ℝ) ∧ π / 6 * ((z % (3 * 2 ^ L) : ℕ) / 2 ^ L : ℝ) ≤ π / 2 ∧
      π / 6 * ((z : ℝ) / 2 ^ L) = π / 6 * ((z % (3 * 2 ^ L) : ℕ) / 2 ^ L) + ((z / (3 * 2 ^ L) : ℕ) : ℝ) * (π / 2) := by
    intro z hz
    have hlt := (Nat.mod_lt z hQ).le
    have h3 := parts_of_norm (csAt_err hL hlt)
    refine ⟨near_of h3.1, near_of h3.2, ?_, by positivity, ?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hQ]; omega
    · have h4 : ((z % (3 * 2 ^ L) : ℕ) : ℝ) / 2 ^ L ≤ 3 := by
        rw [div_le_iff₀ h2]
        exact_mod_cast hlt
      nlinarith
    · have h5 : (z : ℝ) = ((z % (3 * 2 ^ L) : ℕ) : ℝ) + 3 * 2 ^ L * ((z / (3 * 2 ^ L) : ℕ) : ℝ) := by exact_mod_cast (Nat.mod_add_div z (3 * 2 ^ L)).symm
      generalize ((z % (3 * 2 ^ L) : ℕ) : ℝ) = a at *
      generalize ((z / (3 * 2 ^ L) : ℕ) : ℝ) = b at *
      rw [h5]
      field_simp
      ring
  have hN : 0 < 12 * 2 ^ L := by positivity
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := red x hx
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := red (3 * x % (12 * 2 ^ L)) (Nat.mod_lt _ hN)
  have eβ : 2 * π * (x : ℝ) / ((12 * 2 ^ L : ℕ) : ℝ) = π / 6 * ((x : ℝ) / 2 ^ L) := by
    push_cast
    field_simp
    ring
  rw [eβ]
  refine nodeQ_ok a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 (3 * x / (12 * 2 ^ L)) ?_
  show 3 * (π / 6 * ((x : ℝ) / 2 ^ L)) = π / 6 * (((3 * x % (12 * 2 ^ L) % (3 * 2 ^ L) : ℕ) : ℝ) / 2 ^ L) +
    ((3 * x % (12 * 2 ^ L) / (3 * 2 ^ L) : ℕ) : ℝ) * (π / 2) + ((3 * x / (12 * 2 ^ L) : ℕ) : ℝ) * (2 * π)
  rw [← b6]
  have h5 : 3 * (x : ℝ) = ((3 * x % (12 * 2 ^ L) : ℕ) : ℝ) + 12 * 2 ^ L * ((3 * x / (12 * 2 ^ L) : ℕ) : ℝ) := by exact_mod_cast (Nat.mod_add_div (3 * x) (12 * 2 ^ L)).symm
  generalize ((3 * x % (12 * 2 ^ L) : ℕ) : ℝ) = a at *
  generalize ((3 * x / (12 * 2 ^ L) : ℕ) : ℝ) = b at *
  have h6 : (x : ℝ) = (a + 12 * 2 ^ L * b) / 3 := by linarith
  rw [h6]
  field_simp
  ring

end

end E99Hoop.PairCert.CT
