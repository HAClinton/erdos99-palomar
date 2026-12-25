module

public import E99Hoop.Cert.ESeries

@[expose] public section

/-!
# Five doublings with rounding: the errors, by interval arithmetic on 227 cells (push PAIRCERT, helper C)

`c' = 1 - 2 s²`, `s' = 2 s c` with rounded products, five times, from `cos y`, `sin y` with the errors of Horner's scheme. The errors `A`, `B` of the two parts obey
`A' = -4 sin y·B - 2 B²/S + r`, `B' = 2 (cos y·B + sin y·A) + 2 A B/S + r'`. Along the five steps the coefficients of the two first errors are followed with their signs, in
intervals, for `y` in a cell `[i/250, (i+1)/250]`; the rest in absolute value. `chain`: the errors of the steps 3, 4, 5 are at most 270, 800, 1740 units, for `y ≤ 0.786` at most
70, 235, 620.
-/

open Real

set_option autoImplicit false
set_option maxRecDepth 10000

namespace E99Hoop.PairCert.Tab

/-- An interval of numbers in units of `2^-20`. -/
structure Iv where
  lo : ℤ
  hi : ℤ

/-- The unit of the intervals. -/
def Dn : ℤ := 1048576

/-- Rounded up. -/
def ce (p q : ℤ) : ℤ := -((-p) / q)

theorem fl_le {p q : ℤ} (hq : 0 < q) : ((p / q : ℤ) : ℝ) ≤ (p : ℝ) / q := by
  rw [le_div_iff₀ (by exact_mod_cast hq)]
  exact_mod_cast Int.ediv_mul_le p hq.ne'

theorem le_ce {p q : ℤ} (hq : 0 < q) : (p : ℝ) / q ≤ (ce p q : ℝ) := by
  have := fl_le (p := -p) hq
  unfold ce; push_cast at this ⊢
  rw [neg_div] at this; linarith

namespace Iv

/-- `x` lies in the interval. -/
def Has (I : Iv) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x * 1048576 ∧ x * 1048576 ≤ I.hi

def mul (x y : Iv) : Iv :=
  ⟨min (min (x.lo * y.lo) (x.lo * y.hi)) (min (x.hi * y.lo) (x.hi * y.hi)) / Dn, ce (max (max (x.lo * y.lo) (x.lo * y.hi)) (max (x.hi * y.lo) (x.hi * y.hi))) Dn⟩
def add (x y : Iv) : Iv := ⟨x.lo + y.lo, x.hi + y.hi⟩
def neg4 (x : Iv) : Iv := ⟨-4 * x.hi, -4 * x.lo⟩
def dbl (x : Iv) : Iv := ⟨2 * x.lo, 2 * x.hi⟩
/-- `1 - 2 x` -/
def cos2 (x : Iv) : Iv := ⟨Dn - 2 * x.hi, Dn - 2 * x.lo⟩
def clamp (x : Iv) : Iv := ⟨max x.lo (-Dn), min x.hi Dn⟩
/-- The greatest absolute value. -/
def mag (x : Iv) : ℤ := max (-x.lo) x.hi

theorem mul_corner {a b c d x y : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) (h3 : c ≤ y) (h4 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧ x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  constructor
  · rcases le_total 0 y with hy | hy
    · have e1 : a * y ≤ x * y := mul_le_mul_of_nonneg_right h1 hy
      refine le_trans (le_trans (min_le_left _ _) ?_) e1
      rcases le_total 0 a with ha | ha
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h3 ha)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left h4 ha)
    · have e1 : b * y ≤ x * y := mul_le_mul_of_nonpos_right h2 hy
      refine le_trans (le_trans (min_le_right _ _) ?_) e1
      rcases le_total 0 b with ha | ha
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h3 ha)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left h4 ha)
  · rcases le_total 0 y with hy | hy
    · have e1 : x * y ≤ b * y := mul_le_mul_of_nonneg_right h2 hy
      refine e1.trans (le_trans ?_ (le_max_right _ _))
      rcases le_total 0 b with ha | ha
      · exact (mul_le_mul_of_nonneg_left h4 ha).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_left h3 ha).trans (le_max_left _ _)
    · have e1 : x * y ≤ a * y := mul_le_mul_of_nonpos_right h1 hy
      refine e1.trans (le_trans ?_ (le_max_left _ _))
      rcases le_total 0 a with ha | ha
      · exact (mul_le_mul_of_nonneg_left h4 ha).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_left h3 ha).trans (le_max_left _ _)

theorem Has.mul {I J : Iv} {x y : ℝ} (h : I.Has x) (h' : J.Has y) : (I.mul J).Has (x * y) := by
  obtain ⟨l, r⟩ := mul_corner h.1 h.2 h'.1 h'.2
  have hD : (0 : ℤ) < Dn := by norm_num [Dn]
  constructor
  · refine le_trans (fl_le hD) ?_
    rw [div_le_iff₀ (by exact_mod_cast hD)]
    simp only [Dn]; push_cast
    refine l.trans (le_of_eq (by ring))
  · refine le_trans ?_ (le_ce hD)
    rw [le_div_iff₀ (by exact_mod_cast hD)]
    simp only [Dn]; push_cast
    refine le_trans (le_of_eq (by ring)) r

theorem Has.add {I J : Iv} {x y : ℝ} (h : I.Has x) (h' : J.Has y) : (I.add J).Has (x + y) := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨h3, h4⟩ := h'
  constructor <;> · simp only [Iv.add]; push_cast; linarith

theorem Has.neg4 {I : Iv} {x : ℝ} (h : I.Has x) : I.neg4.Has (-4 * x) := by
  obtain ⟨h1, h2⟩ := h
  constructor <;> · simp only [Iv.neg4]; push_cast; linarith

theorem Has.dbl {I : Iv} {x : ℝ} (h : I.Has x) : I.dbl.Has (2 * x) := by
  obtain ⟨h1, h2⟩ := h
  constructor <;> · simp only [Iv.dbl]; push_cast; linarith

theorem Has.cos2 {I : Iv} {x : ℝ} (h : I.Has x) : I.cos2.Has (1 - 2 * x) := by
  obtain ⟨h1, h2⟩ := h
  constructor <;> · simp only [Iv.cos2, Dn]; push_cast; linarith

theorem Has.clamp {I : Iv} {x : ℝ} (h : I.Has x) (hx : |x| ≤ 1) : I.clamp.Has x := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := abs_le.1 hx
  constructor
  · simp only [Iv.clamp, Dn]; push_cast; exact max_le h1 (by linarith)
  · simp only [Iv.clamp, Dn]; push_cast; exact le_min h2 (by linarith)

theorem Has.mag {I : Iv} {x : ℝ} (h : I.Has x) : |x| * 1048576 ≤ I.mag := by
  obtain ⟨h1, h2⟩ := h
  have e : |x| * 1048576 = |x * 1048576| := by rw [abs_mul]; norm_num
  rw [e, abs_le]
  simp only [Iv.mag]; push_cast
  constructor
  · have := le_max_left (-(I.lo : ℝ)) (I.hi : ℝ); linarith
  · exact h2.trans (le_max_right _ _)

/-- A product with a bounded number. -/
theorem Has.mul_bd {I : Iv} {x e : ℝ} {E : ℤ} (h : I.Has x) (he : |e| * 1048576 ≤ E) : |x * e| * 1048576 ≤ (I.mag * E : ℤ) / 1048576 := by
  have h1 := h.mag
  have h2 : (|x| * 1048576) * (|e| * 1048576) ≤ (I.mag : ℝ) * E :=
    mul_le_mul h1 he (by positivity) (le_trans (by positivity) h1)
  rw [abs_mul, le_div_iff₀ (by norm_num)]
  push_cast; linarith

end Iv

/-- The state after some doublings. -/
structure St where
  s : Iv
  c : Iv
  a1 : Iv
  b1 : Iv
  a2 : Iv
  b2 : Iv
  ra : ℤ
  rb : ℤ

/-- One doubling; `1153434 = ⌈1.1·2^20⌉`. -/
def St.step (x : St) : St :=
  { s := (x.s.mul x.c).dbl.clamp
    c := (x.s.mul x.s).cos2.clamp
    a1 := (x.s.mul x.b1).neg4
    b1 := ((x.c.mul x.b1).add (x.s.mul x.a1)).dbl
    a2 := (x.s.mul x.b2).neg4
    b2 := ((x.c.mul x.b2).add (x.s.mul x.a2)).dbl
    ra := 4 * ce (x.s.mag * x.rb) Dn + 1153434
    rb := 2 * (ce (x.c.mag * x.rb) Dn + ce (x.s.mag * x.ra) Dn) + 1153434 }

/-- Bounds of the two errors. -/
def St.A (x : St) (ec es : ℤ) : ℤ := ce (x.a1.mag * ec + x.a2.mag * es) Dn + x.ra
def St.B (x : St) (ec es : ℤ) : ℤ := ce (x.b1.mag * ec + x.b2.mag * es) Dn + x.rb

/-- What the state says about the errors `A`, `B` at the angle `y`, when the first errors were `α`, `β`. -/
def St.Inv (x : St) (α β y A B : ℝ) : Prop :=
  x.s.Has (Real.sin y) ∧ x.c.Has (Real.cos y) ∧ ∃ p1 q1 p2 q2 : ℝ, x.a1.Has p1 ∧ x.b1.Has q1 ∧ x.a2.Has p2 ∧ x.b2.Has q2 ∧
    |A - (p1 * α + p2 * β)| * 1048576 ≤ x.ra ∧ |B - (q1 * α + q2 * β)| * 1048576 ≤ x.rb

theorem le_ceD {x : ℝ} {p : ℤ} (h : x ≤ (p : ℝ) / 1048576) : x ≤ (ce p Dn : ℝ) := by
  have := le_ce (p := p) (q := Dn) (by norm_num [Dn])
  simp only [Dn] at this ⊢; push_cast at this; exact h.trans this

theorem St.Inv.step {x : St} {α β y A B A' B' S : ℝ} (h : x.Inv α β y A B) (hS : 2 ^ 24 ≤ S) (hA : |A| ≤ 900) (hB : |B| ≤ 900)
    (h1 : |A' - (-4 * Real.sin y * B - 2 * B ^ 2 / S)| ≤ 1) (h2 : |B' - (2 * (Real.cos y * B + Real.sin y * A) + 2 * (A * B) / S)| ≤ 1) :
    x.step.Inv α β (2 * y) A' B' := by
  obtain ⟨hs, hc, p1, q1, p2, q2, g1, g2, g3, g4, r1, r2⟩ := h
  have S0 : 0 < S := lt_of_lt_of_le (by norm_num) hS
  have u1 : |2 * B ^ 2 / S| ≤ 98 / 1000 := by
    rw [abs_div, abs_of_pos S0, div_le_iff₀ S0]
    have : B ^ 2 ≤ 900 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hB 2
    rw [abs_of_nonneg (by positivity)]; nlinarith
  have u2 : |2 * (A * B) / S| ≤ 98 / 1000 := by
    rw [abs_div, abs_of_pos S0, div_le_iff₀ S0, abs_mul, abs_mul, abs_two]
    have : |A| * |B| ≤ 900 * 900 := mul_le_mul hA hB (abs_nonneg _) (by norm_num)
    nlinarith
  refine ⟨?_, ?_, -4 * (Real.sin y * q1), 2 * (Real.cos y * q1 + Real.sin y * p1), -4 * (Real.sin y * q2), 2 * (Real.cos y * q2 + Real.sin y * p2),
    (hs.mul g2).neg4, ((hc.mul g2).add (hs.mul g1)).dbl, (hs.mul g4).neg4, ((hc.mul g4).add (hs.mul g3)).dbl, ?_, ?_⟩
  · have : Real.sin (2 * y) = 2 * (Real.sin y * Real.cos y) := by rw [Real.sin_two_mul]; ring
    rw [this]
    exact (hs.mul hc).dbl.clamp (by rw [← this]; exact Real.abs_sin_le_one _)
  · have : Real.cos (2 * y) = 1 - 2 * (Real.sin y * Real.sin y) := by rw [Real.cos_two_mul, Real.cos_sq']; ring
    rw [this]
    exact (hs.mul hs).cos2.clamp (by rw [← this]; exact Real.abs_cos_le_one _)
  · have k := le_ceD (hs.mul_bd r2)
    set z : ℝ := B - (q1 * α + q2 * β)
    have e : A' - (-4 * (Real.sin y * q1) * α + -4 * (Real.sin y * q2) * β) =
        (A' - (-4 * Real.sin y * B - 2 * B ^ 2 / S)) - 4 * (Real.sin y * z) - 2 * B ^ 2 / S := by simp only [z]; ring
    have : |A' - (-4 * (Real.sin y * q1) * α + -4 * (Real.sin y * q2) * β)| ≤ 1 + 4 * |Real.sin y * z| + 98 / 1000 := by
      rw [e]
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 ?_)) u1)
      rw [abs_mul]; norm_num
    simp only [St.step]; push_cast; linarith
  · have k1 := le_ceD (hc.mul_bd r2)
    have k2 := le_ceD (hs.mul_bd r1)
    set z : ℝ := B - (q1 * α + q2 * β)
    set t : ℝ := A - (p1 * α + p2 * β)
    have e : B' - (2 * (Real.cos y * q1 + Real.sin y * p1) * α + 2 * (Real.cos y * q2 + Real.sin y * p2) * β) =
        (B' - (2 * (Real.cos y * B + Real.sin y * A) + 2 * (A * B) / S)) + 2 * (Real.cos y * z + Real.sin y * t) + 2 * (A * B) / S := by simp only [z, t]; ring
    have : |B' - (2 * (Real.cos y * q1 + Real.sin y * p1) * α + 2 * (Real.cos y * q2 + Real.sin y * p2) * β)| ≤
        1 + 2 * (|Real.cos y * z| + |Real.sin y * t|) + 98 / 1000 := by
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h2 ?_)) u2)
      rw [abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    simp only [St.step]; push_cast; linarith

theorem St.Inv.bd {x : St} {α β y A B : ℝ} {ec es : ℤ} (h : x.Inv α β y A B) (hα : |α| * 1048576 ≤ ec) (hβ : |β| * 1048576 ≤ es) :
    |A| * 1048576 ≤ x.A ec es ∧ |B| * 1048576 ≤ x.B ec es := by
  obtain ⟨-, -, p1, q1, p2, q2, g1, g2, g3, g4, r1, r2⟩ := h
  have main : ∀ {I J : Iv} {p q Z : ℝ} {r : ℤ}, I.Has p → J.Has q → |Z - (p * α + q * β)| * 1048576 ≤ r →
      |Z| * 1048576 ≤ (ce (I.mag * ec + J.mag * es) Dn + r : ℤ) := by
    intro I J p q Z r hp hq hr
    have k1 := hp.mul_bd hα
    have k2 := hq.mul_bd hβ
    have k3 := le_ceD (x := |p * α| * 1048576 + |q * β| * 1048576) (p := I.mag * ec + J.mag * es) (by push_cast at k1 k2 ⊢; linarith)
    have k4 : |Z| ≤ |Z - (p * α + q * β)| + (|p * α| + |q * β|) := by
      have : Z = (Z - (p * α + q * β)) + (p * α + q * β) := by ring
      calc |Z| = |(Z - (p * α + q * β)) + (p * α + q * β)| := by rw [← this]
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    push_cast; linarith
  exact ⟨main g1 g3 r1, main g2 g4 r2⟩

/- ### The first state of a cell -/

def cosN (x e : ℤ) : ℤ := Dn * (40320 * 250 ^ 8 - 20160 * x ^ 2 * 250 ^ 6 + 1680 * x ^ 4 * 250 ^ 4 - 56 * x ^ 6 * 250 ^ 2 + e * x ^ 8)
def sinN (x e : ℤ) : ℤ := Dn * (362880 * x * 250 ^ 8 - 60480 * x ^ 3 * 250 ^ 6 + 3024 * x ^ 5 * 250 ^ 4 - 72 * x ^ 7 * 250 ^ 2 + e * x ^ 9)

/-- The cell `[i/250, (i+1)/250]`. -/
def St.init (i : ℤ) : St :=
  { s := ⟨sinN i (-1) / (362880 * 250 ^ 9), ce (sinN (i + 1) 1) (362880 * 250 ^ 9)⟩
    c := ⟨cosN (i + 1) (-1) / (40320 * 250 ^ 8), ce (cosN i 1) (40320 * 250 ^ 8)⟩
    a1 := ⟨Dn, Dn⟩
    b1 := ⟨0, 0⟩
    a2 := ⟨0, 0⟩
    b2 := ⟨Dn, Dn⟩
    ra := 0
    rb := 0 }

/-- `1.535 τ/(1 - τ)`, `τ = ((i+1)/250)²` -/
def tE (i : ℤ) : ℤ := ce (Dn * 1535 * (i + 1) ^ 2) (1000 * (250 ^ 2 - (i + 1) ^ 2))
def ecI (i : ℤ) : ℤ := ce (Dn * 276) 100 + tE i
def esI (i : ℤ) : ℤ := ce ((i + 1) * (ce (Dn * 159) 100 + tE i)) 250 + ce (6 * Dn) 10

theorem cos_encl {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 - x ^ 8 / 40320 ≤ Real.cos x ∧
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h := cos_taylor 4 x
  rw [abs_of_nonneg hx] at h
  have e : cosT 4 x = 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 := by
    simp only [cosT, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [Nat.factorial]; ring
  rw [e, show (Nat.factorial (2 * 4) : ℝ) = 40320 by norm_num [Nat.factorial], abs_le] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2]

theorem sin_encl {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 - x ^ 9 / 362880 ≤ Real.sin x ∧
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have h := sin_taylor 4 x
  rw [abs_of_nonneg hx] at h
  have e : sinT 4 x = x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 := by
    simp only [sinT, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [Nat.factorial]; ring
  rw [e, show (Nat.factorial (2 * 4 + 1) : ℝ) = 362880 by norm_num [Nat.factorial], abs_le] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2]

theorem cosN_eq (x e : ℤ) : ((cosN x e : ℤ) : ℝ) / ((40320 * 250 ^ 8 : ℤ) : ℝ) =
    (1 - (x / 250 : ℝ) ^ 2 / 2 + (x / 250 : ℝ) ^ 4 / 24 - (x / 250 : ℝ) ^ 6 / 720 + e * ((x / 250 : ℝ) ^ 8 / 40320)) * 1048576 := by
  unfold cosN Dn; push_cast; ring
theorem sinN_eq (x e : ℤ) : ((sinN x e : ℤ) : ℝ) / ((362880 * 250 ^ 9 : ℤ) : ℝ) =
    ((x / 250 : ℝ) - (x / 250 : ℝ) ^ 3 / 6 + (x / 250 : ℝ) ^ 5 / 120 - (x / 250 : ℝ) ^ 7 / 5040 + e * ((x / 250 : ℝ) ^ 9 / 362880)) * 1048576 := by
  unfold sinN Dn; push_cast; ring

theorem init_inv {i : ℕ} (hi : i < 227) {y : ℝ} (h1 : (i : ℝ) / 250 ≤ y) (h2 : y ≤ ((i : ℝ) + 1) / 250) (α β : ℝ) : (St.init i).Inv α β y α β := by
  have i0 : (0 : ℝ) ≤ (i : ℝ) / 250 := by positivity
  have i1 : ((i : ℝ) + 1) / 250 ≤ 1 := by
    have : (i : ℝ) + 1 ≤ 227 := by exact_mod_cast hi
    linarith
  have pi3 := Real.pi_gt_three
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, 1, 0, 0, 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (fl_le (by norm_num)).trans ?_
    rw [sinN_eq]
    have m : Real.sin ((i : ℝ) / 250) ≤ Real.sin y := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h1
    have := (sin_encl i0).1
    push_cast; nlinarith
  · refine le_trans ?_ (le_ce (by norm_num))
    rw [sinN_eq]
    have m : Real.sin y ≤ Real.sin (((i : ℝ) + 1) / 250) := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h2
    have := (sin_encl (i0.trans (h1.trans h2))).2
    push_cast; nlinarith
  · refine (fl_le (by norm_num)).trans ?_
    rw [cosN_eq]
    have m : Real.cos (((i : ℝ) + 1) / 250) ≤ Real.cos y := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h2
    have := (cos_encl (i0.trans (h1.trans h2))).1
    push_cast; nlinarith
  · refine le_trans ?_ (le_ce (by norm_num))
    rw [cosN_eq]
    have m : Real.cos y ≤ Real.cos ((i : ℝ) / 250) := Real.cos_le_cos_of_nonneg_of_le_pi i0 (by linarith) h1
    have := (cos_encl i0).2
    push_cast; nlinarith
  · simp [St.init, Iv.Has, Dn]
  · simp [St.init, Iv.Has]
  · simp [St.init, Iv.Has]
  · simp [St.init, Iv.Has, Dn]
  · simp [St.init]
  · simp [St.init]

theorem aux_q {z : ℤ} (h0 : 0 ≤ z) (h1 : z ≤ 227) : 0 < 1000 * (250 ^ 2 - z ^ 2) := by nlinarith
theorem aux_h {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 908 / 1000) : 0 < 1 - h ^ 2 := by nlinarith

/-- `1.535 y²/(1 - y²)` -/
theorem tE_le {i : ℕ} (hi : i < 227) {y : ℝ} (y0 : 0 ≤ y) (h2 : y ≤ ((i : ℝ) + 1) / 250) : 1535 / 1000 * y ^ 2 / (1 - y ^ 2) * 1048576 ≤ tE i := by
  have hi' : (i : ℤ) + 1 ≤ 227 := by exact_mod_cast hi
  have hq : (0 : ℤ) < 1000 * (250 ^ 2 - ((i : ℤ) + 1) ^ 2) := aux_q (by positivity) hi'
  refine le_trans ?_ (le_ce hq)
  set h : ℝ := ((i : ℝ) + 1) / 250 with hh
  have h9 : h ≤ 908 / 1000 := by
    have : (i : ℝ) + 1 ≤ 227 := by exact_mod_cast hi
    rw [hh]; linarith
  have e : (((Dn * 1535 * ((i : ℤ) + 1) ^ 2 : ℤ)) : ℝ) / ((1000 * (250 ^ 2 - ((i : ℤ) + 1) ^ 2) : ℤ) : ℝ) = 1535 / 1000 * h ^ 2 / (1 - h ^ 2) * 1048576 := by
    have e1 : (i : ℝ) + 1 = 250 * h := by rw [hh]; ring
    have e2 : (1 - h ^ 2) ≠ 0 := (aux_h (y0.trans h2) h9).ne'
    have e3 : ((Dn * 1535 * ((i : ℤ) + 1) ^ 2 : ℤ) : ℝ) = 62500 * 1535 * 1048576 * h ^ 2 := by unfold Dn; push_cast; rw [e1]; ring
    have e4 : ((1000 * (250 ^ 2 - ((i : ℤ) + 1) ^ 2) : ℤ) : ℝ) = 62500000 * (1 - h ^ 2) := by push_cast; rw [e1]; ring
    rw [e3, e4]
    field_simp; ring
  rw [e]
  have h3 : y ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ y0 h2 2
  have h4 : 0 < 1 - h ^ 2 := aux_h (y0.trans h2) h9
  refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
  rw [div_le_div_iff₀ (by linarith) h4]
  linarith

/- ### The cells -/

/-- The test of a cell: the errors stay below 900 up to step 4, and at the steps 3, 4, 5 they are at most `P, Q, R` in the Euclidean norm. -/
def cellOK (P Q R : ℤ) (i : ℕ) : Bool :=
  let ec := ecI i
  let es := esI i
  let x0 := St.init i
  let x1 := x0.step
  let x2 := x1.step
  let x3 := x2.step
  let x4 := x3.step
  let x5 := x4.step
  let m : ℤ := 900 * Dn
  decide (x0.A ec es ≤ m) && decide (x0.B ec es ≤ m) && decide (x1.A ec es ≤ m) && decide (x1.B ec es ≤ m) && decide (x2.A ec es ≤ m) && decide (x2.B ec es ≤ m) &&
    decide (x3.A ec es ≤ m) && decide (x3.B ec es ≤ m) && decide (x4.A ec es ≤ m) && decide (x4.B ec es ≤ m) &&
    decide (x3.A ec es ^ 2 + x3.B ec es ^ 2 ≤ (P * Dn) ^ 2) && decide (x4.A ec es ^ 2 + x4.B ec es ^ 2 ≤ (Q * Dn) ^ 2) &&
    decide (x5.A ec es ^ 2 + x5.B ec es ^ 2 ≤ (R * Dn) ^ 2)

set_option maxRecDepth 100000 in
theorem cells_lo : (List.range 197).all (cellOK 70 235 620) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cells_hi : (List.range 227).all (cellOK 270 800 1740) = true := by decide +kernel

theorem le_of_D {a : ℝ} {b : ℤ} (h : |a| * 1048576 ≤ b) (hb : b ≤ 900 * Dn) : |a| ≤ 900 := by
  have : (b : ℝ) ≤ 900 * 1048576 := by have := (Int.cast_le (R := ℝ)).2 hb; unfold Dn at this; push_cast at this; linarith
  linarith

theorem sq_of_D {a b : ℝ} {p q N : ℤ} (h : |a| * 1048576 ≤ p) (h' : |b| * 1048576 ≤ q) (hN : p ^ 2 + q ^ 2 ≤ (N * Dn) ^ 2) : a ^ 2 + b ^ 2 ≤ (N : ℝ) ^ 2 := by
  have h1 : (p : ℝ) ^ 2 + (q : ℝ) ^ 2 ≤ (N * 1048576) ^ 2 := by have := (Int.cast_le (R := ℝ)).2 hN; unfold Dn at this; push_cast at this; exact this
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  have h3 := pow_le_pow_left₀ (by positivity) h' 2
  rw [mul_pow, sq_abs] at h2 h3
  nlinarith

/-- One cell. -/
theorem cell_sound {P Q R : ℤ} {i : ℕ} (hi : i < 227) (hc : cellOK P Q R i = true) {S y : ℝ} (hS : 2 ^ 24 ≤ S) (y0 : 0 ≤ y) (h1 : (i : ℝ) / 250 ≤ y)
    (h2 : y ≤ ((i : ℝ) + 1) / 250) {A B : ℕ → ℝ} (hA : |A 0| ≤ 276 / 100 + 1535 / 1000 * y ^ 2 / (1 - y ^ 2))
    (hB : |B 0| ≤ y * (159 / 100 + 1535 / 1000 * y ^ 2 / (1 - y ^ 2)) + 6 / 10)
    (sA : ∀ k < 5, |A (k + 1) - (-4 * Real.sin (2 ^ k * y) * B k - 2 * B k ^ 2 / S)| ≤ 1)
    (sB : ∀ k < 5, |B (k + 1) - (2 * (Real.cos (2 ^ k * y) * B k + Real.sin (2 ^ k * y) * A k) + 2 * (A k * B k) / S)| ≤ 1) :
    (A 3 ^ 2 + B 3 ^ 2 ≤ (P : ℝ) ^ 2 ∧ A 4 ^ 2 + B 4 ^ 2 ≤ (Q : ℝ) ^ 2 ∧ A 5 ^ 2 + B 5 ^ 2 ≤ (R : ℝ) ^ 2) ∧ ∀ k ≤ 4, |A k| ≤ 900 ∧ |B k| ≤ 900 := by
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a0, b0⟩, a1⟩, b1⟩, a2⟩, b2⟩, a3⟩, b3⟩, a4⟩, b4⟩, n3⟩, n4⟩, n5⟩ := hc
  have t := tE_le hi y0 h2
  set u : ℝ := 1535 / 1000 * y ^ 2 / (1 - y ^ 2)
  have hα : |A 0| * 1048576 ≤ ecI i := by
    have := le_ce (p := Dn * 276) (q := 100) (by norm_num)
    unfold ecI; push_cast at this ⊢; simp only [Dn] at this ⊢; push_cast at this ⊢; linarith
  have hβ : |B 0| * 1048576 ≤ esI i := by
    have hDn : ((Dn : ℤ) : ℝ) = 1048576 := by unfold Dn; norm_num
    have k1 := le_ce (p := Dn * 159) (q := 100) (by norm_num)
    have k2 := le_ce (p := 6 * Dn) (q := 10) (by norm_num)
    have k3 := le_ce (p := ((i : ℤ) + 1) * (ce (Dn * 159) 100 + tE i)) (q := 250) (by norm_num)
    unfold esI
    generalize ce ((((i : ℕ) : ℤ) + 1) * (ce (Dn * 159) 100 + tE i)) 250 = r3 at k3 ⊢
    generalize ce (6 * Dn) 10 = r2 at k2 ⊢
    generalize ce (Dn * 159) 100 = r1 at k1 k3 ⊢
    push_cast at k1 k2 k3 ⊢
    rw [hDn] at k1 k2
    set w : ℝ := (r1 : ℝ) + (tE i : ℝ)
    have k4 : (159 / 100 + u) * 1048576 ≤ w := by simp only [w]; linarith
    have hy2 : y ^ 2 < 1 := by
      have : (i : ℝ) + 1 ≤ 227 := by exact_mod_cast hi
      have := aux_h y0 (by linarith)
      linarith
    have u0 : 0 ≤ u := div_nonneg (by positivity) (by linarith)
    have k5 : y * ((159 / 100 + u) * 1048576) ≤ ((i : ℝ) + 1) / 250 * w :=
      mul_le_mul h2 k4 (mul_nonneg (by linarith) (by norm_num)) (y0.trans h2)
    have k6 : ((i : ℝ) + 1) / 250 * w = ((i : ℝ) + 1) * w / 250 := by ring
    linarith
  have I0 := init_inv hi h1 h2 (A 0) (B 0)
  have go : ∀ {x : St} {k : ℕ}, k < 5 → x.Inv (A 0) (B 0) (2 ^ k * y) (A k) (B k) → x.A (ecI i) (esI i) ≤ 900 * Dn → x.B (ecI i) (esI i) ≤ 900 * Dn →
      x.step.Inv (A 0) (B 0) (2 ^ (k + 1) * y) (A (k + 1)) (B (k + 1)) := by
    intro x k hk I ha hb
    have b := I.bd hα hβ
    have := I.step hS (le_of_D b.1 ha) (le_of_D b.2 hb) (sA k hk) (sB k hk)
    rwa [show 2 ^ (k + 1) * y = 2 * (2 ^ k * y) by ring]
  have I1 := go (k := 0) (by norm_num) (by simpa using I0) a0 b0
  have I2 := go (k := 1) (by norm_num) I1 a1 b1
  have I3 := go (k := 2) (by norm_num) I2 a2 b2
  have I4 := go (k := 3) (by norm_num) I3 a3 b3
  have I5 := go (k := 4) (by norm_num) I4 a4 b4
  have d3 := I3.bd hα hβ
  have d4 := I4.bd hα hβ
  have d5 := I5.bd hα hβ
  have d0 := I0.bd hα hβ
  have d1 := I1.bd hα hβ
  have d2 := I2.bd hα hβ
  refine ⟨⟨sq_of_D d3.1 d3.2 n3, sq_of_D d4.1 d4.2 n4, sq_of_D d5.1 d5.2 n5⟩, ?_⟩
  intro k hk
  interval_cases k
  · exact ⟨le_of_D d0.1 a0, le_of_D d0.2 b0⟩
  · exact ⟨le_of_D d1.1 a1, le_of_D d1.2 b1⟩
  · exact ⟨le_of_D d2.1 a2, le_of_D d2.2 b2⟩
  · exact ⟨le_of_D d3.1 a3, le_of_D d3.2 b3⟩
  · exact ⟨le_of_D d4.1 a4, le_of_D d4.2 b4⟩

/-- **The errors after 3, 4 and 5 doublings**, `0 ≤ y ≤ 0.907`. -/
theorem chain {S y : ℝ} (hS : 2 ^ 24 ≤ S) (y0 : 0 ≤ y) (y1 : y ≤ 907 / 1000) {A B : ℕ → ℝ} (hA : |A 0| ≤ 276 / 100 + 1535 / 1000 * y ^ 2 / (1 - y ^ 2))
    (hB : |B 0| ≤ y * (159 / 100 + 1535 / 1000 * y ^ 2 / (1 - y ^ 2)) + 6 / 10)
    (sA : ∀ k < 5, |A (k + 1) - (-4 * Real.sin (2 ^ k * y) * B k - 2 * B k ^ 2 / S)| ≤ 1)
    (sB : ∀ k < 5, |B (k + 1) - (2 * (Real.cos (2 ^ k * y) * B k + Real.sin (2 ^ k * y) * A k) + 2 * (A k * B k) / S)| ≤ 1) :
    (A 3 ^ 2 + B 3 ^ 2 ≤ 270 ^ 2 ∧ A 4 ^ 2 + B 4 ^ 2 ≤ 800 ^ 2 ∧ A 5 ^ 2 + B 5 ^ 2 ≤ 1740 ^ 2) ∧
      (y ≤ 786 / 1000 → A 3 ^ 2 + B 3 ^ 2 ≤ 70 ^ 2 ∧ A 4 ^ 2 + B 4 ^ 2 ≤ 235 ^ 2 ∧ A 5 ^ 2 + B 5 ^ 2 ≤ 620 ^ 2) ∧ ∀ k ≤ 4, |A k| ≤ 900 ∧ |B k| ≤ 900 := by
  have f1 := Nat.floor_le (show (0 : ℝ) ≤ 250 * y by positivity)
  have f2 := Nat.lt_floor_add_one (250 * y)
  have h1 : ((⌊250 * y⌋₊ : ℕ) : ℝ) / 250 ≤ y := by linarith
  have h2 : y ≤ (((⌊250 * y⌋₊ : ℕ) : ℝ) + 1) / 250 := by linarith
  have hi : ⌊250 * y⌋₊ < 227 := (Nat.floor_lt (by positivity)).2 (by push_cast; linarith)
  have hh := cell_sound hi (List.all_eq_true.1 cells_hi _ (List.mem_range.2 hi)) hS y0 h1 h2 hA hB sA sB
  refine ⟨by exact_mod_cast hh.1, ?_, hh.2⟩
  intro y2
  have hi' : ⌊250 * y⌋₊ < 197 := (Nat.floor_lt (by positivity)).2 (by push_cast; linarith)
  have := (cell_sound hi (List.all_eq_true.1 cells_lo _ (List.mem_range.2 hi')) hS y0 h1 h2 hA hB sA sB).1
  exact_mod_cast this

end E99Hoop.PairCert.Tab
