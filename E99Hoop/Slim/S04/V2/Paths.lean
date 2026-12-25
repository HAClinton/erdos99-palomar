module

public import E99Hoop.Slim.S18.Lev2Stmt

@[expose] public section

/-!
# Paths on an interval (K1a and K1b of `E99Hoop/Slim/S18/Lev2Stmt.lean`)

* `extendStmt : S18.ExtendStmt`: a chain of four derivatives on `[p, q]` goes on over the whole line: the Taylor polynomials of degree 4 at `p` and at `q`
  outside. One gluing lemma (`hasDerivAt_glue`) serves the four steps.
* `arcPathStmt : S18.ArcPathStmt`: the derivatives of `arccos c`. With `i = 1/√(1 - c²)`: `i' = c c' i³` and `i²(1 - c²) = 1`.
-/

open Real E99Hoop.Sound

set_option autoImplicit false

namespace E99Hoop.Slim.S04.V2

noncomputable section

namespace Paths_

/- ### Gluing -/

/-- `P` up to `p`, `F` between, `Q` from `q` on. -/
def glue (p q : ℝ) (P F Q : ℝ → ℝ) (s : ℝ) : ℝ := if s < p then P s else if s ≤ q then F s else Q s

theorem glue_mid {p q s : ℝ} (P F Q : ℝ → ℝ) (h1 : p ≤ s) (h2 : s ≤ q) : glue p q P F Q s = F s := by
  rw [glue, if_neg (not_lt.2 h1), if_pos h2]

theorem glue_left {p q s : ℝ} {P F : ℝ → ℝ} (Q : ℝ → ℝ) (hpq : p ≤ q) (hP : P p = F p) (h : s ≤ p) : glue p q P F Q s = P s := by
  rcases h.lt_or_eq with h1 | h1
  · rw [glue, if_pos h1]
  · subst h1
    rw [glue_mid P F Q le_rfl hpq, hP]

theorem glue_right {p q s : ℝ} (P : ℝ → ℝ) {F Q : ℝ → ℝ} (hpq : p ≤ q) (hQ : Q q = F q) (h : q ≤ s) : glue p q P F Q s = Q s := by
  rcases h.lt_or_eq with h1 | h1
  · rw [glue, if_neg (not_lt.2 (hpq.trans h)), if_neg (not_le.2 h1)]
  · subst h1
    rw [glue_mid P F Q hpq le_rfl, hQ]

/-- **The glued function has the glued derivative.** -/
theorem hasDerivAt_glue {p q : ℝ} (hpq : p ≤ q) {P P' F F' Q Q' : ℝ → ℝ} (hP : ∀ s : ℝ, HasDerivAt P (P' s) s)
    (hF : ∀ s : ℝ, p ≤ s → s ≤ q → HasDerivAt F (F' s) s) (hQ : ∀ s : ℝ, HasDerivAt Q (Q' s) s)
    (h1 : P p = F p) (h1' : P' p = F' p) (h2 : Q q = F q) (h2' : Q' q = F' q) (s : ℝ) :
    HasDerivAt (glue p q P F Q) (glue p q P' F' Q' s) s := by
  have hr : HasDerivWithinAt (glue p q P F Q) (glue p q P' F' Q' s) (Set.Ici s) s := by
    rcases lt_or_ge s p with h | h
    · rw [glue_left Q' hpq h1' h.le]
      refine (hP s).hasDerivWithinAt.congr_of_eventuallyEq ?_ (glue_left Q hpq h1 h.le)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with y hy
      exact glue_left Q hpq h1 (le_of_lt hy)
    · rcases lt_or_ge s q with k | k
      · rw [glue_mid P' F' Q' h k.le]
        refine (hF s h k.le).hasDerivWithinAt.congr_of_eventuallyEq ?_ (glue_mid P F Q h k.le)
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds k), self_mem_nhdsWithin] with y hy hy'
        exact glue_mid P F Q (h.trans hy') (le_of_lt hy)
      · rw [glue_right P' hpq h2' k]
        refine (hQ s).hasDerivWithinAt.congr_of_eventuallyEq ?_ (glue_right P hpq h2 k)
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact glue_right P hpq h2 (k.trans hy)
  have hl : HasDerivWithinAt (glue p q P F Q) (glue p q P' F' Q' s) (Set.Iic s) s := by
    rcases lt_or_ge q s with h | h
    · rw [glue_right P' hpq h2' h.le]
      refine (hQ s).hasDerivWithinAt.congr_of_eventuallyEq ?_ (glue_right P hpq h2 h.le)
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with y hy
      exact glue_right P hpq h2 (le_of_lt hy)
    · rcases lt_or_ge p s with k | k
      · rw [glue_mid P' F' Q' k.le h]
        refine (hF s k.le h).hasDerivWithinAt.congr_of_eventuallyEq ?_ (glue_mid P F Q k.le h)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds k), self_mem_nhdsWithin] with y hy hy'
        exact glue_mid P F Q (le_of_lt hy) (le_trans hy' h)
      · rw [glue_left Q' hpq h1' k]
        refine (hP s).hasDerivWithinAt.congr_of_eventuallyEq ?_ (glue_left Q hpq h1 k)
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact glue_left Q hpq h1 (le_trans hy k)
  have h := hl.union hr
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h

/- ### Taylor polynomials -/

def T3 (c a3 a4 : ℝ) (s : ℝ) : ℝ := a3 + a4 * (s - c)
def T2 (c a2 a3 a4 : ℝ) (s : ℝ) : ℝ := a2 + a3 * (s - c) + a4 / 2 * ((s - c) * (s - c))
def T1 (c a1 a2 a3 a4 : ℝ) (s : ℝ) : ℝ := a1 + a2 * (s - c) + a3 / 2 * ((s - c) * (s - c)) + a4 / 6 * ((s - c) * (s - c) * (s - c))
def T0 (c a0 a1 a2 a3 a4 : ℝ) (s : ℝ) : ℝ :=
  a0 + a1 * (s - c) + a2 / 2 * ((s - c) * (s - c)) + a3 / 6 * ((s - c) * (s - c) * (s - c)) + a4 / 24 * ((s - c) * (s - c) * (s - c) * (s - c))

theorem d_x (c s : ℝ) : HasDerivAt (fun y : ℝ => y - c) 1 s := (hasDerivAt_id' s).sub_const c

theorem d_x2 (c s : ℝ) : HasDerivAt (fun y : ℝ => (y - c) * (y - c)) (2 * (s - c)) s := by
  refine ((d_x c s).mul (d_x c s)).congr_deriv ?_
  ring

theorem d_x3 (c s : ℝ) : HasDerivAt (fun y : ℝ => (y - c) * (y - c) * (y - c)) (3 * ((s - c) * (s - c))) s := by
  refine ((d_x2 c s).mul (d_x c s)).congr_deriv ?_
  ring

theorem d_x4 (c s : ℝ) : HasDerivAt (fun y : ℝ => (y - c) * (y - c) * (y - c) * (y - c)) (4 * ((s - c) * (s - c) * (s - c))) s := by
  refine ((d_x3 c s).mul (d_x c s)).congr_deriv ?_
  ring

theorem d_T3 (c a3 a4 s : ℝ) : HasDerivAt (T3 c a3 a4) a4 s := by
  refine (((d_x c s).const_mul a4).const_add a3).congr_deriv ?_
  ring

theorem d_T2 (c a2 a3 a4 s : ℝ) : HasDerivAt (T2 c a2 a3 a4) (T3 c a3 a4 s) s := by
  refine ((((d_x c s).const_mul a3).const_add a2).add ((d_x2 c s).const_mul (a4 / 2))).congr_deriv ?_
  rw [T3]
  ring

theorem d_T1 (c a1 a2 a3 a4 s : ℝ) : HasDerivAt (T1 c a1 a2 a3 a4) (T2 c a2 a3 a4 s) s := by
  refine ((((d_x c s).const_mul a2).const_add a1).add ((d_x2 c s).const_mul (a3 / 2)) |>.add ((d_x3 c s).const_mul (a4 / 6))).congr_deriv ?_
  rw [T2]
  ring

theorem d_T0 (c a0 a1 a2 a3 a4 s : ℝ) : HasDerivAt (T0 c a0 a1 a2 a3 a4) (T1 c a1 a2 a3 a4 s) s := by
  refine ((((d_x c s).const_mul a1).const_add a0).add ((d_x2 c s).const_mul (a2 / 2)) |>.add ((d_x3 c s).const_mul (a3 / 6)) |>.add
    ((d_x4 c s).const_mul (a4 / 24))).congr_deriv ?_
  rw [T1]
  ring

theorem T3_c (c a3 a4 : ℝ) : T3 c a3 a4 c = a3 := by rw [T3]; ring
theorem T2_c (c a2 a3 a4 : ℝ) : T2 c a2 a3 a4 c = a2 := by rw [T2]; ring
theorem T1_c (c a1 a2 a3 a4 : ℝ) : T1 c a1 a2 a3 a4 c = a1 := by rw [T1]; ring
theorem T0_c (c a0 a1 a2 a3 a4 : ℝ) : T0 c a0 a1 a2 a3 a4 c = a0 := by rw [T0]; ring

end Paths_

open Paths_ in
/-- **K1a.** A chain on an interval goes on over the whole line. -/
theorem extendStmt : S18.ExtendStmt := by
  intro p q F F1 F2 F3 F4 hpq h
  refine ⟨glue p q (T0 p (F p) (F1 p) (F2 p) (F3 p) (F4 p)) F (T0 q (F q) (F1 q) (F2 q) (F3 q) (F4 q)),
    glue p q (T1 p (F1 p) (F2 p) (F3 p) (F4 p)) F1 (T1 q (F1 q) (F2 q) (F3 q) (F4 q)),
    glue p q (T2 p (F2 p) (F3 p) (F4 p)) F2 (T2 q (F2 q) (F3 q) (F4 q)),
    glue p q (T3 p (F3 p) (F4 p)) F3 (T3 q (F3 q) (F4 q)),
    glue p q (fun _ : ℝ => F4 p) F4 (fun _ : ℝ => F4 q), ⟨?_, ?_, ?_, ?_⟩, fun s h1 h2 => ⟨glue_mid _ _ _ h1 h2, glue_mid _ _ _ h1 h2,
      glue_mid _ _ _ h1 h2, glue_mid _ _ _ h1 h2, glue_mid _ _ _ h1 h2⟩⟩
  · exact hasDerivAt_glue hpq (d_T0 _ _ _ _ _ _) h.d1 (d_T0 _ _ _ _ _ _) (T0_c _ _ _ _ _ _) (T1_c _ _ _ _ _) (T0_c _ _ _ _ _ _) (T1_c _ _ _ _ _)
  · exact hasDerivAt_glue hpq (d_T1 _ _ _ _ _) h.d2 (d_T1 _ _ _ _ _) (T1_c _ _ _ _ _) (T2_c _ _ _ _) (T1_c _ _ _ _ _) (T2_c _ _ _ _)
  · exact hasDerivAt_glue hpq (d_T2 _ _ _ _) h.d3 (d_T2 _ _ _ _) (T2_c _ _ _ _) (T3_c _ _ _) (T2_c _ _ _ _) (T3_c _ _ _)
  · exact hasDerivAt_glue hpq (d_T3 _ _ _) h.d4 (d_T3 _ _ _) (T3_c _ _ _) rfl (T3_c _ _ _) rfl

namespace Paths_

/- ### The arccosine along a path -/

/-- `i = 1/√(1 - c²)`. -/
def iv (c : ℝ → ℕ → ℝ) (a : ℝ) : ℝ := (√(1 - c a 0 ^ 2))⁻¹

/-- The second, the third and the fourth derivative. -/
def b2 (c : ℝ → ℕ → ℝ) (a : ℝ) : ℝ := -(c a 2 * iv c a + c a 0 * (c a 1 * c a 1) * (iv c a * iv c a * iv c a))
def b3 (c : ℝ → ℕ → ℝ) (a : ℝ) : ℝ :=
  -(c a 3 * iv c a + 3 * (c a 0 * c a 1 * c a 2) * (iv c a * iv c a * iv c a) +
    c a 1 * c a 1 * c a 1 * (1 + 2 * (c a 0 * c a 0)) * (iv c a * iv c a * iv c a * iv c a * iv c a))
def b4 (c : ℝ → ℕ → ℝ) (a : ℝ) : ℝ :=
  -(c a 4 * iv c a + c a 0 * (4 * (c a 1 * c a 3) + 3 * c a 2 ^ 2) * iv c a ^ 3 + c a 2 * (6 * c a 1 ^ 2 * (1 + 2 * c a 0 ^ 2) * iv c a ^ 5) +
    c a 0 * (c a 1 ^ 4 * (9 + 6 * c a 0 ^ 2) * iv c a ^ 7))

theorem one_sub_pos {x : ℝ} (h : |x| < 1) : 0 < 1 - x ^ 2 := by
  have h1 := (sq_lt_one_iff_abs_lt_one x).2 h
  linarith

theorem iv_pos {c : ℝ → ℕ → ℝ} {a : ℝ} (h : |c a 0| < 1) : 0 < iv c a := inv_pos.2 (Real.sqrt_pos.2 (one_sub_pos h))

theorem iv_sq {c : ℝ → ℕ → ℝ} {a : ℝ} (h : |c a 0| < 1) : iv c a ^ 2 * (1 - c a 0 ^ 2) = 1 := by
  have h1 := one_sub_pos h
  rw [iv, inv_pow, Real.sq_sqrt h1.le, inv_mul_cancel₀ h1.ne']

theorem d_iv {c : ℝ → ℕ → ℝ} {a : ℝ} (h : |c a 0| < 1) (h0 : HasDerivAt (fun x : ℝ => c x 0) (c a 1) a) :
    HasDerivAt (iv c) (c a 0 * c a 1 * iv c a ^ 3) a := by
  have d1 : HasDerivAt (fun x : ℝ => 1 - c x 0 ^ 2) (-(2 * (c a 0 * c a 1))) a := by
    rw [show (fun x : ℝ => 1 - c x 0 ^ 2) = fun x : ℝ => 1 - c x 0 * c x 0 from funext fun x => by ring]
    refine ((h0.mul h0).const_sub 1).congr_deriv ?_
    ring
  refine ((d1.sqrt (one_sub_pos h).ne').inv (Real.sqrt_pos.2 (one_sub_pos h)).ne').congr_deriv ?_
  rw [iv]
  ring

theorem d_iv3 {c : ℝ → ℕ → ℝ} {a k : ℝ} (hi : HasDerivAt (iv c) (k * iv c a ^ 3) a) :
    HasDerivAt (fun x : ℝ => iv c x * iv c x * iv c x) (3 * k * iv c a ^ 5) a := by
  have h2 : HasDerivAt (fun x : ℝ => iv c x * iv c x) (2 * k * iv c a ^ 4) a := by
    refine (hi.mul hi).congr_deriv ?_
    ring
  refine (h2.mul hi).congr_deriv ?_
  ring

theorem d_iv5 {c : ℝ → ℕ → ℝ} {a k : ℝ} (hi : HasDerivAt (iv c) (k * iv c a ^ 3) a) :
    HasDerivAt (fun x : ℝ => iv c x * iv c x * iv c x * iv c x * iv c x) (5 * k * iv c a ^ 7) a := by
  have h4 : HasDerivAt (fun x : ℝ => iv c x * iv c x * iv c x * iv c x) (4 * k * iv c a ^ 6) a := by
    refine ((d_iv3 hi).mul hi).congr_deriv ?_
    ring
  refine (h4.mul hi).congr_deriv ?_
  ring

theorem aB1 (c : ℕ → ℝ) : S18.aB c 1 = -(c 1 / √(1 - c 0 ^ 2)) := rfl
theorem aB2 (c : ℕ → ℝ) : S18.aB c 2 = |c 2| / √(1 - c 0 ^ 2) + |c 0| * c 1 ^ 2 / √(1 - c 0 ^ 2) ^ 3 := rfl
theorem aB3 (c : ℕ → ℝ) : S18.aB c 3 =
    |c 3| / √(1 - c 0 ^ 2) + 3 * |c 0 * c 1 * c 2| / √(1 - c 0 ^ 2) ^ 3 + |c 1| ^ 3 * (1 + 2 * c 0 ^ 2) / √(1 - c 0 ^ 2) ^ 5 := rfl
theorem aB4 (c : ℕ → ℝ) : S18.aB c 4 =
    |c 4| / √(1 - c 0 ^ 2) + |c 0| * (4 * |c 1 * c 3| + 3 * c 2 ^ 2) / √(1 - c 0 ^ 2) ^ 3 + 6 * c 1 ^ 2 * |c 2| * (1 + 2 * c 0 ^ 2) / √(1 - c 0 ^ 2) ^ 5 +
      |c 0| * c 1 ^ 4 * (9 + 6 * c 0 ^ 2) / √(1 - c 0 ^ 2) ^ 7 := rfl

/- ### The bounds -/

theorem ab {u k : ℝ} (hk : 0 ≤ k) : |u * k| = |u| * k := by rw [abs_mul, abs_of_nonneg hk]

theorem ab2 (x y : ℝ) : |-(x + y)| ≤ |x| + |y| := by
  rw [abs_neg]
  exact abs_add_le _ _

theorem ab3 (x y z : ℝ) : |-(x + y + z)| ≤ |x| + |y| + |z| := by
  rw [abs_neg]
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

theorem ab4 (x y z w : ℝ) : |-(x + y + z + w)| ≤ |x| + |y| + |z| + |w| := by
  rw [abs_neg]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)

theorem b2_le {c : ℝ → ℕ → ℝ} {a : ℝ} (h : |c a 0| < 1) : |b2 c a| ≤ S18.aB (c a) 2 := by
  have hi := iv_pos h
  have e : S18.aB (c a) 2 = |c a 2| * iv c a + |c a 0| * (c a 1 ^ 2 * iv c a ^ 3) := by
    rw [aB2, iv]
    ring
  have e' : b2 c a = -(c a 2 * iv c a + c a 0 * (c a 1 ^ 2 * iv c a ^ 3)) := by
    rw [b2]
    ring
  rw [e, e']
  refine (ab2 _ _).trans (le_of_eq ?_)
  rw [ab hi.le, ab (by positivity)]

theorem b3_le {c : ℝ → ℕ → ℝ} {a : ℝ} (h : |c a 0| < 1) : |b3 c a| ≤ S18.aB (c a) 3 := by
  have hi := iv_pos h
  have e : S18.aB (c a) 3 = |c a 3| * iv c a + |c a 0 * c a 1 * c a 2| * (3 * iv c a ^ 3) + |c a 1| ^ 3 * ((1 + 2 * c a 0 ^ 2) * iv c a ^ 5) := by
    rw [aB3, iv]
    ring
  have e' : b3 c a = -(c a 3 * iv c a + c a 0 * c a 1 * c a 2 * (3 * iv c a ^ 3) + c a 1 ^ 3 * ((1 + 2 * c a 0 ^ 2) * iv c a ^ 5)) := by
    rw [b3]
    ring
  rw [e, e']
  refine (ab3 _ _ _).trans (le_of_eq ?_)
  rw [ab hi.le, ab (u := c a 0 * c a 1 * c a 2) (by positivity), ab (u := c a 1 ^ 3) (by positivity), abs_pow]

theorem b4_le {c : ℝ → ℕ → ℝ} {a : ℝ} (h : |c a 0| < 1) : |b4 c a| ≤ S18.aB (c a) 4 := by
  have hi := iv_pos h
  have e : S18.aB (c a) 4 = |c a 4| * iv c a + |c a 0| * (4 * |c a 1 * c a 3| + 3 * c a 2 ^ 2) * iv c a ^ 3 +
      |c a 2| * (6 * c a 1 ^ 2 * (1 + 2 * c a 0 ^ 2) * iv c a ^ 5) + |c a 0| * (c a 1 ^ 4 * (9 + 6 * c a 0 ^ 2) * iv c a ^ 7) := by
    rw [aB4, iv]
    ring
  have k : |4 * (c a 1 * c a 3) + 3 * c a 2 ^ 2| ≤ 4 * |c a 1 * c a 3| + 3 * c a 2 ^ 2 := by
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul 4, abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num), abs_of_nonneg (show (0 : ℝ) ≤ 3 * c a 2 ^ 2 by positivity)]
  rw [e, b4]
  refine (ab4 _ _ _ _).trans (add_le_add (add_le_add (add_le_add (le_of_eq (ab hi.le)) ?_) (le_of_eq (ab (by positivity)))) (le_of_eq (ab (by positivity))))
  rw [ab (by positivity : (0 : ℝ) ≤ iv c a ^ 3), abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k (abs_nonneg _)) (by positivity)

end Paths_

open Paths_ in
/-- **K1b.** The four derivatives of `arccos c` where `|c| < 1`. -/
theorem arcPathStmt : S18.ArcPathStmt := by
  intro p q c hc hlt
  refine ⟨b2 c, b3 c, b4 c, ⟨fun a hp hq => ?_, fun a hp hq => ?_, fun a hp hq => ?_, fun a hp hq => ?_⟩,
    fun a hp hq => ⟨b2_le (hlt a hp hq), b3_le (hlt a hp hq), b4_le (hlt a hp hq)⟩⟩
  all_goals
    have h := hlt a hp hq
    have h0 : HasDerivAt (fun x : ℝ => c x 0) (c a 1) a := hc.d1 a hp hq
    have h1 : HasDerivAt (fun x : ℝ => c x 1) (c a 2) a := hc.d2 a hp hq
    have h2 : HasDerivAt (fun x : ℝ => c x 2) (c a 3) a := hc.d3 a hp hq
    have h3 : HasDerivAt (fun x : ℝ => c x 3) (c a 4) a := hc.d4 a hp hq
    have hi := d_iv h h0
    have k := iv_sq h
  · obtain ⟨n1, n2⟩ := abs_lt.1 h
    refine ((Real.hasDerivAt_arccos n1.ne' n2.ne).comp a h0).congr_deriv ?_
    show _ = S18.aB (c a) 1
    rw [aB1]
    ring
  · rw [show (fun x : ℝ => S18.aB (c x) 1) = fun x : ℝ => -(c x 1 * iv c x) from funext fun x => by rw [aB1, iv, div_eq_mul_inv]]
    refine ((h1.mul hi).neg).congr_deriv ?_
    rw [b2]
    ring
  · have h11 : HasDerivAt (fun x : ℝ => c x 1 * c x 1) (2 * (c a 1 * c a 2)) a := by
      refine (h1.mul h1).congr_deriv ?_
      ring
    have h011 : HasDerivAt (fun x : ℝ => c x 0 * (c x 1 * c x 1)) (c a 1 ^ 3 + 2 * (c a 0 * c a 1 * c a 2)) a := by
      refine (h0.mul h11).congr_deriv ?_
      ring
    refine (((h2.mul hi).add (h011.mul (d_iv3 hi))).neg).congr_deriv ?_
    rw [b3]
    linear_combination (c a 1 ^ 3 * iv c a ^ 3) * k
  · have h01 : HasDerivAt (fun x : ℝ => c x 0 * c x 1) (c a 1 ^ 2 + c a 0 * c a 2) a := by
      refine (h0.mul h1).congr_deriv ?_
      ring
    have h012 : HasDerivAt (fun x : ℝ => 3 * (c x 0 * c x 1 * c x 2)) (3 * ((c a 1 ^ 2 + c a 0 * c a 2) * c a 2 + c a 0 * c a 1 * c a 3)) a :=
      (h01.mul h2).const_mul 3
    have h11 : HasDerivAt (fun x : ℝ => c x 1 * c x 1) (2 * (c a 1 * c a 2)) a := by
      refine (h1.mul h1).congr_deriv ?_
      ring
    have h111 : HasDerivAt (fun x : ℝ => c x 1 * c x 1 * c x 1) (3 * (c a 1 ^ 2 * c a 2)) a := by
      refine (h11.mul h1).congr_deriv ?_
      ring
    have h00 : HasDerivAt (fun x : ℝ => 1 + 2 * (c x 0 * c x 0)) (4 * (c a 0 * c a 1)) a := by
      refine (((h0.mul h0).const_mul 2).const_add 1).congr_deriv ?_
      ring
    have hw : HasDerivAt (fun x : ℝ => c x 1 * c x 1 * c x 1 * (1 + 2 * (c x 0 * c x 0)))
        (3 * (c a 1 ^ 2 * c a 2) * (1 + 2 * (c a 0 * c a 0)) + c a 1 * c a 1 * c a 1 * (4 * (c a 0 * c a 1))) a := h111.mul h00
    refine ((((h3.mul hi).add (h012.mul (d_iv3 hi))).add (hw.mul (d_iv5 hi))).neg).congr_deriv ?_
    rw [b4]
    linear_combination (3 * c a 1 ^ 2 * c a 2 * iv c a ^ 3 + 4 * c a 0 * c a 1 ^ 4 * iv c a ^ 5) * k

end

end E99Hoop.Slim.S04.V2
