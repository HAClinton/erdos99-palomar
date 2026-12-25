module

public import E99Hoop.Basic

@[expose] public section

/-!
# The pole-free form of `3cot 3t · sin(π⟨k, e(t)⟩)` (CHAIN2 Lemma 3.1)

`rowTerm n h c s` is `cot x · sin(π(n cos x + h sin x))` at `c = cos x`, `s = sin x`, written with `sinc` and without a pole; `polK k u` sums
it over the three rows. For `k` in the dual lattice of `unitLattice 0 0`:
* `polK_e`: `polK k (e t) = 3cot 3t · sin(π⟨k, e t⟩)` where `sin 3t ≠ 0`;
* `polK_row`: at a row direction (`sin 3t = 0`) the value is `cos(π⟨k, e t⟩)·π⟨k, J(e t)⟩`;
* `contDiff_polK`: it is smooth in the vector `u`, on the whole plane.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

noncomputable section

theorem mul_sinc (x : ℝ) : x * sinc x = Real.sin x := by
  by_cases h : x = 0
  · simp [h]
  · rw [sinc_of_ne_zero h]
    field_simp

theorem analyticAt_sinc (x : ℝ) : AnalyticAt ℝ sinc x := by
  by_cases h : x = 0
  · subst h
    rw [sinc_eq_dslope]
    obtain ⟨p, hp⟩ := (analyticAt_sin (x := (0 : ℝ)))
    exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  · have h1 : AnalyticAt ℝ (fun y : ℝ => Real.sin y / y) x := analyticAt_sin.div analyticAt_id h
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds h] with y hy
    exact (sinc_of_ne_zero hy).symm

theorem contDiff_sinc {n : WithTop ℕ∞} : ContDiff ℝ n sinc :=
  contDiff_iff_contDiffAt.2 fun x => (analyticAt_sinc x).contDiffAt

/-- `cot x · sin(π(n cos x + h sin x))` at `c = cos x`, `s = sin x`, for an integer `n`, without the pole. -/
def rowTerm (n h c s : ℝ) : ℝ :=
  c * (π * h * Real.cos (π * n * c) * sinc (π * h * s) +
    Real.cos (π * h * s) * (s / 2) * (π * n) * Real.cos (π * n) * (sinc (π * n * (1 + c)) - sinc (π * n * (1 - c))))

theorem sin_pi_int (m : ℤ) : Real.sin (π * m) = 0 := by rw [mul_comm]; exact Real.sin_int_mul_pi m

theorem cos_pi_int_sq (m : ℤ) : Real.cos (π * m) ^ 2 = 1 := by
  have := Real.sin_sq_add_cos_sq (π * m)
  rw [sin_pi_int] at this
  linarith

theorem rowTerm_mul (m : ℤ) (h c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    s * rowTerm m h c s = c * Real.sin (π * (m * c + h * s)) := by
  have h1 := mul_sinc (π * h * s)
  have h2 := mul_sinc (π * m * (1 + c))
  have h3 := mul_sinc (π * m * (1 - c))
  have e2 : Real.sin (π * m * (1 + c)) = Real.cos (π * m) * Real.sin (π * m * c) := by
    rw [mul_add, mul_one, Real.sin_add, sin_pi_int]; ring
  have e3 : Real.sin (π * m * (1 - c)) = -(Real.cos (π * m) * Real.sin (π * m * c)) := by
    rw [mul_sub, mul_one, Real.sin_sub, sin_pi_int]; ring
  rw [e2] at h2
  rw [e3] at h3
  have h4 := cos_pi_int_sq m
  have h5 : π * (m * c + h * s) = π * m * c + π * h * s := by ring
  rw [h5, Real.sin_add, rowTerm]
  have hs2 : s * s = (1 - c) * (1 + c) := by linarith [hcs, sq s, sq c]
  linear_combination c * Real.cos (π * m * c) * h1 + c * Real.cos (π * h * s) * Real.cos (π * m) * (1 - c) / 2 * h2 -
    c * Real.cos (π * h * s) * Real.cos (π * m) * (1 + c) / 2 * h3 + c * Real.cos (π * h * s) * Real.sin (π * m * c) * h4 +
    c * Real.cos (π * h * s) * (π * m) * Real.cos (π * m) * (sinc (π * m * (1 + c)) - sinc (π * m * (1 - c))) / 2 * hs2

theorem rowTerm_eq (m : ℤ) (h c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0) :
    rowTerm m h c s = c / s * Real.sin (π * (m * c + h * s)) := by
  have := rowTerm_mul m h c s hcs
  rw [div_mul_eq_mul_div, eq_div_iff hs]
  linarith

theorem rowTerm_zero (n h c : ℝ) : rowTerm n h c 0 = c * (π * h * Real.cos (π * n * c)) := by
  simp [rowTerm]

/-- **The pole-free form** of `3cot 3t · sin(π⟨k, u⟩)` as a function of the vector `u = e t`. -/
def polK (k u : ℝ²) : ℝ :=
  rowTerm (inner ℝ k (e 0)) (inner ℝ k (J (e 0))) (inner ℝ u (e 0)) (inner ℝ u (J (e 0))) +
  rowTerm (inner ℝ k (e (π / 3))) (inner ℝ k (J (e (π / 3)))) (inner ℝ u (e (π / 3))) (inner ℝ u (J (e (π / 3)))) +
  rowTerm (inner ℝ k (e (π / 3 + π / 3))) (inner ℝ k (J (e (π / 3 + π / 3)))) (inner ℝ u (e (π / 3 + π / 3)))
    (inner ℝ u (J (e (π / 3 + π / 3))))

/-- A vector in the frame of a unit vector. -/
theorem inner_frame (k u : ℝ²) (a : ℝ) :
    inner ℝ k (e a) * inner ℝ u (e a) + inner ℝ k (J (e a)) * inner ℝ u (J (e a)) = inner ℝ k u := by
  simp only [inner_eq, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord]
  linear_combination (k 0 * u 0 + k 1 * u 1) * Real.sin_sq_add_cos_sq a

theorem inner_frame_J (k u : ℝ²) (a : ℝ) :
    inner ℝ k (J (e a)) * inner ℝ u (e a) - inner ℝ k (e a) * inner ℝ u (J (e a)) = inner ℝ k (J u) := by
  simp only [inner_eq, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord]
  linear_combination (k 1 * u 0 - k 0 * u 1) * Real.sin_sq_add_cos_sq a

theorem inner_e_J_e (t a : ℝ) : inner ℝ (e t) (J (e a)) = Real.sin (t - a) := by
  simp only [inner_eq, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord, Real.sin_sub]
  ring

theorem sin_three_mul_eq (t : ℝ) :
    Real.sin (3 * t) = 4 * (Real.sin (t - 0) * Real.sin (t - π / 3) * Real.sin (t - (π / 3 + π / 3))) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h := Real.sin_sq_add_cos_sq t
  rw [Real.sin_three_mul, ← sub_sub, Real.sin_sub (t - π / 3), sub_zero, Real.cos_sub t, Real.sin_sub t, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  linear_combination (-3 * Real.sin t) * h -
    (Real.cos t ^ 2 * Real.sin t - Real.sin t ^ 2 * (Real.sin t - √3 * Real.cos t) / 2) * h3

theorem cos_three_mul_eq (t : ℝ) :
    3 * Real.cos (3 * t) = 4 * (Real.cos (t - 0) * Real.sin (t - π / 3) * Real.sin (t - (π / 3 + π / 3)) +
      Real.cos (t - π / 3) * Real.sin (t - 0) * Real.sin (t - (π / 3 + π / 3)) +
      Real.cos (t - (π / 3 + π / 3)) * Real.sin (t - 0) * Real.sin (t - π / 3)) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h := Real.sin_sq_add_cos_sq t
  rw [Real.cos_three_mul, ← sub_sub, Real.sin_sub (t - π / 3), Real.cos_sub (t - π / 3), sub_zero, Real.cos_sub t, Real.sin_sub t,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  linear_combination (9 * Real.cos t) * h -
    (Real.cos t ^ 3 - 2 * Real.cos t * Real.sin t ^ 2 - Real.cos t * Real.sin t * (Real.sin t - √3 * Real.cos t) -
      Real.sin t ^ 2 * (Real.cos t + √3 * Real.sin t) / 2) * h3

theorem rowTerm_e {k : ℝ²} {a : ℝ} (hk : ∃ m : ℤ, inner ℝ k (e a) = m) {t : ℝ} (hs : Real.sin (t - a) ≠ 0) :
    rowTerm (inner ℝ k (e a)) (inner ℝ k (J (e a))) (inner ℝ (e t) (e a)) (inner ℝ (e t) (J (e a))) =
      Real.cos (t - a) / Real.sin (t - a) * Real.sin (π * inner ℝ k (e t)) := by
  obtain ⟨m, hm⟩ := hk
  rw [← inner_frame k (e t) a, hm, inner_e_e, inner_e_J_e, rowTerm_eq _ _ _ _ (Real.cos_sq_add_sin_sq _) hs]

theorem rowTerm_e_zero (k : ℝ²) {a t : ℝ} (hs : Real.sin (t - a) = 0) :
    rowTerm (inner ℝ k (e a)) (inner ℝ k (J (e a))) (inner ℝ (e t) (e a)) (inner ℝ (e t) (J (e a))) =
      Real.cos (π * inner ℝ k (e t)) * (π * inner ℝ k (J (e t))) := by
  rw [← inner_frame k (e t) a, ← inner_frame_J k (e t) a, inner_e_e, inner_e_J_e, hs, rowTerm_zero]
  ring_nf

theorem sin_pi_inner_of_zero {k : ℝ²} {a : ℝ} (hk : ∃ m : ℤ, inner ℝ k (e a) = m) {t : ℝ} (hs : Real.sin (t - a) = 0) :
    Real.sin (π * inner ℝ k (e t)) = 0 := by
  obtain ⟨m, hm⟩ := hk
  rw [← inner_frame k (e t) a, hm, inner_e_e, inner_e_J_e, hs, mul_zero, add_zero]
  have h : Real.cos (t - a) = 1 ∨ Real.cos (t - a) = -1 := by
    have := Real.sin_sq_add_cos_sq (t - a)
    rw [hs] at this
    have h2 : (Real.cos (t - a) - 1) * (Real.cos (t - a) + 1) = 0 := by linarith [sq (Real.cos (t - a))]
    rcases mul_eq_zero.1 h2 with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases h with h | h
  · rw [h, mul_one, sin_pi_int]
  · rw [h, show π * ((m : ℝ) * -1) = -(π * m) by ring, Real.sin_neg, sin_pi_int, neg_zero]

/-- A dual vector is an integer on every row direction. -/
theorem dual_int {k : ℝ²} (hk : k ∈ dualLat 0) :
    (∃ m : ℤ, inner ℝ k (e 0) = m) ∧ (∃ m : ℤ, inner ℝ k (e (π / 3)) = m) ∧ ∃ m : ℤ, inner ℝ k (e (π / 3 + π / 3)) = m := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using mem_dualLat.1 hk _ (e_mem_latVec 0 0)
  · simpa using mem_dualLat.1 hk _ (e_mem_latVec 0 1)
  · have := mem_dualLat.1 hk _ (e_mem_latVec 0 2)
    rwa [show (0 : ℝ) + ((2 : ℤ) : ℝ) * (π / 3) = π / 3 + π / 3 by push_cast; ring] at this

/-- **CHAIN2 Lemma 3.1, off the rows:** `polK k (e t) = 3cot 3t · sin(π⟨k, e t⟩)`. -/
theorem polK_e {k : ℝ²} (hk : k ∈ dualLat 0) {t : ℝ} (ht : Real.sin (3 * t) ≠ 0) :
    polK k (e t) = 3 * (Real.cos (3 * t) / Real.sin (3 * t)) * Real.sin (π * inner ℝ k (e t)) := by
  obtain ⟨h0, h1, h2⟩ := dual_int hk
  have hc := cos_three_mul_eq t
  have hS := sin_three_mul_eq t
  have s0 : Real.sin (t - 0) ≠ 0 := by intro h; apply ht; rw [hS, h]; ring
  have s1 : Real.sin (t - π / 3) ≠ 0 := by intro h; apply ht; rw [hS, h]; ring
  have s2 : Real.sin (t - (π / 3 + π / 3)) ≠ 0 := by intro h; apply ht; rw [hS, h]; ring
  rw [polK, rowTerm_e h0 s0, rowTerm_e h1 s1, rowTerm_e h2 s2, ← mul_div_assoc, hc, hS]
  generalize Real.sin (t - 0) = a0 at *
  generalize Real.sin (t - π / 3) = a1 at *
  generalize Real.sin (t - (π / 3 + π / 3)) = a2 at *
  field_simp

/-- **CHAIN2 Lemma 3.1, on the rows:** the value `(-1)^N π⟨k, J(e t)⟩`, `N = ⟨k, e t⟩`. -/
theorem polK_row {k : ℝ²} (hk : k ∈ dualLat 0) {t : ℝ} (ht : Real.sin (3 * t) = 0) :
    polK k (e t) = Real.cos (π * inner ℝ k (e t)) * (π * inner ℝ k (J (e t))) := by
  obtain ⟨h0, h1, h2⟩ := dual_int hk
  have hc := cos_three_mul_eq t
  have hS := sin_three_mul_eq t
  have hc0 : Real.cos (3 * t) ≠ 0 := by
    intro h
    have := Real.sin_sq_add_cos_sq (3 * t)
    rw [h, ht] at this
    norm_num at this
  rw [ht] at hS
  have hp : Real.sin (t - 0) = 0 ∨ Real.sin (t - π / 3) = 0 ∨ Real.sin (t - (π / 3 + π / 3)) = 0 := by
    have : Real.sin (t - 0) * Real.sin (t - π / 3) * Real.sin (t - (π / 3 + π / 3)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rcases hp with h | h | h
  · have s1 : Real.sin (t - π / 3) ≠ 0 := by intro h'; apply hc0; rw [h, h'] at hc; linarith
    have s2 : Real.sin (t - (π / 3 + π / 3)) ≠ 0 := by intro h'; apply hc0; rw [h, h'] at hc; linarith
    rw [polK, rowTerm_e_zero k h, rowTerm_e h1 s1, rowTerm_e h2 s2, sin_pi_inner_of_zero h0 h]
    ring
  · have s1 : Real.sin (t - 0) ≠ 0 := by intro h'; apply hc0; rw [h, h'] at hc; linarith
    have s2 : Real.sin (t - (π / 3 + π / 3)) ≠ 0 := by intro h'; apply hc0; rw [h, h'] at hc; linarith
    rw [polK, rowTerm_e_zero k h, rowTerm_e h0 s1, rowTerm_e h2 s2, sin_pi_inner_of_zero h1 h]
    ring
  · have s1 : Real.sin (t - 0) ≠ 0 := by intro h'; apply hc0; rw [h, h'] at hc; linarith
    have s2 : Real.sin (t - π / 3) ≠ 0 := by intro h'; apply hc0; rw [h, h'] at hc; linarith
    rw [polK, rowTerm_e_zero k h, rowTerm_e h0 s1, rowTerm_e h1 s2, sin_pi_inner_of_zero h2 h]
    ring

/-- At a row direction `⟨k, e t⟩` is an integer. -/
theorem sin_pi_inner_row {k : ℝ²} (hk : k ∈ dualLat 0) {t : ℝ} (ht : Real.sin (3 * t) = 0) :
    Real.sin (π * inner ℝ k (e t)) = 0 := by
  obtain ⟨h0, h1, h2⟩ := dual_int hk
  have hS := sin_three_mul_eq t
  rw [ht] at hS
  have : Real.sin (t - 0) * Real.sin (t - π / 3) * Real.sin (t - (π / 3 + π / 3)) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact sin_pi_inner_of_zero h0 h
    · exact sin_pi_inner_of_zero h1 h
  · exact sin_pi_inner_of_zero h2 h

theorem rowTerm_neg (n h c s : ℝ) : rowTerm n h (-c) (-s) = -rowTerm n h c s := by
  simp only [rowTerm, mul_neg, Real.cos_neg, sinc_neg, ← sub_eq_add_neg, sub_neg_eq_add]
  ring

theorem polK_neg (k u : ℝ²) : polK k (-u) = -polK k u := by
  simp only [polK, inner_neg_left, rowTerm_neg]
  ring

theorem contDiff_rowTerm (n h : ℝ) {m : WithTop ℕ∞} : ContDiff ℝ m fun x : ℝ × ℝ => rowTerm n h x.1 x.2 := by
  unfold rowTerm
  have hs : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ m f → ContDiff ℝ m fun x => sinc (f x) := fun hf => contDiff_sinc.comp hf
  have hc : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ m f → ContDiff ℝ m fun x => Real.cos (f x) := fun hf => Real.contDiff_cos.comp hf
  have h1 : ContDiff ℝ m (fun x : ℝ × ℝ => x.1) := contDiff_fst
  have h2 : ContDiff ℝ m (fun x : ℝ × ℝ => x.2) := contDiff_snd
  have k : ∀ a : ℝ, ContDiff ℝ m (fun _ : ℝ × ℝ => a) := fun a => contDiff_const
  exact h1.mul ((((k _).mul (hc ((k _).mul h1))).mul (hs ((k _).mul h2))).add
    (((((hc ((k _).mul h2)).mul (h2.div_const 2)).mul (k _)).mul (k _)).mul
      ((hs ((k _).mul ((k _).add h1))).sub (hs ((k _).mul ((k _).sub h1))))))

theorem contDiff_polK (k : ℝ²) {m : WithTop ℕ∞} : ContDiff ℝ m (polK k) := by
  have hi : ∀ a : ℝ², ContDiff ℝ m (fun u : ℝ² => inner ℝ u a) := fun a => contDiff_id.inner ℝ contDiff_const
  have h : ∀ (n h : ℝ) (a b : ℝ²), ContDiff ℝ m fun u : ℝ² => rowTerm n h (inner ℝ u a) (inner ℝ u b) := fun n h a b =>
    (contDiff_rowTerm n h).comp ((hi a).prodMk (hi b))
  exact ((h _ _ _ _).add (h _ _ _ _)).add (h _ _ _ _)

end

end E99Hoop
