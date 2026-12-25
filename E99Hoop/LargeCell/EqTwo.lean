module

public import E99Hoop.LargeCell.EqOne

@[expose] public section

/-!
# E99Hoop, Section 1: the second equation of Lemma 1.22, on an arc (Lean push HLARGE, piece EQTWO)

`etV`: the places j of the circle in the cone from a to b, farther than w from its two ends. The sum of `rimNet` over them is o(R) by
saturation (`et_sum_rimNet_le`). On the other hand it is, strip by strip, minus the signed net number: the tents of `etV` add up to the
indicator of the cone, but near the ends and inside (`et_sum_tent`), and against the tangent at such a place a strip whose direction is
near one of the six has the constant sign given (`et_sign`). `et_point` is the comparison for one strip, `eqTwo` the sum.
-/

open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT hullCentre)
open E99Hoop.SecOne

namespace E99Hoop.LargeC

noncomputable section

/- ### Angles in a cone -/

/-- A unit vector of the cone is `e t` with t between a and b. -/
theorem et_angle {a b : ℝ} (hab : a < b) {x : ℝ} (hx : e x ∈ cone a b) :
    ∃ t, a ≤ t ∧ t < b ∧ e x = e t := by
  have hpi := Real.pi_pos
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos x a
  obtain ⟨h1, h2⟩ := hn
  rw [zsmul_eq_mul] at h1 h2
  have he : e x = e (x + n * (2 * Real.pi)) := (e_add_int_two_pi x n).symm
  rw [he] at hx
  generalize x + n * (2 * Real.pi) = t at h1 h2 he hx
  obtain ⟨h3, h4⟩ := hx
  rw [cross_e_e] at h3 h4
  have h5 : t ≤ a + Real.pi := by
    by_contra hn
    push Not at hn
    have := Real.sin_neg_of_neg_of_neg_pi_lt (x := t - a - 2 * Real.pi) (by linarith) (by linarith)
    rw [Real.sin_sub_two_pi] at this
    linarith
  refine ⟨t, h1, ?_, he⟩
  by_contra hn
  push Not at hn
  have := Real.sin_nonneg_of_nonneg_of_le_pi (x := t - b) (by linarith) (by linarith)
  rw [show b - t = -(t - b) by ring, Real.sin_neg] at h4
  linarith

theorem et_norm_e_sub (s t : ℝ) : ‖e s - e t‖ ≤ |s - t| := by
  refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
  rw [norm_sub_sq_real, norm_e, norm_e, inner_e_e, sq_abs]
  have := Real.one_sub_sq_div_two_le_cos (x := s - t)
  linarith

/-- On the part of the cone farther than w from the ends a cosine that is positive on the arc is bounded below. -/
theorem et_margin {a b w α τ : ℝ} (hab : a < b) (hw : 0 < w)
    (h : ∀ t ∈ Set.Ioo a b, 0 < τ * Real.cos (t - α)) :
    ∃ m > 0, ∀ x : ℝ, e x ∈ cone a b → w < ‖e x - e a‖ → w < ‖e x - e b‖ → m ≤ τ * inner ℝ (e x) (e α) := by
  obtain ⟨m, hm, hm'⟩ := (isCompact_Icc (a := a + w) (b := b - w)).exists_forall_le' (f := fun t => τ * Real.cos (t - α))
    (a := 0) (by fun_prop) (fun t ht => h t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  refine ⟨m, hm, fun x hx ha hb' => ?_⟩
  obtain ⟨t, h1, h2, he⟩ := et_angle hab hx
  rw [he] at ha hb' ⊢
  rw [inner_e_e]
  have h3 := ha.trans_le (et_norm_e_sub t a)
  have h4 := hb'.trans_le (et_norm_e_sub t b)
  rw [abs_of_nonneg (by linarith)] at h3
  rw [abs_of_neg (by linarith)] at h4
  exact hm' t ⟨by linarith, by linarith⟩

/- ### The six signs -/

/-- The signs of the cosines against the six directions. -/
def etS (s₀ s₁ s₂ : ℝ) : ℕ → ℝ
  | 0 => s₀
  | 1 => -s₂
  | 2 => s₁
  | 3 => -s₀
  | 4 => s₂
  | _ => -s₁

theorem etS_cases {s₀ s₁ s₂ : ℝ} (h0 : s₀ = 1 ∨ s₀ = -1) (h1 : s₁ = 1 ∨ s₁ = -1) (h2 : s₂ = 1 ∨ s₂ = -1) (j : ℕ) :
    etS s₀ s₁ s₂ j = 1 ∨ etS s₀ s₁ s₂ j = -1 := by
  unfold etS
  split <;> rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> norm_num

theorem et_six_angles (ω : ℝ) : ω + ((0 : ℕ) : ℝ) * (Real.pi / 3) = ω ∧
    ω + ((1 : ℕ) : ℝ) * (Real.pi / 3) = ω - 2 * Real.pi / 3 + Real.pi ∧
    ω + ((2 : ℕ) : ℝ) * (Real.pi / 3) = ω + 2 * Real.pi / 3 ∧ ω + ((3 : ℕ) : ℝ) * (Real.pi / 3) = ω + Real.pi ∧
    ω + ((4 : ℕ) : ℝ) * (Real.pi / 3) = ω - 2 * Real.pi / 3 + Real.pi + Real.pi ∧
    ω + ((5 : ℕ) : ℝ) * (Real.pi / 3) = ω + 2 * Real.pi / 3 + Real.pi := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring

theorem etS_pos {ω s₀ s₁ s₂ t : ℝ} (h : 0 < s₀ * Real.cos (t - ω) ∧ 0 < s₁ * Real.cos (t - (ω + 2 * Real.pi / 3)) ∧
      0 < s₂ * Real.cos (t - (ω - 2 * Real.pi / 3))) {j : ℕ} (hj : j < 6) :
    0 < etS s₀ s₁ s₂ j * Real.cos (t - (ω + (j : ℕ) * (Real.pi / 3))) := by
  obtain ⟨g0, g1, g2⟩ := h
  have hc : ∀ α, Real.cos (t - (α + Real.pi)) = -Real.cos (t - α) := fun α => by
    rw [← sub_sub, Real.cos_sub_pi]
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := et_six_angles ω
  interval_cases j
  · rw [a0]; exact g0
  · rw [a1, hc]; simp only [etS]; linarith
  · rw [a2]; exact g1
  · rw [a3, hc]; simp only [etS]; linarith
  · rw [a4, hc, hc, neg_neg]; exact g2
  · rw [a5, hc]; simp only [etS]; linarith

/-- The signed net numbers of the six families are twice those of the three. -/
theorem et_six (S : LexSeq) (k : ℕ) (K : Set ℝ²) (ω s₀ s₁ s₂ : ℝ) :
    s₀ * S.net k ω K + s₁ * S.net k (ω + 2 * Real.pi / 3) K + s₂ * S.net k (ω - 2 * Real.pi / 3) K =
      1 / 2 * ∑ j ∈ Finset.range 6, etS s₀ s₁ s₂ j * S.net k (ω + (j : ℕ) * (Real.pi / 3)) K := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := et_six_angles ω
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, a0, a1, a2, a3, a4, a5]
  simp only [eo_net_add_pi, etS]
  ring

/-- The sign of the nearest of the six directions, or 0. -/
def etSgn (f : ℕ → ℝ) (ω : ℝ) (v : ℝ²) : ℝ :=
  ∑ j ∈ Finset.range 6, if ‖v - e (ω + (j : ℕ) * (Real.pi / 3))‖ ≤ 1 / 20 then f j else 0

theorem et_sgn_le {f : ℕ → ℝ} (hf : ∀ j, f j = 1 ∨ f j = -1) (ω : ℝ) (v : ℝ²) : |etSgn f ω v| ≤ 6 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => (1 : ℝ)) (fun j _ => ?_)).trans (by simp))
  split_ifs
  · rcases hf j with h | h <;> rw [h] <;> norm_num
  · rw [abs_zero]
    exact zero_le_one

/-- A direction within θ of one of the `e (ω + mπ/3)` is near exactly one of the six. -/
theorem et_sgn_near (f : ℕ → ℝ) (ω : ℝ) {v : ℝ²} {θ : ℝ} (hθ : θ ≤ 1 / 20) {m : ℤ} (h : ‖v - e (ω + m * (Real.pi / 3))‖ ≤ θ) :
    ∃ j < 6, ‖v - e (ω + (j : ℕ) * (Real.pi / 3))‖ ≤ θ ∧ etSgn f ω v = f j := by
  obtain ⟨j, hj, hm⟩ : ∃ j : ℕ, j < 6 ∧ m = 6 * (m / 6) + j := by
    have h0 := Int.emod_nonneg m (by norm_num : (6 : ℤ) ≠ 0)
    have h6 := Int.emod_lt_of_pos m (by norm_num : (0 : ℤ) < 6)
    refine ⟨(m % 6).toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg h0]
    exact (Int.mul_ediv_add_emod m 6).symm
  have he : e (ω + m * (Real.pi / 3)) = e (ω + (j : ℕ) * (Real.pi / 3)) := by
    rw [← e_add_int_two_pi (ω + (j : ℕ) * (Real.pi / 3)) (m / 6)]
    congr 1
    have hm' : (m : ℝ) = 6 * ((m / 6 : ℤ) : ℝ) + (j : ℕ) := by exact_mod_cast hm
    linear_combination (Real.pi / 3) * hm'
  rw [he] at h
  refine ⟨j, hj, h, ?_⟩
  unfold etSgn
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hj), if_pos (h.trans hθ)]
  intro i hi hij
  rw [if_neg]
  intro h'
  have h1 := eo_dir_far ω (Finset.mem_range.1 hi) hj hij
  have h2 : e (ω + (i : ℕ) * (Real.pi / 3)) - e (ω + (j : ℕ) * (Real.pi / 3)) =
      (v - e (ω + (j : ℕ) * (Real.pi / 3))) - (v - e (ω + (i : ℕ) * (Real.pi / 3))) := by abel
  rw [h2] at h1
  linarith [norm_sub_le (v - e (ω + (j : ℕ) * (Real.pi / 3))) (v - e (ω + (i : ℕ) * (Real.pi / 3)))]

/-- The signed net numbers of the six families as one sum over all strips. -/
theorem et_sum_sgn (S : LexSeq) (k : ℕ) (K : Set ℝ²) (ω : ℝ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range 6, f j * S.net k (ω + (j : ℕ) * (Real.pi / 3)) K =
      ∑ p ∈ S.st k, (ind K (S.pl k p) - ind K (S.pl k (S.fin k p))) * etSgn f ω (edir p) := by
  unfold etSgn
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold LexSeq.net LexSeq.fam
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  split_ifs
  · rw [mul_comm]
  · rw [mul_zero]

/- ### The places in the cone -/

/-- The places in the cone from a to b that are farther than w from its ends. -/
def etV (δ a b w : ℝ) : Finset ℕ :=
  (Finset.range (rimM δ)).filter (fun j => rimPt δ j ∈ cone a b ∧ w < ‖rimPt δ j - e a‖ ∧ w < ‖rimPt δ j - e b‖)

/-- The places y where the tents of `etV` don't give the indicator of the cone. -/
def etExc (δ a b w : ℝ) (y : ℝ²) : Prop := ‖y‖ ≤ 1 - δ / 4 ∨ ‖y - e a‖ ≤ 2 * w ∨ ‖y - e b‖ ≤ 2 * w

theorem et_sum_range_le {δ : ℝ} (hT : TentFacts δ) {y : ℝ²} (hy : ‖y‖ ≤ 1 + δ / 4) :
    ∑ j ∈ Finset.range (rimM δ), tent δ j y ≤ 1 := by
  have := hT.sum_eq y hy
  linarith [hT.coreTent_nonneg y]

theorem et_sumV_mem {δ a b w : ℝ} (hT : TentFacts δ) {y : ℝ²} (hy : ‖y‖ ≤ 1 + δ / 4) :
    0 ≤ ∑ j ∈ etV δ a b w, tent δ j y ∧ ∑ j ∈ etV δ a b w, tent δ j y ≤ 1 :=
  ⟨Finset.sum_nonneg (fun j _ => hT.tent_nonneg j y), (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun j _ _ => hT.tent_nonneg j y)).trans (et_sum_range_le hT hy)⟩

theorem et_sum_tent {δ a b w : ℝ} (hT : TentFacts δ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 10) (hδw : 4 * δ ≤ w) (hab : a < b)
    (hb : b ≤ a + Real.pi / 2) {y : ℝ²} (hy : ‖y‖ ≤ 1 + δ / 4) (hx : ¬ etExc δ a b w y) :
    ∑ j ∈ etV δ a b w, tent δ j y = ind (cone a b) y := by
  unfold etExc at hx
  push Not at hx
  obtain ⟨h1, h2, h3⟩ := hx
  have hsum : ∑ j ∈ Finset.range (rimM δ), tent δ j y = 1 := by
    have := hT.sum_eq y hy
    rwa [hT.core_zero y h1.le, zero_add] at this
  have hj : ∀ j, tent δ j y ≠ 0 → ind (cone a b) (rimPt δ j) = ind (cone a b) y ∧ w < ‖rimPt δ j - e a‖ ∧ w < ‖rimPt δ j - e b‖ := by
    intro j hne
    have hs := hT.supp j y hne
    have hn : ‖rimPt δ j‖ = 1 := norm_e _
    have ht : ∀ u : ℝ², 2 * w < ‖y - u‖ → w < ‖rimPt δ j - u‖ := fun u hu => by
      have : y - u = (y - rimPt δ j) + (rimPt δ j - u) := by abel
      rw [this] at hu
      linarith [norm_add_le (y - rimPt δ j) (rimPt δ j - u)]
    refine ⟨?_, ht _ h2, ht _ h3⟩
    by_contra hne'
    rcases cone_boundary hab hb hδ.le hδ1 (y := y) (y' := rimPt δ j) (abs_le.2 ⟨by linarith, by linarith⟩)
      (by rw [hn, sub_self, abs_zero]; exact hδ.le) hs.le (Ne.symm hne') with h | h
    · linarith
    · linarith
  by_cases hc : y ∈ cone a b
  · rw [ind, if_pos hc, ← hsum]
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun j hj1 hj2 => ?_)
    by_contra hne
    obtain ⟨g1, g2, g3⟩ := hj j hne
    refine hj2 (Finset.mem_filter.2 ⟨hj1, ?_, g2, g3⟩)
    by_contra hn
    rw [ind, ind, if_neg hn, if_pos hc] at g1
    exact zero_ne_one g1
  · rw [ind, if_neg hc]
    refine Finset.sum_eq_zero (fun j hj1 => ?_)
    by_contra hne
    obtain ⟨g1, -, -⟩ := hj j hne
    rw [ind, ind, if_neg hc, if_pos (Finset.mem_filter.1 hj1).2.1] at g1
    exact one_ne_zero g1

theorem et_abs_ind_sub {δ a b w : ℝ} (hT : TentFacts δ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 10) (hδw : 4 * δ ≤ w) (hab : a < b)
    (hb : b ≤ a + Real.pi / 2) {y : ℝ²} (hy : ‖y‖ ≤ 1 + δ / 4) :
    |ind (cone a b) y - ∑ j ∈ etV δ a b w, tent δ j y| ≤ if etExc δ a b w y then 1 else 0 := by
  split_ifs with hx
  · obtain ⟨h1, h2⟩ := et_sumV_mem (a := a) (b := b) (w := w) hT hy
    have h3 : 0 ≤ ind (cone a b) y ∧ ind (cone a b) y ≤ 1 := by
      unfold ind
      split_ifs <;> norm_num
    rw [abs_le]
    constructor <;> linarith [h3.1, h3.2]
  · rw [et_sum_tent hT hδ hδ1 hδw hab hb hy hx, sub_self, abs_zero]

/-- The tangent at a place of `etV` against a direction near one with a margin. -/
theorem et_sign {δ a b w α τ m : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (hm : ∀ x : ℝ, e x ∈ cone a b → w < ‖e x - e a‖ → w < ‖e x - e b‖ → m ≤ τ * inner ℝ (e x) (e α))
    {v : ℝ²} (hv : ‖v - e α‖ < m) {j : ℕ} (hj : j ∈ etV δ a b w) : Real.sign (cross (rimTan δ j) v) = -τ := by
  obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hj
  have h4 := hm _ h1 h2 h3
  have h5 : cross (rimTan δ j) v = -(inner ℝ (rimPt δ j) (e α) + inner ℝ (rimPt δ j) (v - e α)) := by
    rw [← inner_add_right, add_sub_cancel]
    unfold rimTan
    simp only [cross, inner_eq, J_zero_coord, J_one_coord]
    ring
  have h6 := abs_le.1 (abs_real_inner_le_norm (rimPt δ j) (v - e α))
  have hn : ‖rimPt δ j‖ = 1 := norm_e _
  rw [hn, one_mul] at h6
  change m ≤ τ * inner ℝ (rimPt δ j) (e α) at h4
  rcases hτ with rfl | rfl
  · exact Real.sign_of_neg (by rw [h5]; linarith [h6.1])
  · rw [neg_neg]
    exact Real.sign_of_pos (by rw [h5]; linarith [h6.2])

/- ### Saturation -/

theorem et_sum_rimNet {A : Finset ℝ²} {o : ℝ²} {R δ : ℝ} (V : Finset ℕ) : ∑ j ∈ V, rimNet A o R δ j =
    1 / 2 * ∑ p ∈ strips A, ∑ j ∈ V, (tent δ j (place o R p) - tent δ j (place o R (hopEnd (core A) p))) *
      Real.sign (cross (rimTan δ j) (edir p)) := by
  unfold rimNet
  rw [← Finset.mul_sum, Finset.sum_comm]

/-- One `rimNet` is at most half the number of the strips with an end near the place. -/
theorem et_rimNet_le {A : Finset ℝ²} {o : ℝ²} {R δ B : ℝ} (hT : TentFacts δ) (hδ : 0 < δ)
    (hpl : ∀ p ∈ strips A, ‖place o R p‖ ≤ 1 + δ / 4 ∧ ‖place o R (hopEnd (core A) p)‖ ≤ 1 + δ / 4) (j : ℕ)
    (h1 : (((strips A).filter (fun p => ‖place o R p - rimPt δ j‖ ≤ δ)).card : ℝ) ≤ B)
    (h2 : (((strips A).filter (fun p => ‖place o R (hopEnd (core A) p) - rimPt δ j‖ ≤ δ)).card : ℝ) ≤ B) :
    |rimNet A o R δ j| ≤ B := by
  have ht : ∀ y : ℝ², ‖y‖ ≤ 1 + δ / 4 → tent δ j y ≤ if ‖y - rimPt δ j‖ ≤ δ then 1 else 0 := fun y hy => by
    split_ifs with h
    · exact tent_le_one hT hδ j hy
    · by_contra hn
      push Not at hn
      exact h (hT.supp j y hn.ne').le
  unfold rimNet
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h3 : |∑ p ∈ strips A, (tent δ j (place o R p) - tent δ j (place o R (hopEnd (core A) p))) *
      Real.sign (cross (rimTan δ j) (edir p))| ≤ ∑ p ∈ strips A, ((if ‖place o R p - rimPt δ j‖ ≤ δ then 1 else 0) +
        if ‖place o R (hopEnd (core A) p) - rimPt δ j‖ ≤ δ then 1 else 0) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p hp => ?_))
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (abs_real_sign_le_one _)).trans ?_
    have g1 := ht _ (hpl p hp).1
    have g2 := ht _ (hpl p hp).2
    have g3 := hT.tent_nonneg j (place o R p)
    have g4 := hT.tent_nonneg j (place o R (hopEnd (core A) p))
    rw [abs_le]
    constructor <;> linarith
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole] at h3
  linarith

theorem et_sum_rimNet_le {A : Finset ℝ²} {o : ℝ²} {R δ B ε : ℝ} {V Bad : Finset ℕ} (hV : V ⊆ Finset.range (rimM δ))
    (hB : Bad ⊆ Finset.range (rimM δ)) (hone : ∀ j ∈ Finset.range (rimM δ), |rimNet A o R δ j| ≤ B)
    (hsat : ∑ j ∈ Finset.range (rimM δ) \ Bad, |rimNet A o R δ j| ≤ ε) : |∑ j ∈ V, rimNet A o R δ j| ≤ ε + Bad.card * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg hV (fun _ _ _ => abs_nonneg _)).trans ?_
  rw [← Finset.sum_sdiff hB]
  refine add_le_add hsat ((Finset.sum_le_card_nsmul _ _ B (fun j hj => hone j (hB hj))).trans (le_of_eq ?_))
  rw [nsmul_eq_mul]

/- ### One strip -/

/-- The part of one strip: the signed difference of the indicators, less that of the tents. -/
def etTerm (δ a b w ω : ℝ) (f : ℕ → ℝ) (y y' v : ℝ²) : ℝ := (ind (cone a b) y - ind (cone a b) y') * etSgn f ω v +
  ∑ j ∈ etV δ a b w, (tent δ j y - tent δ j y') * Real.sign (cross (rimTan δ j) v)

theorem et_term_near {δ a b w ω θ m : ℝ} {f : ℕ → ℝ} (hT : TentFacts δ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 10) (hδw : 4 * δ ≤ w)
    (hab : a < b) (hb : b ≤ a + Real.pi / 2) (hf : ∀ j, f j = 1 ∨ f j = -1)
    (hm : ∀ i < 6, ∀ x : ℝ, e x ∈ cone a b → w < ‖e x - e a‖ → w < ‖e x - e b‖ →
      m ≤ f i * inner ℝ (e x) (e (ω + (i : ℕ) * (Real.pi / 3)))) (hθ : θ ≤ 1 / 20) (hθm : θ < m)
    {y y' v : ℝ²} (hy : ‖y‖ ≤ 1 + δ / 4) (hy' : ‖y'‖ ≤ 1 + δ / 4) {n : ℤ} (hv : ‖v - e (ω + n * (Real.pi / 3))‖ ≤ θ) :
    |etTerm δ a b w ω f y y' v| ≤ (if etExc δ a b w y then 1 else 0) + if etExc δ a b w y' then 1 else 0 := by
  obtain ⟨i, hi, h1, h2⟩ := et_sgn_near f ω hθ hv
  have h3 : ∑ j ∈ etV δ a b w, (tent δ j y - tent δ j y') * Real.sign (cross (rimTan δ j) v) =
      -(f i * (∑ j ∈ etV δ a b w, tent δ j y - ∑ j ∈ etV δ a b w, tent δ j y')) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [et_sign (hf i) (hm i hi) (h1.trans_lt hθm) hj]
    ring
  have h4 : etTerm δ a b w ω f y y' v = f i * ((ind (cone a b) y - ∑ j ∈ etV δ a b w, tent δ j y) -
      (ind (cone a b) y' - ∑ j ∈ etV δ a b w, tent δ j y')) := by
    unfold etTerm
    rw [h2, h3]
    ring
  have h5 : |f i| = 1 := by rcases hf i with h | h <;> rw [h] <;> norm_num
  rw [h4, abs_mul, h5, one_mul]
  exact (abs_sub _ _).trans (add_le_add (et_abs_ind_sub hT hδ hδ1 hδw hab hb hy) (et_abs_ind_sub hT hδ hδ1 hδw hab hb hy'))

theorem et_term_le {δ a b w ω : ℝ} {f : ℕ → ℝ} (hf : ∀ j, f j = 1 ∨ f j = -1) {y y' v : ℝ²} :
    |etTerm δ a b w ω f y y' v| ≤ 6 * |ind (cone a b) y - ind (cone a b) y'| + ∑ j ∈ etV δ a b w, |tent δ j y - tent δ j y'| := by
  unfold etTerm
  refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))))
  · rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (et_sgn_le hf ω v) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_real_sign_le_one _)

theorem et_term_long {δ a b w ω : ℝ} {f : ℕ → ℝ} (hT : TentFacts δ) (hf : ∀ j, f j = 1 ∨ f j = -1) {y y' v : ℝ²}
    (hy : ‖y‖ ≤ 1 + δ / 4) (hy' : ‖y'‖ ≤ 1 + δ / 4) : |etTerm δ a b w ω f y y' v| ≤ 8 := by
  have h1 := et_term_le (δ := δ) (a := a) (b := b) (w := w) (ω := ω) hf (y := y) (y' := y') (v := v)
  have h2 := eo_abs_ind_sub_le (cone a b) y y'
  have h3 : ∑ j ∈ etV δ a b w, |tent δ j y - tent δ j y'| ≤ ∑ j ∈ etV δ a b w, tent δ j y + ∑ j ∈ etV δ a b w, tent δ j y' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have g1 := hT.tent_nonneg j y
    have g2 := hT.tent_nonneg j y'
    rw [abs_le]
    constructor <;> linarith
  linarith [(et_sumV_mem (a := a) (b := b) (w := w) hT hy).2, (et_sumV_mem (a := a) (b := b) (w := w) hT hy').2]

theorem et_term_short {δ a b w ω l : ℝ} {f : ℕ → ℝ} (hT : TentFacts δ) (hδ : 0 < δ) (hf : ∀ j, f j = 1 ∨ f j = -1) {y y' v : ℝ²}
    (hy : ‖y‖ ≤ 1 + δ / 4) (hy' : ‖y'‖ ≤ 1 + δ / 4) (hl : ‖y - y'‖ ≤ l) :
    |etTerm δ a b w ω f y y' v| ≤ (if ind (cone a b) y ≠ ind (cone a b) y' then 6 else 0) + rimM δ * (tentLip δ * l) := by
  refine (et_term_le hf).trans (add_le_add ?_ ?_)
  · split_ifs with h
    · linarith [eo_abs_ind_sub_le (cone a b) y y']
    · rw [not_not.1 h, sub_self, abs_zero, mul_zero]
  · have h1 : ∑ j ∈ etV δ a b w, |tent δ j y - tent δ j y'| ≤ ∑ _j ∈ Finset.range (rimM δ), tentLip δ * l := by
      refine (Finset.sum_le_sum (fun j _ => ?_)).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => ?_))
      · exact (hT.lip j y y' hy hy').trans (mul_le_mul_of_nonneg_left hl (tentLip_nonneg hδ))
      · exact mul_nonneg (tentLip_nonneg hδ) ((norm_nonneg _).trans hl)
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1

/-- The comparison for one strip. -/
theorem et_point {δ a b w ω θ m c l : ℝ} {f : ℕ → ℝ} (hT : TentFacts δ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 10) (hδw : 4 * δ ≤ w)
    (hab : a < b) (hb : b ≤ a + Real.pi / 2) (hf : ∀ j, f j = 1 ∨ f j = -1)
    (hm : ∀ i < 6, ∀ x : ℝ, e x ∈ cone a b → w < ‖e x - e a‖ → w < ‖e x - e b‖ →
      m ≤ f i * inner ℝ (e x) (e (ω + (i : ℕ) * (Real.pi / 3)))) (hθ : θ ≤ 1 / 20) (hθm : θ < m) (hc : 0 ≤ c)
    {y y' v : ℝ²} (hy : ‖y‖ ≤ 1 + δ / 4) (hy' : ‖y'‖ ≤ 1 + δ / 4) (hl : l < c → ‖y - y'‖ ≤ c) :
    |etTerm δ a b w ω f y y' v| ≤ (if etExc δ a b w y then 1 else 0) + (if etExc δ a b w y' then 1 else 0) +
      (if c ≤ l ∧ ∀ n : ℤ, θ < ‖v - e (ω + n * (Real.pi / 3))‖ then 8 else 0) +
      (if l < c ∧ ind (cone a b) y ≠ ind (cone a b) y' then 6 else 0) + rimM δ * (tentLip δ * c) := by
  have g0 : 0 ≤ rimM δ * (tentLip δ * c) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (tentLip_nonneg hδ) hc)
  have g1 : (0 : ℝ) ≤ if etExc δ a b w y then 1 else 0 := by split_ifs <;> norm_num
  have g2 : (0 : ℝ) ≤ if etExc δ a b w y' then 1 else 0 := by split_ifs <;> norm_num
  have g3 : (0 : ℝ) ≤ if c ≤ l ∧ ∀ n : ℤ, θ < ‖v - e (ω + n * (Real.pi / 3))‖ then 8 else 0 := by split_ifs <;> norm_num
  have g4 : (0 : ℝ) ≤ if l < c ∧ ind (cone a b) y ≠ ind (cone a b) y' then 6 else 0 := by split_ifs <;> norm_num
  by_cases hnear : ∃ n : ℤ, ‖v - e (ω + n * (Real.pi / 3))‖ ≤ θ
  · obtain ⟨n, hn⟩ := hnear
    linarith [et_term_near hT hδ hδ1 hδw hab hb hf hm hθ hθm hy hy' hn]
  · push Not at hnear
    rcases lt_or_ge l c with h | h
    · have h1 := et_term_short (a := a) (b := b) (w := w) (ω := ω) (v := v) hT hδ hf hy hy' (hl h)
      have h2 : (if ind (cone a b) y ≠ ind (cone a b) y' then (6 : ℝ) else 0) =
          if l < c ∧ ind (cone a b) y ≠ ind (cone a b) y' then 6 else 0 := by simp only [h, true_and]
      rw [h2] at h1
      linarith
    · rw [if_pos (⟨h, hnear⟩ : c ≤ l ∧ _)] at g3 ⊢
      linarith [et_term_long (a := a) (b := b) (w := w) (ω := ω) (v := v) hT hf hy hy']

/- ### The equation -/

theorem et_card_exc {ι : Type*} (s : Finset ι) (g : ι → ℝ²) {δ a b w B C : ℝ}
    (h1 : ((s.filter (fun p => ‖g p‖ ≤ 1 - δ / 4)).card : ℝ) ≤ B) (h2 : ((s.filter (fun p => ‖g p - e a‖ ≤ 2 * w)).card : ℝ) ≤ C)
    (h3 : ((s.filter (fun p => ‖g p - e b‖ ≤ 2 * w)).card : ℝ) ≤ C) :
    ((s.filter (fun p => etExc δ a b w (g p))).card : ℝ) ≤ B + 2 * C := by
  have h : ((s.filter (fun p => etExc δ a b w (g p))).card : ℝ) ≤ (s.filter (fun p => ‖g p‖ ≤ 1 - δ / 4)).card +
      ((s.filter (fun p => ‖g p - e a‖ ≤ 2 * w)).card + (s.filter (fun p => ‖g p - e b‖ ≤ 2 * w)).card) := by
    have hsub : s.filter (fun p => etExc δ a b w (g p)) ⊆ s.filter (fun p => ‖g p‖ ≤ 1 - δ / 4) ∪
        (s.filter (fun p => ‖g p - e a‖ ≤ 2 * w) ∪ s.filter (fun p => ‖g p - e b‖ ≤ 2 * w)) := fun p hp => by
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      simp only [Finset.mem_union, Finset.mem_filter, hp1, true_and]
      exact hp2
    exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  linarith

/-- The common margin for the six directions. -/
theorem et_margins {a b w ω : ℝ} {f : ℕ → ℝ} (hab : a < b) (hw : 0 < w)
    (h : ∀ i < 6, ∀ t ∈ Set.Ioo a b, 0 < f i * Real.cos (t - (ω + (i : ℕ) * (Real.pi / 3)))) :
    ∃ m > 0, ∀ i < 6, ∀ x : ℝ, e x ∈ cone a b → w < ‖e x - e a‖ → w < ‖e x - e b‖ →
      m ≤ f i * inner ℝ (e x) (e (ω + (i : ℕ) * (Real.pi / 3))) := by
  have h1 : ∀ i : Fin 6, ∃ m > 0, ∀ x : ℝ, e x ∈ cone a b → w < ‖e x - e a‖ → w < ‖e x - e b‖ →
      m ≤ f i * inner ℝ (e x) (e (ω + ((i : ℕ) : ℝ) * (Real.pi / 3))) := fun i => et_margin hab hw (h i i.2)
  choose m hm hm' using h1
  refine ⟨Finset.univ.inf' Finset.univ_nonempty m, (Finset.lt_inf'_iff _).2 (fun i _ => hm i), fun i hi x h1 h2 h3 => ?_⟩
  exact (Finset.inf'_le _ (Finset.mem_univ (⟨i, hi⟩ : Fin 6))).trans (hm' ⟨i, hi⟩ x h1 h2 h3)

end

/-- **The second equation of Lemma 1.22 on the arc from a to b.** -/
theorem eqTwo (S : LexSeq) {ω : ℝ} (hP : IsPhase S ω) {a b : ℝ} (hab : a < b) (hb : b ≤ a + Real.pi / 2) {s₀ s₁ s₂ : ℝ}
    (h0 : s₀ = 1 ∨ s₀ = -1) (h1 : s₁ = 1 ∨ s₁ = -1) (h2 : s₂ = 1 ∨ s₂ = -1)
    (h : ∀ θ ∈ Set.Ioo a b, 0 < s₀ * Real.cos (θ - ω) ∧ 0 < s₁ * Real.cos (θ - (ω + 2 * Real.pi / 3)) ∧
      0 < s₂ * Real.cos (θ - (ω - 2 * Real.pi / 3))) : EqTwo S ω a b s₀ s₁ s₂ := by
  unfold EqTwo
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hf := etS_cases h0 h1 h2
  obtain ⟨w, hw0, hw1⟩ : ∃ w > 0, w = ε / 10000 := ⟨_, by positivity, rfl⟩
  obtain ⟨m, hm0, hm⟩ := et_margins (f := etS s₀ s₁ s₂) (ω := ω) hab hw0 (fun i hi t ht => etS_pos (h t ht) hi)
  obtain ⟨ε', hε0, hε1, hε2, hε3⟩ : ∃ ε' > 0, ε' ≤ ε / 1000 ∧ ε' ≤ w ∧ ε' ≤ 1 :=
    ⟨min (min (ε / 1000) w) 1, lt_min (lt_min (by positivity) hw0) one_pos, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  obtain ⟨δ, κ, c₀, hδ, hδε, -, -, -, hT, hsat⟩ := S.sat hε0 hε3
  have hδ1 : δ ≤ 1 / 10 := by linarith
  have hδw : 4 * δ ≤ w := by linarith
  obtain ⟨θ, hθ0, hθ1, hθm⟩ : ∃ θ > 0, θ ≤ 1 / 20 ∧ θ < m :=
    ⟨min (1 / 20) (m / 2), lt_min (by norm_num) (by linarith), min_le_left _ _, (min_le_right _ _).trans_lt (by linarith)⟩
  obtain ⟨c₁, hc₁, hshort⟩ := cone_cross_short S hab hb (η := ε / 100) (by linarith)
  have hL : 0 ≤ (rimM δ : ℝ) * tentLip δ := mul_nonneg (Nat.cast_nonneg _) (tentLip_nonneg hδ)
  obtain ⟨c, hc0, hc1, hc2⟩ : ∃ c > 0, c ≤ c₁ ∧ (rimM δ : ℝ) * (tentLip δ * c) ≤ ε / 100 := by
    have hq : 0 < ε / 100 / (rimM δ * tentLip δ + 1) := by positivity
    refine ⟨min c₁ (ε / 100 / (rimM δ * tentLip δ + 1)), lt_min hc₁ hq, min_le_left _ _, ?_⟩
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hL).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have hballs : ∀ᶠ k in U, ∀ j ∈ Finset.range (rimM δ),
      (((S.st k).filter (fun p => ‖S.pl k p - rimPt δ j‖ ≤ δ)).card : ℝ) ≤ 200 * δ * S.R k ∧
      (((S.st k).filter (fun p => ‖S.pl k (S.fin k p) - rimPt δ j‖ ≤ δ)).card : ℝ) ≤ 200 * δ * S.R k :=
    (Filter.eventually_all_finset _).2 (fun j _ => (S.ball_start (norm_e _) hδ).and (S.ball_end (norm_e _) hδ))
  filter_upwards [hsat, hballs, hshort, hP θ hθ0 c hc0 (ε / 100) (by linarith), S.pl_st_le (κ := δ / 4) (by linarith),
    S.inner_start (r := 1 - δ / 4) (by linarith) (ε / 100) (by linarith),
    S.inner_end (r := 1 - δ / 4) (by linarith) (ε / 100) (by linarith),
    (S.ball_start (norm_e a) (w := 2 * w) (by linarith)).and (S.ball_start (norm_e b) (w := 2 * w) (by linarith)),
    (S.ball_end (norm_e a) (w := 2 * w) (by linarith)).and (S.ball_end (norm_e b) (w := 2 * w) (by linarith))]
    with k hk hball hsh hph hpl hin1 hin2 hst hen
  have hR := S.R_pos k
  obtain ⟨-, Bad, hBad, hBc, -, -, hnet⟩ := hk
  -- the sum over the places
  have hV : |∑ j ∈ etV δ a b w, rimNet (S.A k) (S.o k) (S.R k) δ j| ≤ ε' * S.R k + Bad.card * (200 * δ * S.R k) :=
    et_sum_rimNet_le (Finset.filter_subset _ _) hBad
      (fun j hj => et_rimNet_le hT hδ hpl j (hball j hj).1 (hball j hj).2) hnet
  have hV' : (Bad.card : ℝ) * (200 * δ * S.R k) ≤ 200 * (ε' * S.R k) := by
    have := mul_le_mul_of_nonneg_right hBc hR.le
    linarith
  have hV'' : ε' * S.R k ≤ ε / 1000 * S.R k := mul_le_mul_of_nonneg_right hε1 hR.le
  -- the sum over the strips
  have hid : s₀ * S.net k ω (cone a b) + s₁ * S.net k (ω + 2 * Real.pi / 3) (cone a b) + s₂ * S.net k (ω - 2 * Real.pi / 3) (cone a b) +
      ∑ j ∈ etV δ a b w, rimNet (S.A k) (S.o k) (S.R k) δ j =
      1 / 2 * ∑ p ∈ S.st k, etTerm δ a b w ω (etS s₀ s₁ s₂) (S.pl k p) (S.pl k (S.fin k p)) (edir p) := by
    rw [et_six, et_sum_sgn, et_sum_rimNet, ← mul_add]
    unfold etTerm
    rw [Finset.sum_add_distrib]
    rfl
  have hterm : ∀ p ∈ S.st k, |etTerm δ a b w ω (etS s₀ s₁ s₂) (S.pl k p) (S.pl k (S.fin k p)) (edir p)| ≤
      (if etExc δ a b w (S.pl k p) then 1 else 0) + (if etExc δ a b w (S.pl k (S.fin k p)) then 1 else 0) +
      (if c * S.R k ≤ S.len k p ∧ ∀ n : ℤ, θ < ‖edir p - e (ω + n * (Real.pi / 3))‖ then 8 else 0) +
      (if (S.len k p : ℝ) < c₁ * S.R k ∧ ind (cone a b) (S.pl k p) ≠ ind (cone a b) (S.pl k (S.fin k p)) then 6 else 0) + ε / 100 := by
    intro p hp
    have g := et_point (l := S.len k p / S.R k) hT hδ hδ1 hδw hab hb hf hm hθ1 hθm hc0.le (hpl p hp).1 (hpl p hp).2 (v := edir p)
      (fun hl => (S.norm_pl_sub_le hp).trans hl.le)
    have g4 : (if c ≤ S.len k p / S.R k ∧ ∀ n : ℤ, θ < ‖edir p - e (ω + n * (Real.pi / 3))‖ then (8 : ℝ) else 0) =
        if c * S.R k ≤ S.len k p ∧ ∀ n : ℤ, θ < ‖edir p - e (ω + n * (Real.pi / 3))‖ then 8 else 0 := by
      simp only [le_div_iff₀ hR]
    rw [g4] at g
    have g5 : (if (S.len k p : ℝ) / S.R k < c ∧ ind (cone a b) (S.pl k p) ≠ ind (cone a b) (S.pl k (S.fin k p)) then (6 : ℝ) else 0) ≤
        if (S.len k p : ℝ) < c₁ * S.R k ∧ ind (cone a b) (S.pl k p) ≠ ind (cone a b) (S.pl k (S.fin k p)) then 6 else 0 := by
      by_cases hq : (S.len k p : ℝ) / S.R k < c ∧ ind (cone a b) (S.pl k p) ≠ ind (cone a b) (S.pl k (S.fin k p))
      · rw [if_pos hq, if_pos ⟨((div_lt_iff₀ hR).1 hq.1).trans_le (mul_le_mul_of_nonneg_right hc1 hR.le), hq.2⟩]
      · rw [if_neg hq]
        split_ifs <;> norm_num
    linarith
  have hsum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, Finset.sum_const,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at hsum
  have c1 := et_card_exc (S.st k) (fun p => S.pl k p) hin1 hst.1 hst.2
  have c2 := et_card_exc (S.st k) (fun p => S.pl k (S.fin k p)) hin2 hen.1 hen.2
  have c3 := mul_le_mul_of_nonneg_right (S.card_st_le k) (by positivity : 0 ≤ ε / 100)
  have hw' : w * S.R k = ε / 10000 * S.R k := by rw [hw1]
  have hpos : 0 < ε * S.R k := mul_pos hε hR
  have hT1 := abs_le.1 hV
  have hT2 := abs_le.1 hsum
  rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hR, inv_mul_lt_iff₀ hR, abs_lt]
  constructor <;> linarith [hT1.1, hT1.2, hT2.1, hT2.2]

end E99Hoop.LargeC
