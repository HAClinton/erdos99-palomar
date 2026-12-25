module

public import E99Hoop.LargeCell.RimArc
public import E99Hoop.LargeCell.Cone

@[expose] public section

/-!
# E99Hoop, Section 1: the first equation of Lemma 1.22, sharp, on an arc (Lean push HLARGE, piece EQONE)

`sum_edgesT_eq` for the odd function `ind J (S.pl k p) • edir p`, J the cone from a to b: the sides of F give `R (e b - e a)`
(`eo_rimArc`), the exceptional cells o(R) (`eo_cells`), the strips the three families up to o(R) (`eo_strips`).
-/

open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT hullCentre)
open E99Hoop.SecOne

namespace E99Hoop.LargeC

variable (S : LexSeq)

/- ### The cells -/

/-- The sides of a cell have total length at most twice their number. -/
theorem eo_sum_dist_le {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) {X : Finset ℝ²} (hX : IsCell A X) :
    ∑ p ∈ ccwSides X, dist p.1 p.2 ≤ 2 * (X.card : ℝ) := by
  have h1 : ∀ p ∈ ccwSides X, dist p.1 p.2 ≤ 1 + if dist p.1 p.2 ≠ 1 then (X.card : ℝ) else 0 := fun p hp => by
    have hs := mem_ccwSides.1 hp
    split_ifs with hd
    · have := IsCell.dist_corner_le_card h hX hs.1 hs.2.1
      linarith
    · rw [not_not.1 hd, add_zero]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
    card_ccwSides hX.2.1 hX.three_le]
  have h2 : (((ccwSides X).filter (fun p => dist p.1 p.2 ≠ 1)).card : ℝ) ≤ 1 := by
    exact_mod_cast IsCell.card_added_le_one h hX
  have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) X.card)
  linarith

/-- One cell: only the cells with a side on each side of the boundary of the cone count, and all their sides are inside or near the two ends. -/
theorem eo_cell_le {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) {X : Finset ℝ²} (hX : IsCell A X) {o : ℝ²} {R s a b : ℝ}
    (hR : 0 < R) (hab : a < b) (hb : b ≤ a + Real.pi / 2) (hs : s ≤ 1 / 20) (hsm : (X.card : ℝ) ≤ s * R)
    (hpl : ∀ p ∈ ccwSides X, ‖place o R p‖ ≤ 1 + s) :
    ‖∑ p ∈ ccwSides X, ind (cone a b) (place o R p) • edir p‖ ≤ 2 * (((ccwSides X).filter (fun p => ‖place o R p‖ ≤ 1 - s ∨
      ‖place o R p - e a‖ ≤ 8 * s ∨ ‖place o R p - e b‖ ≤ 8 * s)).card : ℝ) := by
  by_cases hall : ∀ p ∈ ccwSides X, ∀ q ∈ ccwSides X, ind (cone a b) (place o R p) = ind (cone a b) (place o R q)
  · have h0 : ∑ p ∈ ccwSides X, ind (cone a b) (place o R p) • edir p = 0 := by
      rcases (ccwSides X).eq_empty_or_nonempty with h1 | ⟨q, hq⟩
      · rw [h1, Finset.sum_empty]
      · rw [Finset.sum_congr rfl (fun p hp => by rw [hall p hp q hq]), ← Finset.smul_sum]
        have : ∑ p ∈ ccwSides X, edir p = 0 := sum_ccwSides_sub hX.2.1 hX.three_le
        rw [this, smul_zero]
    rw [h0, norm_zero]
    positivity
  · push Not at hall
    obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := hall
    have hP : (ccwSides X).filter (fun p => ‖place o R p‖ ≤ 1 - s ∨
        ‖place o R p - e a‖ ≤ 8 * s ∨ ‖place o R p - e b‖ ≤ 8 * s) = ccwSides X := by
      refine Finset.filter_true_of_mem (fun p hp => ?_)
      by_cases hin : ‖place o R p‖ ≤ 1 - s
      · exact Or.inl hin
      right
      push Not at hin
      obtain ⟨q, hq, hpq⟩ : ∃ q ∈ ccwSides X, ind (cone a b) (place o R p) ≠ ind (cone a b) (place o R q) := by
        by_contra hno
        push Not at hno
        exact hne ((hno p₁ hp₁).symm.trans (hno p₂ hp₂))
      have hd : ‖place o R p - place o R q‖ ≤ s := by
        unfold place
        rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR, inv_mul_le_iff₀ hR, mul_comm R]
        exact (IsCell.dist_midpt_le_card h hX hp hq).trans hsm
      have h1 := hpl p hp
      have h2 := hpl q hq
      have h3 := abs_le.1 ((abs_norm_sub_norm_le _ _).trans hd)
      have h4 := cone_boundary hab hb (s := 2 * s) (by linarith) (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩)
        (abs_le.2 ⟨by linarith [h3.1, h3.2], by linarith [h3.1, h3.2]⟩) (hd.trans (by linarith)) hpq
      rcases h4 with h4 | h4
      · exact Or.inl (h4.trans (by linarith))
      · exact Or.inr (h4.trans (by linarith))
    rw [hP, card_ccwSides hX.2.1 hX.three_le]
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum (fun p _ => ?_)) (eo_sum_dist_le h hX))
    refine (eo_norm_ind_smul_le _ _ _).trans (le_of_eq ?_)
    rw [dist_comm, dist_eq_norm]
    rfl

theorem eo_cells (hS : SmallCells S) {a b : ℝ} (hab : a < b) (hb : b ≤ a + Real.pi / 2) :
    S.Negl (fun k => ‖∑ X ∈ excCells (S.A k), ∑ p ∈ ccwSides X, ind (cone a b) (S.pl k p) • edir p‖) := by
  intro ε hε
  obtain ⟨s, hs0, hs1, hs2⟩ : ∃ s > 0, s ≤ ε / 12800 ∧ s ≤ 1 / 20 :=
    ⟨min (ε / 12800) (1 / 20), lt_min (by linarith) (by norm_num), min_le_left _ _, min_le_right _ _⟩
  filter_upwards [hS s hs0, S.pl_le hs0, S.inner_exc (r := 1 - s) (by linarith) (ε / 4) (by linarith),
    S.ball_exc (norm_e a) (w := 8 * s) (by linarith), S.ball_exc (norm_e b) (w := 8 * s) (by linarith)] with k h1 h2 h3 h4 h5
  have hR := S.R_pos k
  have hc : ∀ X ∈ excCells (S.A k), ‖∑ p ∈ ccwSides X, ind (cone a b) (S.pl k p) • edir p‖ ≤
      2 * (((ccwSides X).filter (fun p => ‖S.pl k p‖ ≤ 1 - s ∨ ‖S.pl k p - e a‖ ≤ 8 * s ∨ ‖S.pl k p - e b‖ ≤ 8 * s)).card : ℝ) := by
    intro X hX
    have hX' := isCell_of_exc hX
    exact eo_cell_le (S.lex k) hX' hR hab hb hs2 (h1 X hX)
      (fun p hp => h2 p (hX'.1 (mem_ccwSides.1 hp).1) (hX'.1 (mem_ccwSides.1 hp).2.1))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hc).trans ?_)
  rw [← Finset.mul_sum]
  have h6 : ∑ X ∈ excCells (S.A k), (((ccwSides X).filter (fun p => ‖S.pl k p‖ ≤ 1 - s ∨ ‖S.pl k p - e a‖ ≤ 8 * s ∨
      ‖S.pl k p - e b‖ ≤ 8 * s)).card : ℝ) = (((S.exS k).filter (fun x => ‖S.pl k x.2‖ ≤ 1 - s ∨ ‖S.pl k x.2 - e a‖ ≤ 8 * s ∨
      ‖S.pl k x.2 - e b‖ ≤ 8 * s)).card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    simp only [Finset.card_filter]
    unfold LexSeq.exS
    rw [Finset.sum_sigma]
  have h7 : (((S.exS k).filter (fun x => ‖S.pl k x.2‖ ≤ 1 - s ∨ ‖S.pl k x.2 - e a‖ ≤ 8 * s ∨
      ‖S.pl k x.2 - e b‖ ≤ 8 * s)).card : ℝ) ≤ ((S.exS k).filter (fun x => ‖S.pl k x.2‖ ≤ 1 - s)).card +
      (((S.exS k).filter (fun x => ‖S.pl k x.2 - e a‖ ≤ 8 * s)).card + ((S.exS k).filter (fun x => ‖S.pl k x.2 - e b‖ ≤ 8 * s)).card) := by
    rw [Finset.filter_or, Finset.filter_or]
    exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
  rw [h6]
  have h8 : s * S.R k ≤ ε / 12800 * S.R k := mul_le_mul_of_nonneg_right hs1 hR.le
  linarith

/- ### The strips -/

/-- Reversal exchanges the families of `e α` and of `-e α`. -/
theorem eo_net_add_pi (k : ℕ) (J : Set ℝ²) (α : ℝ) : S.net k (α + Real.pi) J = -S.net k α J := by
  unfold LexSeq.net
  rw [← Finset.sum_neg_distrib]
  have hmem : ∀ β, ∀ p ∈ S.fam k (β + Real.pi), S.rv k p ∈ S.fam k β := fun β p hp => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    refine Finset.mem_filter.2 ⟨S.rv_mem h1, ?_⟩
    rw [e_add_pi] at h2
    have h3 : -edir p - e β = -(edir p - -e β) := by abel
    rw [S.edir_rv, h3, norm_neg]
    exact h2
  have hst : ∀ β, ∀ p ∈ S.fam k β, p ∈ S.st k := fun β p hp => (Finset.mem_filter.1 hp).1
  refine Finset.sum_nbij' (S.rv k) (S.rv k) (hmem α) (fun p hp => hmem (α + Real.pi) p ?_) (fun p hp => S.rv_rv (hst _ p hp))
    (fun p hp => S.rv_rv (hst _ p hp)) (fun p hp => ?_)
  · have h : e (α + Real.pi + Real.pi) = e α := by rw [e_add_pi, e_add_pi, neg_neg]
    unfold LexSeq.fam at hp ⊢
    rwa [h]
  · rw [S.pl_rv, S.pl_fin_rv (hst _ p hp)]
    ring

theorem eo_pair (k : ℕ) (J : Set ℝ²) (α : ℝ) : S.net k (α + Real.pi) J • e (α + Real.pi) = S.net k α J • e α := by
  rw [eo_net_add_pi, e_add_pi, smul_neg, neg_smul, neg_neg]

/-- The six families are the three families twice. -/
theorem eo_six (k : ℕ) (J : Set ℝ²) (ω : ℝ) : S.net k ω J • e ω + S.net k (ω + 2 * Real.pi / 3) J • e (ω + 2 * Real.pi / 3) +
    S.net k (ω - 2 * Real.pi / 3) J • e (ω - 2 * Real.pi / 3) =
    (1 / 2 : ℝ) • ∑ j ∈ Finset.range 6, S.net k (ω + (j : ℕ) * (Real.pi / 3)) J • e (ω + (j : ℕ) * (Real.pi / 3)) := by
  have h0 : ω + ((0 : ℕ) : ℝ) * (Real.pi / 3) = ω := by push_cast; ring
  have h1 : ω + ((1 : ℕ) : ℝ) * (Real.pi / 3) = ω - 2 * Real.pi / 3 + Real.pi := by push_cast; ring
  have h2 : ω + ((2 : ℕ) : ℝ) * (Real.pi / 3) = ω + 2 * Real.pi / 3 := by push_cast; ring
  have h3 : ω + ((3 : ℕ) : ℝ) * (Real.pi / 3) = ω + Real.pi := by push_cast; ring
  have h4 : ω + ((4 : ℕ) : ℝ) * (Real.pi / 3) = ω - 2 * Real.pi / 3 + Real.pi + Real.pi := by push_cast; ring
  have h5 : ω + ((5 : ℕ) : ℝ) * (Real.pi / 3) = ω + 2 * Real.pi / 3 + Real.pi := by push_cast; ring
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, h0, h1, h2, h3, h4, h5]
  simp only [eo_pair]
  module

theorem eo_cos_le {t : ℕ} (h1 : 1 ≤ t) (h5 : t ≤ 5) : Real.cos (t * (Real.pi / 3)) ≤ 1 / 2 := by
  have hc := Real.cos_pi_div_three
  interval_cases t
  · rw [Nat.cast_one, one_mul, hc]
  · rw [show ((2 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by push_cast; ring, Real.cos_pi_sub, hc]
    norm_num
  · rw [show ((3 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi by push_cast; ring, Real.cos_pi]
    norm_num
  · rw [show ((4 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi / 3 + Real.pi by push_cast; ring, Real.cos_add_pi, hc]
    norm_num
  · rw [show ((5 : ℕ) : ℝ) * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by push_cast; ring, Real.cos_two_pi_sub, hc]

/-- Two of the six directions are at distance at least 1. -/
theorem eo_dir_far (ω : ℝ) {i j : ℕ} (hi : i < 6) (hj : j < 6) (hij : i ≠ j) :
    1 ≤ ‖e (ω + i * (Real.pi / 3)) - e (ω + j * (Real.pi / 3))‖ := by
  have hc : Real.cos (ω + i * (Real.pi / 3) - (ω + j * (Real.pi / 3))) ≤ 1 / 2 := by
    rcases lt_or_gt_of_ne hij with h | h
    · rw [← Real.cos_neg, show -(ω + i * (Real.pi / 3) - (ω + j * (Real.pi / 3))) = ((j - i : ℕ) : ℝ) * (Real.pi / 3) by
        rw [Nat.cast_sub h.le]; ring]
      exact eo_cos_le (by omega) (by omega)
    · rw [show ω + i * (Real.pi / 3) - (ω + j * (Real.pi / 3)) = ((i - j : ℕ) : ℝ) * (Real.pi / 3) by
        rw [Nat.cast_sub (le_of_lt h)]; ring]
      exact eo_cos_le (by omega) (by omega)
  have h2 := @norm_sub_sq_real _ _ _ (e (ω + i * (Real.pi / 3))) (e (ω + j * (Real.pi / 3)))
  rw [inner_e_e, norm_e, norm_e] at h2
  have h0 := norm_nonneg (e (ω + i * (Real.pi / 3)) - e (ω + j * (Real.pi / 3)))
  nlinarith

/-- The nearest of the six directions, or 0. -/
noncomputable def eoDir (ω : ℝ) (v : ℝ²) : ℝ² :=
  ∑ j ∈ Finset.range 6, if ‖v - e (ω + (j : ℕ) * (Real.pi / 3))‖ ≤ 1 / 20 then e (ω + (j : ℕ) * (Real.pi / 3)) else 0

theorem eo_dir_le (ω : ℝ) {v : ℝ²} (hv : ‖v‖ = 1) : ‖v - eoDir ω v‖ ≤ 7 := by
  have h1 : ‖eoDir ω v‖ ≤ 6 := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (1 : ℝ)) (fun j _ => ?_)).trans (by simp))
    split_ifs
    · rw [norm_e]
    · rw [norm_zero]
      exact zero_le_one
  linarith [norm_sub_le v (eoDir ω v)]

theorem eo_dir_near (ω : ℝ) {v : ℝ²} {θ : ℝ} (hθ : θ ≤ 1 / 20) {m : ℤ} (h : ‖v - e (ω + m * (Real.pi / 3))‖ ≤ θ) :
    ‖v - eoDir ω v‖ ≤ θ := by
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
  have hd : eoDir ω v = e (ω + (j : ℕ) * (Real.pi / 3)) := by
    unfold eoDir
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hj), if_pos (h.trans hθ)]
    intro i hi hij
    rw [if_neg]
    intro h'
    have h1 := eo_dir_far ω (Finset.mem_range.1 hi) hj hij
    have h2 : e (ω + (i : ℕ) * (Real.pi / 3)) - e (ω + (j : ℕ) * (Real.pi / 3)) =
        (v - e (ω + (j : ℕ) * (Real.pi / 3))) - (v - e (ω + (i : ℕ) * (Real.pi / 3))) := by abel
    rw [h2] at h1
    linarith [norm_sub_le (v - e (ω + (j : ℕ) * (Real.pi / 3))) (v - e (ω + (i : ℕ) * (Real.pi / 3)))]
  rwa [hd]

/-- The six families as one sum over all strips. -/
theorem eo_sum_dir (k : ℕ) (J : Set ℝ²) (ω : ℝ) :
    ∑ j ∈ Finset.range 6, S.net k (ω + (j : ℕ) * (Real.pi / 3)) J • e (ω + (j : ℕ) * (Real.pi / 3)) =
      ∑ p ∈ S.st k, (ind J (S.pl k p) - ind J (S.pl k (S.fin k p))) • eoDir ω (edir p) := by
  unfold eoDir
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold LexSeq.net LexSeq.fam
  rw [Finset.sum_smul, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  split_ifs
  · rfl
  · rw [smul_zero]

theorem eo_abs_ind_sub_le (J : Set ℝ²) (y y' : ℝ²) : |ind J y - ind J y'| ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num

theorem eo_strips {ω : ℝ} (hP : IsPhase S ω) {a b : ℝ} (hab : a < b) (hb : b ≤ a + Real.pi / 2) :
    S.Negl (fun k => ‖(1 / 2 : ℝ) • ∑ p ∈ S.st k, (ind (cone a b) (S.pl k p) - ind (cone a b) (S.pl k (S.fin k p))) • edir p -
      (S.net k ω (cone a b) • e ω + S.net k (ω + 2 * Real.pi / 3) (cone a b) • e (ω + 2 * Real.pi / 3) +
        S.net k (ω - 2 * Real.pi / 3) (cone a b) • e (ω - 2 * Real.pi / 3))‖) := by
  intro ε hε
  obtain ⟨θ, hθ0, hθ1, hθ2⟩ : ∃ θ > 0, θ ≤ ε / 100 ∧ θ ≤ 1 / 20 :=
    ⟨min (ε / 100) (1 / 20), lt_min (by linarith) (by norm_num), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨c, hc, hshort⟩ := cone_cross_short S hab hb (η := ε / 20) (by linarith)
  filter_upwards [hshort, hP θ hθ0 c hc (ε / 20) (by linarith)] with k h1 h2
  have hR := S.R_pos k
  rw [eo_six, eo_sum_dir, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul]
  have hpt : ∀ p ∈ S.st k, ‖(ind (cone a b) (S.pl k p) - ind (cone a b) (S.pl k (S.fin k p))) • edir p -
      (ind (cone a b) (S.pl k p) - ind (cone a b) (S.pl k (S.fin k p))) • eoDir ω (edir p)‖ ≤
      θ + ((if (S.len k p : ℝ) < c * S.R k ∧ ind (cone a b) (S.pl k p) ≠ ind (cone a b) (S.pl k (S.fin k p)) then 7 else 0) +
        if c * S.R k ≤ S.len k p ∧ ∀ m : ℤ, θ < ‖edir p - e (ω + m * (Real.pi / 3))‖ then 7 else 0) := by
    intro p hp
    have hv := S.norm_edir hp
    have g1 : (0 : ℝ) ≤ if (S.len k p : ℝ) < c * S.R k ∧ ind (cone a b) (S.pl k p) ≠ ind (cone a b) (S.pl k (S.fin k p)) then 7 else 0 := by
      split_ifs <;> norm_num
    have g2 : (0 : ℝ) ≤ if c * S.R k ≤ S.len k p ∧ ∀ m : ℤ, θ < ‖edir p - e (ω + m * (Real.pi / 3))‖ then 7 else 0 := by
      split_ifs <;> norm_num
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    have hd := eo_abs_ind_sub_le (cone a b) (S.pl k p) (S.pl k (S.fin k p))
    have hle : |ind (cone a b) (S.pl k p) - ind (cone a b) (S.pl k (S.fin k p))| * ‖edir p - eoDir ω (edir p)‖ ≤
        ‖edir p - eoDir ω (edir p)‖ := mul_le_of_le_one_left (norm_nonneg _) hd
    by_cases hnear : ∃ m : ℤ, ‖edir p - e (ω + m * (Real.pi / 3))‖ ≤ θ
    · obtain ⟨m, hm⟩ := hnear
      have := eo_dir_near ω hθ2 hm
      linarith
    · push Not at hnear
      by_cases heq : ind (cone a b) (S.pl k p) = ind (cone a b) (S.pl k (S.fin k p))
      · have h0 : |ind (cone a b) (S.pl k p) - ind (cone a b) (S.pl k (S.fin k p))| = 0 := by rw [heq, sub_self, abs_zero]
        rw [h0, zero_mul]
        linarith
      · have h7 := eo_dir_le ω hv
        rcases lt_or_ge (S.len k p : ℝ) (c * S.R k) with hl | hl
        · rw [if_pos ⟨hl, heq⟩]
          linarith
        · rw [if_pos (⟨hl, hnear⟩ : c * S.R k ≤ S.len k p ∧ _)]
          linarith
  have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at hsum
  have h3 : ((S.st k).card : ℝ) * θ ≤ 42 * S.R k * (ε / 100) :=
    mul_le_mul (S.card_st_le k) hθ1 hθ0.le (by linarith)
  have h4 : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
  rw [h4]
  have h5 : 0 < ε * S.R k := mul_pos hε hR
  linarith

/- ### The equation -/

/-- Lemma 1.15 for `ind J (place) • edir`. -/
theorem eo_identity (k : ℕ) (J : Set ℝ²) : ∑ p ∈ edgesT (S.A k), ind J (S.pl k p) • edir p =
    ∑ X ∈ excCells (S.A k), ∑ p ∈ ccwSides X, ind J (S.pl k p) • edir p +
      (1 / 2 : ℝ) • ∑ p ∈ S.st k, (ind J (S.pl k p) - ind J (S.pl k (S.fin k p))) • edir p := by
  have key : ∀ i : Fin 2, (∑ p ∈ edgesT (S.A k), ind J (S.pl k p) • edir p) i =
      (∑ X ∈ excCells (S.A k), ∑ p ∈ ccwSides X, ind J (S.pl k p) • edir p +
      (1 / 2 : ℝ) • ∑ p ∈ S.st k, (ind J (S.pl k p) - ind J (S.pl k (S.fin k p))) • edir p) i := by
    intro i
    have h := sum_edgesT_eq (S.lex k) (S.three k) (fun p => ind J (S.pl k p) * edir p i) (fun p => by
      show ind J (place _ _ (revDart p)) * edir (revDart p) i = -(ind J (place _ _ p) * edir p i)
      rw [place_revDart, revDart_edir, PiLp.neg_apply, mul_neg])
    simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    rw [h]
    congr 2
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have h1 : edir (hopEnd (core (S.A k)) p) = edir p := edir_hopEnd _ _
    rw [h1, sub_mul]
    rfl
  exact ext2 (key 0) (key 1)

theorem eo_tendsto_zero {g : ℕ → ℝ²} (h : S.Negl (fun k => ‖g k‖)) : Tendsto (fun k => (S.R k)⁻¹ • g k) U (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (by positivity)] with k hk
  have hR := S.R_pos k
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR, inv_mul_lt_iff₀ hR]
  nlinarith

/-- **The first equation of Lemma 1.22, sharp, on the arc from a to b.** -/
theorem eqOne (hF : ShortSides S) (hS : SmallCells S) {ω : ℝ} (hP : IsPhase S ω) {a b : ℝ} (hab : a < b) (hb : b ≤ a + Real.pi / 2) :
    EqOne S ω a b := by
  have h1 := eo_rimArc S hF hab hb
  have h2 := eo_tendsto_zero S (eo_cells S hS hab hb)
  have h3 := eo_tendsto_zero S (eo_strips S hP hab hb)
  have h4 := (h1.sub h2).sub h3
  rw [sub_zero, sub_zero] at h4
  refine h4.congr (fun k => ?_)
  rw [eo_identity S k (cone a b), ← smul_sub, ← smul_sub]
  congr 1
  abel

end E99Hoop.LargeC
