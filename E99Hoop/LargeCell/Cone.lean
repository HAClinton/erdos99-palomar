module

public import E99Hoop.LargeCell.Base
public import E99Hoop.SecOne.HalfPlane

@[expose] public section

/-!
# E99Hoop, Section 1: cones of places (Lean push HLARGE, piece EQTWO)

`cone_boundary`: two near points close to the circle, one in the cone from a to b and one outside, are near `e a` or `e b`.
`cone_cross_short`: so only few short strips start in a cone and end outside, or the other way round.
-/

open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT hullCentre)
open E99Hoop.SecOne

namespace E99Hoop.LargeC

/-- A point near the circle, near the line of `e c` and on the side of `e c`, is near `e c`. -/
theorem et_near_ray {c s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 10) {z : ℝ²} (hz : |‖z‖ - 1| ≤ s) (h1 : |cross (e c) z| ≤ s)
    (h2 : 0 ≤ inner ℝ (e c) z) : ‖z - e c‖ ≤ 3 * s := by
  have h3 := cross_sq_add_inner_sq (e c) z
  rw [norm_e, one_pow, one_mul] at h3
  obtain ⟨h4, h5⟩ := abs_le.1 hz
  have h6 : cross (e c) z ^ 2 ≤ s ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have h7 := sq_nonneg (cross (e c) z)
  have h8 : (1 - s) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h9 : ‖z‖ ^ 2 ≤ (1 + s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  have h10 : 1 - 2 * s ≤ inner ℝ (e c) z := by
    by_contra hn
    push Not at hn
    nlinarith
  have h11 : inner ℝ (e c) z ≤ 1 + s := by
    by_contra hn
    push Not at hn
    nlinarith
  have h12 := norm_sub_sq_real z (e c)
  rw [norm_e, real_inner_comm] at h12
  refine le_of_sq_le_sq ?_ (by linarith)
  nlinarith

theorem et_sin_pos {a b : ℝ} (hab : a < b) (hb : b ≤ a + Real.pi / 2) : 0 < cross (e a) (e b) := by
  rw [cross_e_e]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])

theorem et_cos_nonneg {a b : ℝ} (hab : a < b) (hb : b ≤ a + Real.pi / 2) : 0 ≤ inner ℝ (e a) (e b) := by
  rw [inner_e_e, ← Real.cos_neg, neg_sub]
  exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)

/-- In a cone of at most 90° all points have nonnegative scalar products with the two ends. -/
theorem et_cone_inner {a b : ℝ} (hab : a < b) (hb : b ≤ a + Real.pi / 2) {z : ℝ²} (hz : z ∈ cone a b) :
    0 ≤ inner ℝ (e a) z ∧ 0 ≤ inner ℝ (e b) z := by
  have hS := et_sin_pos hab hb
  have hC := et_cos_nonneg hab hb
  have hc := cross_cramer (e a) (e b) z
  have h1 : cross (e a) (e b) * inner ℝ (e a) z = cross z (e b) + cross (e a) z * inner ℝ (e a) (e b) := by
    rw [← inner_smul_right, hc, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_e]
    ring
  have h2 : cross (e a) (e b) * inner ℝ (e b) z = cross z (e b) * inner ℝ (e a) (e b) + cross (e a) z := by
    rw [← inner_smul_right, hc, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_e,
      real_inner_comm]
    ring
  constructor
  · refine nonneg_of_mul_nonneg_right ?_ hS
    rw [h1]
    exact add_nonneg hz.2.le (mul_nonneg hz.1 hC)
  · refine nonneg_of_mul_nonneg_right ?_ hS
    rw [h2]
    exact add_nonneg (mul_nonneg hz.2.le hC) hz.1

theorem et_abs_cross_sub (u y y' : ℝ²) (hu : ‖u‖ = 1) : |cross u y - cross u y'| ≤ ‖y - y'‖ := by
  have h : cross u y - cross u y' = cross u (y - y') := by
    simp only [cross, PiLp.sub_apply]
    ring
  rw [h]
  have := abs_cross_le u (y - y')
  rwa [hu, one_mul] at this

theorem et_boundary_aux {a b s : ℝ} (hab : a < b) (hb : b ≤ a + Real.pi / 2) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 10) {z z' : ℝ²}
    (hz : |‖z‖ - 1| ≤ s) (hd : ‖z - z'‖ ≤ s) (h1 : z ∈ cone a b) (h2 : z' ∉ cone a b) :
    ‖z - e a‖ ≤ 3 * s ∨ ‖z - e b‖ ≤ 3 * s := by
  obtain ⟨i1, i2⟩ := et_cone_inner hab hb h1
  by_cases h3 : 0 ≤ cross (e a) z'
  · right
    have h4 : cross z' (e b) ≤ 0 := by
      by_contra hn
      exact h2 ⟨h3, not_le.1 hn⟩
    refine et_near_ray hs0 hs hz ?_ i2
    have h5 := abs_le.1 ((et_abs_cross_sub (e b) z z' (norm_e b)).trans hd)
    have h6 := h1.2
    rw [cross_swap] at h4 h6
    rw [abs_le]
    constructor <;> linarith [h5.1, h5.2]
  · left
    push Not at h3
    refine et_near_ray hs0 hs hz ?_ i1
    have h5 := abs_le.1 ((et_abs_cross_sub (e a) z z' (norm_e a)).trans hd)
    have h6 := h1.1
    rw [abs_le]
    constructor <;> linarith [h5.1, h5.2]

/-- Two near points close to the circle on different sides of the boundary of a cone are near one of its two ends. -/
theorem cone_boundary {a b s : ℝ} (hab : a < b) (hb : b ≤ a + Real.pi / 2) (hs0 : 0 ≤ s) (hs : s ≤ 1 / 10) {y y' : ℝ²}
    (hy : |‖y‖ - 1| ≤ s) (hy' : |‖y'‖ - 1| ≤ s) (hd : ‖y - y'‖ ≤ s) (h : ind (cone a b) y ≠ ind (cone a b) y') :
    ‖y - e a‖ ≤ 4 * s ∨ ‖y - e b‖ ≤ 4 * s := by
  by_cases h1 : y ∈ cone a b
  · have h2 : y' ∉ cone a b := fun h2 => h (by rw [ind, ind, if_pos h1, if_pos h2])
    rcases et_boundary_aux hab hb hs0 hs hy hd h1 h2 with h3 | h3
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · have h2 : y' ∈ cone a b := by
      by_contra h2
      exact h (by rw [ind, ind, if_neg h1, if_neg h2])
    have hd' : ‖y' - y‖ ≤ s := by rwa [norm_sub_rev]
    have ht : ∀ u : ℝ², ‖y' - u‖ ≤ 3 * s → ‖y - u‖ ≤ 4 * s := fun u hu => by
      have : y - u = (y - y') + (y' - u) := by abel
      rw [this]
      linarith [norm_add_le (y - y') (y' - u)]
    exact (et_boundary_aux hab hb hs0 hs hy' hd' h2 h1).imp (ht _) (ht _)

/-- Few short strips start in a cone and end outside, or the other way round. -/
theorem cone_cross_short (S : LexSeq) {a b : ℝ} (hab : a < b) (hb : b ≤ a + Real.pi / 2) {η : ℝ} (hη : 0 < η) :
    ∃ c > 0, ∀ᶠ k in U, (((S.st k).filter (fun p => (S.len k p : ℝ) < c * S.R k ∧
      ind (cone a b) (S.pl k p) ≠ ind (cone a b) (S.pl k (S.fin k p)))).card : ℝ) ≤ η * S.R k := by
  obtain ⟨s, hs0, hs1, hs2⟩ : ∃ s > 0, s ≤ η / 3200 ∧ s ≤ 1 / 10 :=
    ⟨min (η / 3200) (1 / 10), lt_min (by linarith) (by norm_num), min_le_left _ _, min_le_right _ _⟩
  refine ⟨s, hs0, ?_⟩
  filter_upwards [S.inner_start (r := 1 - s) (by linarith) (η / 4) (by linarith),
    S.inner_end (r := 1 - s) (by linarith) (η / 4) (by linarith), S.pl_st_le hs0,
    S.ball_start (norm_e a) (w := 4 * s) (by linarith), S.ball_start (norm_e b) (w := 4 * s) (by linarith)] with k h1 h2 h3 h4 h5
  have hR := S.R_pos k
  have hsub : (S.st k).filter (fun p => (S.len k p : ℝ) < s * S.R k ∧
      ind (cone a b) (S.pl k p) ≠ ind (cone a b) (S.pl k (S.fin k p))) ⊆
      ((S.st k).filter (fun p => ‖S.pl k p‖ ≤ 1 - s) ∪ (S.st k).filter (fun p => ‖S.pl k (S.fin k p)‖ ≤ 1 - s)) ∪
      ((S.st k).filter (fun p => ‖S.pl k p - e a‖ ≤ 4 * s) ∪ (S.st k).filter (fun p => ‖S.pl k p - e b‖ ≤ 4 * s)) := by
    intro p hp
    obtain ⟨hp0, hl, hne⟩ := Finset.mem_filter.1 hp
    obtain ⟨n1, n2⟩ := h3 p hp0
    simp only [Finset.mem_union, Finset.mem_filter, hp0, true_and]
    by_cases g1 : ‖S.pl k p‖ ≤ 1 - s
    · exact Or.inl (Or.inl g1)
    by_cases g2 : ‖S.pl k (S.fin k p)‖ ≤ 1 - s
    · exact Or.inl (Or.inr g2)
    push Not at g1 g2
    have hd : ‖S.pl k p - S.pl k (S.fin k p)‖ ≤ s :=
      (S.norm_pl_sub_le hp0).trans ((div_le_iff₀ hR).2 hl.le)
    exact Or.inr (cone_boundary hab hb hs0.le hs2 (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) hd hne)
  have hcard : (((S.st k).filter (fun p => (S.len k p : ℝ) < s * S.R k ∧
      ind (cone a b) (S.pl k p) ≠ ind (cone a b) (S.pl k (S.fin k p)))).card : ℝ) ≤
      (((S.st k).filter (fun p => ‖S.pl k p‖ ≤ 1 - s)).card + ((S.st k).filter (fun p => ‖S.pl k (S.fin k p)‖ ≤ 1 - s)).card) +
      (((S.st k).filter (fun p => ‖S.pl k p - e a‖ ≤ 4 * s)).card + ((S.st k).filter (fun p => ‖S.pl k p - e b‖ ≤ 4 * s)).card) := by
    exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)))
  have h8 : s * S.R k ≤ η / 3200 * S.R k := mul_le_mul_of_nonneg_right hs1 hR.le
  linarith

end E99Hoop.LargeC
