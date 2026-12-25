module

public import E99Hoop.LargeCell.Base
public import E99Hoop.LargeCell.Span

@[expose] public section

/-!
# E99Hoop, Section 1: the profile (Lean push HLARGE, piece PROFILE; Lemma 1.22, solved)

* `pf_case1`, `pf_case2`, `pf_case3`: the two equations of Lemma 1.22 on an arc give the limit of the net number of the family of `e ω`,
  for the three patterns of signs;
* `pf_right`, `pf_left`: the net numbers of the cones from the bottom to the height x on the two sides tend to `prof x`;
* `pf_net_close`: two sets of places whose indicators differ, near the circle, only near one point have nearly the same net number;
* `hasProfile`.
-/

open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT hullCentre)
open E99Hoop.SecOne

namespace E99Hoop.LargeC

variable (S : LexSeq)

theorem pf_plus (ω : ℝ) : e (ω + 2 * Real.pi / 3) = (-(1 / 2) : ℝ) • e ω + (√3 / 2) • J (e ω) := by
  have c3 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have s3 : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [← rot_e, rot, c3, s3]

theorem pf_minus (ω : ℝ) : e (ω - 2 * Real.pi / 3) = (-(1 / 2) : ℝ) • e ω - (√3 / 2) • J (e ω) := by
  have c3 : Real.cos (-(2 * Real.pi / 3)) = -(1 / 2) := by
    rw [Real.cos_neg, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have s3 : Real.sin (-(2 * Real.pi / 3)) = -(√3 / 2) := by
    rw [Real.sin_neg, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [sub_eq_add_neg ω, ← rot_e, rot, c3, s3, neg_smul (√3 / 2), ← sub_eq_add_neg]

/-- The two coordinates of the first equation. -/
theorem pf_coord {ω a b : ℝ} (h : EqOne S ω a b) :
    Tendsto (fun k => (S.R k)⁻¹ * (S.net k ω (cone a b) - (S.net k (ω + 2 * Real.pi / 3) (cone a b) +
      S.net k (ω - 2 * Real.pi / 3) (cone a b)) / 2)) U (nhds (Real.cos (b - ω) - Real.cos (a - ω))) ∧
    Tendsto (fun k => (S.R k)⁻¹ * (√3 / 2 * (S.net k (ω + 2 * Real.pi / 3) (cone a b) -
      S.net k (ω - 2 * Real.pi / 3) (cone a b)))) U (nhds (Real.sin (b - ω) - Real.sin (a - ω))) := by
  have hc : ‖e ω‖ = 1 := norm_e ω
  have hcc : inner ℝ (e ω) (e ω) = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hc]; norm_num
  have hcJ : cross (e ω) (J (e ω)) = 1 := by rw [← hcc, inner_eq]; simp [cross]
  have h1 := ((continuous_inner_right (e ω)).tendsto _).comp h
  have h2 := ((continuous_cross_right (e ω)).tendsto _).comp h
  have e1 : inner ℝ (e ω) (e b - e a) = Real.cos (b - ω) - Real.cos (a - ω) := by
    rw [inner_sub_right, inner_e_e, inner_e_e, ← Real.cos_neg, ← Real.cos_neg (ω - a), neg_sub, neg_sub]
  have e2 : cross (e ω) (e b - e a) = Real.sin (b - ω) - Real.sin (a - ω) := by
    rw [← inner_J_left, inner_sub_right, inner_J_left, inner_J_left, cross_e_e, cross_e_e]
  rw [e1] at h1
  rw [e2] at h2
  constructor
  · refine h1.congr fun k => ?_
    simp only [Function.comp, pf_plus, pf_minus, real_inner_smul_right, inner_add_right, inner_sub_right, inner_J_self, hcc]
    ring
  · refine h2.congr fun k => ?_
    simp only [Function.comp, pf_plus, pf_minus, ← inner_J_left, real_inner_smul_right, inner_add_right, inner_sub_right]
    simp only [inner_J_left, cross_self, hcJ]
    ring

theorem pf_case1 {ω a b s : ℝ} (hs : s = 1 ∨ s = -1) (h : EqOne S ω a b) (h' : EqTwo S ω a b s (-s) (-s)) :
    Tendsto (fun k => (S.R k)⁻¹ * S.net k ω (cone a b)) U (nhds (2 * (Real.cos (b - ω) - Real.cos (a - ω)))) := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h2 := ((pf_coord S h).1.const_mul 2).sub (h'.const_mul s)
  rw [mul_zero, sub_zero] at h2
  refine h2.congr fun k => ?_
  linear_combination (-(S.R k)⁻¹ * (S.net k ω (cone a b) - S.net k (ω + 2 * Real.pi / 3) (cone a b) -
    S.net k (ω - 2 * Real.pi / 3) (cone a b))) * hs2

theorem pf_case2 {ω a b s : ℝ} (hs : s = 1 ∨ s = -1) (h : EqOne S ω a b) (h' : EqTwo S ω a b s (-s) s) :
    Tendsto (fun k => (S.R k)⁻¹ * S.net k ω (cone a b)) U (nhds (2 / √3 * (Real.sin (b - ω) - Real.sin (a - ω)))) := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h3 : 2 / √3 * (√3 / 2) = 1 := by field_simp
  have h2 := ((pf_coord S h).2.const_mul (2 / √3)).add (h'.const_mul s)
  rw [mul_zero, add_zero] at h2
  refine h2.congr fun k => ?_
  linear_combination ((S.R k)⁻¹ * (S.net k ω (cone a b) - S.net k (ω + 2 * Real.pi / 3) (cone a b) +
    S.net k (ω - 2 * Real.pi / 3) (cone a b))) * hs2 +
    ((S.R k)⁻¹ * (S.net k (ω + 2 * Real.pi / 3) (cone a b) - S.net k (ω - 2 * Real.pi / 3) (cone a b))) * h3

theorem pf_case3 {ω a b s : ℝ} (hs : s = 1 ∨ s = -1) (h : EqOne S ω a b) (h' : EqTwo S ω a b s s (-s)) :
    Tendsto (fun k => (S.R k)⁻¹ * S.net k ω (cone a b)) U (nhds (-(2 / √3 * (Real.sin (b - ω) - Real.sin (a - ω))))) := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h3 : 2 / √3 * (√3 / 2) = 1 := by field_simp
  have h2 := ((pf_coord S h).2.const_mul (2 / √3)).neg.add (h'.const_mul s)
  rw [mul_zero, add_zero] at h2
  refine h2.congr fun k => ?_
  linear_combination ((S.R k)⁻¹ * (S.net k ω (cone a b) + S.net k (ω + 2 * Real.pi / 3) (cone a b) -
    S.net k (ω - 2 * Real.pi / 3) (cone a b))) * hs2 -
    ((S.R k)⁻¹ * (S.net k (ω + 2 * Real.pi / 3) (cone a b) - S.net k (ω - 2 * Real.pi / 3) (cone a b))) * h3

/-- Adjacent cones. -/
theorem pf_ind_add {a b c : ℝ} (hab : a < b) (hbc : b < c) (hac : c ≤ a + Real.pi / 2) (y : ℝ²) :
    ind (cone a c) y = ind (cone a b) y + ind (cone b c) y := by
  have hpi := Real.pi_pos
  have p1 : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have p2 : 0 < Real.sin (c - b) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have p3 : 0 < Real.sin (c - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have key : Real.sin (b - a) * cross y (e c) = Real.sin (c - a) * cross y (e b) + Real.sin (c - b) * cross (e a) y := by
    simp only [Real.sin_sub, cross, e_zero_coord, e_one_coord]
    ring
  have hsw : cross (e b) y = -cross y (e b) := cross_swap y (e b)
  have m1 : (y ∈ cone a c) = (0 ≤ cross (e a) y ∧ 0 < cross y (e c)) := rfl
  have m2 : (y ∈ cone a b) = (0 ≤ cross (e a) y ∧ 0 < cross y (e b)) := rfl
  have m3 : (y ∈ cone b c) = (0 ≤ cross (e b) y ∧ 0 < cross y (e c)) := rfl
  rw [ind_eq, ind_eq, ind_eq, m1, m2, m3, hsw]
  rcases lt_or_ge 0 (cross y (e b)) with h1 | h1
  · rw [spI_false (P := 0 ≤ -cross y (e b) ∧ _) (fun h => by linarith [h.1]), add_zero]
    by_cases h2 : 0 ≤ cross (e a) y
    · have h3 : 0 < cross y (e c) := by
        by_contra h4
        push Not at h4
        nlinarith [mul_pos p3 h1, mul_nonneg p2.le h2, mul_nonneg p1.le (neg_nonneg.2 h4)]
      rw [spI_true ⟨h2, h3⟩, spI_true ⟨h2, h1⟩]
    · rw [spI_false (fun h => h2 h.1), spI_false (fun h => h2 h.1)]
  · rw [spI_false (P := 0 ≤ cross (e a) y ∧ 0 < cross y (e b)) (fun h => by linarith [h.2]), zero_add]
    by_cases h2 : 0 < cross y (e c)
    · have h3 : 0 ≤ cross (e a) y := by
        by_contra h4
        push Not at h4
        nlinarith [mul_pos p1 h2, mul_nonneg p3.le (neg_nonneg.2 h1), mul_pos p2 (neg_pos.2 h4)]
      rw [spI_true ⟨h3, h2⟩, spI_true ⟨by linarith, h2⟩]
    · rw [spI_false (fun h => h2 h.2), spI_false (fun h => h2 h.2)]

theorem pf_net_add (k : ℕ) (ω : ℝ) {a b c : ℝ} (hab : a < b) (hbc : b < c) (hac : c ≤ a + Real.pi / 2) :
    S.net k ω (cone a c) = S.net k ω (cone a b) + S.net k ω (cone b c) := by
  unfold LexSeq.net
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pf_ind_add hab hbc hac, pf_ind_add hab hbc hac]
  ring

/-- Two sets of places that differ, near the circle, only near one point have nearly the same net number. -/
theorem pf_net_close {ω : ℝ} {K K' : Set ℝ²} (h : ∀ w > 0, ∃ z : ℝ², ‖z‖ = 1 ∧ ∃ τ > 0, ∀ y, ¬ ‖y‖ ≤ 1 - τ → ‖y‖ ≤ 1 + τ →
      ¬ (y ∈ K ↔ y ∈ K') → ‖y - z‖ ≤ w) :
    Tendsto (fun k => (S.R k)⁻¹ * (S.net k ω K - S.net k ω K')) U (nhds 0) := by
  refine LexSeq.Negl.tendsto (S := S) fun ε hε => ?_
  obtain ⟨z, hz1, τ, hτ, hzτ⟩ := h (ε / 800) (by positivity)
  have hr : 1 - τ < 1 := by linarith
  filter_upwards [S.pl_st_le hτ, S.inner_start hr (ε / 4) (by positivity), S.inner_end hr (ε / 4) (by positivity),
    S.ball_start hz1 (w := ε / 800) (by positivity), S.ball_end hz1 (w := ε / 800) (by positivity)] with k e4 e5 e6 e7 e8
  have key : ∀ y : ℝ², ‖y‖ ≤ 1 + τ → |ind K y - ind K' y| ≤ spI (‖y‖ ≤ 1 - τ) + spI (‖y - z‖ ≤ ε / 800) := by
    intro y hy
    have n1 := spI_nonneg (‖y‖ ≤ 1 - τ)
    have n2 := spI_nonneg (‖y - z‖ ≤ ε / 800)
    have h1 : ∀ P P' : Prop, |spI P - spI P'| ≤ 1 := by
      intro P P'
      unfold spI
      split_ifs <;> norm_num
    rw [ind_eq, ind_eq]
    by_cases h2 : ‖y‖ ≤ 1 - τ
    · rw [spI_true h2]
      linarith [h1 (y ∈ K) (y ∈ K')]
    · by_cases h3 : y ∈ K ↔ y ∈ K'
      · simp only [h3, sub_self, abs_zero]
        linarith
      · rw [spI_true (hzτ y h2 hy h3)]
        linarith [h1 (y ∈ K) (y ∈ K')]
  unfold LexSeq.net
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsub : S.fam k ω ⊆ S.st k := Finset.filter_subset _ _
  calc _ ≤ ∑ p ∈ S.fam k ω, ((spI (‖S.pl k p‖ ≤ 1 - τ) + spI (‖S.pl k p - z‖ ≤ ε / 800)) +
        (spI (‖S.pl k (S.fin k p)‖ ≤ 1 - τ) + spI (‖S.pl k (S.fin k p) - z‖ ≤ ε / 800))) := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨h1, h2⟩ := e4 p (hsub hp)
        have k1 := key _ h1
        have k2 := key _ h2
        rw [abs_le] at k1 k2 ⊢
        constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
    _ ≤ ∑ p ∈ S.st k, ((spI (‖S.pl k p‖ ≤ 1 - τ) + spI (‖S.pl k p - z‖ ≤ ε / 800)) +
        (spI (‖S.pl k (S.fin k p)‖ ≤ 1 - τ) + spI (‖S.pl k (S.fin k p) - z‖ ≤ ε / 800))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => add_nonneg (add_nonneg (spI_nonneg _) (spI_nonneg _))
          (add_nonneg (spI_nonneg _) (spI_nonneg _)))
    _ ≤ ε * S.R k := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_spI, sum_spI, sum_spI, sum_spI]
        linarith

/-- Near the circle the ray at the height x and the horizontal line at the height x separate alike, away from their meeting point. -/
theorem pf_aux {u h x r t : ℝ} (hu : 0 ≤ u) (hr : 0 < r) (hrx : r ^ 2 = 1 - x ^ 2) (hx : x ≤ 0) (h1 : u ^ 2 + h ^ 2 ≤ 1 + t)
    (h2 : 1 - t ≤ u ^ 2 + h ^ 2) (hd : (h ≤ x ∧ u * x ≤ h * r) ∨ (x ≤ h ∧ h * r ≤ u * x)) : (h - x) ^ 2 ≤ t := by
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hx0 := sq_nonneg x
  have ht : 0 ≤ t := by linarith
  have hux : u * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu hx
  have e1 : (h * r) ^ 2 = h ^ 2 - h ^ 2 * x ^ 2 := by rw [mul_pow, hrx]; ring
  have e2 : (u * x) ^ 2 = (u ^ 2 + h ^ 2) * x ^ 2 - h ^ 2 * x ^ 2 := by ring
  rcases hd with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have h5 : h ≤ 0 := h3.trans hx
    have h6 : h * r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h5 hr.le
    have h7 : (h * r) ^ 2 ≤ (u * x) ^ 2 := by nlinarith only [h4, h6, hux]
    have h8 : (u ^ 2 + h ^ 2) * x ^ 2 ≤ (1 + t) * x ^ 2 := mul_le_mul_of_nonneg_right h1 hx0
    have h9 : t * x ^ 2 ≤ t := mul_le_of_le_one_right ht hx2
    have h10 : (h - x) ^ 2 = h ^ 2 - x ^ 2 - 2 * ((-x) * (x - h)) := by ring
    have h11 := mul_nonneg (neg_nonneg.2 hx) (sub_nonneg.2 h3)
    linarith
  · have h5 : h ≤ 0 := by
      by_contra hc
      push Not at hc
      linarith [mul_pos hc hr]
    have h7 : (u * x) ^ 2 ≤ (h * r) ^ 2 := by nlinarith only [h4, hux]
    have h8 : (1 - t) * x ^ 2 ≤ (u ^ 2 + h ^ 2) * x ^ 2 := mul_le_mul_of_nonneg_right h2 hx0
    have h9 : t * x ^ 2 ≤ t := mul_le_of_le_one_right ht hx2
    have h10 : (h - x) ^ 2 = x ^ 2 - h ^ 2 - 2 * ((-h) * (h - x)) := by ring
    have h11 := mul_nonneg (neg_nonneg.2 h5) (sub_nonneg.2 h3)
    linarith

/-- The hypothesis of `pf_net_close` for a low set and a cone that agree about the side. -/
theorem pf_close {ω x s : ℝ} (hs : s = 1 ∨ s = -1) (h0 : -1 < x) (h1 : x ≤ 0) {K K' : Set ℝ²}
    (hK : ∀ y, ¬ (y ∈ K ↔ y ∈ K') → 0 ≤ s * inner ℝ (e ω) y ∧
      ((cross (e ω) y ≤ x ∧ s * inner ℝ (e ω) y * x ≤ cross (e ω) y * √(1 - x ^ 2)) ∨
       (x ≤ cross (e ω) y ∧ cross (e ω) y * √(1 - x ^ 2) ≤ s * inner ℝ (e ω) y * x))) :
    ∀ w > 0, ∃ z : ℝ², ‖z‖ = 1 ∧ ∃ τ > 0, ∀ y, ¬ ‖y‖ ≤ 1 - τ → ‖y‖ ≤ 1 + τ → ¬ (y ∈ K ↔ y ∈ K') → ‖y - z‖ ≤ w := by
  intro w hw
  obtain ⟨z, hz, τ, hτ, H⟩ := sp_side_point ω hs h0 h1 hw
  have hx2 : 0 < 1 - x ^ 2 := by nlinarith
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have t0 : 0 < min (min 1 τ) (τ ^ 2 / 3) := by positivity
  refine ⟨z, hz, min (min 1 τ) (τ ^ 2 / 3), t0, fun y h2 h3 h4 => ?_⟩
  have t1 : min (min 1 τ) (τ ^ 2 / 3) ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have t2 : min (min 1 τ) (τ ^ 2 / 3) ≤ τ := (min_le_left _ _).trans (min_le_right _ _)
  have t3 : min (min 1 τ) (τ ^ 2 / 3) ≤ τ ^ 2 / 3 := min_le_right _ _
  set τ' := min (min 1 τ) (τ ^ 2 / 3)
  push Not at h2
  obtain ⟨h5, h6⟩ := hK y h4
  have hn := norm_nonneg y
  have b1 : ‖y‖ ^ 2 ≤ 1 + 3 * τ' := by
    have : ‖y‖ ^ 2 ≤ (1 + τ') ^ 2 := pow_le_pow_left₀ hn h3 2
    nlinarith only [this, t0, t1]
  have b2 : 1 - 3 * τ' ≤ ‖y‖ ^ 2 := by
    have : (1 - τ') ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (by linarith) h2.le 2
    nlinarith only [this, t0, t1]
  have b3 : ‖y‖ ^ 2 = (s * inner ℝ (e ω) y) ^ 2 + cross (e ω) y ^ 2 := by
    rw [mul_pow, hs2, one_mul]; exact sp_norm_sq (norm_e ω) y
  rw [b3] at b1 b2
  have b4 := pf_aux h5 (Real.sqrt_pos.2 hx2) (Real.sq_sqrt hx2.le) h1 b1 b2 h6
  exact H y h5 (abs_le_of_sq_le_sq (by linarith) hτ.le) (by push Not; linarith) (by linarith)

theorem pf_neg {t : ℝ} (h : 0 < Real.cos (t - Real.pi)) : 0 < -1 * Real.cos t := by
  rw [Real.cos_sub_pi] at h; linarith

theorem pf_neg' {t : ℝ} (h : 0 < Real.cos (t + Real.pi)) : 0 < -1 * Real.cos t := by
  rw [Real.cos_add_pi] at h; linarith

theorem pf_cos {t : ℝ} (h1 : -(Real.pi / 2) < t) (h2 : t < Real.pi / 2) : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩

variable {S} in
/-- The cone from the bottom to the height sin φ on the right. -/
theorem pf_right {ω : ℝ} (h1 : ∀ a b : ℝ, a < b → b ≤ a + Real.pi / 2 → EqOne S ω a b)
    (h2 : ∀ a b s₀ s₁ s₂ : ℝ, a < b → b ≤ a + Real.pi / 2 → (s₀ = 1 ∨ s₀ = -1) → (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
      (∀ θ ∈ Set.Ioo a b, 0 < s₀ * Real.cos (θ - ω) ∧ 0 < s₁ * Real.cos (θ - (ω + 2 * Real.pi / 3)) ∧
      0 < s₂ * Real.cos (θ - (ω - 2 * Real.pi / 3))) → EqTwo S ω a b s₀ s₁ s₂) {φ : ℝ} (hφ : -(Real.pi / 2) < φ) (hφ0 : φ ≤ 0) :
    Tendsto (fun k => (S.R k)⁻¹ * S.net k ω (cone (ω - Real.pi / 2) (ω + φ))) U (nhds (prof (Real.sin φ))) := by
  have hpi := Real.pi_pos
  have hs6 : Real.sin (-(Real.pi / 6)) = -(1 / 2) := by rw [Real.sin_neg, Real.sin_pi_div_six]
  have hc6 : Real.cos (-(Real.pi / 6)) = √3 / 2 := by rw [Real.cos_neg, Real.cos_pi_div_six]
  have low : ∀ ψ, -(Real.pi / 2) < ψ → ψ ≤ -(Real.pi / 6) →
      Tendsto (fun k => (S.R k)⁻¹ * S.net k ω (cone (ω - Real.pi / 2) (ω + ψ))) U (nhds (2 / √3 * (1 + Real.sin ψ))) := by
    intro ψ g1 g2
    have := pf_case2 S (Or.inl rfl) (h1 (ω - Real.pi / 2) (ω + ψ) (by linarith) (by linarith))
      (h2 (ω - Real.pi / 2) (ω + ψ) 1 (-1) 1 (by linarith) (by linarith) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (fun θ hθ => by
        obtain ⟨g3, g4⟩ := hθ
        refine ⟨?_, pf_neg' (pf_cos (by linarith) (by linarith)), ?_⟩
        · rw [one_mul]; exact pf_cos (by linarith) (by linarith)
        · rw [one_mul]; exact pf_cos (by linarith) (by linarith)))
    rwa [show ω + ψ - ω = ψ by ring, show ω - Real.pi / 2 - ω = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two,
      sub_neg_eq_add, add_comm (Real.sin ψ)] at this
  rcases le_or_gt φ (-(Real.pi / 6)) with h3 | h3
  · have h4 : Real.sin φ ≤ -(1 / 2) := by
      rw [← hs6]; exact Real.sin_le_sin_of_le_of_le_pi_div_two hφ.le (by linarith) h3
    rw [prof, if_pos h4]
    exact low φ hφ h3
  · have h4 : ¬ Real.sin φ ≤ -(1 / 2) := by
      rw [← hs6, not_le]; exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) h3
    have h5 := low (-(Real.pi / 6)) (by linarith) le_rfl
    have h6 := pf_case1 S (Or.inl rfl) (h1 (ω + -(Real.pi / 6)) (ω + φ) (by linarith) (by linarith))
      (h2 (ω + -(Real.pi / 6)) (ω + φ) 1 (-1) (-1) (by linarith) (by linarith) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (fun θ hθ => by
        obtain ⟨g3, g4⟩ := hθ
        refine ⟨?_, pf_neg' (pf_cos (by linarith) (by linarith)), pf_neg (pf_cos (by linarith) (by linarith))⟩
        rw [one_mul]; exact pf_cos (by linarith) (by linarith)))
    have h7 := h5.add h6
    have e1 : 2 / √3 * (1 + Real.sin (-(Real.pi / 6))) + 2 * (Real.cos (ω + φ - ω) - Real.cos (ω + -(Real.pi / 6) - ω)) = prof (Real.sin φ) := by
      rw [prof, if_neg h4, show ω + φ - ω = φ by ring, show ω + -(Real.pi / 6) - ω = -(Real.pi / 6) by ring, hs6, hc6,
        ← Real.cos_eq_sqrt_one_sub_sin_sq hφ.le (by linarith)]
      have : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      field_simp
      linarith
    rw [e1] at h7
    refine h7.congr fun k => ?_
    rw [pf_net_add S k ω (a := ω - Real.pi / 2) (b := ω + -(Real.pi / 6)) (c := ω + φ) (by linarith) (by linarith) (by linarith)]
    ring

variable {S} in
/-- The same on the left. -/
theorem pf_left {ω : ℝ} (h1 : ∀ a b : ℝ, a < b → b ≤ a + Real.pi / 2 → EqOne S ω a b)
    (h2 : ∀ a b s₀ s₁ s₂ : ℝ, a < b → b ≤ a + Real.pi / 2 → (s₀ = 1 ∨ s₀ = -1) → (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
      (∀ θ ∈ Set.Ioo a b, 0 < s₀ * Real.cos (θ - ω) ∧ 0 < s₁ * Real.cos (θ - (ω + 2 * Real.pi / 3)) ∧
      0 < s₂ * Real.cos (θ - (ω - 2 * Real.pi / 3))) → EqTwo S ω a b s₀ s₁ s₂) {φ : ℝ} (hφ : -(Real.pi / 2) < φ) (hφ0 : φ ≤ 0) :
    Tendsto (fun k => (S.R k)⁻¹ * S.net k ω (cone (ω + (Real.pi - φ)) (ω + 3 * Real.pi / 2))) U (nhds (prof (Real.sin φ))) := by
  have hpi := Real.pi_pos
  have hs6 : Real.sin (-(Real.pi / 6)) = -(1 / 2) := by rw [Real.sin_neg, Real.sin_pi_div_six]
  have hc6 : Real.cos (-(Real.pi / 6)) = √3 / 2 := by rw [Real.cos_neg, Real.cos_pi_div_six]
  have h32 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have pos2 : ∀ {t : ℝ}, 0 < Real.cos (t - 2 * Real.pi) → 0 < 1 * Real.cos t := fun h => by
    rwa [Real.cos_sub_two_pi, ← one_mul (Real.cos _)] at h
  have low : ∀ ψ, -(Real.pi / 2) < ψ → ψ ≤ -(Real.pi / 6) →
      Tendsto (fun k => (S.R k)⁻¹ * S.net k ω (cone (ω + (Real.pi - ψ)) (ω + 3 * Real.pi / 2))) U (nhds (2 / √3 * (1 + Real.sin ψ))) := by
    intro ψ g1 g2
    have := pf_case3 S (Or.inr rfl) (h1 (ω + (Real.pi - ψ)) (ω + 3 * Real.pi / 2) (by linarith) (by linarith))
      (by
        rw [neg_neg]
        exact h2 (ω + (Real.pi - ψ)) (ω + 3 * Real.pi / 2) (-1) (-1) 1 (by linarith) (by linarith) (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (fun θ hθ => by
          obtain ⟨g3, g4⟩ := hθ
          exact ⟨pf_neg (pf_cos (by linarith) (by linarith)), pf_neg (pf_cos (by linarith) (by linarith)),
            pos2 (pf_cos (by linarith) (by linarith))⟩))
    rwa [show ω + (Real.pi - ψ) - ω = Real.pi - ψ by ring, show ω + 3 * Real.pi / 2 - ω = 3 * Real.pi / 2 by ring, h32, Real.sin_pi_sub,
      ← mul_neg, show -(-1 - Real.sin ψ) = 1 + Real.sin ψ by ring] at this
  rcases le_or_gt φ (-(Real.pi / 6)) with h3 | h3
  · have h4 : Real.sin φ ≤ -(1 / 2) := by
      rw [← hs6]; exact Real.sin_le_sin_of_le_of_le_pi_div_two hφ.le (by linarith) h3
    rw [prof, if_pos h4]
    exact low φ hφ h3
  · have h4 : ¬ Real.sin φ ≤ -(1 / 2) := by
      rw [← hs6, not_le]; exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) h3
    have h5 := low (-(Real.pi / 6)) (by linarith) le_rfl
    have h6 := pf_case1 S (Or.inr rfl) (h1 (ω + (Real.pi - φ)) (ω + (Real.pi - -(Real.pi / 6))) (by linarith) (by linarith))
      (by
        rw [neg_neg]
        exact h2 (ω + (Real.pi - φ)) (ω + (Real.pi - -(Real.pi / 6))) (-1) 1 1 (by linarith) (by linarith) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (fun θ hθ => by
          obtain ⟨g3, g4⟩ := hθ
          refine ⟨pf_neg (pf_cos (by linarith) (by linarith)), ?_, pos2 (pf_cos (by linarith) (by linarith))⟩
          rw [one_mul]; exact pf_cos (by linarith) (by linarith)))
    have h7 := h6.add h5
    have e1 : 2 * (Real.cos (ω + (Real.pi - -(Real.pi / 6)) - ω) - Real.cos (ω + (Real.pi - φ) - ω)) + 2 / √3 * (1 + Real.sin (-(Real.pi / 6))) =
        prof (Real.sin φ) := by
      rw [prof, if_neg h4, show ω + (Real.pi - φ) - ω = Real.pi - φ by ring,
        show ω + (Real.pi - -(Real.pi / 6)) - ω = Real.pi - -(Real.pi / 6) by ring, Real.cos_pi_sub, Real.cos_pi_sub, hs6, hc6,
        ← Real.cos_eq_sqrt_one_sub_sin_sq hφ.le (by linarith)]
      have : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      field_simp
      linarith
    rw [e1] at h7
    refine h7.congr fun k => ?_
    rw [pf_net_add S k ω (a := ω + (Real.pi - φ)) (b := ω + (Real.pi - -(Real.pi / 6))) (c := ω + 3 * Real.pi / 2) (by linarith) (by linarith) (by linarith)]
    ring

/-- **The profile** (Lemma 1.22, solved). -/
theorem hasProfile {ω : ℝ} (h1 : ∀ a b : ℝ, a < b → b ≤ a + Real.pi / 2 → EqOne S ω a b)
    (h2 : ∀ a b s₀ s₁ s₂ : ℝ, a < b → b ≤ a + Real.pi / 2 → (s₀ = 1 ∨ s₀ = -1) → (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
      (∀ θ ∈ Set.Ioo a b, 0 < s₀ * Real.cos (θ - ω) ∧ 0 < s₁ * Real.cos (θ - (ω + 2 * Real.pi / 3)) ∧
      0 < s₂ * Real.cos (θ - (ω - 2 * Real.pi / 3))) → EqTwo S ω a b s₀ s₁ s₂) : HasProfile S ω := by
  intro x hx0 hx1
  have hφ : -(Real.pi / 2) < Real.arcsin x := Real.neg_pi_div_two_lt_arcsin.2 hx0
  have hφ0 : Real.arcsin x ≤ 0 := Real.arcsin_nonpos.2 hx1
  have hsin : Real.sin (Real.arcsin x) = x := Real.sin_arcsin hx0.le (by linarith)
  have hcos : Real.cos (Real.arcsin x) = √(1 - x ^ 2) := Real.cos_arcsin x
  have ec : ∀ (t : ℝ) (y : ℝ²), cross y (e (ω + t)) = inner ℝ (e ω) y * Real.sin t - cross (e ω) y * Real.cos t := by
    intro t y
    have h : Real.sin ω ^ 2 + Real.cos ω ^ 2 = 1 := Real.sin_sq_add_cos_sq ω
    simp only [cross, inner_eq, e_zero_coord, e_one_coord, Real.sin_add, Real.cos_add]
    ring
  have ec' : ∀ (t : ℝ) (y : ℝ²), cross (e (ω + t)) y = cross (e ω) y * Real.cos t - inner ℝ (e ω) y * Real.sin t := by
    intro t y
    rw [cross_swap y, ec]
    ring
  have hL := pf_left h1 h2 hφ hφ0
  have hR := pf_right h1 h2 hφ hφ0
  rw [hsin] at hL hR
  constructor
  · have hd := pf_net_close S (ω := ω) (K := lowL ω x) (K' := cone (ω + (Real.pi - Real.arcsin x)) (ω + 3 * Real.pi / 2))
      (pf_close (ω := ω) (s := -1) (Or.inr rfl) hx0 hx1 (fun y hy => by
        have m1 : (y ∈ lowL ω x) = (inner ℝ (e ω) y < 0 ∧ cross (e ω) y ≤ x) := rfl
        have m2 : (y ∈ cone (ω + (Real.pi - Real.arcsin x)) (ω + 3 * Real.pi / 2)) =
          (0 ≤ cross (e (ω + (Real.pi - Real.arcsin x))) y ∧ 0 < cross y (e (ω + 3 * Real.pi / 2))) := rfl
        have s1 : Real.sin (3 * Real.pi / 2) = -1 := by
          rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
        have s2 : Real.cos (3 * Real.pi / 2) = 0 := by
          rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
        rw [m1, m2, show ω + 3 * Real.pi / 2 = ω + (3 * Real.pi / 2) by ring, ec, ec', s1, s2, Real.sin_pi_sub, Real.cos_pi_sub,
          hsin, hcos] at hy
        by_cases g1 : inner ℝ (e ω) y < 0
        · refine ⟨by linarith, ?_⟩
          rcases le_or_gt (cross (e ω) y) x with g2 | g2
          · left
            refine ⟨g2, ?_⟩
            by_contra g3
            push Not at g3
            exact hy ⟨fun _ => ⟨by linarith, by linarith⟩, fun _ => ⟨g1, g2⟩⟩
          · right
            refine ⟨g2.le, ?_⟩
            by_contra g3
            push Not at g3
            exact hy ⟨fun h => absurd h.2 (not_le.2 g2), fun h => by linarith [h.1]⟩
        · exact absurd ⟨fun h => absurd h.1 g1, fun h => absurd (by linarith [h.2]) g1⟩ hy))
    have := hL.add hd
    rw [add_zero] at this
    exact this.congr fun k => by ring
  · have hd := pf_net_close S (ω := ω) (K := lowR ω x) (K' := cone (ω - Real.pi / 2) (ω + Real.arcsin x))
      (pf_close (ω := ω) (s := 1) (Or.inl rfl) hx0 hx1 (fun y hy => by
        have m1 : (y ∈ lowR ω x) = (0 ≤ inner ℝ (e ω) y ∧ cross (e ω) y ≤ x) := rfl
        have m2 : (y ∈ cone (ω - Real.pi / 2) (ω + Real.arcsin x)) =
          (0 ≤ cross (e (ω - Real.pi / 2)) y ∧ 0 < cross y (e (ω + Real.arcsin x))) := rfl
        rw [m1, m2, sub_eq_add_neg ω, ec, ec', Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two,
          hsin, hcos] at hy
        by_cases g1 : 0 ≤ inner ℝ (e ω) y
        · refine ⟨by linarith, ?_⟩
          rcases le_or_gt (cross (e ω) y) x with g2 | g2
          · left
            refine ⟨g2, ?_⟩
            by_contra g3
            push Not at g3
            exact hy ⟨fun _ => ⟨by linarith, by linarith⟩, fun _ => ⟨g1, g2⟩⟩
          · right
            refine ⟨g2.le, ?_⟩
            by_contra g3
            push Not at g3
            exact hy ⟨fun h => absurd h.2 (not_le.2 g2), fun h => by linarith [h.2]⟩
        · exact absurd ⟨fun h => absurd h.1 g1, fun h => absurd (by linarith [h.1]) g1⟩ hy))
    have := hR.add hd
    rw [add_zero] at this
    exact this.congr fun k => by ring

end E99Hoop.LargeC
