module

public import E99Hoop.SecOne.Sides

@[expose] public section

/-!
# E99Hoop, Section 1: the half-plane count, Lemma 1.13 (Lean push HSECA)

`X` is the corner set of a convex polygon, `ccwSides X` its directed sides, `ξ ≠ 0` any vector (sides parallel to `ξ` are
allowed and count 0). The sum of the signs of `cross ξ (side vector)` over the sides is

* `abs_sum_sign_le_sub_two`: at most `k - 2` in absolute value, for every convex polygon with `k ≥ 3` corners;
* `abs_sum_sign_le_sub_four`: at most `k - 4` in absolute value, for a convex polygon with `k ≥ 4` corners, all sides of
  length 1 and any two corners two steps apart at distance > 1 (all angles > 60 degrees);
* `abs_sum_real_sign_le_sub_two`, `abs_sum_real_sign_le_sub_four`: the same with `Real.sign`;
* `unitSquare_hyps`: the hypotheses hold together at the unit square (non-vacuity).

Steps:
* `one_lt_norm_sum`: unit vectors in an open half-plane, no two parallel, neighbours (in the order of angle) with a sum longer
  than 1: if there are at least two of them, their sum is longer than 1. (Take the two outermost off: their sum has a
  positive scalar product with every other one. Induction.)
* `exists_pos_direction`: a closed half-plane with at most one of the vectors on its border can be turned a little so that
  all the vectors are inside.
* `side_eq_of_parallel`: two sides of a convex polygon with the same direction are equal.
* `adjacent_of_no_side_between`: two sides with no side direction strictly between theirs are consecutive.
* `exists_side_neg`: some side points into the open half-plane `cross ξ < 0`.
* `four_le_count`: for unit sides, twice the number of these sides plus the number of sides parallel to `ξ` is at least 4.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition not_isSide_both exists_isSide)

namespace E99Hoop.SecOne

/- ### Cross products -/

theorem cross_sum_right {ι : Type*} (ξ : ℝ²) (T : Finset ι) (u : ι → ℝ²) :
    cross ξ (∑ i ∈ T, u i) = ∑ i ∈ T, cross ξ (u i) := by
  simp only [← inner_J_left]
  exact inner_sum _ _ _

theorem cross_cramer (u w x : ℝ²) : cross u w • x = cross x w • u + cross u x • w :=
  Erdos99Lean.det2_cramer u w x

theorem cross_cramer_right (z u w x : ℝ²) :
    cross u w * cross z x = cross x w * cross z u + cross u x * cross z w := by
  simp only [cross]
  ring

theorem cross_cramer_left (z u w x : ℝ²) :
    cross u w * cross x z = cross x w * cross u z + cross u x * cross w z := by
  simp only [cross]
  ring

theorem norm_sq_mul_cross (ξ v w : ℝ²) :
    ‖ξ‖ ^ 2 * cross v w = inner ℝ ξ v * cross ξ w - inner ℝ ξ w * cross ξ v := by
  simp only [norm_sq_eq, inner_eq, cross]
  ring

theorem cross_sq_add_inner_sq (v w : ℝ²) : cross v w ^ 2 + (inner ℝ v w) ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  simp only [norm_sq_eq, inner_eq, cross]
  ring

/- ### Unit vectors in a half-plane -/

/-- The sum of two unit vectors that are not parallel has a positive scalar product with every nonzero vector of their cone. -/
theorem inner_add_pos {a b x : ℝ²} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : 0 < cross a b) (h1 : 0 < cross a x)
    (h2 : 0 < cross x b) : 0 < inner ℝ (a + b) x := by
  have hl := cross_sq_add_inner_sq a b
  rw [ha, hb] at hl
  have hi : 0 < 1 + inner ℝ a b := by
    by_contra hno
    push Not at hno
    nlinarith [mul_nonneg (neg_nonneg.2 hno) (by linarith : (0 : ℝ) ≤ 1 - inner ℝ a b), mul_pos hab hab]
  have haa : inner ℝ a a = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : inner ℝ b b = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have h := congrArg (fun v => inner ℝ (a + b) v) (cross_cramer a b x)
  simp only [inner_add_right, inner_add_left, real_inner_smul_right, haa, hbb, real_inner_comm a b] at h
  rw [inner_add_left]
  have hs : 0 < cross a b * (inner ℝ a x + inner ℝ b x) := by
    nlinarith [mul_pos h1 hi, mul_pos h2 hi]
  exact (mul_pos_iff_of_pos_left hab).1 hs

/-- Unit vectors in an open half-plane, no two parallel, neighbours with a sum longer than 1: the sum of all is at least 1
long, and longer than 1 if there are at least two. -/
theorem one_lt_norm_sum {ι : Type*} (u : ι → ℝ²) {ξ : ℝ²} (hξ : ξ ≠ 0) (T : Finset ι) :
    (∀ i ∈ T, 0 < cross ξ (u i)) → (∀ i ∈ T, ‖u i‖ = 1) →
    (∀ i ∈ T, ∀ j ∈ T, i ≠ j → cross (u i) (u j) ≠ 0) →
    (∀ i ∈ T, ∀ j ∈ T, 0 < cross (u i) (u j) →
      (∀ l ∈ T, ¬ (0 < cross (u i) (u l) ∧ 0 < cross (u l) (u j))) → 1 < ‖u i + u j‖) →
    (T.Nonempty → 1 ≤ ‖∑ i ∈ T, u i‖) ∧ (2 ≤ T.card → 1 < ‖∑ i ∈ T, u i‖) := by
  induction T using Finset.strongInduction with
  | H T ih =>
  intro hpos hunit hne hadj
  have hsuff : 2 ≤ T.card → 1 < ‖∑ i ∈ T, u i‖ := by
    intro hc
    have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
    have hξ2 : 0 < ‖ξ‖ ^ 2 := by positivity
    obtain ⟨i, hi, himax⟩ := T.exists_max_image (fun l => inner ℝ ξ (u l) / cross ξ (u l)) hTne
    obtain ⟨j, hj, hjmin⟩ := T.exists_min_image (fun l => inner ℝ ξ (u l) / cross ξ (u l)) hTne
    have key : ∀ a ∈ T, ∀ b ∈ T, a ≠ b →
        inner ℝ ξ (u b) / cross ξ (u b) ≤ inner ℝ ξ (u a) / cross ξ (u a) → 0 < cross (u a) (u b) := by
      intro a ha b hb hab h
      rw [div_le_div_iff₀ (hpos b hb) (hpos a ha)] at h
      have h' := norm_sq_mul_cross ξ (u a) (u b)
      have h0 : 0 ≤ ‖ξ‖ ^ 2 * cross (u a) (u b) := by rw [h']; linarith
      exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right h0 hξ2) (Ne.symm (hne a ha b hb hab))
    have hfst : ∀ l ∈ T, l ≠ i → 0 < cross (u i) (u l) := fun l hl hli => key i hi l hl (Ne.symm hli) (himax l hl)
    have hlst : ∀ l ∈ T, l ≠ j → 0 < cross (u l) (u j) := fun l hl hlj => key l hl j hj hlj (hjmin l hl)
    have hij : i ≠ j := by
      rintro rfl
      obtain ⟨l, hl, hli⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) i
      have h1 := hfst l hl hli
      have h2 := hlst l hl hli
      rw [cross_swap] at h2
      linarith
    have hcij := hfst j hj (Ne.symm hij)
    have hj' : j ∈ T.erase i := Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩
    have hsum : ∑ l ∈ T, u l = (u i + u j) + ∑ l ∈ (T.erase i).erase j, u l := by
      rw [← Finset.add_sum_erase T u hi, ← Finset.add_sum_erase (T.erase i) u hj', add_assoc]
    have hmem : ∀ l, l ∈ (T.erase i).erase j ↔ l ≠ j ∧ l ≠ i ∧ l ∈ T := by
      intro l
      rw [Finset.mem_erase, Finset.mem_erase]
    rcases ((T.erase i).erase j).eq_empty_or_nonempty with h0 | h0
    · rw [hsum, h0, Finset.sum_empty, add_zero]
      refine hadj i hi j hj hcij ?_
      rintro l hl ⟨h1, h2⟩
      by_cases hli : l = i
      · rw [hli, cross_self] at h1
        exact lt_irrefl _ h1
      · by_cases hlj : l = j
        · rw [hlj, cross_self] at h2
          exact lt_irrefl _ h2
        · have : l ∈ (T.erase i).erase j := (hmem l).2 ⟨hlj, hli, hl⟩
          rw [h0] at this
          exact Finset.notMem_empty _ this
    · have hss : (T.erase i).erase j ⊂ T :=
        lt_of_le_of_lt (Finset.erase_subset _ _) (Finset.erase_ssubset hi)
      have hT : ∀ l ∈ (T.erase i).erase j, l ∈ T := fun l hl => ((hmem l).1 hl).2.2
      have hS := (ih _ hss (fun l hl => hpos l (hT l hl)) (fun l hl => hunit l (hT l hl))
        (fun a ha b hb => hne a (hT a ha) b (hT b hb)) (by
          intro a ha b hb hab hno
          refine hadj a (hT a ha) b (hT b hb) hab ?_
          rintro l hl ⟨h1, h2⟩
          by_cases hli : l = i
          · have h3 := hfst a (hT a ha) ((hmem a).1 ha).2.1
            rw [hli, cross_swap] at h1
            linarith
          · by_cases hlj : l = j
            · have h3 := hlst b (hT b hb) ((hmem b).1 hb).1
              rw [hlj, cross_swap] at h2
              linarith
            · exact hno l ((hmem l).2 ⟨hlj, hli, hl⟩) ⟨h1, h2⟩)).1 h0
      have hP : 0 < inner ℝ (u i + u j) (∑ l ∈ (T.erase i).erase j, u l) := by
        rw [inner_sum]
        refine Finset.sum_pos (fun l hl => ?_) h0
        obtain ⟨h1, h2, h3⟩ := (hmem l).1 hl
        exact inner_add_pos (hunit i hi) (hunit j hj) hcij (hfst l h3 h2) (hlst l h3 h1)
      rw [hsum]
      have hn := norm_add_sq_real (u i + u j) (∑ l ∈ (T.erase i).erase j, u l)
      have hsq : (1 : ℝ) ^ 2 < ‖(u i + u j) + ∑ l ∈ (T.erase i).erase j, u l‖ ^ 2 := by
        rw [hn]
        nlinarith [sq_nonneg ‖u i + u j‖]
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  refine ⟨fun hT => ?_, hsuff⟩
  by_cases hc : 2 ≤ T.card
  · exact (hsuff hc).le
  · have h1 : T.card = 1 := by
      have := Finset.card_pos.2 hT
      omega
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h1
    rw [Finset.sum_singleton, hunit i (Finset.mem_singleton_self i)]

/-- Vectors in the closed half-plane `0 ≤ cross ξ`, at most one of them on the border: some `ξ'` has all of them in the open
half-plane. -/
theorem exists_pos_direction {ι : Type*} (u : ι → ℝ²) {ξ : ℝ²} (hξ : ξ ≠ 0) (T : Finset ι)
    (h0 : ∀ i ∈ T, 0 ≤ cross ξ (u i)) (hu : ∀ i ∈ T, u i ≠ 0)
    (h1 : ∀ i ∈ T, ∀ j ∈ T, cross ξ (u i) = 0 → cross ξ (u j) = 0 → i = j) :
    ∃ ξ' : ℝ², ξ' ≠ 0 ∧ ∀ i ∈ T, 0 < cross ξ' (u i) := by
  by_cases hz : ∃ i ∈ T, cross ξ (u i) = 0
  · obtain ⟨i, hi, hi0⟩ := hz
    have hself : 0 < cross (-J (u i)) (u i) := by
      have h : cross (-J (u i)) (u i) = ‖u i‖ ^ 2 := by
        rw [norm_sq_eq]
        simp only [cross, PiLp.neg_apply, J_zero_coord, J_one_coord]
        ring
      rw [h]
      have := norm_pos_iff.2 (hu i hi)
      positivity
    have hlin : ∀ (t : ℝ) (l : ι), cross (ξ + t • -J (u i)) (u l) = cross ξ (u l) + t * cross (-J (u i)) (u l) := by
      intro t l
      rw [cross_add_left, cross_smul_left]
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ l ∈ T, 0 < cross (ξ + t • -J (u i)) (u l) := by
      rw [Filter.eventually_all_finset]
      intro l hl
      by_cases hli : l = i
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [hlin, hli, hi0, zero_add]
        exact mul_pos ht hself
      · have hpos : 0 < cross ξ (u l) :=
          lt_of_le_of_ne (h0 l hl) (fun h => hli (h1 l hl i hi h.symm hi0))
        have hcont : Continuous (fun t : ℝ => cross ξ (u l) + t * cross (-J (u i)) (u l)) := by fun_prop
        have ht := (hcont.tendsto' 0 (cross ξ (u l)) (by ring)).eventually (lt_mem_nhds hpos)
        filter_upwards [nhdsWithin_le_nhds ht] with t ht
        rw [hlin]
        exact ht
    obtain ⟨t, ht⟩ := hev.exists
    refine ⟨_, ?_, ht⟩
    intro h
    have := ht i hi
    rw [h] at this
    simp [cross] at this
  · push Not at hz
    exact ⟨ξ, hξ, fun i hi => lt_of_le_of_ne (h0 i hi) (Ne.symm (hz i hi))⟩

/- ### Sides of a convex polygon -/

theorem cross_side_nonneg {X : Finset ℝ²} {a b x : ℝ²} (h : IsSide X a b) (hx : x ∈ X) :
    0 ≤ cross (b - a) (x - b) := by
  have h1 : 0 ≤ cross (b - a) (x - a) := h.2.2.2 x hx
  have e : cross (b - a) (x - b) = cross (b - a) (x - a) := by
    simp only [cross, PiLp.sub_apply]
    ring
  rw [e]
  exact h1

theorem eq_or_eq_of_cross_eq_zero {X : Finset ℝ²} (hX : InConvexPosition X) {a b x : ℝ²} (h : IsSide X a b)
    (hx : x ∈ X) (h0 : cross (b - a) (x - a) = 0) : x = a ∨ x = b := by
  by_contra hno
  push Not at hno
  have h1 : 0 < cross (b - a) (x - a) := Erdos99Lean.det2_pos_of_isSide hX h hx hno.1 hno.2
  exact h1.ne' h0

/-- Two sides with the same direction are equal. -/
theorem side_eq_of_parallel {X : Finset ℝ²} (hX : InConvexPosition X) {p q : ℝ² × ℝ²} (hp : p ∈ ccwSides X)
    (hq : q ∈ ccwSides X) {t : ℝ} (ht : 0 < t) (h : q.2 - q.1 = t • (p.2 - p.1)) : p = q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  rw [mem_ccwSides] at hp hq
  simp only at hp hq h
  have h1 : 0 ≤ cross (b - a) (c - a) := hp.2.2.2 c hq.1
  have h2 : 0 ≤ cross (d - c) (a - c) := hq.2.2.2 a hp.1
  rw [h, cross_smul_left] at h2
  have h3 : cross (b - a) (a - c) = - cross (b - a) (c - a) := by
    simp only [cross, PiLp.sub_apply]
    ring
  have h4 : 0 ≤ cross (b - a) (a - c) := nonneg_of_mul_nonneg_right h2 ht
  have hc0 : cross (b - a) (c - a) = 0 := by linarith
  have hd0 : cross (b - a) (d - a) = 0 := by
    have e : d - a = (d - c) + (c - a) := by abel
    rw [e, cross_add_right, h, cross_smul_right, cross_self, hc0]
    ring
  rcases eq_or_eq_of_cross_eq_zero hX hp hq.1 hc0 with rfl | rfl
  · rcases eq_or_eq_of_cross_eq_zero hX hp hq.2.1 hd0 with rfl | rfl
    · exact absurd rfl hq.2.2.1
    · rfl
  · rcases eq_or_eq_of_cross_eq_zero hX hp hq.2.1 hd0 with rfl | rfl
    · exfalso
      have h5 : (1 + t) • (c - d) = 0 := by
        rw [add_smul, one_smul, ← h]
        abel
      rcases smul_eq_zero.1 h5 with h6 | h6
      · linarith
      · exact hp.2.2.1 (sub_eq_zero.1 h6).symm
    · exact absurd rfl hq.2.2.1

/-- Two sides of a half-plane that are parallel are equal. -/
theorem side_eq_of_cross_eq_zero {X : Finset ℝ²} (hX : InConvexPosition X) {p q : ℝ² × ℝ²} (hp : p ∈ ccwSides X)
    (hq : q ∈ ccwSides X) {ξ : ℝ²} (h1 : 0 < cross ξ (p.2 - p.1)) (h2 : 0 < cross ξ (q.2 - q.1))
    (h : cross (p.2 - p.1) (q.2 - q.1) = 0) : p = q := by
  refine side_eq_of_parallel hX hp hq (div_pos h2 h1) ?_
  have hc := cross_cramer ξ (p.2 - p.1) (q.2 - q.1)
  rw [cross_swap (p.2 - p.1) (q.2 - q.1), h, neg_zero, zero_smul, zero_add] at hc
  rw [div_eq_inv_mul, mul_smul, ← hc, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]

/-- If `c → d` is to the left of `a → b` and `b ≠ c`, then the side `b → b'` after `a → b` has a direction strictly
between the two. -/
theorem adjacent_of_no_side_between {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {a b c d b' : ℝ²}
    (hp : IsSide X a b) (hr : IsSide X b b') (hq : IsSide X c d) (hpq : 0 < cross (b - a) (d - c)) (hbc : b ≠ c) :
    0 < cross (b - a) (b' - b) ∧ 0 < cross (b' - b) (d - c) := by
  have hb'a : b' ≠ a := by
    rintro rfl
    exact not_isSide_both hX h3 hp hr
  have hpr : 0 < cross (b - a) (b' - b) := by
    refine lt_of_le_of_ne (cross_side_nonneg hp hr.2.1) (fun h => ?_)
    have e : cross (b - a) (b' - a) = cross (b - a) (b' - b) := by
      simp only [cross, PiLp.sub_apply]
      ring
    rcases eq_or_eq_of_cross_eq_zero hX hp hr.2.1 (by rw [e, ← h]) with h | h
    · exact hb'a h
    · exact hr.2.2.1 h.symm
  refine ⟨hpr, ?_⟩
  by_contra hno
  push Not at hno
  have h1 : 0 ≤ cross (b - a) (c - b) := cross_side_nonneg hp hq.1
  have h2 : 0 ≤ cross (b' - b) (c - b) := hr.2.2.2 c hq.1
  have h4 : 0 ≤ cross (d - c) (b - c) := hq.2.2.2 b hp.2.1
  have h5 := cross_cramer_left (c - b) (b - a) (b' - b) (d - c)
  have h6 : 0 ≤ cross (d - c) (b' - b) := by
    rw [cross_swap]
    linarith
  have h7 : 0 ≤ cross (d - c) (c - b) := by
    refine nonneg_of_mul_nonneg_right ?_ hpr
    rw [h5]
    exact add_nonneg (mul_nonneg h6 h1) (mul_nonneg hpq.le h2)
  have h8 : cross (d - c) (b - c) = - cross (d - c) (c - b) := by
    simp only [cross, PiLp.sub_apply]
    ring
  rcases eq_or_eq_of_cross_eq_zero hX hq hp.2.1 (by linarith) with h | h
  · exact hbc h
  · subst h
    have := hp.pred_unique hX hq
    subst this
    rw [cross_self] at hpq
    exact lt_irrefl _ hpq

/-- Some side points into the open half-plane `cross ξ < 0`. -/
theorem exists_side_neg {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {ξ : ℝ²} (hξ : ξ ≠ 0) :
    ∃ p ∈ ccwSides X, cross ξ (p.2 - p.1) < 0 := by
  by_contra hno
  push Not at hno
  have hs : ∑ p ∈ ccwSides X, cross ξ (p.2 - p.1) = 0 := by
    rw [← cross_sum_right ξ _ (fun p : ℝ² × ℝ² => p.2 - p.1), sum_ccwSides_sub hX h3]
    simp [cross]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hno).1 hs
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < X.card)
  obtain ⟨b, hab⟩ := exists_isSide hX h3 a ha
  obtain ⟨c, hbc⟩ := exists_isSide hX h3 b hab.2.1
  have h1 : cross ξ (b - a) = 0 := hz (a, b) (mem_ccwSides.2 hab)
  have h2 : cross ξ (c - b) = 0 := hz (b, c) (mem_ccwSides.2 hbc)
  have hn := norm_sq_mul_cross ξ (b - a) (c - a)
  have e : cross ξ (c - a) = 0 := by
    have : c - a = (c - b) + (b - a) := by abel
    rw [this, cross_add_right, h1, h2, add_zero]
  rw [h1, e, mul_zero, mul_zero, sub_zero] at hn
  have hξ2 : ‖ξ‖ ^ 2 ≠ 0 := by positivity
  rcases eq_or_eq_of_cross_eq_zero hX hab hbc.2.1 ((mul_eq_zero.1 hn).resolve_left hξ2) with h | h
  · subst h
    exact not_isSide_both hX h3 hab hbc
  · exact hbc.2.2.1 h.symm

/- ### Counting -/

theorem sum_one_sub_sign {ι : Type*} (S : Finset ι) (g : ι → ℝ) :
    ∑ i ∈ S, (1 - ((SignType.sign (g i) : SignType) : ℤ)) =
      2 * ((S.filter (fun i => g i < 0)).card : ℤ) + ((S.filter (fun i => g i = 0)).card : ℤ) := by
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rcases lt_trichotomy (g i) 0 with h | h | h
  · simp [h, h.ne]
  · simp [h]
  · simp [h, h.ne', h.le]

/-- Unit sides, angles > 60 degrees: twice the number of sides in the open half-plane `cross ξ < 0` plus the number of sides
parallel to `ξ` is at least 4. -/
theorem four_le_count {X : Finset ℝ²} (hX : InConvexPosition X) (h4 : 4 ≤ X.card)
    (hunit : ∀ a b, IsSide X a b → dist a b = 1) (hdiag : ∀ a b c, IsSide X a b → IsSide X b c → 1 < dist a c)
    {ξ : ℝ²} (hξ : ξ ≠ 0) :
    4 ≤ 2 * ((ccwSides X).filter (fun p => cross ξ (p.2 - p.1) < 0)).card +
      ((ccwSides X).filter (fun p => cross ξ (p.2 - p.1) = 0)).card := by
  have h3 : 3 ≤ X.card := by omega
  by_contra hno
  push Not at hno
  obtain ⟨s, hs, hsneg⟩ := exists_side_neg hX h3 hξ
  have hsN : s ∈ (ccwSides X).filter (fun p => cross ξ (p.2 - p.1) < 0) := Finset.mem_filter.2 ⟨hs, hsneg⟩
  have hNpos := Finset.card_pos.2 ⟨s, hsN⟩
  have hN : ((ccwSides X).filter (fun p => cross ξ (p.2 - p.1) < 0)).card ≤ 1 := by omega
  have hZ : ((ccwSides X).filter (fun p => cross ξ (p.2 - p.1) = 0)).card ≤ 1 := by omega
  set T := (ccwSides X).erase s with hT
  have hTS : ∀ p ∈ T, p ∈ ccwSides X := fun p hp => Finset.mem_of_mem_erase hp
  have hT0 : ∀ p ∈ T, 0 ≤ cross ξ (p.2 - p.1) := by
    intro p hp
    by_contra hneg
    push Not at hneg
    exact (Finset.mem_erase.1 hp).1
      (Finset.card_le_one.1 hN p (Finset.mem_filter.2 ⟨hTS p hp, hneg⟩) s hsN)
  have hnorm : ∀ p ∈ ccwSides X, ‖p.2 - p.1‖ = 1 := by
    intro p hp
    rw [← dist_eq_norm, dist_comm]
    exact hunit _ _ (mem_ccwSides.1 hp)
  obtain ⟨ξ', hξ', hpos⟩ := exists_pos_direction (fun p : ℝ² × ℝ² => p.2 - p.1) hξ T hT0
    (fun p hp h => by
      have h1 := hnorm p (hTS p hp)
      rw [h, norm_zero] at h1
      exact zero_ne_one h1)
    (fun p hp q hq h1 h2 => Finset.card_le_one.1 hZ p (Finset.mem_filter.2 ⟨hTS p hp, h1⟩) q
      (Finset.mem_filter.2 ⟨hTS q hq, h2⟩))
  have hmain := (one_lt_norm_sum (fun p : ℝ² × ℝ² => p.2 - p.1) hξ' T hpos (fun p hp => hnorm p (hTS p hp))
    (fun p hp q hq hpq h => hpq (side_eq_of_cross_eq_zero hX (hTS p hp) (hTS q hq) (hpos p hp) (hpos q hq) h))
    (by
      rintro ⟨a, b⟩ hp ⟨c, d⟩ hq hpq hbetween
      have hp' : IsSide X a b := mem_ccwSides.1 (hTS _ hp)
      have hq' : IsSide X c d := mem_ccwSides.1 (hTS _ hq)
      change 0 < cross (b - a) (d - c) at hpq
      change 1 < ‖b - a + (d - c)‖
      have hbc : b = c := by
        by_contra hbc
        obtain ⟨b', hr⟩ := exists_isSide hX h3 b hp'.2.1
        obtain ⟨h1, h2⟩ := adjacent_of_no_side_between hX h3 hp' hr hq' hpq hbc
        refine hbetween (b, b') (Finset.mem_erase.2 ⟨?_, mem_ccwSides.2 hr⟩) ⟨h1, h2⟩
        intro hrs
        rw [← hrs] at hsneg
        have h5 := cross_cramer_right ξ (b - a) (d - c) (b' - b)
        have h6 : 0 ≤ cross ξ (b - a) := hT0 _ hp
        have h7 : 0 ≤ cross ξ (d - c) := hT0 _ hq
        have h8 : cross (b - a) (d - c) * cross ξ (b' - b) < 0 := mul_neg_of_pos_of_neg hpq hsneg
        linarith [mul_nonneg h2.le h6, mul_nonneg h1.le h7]
      subst hbc
      have h := hdiag a b d hp' hq'
      rw [dist_comm, dist_eq_norm] at h
      have e : b - a + (d - b) = d - a := by abel
      rw [e]
      exact h)).2 (by
        rw [hT, Finset.card_erase_of_mem hs, card_ccwSides hX h3]
        omega)
  have hsum := Finset.add_sum_erase (ccwSides X) (fun p : ℝ² × ℝ² => p.2 - p.1) hs
  rw [sum_ccwSides_sub hX h3] at hsum
  rw [← hT] at hsum
  have h9 := eq_neg_of_add_eq_zero_right hsum
  rw [h9, norm_neg, hnorm s hs] at hmain
  exact lt_irrefl _ hmain

/- ### Lemma 1.13 -/

theorem neg_ne_zero_vec {ξ : ℝ²} (hξ : ξ ≠ 0) : -ξ ≠ 0 := neg_ne_zero.2 hξ

/-- From a lower bound for the count for every `ξ` to the bound for the sum of the signs. -/
theorem abs_sum_sign_le_of_count {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) (m : ℕ)
    (h : ∀ ξ : ℝ², ξ ≠ 0 → m ≤ 2 * ((ccwSides X).filter (fun p => cross ξ (p.2 - p.1) < 0)).card +
      ((ccwSides X).filter (fun p => cross ξ (p.2 - p.1) = 0)).card) {ξ : ℝ²} (hξ : ξ ≠ 0) :
    |∑ p ∈ ccwSides X, ((SignType.sign (cross ξ (p.2 - p.1)) : SignType) : ℤ)| ≤ (X.card : ℤ) - m := by
  have key : ∀ ζ : ℝ², ζ ≠ 0 →
      ∑ p ∈ ccwSides X, ((SignType.sign (cross ζ (p.2 - p.1)) : SignType) : ℤ) ≤ (X.card : ℤ) - m := by
    intro ζ hζ
    have h1 := sum_one_sub_sign (ccwSides X) (fun p => cross ζ (p.2 - p.1))
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_ccwSides hX h3, nsmul_eq_mul, mul_one] at h1
    have h2 := h ζ hζ
    zify at h2
    linarith
  rw [abs_le]
  refine ⟨?_, key ξ hξ⟩
  have h1 := key (-ξ) (neg_ne_zero_vec hξ)
  have h2 : ∑ p ∈ ccwSides X, ((SignType.sign (cross (-ξ) (p.2 - p.1)) : SignType) : ℤ) =
      -∑ p ∈ ccwSides X, ((SignType.sign (cross ξ (p.2 - p.1)) : SignType) : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have e : cross (-ξ) (p.2 - p.1) = -cross ξ (p.2 - p.1) := by
      simp only [cross, PiLp.neg_apply]
      ring
    rw [e, Left.sign_neg]
    simp
  rw [h2] at h1
  linarith

/-- **Lemma 1.13, any convex polygon (pockets):** the signs of `cross ξ` over the `k` sides add up to at most `k - 2` in
absolute value. -/
theorem abs_sum_sign_le_sub_two {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {ξ : ℝ²} (hξ : ξ ≠ 0) :
    |∑ p ∈ ccwSides X, ((SignType.sign (cross ξ (p.2 - p.1)) : SignType) : ℤ)| ≤ (X.card : ℤ) - 2 := by
  refine abs_sum_sign_le_of_count hX h3 2 (fun ζ hζ => ?_) hξ
  obtain ⟨s, hs, hsneg⟩ := exists_side_neg hX h3 hζ
  have hsN : s ∈ (ccwSides X).filter (fun p => cross ζ (p.2 - p.1) < 0) := Finset.mem_filter.2 ⟨hs, hsneg⟩
  have := Finset.card_pos.2 ⟨s, hsN⟩
  omega

/-- **Lemma 1.13, unit sides:** if all sides have length 1 and consecutive sides are at an angle of the polygon > 60
degrees, the signs of `cross ξ` over the `k ≥ 4` sides add up to at most `k - 4` in absolute value. -/
theorem abs_sum_sign_le_sub_four {X : Finset ℝ²} (hX : InConvexPosition X) (h4 : 4 ≤ X.card)
    (hunit : ∀ a b, IsSide X a b → dist a b = 1) (hdiag : ∀ a b c, IsSide X a b → IsSide X b c → 1 < dist a c)
    {ξ : ℝ²} (hξ : ξ ≠ 0) :
    |∑ p ∈ ccwSides X, ((SignType.sign (cross ξ (p.2 - p.1)) : SignType) : ℤ)| ≤ (X.card : ℤ) - 4 :=
  abs_sum_sign_le_of_count hX (by omega) 4 (fun _ hζ => four_le_count hX h4 hunit hdiag hζ) hξ

/- ### The same with `Real.sign` -/

theorem real_sign_eq (x : ℝ) : Real.sign x = (((SignType.sign x : SignType) : ℤ) : ℝ) := by
  rcases lt_trichotomy x 0 with h | h | h
  · simp [Real.sign_of_neg h, h]
  · simp [h]
  · simp [Real.sign_of_pos h, h]

theorem abs_sum_real_sign_le_sub_two {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {ξ : ℝ²}
    (hξ : ξ ≠ 0) : |∑ p ∈ ccwSides X, Real.sign (cross ξ (p.2 - p.1))| ≤ (X.card : ℝ) - 2 := by
  simp only [real_sign_eq]
  exact_mod_cast abs_sum_sign_le_sub_two hX h3 hξ

theorem abs_sum_real_sign_le_sub_four {X : Finset ℝ²} (hX : InConvexPosition X) (h4 : 4 ≤ X.card)
    (hunit : ∀ a b, IsSide X a b → dist a b = 1) (hdiag : ∀ a b c, IsSide X a b → IsSide X b c → 1 < dist a c)
    {ξ : ℝ²} (hξ : ξ ≠ 0) : |∑ p ∈ ccwSides X, Real.sign (cross ξ (p.2 - p.1))| ≤ (X.card : ℝ) - 4 := by
  simp only [real_sign_eq]
  exact_mod_cast abs_sum_sign_le_sub_four hX h4 hunit hdiag hξ

/- ### An instance: the unit square -/

/-- The corners of the unit square. -/
noncomputable def unitSquare : Finset ℝ² := {!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]}

theorem mem_unitSquare {v : ℝ²} : v ∈ unitSquare ↔ (v 0 = 0 ∨ v 0 = 1) ∧ (v 1 = 0 ∨ v 1 = 1) := by
  have h : ∀ s t : ℝ, v = !₂[s, t] ↔ v 0 = s ∧ v 1 = t := by
    intro s t
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩
      exact ext2 h0 h1
  simp only [unitSquare, Finset.mem_insert, Finset.mem_singleton, h]
  tauto

theorem card_unitSquare : unitSquare.card = 4 := by
  have h : ∀ s t s' t' : ℝ, (!₂[s, t] : ℝ²) = !₂[s', t'] → s = s' ∧ t = t' := fun s t s' t' h =>
    ⟨congrArg (fun v : ℝ² => v 0) h, congrArg (fun v : ℝ² => v 1) h⟩
  unfold unitSquare
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · rw [Finset.mem_singleton]
    intro h1
    linarith [(h _ _ _ _ h1).1]
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h1 | h1)
    · linarith [(h _ _ _ _ h1).2]
    · linarith [(h _ _ _ _ h1).1]
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h1 | h1 | h1)
    · linarith [(h _ _ _ _ h1).1]
    · linarith [(h _ _ _ _ h1).1]
    · linarith [(h _ _ _ _ h1).2]

theorem inConvexPosition_unitSquare : InConvexPosition unitSquare := by
  have hbox : convexHull ℝ (unitSquare : Set ℝ²) ⊆ {v : ℝ² | ∀ i : Fin 2, 0 ≤ v i ∧ v i ≤ 1} := by
    refine convexHull_min ?_ ?_
    · intro v hv
      obtain ⟨h0, h1⟩ := mem_unitSquare.1 (Finset.mem_coe.1 hv)
      intro i
      fin_cases i
      · rcases h0 with h | h <;> simp [h]
      · rcases h1 with h | h <;> simp [h]
    · intro v hv w hw a b ha hb hab i
      obtain ⟨h1, h2⟩ := hv i
      obtain ⟨h3, h4⟩ := hw i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      constructor
      · positivity
      · nlinarith [mul_nonneg ha (sub_nonneg.2 h2), mul_nonneg hb (sub_nonneg.2 h4)]
  have hcoord : ∀ s t r a b : ℝ, 0 < a → 0 < b → a + b = 1 → 0 ≤ s ∧ s ≤ 1 → 0 ≤ t ∧ t ≤ 1 → a * s + b * t = r →
      r = 0 ∨ r = 1 → s = r := by
    rintro s t r a b ha hb hab ⟨h1, h2⟩ ⟨h3, h4⟩ h (rfl | rfl)
    · nlinarith [mul_nonneg ha.le h1, mul_nonneg hb.le h3, (mul_eq_zero.1 (le_antisymm
        (by linarith [mul_nonneg hb.le h3] : a * s ≤ 0) (mul_nonneg ha.le h1))).resolve_left ha.ne']
    · have h5 : a * (1 - s) = 0 := le_antisymm
        (by nlinarith [mul_nonneg hb.le (sub_nonneg.2 h4)]) (mul_nonneg ha.le (sub_nonneg.2 h2))
      linarith [(mul_eq_zero.1 h5).resolve_left ha.ne']
  intro x hx
  obtain ⟨hx0, hx1⟩ := mem_unitSquare.1 hx
  refine mem_extremePoints_iff_left.2 ⟨subset_convexHull ℝ _ (Finset.mem_coe.2 hx), ?_⟩
  rintro y hy z hz ⟨a, b, ha, hb, hab, h⟩
  have h0 : a * y 0 + b * z 0 = x 0 := by
    rw [← h]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : a * y 1 + b * z 1 = x 1 := by
    rw [← h]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ext2 (hcoord _ _ _ a b ha hb hab (hbox hy 0) (hbox hz 0) h0 hx0)
    (hcoord _ _ _ a b ha hb hab (hbox hy 1) (hbox hz 1) h1 hx1)

theorem isSide_unitSquare {a b : ℝ²} (h : IsSide unitSquare a b) :
    (a 0 = 0 ∧ a 1 = 0 ∧ b 0 = 1 ∧ b 1 = 0) ∨ (a 0 = 1 ∧ a 1 = 0 ∧ b 0 = 1 ∧ b 1 = 1) ∨
    (a 0 = 1 ∧ a 1 = 1 ∧ b 0 = 0 ∧ b 1 = 1) ∨ (a 0 = 0 ∧ a 1 = 1 ∧ b 0 = 0 ∧ b 1 = 0) := by
  obtain ⟨ha, hb, hab, hs⟩ := h
  have h' : ∀ s t : ℝ, (s = 0 ∨ s = 1) → (t = 0 ∨ t = 1) →
      0 ≤ (b 0 - a 0) * (t - a 1) - (b 1 - a 1) * (s - a 0) := fun s t hs' ht' =>
    hs !₂[s, t] (mem_unitSquare.2 ⟨hs', ht'⟩)
  have h00 := h' 0 0 (Or.inl rfl) (Or.inl rfl)
  have h10 := h' 1 0 (Or.inr rfl) (Or.inl rfl)
  have h11 := h' 1 1 (Or.inr rfl) (Or.inr rfl)
  have h01 := h' 0 1 (Or.inl rfl) (Or.inr rfl)
  have hne : ¬ (a 0 = b 0 ∧ a 1 = b 1) := fun h => hab (ext2 h.1 h.2)
  obtain ⟨ha0, ha1⟩ := mem_unitSquare.1 ha
  obtain ⟨hb0, hb1⟩ := mem_unitSquare.1 hb
  rcases ha0 with ha0 | ha0 <;> rcases ha1 with ha1 | ha1 <;> rcases hb0 with hb0 | hb0 <;>
    rcases hb1 with hb1 | hb1 <;> rw [ha0, ha1, hb0, hb1] at h00 h10 h11 h01 hne <;>
    first
      | (exfalso; exact hne ⟨rfl, rfl⟩)
      | (exfalso; linarith)
      | simp [ha0, ha1, hb0, hb1]

/-- The hypotheses of `abs_sum_sign_le_sub_four` hold together at the unit square. -/
theorem unitSquare_hyps : InConvexPosition unitSquare ∧ 4 ≤ unitSquare.card ∧
    (∀ a b, IsSide unitSquare a b → dist a b = 1) ∧
    (∀ a b c, IsSide unitSquare a b → IsSide unitSquare b c → 1 < dist a c) := by
  refine ⟨inConvexPosition_unitSquare, card_unitSquare.ge, fun a b h => ?_, fun a b c h h' => ?_⟩
  · have hd := dist_sq_eq a b
    have : dist a b ^ 2 = 1 := by
      rcases isSide_unitSquare h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
        rw [hd, h1, h2, h3, h4] <;> norm_num
    exact (pow_eq_one_iff_of_nonneg dist_nonneg two_ne_zero).1 this
  · have hd := dist_sq_eq a c
    have h2 : (1 : ℝ) ^ 2 < dist a c ^ 2 := by
      rw [hd]
      rcases isSide_unitSquare h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
        rcases isSide_unitSquare h' with ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩ <;>
        first
          | (exfalso; linarith)
          | (rw [h1, h2, k3, k4]; norm_num)
    exact lt_of_pow_lt_pow_left₀ 2 dist_nonneg h2

end E99Hoop.SecOne
