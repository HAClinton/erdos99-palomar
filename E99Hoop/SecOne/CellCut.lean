module

public import E99Hoop.SecOne.SatDefs

@[expose] public section

/-!
# E99Hoop, Section 1: F1, the cells' side of Lemma 1.15 (Lean push HSECA, helper CELLCUT)

Setting: `A` a lex-minimal optimum with `n ≥ 3` points, `o` the centre, `R > 0` the radius, tents as in `SatDefs.lean`; every edge of the core
has its place in the disk of radius `1 + δ/4` (`hplace`). `w = wt X` is the weight and `k = X.card` the number of corners of a cell X.

* `sum_rimW_add_innerW`: the shares of all places and of the inside add up to the total weight of the exceptional cells;
  `sum_rimW_add_innerW_le`: which is at most the number q of the sides of F. `rimW_nonneg`, `innerW_nonneg`.
* `abs_sum_sign_le_wt`: **Lemma 1.13 for a cell:** the signs of the sides of X against any cut `ξ ≠ 0` add up to at most w in absolute value.
* `exists_unit_start`: the sides of a cell can be walked from a corner such that all steps but the last are unit.
  `dist_corner_le`, `dist_midpt_le`: two corners, and two midpoints of sides, are at distance at most k (even k - 1).
* `abs_tent_sub_le`: so a tent changes by at most `tentLip δ * k / R` between two sides of X.
* `cell_cut`: **the bound for one cell:** the sum of `cutFun` over its sides is at most `L / (L - 4)` times the share of X at the place plus
  `6 * tentLip δ * L / R * w`, for every natural L > 4.
* `sum_cells_cut`: **the bound for all exceptional cells:** at most `L / (L - 4) * w_j + 6 * tentLip δ * L / R * q`.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc polySucc_mem polySucc_iterate_mem IsLexMinimalOptimum core IsEdgeT edgesT
  mem_edgesT)

namespace E99Hoop.SecOne

/- ### The walk around a cell -/

/-- A polygon with at most one side that isn't unit has a corner from which all steps but the last are unit. -/
theorem exists_unit_start {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) (h1 : (addedSides X).card ≤ 1) :
    ∃ d ∈ X, ∀ i, i + 1 < X.card → dist ((polySucc X)^[i] d) ((polySucc X)^[i + 1] d) = 1 := by
  rcases (addedSides X).eq_empty_or_nonempty with h0 | ⟨⟨c, d⟩, hp⟩
  · obtain ⟨d, hd⟩ := Finset.card_pos.1 (by omega : 0 < X.card)
    refine ⟨d, hd, fun i _ => ?_⟩
    by_contra hne
    rw [Function.iterate_succ_apply'] at hne
    have h2 := isSide_polySucc hX h3 (polySucc_iterate_mem hX h3 hd i)
    have h4 : ((polySucc X)^[i] d, polySucc X ((polySucc X)^[i] d)) ∈ addedSides X := mem_addedSides.2 ⟨h2, hne⟩
    rw [h0] at h4
    exact Finset.notMem_empty _ h4
  · have hd : d ∈ X := (mem_addedSides.1 hp).1.2.1
    refine ⟨d, hd, fun i hi => ?_⟩
    by_contra hne
    rw [Function.iterate_succ_apply'] at hne
    have h2 := isSide_polySucc hX h3 (polySucc_iterate_mem hX h3 hd i)
    have h4 : ((polySucc X)^[i] d, polySucc X ((polySucc X)^[i] d)) ∈ addedSides X := mem_addedSides.2 ⟨h2, hne⟩
    have h5 := (Prod.ext_iff.1 (Finset.card_le_one.1 h1 _ h4 _ hp)).2
    simp only at h5
    have h6 : Function.IsPeriodicPt (polySucc X) (i + 1) d := by
      unfold Function.IsPeriodicPt Function.IsFixedPt
      rw [Function.iterate_succ_apply']
      exact h5
    have h7 := h6.minimalPeriod_le (Nat.succ_pos i)
    rw [Erdos99Lean.polySucc_minimalPeriod hX h3 hd] at h7
    omega

/-- Two corners of a polygon with at most one side that isn't unit are at distance at most `k - 1`. -/
theorem dist_corner_le {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) (h1 : (addedSides X).card ≤ 1)
    {x y : ℝ²} (hx : x ∈ X) (hy : y ∈ X) : dist x y ≤ (X.card : ℝ) - 1 := by
  obtain ⟨d, hd, hstep⟩ := exists_unit_start hX h3 h1
  have hidx : ∀ z ∈ X, ∃ i, i < X.card ∧ (polySucc X)^[i] d = z := by
    intro z hz
    obtain ⟨i, hi⟩ := Erdos99Lean.polySucc_cycle hX h3 hd hz
    refine ⟨i % X.card, Nat.mod_lt _ (by omega), ?_⟩
    rw [← hi]
    conv_lhs => rw [← Erdos99Lean.polySucc_minimalPeriod hX h3 hd]
    exact Function.iterate_mod_minimalPeriod_eq
  have key : ∀ i j, i ≤ j → j < X.card → dist ((polySucc X)^[i] d) ((polySucc X)^[j] d) ≤ (X.card : ℝ) - 1 := by
    intro i j hij hj
    have h2 := dist_le_Ico_sum_of_dist_le (f := fun m => (polySucc X)^[m] d) hij (d := fun _ => (1 : ℝ))
      (fun {m} _ hm => (hstep m (by omega)).le)
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at h2
    have h4 : j - i + 1 ≤ X.card := by omega
    have h5 : ((j - i : ℕ) : ℝ) + 1 ≤ X.card := by exact_mod_cast h4
    exact h2.trans (by linarith)
  obtain ⟨i, hi, rfl⟩ := hidx x hx
  obtain ⟨j, hj, rfl⟩ := hidx y hy
  rcases le_total i j with hij | hij
  · exact key i j hij hj
  · rw [dist_comm]
    exact key j i hij hi

theorem dist_midpt_le_half (p q : ℝ² × ℝ²) : ‖midpt p - midpt q‖ ≤ 1 / 2 * (dist p.1 q.1 + dist p.2 q.2) := by
  have e : midpt p - midpt q = (1 / 2 : ℝ) • ((p.1 - q.1) + (p.2 - q.2)) := by
    unfold midpt
    module
  rw [e, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), dist_eq_norm, dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)

/-- Two midpoints of sides are at distance at most `k - 1`. -/
theorem dist_midpt_le {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) (h1 : (addedSides X).card ≤ 1)
    {p q : ℝ² × ℝ²} (hp : p ∈ ccwSides X) (hq : q ∈ ccwSides X) : ‖midpt p - midpt q‖ ≤ (X.card : ℝ) - 1 := by
  have hp' := mem_ccwSides.1 hp
  have hq' := mem_ccwSides.1 hq
  have h2 := dist_midpt_le_half p q
  have h4 := dist_corner_le hX h3 h1 hp'.1 hq'.1
  have h5 := dist_corner_le hX h3 h1 hp'.2.1 hq'.2.1
  linarith

theorem tentLip_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ tentLip δ := by
  unfold tentLip
  positivity

section Lex

variable {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
include h

/-- **Two corners of a cell are at distance at most k.** -/
theorem IsCell.dist_corner_le_card {X : Finset ℝ²} (hX : IsCell A X) {x y : ℝ²} (hx : x ∈ X) (hy : y ∈ X) : dist x y ≤ X.card := by
  have := dist_corner_le hX.2.1 hX.three_le (IsCell.card_added_le_one h hX) hx hy
  linarith

/-- **Two midpoints of sides of a cell are at distance at most k.** -/
theorem IsCell.dist_midpt_le_card {X : Finset ℝ²} (hX : IsCell A X) {p q : ℝ² × ℝ²} (hp : p ∈ ccwSides X) (hq : q ∈ ccwSides X) :
    ‖midpt p - midpt q‖ ≤ X.card := by
  have := dist_midpt_le hX.2.1 hX.three_le (IsCell.card_added_le_one h hX) hp hq
  linarith

/- ### Lemma 1.13 for a cell -/

/-- **The signs of the sides of a cell against a cut add up to at most its weight.** -/
theorem abs_sum_sign_le_wt {X : Finset ℝ²} (hX : IsCell A X) {ξ : ℝ²} (hξ : ξ ≠ 0) :
    |∑ p ∈ ccwSides X, Real.sign (cross ξ (edir p))| ≤ (wt X : ℝ) := by
  rcases wt_cases h hX with ⟨h0, h4, hw⟩ | ⟨-, h3, hw⟩
  · have hunit : ∀ a b, IsSide X a b → dist a b = 1 := by
      intro a b hs
      by_contra hd
      have h1 : (a, b) ∈ addedSides X := mem_addedSides.2 ⟨hs, hd⟩
      rw [h0] at h1
      exact Finset.notMem_empty _ h1
    have hdiag : ∀ a b c, IsSide X a b → IsSide X b c → 1 < dist a c := by
      intro a b c h1 h2
      have ha := Erdos99Lean.core_subset A (hX.1 h1.1)
      have hb := Erdos99Lean.core_subset A (hX.1 h1.2.1)
      have hc := Erdos99Lean.core_subset A (hX.1 h2.2.1)
      have hac : a ≠ c := by
        rintro rfl
        exact Erdos99Lean.not_isSide_both hX.2.1 hX.three_le h1 h2
      refine lt_of_le_of_ne (lex_sep h a ha c hc hac) fun he => ?_
      exact h.1.2.1 ⟨a, ha, b, hb, c, hc, hunit _ _ h1, hunit _ _ h2, he.symm⟩
    have h1 := abs_sum_real_sign_le_sub_four hX.2.1 h4 hunit hdiag hξ
    rw [hw]
    push_cast
    exact h1
  · have h1 := abs_sum_real_sign_le_sub_two hX.2.1 h3 hξ
    rw [hw]
    push_cast
    exact h1

/- ### The shares -/

omit h in
theorem isCell_of_exc {X : Finset ℝ²} (hX : X ∈ excCells A) : IsCell A X := mem_cells.1 (Finset.mem_filter.1 hX).1

theorem share_nonneg {X : Finset ℝ²} (hX : IsCell A X) : 0 ≤ share X := by
  have h1 : (0 : ℝ) ≤ wt X := by exact_mod_cast wt_nonneg h hX
  exact div_nonneg h1 (Nat.cast_nonneg _)

theorem rimW_nonneg {δ : ℝ} (hT : TentFacts δ) (o : ℝ²) (R : ℝ) (j : ℕ) : 0 ≤ rimW A o R δ j :=
  Finset.sum_nonneg fun _ hX => Finset.sum_nonneg fun _ _ => mul_nonneg (share_nonneg h (isCell_of_exc hX)) (hT.tent_nonneg _ _)

theorem innerW_nonneg {δ : ℝ} (hT : TentFacts δ) (o : ℝ²) (R : ℝ) : 0 ≤ innerW A o R δ :=
  Finset.sum_nonneg fun _ hX => Finset.sum_nonneg fun _ _ => mul_nonneg (share_nonneg h (isCell_of_exc hX)) (hT.coreTent_nonneg _)

omit h in
/-- **The shares of all places and of the inside add up to the total weight of the exceptional cells.** -/
theorem sum_rimW_add_innerW {δ : ℝ} (hT : TentFacts δ) {o : ℝ²} {R : ℝ}
    (hplace : ∀ p : ℝ² × ℝ², p.1 ∈ core A → p.2 ∈ core A → ‖place o R p‖ ≤ 1 + δ / 4) :
    ∑ j ∈ Finset.range (rimM δ), rimW A o R δ j + innerW A o R δ = ((∑ X ∈ excCells A, wt X : ℤ) : ℝ) := by
  unfold rimW innerW
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  push_cast
  refine Finset.sum_congr rfl fun X hX => ?_
  have hc := isCell_of_exc hX
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  have h1 : ∀ p ∈ ccwSides X, ∑ j ∈ Finset.range (rimM δ), share X * tent δ j (place o R p) + share X * coreTent δ (place o R p) =
      share X := by
    intro p hp
    have hp' := mem_ccwSides.1 hp
    rw [← Finset.mul_sum, ← mul_add, add_comm, hT.sum_eq _ (hplace p (hc.1 hp'.1) (hc.1 hp'.2.1)), mul_one]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, card_ccwSides hc.2.1 hc.three_le, nsmul_eq_mul]
  have h3 : (X.card : ℝ) ≠ 0 := by
    have := hc.three_le
    exact_mod_cast (by omega : X.card ≠ 0)
  unfold share
  field_simp

theorem sum_wt_exc_le (hn : 3 ≤ n) : ((∑ X ∈ excCells A, wt X : ℤ) : ℝ) ≤ (edgesT A).card := by
  have h1 := (sum_wt_le h hn).2
  rw [← sum_wt_exc h] at h1
  exact_mod_cast h1

/-- The shares together are at most the number of the sides of F. -/
theorem sum_rimW_add_innerW_le (hn : 3 ≤ n) {δ : ℝ} (hT : TentFacts δ) {o : ℝ²} {R : ℝ}
    (hplace : ∀ p : ℝ² × ℝ², p.1 ∈ core A → p.2 ∈ core A → ‖place o R p‖ ≤ 1 + δ / 4) :
    ∑ j ∈ Finset.range (rimM δ), rimW A o R δ j + innerW A o R δ ≤ (edgesT A).card := by
  rw [sum_rimW_add_innerW hT hplace]
  exact sum_wt_exc_le h hn

/- ### The bound for one cell -/

/-- A tent changes little between two sides of a cell. -/
theorem abs_tent_sub_le {δ : ℝ} (hT : TentFacts δ) (hδ : 0 < δ) {o : ℝ²} {R : ℝ} (hR : 0 < R)
    (hplace : ∀ p : ℝ² × ℝ², p.1 ∈ core A → p.2 ∈ core A → ‖place o R p‖ ≤ 1 + δ / 4) {X : Finset ℝ²} (hX : IsCell A X) (j : ℕ)
    {p q : ℝ² × ℝ²} (hp : p ∈ ccwSides X) (hq : q ∈ ccwSides X) :
    |tent δ j (place o R p) - tent δ j (place o R q)| ≤ tentLip δ * X.card / R := by
  have hp' := mem_ccwSides.1 hp
  have hq' := mem_ccwSides.1 hq
  have h1 := hT.lip j _ _ (hplace p (hX.1 hp'.1) (hX.1 hp'.2.1)) (hplace q (hX.1 hq'.1) (hX.1 hq'.2.1))
  have e : place o R p - place o R q = R⁻¹ • (midpt p - midpt q) := by
    unfold place
    module
  have h2 : ‖place o R p - place o R q‖ ≤ X.card / R := by
    rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (IsCell.dist_midpt_le_card h hX hp hq) (inv_nonneg.2 hR.le)
  calc _ ≤ _ := h1
    _ ≤ tentLip δ * (X.card / R) := mul_le_mul_of_nonneg_left h2 (tentLip_nonneg hδ)
    _ = _ := by ring

omit h in
theorem abs_real_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num

/-- **The bound for one exceptional cell.** -/
theorem cell_cut {δ : ℝ} (hT : TentFacts δ) (hδ : 0 < δ) {o : ℝ²} {R : ℝ} (hR : 0 < R)
    (hplace : ∀ p : ℝ² × ℝ², p.1 ∈ core A → p.2 ∈ core A → ‖place o R p‖ ≤ 1 + δ / 4) {X : Finset ℝ²} (hX : X ∈ excCells A)
    {L : ℕ} (hL : 4 < L) (j : ℕ) {ξ : ℝ²} (hξ : ξ ≠ 0) :
    |∑ p ∈ ccwSides X, cutFun o R δ j ξ p| ≤
      ((L : ℝ) / (L - 4)) * ∑ p ∈ ccwSides X, share X * tent δ j (place o R p) + 6 * tentLip δ * L / R * wt X := by
  have hc := isCell_of_exc hX
  have hL' : (4 : ℝ) < L := by exact_mod_cast hL
  have hk3 := hc.three_le
  have hk0 : (0 : ℝ) < X.card := by exact_mod_cast (by omega : 0 < X.card)
  have hw1 : (1 : ℝ) ≤ wt X := by exact_mod_cast one_le_wt h hX
  have hlip := tentLip_nonneg hδ
  set g : ℝ² × ℝ² → ℝ := fun p => tent δ j (place o R p) with hg
  have hg0 : ∀ p, 0 ≤ g p := fun p => hT.tent_nonneg _ _
  have hS0 : 0 ≤ ∑ p ∈ ccwSides X, g p := Finset.sum_nonneg fun p _ => hg0 p
  have hsh : ∑ p ∈ ccwSides X, share X * g p = share X * ∑ p ∈ ccwSides X, g p := (Finset.mul_sum _ _ _).symm
  have hcut : ∑ p ∈ ccwSides X, cutFun o R δ j ξ p = ∑ p ∈ ccwSides X, g p * Real.sign (cross ξ (edir p)) := rfl
  have hE0 : 0 ≤ 6 * tentLip δ * L / R * wt X := by positivity
  change _ ≤ (L : ℝ) / (L - 4) * ∑ p ∈ ccwSides X, share X * g p + _
  rw [hcut, hsh]
  have hcard : (ccwSides X).card = X.card := card_ccwSides hc.2.1 hc.three_le
  rcases le_or_gt X.card L with hkL | hkL
  · -- few sides: the tent is nearly constant on the cell
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.1 (by omega : 0 < (ccwSides X).card)
    have hkL' : (X.card : ℝ) ≤ L := by exact_mod_cast hkL
    have hnear : ∀ p ∈ ccwSides X, ∀ q ∈ ccwSides X, |g p - g q| ≤ tentLip δ * L / R := by
      intro p hp q hq
      refine (abs_tent_sub_le h hT hδ hR hplace hc j hp hq).trans ?_
      gcongr
    set lam : ℝ := tentLip δ * L / R with hlam
    have hlam0 : 0 ≤ lam := by positivity
    have h5 : (X.card : ℝ) ≤ 5 * wt X := by exact_mod_cast card_le_five_wt h hc (Finset.mem_filter.1 hX).2
    have e1 : ∑ p ∈ ccwSides X, g p * Real.sign (cross ξ (edir p)) =
        g p₀ * ∑ p ∈ ccwSides X, Real.sign (cross ξ (edir p)) +
          ∑ p ∈ ccwSides X, (g p - g p₀) * Real.sign (cross ξ (edir p)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    have b1 : |g p₀ * ∑ p ∈ ccwSides X, Real.sign (cross ξ (edir p))| ≤ g p₀ * wt X := by
      rw [abs_mul, abs_of_nonneg (hg0 p₀)]
      exact mul_le_mul_of_nonneg_left (abs_sum_sign_le_wt h hc hξ) (hg0 p₀)
    have b2 : |∑ p ∈ ccwSides X, (g p - g p₀) * Real.sign (cross ξ (edir p))| ≤ X.card * lam := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ p ∈ ccwSides X, |(g p - g p₀) * Real.sign (cross ξ (edir p))| ≤ lam := by
        intro p hp
        rw [abs_mul]
        calc _ ≤ lam * 1 := mul_le_mul (hnear p hp p₀ hp₀) (abs_real_sign_le_one _) (abs_nonneg _) hlam0
          _ = lam := mul_one _
      refine (Finset.sum_le_card_nsmul _ _ _ this).trans_eq ?_
      rw [hcard, nsmul_eq_mul]
    have b3 : X.card * g p₀ ≤ ∑ p ∈ ccwSides X, g p + X.card * lam := by
      have h6 : ∑ p ∈ ccwSides X, g p₀ ≤ ∑ p ∈ ccwSides X, (g p + lam) :=
        Finset.sum_le_sum fun p hp => by linarith [(abs_le.1 (hnear p₀ hp₀ p hp)).2]
      rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, hcard, nsmul_eq_mul, nsmul_eq_mul] at h6
    have b4 : g p₀ * wt X ≤ share X * ∑ p ∈ ccwSides X, g p + wt X * lam := by
      have h7 := mul_le_mul_of_nonneg_left b3 (share_nonneg h hc)
      have h8 : share X * X.card = wt X := div_mul_cancel₀ _ hk0.ne'
      calc g p₀ * wt X = share X * (X.card * g p₀) := by rw [← h8]; ring
        _ ≤ share X * (∑ p ∈ ccwSides X, g p + X.card * lam) := h7
        _ = share X * ∑ p ∈ ccwSides X, g p + (share X * X.card) * lam := by ring
        _ = _ := by rw [h8]
    have b5 : share X * ∑ p ∈ ccwSides X, g p ≤ (L : ℝ) / (L - 4) * (share X * ∑ p ∈ ccwSides X, g p) := by
      refine le_mul_of_one_le_left (mul_nonneg (share_nonneg h hc) hS0) ?_
      rw [one_le_div (by linarith)]
      linarith
    have b6 : (X.card : ℝ) * lam ≤ 5 * wt X * lam := mul_le_mul_of_nonneg_right h5 hlam0
    have e2 : 6 * tentLip δ * L / R * wt X = 5 * wt X * lam + wt X * lam := by
      rw [hlam]
      ring
    rw [e1, e2]
    refine (abs_add_le _ _).trans ?_
    linarith
  · -- many sides: the share of a side is nearly 1
    have hkL' : (L : ℝ) < X.card := by exact_mod_cast hkL
    have b1 : |∑ p ∈ ccwSides X, g p * Real.sign (cross ξ (edir p))| ≤ ∑ p ∈ ccwSides X, g p := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [abs_mul, abs_of_nonneg (hg0 p)]
      exact mul_le_of_le_one_right (hg0 p) (abs_real_sign_le_one _)
    have hw4 : (X.card : ℝ) - 4 ≤ wt X := by
      rcases wt_cases h hc with ⟨-, -, hw⟩ | ⟨-, -, hw⟩ <;> rw [hw] <;> push_cast <;> linarith
    have b2 : 1 ≤ (L : ℝ) / (L - 4) * share X := by
      unfold share
      rw [div_mul_div_comm, one_le_div (mul_pos (by linarith) hk0)]
      nlinarith
    have b3 : ∑ p ∈ ccwSides X, g p ≤ (L : ℝ) / (L - 4) * (share X * ∑ p ∈ ccwSides X, g p) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left hS0 b2
    linarith

/-- **The bound for all exceptional cells** (the cells' side of Lemma 1.15). -/
theorem sum_cells_cut (hn : 3 ≤ n) {δ : ℝ} (hT : TentFacts δ) (hδ : 0 < δ) {o : ℝ²} {R : ℝ} (hR : 0 < R)
    (hplace : ∀ p : ℝ² × ℝ², p.1 ∈ core A → p.2 ∈ core A → ‖place o R p‖ ≤ 1 + δ / 4)
    {L : ℕ} (hL : 4 < L) (j : ℕ) {ξ : ℝ²} (hξ : ξ ≠ 0) :
    |∑ X ∈ excCells A, ∑ p ∈ ccwSides X, cutFun o R δ j ξ p| ≤
      ((L : ℝ) / (L - 4)) * rimW A o R δ j + 6 * tentLip δ * L / R * (edgesT A).card := by
  have hlip := tentLip_nonneg hδ
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun X hX => cell_cut h hT hδ hR hplace hX hL j hξ).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 := sum_wt_exc_le h hn
  push_cast at h1
  have h2 : 6 * tentLip δ * L / R * ∑ X ∈ excCells A, (wt X : ℝ) ≤ 6 * tentLip δ * L / R * (edgesT A).card :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  unfold rimW
  linarith

end Lex

end E99Hoop.SecOne
