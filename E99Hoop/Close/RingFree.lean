module

public import E99Hoop.Close.Ring
public import E99Hoop.SecOne.RhombiArea
public import Erdos99Lean.DiscPacking

@[expose] public section

/-!
# E99Hoop, Section 1.7: the free points outside the large cell (Lean push HCLOSE)

In the setting `Ring n A X o R δ`. A free point of `A` (no core point) outside the large cell lies in a small cell, or beyond an added side of `F`, which is a side
of a small cell; so it is near a corner of a small cell. (The text's caps over the sides of `F` in the area estimate of Proposition 1.25; here points are counted, no area.)

* `cap_long`: (1.19) for a chord of any length `ℓ ≤ R/5` between two diametral points: the points of `A` beyond it are within `2ℓ/3` of one end.
* `side_le_card`, `dist_corners_le`: a side of a small cell is at most `k` long, two corners are at distance at most `2k` (`k` the number of sides).
* `exists_corner_lt_one`: a point of a closed unit rhombus is at distance `< 1` from a corner, so no free point lies in a rhombus.
* `Ring.free_near_small`, `Ring.card_free_le`: at most `2025 w_sm²` free points lie outside the large cell.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc IsLexMinimalOptimum core diamPoints IsEdgeT edgesT primeEdges primeFaces)

namespace E99Hoop.Close

open E99Hoop.SecOne

/- ### Caps over longer chords -/

/-- A point with a partner has a supporting line of the hull. -/
theorem exists_support_partner {A : Finset ℝ²} {a a' : ℝ²} (hD : 0 < Metric.diam (A : Set ℝ²)) (ha' : a' ∈ A)
    (haa : dist a a' = Metric.diam (A : Set ℝ²)) : ∃ ν : ℝ², ‖ν‖ = 1 ∧ ∀ y ∈ convexHull ℝ (A : Set ℝ²), inner ℝ (y - a) ν ≤ (0 : ℝ) := by
  have hn : 0 < ‖a - a'‖ := by rw [← dist_eq_norm, haa]; exact hD
  refine ⟨‖a - a'‖⁻¹ • (a - a'), by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'], ?_⟩
  have hconv : Convex ℝ {y : ℝ² | inner ℝ (y - a) (‖a - a'‖⁻¹ • (a - a')) ≤ (0 : ℝ)} := by
    intro x hx y hy s t hs ht hst
    have hx' : inner ℝ (x - a) (‖a - a'‖⁻¹ • (a - a')) ≤ (0 : ℝ) := hx
    have hy' : inner ℝ (y - a) (‖a - a'‖⁻¹ • (a - a')) ≤ (0 : ℝ) := hy
    have e : s • x + t • y - a = s • (x - a) + t • (y - a) := by
      rw [show s = 1 - t by linarith]
      module
    change inner ℝ (s • x + t • y - a) (‖a - a'‖⁻¹ • (a - a')) ≤ (0 : ℝ)
    rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith
  refine fun y hy => convexHull_min (fun x hx => ?_) hconv hy
  change inner ℝ (x - a) (‖a - a'‖⁻¹ • (a - a')) ≤ (0 : ℝ)
  have h1 := inner_partner_nonneg (Finset.mem_coe.1 hx) ha' haa
  rw [real_inner_smul_right, real_inner_comm, ← neg_sub a x, inner_neg_right]
  have h2 : 0 ≤ ‖a - a'‖⁻¹ * inner ℝ (a - a') (a - x) := mul_nonneg (inv_nonneg.2 hn.le) h1
  linarith

/-- **(1.19) for longer chords**, by scaling `cap_of_normals`. -/
theorem cap_long {K : Set ℝ²} {o x x' ν ν' y : ℝ²} {R δ : ℝ} (hδ : 0 ≤ δ) (hsm : 100 * δ ≤ R) (hℓ : 0 < dist x x') (hR5 : 5 * dist x x' ≤ R)
    (hin : Metric.closedBall o (R - δ) ⊆ K) (hxK : x ∈ K) (hxK' : x' ∈ K)
    (hx : dist x o ≤ R + δ) (hx' : dist x' o ≤ R + δ) (hν : ‖ν‖ = 1) (hν' : ‖ν'‖ = 1) (hsup : ∀ y ∈ K, inner ℝ (y - x) ν ≤ 0)
    (hsup' : ∀ y ∈ K, inner ℝ (y - x') ν' ≤ 0) (ho : 0 ≤ cross (x' - x) (o - x)) (hy : y ∈ K)
    (hout : cross (x' - x) (y - x) < 0) : dist y x ≤ dist x x' ∨ dist y x' ≤ dist x x' := by
  set ℓ := dist x x' with hℓdef
  have hc : 0 < ℓ⁻¹ := inv_pos.2 hℓ
  have hds : ∀ u v : ℝ², dist (ℓ⁻¹ • u) (ℓ⁻¹ • v) = ℓ⁻¹ * dist u v := by
    intro u v
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hc]
  have hcr : ∀ u v w z : ℝ², cross (ℓ⁻¹ • u - ℓ⁻¹ • v) (ℓ⁻¹ • w - ℓ⁻¹ • z) = ℓ⁻¹ * (ℓ⁻¹ * cross (u - v) (w - z)) := by
    intro u v w z
    rw [← smul_sub, ← smul_sub, cross_smul_left, cross_smul_right]
  have hsupp : ∀ z μ : ℝ², (∀ y ∈ K, inner ℝ (y - z) μ ≤ (0 : ℝ)) → ∀ y ∈ (fun u : ℝ² => ℓ⁻¹ • u) '' K, inner ℝ (y - ℓ⁻¹ • z) μ ≤ (0 : ℝ) := by
    rintro z μ hz _ ⟨y, hy, rfl⟩
    change inner ℝ (ℓ⁻¹ • y - ℓ⁻¹ • z) μ ≤ (0 : ℝ)
    rw [← smul_sub, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le (hz y hy)
  have hsum : ℓ⁻¹ * R + ℓ⁻¹ * δ = ℓ⁻¹ * (R + δ) := by ring
  have key := cap_of_normals (K := (fun u : ℝ² => ℓ⁻¹ • u) '' K) (o := ℓ⁻¹ • o) (x := ℓ⁻¹ • x) (x' := ℓ⁻¹ • x') (ν := ν) (ν' := ν')
    (y := ℓ⁻¹ • y) (R := ℓ⁻¹ * R) (δ := ℓ⁻¹ * δ) (by positivity) (by
      have := mul_le_mul_of_nonneg_left hsm hc.le
      linarith) (by
      have := mul_le_mul_of_nonneg_left hR5 hc.le
      rw [mul_left_comm, inv_mul_cancel₀ hℓ.ne'] at this
      linarith) (by
      intro z hz
      refine ⟨ℓ • z, hin ?_, ?_⟩
      · rw [Metric.mem_closedBall] at hz ⊢
        have h1 : z = ℓ⁻¹ • (ℓ • z) := by rw [smul_smul, inv_mul_cancel₀ hℓ.ne', one_smul]
        rw [h1, hds, ← mul_sub] at hz
        exact le_of_mul_le_mul_left hz hc
      · change ℓ⁻¹ • (ℓ • z) = z
        rw [smul_smul, inv_mul_cancel₀ hℓ.ne', one_smul])
    ⟨x, hxK, rfl⟩ ⟨x', hxK', rfl⟩ (by rw [hds, hsum]; exact mul_le_mul_of_nonneg_left hx hc.le)
    (by rw [hds, hsum]; exact mul_le_mul_of_nonneg_left hx' hc.le) (by rw [hds]; exact inv_mul_cancel₀ hℓ.ne') hν hν'
    (hsupp x ν hsup) (hsupp x' ν' hsup') (by rw [hcr]; positivity) ⟨y, hy, rfl⟩
    (by rw [hcr]; exact mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg hc hout))
  rw [hds, hds] at key
  have hback : ∀ d : ℝ, ℓ⁻¹ * d ≤ 2 / 3 → d ≤ ℓ := by
    intro d hd
    have h1 := mul_le_mul_of_nonneg_left hd hℓ.le
    rw [← mul_assoc, mul_inv_cancel₀ hℓ.ne', one_mul] at h1
    linarith
  exact key.imp (hback _) (hback _)

/- ### The size of a small cell -/

/-- The way between two corners is at most the perimeter. -/
theorem dist_le_perimeter {Q : Finset ℝ²} (hQ : InConvexPosition Q) (h3 : 3 ≤ Q.card) {a b : ℝ²} (ha : a ∈ Q) (hb : b ∈ Q) :
    dist a b ≤ ∑ p ∈ ccwSides Q, dist p.1 p.2 := by
  obtain ⟨i, hi⟩ := Erdos99Lean.polySucc_cycle hQ h3 ha hb
  have hpos : 0 < Q.card := by omega
  have hi' : (polySucc Q)^[i % Q.card] a = b := by
    rw [← Erdos99Lean.polySucc_minimalPeriod hQ h3 ha, Function.iterate_mod_minimalPeriod_eq]
    exact hi
  have hlt := Nat.mod_lt i hpos
  set m := i % Q.card
  have h1 : dist a b ≤ ∑ j ∈ Finset.range m, dist ((polySucc Q)^[j] a) ((polySucc Q)^[j + 1] a) := by
    have := dist_le_range_sum_dist (fun j => (polySucc Q)^[j] a) m
    rwa [hi'] at this
  refine h1.trans ?_
  rw [sum_ccwSides hQ h3 (fun p => dist p.1 p.2), ← sum_walk hQ h3 ha (fun c => dist c (polySucc Q c))]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hlt.le) fun _ _ _ => dist_nonneg).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun j _ => by rw [Function.iterate_succ_apply']

section Lex

variable {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
include h

/-- Every side of a cell with `k` sides is at most `k` long. -/
theorem side_le_card {Q : Finset ℝ²} (hQ : IsCell A Q) {a b : ℝ²} (hs : IsSide Q a b) : dist a b ≤ Q.card := by
  have h3 := hQ.three_le
  have h3' : (3 : ℝ) ≤ Q.card := by exact_mod_cast h3
  by_cases hd : dist a b = 1
  · rw [hd]
    linarith
  · have hmem : (a, b) ∈ ccwSides Q := mem_ccwSides.2 hs
    have h0 := sum_ccwSides_sub hQ.2.1 h3
    rw [← Finset.add_sum_erase _ _ hmem] at h0
    have h1 : b - a = -∑ p ∈ (ccwSides Q).erase (a, b), (p.2 - p.1) := eq_neg_of_add_eq_zero_left h0
    have hunit : ∀ p ∈ (ccwSides Q).erase (a, b), ‖p.2 - p.1‖ = 1 := by
      intro p hp
      obtain ⟨hne, hp'⟩ := Finset.mem_erase.1 hp
      rw [← dist_eq_norm, dist_comm]
      by_contra hp1
      have hle := IsCell.card_added_le_one h hQ
      rw [Finset.card_le_one] at hle
      exact hne (hle p (mem_addedSides.2 ⟨mem_ccwSides.1 hp', hp1⟩) (a, b) (mem_addedSides.2 ⟨hs, hd⟩))
    rw [dist_comm, dist_eq_norm, h1, norm_neg]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_congr rfl hunit, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h4 := Finset.card_erase_le (s := ccwSides Q) (a := (a, b))
    rw [card_ccwSides hQ.2.1 h3] at h4
    exact_mod_cast h4

/-- Two corners of a cell with `k` sides are at distance at most `2k`. -/
theorem dist_corners_le {Q : Finset ℝ²} (hQ : IsCell A Q) {a b : ℝ²} (ha : a ∈ Q) (hb : b ∈ Q) : dist a b ≤ 2 * Q.card := by
  have h3 := hQ.three_le
  refine (dist_le_perimeter hQ.2.1 h3 ha hb).trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun p : ℝ² × ℝ² => dist p.1 p.2 ≠ 1)]
  have h1 : ∑ p ∈ (ccwSides Q).filter (fun p => dist p.1 p.2 ≠ 1), dist p.1 p.2 ≤ Q.card := by
    have h2 : ∑ p ∈ (ccwSides Q).filter (fun p => dist p.1 p.2 ≠ 1), dist p.1 p.2 ≤ ((addedSides Q).card : ℝ) * Q.card := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun p hp => side_le_card h hQ (mem_ccwSides.1 (Finset.mem_filter.1 hp).1)
    have h4 : ((addedSides Q).card : ℝ) ≤ 1 := by exact_mod_cast IsCell.card_added_le_one h hQ
    refine h2.trans ?_
    have := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) Q.card)
    linarith
  have h2 : ∑ p ∈ (ccwSides Q).filter (fun p => ¬ dist p.1 p.2 ≠ 1), dist p.1 p.2 ≤ Q.card := by
    rw [Finset.sum_congr rfl (fun p hp => not_not.1 (Finset.mem_filter.1 hp).2), Finset.sum_const, nsmul_eq_mul, mul_one]
    have h4 := Finset.card_filter_le (ccwSides Q) (fun p => ¬ dist p.1 p.2 ≠ 1)
    rw [card_ccwSides hQ.2.1 h3] at h4
    exact_mod_cast h4
  linarith

end Lex

/- ### Rhombi hold no free point -/

/-- A point of a closed unit rhombus is at distance `< 1` from a corner: the mean of the squared distances, with the weights of the point, is at most 1/2. -/
theorem exists_corner_lt_one {a u w x : ℝ²} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hx : x ∈ convexHull ℝ ((({a, a + u, a + w, a + u + w} : Finset ℝ²)) : Set ℝ²)) :
    ∃ c ∈ ({a, a + u, a + w, a + u + w} : Finset ℝ²), dist x c < 1 := by
  obtain ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩ := convexHull_min (vertices_subset_paraClosed a u w) (convex_paraClosed a u w) hx
  by_contra hno
  push Not at hno
  have hsq : ∀ c ∈ ({a, a + u, a + w, a + u + w} : Finset ℝ²), 1 ≤ dist (a + s • u + t • w) c ^ 2 := by
    intro c hc
    have := pow_le_pow_left₀ zero_le_one (hno c hc) 2
    rwa [one_pow] at this
  have h1 := hsq a (by simp)
  have h2 := hsq (a + u) (by simp)
  have h3 := hsq (a + w) (by simp)
  have h4 := hsq (a + u + w) (by simp)
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_eq, hu, one_pow]
  have hw2 : w 0 ^ 2 + w 1 ^ 2 = 1 := by rw [← norm_sq_eq, hw, one_pow]
  rw [dist_sq_eq] at h1 h2 h3 h4
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 h3 h4
  have m1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 ht1))
  have m2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hs0 (sub_nonneg.2 ht1))
  have m3 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (sub_nonneg.2 hs1) ht0)
  have m4 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hs0 ht0)
  have key : (1 : ℝ) ≤ s * (1 - s) * (u 0 ^ 2 + u 1 ^ 2) + t * (1 - t) * (w 0 ^ 2 + w 1 ^ 2) := by linarith
  rw [hu2, hw2] at key
  nlinarith [sq_nonneg (s - 1 / 2), sq_nonneg (t - 1 / 2)]

theorem isCell_of_small {A X Q : Finset ℝ²} (hQ : Q ∈ smallCells A X) : IsCell A Q :=
  mem_cells.1 (Finset.mem_filter.1 (Finset.mem_of_mem_erase hQ)).1

namespace Ring

variable {n : ℕ} {A X : Finset ℝ²} {o : ℝ²} {R δ : ℝ} (h : Ring n A X o R δ)
include h

/-- A cell with an added side is a small cell. -/
theorem small_of_added {Q : Finset ℝ²} (hQ : IsCell A Q) {a b : ℝ²} (hs : IsSide Q a b) (hd : dist a b ≠ 1) : Q ∈ smallCells A X := by
  refine Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨mem_cells.2 hQ, ?_⟩⟩
  · rintro rfl
    exact hd (h.unit hs)
  · intro h0
    have h1 := ((wt_eq_zero_iff h.lex hQ).1 h0).2
    have h2 : (a, b) ∈ addedSides Q := mem_addedSides.2 ⟨hs, hd⟩
    rw [h1] at h2
    exact Finset.notMem_empty _ h2

/-- An added side of `F` is a side of a small cell. -/
theorem exists_small_of_added {a b : ℝ²} (hs : IsEdgeT A a b) (hd : dist a b ≠ 1) : ∃ Q ∈ smallCells A X, IsSide Q a b := by
  have hc := lex_diam_core h.lex
  have hp : (a, b) ∈ innerDarts A := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hc hs.1, hc hs.2.1⟩, Or.inr hs, edgeT_asymm h.lex h.three_le hs⟩
  obtain ⟨Q, ⟨hQ, hs'⟩, -⟩ := exists_unique_cell h.lex h.three_le hp
  exact ⟨Q, h.small_of_added (mem_cells.1 hQ) hs' hd, hs'⟩


/-- A free point of `A` is at distance at least 1 from every core point. -/
theorem free_dist {x c : ℝ²} (hx : x ∈ A) (hxc : x ∉ core A) (hc : c ∈ core A) : 1 ≤ dist x c :=
  lex_sep h.lex x hx c (Erdos99Lean.core_subset A hc) (by rintro rfl; exact hxc hc)

/-- **A free point outside the large cell is within `2k` of every corner of... one corner of a small cell with `k` sides.** -/
theorem free_near_small {x : ℝ²} (hx : x ∈ A) (hxc : x ∉ core A) (hxX : x ∉ convexHull ℝ (X : Set ℝ²)) :
    ∃ Q ∈ smallCells A X, ∃ c ∈ Q, dist x c ≤ 2 * Q.card := by
  have hF := inConvexPosition_diamPoints h.lex
  have hF3 := three_le_diam h.lex h.three_le
  have hK := h.lex.isNormalForm.convexHull_core_eq (lex_diam_core h.lex)
  -- a point in the closed polygon of a cell
  have hinQ : ∀ Q ∈ smallCells A X, x ∈ convexHull ℝ (Q : Set ℝ²) → ∃ Q ∈ smallCells A X, ∃ c ∈ Q, dist x c ≤ 2 * Q.card := by
    intro Q hQ hxQ
    have hc := isCell_of_small hQ
    obtain ⟨c, hcQ⟩ := Finset.card_pos.1 (by have := hc.three_le; omega : 0 < Q.card)
    refine ⟨Q, hQ, c, hcQ, ?_⟩
    exact Metric.mem_closedBall.1 (convexHull_min (fun y hy => Metric.mem_closedBall.2 (dist_corners_le h.lex hc (Finset.mem_coe.1 hy) hcQ))
      (convex_closedBall c _) hxQ)
  by_cases hxF : x ∈ convexHull ℝ (diamPoints A : Set ℝ²)
  · set z := Erdos99.toC x with hz
    by_cases hzd : z ∈ EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (primeEdges A)
    · rcases hzd with hzV | hzE
      · exfalso
        rw [Finset.mem_coe, Erdos99.mem_cVerts, hz, LinearIsometryEquiv.symm_apply_apply] at hzV
        exact hxc hzV
      · obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 hzE
        induction e using Sym2.ind with
        | _ α β =>
        obtain ⟨a, rfl⟩ : ∃ a, Erdos99.toC a = α := ⟨Erdos99.toC.symm α, Erdos99.toC.apply_symm_apply α⟩
        obtain ⟨b, rfl⟩ : ∃ b, Erdos99.toC b = β := ⟨Erdos99.toC.symm β, Erdos99.toC.apply_symm_apply β⟩
        rw [EstablishedExternalResults.edgeSeg_mk] at hze
        have hxs : x ∈ segment ℝ a b := by
          obtain ⟨s, t, hs, ht, hst, hst'⟩ := hze
          refine ⟨s, t, hs, ht, hst, Erdos99.toC.injective ?_⟩
          rw [map_add, map_smul, map_smul]
          exact hst'
        have hac := (mem_core_of_primeEdge h.lex he).1
        have hbc := (mem_core_of_primeEdge h.lex he).2
        have h1 := h.free_dist hx hxc hac
        have h2 := h.free_dist hx hxc hbc
        have h3 := dist_add_dist_of_mem_segment hxs
        rw [dist_comm a x] at h3
        have hd : dist a b ≠ 1 := by
          intro hd
          linarith
        have side : ∀ a b : ℝ², IsEdgeT A a b → dist a b ≠ 1 → x ∈ segment ℝ a b → ∃ Q ∈ smallCells A X, ∃ c ∈ Q, dist x c ≤ 2 * Q.card := by
          intro a b hs hd hxs
          obtain ⟨Q, hQ, hsQ⟩ := h.exists_small_of_added hs hd
          exact hinQ Q hQ ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Finset.mem_coe.2 hsQ.1))
            (subset_convexHull ℝ _ (Finset.mem_coe.2 hsQ.2.1)) hxs)
        rcases (mk_mem_primeEdges h.lex).1 he with h4 | h4 | h4
        · exact absurd h4.2.2 hd
        · exact side a b h4 hd hxs
        · exact side b a h4 (by rw [dist_comm]; exact hd) (by rw [segment_symm]; exact hxs)
    · -- x lies in a bounded face
      have hzK : z ∈ convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ) := by
        rw [hz, Erdos99Lean.toC_mem_convexHull_iff, hK]
        exact hxF
      have hzi : z ∈ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) := by
        by_contra hni
        exact hzd (h.lex.isNormalForm.mem_primeDrawing_of_frontier (hull_interior_nonempty h.lex h.three_le) hzK hni)
      set f := connectedComponentIn (EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (primeEdges A))ᶜ z with hf
      have hff : f ∈ primeFaces A := EstablishedExternalResults.mem_faces_iff.2 ⟨z, hzd, rfl⟩
      have hzf : z ∈ f := mem_connectedComponentIn hzd
      have hfb : Bornology.IsBounded f :=
        ((Erdos99.cVerts (core A)).finite_toSet.isCompact_convexHull ℝ).isBounded.subset
          ((face_subset_interior h.lex hff hzf hzi).trans interior_subset)
      obtain ⟨Q, hQ, hfQ, -⟩ := exists_cell_of_face h.lex hff hfb
      have hxQ : x ∈ convexHull ℝ (Q : Set ℝ²) := by
        rw [hfQ, cInterior_eq] at hzf
        exact (Erdos99Lean.toC_mem_convexHull_iff Q x).1 (interior_subset hzf)
      refine hinQ Q (Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨mem_cells.2 hQ, fun h0 => ?_⟩⟩) hxQ
      · rintro rfl
        exact hxX hxQ
      · have hrh := (mem_rhombi_iff h.lex).2 ⟨mem_cells.2 hQ, h0⟩
        obtain ⟨a, u, w, hrep, hu, hw, -⟩ := Erdos99.rhombus_rep (lex_sepCore h.lex) (lex_triCore h.lex) hrh
        have hxQ' := hxQ
        rw [hrep] at hxQ'
        obtain ⟨c, hc, hdc⟩ := exists_corner_lt_one hu hw hxQ'
        rw [← hrep] at hc
        exact absurd (h.free_dist hx hxc (hQ.1 hc)) (not_le.2 hdc)
  · -- beyond a side of F
    obtain ⟨a, ha, hneg⟩ : ∃ a ∈ diamPoints A, cross (polySucc (diamPoints A) a - a) (x - a) < 0 := by
      by_contra hno
      push Not at hno
      apply hxF
      apply Erdos99Lean.mem_convexHull_of_depth_nonneg hF hF3
      intro a ha
      rw [Erdos99Lean.inner_rot_eq_det2]
      change 0 ≤ cross (Erdos99Lean.edgeDir (diamPoints A) a) (x - a)
      unfold Erdos99Lean.edgeDir Erdos99Lean.edgeLen
      rw [cross_smul_left]
      have := hno a ha
      positivity
    have hs := isSide_polySucc hF hF3 ha
    set b := polySucc (diamPoints A) a with hb
    have hR := h.round.big
    have hsm := h.round.small
    have hδ := h.round.nonneg
    have hD : 0 < Metric.diam (A : Set ℝ²) := by rw [h.round.diam]; linarith
    obtain ⟨haA, a', ha', haa⟩ := (Erdos99Lean.mem_diamPoints A a).1 hs.1
    obtain ⟨hbA, b', hb', hbb⟩ := (Erdos99Lean.mem_diamPoints A b).1 hs.2.1
    obtain ⟨ν, hν, hsup⟩ := exists_support_partner hD ha' haa
    obtain ⟨ν', hν', hsup'⟩ := exists_support_partner hD hb' hbb
    have hXA : convexHull ℝ (X : Set ℝ²) ⊆ convexHull ℝ (A : Set ℝ²) :=
      convexHull_mono (Finset.coe_subset.2 (h.cell.1.trans (Erdos99Lean.core_subset A)))
    have hlen : 5 * dist a b ≤ R := by
      have h1 := h.nearF.side_length_le hs
      have h2 : √(δ * R) ≤ R / 100 := by
        rw [Real.sqrt_le_left (by linarith)]
        have := mul_le_mul_of_nonneg_right hsm (show 0 ≤ R by linarith)
        nlinarith
      linarith
    have ho : 0 ≤ cross (b - a) (o - a) := by
      refine cross_nonneg_of_mem_hull hs ?_
      rw [← hK]
      exact convexHull_mono (Finset.coe_subset.2 h.cell.1) (h.round.inner (Metric.mem_closedBall_self (by linarith)))
    have hcap := cap_long hδ (by linarith) (dist_pos.2 hs.2.2.1) hlen (h.round.inner.trans hXA) (subset_convexHull ℝ _ (Finset.mem_coe.2 haA))
      (subset_convexHull ℝ _ (Finset.mem_coe.2 hbA)) (h.round.outer a haA) (h.round.outer b hbA) hν hν' hsup hsup' ho
      (subset_convexHull ℝ _ (Finset.mem_coe.2 hx)) hneg
    have hac := lex_diam_core h.lex hs.1
    have hbc := lex_diam_core h.lex hs.2.1
    by_cases hd : dist a b = 1
    · -- over a unit side there is no point at all: (1.19) with 2/3
      exfalso
      have hcap' := cap_of_normals hδ (by linarith) (by linarith) (h.round.inner.trans hXA) (subset_convexHull ℝ _ (Finset.mem_coe.2 haA))
        (subset_convexHull ℝ _ (Finset.mem_coe.2 hbA)) (h.round.outer a haA) (h.round.outer b hbA) hd hν hν' hsup hsup' ho
        (subset_convexHull ℝ _ (Finset.mem_coe.2 hx)) hneg
      have h1 := h.free_dist hx hxc hac
      have h2 := h.free_dist hx hxc hbc
      rcases hcap' with h3 | h3 <;> linarith
    · obtain ⟨Q, hQ, hsQ⟩ := h.exists_small_of_added hs hd
      have h1 := side_le_card h.lex (isCell_of_small hQ) hsQ
      have h2 : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
      rcases hcap with h3 | h3
      · exact ⟨Q, hQ, a, hsQ.1, by linarith⟩
      · exact ⟨Q, hQ, b, hsQ.2.1, by linarith⟩

/-- The free points of `A` outside the large cell. -/
noncomputable def _root_.E99Hoop.Close.freeOut (A X : Finset ℝ²) : Finset ℝ² :=
  A.filter (fun x => x ∉ core A ∧ x ∉ convexHull ℝ (X : Set ℝ²))

/-- **At most `2025 w_sm²` free points lie outside the large cell.** -/
theorem card_free_le : ((freeOut A X).card : ℝ) ≤ 2025 * (smallW A X : ℝ) ^ 2 := by
  have hpt : ∀ Q ∈ smallCells A X, ∃ c, c ∈ Q := by
    intro Q hQ
    exact Finset.card_pos.1 (by have := (isCell_of_small hQ).three_le; omega : 0 < Q.card)
  choose! c hc using hpt
  have hsub : freeOut A X ⊆ (smallCells A X).biUnion (fun Q => A.filter (fun x => dist x (c Q) ≤ 4 * Q.card)) := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hx
    obtain ⟨Q, hQ, a, ha, hda⟩ := h.free_near_small h1 h2 h3
    refine Finset.mem_biUnion.2 ⟨Q, hQ, Finset.mem_filter.2 ⟨h1, ?_⟩⟩
    have h4 := dist_corners_le h.lex (isCell_of_small hQ) ha (hc Q hQ)
    have h5 := dist_triangle x a (c Q)
    linarith
  have hone : ∀ Q ∈ smallCells A X, ((A.filter (fun x => dist x (c Q) ≤ 4 * Q.card)).card : ℝ) ≤ 81 * (Q.card : ℝ) ^ 2 := by
    intro Q hQ
    have h3 : (3 : ℝ) ≤ Q.card := by exact_mod_cast (isCell_of_small hQ).three_le
    have h1 := Erdos99Lean.card_le_of_separated_ball (X := A.filter (fun x => dist x (c Q) ≤ 4 * Q.card))
      (fun p hp q hq hpq => lex_sep h.lex p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1 hpq) (c Q) (4 * Q.card + 1 / 2) (by positivity)
      (fun p hp => (Finset.mem_filter.1 hp).2.trans_lt (by linarith))
    refine h1.trans ?_
    nlinarith
  have hk : ∑ Q ∈ smallCells A X, (Q.card : ℝ) ≤ 5 * smallW A X := by exact_mod_cast h.sum_card_small_le
  have h0 : (0 : ℝ) ≤ ∑ Q ∈ smallCells A X, (Q.card : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  calc ((freeOut A X).card : ℝ) ≤ ∑ Q ∈ smallCells A X, ((A.filter (fun x => dist x (c Q) ≤ 4 * Q.card)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ Q ∈ smallCells A X, 81 * (Q.card : ℝ) ^ 2 := Finset.sum_le_sum hone
    _ = 81 * ∑ Q ∈ smallCells A X, (Q.card : ℝ) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 81 * (∑ Q ∈ smallCells A X, (Q.card : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => Nat.cast_nonneg _) (by norm_num)
    _ ≤ 81 * (5 * smallW A X) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hk 2) (by norm_num)
    _ = 2025 * (smallW A X : ℝ) ^ 2 := by ring

end Ring

end E99Hoop.Close
