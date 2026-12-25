module

public import E99Hoop.SecOne.HullRound
public import E99Hoop.SecOne.Cells

@[expose] public section

/-!
# E99Hoop, Lemma 1.26, part 1: core points near a common corner (Lean push HCLOSE)

`X` is a cell of the lex-minimal optimum `A` (`IsCell A X`), `F` has the corners `diamPoints A`.

* `exists_near_hull`: plane geometry. If a convex set contains the disk of radius `R - δ` about `o` and a point `z` with
  `dist z o ≤ R + δ`, then every point `y` with `dist y z ≤ 2` that is hardly higher than `z` (seen from `o`) is within `1/3` of the set.
  This replaces the text's (1.18) for the boundary of `P`: only the disk and the one point `z` are used.
* `IsCell.mem_of_near_hull`: a core point within `1/3` of the polygon of a cell is a corner of it. This is the text's (1.31), with `1/3` for
  `√3/2`, and with the case of an added side written out.
* `inner_partner_le`: a point of `A` is hardly higher than a point `z` that has a partner at the distance `diam A`.
* `IsCell.mem_of_near_corner`: if `z` is a corner of the cell and of `F`, then every core point within 2 of `z` is a corner of the cell.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc det2_pos_of_isSide IsLexMinimalOptimum core diamPoints IsEdgeT
  primeEdges primeFaces)

namespace E99Hoop.Close

open E99Hoop.SecOne

/-- A point near `z`, hardly higher than `z` seen from `o`, is close to every convex set that contains `z` and the disk. -/
theorem exists_near_hull {K : Set ℝ²} (hK : Convex ℝ K) {o z y : ℝ²} {R δ : ℝ} (hsm : 10000 * δ ≤ R) (hR : 40 ≤ R)
    (hin : Metric.closedBall o (R - δ) ⊆ K) (hz : z ∈ K) (hz1 : R - δ ≤ dist z o) (hz2 : dist z o ≤ R + δ)
    (hyz : dist y z ≤ 2) (hlow : inner ℝ (y - z) (z - o) ≤ dist z o / 12) : ∃ q ∈ K, dist y q ≤ 1 / 3 := by
  set r := dist z o with hr
  have hr0 : 0 < r := by linarith
  have hrn : ‖z - o‖ = r := by rw [hr, dist_eq_norm]
  set u : ℝ² := r⁻¹ • (z - o) with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, hrn, norm_inv, Real.norm_eq_abs, abs_of_pos hr0, inv_mul_cancel₀ hr0.ne']
  set q : ℝ² := y - (1 / 3 : ℝ) • u with hq
  have hyq : dist y q = 1 / 3 := by
    rw [dist_eq_norm, hq, sub_sub_cancel, norm_smul, hu1]
    norm_num
  have hqz : ‖q - z‖ ≤ 7 / 3 := by
    have h1 : q - z = (y - z) - (1 / 3 : ℝ) • u := by rw [hq]; abel
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, hu1, ← dist_eq_norm]
    norm_num
    linarith
  have hinq : inner ℝ (q - z) (z - o) ≤ -(r / 4) := by
    have h1 : q - z = (y - z) - (1 / 3 : ℝ) • u := by rw [hq]; abel
    have h2 : inner ℝ u (z - o) = r := by
      rw [hu, real_inner_smul_left, real_inner_self_eq_norm_sq, hrn]
      field_simp
    rw [h1, inner_sub_left, real_inner_smul_left, h2]
    linarith
  set L := R / 20 with hL
  have hL1 : 1 ≤ L := by rw [hL]; linarith
  set c : ℝ² := z + L • (q - z) with hc
  have hcK : c ∈ K := by
    apply hin
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : c - o = (z - o) + L • (q - z) := by rw [hc]; abel
    have h2 : ‖c - o‖ ^ 2 ≤ (R - δ) ^ 2 := by
      rw [h1, norm_add_sq_real, inner_smul_right, real_inner_comm, norm_smul, hrn, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have h3 : ‖q - z‖ ^ 2 ≤ (7 / 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hqz 2
      have h4 : L * inner ℝ (q - z) (z - o) ≤ L * (-(r / 4)) := mul_le_mul_of_nonneg_left hinq (by linarith)
      have h5 : (L * ‖q - z‖) ^ 2 ≤ L ^ 2 * (7 / 3) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      have h6 : r ^ 2 ≤ (R + δ) ^ 2 := pow_le_pow_left₀ hr0.le hz2 2
      have h7 : R * (R - δ) ≤ R * r := mul_le_mul_of_nonneg_left hz1 (by linarith)
      have h8 : R * (10000 * δ) ≤ R * R := mul_le_mul_of_nonneg_left hsm (by linarith)
      rw [hL] at h4 h5 ⊢
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 h2
  refine ⟨q, ?_, hyq.le⟩
  have h1 : q = (1 - L⁻¹) • z + L⁻¹ • c := by
    rw [hc, smul_add, smul_smul, inv_mul_cancel₀ (by linarith)]
    module
  rw [h1]
  exact hK hz hcK (sub_nonneg.2 (inv_le_one_of_one_le₀ hL1)) (by positivity) (by ring)

/-- A convex polygon has a corner beside the two ends of a side. -/
theorem exists_third {X : Finset ℝ²} (h3 : 3 ≤ X.card) (a b : ℝ²) : ∃ c ∈ X, c ≠ a ∧ c ≠ b := by
  by_contra hno
  push Not at hno
  have hsub : X ⊆ {a, b} := by
    intro c hc
    by_cases h : c = a
    · rw [h]
      exact Finset.mem_insert_self _ _
    · rw [hno c hc h]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have h1 := Finset.card_le_card hsub
  have h2 : ({a, b} : Finset ℝ²).card ≤ 2 := Finset.card_le_two
  omega

/-- The outer side of a side: if `w` is orthogonal to the side `a → b`, points to its left or is 0, and has no positive
product with the way from the side to a third corner, then `w = 0`. -/
theorem eq_zero_of_normal {d w p : ℝ²} (hd : d ≠ 0) (h1 : inner ℝ w d = 0) (h2 : 0 ≤ cross d w) (h3 : 0 < cross d p)
    (h4 : inner ℝ w p ≤ 0) : w = 0 := by
  have hd2 : 0 < d 0 ^ 2 + d 1 ^ 2 := by rw [← norm_sq_eq]; exact pow_pos (norm_pos_iff.2 hd) 2
  rw [inner_eq] at h1 h4
  unfold cross at h2 h3
  have h5 : (d 0 ^ 2 + d 1 ^ 2) * (w 0 * p 0 + w 1 * p 1) = (d 0 * w 1 - d 1 * w 0) * (d 0 * p 1 - d 1 * p 0) := by
    linear_combination (d 0 * p 0 + d 1 * p 1) * h1
  have h6 : (d 0 * w 1 - d 1 * w 0) * (d 0 * p 1 - d 1 * p 0) ≤ 0 := by
    rw [← h5]
    exact mul_nonpos_of_nonneg_of_nonpos hd2.le h4
  have h7 : d 0 * w 1 - d 1 * w 0 = 0 := by
    rcases h2.lt_or_eq with h | h
    · exact absurd (mul_pos h h3) (not_lt.2 h6)
    · exact h.symm
  apply ext2
  · have : (d 0 ^ 2 + d 1 ^ 2) * w 0 = 0 := by linear_combination d 0 * h1 - d 1 * h7
    exact (mul_eq_zero.1 this).resolve_left hd2.ne'
  · have : (d 0 ^ 2 + d 1 ^ 2) * w 1 = 0 := by linear_combination d 1 * h1 + d 0 * h7
    exact (mul_eq_zero.1 this).resolve_left hd2.ne'

section Lex

variable {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
include h

/-- A core point in the closed polygon of a cell is a corner of the cell. -/
theorem mem_of_mem_hull {X : Finset ℝ²} (hX : IsCell A X) {y : ℝ²} (hy : y ∈ core A)
    (hyX : y ∈ convexHull ℝ (X : Set ℝ²)) : y ∈ X := by
  have hyV : Erdos99.toC y ∈ Erdos99.cVerts (core A) := by
    rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]
    exact hy
  by_cases hi : y ∈ interior (convexHull ℝ (X : Set ℝ²))
  · exfalso
    have h1 : Erdos99.toC y ∈ Erdos99.cInterior X := by
      have h2 : (Erdos99.toC.toHomeomorph : ℝ² → ℂ) '' interior (convexHull ℝ (X : Set ℝ²)) =
          interior ((Erdos99.toC.toHomeomorph : ℝ² → ℂ) '' convexHull ℝ (X : Set ℝ²)) := Homeomorph.image_interior _ _
      have h3 : (Erdos99.toC.toHomeomorph : ℝ² → ℂ) '' convexHull ℝ (X : Set ℝ²) = convexHull ℝ (Erdos99.toC '' (X : Set ℝ²)) :=
        LinearMap.image_convexHull Erdos99.toC.toLinearEquiv.toLinearMap _
      unfold Erdos99.cInterior
      rw [← h3, ← h2]
      exact ⟨y, hi, rfl⟩
    exact Erdos99Lean.face_subset_compl' hX.2.2 h1 (Or.inl (Finset.mem_coe.2 hyV))
  · obtain ⟨a, ha, hya⟩ := Erdos99Lean.frontier_subset_sides hX.2.1 hX.three_le ⟨subset_closure hyX, hi⟩
    have hs := isSide_polySucc hX.2.1 hX.three_le ha
    have he := IsCell.side_edge h hX hs
    have hseg : Erdos99.toC y ∈ EstablishedExternalResults.edgeSeg s(Erdos99.toC a, Erdos99.toC (polySucc X a)) := by
      rw [EstablishedExternalResults.edgeSeg_mk]
      obtain ⟨s, t, hs', ht', hst, rfl⟩ := hya
      exact ⟨s, t, hs', ht', hst, by rw [map_add, map_smul, map_smul]⟩
    rcases Sym2.mem_iff.1 ((lex_plane h).vertex_mem _ he _ hyV hseg) with h1 | h1
    · rw [Erdos99.toC.injective h1]
      exact ha
    · rw [Erdos99.toC.injective h1]
      exact hs.2.1

/-- **(1.31), with 1/3:** a core point within 1/3 of the closed polygon of a cell is a corner of the cell. -/
theorem mem_of_near_hull {X : Finset ℝ²} (hX : IsCell A X) {y q : ℝ²} (hy : y ∈ core A)
    (hq : q ∈ convexHull ℝ (X : Set ℝ²)) (hyq : dist y q ≤ 1 / 3) : y ∈ X := by
  by_cases hyX : y ∈ convexHull ℝ (X : Set ℝ²)
  · exact mem_of_mem_hull h hX hy hyX
  exfalso
  have h3 := hX.three_le
  obtain ⟨p, hp, hmin, hvar⟩ := Erdos99Lean.exists_nearest (Finset.card_pos.1 (by omega : 0 < X.card)) y
  have hyp : ‖y - p‖ ≤ 1 / 3 := (hmin q hq).trans (by rw [← dist_eq_norm]; exact hyq)
  have hw : y - p ≠ 0 := by
    intro h0
    rw [sub_eq_zero.1 h0] at hyX
    exact hyX hp
  have hfr : p ∈ frontier (convexHull ℝ (X : Set ℝ²)) := by
    refine ⟨subset_closure hp, fun hi => ?_⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hi
    have hn := norm_pos_iff.2 hw
    have h1 : p + (ρ / 2 / ‖y - p‖) • (y - p) ∈ convexHull ℝ (X : Set ℝ²) := by
      apply interior_subset (hball _)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        div_mul_cancel₀ _ hn.ne']
      linarith
    have h2 := hvar _ h1
    rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at h2
    have h4 : 0 < ρ / 2 / ‖y - p‖ * ‖y - p‖ ^ 2 := by positivity
    linarith
  obtain ⟨a, ha, hpa⟩ := Erdos99Lean.frontier_subset_sides hX.2.1 h3 hfr
  have hs := isSide_polySucc hX.2.1 h3 ha
  set b := polySucc X a with hb
  have hyA : ∀ x ∈ X, 1 ≤ dist y x := by
    intro x hx
    apply lex_sepCore h y hy x (hX.1 hx)
    rintro rfl
    exact hyX (subset_convexHull ℝ _ (Finset.mem_coe.2 hx))
  have hya := hyA a ha
  have hyb := hyA b hs.2.1
  have hyp' : dist y p ≤ 1 / 3 := by rw [dist_eq_norm]; exact hyp
  have hda : dist y a ≤ dist y p + dist a p := by rw [dist_comm a p]; exact dist_triangle _ _ _
  have hdb : dist y b ≤ dist y p + dist p b := dist_triangle _ _ _
  rcases (Finset.mem_filter.1 (IsCell.side_mem h hX hs)).2.1 with hunit | hedge
  · have h1 := dist_add_dist_of_mem_segment hpa
    simp only at hunit
    linarith
  · obtain ⟨s, t, hs0, ht0, hst, hpe⟩ := hpa
    have hs1 : 0 < s := by
      rcases hs0.lt_or_eq with h1 | h1
      · exact h1
      · exfalso
        have h2 : p = b := by rw [← hpe, ← h1, show t = 1 by linarith, zero_smul, one_smul, zero_add]
        rw [h2] at hyp'
        linarith
    have ht1 : 0 < t := by
      rcases ht0.lt_or_eq with h1 | h1
      · exact h1
      · exfalso
        have h2 : p = a := by rw [← hpe, ← h1, show s = 1 by linarith, zero_smul, one_smul, add_zero]
        rw [h2] at hyp'
        linarith
    obtain ⟨c, hc, hca, hcb⟩ := exists_third h3 a b
    have hcl : 0 < cross (b - a) (c - a) := det2_pos_of_isSide hX.2.1 hs hc hca hcb
    have hyl : 0 ≤ cross (b - a) (y - a) := ((isHull_iff h).2 hedge).2.2.2 y hy
    have ea : a - p = (-t) • (b - a) := by
      rw [← hpe, show s = 1 - t by linarith]
      module
    have eb : b - p = s • (b - a) := by
      rw [← hpe, show t = 1 - s by linarith]
      module
    have v1 := hvar a (subset_convexHull ℝ _ (Finset.mem_coe.2 ha))
    have v2 := hvar b (subset_convexHull ℝ _ (Finset.mem_coe.2 hs.2.1))
    have v3 := hvar c (subset_convexHull ℝ _ (Finset.mem_coe.2 hc))
    rw [ea, real_inner_smul_right] at v1
    rw [eb, real_inner_smul_right] at v2
    have hperp : inner ℝ (y - p) (b - a) = 0 := by
      apply le_antisymm
      · exact nonpos_of_mul_nonpos_right v2 hs1
      · by_contra hneg
        push Not at hneg
        have := mul_pos_of_neg_of_neg (neg_lt_zero.2 ht1) hneg
        linarith
    have hpl : ∀ x : ℝ², cross (b - a) (x - p) = cross (b - a) (x - a) := by
      intro x
      have h1 : x - p = (x - a) + (-t) • (b - a) := by rw [← ea]; abel
      rw [h1, cross_add_right, cross_smul_right, cross_self, mul_zero, add_zero]
    exact hw (eq_zero_of_normal (sub_ne_zero.2 hs.2.2.1.symm) hperp (by rw [hpl]; exact hyl) (by rw [hpl]; exact hcl) v3)

omit h in
/-- A point `y` of `A` within 2 of a point `z` with a partner is hardly higher than `z`. -/
theorem inner_partner_le {o z z' y : ℝ²} {R δ : ℝ} (hδ : 0 ≤ δ) (hsm : 10000 * δ ≤ R) (hR : 40 ≤ R)
    (hD : Metric.diam (A : Set ℝ²) = 2 * R) (hz' : z' ∈ A) (hzz : dist z z' = Metric.diam (A : Set ℝ²))
    (hy : y ∈ A) (hz1 : R - δ ≤ dist z o) (hz2 : dist z o ≤ R + δ) (hz3 : dist z' o ≤ R + δ) (hyz : dist y z ≤ 2) :
    ‖(z - o) + (z' - o)‖ ≤ 3 / 100 * R ∧ inner ℝ (y - z) (z - o) ≤ dist z o / 12 := by
  have hs : ‖(z - o) + (z' - o)‖ ≤ 3 / 100 * R := by
    have hpar := parallelogram_law_with_norm ℝ (z - o) (z' - o)
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm z z', ← dist_eq_norm z o, ← dist_eq_norm z' o, hzz, hD] at hpar
    have h1 : dist z o * dist z o ≤ (R + δ) * (R + δ) := mul_self_le_mul_self dist_nonneg hz2
    have h2 : dist z' o * dist z' o ≤ (R + δ) * (R + δ) := mul_self_le_mul_self dist_nonneg hz3
    have h8 : R * (10000 * δ) ≤ R * R := mul_le_mul_of_nonneg_left hsm (by linarith)
    have h9 : δ * (10000 * δ) ≤ δ * R := mul_le_mul_of_nonneg_left hsm hδ
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1
    nlinarith
  refine ⟨hs, ?_⟩
  have h1 := inner_partner_nonneg hy hz' hzz
  have h2 : z - z' = (2 : ℝ) • (z - o) - ((z - o) + (z' - o)) := by module
  have h3 : z - y = -(y - z) := by abel
  rw [h2, h3, inner_sub_left, real_inner_smul_left, inner_neg_right, inner_neg_right, real_inner_comm] at h1
  have h4 := abs_le.1 (abs_real_inner_le_norm ((z - o) + (z' - o)) (y - z))
  have h5 : ‖(z - o) + (z' - o)‖ * ‖y - z‖ ≤ 3 / 100 * R * 2 :=
    mul_le_mul hs (by rw [← dist_eq_norm]; exact hyz) (norm_nonneg _) (by linarith)
  linarith [h4.2]

/-- **Near a common corner every core point is a corner of the cell** (first step of Lemma 1.26). -/
theorem mem_of_near_corner {X : Finset ℝ²} (hX : IsCell A X) {o : ℝ²} {R δ : ℝ} (hδ : 0 ≤ δ) (hsm : 10000 * δ ≤ R) (hR : 40 ≤ R)
    (hD : Metric.diam (A : Set ℝ²) = 2 * R) (hin : Metric.closedBall o (R - δ) ⊆ convexHull ℝ (X : Set ℝ²))
    (hout : ∀ x ∈ A, dist x o ≤ R + δ) (hN : NearRound X o R δ) {z y : ℝ²} (hz : z ∈ X) (hzF : z ∈ diamPoints A)
    (hy : y ∈ core A) (hyz : dist y z ≤ 2) : y ∈ X := by
  obtain ⟨hzA, z', hz', hzz⟩ := (Erdos99Lean.mem_diamPoints A z).1 hzF
  have hz1 := hN.le_dist_corner hz
  obtain ⟨-, hlow⟩ := inner_partner_le hδ hsm hR hD hz' hzz (Erdos99Lean.core_subset A hy) hz1 (hout z hzA) (hout z' hz') hyz
  obtain ⟨q, hq, hyq⟩ := exists_near_hull (convex_convexHull ℝ _) hsm hR hin (subset_convexHull ℝ _ (Finset.mem_coe.2 hz)) hz1
    (hout z hzA) hyz hlow
  exact mem_of_near_hull h hX hy hq hyq

end Lex

end E99Hoop.Close
