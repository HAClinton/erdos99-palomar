module

public import E99Hoop.Close.RingCount
public import E99Hoop.Close.RingFree
public import E99Hoop.SecOne.Slack
public import Erdos99Lean.CapsCount

@[expose] public section

/-!
# E99Hoop, Proposition 1.25: outside the large cell there are O(R) core points (Lean push HCLOSE)

In the setting `Ring n A X o R δ`, `p = card X`, `q = card (edgesT A)`, `ξ = 2πR - p`.

* `four_pi_mul_area_le`: the isoperimetric inequality for a convex polygon, `4π · area ≤ perimeter²` (from our Bonnesen inequality).
* `Ring.card_in_le`: `(√3/2) · #(A ∩ conv X) ≤ p²/(4π) + p/√3 + π/3`.
* `Ring.card_eq`: `n = #(A ∩ conv X) + #(core outside) + #(free points outside)`, as an inequality.
* `Ring.card_edges_sub_le`: `q - p ≤ 2πδ`; so the third clause of (1.18) isn't needed.
* `Ring.xi_le` ((1.30), counted by points): `R ξ / 2 ≤ 17 R + card 𝓡 + 2025 w_sm²`.
* **`Ring.bounds` (Proposition 1.25), with explicit constants:** if `R ≥ 10⁶`, `10⁸ δ ≤ R`, then `w_sm ≤ 74000`,
  `-4 ≤ q - p ≤ 74000`, `2πR - p ≤ 74000`, `card 𝓡 ≤ 36000 R`, `card (core A) ≤ 36020 R`, `t ≤ w_sm`, and every added side of F has length at most `5 w_sm`.
* `Ring.smallW_eq` (1.33): `w_sm = q - p + 4 - 2 (d₁ + d₂)`.
* `exists_ring`: the same from `LargeCell` for large `n`: `A` is a bare hoop, or the setting holds with these bounds.

Credit: the theorem and the idea of its proof (strips in the outer layer, the isoperimetric defect) are in the outside draft
`data/erdos-99/hoopreview/outside/erdos99.tex`, Theorem `thm:linear` (Anonymous, CC BY 4.0). The explicit constants, the count by points and the count of
crossings by heights are ours.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc IsLexMinimalOptimum core diamPoints IsEdgeT edgesT planeArea cornerPerimeter)

namespace E99Hoop.Close

open E99Hoop.SecOne

/-- **The isoperimetric inequality for a convex polygon.** -/
theorem four_pi_mul_area_le {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) :
    4 * Real.pi * planeArea (convexHull ℝ (X : Set ℝ²)) ≤ cornerPerimeter X ^ 2 := by
  have hne : X.Nonempty := Finset.card_pos.1 (by omega)
  have hint := interior_nonempty hX h3
  have h1 := Erdos99Lean.four_pi_mul_le_sq_of_bonnesenR (bonnesenRHull_holds X hne)
  have h2 := Erdos99Lean.convexPerimeter_hull_eq hint
  rw [Erdos99Lean.polyPerimeter_eq_cornerPerimeter hint] at h2
  have e1 : Erdos99.toC ⁻¹' convexHull ℝ (Erdos99.cVerts X : Set ℂ) = convexHull ℝ (X : Set ℝ²) := by
    ext x
    rw [Set.mem_preimage]
    exact Erdos99Lean.toC_mem_convexHull_iff X x
  have e2 : Erdos99Lean.cornersR (Erdos99Lean.hullCorners (Erdos99.cVerts X)) = X := by
    ext x
    rw [Erdos99Lean.mem_cornersR_hullCorners]
    unfold Erdos99Lean.hullCorners
    rw [Finset.mem_filter, Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]
    refine ⟨fun hx => hx.1, fun hx => ⟨hx, inConvexPosition_iff.1 hX _ ?_⟩⟩
    rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]
    exact hx
  rw [e1, e2] at h2
  rwa [h2] at h1

/-- The arithmetic of (1.30): the isoperimetric defect is at least `R ξ / 2`. -/
theorem iso_defect {R p ξ : ℝ} (hξ : ξ = 2 * Real.pi * R - p) (h0 : 0 ≤ ξ) (hp : 0 ≤ p) :
    p ^ 2 / (4 * Real.pi) ≤ Real.pi * R ^ 2 - R * ξ / 2 := by
  have hpi := Real.pi_pos
  have hp' : p = 2 * Real.pi * R - ξ := by linarith
  rw [div_le_iff₀ (by positivity)]
  have h1 : 0 ≤ ξ * p := mul_nonneg h0 hp
  rw [hp'] at h1 ⊢
  nlinarith

namespace Ring

variable {n : ℕ} {A X : Finset ℝ²} {o : ℝ²} {R δ : ℝ} (h : Ring n A X o R δ)
include h

theorem cornerPerimeter_eq : cornerPerimeter X = X.card := by
  unfold Erdos99Lean.cornerPerimeter
  rw [Finset.sum_congr rfl (fun a ha => ?_), Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← dist_eq_norm, dist_comm]
  exact h.unit (isSide_polySucc h.cell.2.1 h.cell.three_le ha)

/-- The points of `A` in the closed large cell. -/
theorem card_in_le : ((A.filter (fun x => x ∈ convexHull ℝ (X : Set ℝ²))).card : ℝ) * (√3 / 2) ≤
    (X.card : ℝ) ^ 2 / (4 * Real.pi) + (√3)⁻¹ * X.card + Real.pi / 3 := by
  have h1 := Erdos99Lean.card_mul_le_cap (lex_sep h.lex) (Finset.filter_subset (fun x => x ∈ convexHull ℝ (X : Set ℝ²)) A) h.cell.2.1 h.cell.three_le
    (fun y hy => (Finset.mem_filter.1 hy).2)
  have h2 := four_pi_mul_area_le h.cell.2.1 h.cell.three_le
  rw [h.cornerPerimeter_eq] at h1 h2
  have h3 : planeArea (convexHull ℝ (X : Set ℝ²)) ≤ (X.card : ℝ) ^ 2 / (4 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith

theorem card_split : n ≤ (A.filter (fun x => x ∈ convexHull ℝ (X : Set ℝ²))).card + (core A).card + (freeOut A X).card := by
  have hsub : A ⊆ A.filter (fun x => x ∈ convexHull ℝ (X : Set ℝ²)) ∪ core A ∪ freeOut A X := by
    intro x hx
    by_cases h1 : x ∈ convexHull ℝ (X : Set ℝ²)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, h1⟩))
    · by_cases h2 : x ∈ core A
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h2, h1⟩)
  have h1 := Finset.card_le_card hsub
  rw [h.lex.1.1.1] at h1
  exact h1.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))

/-- The number of sides of `F` and of the cell is at most `2πR`. -/
theorem card_edges_le : ((edgesT A).card : ℝ) ≤ 2 * Real.pi * R := by
  have h1 := sum_sides_le h.lex h.three_le
  rw [h.round.diam] at h1
  have h2 : ((edgesT A).card : ℝ) ≤ ∑ p ∈ ccwSides (diamPoints A), dist p.1 p.2 := by
    rw [← ccwSides_diamPoints, Finset.card_eq_sum_ones]
    push_cast
    refine Finset.sum_le_sum fun p hp => ?_
    have hs := mem_ccwSides.1 hp
    exact lex_sep h.lex _ (Erdos99Lean.diamPoints_subset A hs.1) _ (Erdos99Lean.diamPoints_subset A hs.2.1) hs.2.2.1
  linarith

theorem card_cell_le : (X.card : ℝ) ≤ 2 * Real.pi * R := by
  have h1 := Erdos99Lean.cornerPerimeter_le_pi_mul_diam h.cell.2.1 h.cell.three_le
  rw [h.cornerPerimeter_eq] at h1
  have h2 : Metric.diam (X : Set ℝ²) ≤ Metric.diam (A : Set ℝ²) :=
    Metric.diam_mono (Finset.coe_subset.2 (h.cell.1.trans (Erdos99Lean.core_subset A))) A.finite_toSet.isBounded
  rw [h.round.diam] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
  linarith

/-- **The count of corners in (1.18) follows from the disk:** `q - p ≤ 2πδ`, by the isoperimetric inequality for the cell and `q ≤ 2πR`. -/
theorem card_edges_sub_le : ((edgesT A).card : ℝ) - X.card ≤ 2 * Real.pi * δ := by
  have hR := h.round.big
  have hsm := h.round.small
  have hδ := h.round.nonneg
  have hpi := Real.pi_pos
  have hr : 0 ≤ R - δ := by linarith
  have h1 := four_pi_mul_area_le h.cell.2.1 h.cell.three_le
  rw [h.cornerPerimeter_eq] at h1
  have hfin : MeasureTheory.volume (convexHull ℝ (X : Set ℝ²)) ≠ ⊤ := ((X.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).measure_lt_top).ne
  have h2 : Real.pi * (R - δ) ^ 2 ≤ planeArea (convexHull ℝ (X : Set ℝ²)) := by
    have h3 := ENNReal.toReal_mono hfin (MeasureTheory.measure_mono (μ := MeasureTheory.volume) h.round.inner)
    rw [EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr] at h3
    rw [ENNReal.toReal_ofReal hpi.le, mul_comm] at h3
    exact h3
  have h3 : (2 * Real.pi * (R - δ)) ^ 2 ≤ (X.card : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * Real.pi by positivity)
    calc (2 * Real.pi * (R - δ)) ^ 2 = 4 * Real.pi * (Real.pi * (R - δ) ^ 2) := by ring
      _ ≤ _ := this.trans h1
  have h4 := (pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg _) two_ne_zero).1 h3
  have h5 := h.card_edges_le
  linarith

/-- **(1.30), counted by points.** -/
theorem xi_le : R * (2 * Real.pi * R - X.card) / 2 ≤ 17 * R + (Erdos99.rhombi (core A)).card + 2025 * (smallW A X : ℝ) ^ 2 := by
  have hR := h.round.big
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have h1 := pi_diam_sq_le h.lex.1.1
  rw [h.round.diam] at h1
  have h2 := h.card_in_le
  have h3 := h.card_split
  have h4 := SecOne.card_core_le h.lex h.three_le
  have h3' : (n : ℝ) ≤ ((A.filter (fun x => x ∈ convexHull ℝ (X : Set ℝ²))).card : ℝ) + ((core A).card : ℝ) + ((freeOut A X).card : ℝ) := by
    exact_mod_cast h3
  have h4' : ((core A).card : ℝ) ≤ ((Erdos99.rhombi (core A)).card : ℝ) + 2 * ((edgesT A).card : ℝ) + 1 := by exact_mod_cast h4
  have h5 := h.card_free_le
  have h6 := h.card_edges_le
  have h7 := h.card_cell_le
  have h8 := iso_defect (R := R) (p := X.card) rfl (by linarith) (Nat.cast_nonneg _)
  have hs1 : √3 / 2 ≤ 1 := by
    have : √3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hs2 : (√3)⁻¹ ≤ 3 / 5 := by
    have : (5 : ℝ) / 3 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    calc (√3)⁻¹ ≤ (5 / 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
      _ = 3 / 5 := by norm_num
  set a : ℝ := ((A.filter (fun x => x ∈ convexHull ℝ (X : Set ℝ²))).card : ℝ)
  set f : ℝ := ((freeOut A X).card : ℝ)
  set v : ℝ := ((core A).card : ℝ)
  set r : ℝ := ((Erdos99.rhombi (core A)).card : ℝ)
  set q : ℝ := ((edgesT A).card : ℝ)
  set p : ℝ := (X.card : ℝ)

  have hv0 : 0 ≤ v := Nat.cast_nonneg _
  have hf0 : 0 ≤ f := Nat.cast_nonneg _
  have hp0 : 0 ≤ p := Nat.cast_nonneg _
  have e1 : (n : ℝ) * (√3 / 2) ≤ a * (√3 / 2) + v + f := by
    have h9 := mul_le_mul_of_nonneg_right h3' (show 0 ≤ √3 / 2 by positivity)
    have h10 := mul_le_mul_of_nonneg_left hs1 (add_nonneg hv0 hf0)
    linarith
  have e2 : (√3)⁻¹ * p ≤ 3 / 5 * p := mul_le_mul_of_nonneg_right hs2 hp0
  have e3 : 2 * Real.pi * R ≤ 63 / 10 * R := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have e4 : Real.pi * (2 * R) ^ 2 / 4 = Real.pi * R ^ 2 := by ring
  rw [e4] at h1
  linarith

/-- (1.33): `w_sm = q - p + 4 - 2 (d₁ + d₂)`. -/
theorem smallW_eq : smallW A X = (edgesT A).card - X.card + 4 - 2 * (slack₁ A + slack₂ A) := by
  have h1 := h.smallW_add
  rw [sum_wt_exc h.lex, sum_wt_eq h.lex h.three_le] at h1
  linarith

/-- There are at most `w_sm` added sides. -/
theorem numAdded_le : (numAdded A : ℤ) ≤ smallW A X := by
  refine le_trans ?_ h.card_smallCells_le
  have hone : ∀ Q ∈ smallCells A X, (addedSides Q).card ≤ 1 := fun Q hQ => IsCell.card_added_le_one h.lex (isCell_of_small hQ)
  have hsub : (edgesT A).filter (fun p => dist p.1 p.2 ≠ 1) ⊆ (smallCells A X).biUnion addedSides := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    obtain ⟨Q, hQ, hs⟩ := h.exists_small_of_added (Erdos99Lean.mem_edgesT.1 h1) h2
    exact Finset.mem_biUnion.2 ⟨Q, hQ, mem_addedSides.2 ⟨hs, h2⟩⟩
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ 1 hone)
  rw [mul_one] at h1
  exact_mod_cast h1

/-- Every side of `F` has length at most `max 1 (5 w_sm)`. -/
theorem side_le {a b : ℝ²} (hs : IsEdgeT A a b) : dist a b ≤ 1 ∨ dist a b ≤ 5 * smallW A X := by
  by_cases hd : dist a b = 1
  · exact Or.inl hd.le
  · right
    obtain ⟨Q, hQ, hsQ⟩ := h.exists_small_of_added hs hd
    have h1 := side_le_card h.lex (isCell_of_small hQ) hsQ
    have h2 : (Q.card : ℤ) ≤ ∑ Q ∈ smallCells A X, (Q.card : ℤ) :=
      Finset.single_le_sum (f := fun Q : Finset ℝ² => (Q.card : ℤ)) (fun _ _ => Int.natCast_nonneg _) hQ
    have h3 := h.sum_card_small_le
    push_cast at h3
    have h4 : (Q.card : ℝ) ≤ 5 * smallW A X := by exact_mod_cast h2.trans h3
    linarith

/-- **Proposition 1.25**, with explicit constants. -/
theorem bounds (hR : 10 ^ 6 ≤ R) (hδ : 10 ^ 8 * δ ≤ R) :
    (smallW A X : ℝ) ≤ 74000 ∧ -4 ≤ ((edgesT A).card : ℝ) - X.card ∧ ((edgesT A).card : ℝ) - X.card ≤ 74000 ∧
      2 * Real.pi * R - X.card ≤ 74000 ∧ ((Erdos99.rhombi (core A)).card : ℝ) ≤ 36000 * R ∧ ((core A).card : ℝ) ≤ 36020 * R := by
  have hR0 : 0 < R := by linarith
  have hδ0 := h.round.nonneg
  have hpi2 := Real.pi_lt_d2
  have hpq : ((edgesT A).card : ℝ) - X.card ≤ R / 10 ^ 7 := by
    have h1 := h.card_edges_sub_le
    have h2 : 2 * Real.pi * δ ≤ 63 / 10 * δ := mul_le_mul_of_nonneg_right (by linarith) hδ0
    linarith
  have hwq : (smallW A X : ℝ) ≤ (edgesT A).card - X.card + 4 := by exact_mod_cast h.smallW_le
  have hw0 : (0 : ℝ) ≤ smallW A X := by exact_mod_cast h.smallW_nonneg
  have hN : ((innerStrips A X).card : ℝ) ≤ 5 * smallW A X := by exact_mod_cast h.card_innerStrips_le
  have hN0 : (0 : ℝ) ≤ (innerStrips A X).card := Nat.cast_nonneg _
  have hq := h.card_edges_le
  have hxi := h.xi_le
  have hc' : ((core A).card : ℝ) ≤ ((Erdos99.rhombi (core A)).card : ℝ) + 2 * ((edgesT A).card : ℝ) + 1 := by
    exact_mod_cast SecOne.card_core_le h.lex h.three_le
  have hsq : √(δ * R) ≤ R / 10 ^ 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    have := mul_le_mul_of_nonneg_right hδ hR0.le
    nlinarith
  have hτ : tanB R δ ≤ 21 / 10 ^ 5 * R + 1 / 2 := by
    unfold tanB
    linarith
  have hrh := h.card_rhombi_le (η := 1 / 400) (by norm_num) (by norm_num) (by linarith)
  rw [h.round.diam] at hrh
  set w : ℝ := (smallW A X : ℝ)
  set N : ℝ := ((innerStrips A X).card : ℝ)
  set q : ℝ := ((edgesT A).card : ℝ)
  set p : ℝ := (X.card : ℝ)
  set r : ℝ := ((Erdos99.rhombi (core A)).card : ℝ)
  set ξ := 2 * Real.pi * R - p with hξ
  have hB : 40 / 17 * (1 / 400 * R + δ + 5 / 2 * (tanB R δ + 2) + 1 / 4) + 2 ≤ 8 / 1000 * R := by linarith
  have hNB : N * (40 / 17 * (1 / 400 * R + δ + 5 / 2 * (tanB R δ + 2) + 1 / 4) + 2) ≤ 5 * w * (8 / 1000 * R) :=
    (mul_le_mul_of_nonneg_left hB hN0).trans (mul_le_mul_of_nonneg_right hN (by positivity))
  have hNN : N ^ 2 ≤ 25 * w ^ 2 := by
    have := pow_le_pow_left₀ hN0 hN 2
    linarith
  have hww : w ^ 2 ≤ w * (R / 10 ^ 7 + 4) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith) hw0
  have hwR : w * (R / 10 ^ 7 + 4) ≤ w * (5 / 10 ^ 6 * R) := mul_le_mul_of_nonneg_left (by linarith) hw0
  have hr : r ≤ 32000 * R + 41 / 1000 * (w * R) := by linarith
  have hx1 : R * ξ / 2 ≤ 32017 * R + 6 / 100 * (w * R) := by linarith
  have hwξ : w ≤ ξ + 4 := by linarith
  have hx2 : R * (ξ / 2) ≤ R * (32017 + 6 / 100 * w) := by linarith
  have hx3 := le_of_mul_le_mul_left hx2 hR0
  have hw : w ≤ 74000 - 1000 := by linarith
  have hξ' : ξ ≤ 74000 := by linarith
  have hr' : r ≤ 36000 * R := by
    have := mul_le_mul_of_nonneg_right hw hR0.le
    linarith

  have hq' : q ≤ 63 / 10 * R := hq.trans (mul_le_mul_of_nonneg_right (by linarith) hR0.le)
  exact ⟨by linarith, by linarith, by linarith, hξ', hr', by linarith⟩

end Ring

/-- **Proposition 1.25** in the form that push HCORNER uses (`Corner.RingBound`). -/
theorem ring_bound : ∃ κ₀ > (0 : ℝ), ∃ K₀ : ℕ, ∃ R₀ : ℝ, ∀ (n : ℕ) (A X : Finset ℝ²) (o : ℝ²) (R δ : ℝ), Ring n A X o R δ → R₀ ≤ R → δ ≤ κ₀ * R →
    smallW A X ≤ K₀ ∧ ((edgesT A).card : ℤ) - X.card ≤ K₀ := by
  refine ⟨1 / 10 ^ 8, by norm_num, 74000, 10 ^ 6, fun n A X o R δ h hR hδ => ?_⟩
  obtain ⟨b1, -, b3, -⟩ := h.bounds hR (by linarith)
  exact ⟨by exact_mod_cast b1, by exact_mod_cast b3⟩

/-- **Sections 1.7 and 1.8.1 from the large cell:** for large `n`, `A` is a bare hoop, or the cell `P` and `F` have no common corner and the bounds of
Proposition 1.25 hold. The numbers `R = diam A / 2` and `δ = κ R` with any `κ ≤ 10⁻⁸`. -/
theorem exists_ring (M : ℝ) : ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset ℝ², IsLexMinimalOptimum n A → ∀ κ > 0, κ ≤ 1 / 10 ^ 8 → ∀ (o : ℝ²) (P : Finset ℂ),
    LargeCell κ A o P → Erdos99Lean.IsBareHoop A ∨ ∃ X, P = Erdos99.cVerts X ∧ M ≤ Metric.diam (A : Set ℝ²) ∧
      Ring n A X o (Metric.diam (A : Set ℝ²) / 2) (κ * (Metric.diam (A : Set ℝ²) / 2)) ∧ (smallW A X : ℝ) ≤ 74000 ∧
      -4 ≤ ((edgesT A).card : ℝ) - X.card ∧ ((edgesT A).card : ℝ) - X.card ≤ 74000 ∧
      Real.pi * Metric.diam (A : Set ℝ²) - X.card ≤ 74000 ∧
      ((Erdos99.rhombi (core A)).card : ℝ) ≤ 18000 * Metric.diam (A : Set ℝ²) ∧ ((core A).card : ℝ) ≤ 18010 * Metric.diam (A : Set ℝ²) := by
  obtain ⟨N, hN⟩ := exists_diam_ge (max M (2 * 10 ^ 6))
  refine ⟨N, fun n hn A hA κ hκ0 hκ o P hP => ?_⟩
  have hD := hN n hn A hA.1.1
  have hD1 := (le_max_left _ _).trans hD
  have hD2 := (le_max_right _ _).trans hD
  have hP' : LargeCell (1 / 10000) A o P := hP.mono (hκ.trans (by norm_num))
  by_cases hz : ∃ z ∈ diamPoints A, Erdos99.toC z ∈ P
  · exact Or.inl (isBareHoop_of_common hA (by linarith) hP' hz)
  right
  obtain ⟨X, hX, rfl, -⟩ := exists_cell_of_largeCell hA (by linarith) hP'
  set D := Metric.diam (A : Set ℝ²) with hDdef
  have hκD : 10 ^ 8 * (κ * (D / 2)) ≤ D / 2 := by
    have := mul_le_mul_of_nonneg_right hκ (show 0 ≤ D / 2 by linarith)
    linarith
  have hκD0 : 0 ≤ κ * (D / 2) := by
    have : 0 ≤ D := by linarith
    positivity
  have hring : Ring n A X o (D / 2) (κ * (D / 2)) := by
    refine ⟨hA, hX, ⟨hκD0, by linarith, by linarith, by ring, ?_, ?_⟩, ?_⟩
    · intro x hx
      rw [← Erdos99Lean.toC_mem_convexHull_iff]
      apply hP.2.2.1
      rw [Metric.mem_closedBall, LinearIsometryEquiv.dist_map]
      have h1 := Metric.mem_closedBall.1 hx
      linarith
    · intro x hx
      have h1 := Metric.mem_closedBall.1 (hP.2.2.2.1 (Finset.mem_coe.2 hx))
      linarith
    · intro z hzX hzF
      exact hz ⟨z, hzF, by rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]; exact hzX⟩
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hring.bounds (by linarith) (by linarith)
  exact ⟨X, rfl, hD1, hring, b1, b2, b3, by linarith, by linarith, by linarith⟩

end E99Hoop.Close
