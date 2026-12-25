module

public import Erdos99Lean.Z4Geom
public import Erdos99Lean.K01Toolkit
public import Erdos99Lean.Pockets

@[expose] public section

/-!
# Erdős 99 in Lean, Lean catch-up push LC10 (part two): `WALLS2:Z4(a)`, the count of the thin rattlers, under one
# named hypothesis

Workspace file `data/erdos-99/lean/Erdos99Lean/Z4Count.lean` (Lean push LC10, 2026-12-16).
Built against formal-conjectures at the pin of `repo/data/catalog.json`.

## Rows proposed (the registry holds the reviewed verdict)

* `WALLS2:Z4(a)` (`data/erdos-99/g3/WALLS2.md`, section Z4, (a) and its proof): for every lex-minimal optimum, the
  rattlers outside `Ω_{ρ*}` (`ρ* = 2√|C|`) number fewer than `150·D·√|C| + 30|C| + 44D + 17√|C| + 3`. Proved here as
  `z4aCount_of_rattlerFaceSeven` under one named hypothesis, `RattlerFaceSeven`: a bounded face of `G` holding a
  rattler has at least 7 sides. That is the last clause of `P:Lemma 7`, which the registry marks AMBIGUOUS, so it stays a
  named hypothesis (rule 14). The proof does not need the prose's `ℓ_O ≥ 7` (the referee's first GAP): the outer face's
  two-sided collar `2w·ℓ_O` is paid for by the `-(7/3)·ℓ_O` the bounded faces leave over.
* `KCOUNT:K0.1` G3(o) ⇒ (H): LC8's composition with `Z4aCount` replaced by `RattlerFaceSeven`.

## Credit

The proof of `WALLS2.md` Z4 (a). Our `TruncCells.lean` (cells), `Collars.lean` (inner collars), `HullFrontier.lean`
(the hull walk), `Tube.lean` (walk tubes), `Z4Geom.lean` (boundary points, the outer face's walk), `FaceExcess.lean`
(`P:Theorem 8(a)` as `totalFaceExcess_le_pi`), `Pockets.lean`, `Bridge.lean` (`BAYS:B3′`: the core graph is connected).
Mathlib: `Collinear.wbtw_or_wbtw_or_wbtw`, `Wbtw.dist_add_dist`, `measure_biUnion_finset_le`.

## Theorems, in plain words

* `dist_lt_of_mem_voronoiCell`: a point of the truncated cell of `p` lies within `√3/3 = 1/√3` of `p`.
* `core_graphConnected`, `core_numComps`: for a lex-minimal optimum the unit graph on the core is connected, so it has
  one component (`BAYS:B3′`).
* `cVerts_diam`: the drawing in `ℂ` has the same diameter.
* `convexHull_cornersR_hullCorners`: the corner polygon of `conv A` has hull `conv A`.
* `exists_segment_of_collinear`: the hull of a nonempty collinear finite set lies in a segment between two of its points.
* `twoWalk_zero`, `twoWalk_one`: the walk `a, b, b, …`.
* **`volume_hullCollar_le`**: for nonempty `A` and `w ≥ 0`, the points within `w` of the frontier of `conv A` have area
  at most `2w·πD + πw²` (`D = diam A`), collinear `A` included.
* `polyOf_spec`: a chosen polygon of a face that has one.
* `mem_rattlerFaces`: the bounded faces that hold a rattler.
* `cornerPerimeter_facePolygon`: the perimeter of a bounded face's polygon is its side count.
* `sum_rattlerFaces_le`: under `ℓ ≥ 7` on a set of bounded faces, their side counts sum to at most `(7/3)·B(C)`.
* `excessB_le_pi`: for a lex-minimal optimum, `B(C) ≤ 4πD - 4 - ℓ_O` (`P:Theorem 8(a)`).
* **`voronoiCell_subset_z4Region`**: the truncated cell of a rattler outside `Ω_{ρ*}` lies in the union of the
  `w`-collar of the frontier of `conv A`, the inner `w`-collars of the bounded rattler faces, and the `w`-neighbourhood
  of the outer face's boundary edges (`w = ρ* + 1/√3`).
* **`volume_z4Region_le`**: under `RattlerFaceSeven`, that union has area at most `(34/3)·πDw + 2πw²`.
* **`z4aAt_of_rattlerFaceSeven`**, **`z4aCount_of_rattlerFaceSeven`**: `RattlerFaceSeven` implies `Z4aCount`
  (`WALLS2:Z4(a)`).
* `isCaseH_of_lexMin_seq_LC10`, `caseH_of_not_G3oLex_LC10`: LC8's `KCOUNT:K0.1` composition with `Z4aCount`
  replaced by `RattlerFaceSeven`.

Dialect: the site checker's (`context/checker-rules.md`); private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/-- **The named hypothesis** (`P:Lemma 7`, last clause, AMBIGUOUS in the registry): in a lex-minimal optimum, a bounded
face of `G` that holds a rattler has at least 7 sides. -/
def RattlerFaceSeven : Prop :=
  ∀ (n : ℕ) (A : Finset ℝ²), IsLexMinimalOptimum n A → ∀ F ∈ coreFaces A, Bornology.IsBounded F →
    ∀ x ∈ rattlers A, Erdos99.toC x ∈ F → 7 ≤ unitSideLen (core A) F

theorem dist_lt_of_mem_voronoiCell {X : Finset ℝ²} {p z : ℝ²} (hz : z ∈ E99.DensityBound.voronoiCell X p) :
    dist z p < Real.sqrt 3 / 3 := by
  have h1 : dist z p ^ 2 < 1 / 3 := hz.1
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  nlinarith [Real.sqrt_nonneg 3, dist_nonneg (x := z) (y := p)]

theorem core_graphConnected {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) :
    EstablishedExternalResults.GraphConnected (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) := by
  refine ⟨(core_nonempty A h.1.1.2.1).image _, ?_⟩
  intro z hz w hw
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw
  refine Relation.ReflTransGen.lift Erdos99.toC (fun a b hab => ?_) _ _ (core_unit_chain h x y hx hy)
  exact (mk_mem_cUnitEdges (core A) a b).2 hab

theorem core_numComps {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) :
    numComps (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) = 1 :=
  numComps_eq_one_of_connected (core_graphConnected h)

theorem cVerts_diam (A : Finset ℝ²) :
    Metric.diam (Erdos99.cVerts A : Set ℂ) = Metric.diam (A : Set ℝ²) := by
  unfold Erdos99.cVerts
  rw [Finset.coe_image]
  exact Erdos99.toC.diam_image _

theorem convexHull_cornersR_hullCorners (A : Finset ℝ²) :
    convexHull ℝ (cornersR (hullCorners (Erdos99.cVerts A)) : Set ℝ²) = convexHull ℝ (A : Set ℝ²) := by
  ext q
  rw [← toC_mem_convexHull_cornersR (hullCorners (Erdos99.cVerts A)) q, convexHull_hullCorners,
    toC_mem_convexHull_iff A q]

theorem exists_segment_of_collinear {S : Finset ℂ} (hS : S.Nonempty) (hc : Collinear ℝ (S : Set ℂ)) :
    ∃ a ∈ S, ∃ b ∈ S, convexHull ℝ (S : Set ℂ) ⊆ segment ℝ a b := by
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := Finset.exists_max_image (S ×ˢ S) (fun x => dist x.1 x.2) (hS.product hS)
  obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
  refine ⟨a, ha, b, hb, convexHull_min (fun c hc' => ?_) (convex_segment a b)⟩
  have hcS : c ∈ S := Finset.mem_coe.1 hc'
  have hcol : Collinear ℝ ({a, c, b} : Set ℂ) := by
    refine hc.subset ?_
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact Finset.mem_coe.2 ha
    · exact Finset.mem_coe.2 hcS
    · exact Finset.mem_coe.2 hb
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact mem_segment_iff_wbtw.2 h
  · have h1 := h.dist_add_dist
    have h2 : dist c a ≤ dist a b := hmax (c, a) (Finset.mem_product.2 ⟨hcS, ha⟩)
    have h3 : dist c b = 0 := by linarith [dist_comm b a, dist_nonneg (x := c) (y := b)]
    rw [dist_eq_zero.1 h3]
    exact right_mem_segment ℝ a b
  · have h1 := h.dist_add_dist
    have h2 : dist b c ≤ dist a b := hmax (b, c) (Finset.mem_product.2 ⟨hb, hcS⟩)
    have h3 : dist a c = 0 := by linarith [dist_comm b a, dist_nonneg (x := a) (y := c)]
    rw [← dist_eq_zero.1 h3]
    exact left_mem_segment ℝ a b

/-- The walk `a, b, b, …`. -/
noncomputable def twoWalk (a b : ℝ²) : ℕ → ℝ² := fun i => if i = 0 then a else b

theorem twoWalk_zero (a b : ℝ²) : twoWalk a b 0 = a := by simp [twoWalk]

theorem twoWalk_one (a b : ℝ²) : twoWalk a b 1 = b := by simp [twoWalk]

/-- **The two-sided collar of the frontier of `conv A`**, collinear `A` included. -/
theorem volume_hullCollar_le {A : Finset ℝ²} (hA : A.Nonempty) {w : ℝ} (hw : 0 ≤ w) :
    MeasureTheory.volume {p | ∃ q ∈ frontier (convexHull ℝ (A : Set ℝ²)), dist p q ≤ w} ≤
      ENNReal.ofReal (2 * w * (Real.pi * Metric.diam (A : Set ℝ²)) + Real.pi * w ^ 2) := by
  have hD0 : 0 ≤ Metric.diam (A : Set ℝ²) := Metric.diam_nonneg
  have hpi := Real.pi_pos
  by_cases hint : (interior (convexHull ℝ (Erdos99.cVerts A : Set ℂ))).Nonempty
  · have hX := inConvexPosition_cornersR_hullCorners (Erdos99.cVerts A)
    have h3 := three_le_card_cornersR_hullCorners hint
    have hhull := convexHull_cornersR_hullCorners A
    obtain ⟨x₀, hx₀⟩ : (cornersR (hullCorners (Erdos99.cVerts A))).Nonempty := Finset.card_pos.1 (by omega)
    have hsub : {p | ∃ q ∈ frontier (convexHull ℝ (A : Set ℝ²)), dist p q ≤ w} ⊆
        walkTube (hullWalk (cornersR (hullCorners (Erdos99.cVerts A))) x₀)
          (cornersR (hullCorners (Erdos99.cVerts A))).card w := by
      rintro p ⟨q, hq, hpq⟩
      rw [← hhull] at hq
      obtain ⟨a, ha, hqa⟩ := frontier_subset_sides hX h3 hq
      obtain ⟨i, hi, h1, h2⟩ := sides_subset_walk hX h3 hx₀ ha
      exact ⟨i, hi, q, by rw [h1, h2]; exact hqa, hpq⟩
    have h := (MeasureTheory.measure_mono hsub).trans
      (volume_walkTube_le (hullWalk (cornersR (hullCorners (Erdos99.cVerts A))) x₀) hw
        (cornersR (hullCorners (Erdos99.cVerts A))).card)
    rw [walkLength_hullWalk hX h3 hx₀] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hper := cornerPerimeter_le_pi_mul_diam hX h3
    have hdX : Metric.diam (cornersR (hullCorners (Erdos99.cVerts A)) : Set ℝ²) ≤ Metric.diam (A : Set ℝ²) := by
      rw [diam_cornersR, ← cVerts_diam A]
      exact Metric.diam_mono (Finset.coe_subset.2 (hullCorners_subset _)) (Erdos99.cVerts A).finite_toSet.isBounded
    have hle : cornerPerimeter (cornersR (hullCorners (Erdos99.cVerts A))) ≤ Real.pi * Metric.diam (A : Set ℝ²) :=
      hper.trans (mul_le_mul_of_nonneg_left hdX hpi.le)
    have := mul_le_mul_of_nonneg_left hle (by linarith : (0 : ℝ) ≤ 2 * w)
    linarith
  · have hcol : Collinear ℝ (Erdos99.cVerts A : Set ℂ) := by
      by_contra hc
      exact hint (interior_convexHull_nonempty_of_not_collinear hc)
    obtain ⟨a, ha, b, hb, hsub⟩ := exists_segment_of_collinear (hA.image _) hcol
    have hcl : IsClosed (convexHull ℝ (A : Set ℝ²)) := (A.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
    have hsub2 : {p | ∃ q ∈ frontier (convexHull ℝ (A : Set ℝ²)), dist p q ≤ w} ⊆
        walkTube (twoWalk (Erdos99.toC.symm a) (Erdos99.toC.symm b)) 1 w := by
      rintro p ⟨q, hq, hpq⟩
      have hqK : q ∈ convexHull ℝ (A : Set ℝ²) := hcl.frontier_subset hq
      have h1 : Erdos99.toC q ∈ segment ℝ a b := hsub ((toC_mem_convexHull_iff A q).2 hqK)
      have h2 := toC_symm_mem_segment h1
      rw [LinearIsometryEquiv.symm_apply_apply] at h2
      refine ⟨0, Nat.zero_lt_one, q, ?_, hpq⟩
      rw [twoWalk_zero, zero_add, twoWalk_one]
      exact h2
    have h := (MeasureTheory.measure_mono hsub2).trans
      (volume_walkTube_le (twoWalk (Erdos99.toC.symm a) (Erdos99.toC.symm b)) hw 1)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hL : walkLength (twoWalk (Erdos99.toC.symm a) (Erdos99.toC.symm b)) 1 ≤ Metric.diam (A : Set ℝ²) := by
      unfold walkLength
      rw [Finset.sum_range_one, twoWalk_zero, zero_add, twoWalk_one, LinearIsometryEquiv.dist_map, ← cVerts_diam A]
      exact Metric.dist_le_diam_of_mem (Erdos99.cVerts A).finite_toSet.isBounded ha hb
    have hle : walkLength (twoWalk (Erdos99.toC.symm a) (Erdos99.toC.symm b)) 1 ≤
        Real.pi * Metric.diam (A : Set ℝ²) := hL.trans (by nlinarith [Real.pi_gt_three])
    have := mul_le_mul_of_nonneg_left hle (by linarith : (0 : ℝ) ≤ 2 * w)
    linarith

/-- A chosen polygon of the face `F` (the empty set if it has none). -/
noncomputable def polyOf (A : Finset ℝ²) (F : Set ℂ) : Finset ℂ :=
  if h : ∃ P, IsFacePolygon A F P then h.choose else ∅

theorem polyOf_spec {A : Finset ℝ²} {F : Set ℂ} (h : ∃ P, IsFacePolygon A F P) :
    IsFacePolygon A F (polyOf A F) := by
  unfold polyOf
  rw [dif_pos h]
  exact h.choose_spec

theorem cornerPerimeter_facePolygon {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ} (hP : IsFacePolygon A F P)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (hF : F ∈ coreFaces A)
    (hb : Bornology.IsBounded F) :
    cornerPerimeter (cornersR P) = (unitSideLen (core A) F : ℝ) := by
  have hX := hP.inConvexPosition
  have h3 := hP.three_le_card hsep htf hF hb
  have h1 : ∀ a ∈ cornersR P, ‖polySucc (cornersR P) a - a‖ = 1 := by
    intro a ha
    rw [← dist_eq_norm, dist_comm]
    exact hP.isSide_unit a _ (isSide_polySucc hX h3 ha)
  unfold cornerPerimeter
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, card_cornersR]
  have h2 := hP.sideLen_eq hsep hF
  unfold unitSideLen
  rw [h2]

/-- The bounded faces of `G` that hold a rattler. -/
noncomputable def rattlerFaces (A : Finset ℝ²) : Finset (Set ℂ) :=
  (boundedFaces (core A)).filter (fun F => ∃ y ∈ rattlers A, Erdos99.toC y ∈ F)

/-- The region of `WALLS2.md` Z4 (a)'s count: the two-sided `w`-collar of the frontier of `conv A`, the inner
`w`-collars of the bounded rattler faces, and the `w`-neighbourhood of the outer face's boundary edges. -/
noncomputable def z4Region (A : Finset ℝ²) (w : ℝ) : Set ℝ² :=
  ({p | ∃ q ∈ frontier (convexHull ℝ (A : Set ℝ²)), dist p q ≤ w} ∪
    ⋃ F ∈ rattlerFaces A, innerCollar (cornersR (polyOf A F)) w) ∪
  {p | ∃ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) (outerFace (core A)),
    ∃ c ∈ EstablishedExternalResults.edgeSeg e, dist (Erdos99.toC p) c ≤ w}

theorem mem_rattlerFaces {A : Finset ℝ²} {F : Set ℂ} :
    F ∈ rattlerFaces A ↔ F ∈ boundedFaces (core A) ∧ ∃ y ∈ rattlers A, Erdos99.toC y ∈ F :=
  Finset.mem_filter

theorem sum_rattlerFaces_le {A : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) (h7 : ∀ F ∈ rattlerFaces A, 7 ≤ unitSideLen (core A) F) :
    ∑ F ∈ rattlerFaces A, (unitSideLen (core A) F : ℝ) ≤ (7 / 3) * (excessB (core A) : ℝ) := by
  have hS : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep (core_subset A)
  have hnn : ∀ F ∈ boundedFaces (core A), (4 : ℝ) ≤ (unitSideLen (core A) F : ℝ) := by
    intro F hF
    obtain ⟨hFu, hFb⟩ := (mem_boundedFaces (core A) hS F).1 hF
    have hne : F ≠ outerFace (core A) := fun he => (outerFace_spec (core A) hS).2 (he ▸ hFb)
    have := four_le_unitSideLen hsep htf (core_subset A) (outerFace_spec (core A) hS).1 hFu hne
    exact_mod_cast this
  calc ∑ F ∈ rattlerFaces A, (unitSideLen (core A) F : ℝ)
      ≤ ∑ F ∈ rattlerFaces A, (7 / 3) * ((unitSideLen (core A) F : ℝ) - 4) := by
        refine Finset.sum_le_sum fun F hF => ?_
        have h1 : (7 : ℝ) ≤ (unitSideLen (core A) F : ℝ) := by exact_mod_cast h7 F hF
        linarith
    _ = (7 / 3) * ∑ F ∈ rattlerFaces A, ((unitSideLen (core A) F : ℝ) - 4) := by rw [Finset.mul_sum]
    _ ≤ (7 / 3) * ∑ F ∈ boundedFaces (core A), ((unitSideLen (core A) F : ℝ) - 4) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (fun F hF => (mem_rattlerFaces.1 hF).1) fun F hF _ => ?_) (by norm_num)
        linarith [hnn F hF]
    _ = (7 / 3) * (excessB (core A) : ℝ) := by
        rw [excessB]
        push_cast
        try ring

theorem excessB_le_pi {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) :
    (excessB (core A) : ℝ) ≤ 4 * Real.pi * Metric.diam (A : Set ℝ²) - 4 - (ellOut (core A) : ℝ) := by
  have hsep := h.1.1.sep
  have hS : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep (core_subset A)
  have h1 := totalFaceExcess_eq (core A) hS
  have h2 := h.totalFaceExcess_le_pi
  have h3 := congrArg (fun t : ℤ => (t : ℝ)) h1
  push_cast at h3
  linarith

/-- **The cell of a thin rattler lies in the region.** -/
theorem voronoiCell_subset_z4Region {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) {x : ℝ²}
    (hx : x ∈ rattlers A) (hxo : x ∉ omegaStar A) :
    E99.DensityBound.voronoiCell A x ⊆
      z4Region A (2 * Real.sqrt ((core A).card : ℝ) + Real.sqrt 3 / 3) := by
  have hsep := h.1.1.sep
  have htf : TriangleFree A := h.1.triangleFree
  have hS : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep (core_subset A)
  have hPl := Erdos99.cUnitEdges_isPlaneGraph hS
  have hxA : x ∈ A := (Finset.mem_sdiff.1 hx).1
  intro p hp
  rw [z4Region, Set.mem_union, Set.mem_union]
  have hpx : dist p x < Real.sqrt 3 / 3 := dist_lt_of_mem_voronoiCell hp
  have hxo' : ¬ (Metric.ball x (2 * Real.sqrt ((core A).card : ℝ)) ⊆ convexHull ℝ (A : Set ℝ²) ∧
      ∀ y ∈ Metric.ball x (2 * Real.sqrt ((core A).card : ℝ)), y ∉ coreDrawingR A) :=
    fun hh => hxo ((mem_freeCentres A _ x).2 hh)
  -- a point `q` of a segment `[x, z]` with `z` in the disc is within `w` of `p`
  have hclose : ∀ z q : ℝ², z ∈ Metric.ball x (2 * Real.sqrt ((core A).card : ℝ)) → q ∈ segment ℝ x z →
      dist p q < 2 * Real.sqrt ((core A).card : ℝ) + Real.sqrt 3 / 3 := by
    intro z q hz hq
    have h1 := dist_add_dist_of_mem_segment hq
    rw [Metric.mem_ball, dist_comm] at hz
    have h2 := dist_triangle p x q
    linarith [dist_nonneg (x := q) (y := z)]
  by_cases hconv : Metric.ball x (2 * Real.sqrt ((core A).card : ℝ)) ⊆ convexHull ℝ (A : Set ℝ²)
  · have hex : ∃ z ∈ Metric.ball x (2 * Real.sqrt ((core A).card : ℝ)), z ∈ coreDrawingR A := by
      by_contra hno
      push Not at hno
      exact hxo' ⟨hconv, hno⟩
    obtain ⟨z, hz, hzD⟩ := hex
    have hxD : Erdos99.toC x ∈
        (EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)))ᶜ :=
      ball_subset_compl_drawing hsep hx ⟨x, Metric.mem_ball_self (by positivity), rfl⟩
    have hF : connectedComponentIn
        (EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)))ᶜ
        (Erdos99.toC x) ∈ coreFaces A :=
      EstablishedExternalResults.mem_faces_iff.2 ⟨Erdos99.toC x, hxD, rfl⟩
    have hxF := mem_connectedComponentIn hxD
    have hFD := connectedComponentIn_subset
      (EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)))ᶜ
      (Erdos99.toC x)
    have hseg : IsPreconnected (Erdos99.toC '' segment ℝ x z) :=
      (convex_segment x z).isPreconnected.image _ Erdos99.toC.continuous.continuousOn
    obtain ⟨_, ⟨q, hqseg, rfl⟩, hqF⟩ := meets_frontier_of_isPreconnected hseg
      ⟨x, left_mem_segment ℝ x z, rfl⟩ hxF ⟨z, right_mem_segment ℝ x z, rfl⟩ (fun hzF => hFD hzF hzD)
    have hpq := hclose z q hz hqseg
    by_cases hb : Bornology.IsBounded (connectedComponentIn
        (EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)))ᶜ
        (Erdos99.toC x))
    · have hP := polyOf_spec (h.isNormalForm.exists_facePolygon hsep hF hb)
      have hX := hP.inConvexPosition
      have h3 := hP.three_le_card hsep htf hF hb
      obtain ⟨a, b, hab, hqab⟩ := hP.onSide_of_mem_frontier hF hqF
      have hb' := IsSide.succ_unique hX hab (isSide_polySucc hX h3 hab.1)
      have hpF := voronoiCell_subset_face hsep hx hF hxF ⟨p, hp, rfl⟩
      have hFi := hP.2.2.1
      rw [hFi] at hpF
      have hpK := (toC_mem_convexHull_cornersR _ p).1 (interior_subset hpF)
      have hBF : connectedComponentIn
          (EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)))ᶜ
          (Erdos99.toC x) ∈ rattlerFaces A :=
        mem_rattlerFaces.2 ⟨(mem_boundedFaces (core A) hS _).2 ⟨hF, hb⟩, x, hx, hxF⟩
      refine Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨_, hBF, hpK, a, hab.1, q, ?_, hpq.le⟩))
      rw [← hb']
      exact hqab
    · have hFO := eq_outerFace (core A) hS hF hb
      obtain ⟨e, he, hqe⟩ := exists_bdryEdge_of_mem_frontier hPl hF (core_hasEdge A) hqF
      refine Or.inr ⟨e, ?_, Erdos99.toC q, hqe, ?_⟩
      · rw [← hFO]
        exact he
      · rw [Erdos99.dist_toC]
        exact hpq.le
  · obtain ⟨z, hz, hzK⟩ := Set.not_subset.1 hconv
    have hxK : x ∈ convexHull ℝ (A : Set ℝ²) := subset_convexHull ℝ _ (Finset.mem_coe.2 hxA)
    obtain ⟨q, hqseg, hqfr⟩ := meets_frontier_of_isPreconnected (convex_segment x z).isPreconnected
      (left_mem_segment ℝ x z) hxK (right_mem_segment ℝ x z) hzK
    exact Or.inl (Or.inl ⟨q, hqfr, (hclose z q hz hqseg).le⟩)

/-- **The area of the region**, under `RattlerFaceSeven`. -/
theorem volume_z4Region_le (hR7 : RattlerFaceSeven) {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
    {w : ℝ} (hw : 0 ≤ w) :
    MeasureTheory.volume (z4Region A w) ≤
      ENNReal.ofReal ((34 / 3) * Real.pi * Metric.diam (A : Set ℝ²) * w + 2 * Real.pi * w ^ 2) := by
  have hsep := h.1.1.sep
  have htf : TriangleFree A := h.1.triangleFree
  have hS : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep (core_subset A)
  have hPl := Erdos99.cUnitEdges_isPlaneGraph hS
  have hA : A.Nonempty := (core_nonempty A h.1.1.2.1).mono (core_subset A)
  have hpi := Real.pi_pos
  have hD0 : 0 ≤ Metric.diam (A : Set ℝ²) := Metric.diam_nonneg
  -- the three parts
  have hH := volume_hullCollar_le hA hw
  have hU : MeasureTheory.volume (⋃ F ∈ rattlerFaces A, innerCollar (cornersR (polyOf A F)) w) ≤
      ENNReal.ofReal (∑ F ∈ rattlerFaces A, w * (unitSideLen (core A) F : ℝ)) := by
    refine (MeasureTheory.measure_biUnion_finset_le _ _).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun F _ => mul_nonneg hw (Nat.cast_nonneg _))]
    refine Finset.sum_le_sum fun F hF => ?_
    obtain ⟨hFu, hFb⟩ := (mem_boundedFaces (core A) hS F).1 (mem_rattlerFaces.1 hF).1
    have hP := polyOf_spec (h.isNormalForm.exists_facePolygon hsep hFu hFb)
    have hv := volume_innerCollar_le hP.inConvexPosition (hP.three_le_card hsep htf hFu hFb) hw
    rwa [cornerPerimeter_facePolygon hP hsep htf hFu hFb] at hv
  have hO := volume_faceCollar_le hPl (core_numComps h) (cUnitEdges_dist (core A))
    (outerFace_spec (core A) hS).1 hw
  have hOeq : (sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) (outerFace (core A)) : ℝ) =
      (ellOut (core A) : ℝ) := rfl
  rw [hOeq] at hO
  -- the real bound
  have h7 : ∀ F ∈ rattlerFaces A, 7 ≤ unitSideLen (core A) F := by
    intro F hF
    obtain ⟨hFb, y, hy, hyF⟩ := mem_rattlerFaces.1 hF
    obtain ⟨hFu, hFb'⟩ := (mem_boundedFaces (core A) hS F).1 hFb
    exact hR7 n A h F hFu hFb' y hy hyF
  have hsum := sum_rattlerFaces_le hsep htf h7
  have hex := excessB_le_pi h
  have hlO : (0 : ℝ) ≤ (ellOut (core A) : ℝ) := Nat.cast_nonneg _
  have hUsum : ∑ F ∈ rattlerFaces A, w * (unitSideLen (core A) F : ℝ) =
      w * ∑ F ∈ rattlerFaces A, (unitSideLen (core A) F : ℝ) := by rw [Finset.mul_sum]
  have hS0 : 0 ≤ ∑ F ∈ rattlerFaces A, w * (unitSideLen (core A) F : ℝ) :=
    Finset.sum_nonneg fun F _ => mul_nonneg hw (Nat.cast_nonneg _)
  have hH0 : 0 ≤ 2 * w * (Real.pi * Metric.diam (A : Set ℝ²)) + Real.pi * w ^ 2 :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hw) (mul_nonneg hpi.le hD0)) (mul_nonneg hpi.le (sq_nonneg w))
  have hO0 : 0 ≤ 2 * w * (ellOut (core A) : ℝ) + Real.pi * w ^ 2 :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hw) hlO) (mul_nonneg hpi.le (sq_nonneg w))
  have hwsum := mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left hex (by norm_num)))  hw
  have hwl : 0 ≤ w * (ellOut (core A) : ℝ) := mul_nonneg hw hlO
  have hreal : 2 * w * (Real.pi * Metric.diam (A : Set ℝ²)) + Real.pi * w ^ 2 +
      ∑ F ∈ rattlerFaces A, w * (unitSideLen (core A) F : ℝ) +
      (2 * w * (ellOut (core A) : ℝ) + Real.pi * w ^ 2) ≤
      (34 / 3) * Real.pi * Metric.diam (A : Set ℝ²) * w + 2 * Real.pi * w ^ 2 := by
    rw [hUsum]
    nlinarith
  calc MeasureTheory.volume (z4Region A w)
      ≤ MeasureTheory.volume {p | ∃ q ∈ frontier (convexHull ℝ (A : Set ℝ²)), dist p q ≤ w} +
          MeasureTheory.volume (⋃ F ∈ rattlerFaces A, innerCollar (cornersR (polyOf A F)) w) +
          MeasureTheory.volume {p : ℝ² | ∃ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A))
            (outerFace (core A)), ∃ c ∈ EstablishedExternalResults.edgeSeg e, dist (Erdos99.toC p) c ≤ w} := by
        unfold z4Region
        exact (MeasureTheory.measure_union_le _ _).trans (add_le_add (MeasureTheory.measure_union_le _ _) le_rfl)
    _ ≤ ENNReal.ofReal (2 * w * (Real.pi * Metric.diam (A : Set ℝ²)) + Real.pi * w ^ 2) +
          ENNReal.ofReal (∑ F ∈ rattlerFaces A, w * (unitSideLen (core A) F : ℝ)) +
          ENNReal.ofReal (2 * w * (ellOut (core A) : ℝ) + Real.pi * w ^ 2) :=
        add_le_add (add_le_add hH hU) hO
    _ = ENNReal.ofReal (2 * w * (Real.pi * Metric.diam (A : Set ℝ²)) + Real.pi * w ^ 2 +
          ∑ F ∈ rattlerFaces A, w * (unitSideLen (core A) F : ℝ) +
          (2 * w * (ellOut (core A) : ℝ) + Real.pi * w ^ 2)) := by
        rw [ENNReal.ofReal_add (add_nonneg hH0 hS0) hO0, ENNReal.ofReal_add hH0 hS0]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- **`WALLS2:Z4(a)` at one lex-minimal optimum, under `RattlerFaceSeven`.** -/
theorem z4aAt_of_rattlerFaceSeven (hR7 : RattlerFaceSeven) {n : ℕ} {A : Finset ℝ²}
    (h : IsLexMinimalOptimum n A) : Z4aAt A := by
  have hsep := h.1.1.sep
  unfold Z4aAt
  suffices hmain : ∀ Y : Finset ℝ², Y ⊆ rattlers A → (∀ y ∈ Y, y ∉ omegaStar A) →
      (Y.card : ℝ) < nThinBound A from
    hmain _ (Finset.filter_subset _ _) (fun y hy => (Finset.mem_filter.1 hy).2)
  intro Y hYr hYo
  unfold nThinBound
  set c : ℝ := ((core A).card : ℝ) with hc
  set s : ℝ := Real.sqrt c with hs
  set q : ℝ := Real.sqrt 3 with hq
  set D : ℝ := Metric.diam (A : Set ℝ²) with hD
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  have hs2 : s ^ 2 = c := Real.sq_sqrt hc0
  have hq2 : q ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hq17 : 1.7 < q := by nlinarith [hq2, hq0]
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  have hw : 0 ≤ 2 * s + q / 3 := add_nonneg (mul_nonneg (by norm_num) hs0) (div_nonneg hq0 (by norm_num))
  have hYA : Y ⊆ A := fun y hy => (Finset.mem_sdiff.1 (hYr hy)).1
  have hcells : ∀ y ∈ Y, E99.DensityBound.voronoiCell A y ⊆ z4Region A (2 * s + q / 3) :=
    fun y hy => voronoiCell_subset_z4Region h (hYr hy) (hYo y hy)
  have h1 := (card_mul_le_volume hsep hYA hcells).trans (volume_z4Region_le hR7 h hw)
  have hB : 0 ≤ (34 / 3) * Real.pi * D * (2 * s + q / 3) + 2 * Real.pi * (2 * s + q / 3) ^ 2 :=
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hpi.le) hD0) hw)
      (mul_nonneg (mul_nonneg (by norm_num) hpi.le) (sq_nonneg _))
  have hK := (ENNReal.ofReal_le_ofReal_iff hB).1 h1
  have hexp : 2 * ((34 / 3) * Real.pi * D * (2 * s + q / 3) + 2 * Real.pi * (2 * s + q / 3) ^ 2) =
      (136 / 3) * Real.pi * (D * s) + (68 / 9) * Real.pi * (D * q) + 16 * Real.pi * c +
        (16 / 3) * Real.pi * (q * s) + (4 / 3) * Real.pi := by
    linear_combination (16 * Real.pi) * hs2 + (4 * Real.pi / 9) * hq2
  have hDs : 0 ≤ D * s := mul_nonneg hD0 hs0
  have hDq : 0 ≤ D * q := mul_nonneg hD0 hq0
  have hqs : 0 ≤ q * s := mul_nonneg hq0 hs0
  have f1 : (136 / 3) * Real.pi * (D * s) ≤ 150 * q * (D * s) :=
    mul_le_mul_of_nonneg_right (by linarith) hDs
  have f2 : (68 / 9) * Real.pi * (D * q) ≤ 44 * (D * q) :=
    mul_le_mul_of_nonneg_right (by linarith) hDq
  have f3 : 16 * Real.pi * c ≤ 30 * q * c :=
    mul_le_mul_of_nonneg_right (by linarith) hc0
  have f4 : (16 / 3) * Real.pi * (q * s) ≤ 17 * (q * s) :=
    mul_le_mul_of_nonneg_right (by linarith) hqs
  have f5 : (4 / 3) * Real.pi < 3 * q := by linarith
  have key : q * (Y.card : ℝ) < q * (150 * D * s + 30 * c + 44 * D + 17 * s + 3) := by
    linarith
  exact lt_of_mul_lt_mul_left key hq0

/-- **`WALLS2:Z4(a)`: `RattlerFaceSeven` implies `Z4aCount`.** -/
theorem z4aCount_of_rattlerFaceSeven (hR7 : RattlerFaceSeven) : Z4aCount :=
  fun _ _ h => z4aAt_of_rattlerFaceSeven hR7 h

/-- **`KCOUNT:K0.1` as a composition**, LC8's with `Z4aCount` replaced by `RattlerFaceSeven`. -/
theorem isCaseH_of_lexMin_seq_LC10 (hR7 : RattlerFaceSeven) (hZ5 : Z5Rim) (hK5 : K5Outer)
    (hRF : RattlersPerFace) (hIso : Isoperimetric)
    {ν : ℕ → ℕ} {A : ℕ → Finset ℝ²} (hν : Filter.Tendsto ν Filter.atTop Filter.atTop)
    (hA : ∀ k, IsLexMinimalOptimum (ν k) (A k))
    (hδ : Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
      Filter.atTop (nhds 0)) :
    IsCaseH A :=
  isCaseH_of_lexMin_seq_LC8 (z4aCount_of_rattlerFaceSeven hR7) hZ5 hK5 hRF hIso hν hA hδ

/-- LC8's `caseH_of_not_G3oLex_LC8` with `Z4aCount` replaced by `RattlerFaceSeven`. -/
theorem caseH_of_not_G3oLex_LC10 (hR7 : RattlerFaceSeven) (hZ5 : Z5Rim) (hK5 : K5Outer)
    (hRF : RattlersPerFace) (hIso : Isoperimetric) (hG : ¬ G3oLex) :
    ∃ (ν : ℕ → ℕ) (A : ℕ → Finset ℝ²), Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k, IsLexMinimalOptimum (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0) ∧
      IsCaseH A :=
  caseH_of_not_G3oLex_LC8 (z4aCount_of_rattlerFaceSeven hR7) hZ5 hK5 hRF hIso hG

end Erdos99Lean
