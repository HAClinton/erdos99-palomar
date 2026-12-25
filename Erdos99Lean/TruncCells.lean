module

public import Erdos99Lean.Collars

@[expose] public section

/-!
# Erdős 99 in Lean, Lean catch-up push LC8 (part two): the truncated cells

Workspace file `data/erdos-99/lean/Erdos99Lean/TruncCells.lean` (Lean push LC8, 2026-12-14).
Built against formal-conjectures at the pin of `repo/data/catalog.json`.

## Rows proposed (the registry holds the reviewed verdict)

* `WALLS2:Z4(a)` and `WALLS2:Z5` (i), the cell step of their proofs (`data/erdos-99/g3/WALLS2.md`, the proof of Z4 (a)):
  the truncated cells have area at least √3/2, lie inside B(x, 1/√3) and inside x's face, because a point farther than 1
  from both ends of a unit edge is farther than √3/2 from it; they are disjoint, so a set of rattlers whose cells lie in a
  region `R` numbers at most (2/√3)·area(R). Classical; no new result.

## Credit

Uses, from the Factory Droid chain (`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`, Apache-2.0), vendored
unchanged: `E99.DensityBound.voronoiCell` (the cell `{z : |z − p|² < 1/3, z closer to p than to every other point}`),
`E99.DensityBound.volume_voronoiCell_ge` (its area is at least √3/2 for a 1-separated set),
`E99.DensityBound.measurableSet_voronoiCell`, `Erdos99.dist_sq_coord`, `Erdos99.toC`, `Erdos99.cVerts`,
`Erdos99.cUnitEdges`, `Erdos99.unitPairs`, `EstablishedExternalResults.edgeLen`, `EstablishedExternalResults.faces`, `drawing`,
`edgeSeg`, `mem_faces_iff`. From our files: `coreFaces`, `core`, `rattlers` (`Cut.lean`, `Defs.lean`).

## Theorems, in plain words

* `dist_sq_segment_ge`: if `|a − b| ≤ 1` and `x` is at distance at least 1 from `a` and from `b`, every point `q` of the
  segment `[a, b]` has `|x − q|² ≥ 3/4`.
* `sqrt3_half_le_dist_segment`: so `|x − q| ≥ √3/2`.
* `voronoiCell_subset_ball`: the cell of `p` lies in the open disc of radius `√3/2` about `p` (indeed `|z − p|² < 1/3`).
* `voronoiCell_disjoint`: the cells of two different points are disjoint.
* **`card_mul_le_volume`**: for a 1-separated `X` and `Y ⊆ X` whose cells all lie in `R`:
  `|Y|·(√3/2) ≤ area(R)`.
* `ball_subset_compl_drawing`: (`A` 1-separated, `x` a rattler of `A`) the open disc of radius `√3/2` about `x`, drawn
  in `ℂ`, misses the drawing of the core's unit graph (its vertices and its unit edges).
* **`ball_subset_face`**: (same) that disc lies in the face of `x`: in every face `F ∈ coreFaces A` holding `x`.
* **`voronoiCell_subset_face`**: so the cell of a rattler, drawn in `ℂ`, lies in its face.

Dialect: the site checker's (`context/checker-rules.md`); private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

theorem dist_sq_segment_ge {a b x q : ℝ²} (hab : dist a b ≤ 1) (ha : 1 ≤ dist x a) (hb : 1 ≤ dist x b)
    (hq : q ∈ segment ℝ a b) : 3 / 4 ≤ dist x q ^ 2 := by
  rw [segment_eq_image'] at hq
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hq
  have hA : 1 ≤ dist x a ^ 2 := by nlinarith
  have hB : 1 ≤ dist x b ^ 2 := by nlinarith
  have hC : dist a b ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := a) (y := b)]
  rw [Erdos99.dist_sq_coord] at hA hB hC ⊢
  have e0 : (a + t • (b - a)) 0 = a 0 + t * (b 0 - a 0) := by simp
  have e1 : (a + t • (b - a)) 1 = a 1 + t * (b 1 - a 1) := by simp
  rw [e0, e1]
  have hid : (x 0 - (a 0 + t * (b 0 - a 0))) ^ 2 + (x 1 - (a 1 + t * (b 1 - a 1))) ^ 2 =
      (1 - t) * ((x 0 - a 0) ^ 2 + (x 1 - a 1) ^ 2) + t * ((x 0 - b 0) ^ 2 + (x 1 - b 1) ^ 2) -
        t * (1 - t) * ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) := by ring
  rw [hid]
  nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hA), mul_nonneg ht0 (sub_nonneg.2 hB),
    mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1)) (sub_nonneg.2 hC), sq_nonneg (t - 1 / 2)]

theorem sqrt3_half_le_dist_segment {a b x q : ℝ²} (hab : dist a b ≤ 1) (ha : 1 ≤ dist x a)
    (hb : 1 ≤ dist x b) (hq : q ∈ segment ℝ a b) : Real.sqrt 3 / 2 ≤ dist x q := by
  have h := dist_sq_segment_ge hab ha hb hq
  have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  nlinarith [Real.sqrt_nonneg 3, dist_nonneg (x := x) (y := q)]

theorem voronoiCell_subset_ball (X : Finset ℝ²) (p : ℝ²) :
    E99.DensityBound.voronoiCell X p ⊆ Metric.ball p (Real.sqrt 3 / 2) := by
  intro z hz
  have h1 : dist z p ^ 2 < 1 / 3 := hz.1
  have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  rw [Metric.mem_ball]
  nlinarith [Real.sqrt_nonneg 3, dist_nonneg (x := z) (y := p)]

theorem voronoiCell_disjoint (X : Finset ℝ²) {p q : ℝ²} (hp : p ∈ X) (hq : q ∈ X) (hpq : p ≠ q) :
    Disjoint (E99.DensityBound.voronoiCell X p) (E99.DensityBound.voronoiCell X q) := by
  rw [Set.disjoint_left]
  intro z hzp hzq
  have a := hzp.2 q hq (Ne.symm hpq)
  have b := hzq.2 p hp hpq
  linarith

/-- **The packing count:** the cells of the points of `Y ⊆ X` (`X` 1-separated) lying in `R`, their number is at most
`(2/√3)·area(R)`. -/
theorem card_mul_le_volume {X Y : Finset ℝ²} (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y) (hYX : Y ⊆ X)
    {R : Set ℝ²} (hR : ∀ y ∈ Y, E99.DensityBound.voronoiCell X y ⊆ R) :
    ENNReal.ofReal ((Y.card : ℝ) * (Real.sqrt 3 / 2)) ≤ MeasureTheory.volume R := by
  have hdisj : (Y : Set ℝ²).PairwiseDisjoint (E99.DensityBound.voronoiCell X) := by
    intro p hp q hq hpq
    exact voronoiCell_disjoint X (hYX hp) (hYX hq) hpq
  have hsum := MeasureTheory.measure_biUnion_finset (μ := MeasureTheory.volume) hdisj
    (fun p _ => E99.DensityBound.measurableSet_voronoiCell X p)
  have hcard : Y.card • ENNReal.ofReal (Real.sqrt 3 / 2) ≤
      ∑ p ∈ Y, MeasureTheory.volume (E99.DensityBound.voronoiCell X p) :=
    Finset.card_nsmul_le_sum _ _ _ fun p hp => E99.DensityBound.volume_voronoiCell_ge hX (hYX hp)
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hcard
  calc ENNReal.ofReal ((Y.card : ℝ) * (Real.sqrt 3 / 2))
      ≤ ∑ p ∈ Y, MeasureTheory.volume (E99.DensityBound.voronoiCell X p) := hcard
    _ = MeasureTheory.volume (⋃ p ∈ Y, E99.DensityBound.voronoiCell X p) := hsum.symm
    _ ≤ MeasureTheory.volume R := MeasureTheory.measure_mono (Set.iUnion₂_subset fun p hp => hR p hp)

/- ### The cell of a rattler lies in its face -/

theorem ball_subset_compl_drawing {A : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    {x : ℝ²} (hx : x ∈ rattlers A) :
    Erdos99.toC '' Metric.ball x (Real.sqrt 3 / 2) ⊆
      (EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)))ᶜ := by
  have hxA : x ∈ A := (Finset.mem_sdiff.1 hx).1
  have hxC : x ∉ core A := (Finset.mem_sdiff.1 hx).2
  have hs3 : Real.sqrt 3 / 2 < 1 := by
    have : Real.sqrt 3 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hcore : ∀ v ∈ core A, v ∈ A := fun v hv => (Finset.mem_filter.1 hv).1
  rintro _ ⟨z, hz, rfl⟩
  rw [Set.mem_compl_iff]
  intro hdraw
  unfold EstablishedExternalResults.drawing at hdraw
  rw [Metric.mem_ball] at hz
  rcases hdraw with hv | he
  · -- a vertex
    obtain ⟨v, hvC, hvz⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    have hvz' : v = z := Erdos99.toC.injective hvz
    subst hvz'
    have hvx : v ≠ x := fun h => hxC (h ▸ hvC)
    have := hsep v (hcore v hvC) x hxA hvx
    linarith
  · -- an edge
    obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.1 he
    have he' := Finset.mem_filter.1 he
    induction e using Sym2.ind with
    | mk a' b' =>
      obtain ⟨ha', hb'⟩ := Finset.mk_mem_sym2_iff.1 he'.1
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb'
      have hlen : dist a b = 1 := by
        have h1 : EstablishedExternalResults.edgeLen s(Erdos99.toC a, Erdos99.toC b) = 1 := he'.2
        rw [EstablishedExternalResults.edgeLen_mk, LinearIsometryEquiv.dist_map] at h1
        exact h1
      have hzs : z ∈ segment ℝ a b := by
        have h1 : Erdos99.toC z ∈ segment ℝ (Erdos99.toC a) (Erdos99.toC b) := hze
        rw [segment_eq_image'] at h1 ⊢
        obtain ⟨θ, hθ, hθz⟩ := h1
        refine ⟨θ, hθ, Erdos99.toC.injective ?_⟩
        rw [← hθz, map_add, map_smul, map_sub]
      have hxa : x ≠ a := fun h => hxC (h ▸ ha)
      have hxb : x ≠ b := fun h => hxC (h ▸ hb)
      have h1 := hsep x hxA a (hcore a ha) hxa
      have h2 := hsep x hxA b (hcore b hb) hxb
      have := sqrt3_half_le_dist_segment hlen.le h1 h2 hzs
      rw [dist_comm] at hz
      linarith

/-- **The disc of radius `√3/2` about a rattler lies in its face.** -/
theorem ball_subset_face {A : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    {x : ℝ²} (hx : x ∈ rattlers A) {F : Set ℂ} (hF : F ∈ coreFaces A) (hxF : Erdos99.toC x ∈ F) :
    Erdos99.toC '' Metric.ball x (Real.sqrt 3 / 2) ⊆ F := by
  set D := EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A))
  obtain ⟨y, -, rfl⟩ := EstablishedExternalResults.mem_faces_iff.1 hF
  rw [connectedComponentIn_eq hxF]
  have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  apply IsPreconnected.subset_connectedComponentIn
  · exact ((convex_ball x _).isPreconnected).image _ Erdos99.toC.continuous.continuousOn
  · exact ⟨x, Metric.mem_ball_self hpos, rfl⟩
  · exact ball_subset_compl_drawing hsep hx

/-- **The truncated cell of a rattler, drawn in `ℂ`, lies in its face.** -/
theorem voronoiCell_subset_face {A : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    {x : ℝ²} (hx : x ∈ rattlers A) {F : Set ℂ} (hF : F ∈ coreFaces A) (hxF : Erdos99.toC x ∈ F) :
    Erdos99.toC '' E99.DensityBound.voronoiCell A x ⊆ F :=
  (Set.image_mono (voronoiCell_subset_ball A x)).trans (ball_subset_face hsep hx hF hxF)

end Erdos99Lean
