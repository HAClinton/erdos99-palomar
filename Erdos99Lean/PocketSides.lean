module

public import Erdos99Lean.PocketEdges

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3, push 10: `BAYS:B3′`'s pocket-sides clause

Workspace file `data/erdos-99/lean/Erdos99Lean/PocketSides.lean` (stage 3, tenth push, 2026-12-04).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

This file uses, and does not re-prove, theorems of the Factory Droid chain
(`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`, Apache-2.0; their `NOTICE` credits N. Stewart's
Erdos-99-Partial, Apache-2.0), vendored unchanged in `data/erdos-99/lean/vendor/factory/`: the definitions
`Erdos99.det2`, `Erdos99.toC`, `Erdos99.cSides`, `Erdos99.IsCSide`, `Erdos99.IsCcwHullSide`, and the theorems
`Erdos99.no_point_on_side`, `Erdos99.mem_segment_of_det2_zero`, `Erdos99.eq_smul_of_det2_eq_zero`,
`EstablishedExternalResults.mem_faces_iff`; through `Bridge.lean` the Factory's (St) (`E99.Skeleton.skeleton_connected`,
as push 1's `core_unit_chain`), and through `Pockets.lean` and `PocketEdges.lean` the Factory theorems their headers list.
What is ours: the separating function `sepFun`, the statements below and their proofs (the route: one line through the
midpoints of two hull sides of the pocket, which no unit edge crosses).

**Prior art (found after this file was written).** The same route, the line through the midpoints of two non-unit hull
sides of one polygonal face, is the Factory's proof of `hullSides_of_polygon_eq` in their `Reduction/Core04.lean`, which is
not vendored here (the owner's go covers ten modules, not Core04); their `cap_other_sides_unit` there is the clause stated
with Core01's redefined optimality, one of the trap layers. Nothing of Core04 is used or copied in this file.

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `BAYS:B3′`, the pocket-sides clause (the row: in a lex-minimal optimum every side of a pocket other than e_i is a unit
  segment), for every lex-minimal optimum: `IsLexMinimalOptimum.pocketSidesUnit`, `pocketSidesUnit_of_lexMin`; with the
  row's second clause (St) (push 1's `unitGraph_core_connected`) in one statement: `IsLexMinimalOptimum.b3_prime`.
  Wider: every set in normal form with `T ⊆ C`, minimum distance at least 1 and (St) (`IsNormalForm.pocketSidesUnit`).
* The proof uses (St) where BAYS's proof uses `BAYS:B2′` and `BAYS:B3(a)`; it does not prove B2′ or B3(a).

## Words

* `T = diamPoints A`, `C = core A`. `IsEdgeT A v w`: `v → w` is an edge of `conv T`, counterclockwise (push 9).
  `PocketSidesUnit A v w` (push 9): every boundary edge in `G′` of the pocket of `v → w`, other than `s(v, w)`, is a unit
  pair of core points.
* (St) is written as push 1's `core_unit_chain` gives it: any two core points are joined by a chain of core points with
  consecutive distances 1.
* `sepFun v w v' w' p = det2 (m′ − m) (p − m)`, with `m`, `m′` the midpoints of `v w` and `v′ w′`: which side of the line
  through the two midpoints the point `p` lies on.

## Theorems, in plain words

* `det2_eq`: `det2` in coordinates.
* `mem_of_mem_cSides`: the ends of a side of a polygon are corners of it.
* `IsNormalForm.det2_mid_pos`: in normal form with `T ⊆ C`, for two distinct edges `v → w`, `v′ → w′` of `conv T`, the
  midpoint of `v′ w′` lies strictly on the left of the line from `v` to `w`.
* `toC_mem_interior_of_four`: a point `(1 − s)m + s m′`, `0 < s < 1`, of the open segment between the midpoints of `v w`
  and `v′ w′` lies in the interior of the convex hull of any finite set of `ℂ` (with nonempty interior) holding the four
  ends, provided the midpoint of `v′ w′` is off the line of `v w` (a supporting functional at a frontier point would vanish
  on two independent vectors).
* `sepFun_left`, `sepFun_right`: `sepFun` is positive at `v` and negative at `w`.
* `IsNormalForm.sepFun_unit_step`: **no unit segment crosses the line through the two midpoints.** If `v → w` and
  `v′ → w′` are distinct edges of `conv T`, both longer than 1, and the four ends are corners of a polygon `S` whose
  interior is the pocket of `v → w`, then for a unit pair `a b` of `A`, `sepFun` positive at `a` makes it positive at `b`.
  (The crossing point lies between the midpoints; at a midpoint the unit segment would be the long edge (`FAMILIES:FD3`),
  strictly between them it would lie in the pocket, which no unit segment meets.)
* `IsNormalForm.pocketSidesUnit`: **the clause for every set in normal form with `T ⊆ C`, minimum distance at least 1 and
  (St).** (A second side `v′ → w′` of the pocket that is an edge of `conv T` longer than 1 is impossible: (St) joins `v` to
  `w` by unit steps, from `sepFun > 0` to `sepFun < 0`. An edge of `conv T` of length 1 is a unit pair.)
* `IsLexMinimalOptimum.pocketSidesUnit`, `pocketSidesUnit_of_lexMin`: **`BAYS:B3′`'s pocket-sides clause for every
  lex-minimal optimum** (the second in the brief's displayed form).
* `IsLexMinimalOptimum.b3_prime`: **`BAYS:B3′` in one statement:** the clause for every long edge of `conv T`, and (St).

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### 1. Plane algebra -/

/-- `det2` in coordinates. -/
theorem det2_eq (u x : ℝ²) : Erdos99.det2 u x = u 0 * x 1 - u 1 * x 0 := rfl

/-- The ends of a side of a polygon are corners of it. -/
theorem mem_of_mem_cSides {S : Finset ℂ} {x y : ℂ} (h : s(x, y) ∈ Erdos99.cSides S) :
    x ∈ S ∧ y ∈ S := by
  unfold Erdos99.cSides at h
  obtain ⟨⟨p1, p2⟩, hp, heq⟩ := Finset.mem_image.1 h
  obtain ⟨hpS, -⟩ := Finset.mem_filter.1 hp
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hpS
  rcases Sym2.eq_iff.1 heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [← e1, ← e2]
    exact ⟨h1, h2⟩
  · rw [← e1, ← e2]
    exact ⟨h2, h1⟩

/-- **The other edge's midpoint is strictly inside.** In normal form with `T ⊆ C`, for two distinct
edges `v → w` and `v′ → w′` of `conv T`, the midpoint of `v′ w′` lies strictly on the left of the
line from `v` to `w` (else `v′` and `w′` would lie on that edge, hence be its ends, by `FAMILIES:FD3`). -/
theorem IsNormalForm.det2_mid_pos {A : Finset ℝ²} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) {v w v' w' : ℝ²} (hs : IsEdgeT A v w) (hs' : IsEdgeT A v' w')
    (hne : s(v, w) ≠ s(v', w')) :
    0 < Erdos99.det2 (w - v) ((1 / 2 : ℝ) • (v' + w') - v) := by
  have h1 := hs.2.2.2 v' hs'.1
  have h2 := hs.2.2.2 w' hs'.2.1
  have e : Erdos99.det2 (w - v) ((1 / 2 : ℝ) • (v' + w') - v) =
      (Erdos99.det2 (w - v) (v' - v) + Erdos99.det2 (w - v) (w' - v)) / 2 := by
    simp only [det2_eq, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  rw [e]
  by_contra hle
  have h1' : Erdos99.det2 (w - v) (v' - v) = 0 := by linarith
  have h2' : Erdos99.det2 (w - v) (w' - v) = 0 := by linarith
  have hsC : Erdos99.IsCcwHullSide (core A) v w := (hA.isCcwHullSide_core_iff_edgeT hTC v w).2 hs
  have hB := hA.mem_hullVertices_of_mem_frontier
  have hv' := Erdos99.no_point_on_side hB hsC (hTC hs'.1)
    (Erdos99.mem_segment_of_det2_zero hsC (hTC hs'.1) h1')
  have hw' := Erdos99.no_point_on_side hB hsC (hTC hs'.2.1)
    (Erdos99.mem_segment_of_det2_zero hsC (hTC hs'.2.1) h2')
  have hvw' := hs'.2.2.1
  apply hne
  rcases hv' with h | h <;> rcases hw' with h' | h'
  · exact absurd (h.trans h'.symm) hvw'
  · rw [h, h']
  · rw [h, h']
    exact Sym2.eq_swap
  · exact absurd (h.trans h'.symm) hvw'

/-- **A point strictly between the two midpoints is interior.** Let `S ⊆ ℂ` be finite with
`conv S` of nonempty interior, holding `v, w, v′, w′` (drawn in `ℂ`), with the midpoint of `v′ w′`
off the line of `v w`. Then every point `(1 − s)m + s m′`, `0 < s < 1`, of the open segment between the
midpoints `m`, `m′` lies in the interior of `conv S`: a supporting functional at a frontier point
would take its largest value on `conv S` at the four ends, so vanish on `w − v` and on `m′ − v`,
which span the plane. -/
theorem toC_mem_interior_of_four {S : Finset ℂ}
    (hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty) {v w v' w' : ℝ²}
    (hv : Erdos99.toC v ∈ S) (hw : Erdos99.toC w ∈ S) (hv' : Erdos99.toC v' ∈ S)
    (hw' : Erdos99.toC w' ∈ S)
    (hD : Erdos99.det2 (w - v) ((1 / 2 : ℝ) • (v' + w') - v) ≠ 0) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) :
    Erdos99.toC ((1 - s) • ((1 / 2 : ℝ) • (v + w)) + s • ((1 / 2 : ℝ) • (v' + w'))) ∈
      interior (convexHull ℝ (S : Set ℂ)) := by
  by_contra hZ
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point (convex_convexHull ℝ (S : Set ℂ)).interior
    isOpen_interior hZ
  have hKcl : IsClosed (convexHull ℝ (S : Set ℂ)) := (S.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hKsub : convexHull ℝ (S : Set ℂ) ⊆ closure (interior (convexHull ℝ (S : Set ℂ))) := by
    rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hint,
      hKcl.closure_eq]
  set Z := Erdos99.toC ((1 - s) • ((1 / 2 : ℝ) • (v + w)) + s • ((1 / 2 : ℝ) • (v' + w'))) with hZdef
  have hle : ∀ y ∈ S, f y ≤ f Z := by
    intro y hy
    have hyK : y ∈ closure {x | f x ≤ f Z} :=
      closure_mono (fun x hx => (hf x hx).le) (hKsub (subset_convexHull ℝ _ (Finset.mem_coe.2 hy)))
    rwa [(isClosed_le f.continuous continuous_const).closure_eq] at hyK
  -- the functional pulled back to the plane
  have hg : ∀ (a b : ℝ) (x y : ℝ²), f (Erdos99.toC (a • x + b • y)) =
      a * f (Erdos99.toC x) + b * f (Erdos99.toC y) := by
    intro a b x y
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hgsub : ∀ x y : ℝ², f (Erdos99.toC (x - y)) = f (Erdos99.toC x) - f (Erdos99.toC y) := by
    intro x y
    rw [map_sub, map_sub]
  have hfZ : f Z = (1 - s) / 2 * (f (Erdos99.toC v) + f (Erdos99.toC w)) +
      s / 2 * (f (Erdos99.toC v') + f (Erdos99.toC w')) := by
    rw [hZdef, hg, smul_add, smul_add, hg, hg]
    ring
  have a1 := hle _ hv
  have a2 := hle _ hw
  have a3 := hle _ hv'
  have a4 := hle _ hw'
  have hsum : (1 - s) / 2 * (f Z - f (Erdos99.toC v)) + (1 - s) / 2 * (f Z - f (Erdos99.toC w)) +
      s / 2 * (f Z - f (Erdos99.toC v')) + s / 2 * (f Z - f (Erdos99.toC w')) = 0 := by
    rw [hfZ]
    ring
  have p1 : 0 ≤ (1 - s) / 2 * (f Z - f (Erdos99.toC v)) := mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ (1 - s) / 2 * (f Z - f (Erdos99.toC w)) := mul_nonneg (by linarith) (by linarith)
  have p3 : 0 ≤ s / 2 * (f Z - f (Erdos99.toC v')) := mul_nonneg (by linarith) (by linarith)
  have p4 : 0 ≤ s / 2 * (f Z - f (Erdos99.toC w')) := mul_nonneg (by linarith) (by linarith)
  have q1 : f Z - f (Erdos99.toC v) = 0 := by
    have : (1 - s) / 2 * (f Z - f (Erdos99.toC v)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have q2 : f Z - f (Erdos99.toC w) = 0 := by
    have : (1 - s) / 2 * (f Z - f (Erdos99.toC w)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have q3 : f Z - f (Erdos99.toC v') = 0 := by
    have : s / 2 * (f Z - f (Erdos99.toC v')) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have q4 : f Z - f (Erdos99.toC w') = 0 := by
    have : s / 2 * (f Z - f (Erdos99.toC w')) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  -- the functional vanishes on `d = w - v` and on `k = m′ - v`
  have hd0 : f (Erdos99.toC (w - v)) = 0 := by
    rw [hgsub]
    linarith
  have hk0 : f (Erdos99.toC ((1 / 2 : ℝ) • (v' + w') - v)) = 0 := by
    rw [hgsub, show (1 / 2 : ℝ) • (v' + w') = (1 / 2 : ℝ) • v' + (1 / 2 : ℝ) • w' from smul_add _ _ _,
      hg]
    linarith
  -- so it vanishes everywhere (Cramer), against a point of the interior
  obtain ⟨g0, hg0⟩ := hint
  set x : ℝ² := Erdos99.toC.symm (g0 - Z) with hxdef
  have hcr := det2_cramer (w - v) ((1 / 2 : ℝ) • (v' + w') - v) x
  have hfx : Erdos99.det2 (w - v) ((1 / 2 : ℝ) • (v' + w') - v) * f (Erdos99.toC x) = 0 := by
    have e1 := congrArg (fun y => f (Erdos99.toC y)) hcr
    rw [map_smul, map_smul, smul_eq_mul, hg, hd0, hk0, mul_zero, mul_zero, add_zero] at e1
    exact e1
  have hx0 : f (Erdos99.toC x) = 0 := by
    rcases mul_eq_zero.1 hfx with h | h
    · exact absurd h hD
    · exact h
  rw [hxdef, LinearIsometryEquiv.apply_symm_apply, map_sub] at hx0
  have := hf g0 hg0
  linarith

/- ### 2. The separating line -/

/-- Which side of the line through the midpoints `m` of `v w` and `m′` of `v′ w′` the point `p`
lies on: `det2 (m′ − m) (p − m)`. -/
noncomputable def sepFun (v w v' w' p : ℝ²) : ℝ :=
  Erdos99.det2 ((1 / 2 : ℝ) • (v' + w') - (1 / 2 : ℝ) • (v + w)) (p - (1 / 2 : ℝ) • (v + w))

/-- `sepFun` at `v` is half the height of `m′` over the line from `v` to `w`. -/
theorem sepFun_left (v w v' w' : ℝ²) :
    sepFun v w v' w' v = Erdos99.det2 (w - v) ((1 / 2 : ℝ) • (v' + w') - v) / 2 := by
  unfold sepFun
  simp only [det2_eq, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

/-- `sepFun` at `w` is minus half that height. -/
theorem sepFun_right (v w v' w' : ℝ²) :
    sepFun v w v' w' w = -(Erdos99.det2 (w - v) ((1 / 2 : ℝ) • (v' + w') - v) / 2) := by
  unfold sepFun
  simp only [det2_eq, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

/-- **No unit segment crosses the line through the two midpoints** (normal form, `T ⊆ C`). Let
`v → w` and `v′ → w′` be distinct edges of `conv T`, both longer than 1, whose ends are corners of a
finite `S ⊆ ℂ` with `conv S` of nonempty interior equal to the pocket of `v → w`, and let no unit
segment meet that pocket. Then for a unit pair `a b` of `A`, `sepFun` positive at `a` is positive
at `b`. -/
theorem IsNormalForm.sepFun_unit_step {A : Finset ℝ²} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) {v w v' w' : ℝ²} (hs : IsEdgeT A v w) (hs' : IsEdgeT A v' w')
    (hlong : 1 < dist v w) (hlong' : 1 < dist v' w') (hne : s(v, w) ≠ s(v', w'))
    {S : Finset ℂ} (hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty)
    (hP : pocket A v w = interior (convexHull ℝ (S : Set ℂ)))
    (hfree : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ∀ x ∈ segment ℝ p q, Erdos99.toC x ∉ pocket A v w)
    (hvS : Erdos99.toC v ∈ S) (hwS : Erdos99.toC w ∈ S) (hv'S : Erdos99.toC v' ∈ S)
    (hw'S : Erdos99.toC w' ∈ S) {a b : ℝ²} (ha : a ∈ A) (hb : b ∈ A) (hab : dist a b = 1)
    (hpos : 0 < sepFun v w v' w' a) : 0 < sepFun v w v' w' b := by
  by_contra hbn0
  have hbn := not_lt.1 hbn0
  have hsC : Erdos99.IsCcwHullSide (core A) v w := (hA.isCcwHullSide_core_iff_edgeT hTC v w).2 hs
  have hsC' : Erdos99.IsCcwHullSide (core A) v' w' :=
    (hA.isCcwHullSide_core_iff_edgeT hTC v' w').2 hs'
  have hG := hA.det2_mid_pos hTC hs hs' hne
  have hG' := hA.det2_mid_pos hTC hs' hs (Ne.symm hne)
  set m : ℝ² := (1 / 2 : ℝ) • (v + w) with hm
  set m' : ℝ² := (1 / 2 : ℝ) • (v' + w') with hm'
  set Fa := sepFun v w v' w' a with hFa
  set Fb := sepFun v w v' w' b with hFb
  -- the crossing point `z = a + t (b - a)`
  have hden : 0 < Fa - Fb := by linarith
  set t := Fa / (Fa - Fb) with ht
  have ht0 : 0 < t := div_pos hpos hden
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hden]
    linarith
  set z : ℝ² := a + t • (b - a) with hz
  have hzs : z ∈ segment ℝ a b := by
    rw [segment_eq_image']
    exact ⟨t, ⟨ht0.le, ht1⟩, rfl⟩
  have hFz : Erdos99.det2 (m' - m) (z - m) = 0 := by
    have e : Erdos99.det2 (m' - m) (z - m) = Fa + t * (Fb - Fa) := by
      rw [hFa, hFb]
      unfold sepFun
      rw [hz, hm, hm']
      simp only [det2_eq, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      ring
    rw [e, ht]
    field_simp
    ring
  have hu : m' - m ≠ 0 := by
    intro h0
    have : Fa = 0 := by
      rw [hFa]
      unfold sepFun
      rw [← hm, ← hm', h0]
      simp [det2_eq]
    linarith
  obtain ⟨σ, hσ⟩ := Erdos99.eq_smul_of_det2_eq_zero hu hFz
  have hzσ : z = m + σ • (m' - m) := by
    rw [← hσ]
    abel
  -- `z` is on the closed left of both edges
  have hL := unit_segment_left_of_hullSide hsC ha hb hab z hzs
  have hL' := unit_segment_left_of_hullSide hsC' ha hb hab z hzs
  have eL : Erdos99.det2 (w - v) (z - v) = σ * Erdos99.det2 (w - v) (m' - v) := by
    rw [hzσ, hm, hm']
    simp only [det2_eq, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  have eL' : Erdos99.det2 (w' - v') (z - v') = (1 - σ) * Erdos99.det2 (w' - v') (m - v') := by
    rw [hzσ, hm, hm']
    simp only [det2_eq, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  have hσ0 : 0 ≤ σ := by
    by_contra hneg0
    have hneg := not_le.1 hneg0
    have : σ * Erdos99.det2 (w - v) (m' - v) < 0 := mul_neg_of_neg_of_pos hneg hG
    linarith
  have hσ1 : σ ≤ 1 := by
    by_contra hgt0
    have hgt := not_le.1 hgt0
    have : (1 - σ) * Erdos99.det2 (w' - v') (m - v') < 0 := mul_neg_of_neg_of_pos (by linarith) hG'
    linarith
  rcases hσ0.lt_or_eq with hσpos | hσz
  · rcases hσ1.lt_or_eq with hσlt | hσo
    · -- strictly between the midpoints: in the pocket, which no unit segment meets
      have hzc : z = (1 - σ) • m + σ • m' := by
        rw [hzσ, smul_sub, sub_smul, one_smul]
        abel
      have hin := toC_mem_interior_of_four hint hvS hwS hv'S hw'S hG.ne' hσpos hσlt
      rw [← hm, ← hm', ← hzc, ← hP] at hin
      exact hfree a ha b hb hab z hzs hin
    · -- at the midpoint of `v′ w′`: the unit segment would be that long edge
      have hzm : z = m' := by
        rw [hzσ, hσo, one_smul]
        abel
      have hmo : z ∈ openSegment ℝ v' w' := by
        rw [hzm]
        exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [hm', smul_add]⟩
      have he := hA.eq_of_unit_segment_meets_openSegment hsC' ha hb hab hzs hmo
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hab
        linarith
      · rw [h1, h2, dist_comm] at hab
        linarith
  · -- at the midpoint of `v w`: the unit segment would be that long edge
    have hzm : z = m := by
      rw [hzσ, ← hσz, zero_smul, add_zero]
    have hmo : z ∈ openSegment ℝ v w := by
      rw [hzm]
      exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [hm, smul_add]⟩
    have he := hA.eq_of_unit_segment_meets_openSegment hsC ha hb hab hzs hmo
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hab
      linarith
    · rw [h1, h2, dist_comm] at hab
      linarith

/- ### 3. The clause -/

/-- **`BAYS:B3′`'s pocket-sides clause for every set in normal form with `T ⊆ C`, minimum distance
at least 1 and (St).** Every boundary edge in `G′` of the pocket of an edge `v → w` of `conv T`
longer than 1, other than `s(v, w)`, is a unit pair of core points. -/
theorem IsNormalForm.pocketSidesUnit {A : Finset ℝ²} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hSt : ∀ p ∈ core A, ∀ q ∈ core A,
      Relation.ReflTransGen (fun x y : ℝ² => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) p q)
    {v w : ℝ²} (hs : IsEdgeT A v w) (hlong : 1 < dist v w) : PocketSidesUnit A v w := by
  obtain ⟨hPf, -, -, -, -, hfree, S, -, -, hFS, hbd, hside, hsides⟩ :=
    hA.pocket_spec_T hTC hsep hs hlong
  rw [pocketSidesUnit_iff hbd]
  intro e he hne
  rcases hsides e he with hu | ⟨v', w', hs', rfl⟩
  · exact hu
  by_cases h1 : dist v' w' = 1
  · exact ⟨v', hTC hs'.1, w', hTC hs'.2.1, h1, rfl⟩
  exfalso
  have hlong' : 1 < dist v' w' :=
    lt_of_le_of_ne (hsep v' (diamPoints_subset A hs'.1) w' (diamPoints_subset A hs'.2.1) hs'.2.2.1)
      (Ne.symm h1)
  have hne' : s(v, w) ≠ s(v', w') := by
    intro h
    apply hne
    rcases Sym2.eq_iff.1 h with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [← e1, ← e2]
    · rw [← e1, ← e2]
      exact Sym2.eq_swap
  obtain ⟨hvS, hwS⟩ := mem_of_mem_cSides hside
  obtain ⟨hv'S, hw'S⟩ := mem_of_mem_cSides he
  have hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty := by
    obtain ⟨x, hx, hxP⟩ := EstablishedExternalResults.mem_faces_iff.1 hPf
    refine ⟨x, ?_⟩
    rw [← hFS, hxP]
    exact mem_connectedComponentIn hx
  have hG := hA.det2_mid_pos hTC hs hs' hne'
  have key : ∀ y, Relation.ReflTransGen (fun x y : ℝ² => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) v y →
      0 < sepFun v w v' w' y := by
    intro y hy
    induction hy with
    | refl =>
      rw [sepFun_left]
      linarith
    | tail _ hr ih =>
      exact hA.sepFun_unit_step hTC hs hs' hlong hlong' hne' hint hFS hfree hvS hwS hv'S hw'S
        (core_subset A hr.1) (core_subset A hr.2.1) hr.2.2 ih
  have h2 := key w (hSt v (hTC hs.1) w (hTC hs.2.1))
  rw [sepFun_right] at h2
  linarith

/-- **`BAYS:B3′`'s pocket-sides clause for every lex-minimal optimum:** every boundary edge in `G′`
of the pocket of an edge `v → w` of `conv T` longer than 1, other than `s(v, w)`, is a unit pair of
core points. -/
theorem IsLexMinimalOptimum.pocketSidesUnit {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
    {v w : ℝ²} (hs : IsEdgeT A v w) (hlong : 1 < dist v w) : PocketSidesUnit A v w :=
  h.isNormalForm.pocketSidesUnit (diamPoints_subset_core n A h) h.1.1.2.1.1
    (fun p hp q hq => core_unit_chain h p q hp hq) hs hlong

/-- **`BAYS:B3′`'s pocket-sides clause**, in the brief's displayed form. -/
theorem pocketSidesUnit_of_lexMin :
    ∀ (n : ℕ) (A : Finset ℝ²), IsLexMinimalOptimum n A → ∀ v w : ℝ², IsEdgeT A v w →
      1 < dist v w → PocketSidesUnit A v w :=
  fun _ _ h _ _ hs hlong => h.pocketSidesUnit hs hlong

/-- **`BAYS:B3′` in one statement** (lex-minimal optima): every long edge of `conv T` has a pocket
whose sides other than itself are unit pairs, and the unit graph on the core is connected (St). -/
theorem IsLexMinimalOptimum.b3_prime {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) :
    (∀ v w : ℝ², IsEdgeT A v w → 1 < dist v w → PocketSidesUnit A v w) ∧
      (Erdos99.contactGraph (core A)).Connected :=
  ⟨fun _ _ hs hlong => h.pocketSidesUnit hs hlong, unitGraph_core_connected h⟩

end Erdos99Lean
