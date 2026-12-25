module

public import Erdos99Lean.Faces

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3: the boundary walk of a bounded face

Workspace file `data/erdos-99/lean/Erdos99Lean/FaceWalk.lean` (stage 3, third push, 2026-12-03).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

Uses, from the Factory Droid chain (`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`,
Apache-2.0; their `NOTICE` credits N. Stewart's Erdos-99-Partial, Apache-2.0), vendored unchanged in
`data/erdos-99/lean/vendor/factory/`: `Erdos99.det2`, `Erdos99.hullVertices`,
`Erdos99.IsCcwHullSide` with its `succ_unique` and `pred_unique`, `Erdos99.ccwHullSides`,
`Erdos99.mem_ccwHullSides`, `Erdos99.card_ccwHullSides`, `Erdos99.mem_of_mem_hullVertices`,
`Erdos99.hullVertices_not_collinear`, `Erdos99.plane_ext_iff`, `Erdos99.im_wc_toC`,
`Erdos99.mem_hullVertices_of_isHV`, `Erdos99.cVerts_image_symm`, `Erdos99.dist_toC`. None is stated
with `Core01`'s redefined `Erdos99.IsOptimal`. That the successor map is one cycle through all
corners (`polySucc_cycle`) is ours; the Factory has no such statement.

## Setting and words

`X` is a finite set of points of `ℝ²` in convex position (`InConvexPosition X`: every point is an
extreme point of the convex hull of `X`) with at least 3 points. `Erdos99.det2 u w` is the
determinant `u₀ w₁ - u₁ w₀` (positive when `w` points to the left of `u`).

* `IsSide X a b`: `a, b ∈ X`, `a ≠ b`, and every point of `X` lies on the left of the line from `a`
  to `b` or on it (`0 ≤ det2 (b - a) (c - a)`): `b` is the next corner after `a`, going
  counter-clockwise.
* `polySucc X a`: the next corner after `a` (a choice of the `b` with `IsSide X a b`, which exists
  and is unique).
* The **boundary walk** from a corner `y` is `i ↦ (polySucc X)^[i] y`; the **walk distance** from
  `y` to a corner `z` is the least `i` with `(polySucc X)^[i] y = z` (here only used through
  `walk_sides` and `two_mul_dist_le_card`).
* `cornersR P`: the corners of a face polygon `P ⊆ ℂ` (push 3's `IsFacePolygon`), pulled back to
  `ℝ²`.

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* The boundary walk of a bounded face used by `WALLS2:Z2` and `KCOUNT:K′` (b) (`SCOPE:§2.4`: the
  boundary of a bounded face is a convex polygon, a simple cycle): the corners in cyclic order, one
  cycle through all of them, the corners within walk distance `j` of a corner `y` and the `2j`
  distinct sides between them, inside the closed disc of radius `j` around `y`.

## Theorems, in plain words

Convex position (any finite `X ⊆ ℝ²`):
* `hullVertices_eq`: in convex position, the Factory's `hullVertices X` is `X`.
* `isSide_iff_ccw`: `IsSide X a b` is the Factory's `IsCcwHullSide X a b`.
* `IsSide.succ_unique`, `IsSide.pred_unique`: each corner has at most one next and one previous corner.
* `exists_isSide`: (at least 3 points) every corner has a next corner.
* `isSide_polySucc`, `polySucc_mem`, `polySucc_injOn`, `polySucc_iterate_mem`, `iterate_cancel`:
  `polySucc X` is a one-to-one map of `X` to itself.
* `polySucc_periodic`: every corner comes back to itself after some positive number of steps.
* `det2_pos_of_isSide`: a corner other than `a`, `b` lies strictly on the left of the side `ab`.
* `not_isSide_both`: (at least 3 points) `ab` and `ba` are not both sides.
* `det2_cramer`: `det2 u w • x = det2 x w • u + det2 u x • w` (Cramer's rule).
* `polySucc_cycle`: **one cycle**: from any corner the walk reaches every corner.
* `polySucc_minimalPeriod`: the walk from any corner has least period exactly `|X|`.
* `iterate_card`: `|X|` steps bring every corner back to itself.
* `dist_iterate_le`: (sides of length 1) `n` steps of the walk move at most distance `n`.
* `dist_walk_le`: (sides of length 1) for `l ≤ 2j`, corner `l` of the walk is within distance `j`
  of corner `j`.
* `walk_sides`: (sides of length 1) for `2j ≤ |X|` and any corner `y`, there are `2j` distinct
  sides, each with both ends within distance `j` of `y`.
* `two_mul_dist_le_card`: (sides of length 1) every corner is within distance `|X|/2` of every other.
* `exists_two_sides_at`: (at least 3 points) a corner `y` has a next corner `a` and a previous
  corner `b`, with `a ≠ b`.

Bounded faces of the core graph:
* `mem_cornersR`, `card_cornersR`: membership and size of `cornersR P`.
* `IsFacePolygon.cornersR_subset_core`: the corners are core points.
* `IsFacePolygon.inConvexPosition`: the corners are in convex position.
* `isSide_iff_isCSide`: `IsSide (cornersR P) v w` iff `s(toC v, toC w)` is a side of `P` in the
  Factory's sense (`IsCSide`).
* `mk_mem_cSides_of_isSide`: so `s(toC v, toC w)` is then a side of `P` (a member of `cSides P`).
* `IsFacePolygon.isSide_unit`: every side joins two corners at distance 1.
* `IsFacePolygon.three_le_card`: (minimum distance at least 1, no unit triangle, `F` bounded) at
  least 3 corners.
* `IsFacePolygon.walk_sidesIn`: (same hypotheses) for a corner `y`, `2j ≤ |P|` and any set `S`
  holding every core point within distance `j` of `y`: at least `2j` sides of `P` have both ends in
  `S` (`a_F(S) ≥ 2j`, the walk edges being distinct).
* `IsFacePolygon.two_mul_dist_le_card`: every corner is within distance `|P|/2` of every other.
* `IsNormalForm.exists_corners`: **the polygon form in our words** (`SCOPE:§2.4`): for a set in
  normal form with minimum distance at least 1 and no unit triangle, every bounded face `F` of the
  core's unit graph has a corner set `X ⊆ C` of points of `ℝ²` in convex position with `|X| ≥ 4`,
  `F` is the interior of the convex hull of `toC '' X`, `F` has `|X|` boundary edges, every side of
  `X` is a unit pair of `A`, and each corner has a next and a previous corner, distinct.

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### Words -/

/-- `b` is the next corner after `a`, counter-clockwise: every point of `X` is on the left of the
line from `a` to `b` or on it. -/
def IsSide (X : Finset ℝ²) (a b : ℝ²) : Prop :=
  a ∈ X ∧ b ∈ X ∧ a ≠ b ∧ ∀ c ∈ X, 0 ≤ Erdos99.det2 (b - a) (c - a)

/-- Every point of `X` is an extreme point of the convex hull of `X`. -/
def InConvexPosition (X : Finset ℝ²) : Prop :=
  ∀ x ∈ X, x ∈ Set.extremePoints ℝ (convexHull ℝ (X : Set ℝ²))

/-- The next corner after `a` (if there is one; `a` itself otherwise). -/
noncomputable def polySucc (X : Finset ℝ²) (a : ℝ²) : ℝ² :=
  if h : ∃ b, IsSide X a b then h.choose else a

/- ### Convex position: the successor map -/

theorem hullVertices_eq {X : Finset ℝ²} (hX : InConvexPosition X) : Erdos99.hullVertices X = X :=
  Finset.filter_true_of_mem hX

theorem isSide_iff_ccw {X : Finset ℝ²} (hX : InConvexPosition X) (a b : ℝ²) :
    IsSide X a b ↔ Erdos99.IsCcwHullSide X a b := by
  unfold IsSide Erdos99.IsCcwHullSide
  rw [hullVertices_eq hX]

theorem IsSide.succ_unique {X : Finset ℝ²} (hX : InConvexPosition X) {a b b' : ℝ²}
    (h : IsSide X a b) (h' : IsSide X a b') : b = b' :=
  ((isSide_iff_ccw hX a b).1 h).succ_unique ((isSide_iff_ccw hX a b').1 h')

theorem IsSide.pred_unique {X : Finset ℝ²} (hX : InConvexPosition X) {a a' b : ℝ²}
    (h : IsSide X a b) (h' : IsSide X a' b) : a = a' :=
  ((isSide_iff_ccw hX a b).1 h).pred_unique ((isSide_iff_ccw hX a' b).1 h')

theorem exists_isSide {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) (v : ℝ²)
    (hv : v ∈ X) : ∃ w, IsSide X v w := by
  have hhv := hullVertices_eq hX
  have hc := Erdos99.card_ccwHullSides (X := X) (by rw [hhv]; exact h3)
  have hinj : Set.InjOn Prod.fst (Erdos99.ccwHullSides X : Set (ℝ² × ℝ²)) := by
    intro p hp q hq h
    have hp' := Erdos99.mem_ccwHullSides.1 (Finset.mem_coe.1 hp)
    have hq' := Erdos99.mem_ccwHullSides.1 (Finset.mem_coe.1 hq)
    rw [← h] at hq'
    exact Prod.ext h (hp'.succ_unique hq')
  have himg : (Erdos99.ccwHullSides X).image Prod.fst = X := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
      exact Erdos99.mem_of_mem_hullVertices (Erdos99.mem_ccwHullSides.1 hp).1
    · exact le_of_eq (by rw [Finset.card_image_of_injOn hinj, hc, hhv])
  rw [← himg] at hv
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
  exact ⟨p.2, (isSide_iff_ccw hX _ _).2 (Erdos99.mem_ccwHullSides.1 hp)⟩

theorem isSide_polySucc {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {v : ℝ²}
    (hv : v ∈ X) : IsSide X v (polySucc X v) := by
  have h := exists_isSide hX h3 v hv
  unfold polySucc
  rw [dif_pos h]
  exact h.choose_spec

theorem polySucc_mem {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {v : ℝ²}
    (hv : v ∈ X) : polySucc X v ∈ X :=
  (isSide_polySucc hX h3 hv).2.1

theorem polySucc_injOn {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {u w : ℝ²}
    (hu : u ∈ X) (hw : w ∈ X) (h : polySucc X u = polySucc X w) : u = w := by
  have h1 := isSide_polySucc hX h3 hu
  have h2 := isSide_polySucc hX h3 hw
  rw [h] at h1
  exact h1.pred_unique hX h2

theorem polySucc_iterate_mem {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
    {v : ℝ²} (hv : v ∈ X) (i : ℕ) : (polySucc X)^[i] v ∈ X := by
  induction i with
  | zero => exact hv
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact polySucc_mem hX h3 ih

theorem iterate_cancel {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) (i : ℕ) :
    ∀ {u w : ℝ²}, u ∈ X → w ∈ X → (polySucc X)^[i] u = (polySucc X)^[i] w → u = w := by
  induction i with
  | zero => exact fun _ _ h => h
  | succ i ih =>
    intro u w hu hw h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    exact polySucc_injOn hX h3 hu hw (ih (polySucc_mem hX h3 hu) (polySucc_mem hX h3 hw) h)

theorem polySucc_periodic {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {v : ℝ²}
    (hv : v ∈ X) : v ∈ Function.periodicPts (polySucc X) := by
  have hmaps : Set.MapsTo (fun i => (polySucc X)^[i] v) (Finset.range (X.card + 1) : Set ℕ)
      (X : Set ℝ²) := fun ⦃i⦄ _ => Finset.mem_coe.2 (polySucc_iterate_mem hX h3 hv i)
  obtain ⟨i, -, j, -, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [Finset.card_range]; omega) hmaps
  have heq' : (polySucc X)^[i] v = (polySucc X)^[j] v := heq
  have key : ∀ a b : ℕ, a < b → (polySucc X)^[a] v = (polySucc X)^[b] v →
      v ∈ Function.periodicPts (polySucc X) := by
    intro a b hab h
    refine Function.mk_mem_periodicPts (n := b - a) (by omega) ?_
    have e : (polySucc X)^[b] v = (polySucc X)^[a] ((polySucc X)^[b - a] v) := by
      rw [← Function.iterate_add_apply]
      congr 1
      omega
    rw [e] at h
    exact (iterate_cancel hX h3 a hv (polySucc_iterate_mem hX h3 hv _) h).symm
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h heq'
  · exact key j i h heq'.symm

/- ### Convex position: one cycle -/

theorem det2_pos_of_isSide {X : Finset ℝ²} (hX : InConvexPosition X) {a b c : ℝ²}
    (hab : IsSide X a b) (hc : c ∈ X) (hca : c ≠ a) (hcb : c ≠ b) :
    0 < Erdos99.det2 (b - a) (c - a) := by
  rcases (hab.2.2.2 c hc).lt_or_eq with h | h
  · exact h
  · exfalso
    have hhv := hullVertices_eq hX
    exact Erdos99.hullVertices_not_collinear (X := X) (by rw [hhv]; exact hab.1)
      (by rw [hhv]; exact hab.2.1) (by rw [hhv]; exact hc) hab.2.2.1 (Ne.symm hca) (Ne.symm hcb)
      h.symm

theorem not_isSide_both {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {a b : ℝ²}
    (hab : IsSide X a b) (hba : IsSide X b a) : False := by
  obtain ⟨c, hc, hca, hcb⟩ : ∃ c ∈ X, c ≠ a ∧ c ≠ b := by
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
  have h1 := det2_pos_of_isSide hX hab hc hca hcb
  have h2 := hba.2.2.2 c hc
  have e : Erdos99.det2 (a - b) (c - b) = - Erdos99.det2 (b - a) (c - a) := by
    unfold Erdos99.det2
    simp only [PiLp.sub_apply]
    ring
  linarith

theorem det2_cramer (u w x : ℝ²) :
    Erdos99.det2 u w • x = Erdos99.det2 x w • u + Erdos99.det2 u x • w := by
  rw [Erdos99.plane_ext_iff]
  unfold Erdos99.det2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor <;> ring

/-- **One cycle.** From any corner, the walk `i ↦ (polySucc X)^[i] y` reaches every corner. -/
theorem polySucc_cycle {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {y z : ℝ²}
    (hy : y ∈ X) (hz : z ∈ X) : ∃ i, (polySucc X)^[i] y = z := by
  by_contra hno
  push Not at hno
  set f := polySucc X
  set O : Finset ℝ² := X.filter (fun w => ∃ i, f^[i] y = w)
  have hOX : O ⊆ X := Finset.filter_subset _ _
  have hyO : y ∈ O := Finset.mem_filter.2 ⟨hy, 0, rfl⟩
  have hzO : z ∉ convexHull ℝ (O : Set ℝ²) := by
    intro hzc
    have hext : z ∈ Set.extremePoints ℝ (convexHull ℝ (O : Set ℝ²)) :=
      inter_extremePoints_subset_extremePoints_of_subset
        (convexHull_mono (Finset.coe_subset.2 hOX)) ⟨hzc, hX z hz⟩
    obtain ⟨-, i, hi⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 (extremePoints_convexHull_subset hext))
    exact hno i hi
  obtain ⟨g, u, hgO, hgz⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (O.finite_toSet.isClosed_convexHull ℝ) hzO
  obtain ⟨a, haO, hamax⟩ := O.exists_max_image (fun x => g x) ⟨y, hyO⟩
  obtain ⟨haX, i, hi⟩ := Finset.mem_filter.1 haO
  have hfaO : f a ∈ O := by
    refine Finset.mem_filter.2 ⟨polySucc_mem hX h3 haX, i + 1, ?_⟩
    rw [Function.iterate_succ_apply', hi]
  have hm0 : 0 < Function.minimalPeriod f a :=
    Function.minimalPeriod_pos_of_mem_periodicPts (polySucc_periodic hX h3 haX)
  have hpa : f (f^[Function.minimalPeriod f a - 1] a) = a :=
    calc f (f^[Function.minimalPeriod f a - 1] a)
        = f^[Function.minimalPeriod f a - 1 + 1] a :=
          (Function.iterate_succ_apply' f (Function.minimalPeriod f a - 1) a).symm
      _ = f^[Function.minimalPeriod f a] a := by
          congr 1
          omega
      _ = a := Function.iterate_minimalPeriod
  set p := f^[Function.minimalPeriod f a - 1] a
  have hpX : p ∈ X := polySucc_iterate_mem hX h3 haX _
  have hpO : p ∈ O := by
    refine Finset.mem_filter.2 ⟨hpX, (Function.minimalPeriod f a - 1) + i, ?_⟩
    rw [Function.iterate_add_apply, hi]
  have hs1 : IsSide X a (f a) := isSide_polySucc hX h3 haX
  have hs2 : IsSide X p a := by
    have h : IsSide X p (f p) := isSide_polySucc hX h3 hpX
    rwa [hpa] at h
  have hpfa : p ≠ f a := by
    intro h
    rw [h] at hs2
    exact not_isSide_both hX h3 hs1 hs2
  have h1 : 0 ≤ Erdos99.det2 (f a - a) (z - a) := hs1.2.2.2 z hz
  have h2 : 0 ≤ Erdos99.det2 (a - p) (z - p) := hs2.2.2.2 z hz
  have h3' : 0 < Erdos99.det2 (f a - a) (p - a) := det2_pos_of_isSide hX hs1 hpX hs2.2.2.1 hpfa
  have e2 : Erdos99.det2 (a - p) (z - p) = Erdos99.det2 (z - a) (p - a) := by
    unfold Erdos99.det2
    simp only [PiLp.sub_apply]
    ring
  have hg : Erdos99.det2 (f a - a) (p - a) * (g z - g a) =
      Erdos99.det2 (z - a) (p - a) * (g (f a) - g a) +
        Erdos99.det2 (f a - a) (z - a) * (g p - g a) := by
    have h := congrArg (fun v => g v) (det2_cramer (f a - a) (p - a) (z - a))
    simp only [map_add, map_smul, map_sub, smul_eq_mul] at h
    linarith
  have ha1 : g (f a) ≤ g a := hamax _ hfaO
  have ha2 : g p ≤ g a := hamax _ hpO
  have hgau : g a < u := hgO a (subset_convexHull ℝ _ (Finset.mem_coe.2 haO))
  have hα : 0 ≤ Erdos99.det2 (z - a) (p - a) := h2.trans_eq e2
  nlinarith [mul_nonneg hα (sub_nonneg.2 ha1), mul_nonneg h1 (sub_nonneg.2 ha2),
    mul_pos h3' (sub_pos.2 (hgau.trans hgz))]

theorem polySucc_minimalPeriod {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
    {y : ℝ²} (hy : y ∈ X) : Function.minimalPeriod (polySucc X) y = X.card := by
  have hm0 : 0 < Function.minimalPeriod (polySucc X) y :=
    Function.minimalPeriod_pos_of_mem_periodicPts (polySucc_periodic hX h3 hy)
  apply le_antisymm
  · have hmaps : Set.MapsTo (fun i => (polySucc X)^[i] y)
        (Finset.range (Function.minimalPeriod (polySucc X) y) : Set ℕ) (X : Set ℝ²) :=
      fun ⦃i⦄ _ => Finset.mem_coe.2 (polySucc_iterate_mem hX h3 hy i)
    have hinj : Set.InjOn (fun i => (polySucc X)^[i] y)
        (Finset.range (Function.minimalPeriod (polySucc X) y) : Set ℕ) := by
      intro i hi j hj h
      exact Function.iterate_injOn_Iio_minimalPeriod
        (Finset.mem_range.1 (Finset.mem_coe.1 hi)) (Finset.mem_range.1 (Finset.mem_coe.1 hj)) h
    have h := Finset.card_le_card_of_injOn _ hmaps hinj
    rwa [Finset.card_range] at h
  · have hsub : X ⊆ (Finset.range (Function.minimalPeriod (polySucc X) y)).image
        (fun i => (polySucc X)^[i] y) := by
      intro z hz
      obtain ⟨i, hi⟩ := polySucc_cycle hX h3 hy hz
      refine Finset.mem_image.2 ⟨i % Function.minimalPeriod (polySucc X) y,
        Finset.mem_range.2 (Nat.mod_lt _ hm0), ?_⟩
      rw [Function.iterate_mod_minimalPeriod_eq]
      exact hi
    calc X.card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_image_le
      _ = _ := Finset.card_range _

theorem iterate_card {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {y : ℝ²}
    (hy : y ∈ X) : (polySucc X)^[X.card] y = y := by
  rw [← polySucc_minimalPeriod hX h3 hy]
  exact Function.iterate_minimalPeriod

/- ### The walk: distances and the sides near a corner -/

theorem dist_iterate_le {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
    (hunit : ∀ a b, IsSide X a b → dist a b = 1) {v : ℝ²} (hv : v ∈ X) (i n : ℕ) :
    dist ((polySucc X)^[i] v) ((polySucc X)^[i + n] v) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem := polySucc_iterate_mem hX h3 hv (i + n)
    have hstep : dist ((polySucc X)^[i + n] v) ((polySucc X)^[i + (n + 1)] v) = 1 := by
      rw [show i + (n + 1) = (i + n) + 1 by omega, Function.iterate_succ_apply']
      exact hunit _ _ (isSide_polySucc hX h3 hmem)
    have htri := dist_triangle ((polySucc X)^[i] v) ((polySucc X)^[i + n] v)
      ((polySucc X)^[i + (n + 1)] v)
    push_cast
    linarith

theorem dist_walk_le {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
    (hunit : ∀ a b, IsSide X a b → dist a b = 1) {v : ℝ²} (hv : v ∈ X) (j l : ℕ)
    (hl : l ≤ 2 * j) : dist ((polySucc X)^[l] v) ((polySucc X)^[j] v) ≤ j := by
  rcases le_total l j with h | h
  · have hd := dist_iterate_le hX h3 hunit hv l (j - l)
    rw [show l + (j - l) = j by omega] at hd
    have hc : ((j - l : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j l
    linarith
  · have hd := dist_iterate_le hX h3 hunit hv j (l - j)
    rw [show j + (l - j) = l by omega, dist_comm] at hd
    have hc : ((l - j : ℕ) : ℝ) ≤ j := by exact_mod_cast (show l - j ≤ j by omega)
    linarith

/-- **The sides near a corner.** For `2j ≤ |X|`, there are `2j` distinct sides with both ends
within distance `j` of the corner `y` (the walk from `j` steps before `y` to `j` steps after). -/
theorem walk_sides {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
    (hunit : ∀ a b, IsSide X a b → dist a b = 1) {y : ℝ²} (hy : y ∈ X) (j : ℕ)
    (hj : 2 * j ≤ X.card) :
    ∃ W : Finset (Sym2 ℝ²), W.card = 2 * j ∧
      ∀ e ∈ W, ∃ a b, e = s(a, b) ∧ IsSide X a b ∧ dist a y ≤ j ∧ dist b y ≤ j := by
  set f := polySucc X with hf
  set y' := f^[X.card - j] y with hy'def
  have hy' : y' ∈ X := polySucc_iterate_mem hX h3 hy _
  have hyy : f^[j] y' = y := by
    rw [hy'def, ← Function.iterate_add_apply, show j + (X.card - j) = X.card by omega]
    exact iterate_card hX h3 hy
  have hmp := polySucc_minimalPeriod hX h3 hy'
  refine ⟨(Finset.range (2 * j)).image (fun i => s(f^[i] y', f^[i + 1] y')), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi m hm h
    have hi' : i < X.card := by
      have := Finset.mem_range.1 (Finset.mem_coe.1 hi)
      omega
    have hm' : m < X.card := by
      have := Finset.mem_range.1 (Finset.mem_coe.1 hm)
      omega
    rcases Sym2.eq_iff.1 h with ⟨e1, -⟩ | ⟨e1, e2⟩
    · have hi'' : i ∈ Set.Iio (Function.minimalPeriod f y') := by
        rw [Set.mem_Iio, hmp]
        exact hi'
      have hm'' : m ∈ Set.Iio (Function.minimalPeriod f y') := by
        rw [Set.mem_Iio, hmp]
        exact hm'
      exact Function.iterate_injOn_Iio_minimalPeriod hi'' hm'' e1
    · exfalso
      have hu : f^[m] y' ∈ X := polySucc_iterate_mem hX h3 hy' m
      have hfu : f^[i] y' = f (f^[m] y') :=
        calc f^[i] y' = f^[m + 1] y' := e1
          _ = f (f^[m] y') := Function.iterate_succ_apply' f m y'
      have hffu : f (f (f^[m] y')) = f^[m] y' :=
        calc f (f (f^[m] y')) = f (f^[i] y') := by rw [hfu]
          _ = f^[i + 1] y' := (Function.iterate_succ_apply' f i y').symm
          _ = f^[m] y' := e2
      have hs1 := isSide_polySucc hX h3 hu
      have hs2 := isSide_polySucc hX h3 (polySucc_mem hX h3 hu)
      rw [← hf, hffu] at hs2
      exact not_isSide_both hX h3 hs1 hs2
  · intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
    have hi' := Finset.mem_range.1 hi
    refine ⟨f^[i] y', f^[i + 1] y', rfl, ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply']
      exact isSide_polySucc hX h3 (polySucc_iterate_mem hX h3 hy' i)
    · rw [← hyy]
      exact dist_walk_le hX h3 hunit hy' j i (by omega)
    · rw [← hyy]
      exact dist_walk_le hX h3 hunit hy' j (i + 1) (by omega)

/-- Every corner is within distance `|X|/2` of every other corner. -/
theorem two_mul_dist_le_card {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
    (hunit : ∀ a b, IsSide X a b → dist a b = 1) {y z : ℝ²} (hy : y ∈ X) (hz : z ∈ X) :
    2 * dist z y ≤ X.card := by
  obtain ⟨i, hi⟩ := polySucc_cycle hX h3 hy hz
  have hmp := polySucc_minimalPeriod hX h3 hy
  have hk0 : 0 < X.card := by omega
  have hi' : (polySucc X)^[i % X.card] y = z := by
    rw [← hmp, Function.iterate_mod_minimalPeriod_eq]
    exact hi
  have hlt : i % X.card < X.card := Nat.mod_lt _ hk0
  have d1 := dist_iterate_le hX h3 hunit hy 0 (i % X.card)
  rw [zero_add, Function.iterate_zero_apply, hi'] at d1
  have d2 := dist_iterate_le hX h3 hunit hy (i % X.card) (X.card - i % X.card)
  rw [show i % X.card + (X.card - i % X.card) = X.card by omega, iterate_card hX h3 hy, hi'] at d2
  rw [Nat.cast_sub hlt.le] at d2
  rw [dist_comm] at d1
  linarith

theorem exists_two_sides_at {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
    {y : ℝ²} (hy : y ∈ X) : ∃ a b, IsSide X y a ∧ IsSide X b y ∧ a ≠ b := by
  have hm0 : 0 < Function.minimalPeriod (polySucc X) y :=
    Function.minimalPeriod_pos_of_mem_periodicPts (polySucc_periodic hX h3 hy)
  have hpa : polySucc X ((polySucc X)^[Function.minimalPeriod (polySucc X) y - 1] y) = y :=
    calc polySucc X ((polySucc X)^[Function.minimalPeriod (polySucc X) y - 1] y)
        = (polySucc X)^[Function.minimalPeriod (polySucc X) y - 1 + 1] y :=
          (Function.iterate_succ_apply' (polySucc X) _ y).symm
      _ = (polySucc X)^[Function.minimalPeriod (polySucc X) y] y := by
          congr 1
          omega
      _ = y := Function.iterate_minimalPeriod
  have hb := isSide_polySucc hX h3 (polySucc_iterate_mem hX h3 hy
    (Function.minimalPeriod (polySucc X) y - 1))
  rw [hpa] at hb
  refine ⟨polySucc X y, _, isSide_polySucc hX h3 hy, hb, fun h => ?_⟩
  rw [← h] at hb
  exact not_isSide_both hX h3 (isSide_polySucc hX h3 hy) hb

/- ### Bounded faces of the core graph -/

/-- The corners of a face polygon `P ⊆ ℂ`, pulled back to `ℝ²`. -/
noncomputable def cornersR (P : Finset ℂ) : Finset ℝ² := P.image Erdos99.toC.symm

theorem mem_cornersR (P : Finset ℂ) (x : ℝ²) : x ∈ cornersR P ↔ Erdos99.toC x ∈ P := by
  unfold cornersR
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hz
  · intro h
    exact ⟨Erdos99.toC x, h, LinearIsometryEquiv.symm_apply_apply _ x⟩

theorem card_cornersR (P : Finset ℂ) : (cornersR P).card = P.card :=
  Finset.card_image_of_injective _ Erdos99.toC.symm.injective

theorem IsFacePolygon.cornersR_subset_core {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) : cornersR P ⊆ core A := by
  intro x hx
  have h := hP.1 ((mem_cornersR P x).1 hx)
  rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply] at h
  exact h

theorem IsFacePolygon.inConvexPosition {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) : InConvexPosition (cornersR P) := by
  intro x hx
  have hc : Erdos99.cVerts (cornersR P) = P := Erdos99.cVerts_image_symm P
  have h := Erdos99.mem_hullVertices_of_isHV hx
    (by rw [hc]; exact hP.2.1 _ ((mem_cornersR P x).1 hx))
  exact (Finset.mem_filter.1 h).2

theorem isSide_iff_isCSide (P : Finset ℂ) (v w : ℝ²) :
    IsSide (cornersR P) v w ↔ Erdos99.IsCSide P (Erdos99.toC v) (Erdos99.toC w) := by
  unfold IsSide Erdos99.IsCSide
  rw [mem_cornersR, mem_cornersR]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hn : 0 < Complex.normSq (Erdos99.toC w - Erdos99.toC v) :=
      Complex.normSq_pos.2 (sub_ne_zero.2 (fun h => h3 (Erdos99.toC.injective h).symm))
    refine ⟨h1, h2, fun h => h3 (Erdos99.toC.injective h), fun c hc => ?_⟩
    have hc' : Erdos99.toC.symm c ∈ cornersR P := by
      rw [mem_cornersR, LinearIsometryEquiv.apply_symm_apply]
      exact hc
    have h5 := Erdos99.im_wc_toC v w (Erdos99.toC.symm c)
    rw [LinearIsometryEquiv.apply_symm_apply] at h5
    rw [h5]
    exact div_nonneg (h4 _ hc') hn.le
  · rintro ⟨h1, h2, h3, h4⟩
    have hn : 0 < Complex.normSq (Erdos99.toC w - Erdos99.toC v) :=
      Complex.normSq_pos.2 (sub_ne_zero.2 (Ne.symm h3))
    refine ⟨h1, h2, fun h => h3 (by rw [h]), fun y hy => ?_⟩
    have h5 := h4 _ ((mem_cornersR P y).1 hy)
    rw [Erdos99.im_wc_toC] at h5
    exact (div_nonneg_iff.1 h5).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 hn))

theorem mk_mem_cSides_of_isSide {P : Finset ℂ} {v w : ℝ²} (h : IsSide (cornersR P) v w) :
    s(Erdos99.toC v, Erdos99.toC w) ∈ Erdos99.cSides P := by
  have hs := (isSide_iff_isCSide P v w).1 h
  exact Finset.mem_image.2 ⟨(Erdos99.toC v, Erdos99.toC w),
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hs.1, hs.2.1⟩, hs⟩, rfl⟩

theorem IsFacePolygon.isSide_unit {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (v w : ℝ²) (h : IsSide (cornersR P) v w) : dist v w = 1 := by
  have h1 := (hP.side_unit _ _ (mk_mem_cSides_of_isSide h)).2.2.2
  rwa [Erdos99.dist_toC] at h1

theorem IsFacePolygon.three_le_card {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) :
    3 ≤ (cornersR P).card := by
  rw [card_cornersR]
  have := hP.four_le_card hsep htf hF hb
  omega

/-- **The walk edges near a corner are distinct.** For a corner `y` of a bounded face, `2j ≤ |P|`,
and a set `S` holding every core point within distance `j` of `y`: `a_F(S) ≥ 2j`. -/
theorem IsFacePolygon.walk_sidesIn {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F)
    {y : ℝ²} (hy : Erdos99.toC y ∈ P) (j : ℕ) (hj : 2 * j ≤ P.card) (S : Finset ℝ²)
    (hS : ∀ x ∈ core A, dist x y ≤ j → x ∈ S) :
    2 * j ≤ (sidesIn P S).card := by
  have hX := hP.inConvexPosition
  have h3 := hP.three_le_card hsep htf hF hb
  have hunit : ∀ a b, IsSide (cornersR P) a b → dist a b = 1 := hP.isSide_unit
  have hyX : y ∈ cornersR P := (mem_cornersR P y).2 hy
  obtain ⟨W, hWc, hW⟩ := walk_sides hX h3 hunit hyX j (by rw [card_cornersR]; exact hj)
  have hsub : W.image (Sym2.map Erdos99.toC) ⊆ sidesIn P S := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
    obtain ⟨a, b, rfl, hab, hay, hby⟩ := hW e' he'
    rw [Sym2.map_mk]
    unfold sidesIn
    refine Finset.mem_filter.2 ⟨mk_mem_cSides_of_isSide hab, fun z hz => ?_⟩
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · rw [LinearIsometryEquiv.symm_apply_apply]
      exact hS a (hP.cornersR_subset_core hab.1) hay
    · rw [LinearIsometryEquiv.symm_apply_apply]
      exact hS b (hP.cornersR_subset_core hab.2.1) hby
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (Sym2.map.injective Erdos99.toC.injective), hWc] at hc
  exact hc

theorem IsFacePolygon.two_mul_dist_le_card {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F)
    {y z : ℝ²} (hy : Erdos99.toC y ∈ P) (hz : Erdos99.toC z ∈ P) :
    2 * dist z y ≤ P.card := by
  rw [← card_cornersR]
  exact _root_.Erdos99Lean.two_mul_dist_le_card hP.inConvexPosition
    (hP.three_le_card hsep htf hF hb) hP.isSide_unit ((mem_cornersR P y).2 hy)
    ((mem_cornersR P z).2 hz)

/-- **The polygon form in our words** (`SCOPE:§2.4`, §2.3): a bounded face `F` of the core's unit
graph of a set in normal form has a corner set `X` of core points of `ℝ²`, in convex position, with
at least 4 points; `F` is the interior of the convex hull of `toC '' X`; `F` has `|X|` boundary
edges; every side of `X` is a unit pair of `A`; each corner has a next and a previous corner. -/
theorem IsNormalForm.exists_corners {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) :
    ∃ X : Finset ℝ², X ⊆ core A ∧ InConvexPosition X ∧ 4 ≤ X.card ∧
      F = interior (convexHull ℝ (Erdos99.toC '' (X : Set ℝ²))) ∧
      (EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) F).card = X.card ∧
      (∀ a b, IsSide X a b → s(a, b) ∈ unitEdges A) ∧
      ∀ y ∈ X, ∃ a b, IsSide X y a ∧ IsSide X b y ∧ a ≠ b := by
  obtain ⟨P, hP⟩ := hA.exists_facePolygon hsep hF hb
  have himg : Erdos99.toC '' ((cornersR P : Finset ℝ²) : Set ℝ²) = (P : Set ℂ) := by
    unfold cornersR
    rw [Finset.coe_image, Set.image_image]
    simp only [LinearIsometryEquiv.apply_symm_apply, Set.image_id']
  have h3 := hP.three_le_card hsep htf hF hb
  refine ⟨cornersR P, hP.cornersR_subset_core, hP.inConvexPosition, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_cornersR]
    exact hP.four_le_card hsep htf hF hb
  · rw [himg]
    exact hP.2.2.1
  · rw [card_cornersR]
    exact hP.card_bdryEdges hF
  · intro a b hab
    rw [mk_mem_unitEdges]
    exact ⟨core_subset A (hP.cornersR_subset_core hab.1),
      core_subset A (hP.cornersR_subset_core hab.2.1), hP.isSide_unit a b hab⟩
  · intro y hy
    exact exists_two_sides_at hP.inConvexPosition h3 hy

end Erdos99Lean
