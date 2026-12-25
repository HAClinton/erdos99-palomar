module

public import Erdos99Lean.Walk
public import Erdos99Lean.Separation

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3: every component meets `T`, nesting, the outer walk of a component

Workspace file `data/erdos-99/lean/Erdos99Lean/OuterWalk.lean` (stage 3, sixth push, 2026-12-04).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

Uses, from the Factory Droid chain (`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`,
Apache-2.0; their `NOTICE` credits N. Stewart's Erdos-99-Partial, Apache-2.0), vendored unchanged in
`data/erdos-99/lean/vendor/factory/`: the plane-graph layer of `Reduction.Core01`
(`EstablishedExternalResults.IsPlaneGraph`, `drawing`, `faces`, `edgeSeg_mk`, `mem_faces_iff`,
`isOpen_face`, `reach_symm`) and, from `Reduction.Core03`, `Erdos99.cVerts`, `Erdos99.cUnitEdges`,
`Erdos99.toC`, `Erdos99.mem_cVerts`, `Erdos99.cUnitEdges_isPlaneGraph` and
`Erdos99.boundedFace_subset_hull` (a bounded face lies in the convex hull of the vertices). None is
stated with `Core01`'s redefined `Erdos99.IsOptimal`, and none is one of the 30 trap declarations of
`Core03`. The argument that every component meets `T` is reviewer sk39's (push 5's review); nesting
follows sk39's route through push 4's T0 (`diamPoint_not_mem_interior_convexHull`).

## Setting and words

`A` is a finite set with minimum distance at least 1; `C = core A`, `T = diamPoints A`; `G[S]` is the
unit graph on `S` drawn in `ℂ` through `Erdos99.toC`; `G = G[C]`; a component of `G` is
`K = unitComp C p` for `p ∈ C`. `Walk.lean` gives the rotation system and the face-tracing map σ on
darts.

* `uDarts S`, `uSucc S`, `uLeft S d`: the darts of `G[S]`, its σ, and the left face of a dart in `G[S]`.
* `walkOf S d`: the face walk of `G[S]` through the dart `d`, its σ-orbit; its length is its number
  of darts (each dart is one unit step).
* `halfPlane T c`: the open half-plane beyond `T`, away from `c`.

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `SCOPE:§2.2`, first sentence, **nesting** (no component of G lies in a bounded face of another), for
  every pinned set with minimum distance at least 1 (`IsPinned.nesting`), so for every set in normal
  form (`IsNormalForm.nesting`, the row's class). With push 4's frontier and push 3's cycle this
  completes the row in Lean for bounded faces; this file adds one walk per face of `G[K]`, bounded or
  not (`unitComp_one_walk_per_face`).
* The missing step of `WALLS2:Z2′` (i), `KCOUNT:K′` (a), `WALLS2:Z2` on the outer face and `WALLS2:Z3`'s
  case F = O: the outer walk `W_K` of each component through a diametral point `t`, and the walk-length
  bound `2|y - t| ≤ len W_K` (`IsPinned.exists_outerWalk`, `IsNormalForm.exists_outerWalk`). The rows
  themselves (the depth bounds) are not stated here: PARTLY.
* sk39's lemma that every component of G meets T (unreviewed prose until now):
  `IsPinned.exists_diamPoint_mem_unitComp`.

## Theorems, in plain words

The walk-length lemma (any plane graph whose edges have length 1):
* `two_mul_dist_le_card_orbit`, `two_mul_dist_le_card_orbit'`: a point `y` on a dart of a walk and the
  head (or tail) `z` of any dart of the same walk have `2|y - z| ≤ len W` (both arcs are chains of unit
  steps).
A window of the walk (optional item 6a, push 3's `walk_sidesIn` for a walk):
* `dist_iterate_fwd`, `dist_iterate_bwd`: `k` steps forward (backward) along a walk move at most `k`.
* `card_orbitIn_eq_minimalPeriod`: the length of a walk is the minimal period of σ at its darts.
* `exists_window`: **for a dart `d` with tail `z` and `2j ≤ len W`, the walk `W` of `d` holds `2j` distinct
  darts (the `j` before `d` and the `j` from `d` on) whose ends all lie within distance `j` of `z`**.
Walk lengths are edge-side lengths:
* `filter_darts_eq_pair`, `pair_ne_swap`, `card_darts`: an edge has two darts; there are `2|E|` darts.
* `card_darts_leftFace`: **push 5's edge-side length `sideLen f` is the number of darts with left face
  `f`**, the total length of the walks of `f`.
* `orbitIn_eq_filter`, `card_orbitIn_eq_sideLen`: in a connected plane graph with an edge, the walk of a
  dart is all darts with its left face, and its length is `sideLen` of that face.
* `faceSucc_of_leaf`: **the full turn**: at a vertex `v` of degree 1 with neighbour `w`,
  `σ (w → v) = (v → w)`.
Components of `G[S]`:
* `mk_mem_cUnitEdges'`, `cUnitEdges_dist`: the edges of `G[S]` in `ℂ` words; they have length 1.
* `mem_cUnitEdges_comp`, `nbrs_comp`: a vertex of a component `K` has the same edges and neighbours in
  `G[K]` as in `G[S]`.
* `uSucc_comp`, `iterate_uSucc_comp`: **the rotation is local**: σ of `G[K]` is σ of `G[S]` on the darts
  of `K`.
* `reach_comp`, `numComps_unitComp`: `G[K]` is connected (one component).
* `unitComp_one_walk_per_face`: **one walk per face of `G[K]`** (step 2 applied to a component).
Every component meets `T`:
* `IsPinned.exists_diamPoint_mem_unitComp`, `IsNormalForm.exists_diamPoint_mem_unitComp`: **for a pinned
  `A` (in particular in normal form) every component of `G` contains a diametral point** (move the
  component rigidly: no unit pair leaves it, and the motion fixes `T`).
Nesting:
* `diamPoint_not_mem_boundedFace`: for `S ⊆ A` with minimum distance at least 1, **no diametral point of
  `A` lies in a bounded face of `G[S]`** (a bounded face is open and lies in `conv A`; T0).
* `IsPinned.nesting`, `IsNormalForm.nesting`: **no component of `G` lies in a bounded face of another**
  (nor of itself): the drawing of `G[K]` is not inside any bounded face of `G[K']`.
The half-plane beyond a diametral point:
* `dist_lt_of_mem_halfPlane`, `convex_halfPlane`, `mem_halfPlane_ray`, `not_isBounded_halfPlane`,
  `exists_mem_halfPlane_near`: the open half-plane beyond `T` away from `c` is farther from `c` than `T`,
  convex, unbounded, and has points at every distance from `T`.
* `drawing_subset_closedBall`, `halfPlane_subset_outerFace`: the drawing lies in a closed disc when its
  vertices do; so the half-plane beyond a diametral point lies in the outer face of `G[S]`.
The outer walk:
* `exists_outerDart`: at a diametral point `t ∈ S` with a unit neighbour in `S`, some dart `u → t` of
  `G[S]` has the outer face of `G[S]` on its left.
* `uLeft_comp_of_outer`: a dart of `K` with the outer face of `G[S]` on its left has the outer face of
  `G[K]` on its left in `G[K]`.
* `IsPinned.exists_outerWalk`, `IsNormalForm.exists_outerWalk`: **for every component `K` of `G`: a
  diametral point `t ∈ K` and a dart `d0 = (u → t)` with left face `O(G)`; its walk `W_K` (the same in
  `G` and in `G[K]`) is exactly the darts of `K` with left face `O(G[K])` in `G[K]`, and exactly those
  with left face `O(G)` in `G`; and every point `y` on `W_K` has `2|y - t| ≤ len W_K`**.

A component always has an edge here: a core point is in a unit pair, and its partner is in the same
component, so no component without a walk occurs.

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean


/- ### The walk-length lemma (any plane graph with unit edges) -/

/-- **Walk length.** In a plane graph whose edges have length 1, let `y` lie on the dart `d` and let
`e` be a dart on the walk (σ-orbit) of `d`. Both arcs of the walk from `y` to the head of `e` are
chains of unit steps, so `2|y - e.2|` is at most the number of darts of the walk. -/
theorem two_mul_dist_le_card_orbit {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hunit : ∀ a b : ℂ, s(a, b) ∈ E → dist a b = 1) {d e : ℂ × ℂ} (hd : d ∈ darts V E)
    (he : Reach (faceSucc V E) d e) {y : ℂ} (hy : y ∈ segment ℝ d.1 d.2) :
    2 * dist y e.2 ≤ ((orbitIn (faceSucc V E) (darts V E) d).card : ℝ) := by
  obtain ⟨m0, hm0, hm0d⟩ := exists_period (faceSucc_mapsTo hP) (faceSucc_injOn hP) hd
  have hper : d ∈ Function.periodicPts (faceSucc V E) := Function.mk_mem_periodicPts hm0 hm0d
  have hLpos : 0 < Function.minimalPeriod (faceSucc V E) d :=
    Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hLd : (faceSucc V E)^[Function.minimalPeriod (faceSucc V E) d] d = d :=
    Function.iterate_minimalPeriod
  have hD : ∀ k, (faceSucc V E)^[k] d ∈ darts V E := fun k => (faceSucc_mapsTo hP).iterate k hd
  have hfst : ∀ k, ((faceSucc V E)^[k + 1] d).1 = ((faceSucc V E)^[k] d).2 := by
    intro k
    rw [Function.iterate_succ_apply']
    exact faceSucc_fst V E _
  have hstep : ∀ k, dist ((faceSucc V E)^[k] d).2 ((faceSucc V E)^[k + 1] d).2 = 1 := by
    intro k
    rw [← hfst k]
    exact hunit _ _ ((mem_darts hP).1 (hD (k + 1)))
  have hfwd : ∀ k : ℕ, dist y ((faceSucc V E)^[k] d).2 ≤ dist y d.2 + k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := dist_triangle y ((faceSucc V E)^[k] d).2 ((faceSucc V E)^[k + 1] d).2
      rw [hstep k] at this
      push_cast
      linarith
  have hbwd : ∀ i k : ℕ, k + i + 1 = Function.minimalPeriod (faceSucc V E) d →
      dist y ((faceSucc V E)^[k] d).2 ≤ dist y d.1 + i := by
    intro i
    induction i with
    | zero =>
      intro k hk
      have h2 : k + 1 = Function.minimalPeriod (faceSucc V E) d := by omega
      rw [← hfst k, h2, hLd]
      simp
    | succ i ih =>
      intro k hk
      have h1 := ih (k + 1) (by omega)
      have := dist_triangle y ((faceSucc V E)^[k + 1] d).2 ((faceSucc V E)^[k] d).2
      rw [dist_comm ((faceSucc V E)^[k + 1] d).2, hstep k] at this
      push_cast
      linarith
  obtain ⟨n, rfl⟩ := he
  have hmL : n % Function.minimalPeriod (faceSucc V E) d < Function.minimalPeriod (faceSucc V E) d :=
    Nat.mod_lt _ hLpos
  have hme : (faceSucc V E)^[n % Function.minimalPeriod (faceSucc V E) d] d = (faceSucc V E)^[n] d :=
    Function.iterate_mod_minimalPeriod_eq
  rw [← hme]
  have h1 := hfwd (n % Function.minimalPeriod (faceSucc V E) d)
  have h2 := hbwd (Function.minimalPeriod (faceSucc V E) d - 1 -
    n % Function.minimalPeriod (faceSucc V E) d) (n % Function.minimalPeriod (faceSucc V E) d)
    (by omega)
  have h3 : dist d.1 y + dist y d.2 = 1 := by
    rw [dist_add_dist_of_mem_segment hy]
    exact hunit _ _ ((mem_darts hP).1 hd)
  have hcard : Function.minimalPeriod (faceSucc V E) d ≤
      (orbitIn (faceSucc V E) (darts V E) d).card := by
    have := Finset.card_le_card_of_injOn (s := Finset.range (Function.minimalPeriod (faceSucc V E) d))
      (t := orbitIn (faceSucc V E) (darts V E) d) (fun k => (faceSucc V E)^[k] d)
      (by
        intro k _
        exact mem_orbitIn.2 ⟨hD k, k, rfl⟩)
      (by
        rw [Finset.coe_range]
        exact Function.iterate_injOn_Iio_minimalPeriod)
    rwa [Finset.card_range] at this
  have hcard' : (Function.minimalPeriod (faceSucc V E) d : ℝ) ≤
      ((orbitIn (faceSucc V E) (darts V E) d).card : ℝ) := by exact_mod_cast hcard
  have hLm : ((Function.minimalPeriod (faceSucc V E) d - 1 -
      n % Function.minimalPeriod (faceSucc V E) d : ℕ) : ℝ) +
      ((n % Function.minimalPeriod (faceSucc V E) d : ℕ) : ℝ) + 1 =
      (Function.minimalPeriod (faceSucc V E) d : ℝ) := by
    exact_mod_cast (show Function.minimalPeriod (faceSucc V E) d - 1 -
      n % Function.minimalPeriod (faceSucc V E) d + n % Function.minimalPeriod (faceSucc V E) d + 1 =
      Function.minimalPeriod (faceSucc V E) d by omega)
  rw [dist_comm d.1 y] at h3
  linarith

/-- **Walk length, any vertex.** The same bound for `z` the tail or the head of a dart `e` on the walk
of `d`: `2|y - z| ≤ len W`. -/
theorem two_mul_dist_le_card_orbit' {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hunit : ∀ a b : ℂ, s(a, b) ∈ E → dist a b = 1) {d e : ℂ × ℂ} (hd : d ∈ darts V E)
    (he : Reach (faceSucc V E) d e) {y : ℂ} (hy : y ∈ segment ℝ d.1 d.2) {z : ℂ}
    (hz : z = e.1 ∨ z = e.2) :
    2 * dist y z ≤ ((orbitIn (faceSucc V E) (darts V E) d).card : ℝ) := by
  rcases hz with rfl | rfl
  · obtain ⟨n, rfl⟩ := he
    obtain ⟨m0, hm0, hm0d⟩ := exists_period (faceSucc_mapsTo hP) (faceSucc_injOn hP) hd
    have hpred : (faceSucc V E)^[n + m0 - 1 + 1] d = (faceSucc V E)^[n] d := by
      rw [show n + m0 - 1 + 1 = n + m0 by omega, Function.iterate_add_apply, hm0d]
    have h1 : ((faceSucc V E)^[n] d).1 = ((faceSucc V E)^[n + m0 - 1] d).2 := by
      rw [← hpred, Function.iterate_succ_apply']
      rfl
    rw [h1]
    exact two_mul_dist_le_card_orbit hP hunit hd ⟨_, rfl⟩ hy
  · exact two_mul_dist_le_card_orbit hP hunit hd he hy

/- ### 6a: a window of the walk -/

/-- Forward along the walk: the head of the `k`-th dart after `d` is within `k` unit steps of `d.2`. -/
theorem dist_iterate_fwd {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hunit : ∀ a b : ℂ, s(a, b) ∈ E → dist a b = 1) {d : ℂ × ℂ} (hd : d ∈ darts V E) (y : ℂ)
    (k : ℕ) : dist y ((faceSucc V E)^[k] d).2 ≤ dist y d.2 + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ((faceSucc V E)^[k + 1] d).1 = ((faceSucc V E)^[k] d).2 := by
      rw [Function.iterate_succ_apply']
      exact faceSucc_fst V E _
    have h2 := hunit _ _ ((mem_darts hP).1 ((faceSucc_mapsTo hP).iterate (k + 1) hd))
    rw [h1] at h2
    have := dist_triangle y ((faceSucc V E)^[k] d).2 ((faceSucc V E)^[k + 1] d).2
    push_cast
    linarith

/-- Backward along the walk: the head of the dart `i + 1` steps before `d` (counted around the
walk) is within `i` unit steps of `d.1`. -/
theorem dist_iterate_bwd {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hunit : ∀ a b : ℂ, s(a, b) ∈ E → dist a b = 1) {d : ℂ × ℂ} (hd : d ∈ darts V E) (y : ℂ) :
    ∀ i k : ℕ, k + i + 1 = Function.minimalPeriod (faceSucc V E) d →
      dist y ((faceSucc V E)^[k] d).2 ≤ dist y d.1 + i := by
  have hLd : (faceSucc V E)^[Function.minimalPeriod (faceSucc V E) d] d = d :=
    Function.iterate_minimalPeriod
  have hfst : ∀ k, ((faceSucc V E)^[k + 1] d).1 = ((faceSucc V E)^[k] d).2 := by
    intro k
    rw [Function.iterate_succ_apply']
    exact faceSucc_fst V E _
  intro i
  induction i with
  | zero =>
    intro k hk
    have h2 : k + 1 = Function.minimalPeriod (faceSucc V E) d := by omega
    rw [← hfst k, h2, hLd]
    simp
  | succ i ih =>
    intro k hk
    have h1 := ih (k + 1) (by omega)
    have h2 := hunit _ _ ((mem_darts hP).1 ((faceSucc_mapsTo hP).iterate (k + 1) hd))
    rw [hfst k] at h2
    have := dist_triangle y ((faceSucc V E)^[k + 1] d).2 ((faceSucc V E)^[k] d).2
    rw [dist_comm ((faceSucc V E)^[k + 1] d).2] at this
    push_cast
    linarith

/-- The length of a walk is the minimal period of σ at any of its darts. -/
theorem card_orbitIn_eq_minimalPeriod {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) {d : ℂ × ℂ} (hd : d ∈ darts V E) :
    (orbitIn (faceSucc V E) (darts V E) d).card = Function.minimalPeriod (faceSucc V E) d := by
  obtain ⟨m0, hm0, hm0d⟩ := exists_period (faceSucc_mapsTo hP) (faceSucc_injOn hP) hd
  have hLpos : 0 < Function.minimalPeriod (faceSucc V E) d :=
    Function.minimalPeriod_pos_of_mem_periodicPts (Function.mk_mem_periodicPts hm0 hm0d)
  have hD : ∀ k, (faceSucc V E)^[k] d ∈ darts V E := fun k => (faceSucc_mapsTo hP).iterate k hd
  apply le_antisymm
  · have hsub : orbitIn (faceSucc V E) (darts V E) d ⊆
        (Finset.range (Function.minimalPeriod (faceSucc V E) d)).image
          (fun k => (faceSucc V E)^[k] d) := by
      intro e he
      obtain ⟨-, n, rfl⟩ := mem_orbitIn.1 he
      exact Finset.mem_image.2 ⟨n % Function.minimalPeriod (faceSucc V E) d,
        Finset.mem_range.2 (Nat.mod_lt _ hLpos), Function.iterate_mod_minimalPeriod_eq⟩
    calc (orbitIn (faceSucc V E) (darts V E) d).card
        ≤ ((Finset.range (Function.minimalPeriod (faceSucc V E) d)).image
          (fun k => (faceSucc V E)^[k] d)).card := Finset.card_le_card hsub
      _ ≤ (Finset.range (Function.minimalPeriod (faceSucc V E) d)).card := Finset.card_image_le
      _ = Function.minimalPeriod (faceSucc V E) d := Finset.card_range _
  · have := Finset.card_le_card_of_injOn (s := Finset.range (Function.minimalPeriod (faceSucc V E) d))
      (t := orbitIn (faceSucc V E) (darts V E) d) (fun k => (faceSucc V E)^[k] d)
      (by
        intro k _
        exact mem_orbitIn.2 ⟨hD k, k, rfl⟩)
      (by
        rw [Finset.coe_range]
        exact Function.iterate_injOn_Iio_minimalPeriod)
    rwa [Finset.card_range] at this

/-- **6a, a window of the walk** (push 3's `walk_sidesIn` for a walk instead of a polygon). In a plane
graph with unit edges, let `z = d.1` be the tail of a dart `d` and `2j ≤ len W`, `W` the walk of `d`.
The `2j` darts of `W` centred at `z` (the `j` darts before `d` and the `j` darts from `d` on) are
distinct, and both ends of each lie within distance `j` of `z`. -/
theorem exists_window {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hunit : ∀ a b : ℂ, s(a, b) ∈ E → dist a b = 1) {d : ℂ × ℂ} (hd : d ∈ darts V E) {j : ℕ}
    (hj : 2 * j ≤ (orbitIn (faceSucc V E) (darts V E) d).card) :
    ∃ W ⊆ orbitIn (faceSucc V E) (darts V E) d, W.card = 2 * j ∧
      ∀ e ∈ W, dist d.1 e.1 ≤ j ∧ dist d.1 e.2 ≤ j := by
  rw [card_orbitIn_eq_minimalPeriod hP hd] at hj
  have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := faceSucc V E) (x := d)
  have hmem : ∀ n, (faceSucc V E)^[n] d ∈ orbitIn (faceSucc V E) (darts V E) d :=
    fun n => mem_orbitIn.2 ⟨(faceSucc_mapsTo hP).iterate n hd, n, rfl⟩
  have hd1 : dist d.1 d.2 = 1 := hunit _ _ ((mem_darts hP).1 hd)
  have hfst : ∀ k, ((faceSucc V E)^[k + 1] d).1 = ((faceSucc V E)^[k] d).2 := by
    intro k
    rw [Function.iterate_succ_apply']
    exact faceSucc_fst V E _
  have hI1 : Set.InjOn (fun i => (faceSucc V E)^[i + (Function.minimalPeriod (faceSucc V E) d - j)] d)
      (Finset.range j : Set ℕ) := by
    intro a ha b hb h
    have ha' := Finset.mem_range.1 (Finset.mem_coe.1 ha)
    have hb' := Finset.mem_range.1 (Finset.mem_coe.1 hb)
    have := hinj (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) h
    omega
  have hI2 : Set.InjOn (fun k => (faceSucc V E)^[k] d) (Finset.range j : Set ℕ) := by
    intro a ha b hb h
    have ha' := Finset.mem_range.1 (Finset.mem_coe.1 ha)
    have hb' := Finset.mem_range.1 (Finset.mem_coe.1 hb)
    exact hinj (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) h
  have hdisj : Disjoint
      ((Finset.range j).image
        (fun i => (faceSucc V E)^[i + (Function.minimalPeriod (faceSucc V E) d - j)] d))
      ((Finset.range j).image (fun k => (faceSucc V E)^[k] d)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he1
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 he2
    have ha' := Finset.mem_range.1 ha
    have hb' := Finset.mem_range.1 hb
    have := hinj (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) hab
    omega
  refine ⟨(Finset.range j).image
      (fun i => (faceSucc V E)^[i + (Function.minimalPeriod (faceSucc V E) d - j)] d) ∪
    (Finset.range j).image (fun k => (faceSucc V E)^[k] d), ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.1 he with he | he
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 he
      exact hmem _
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 he
      exact hmem _
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hI1,
      Finset.card_image_of_injOn hI2, Finset.card_range]
    ring
  · intro e he
    rcases Finset.mem_union.1 he with he | he
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
      have hi' := Finset.mem_range.1 hi
      have hb1 := dist_iterate_bwd hP hunit hd d.1 (j - 1 - i)
        (i + (Function.minimalPeriod (faceSucc V E) d - j)) (by omega)
      have hb2 := dist_iterate_bwd hP hunit hd d.1 (j - i)
        (i + (Function.minimalPeriod (faceSucc V E) d - j) - 1) (by omega)
      have hm : i + (Function.minimalPeriod (faceSucc V E) d - j) =
          i + (Function.minimalPeriod (faceSucc V E) d - j) - 1 + 1 := by omega
      have htail : ((faceSucc V E)^[i + (Function.minimalPeriod (faceSucc V E) d - j)] d).1 =
          ((faceSucc V E)^[i + (Function.minimalPeriod (faceSucc V E) d - j) - 1] d).2 := by
        rw [← hfst]
        rw [← hm]
      have c1 : ((j - 1 - i : ℕ) : ℝ) ≤ j := by exact_mod_cast (show j - 1 - i ≤ j by omega)
      have c2 : ((j - i : ℕ) : ℝ) ≤ j := by exact_mod_cast (show j - i ≤ j by omega)
      rw [dist_self] at hb1 hb2
      refine ⟨?_, by linarith⟩
      rw [htail]
      linarith
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 he
      have hk' := Finset.mem_range.1 hk
      have hf1 := dist_iterate_fwd hP hunit hd d.1 k
      have c1 : (k : ℝ) + 1 ≤ j := by exact_mod_cast (show k + 1 ≤ j by omega)
      refine ⟨?_, by linarith⟩
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · have hm : k = k - 1 + 1 := by omega
        have htail : ((faceSucc V E)^[k] d).1 = ((faceSucc V E)^[k - 1] d).2 := by
          rw [← hfst]
          rw [← hm]
        have hf2 := dist_iterate_fwd hP hunit hd d.1 (k - 1)
        have c2 : ((k - 1 : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast (show k - 1 + 1 ≤ j by omega)
        rw [htail]
        linarith

/- ### Walk lengths are edge-side lengths; the full turn at a degree-1 vertex -/

/-- The two darts of an edge. -/
theorem filter_darts_eq_pair {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    {a b : ℂ} (he : s(a, b) ∈ E) :
    (darts V E).filter (fun d => s(d.1, d.2) = s(a, b)) = {(a, b), (b, a)} := by
  ext d
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Prod.ext h1 h2)
  · rintro (rfl | rfl)
    · exact ⟨(mem_darts hP).2 he, rfl⟩
    · exact ⟨(mem_darts hP).2 (swap_mem_edges he), Sym2.eq_swap⟩

theorem pair_ne_swap {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) {a b : ℂ}
    (he : s(a, b) ∈ E) : (a, b) ≠ (b, a) :=
  fun h => ne_of_mem_edges hP he (congrArg Prod.fst h)

/-- A plane graph has `2|E|` darts. -/
theorem card_darts {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) :
    (darts V E).card = 2 * E.card := by
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
    (g := fun d : ℂ × ℂ => s(d.1, d.2)) (t := E) (fun d hd => (mem_darts hP).1 hd),
    mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ a b =>
  rw [filter_darts_eq_pair hP he, Finset.sum_pair (pair_ne_swap hP he)]

/-- **Edge-side length counts darts.** The edge-side length `sideLen f` of push 5 is the number of
darts with left face `f`, i.e. the total length of the walks (σ-orbits) of `f`. -/
theorem card_darts_leftFace {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (f : Set ℂ) :
    ((darts V E).filter (fun d => leftFace V E d.1 d.2 = f)).card = sideLen V E f := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to
    (g := fun d : ℂ × ℂ => s(d.1, d.2)) (t := E) (fun d hd => (mem_darts hP).1 hd)]
  unfold sideLen
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ a b =>
  rw [filter_darts_eq_pair hP he, Finset.sum_pair (pair_ne_swap hP he), edgeSides_mk]

/-- In a connected plane graph with an edge, the walk of a dart is the set of all darts with the same
left face. -/
theorem orbitIn_eq_filter {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hc : numComps V E = 1) (hE : E.Nonempty) {d : ℂ × ℂ} (hd : d ∈ darts V E) :
    orbitIn (faceSucc V E) (darts V E) d =
      (darts V E).filter (fun e => leftFace V E e.1 e.2 = leftFace V E d.1 d.2) := by
  ext e
  rw [mem_orbitIn, Finset.mem_filter]
  constructor
  · rintro ⟨he, hr⟩
    exact ⟨he, leftFace_of_reach hP hd hr⟩
  · rintro ⟨he, hl⟩
    exact ⟨he, (numOrbits_eq_and_reach hP hc hE).2 d hd e he hl.symm⟩

/-- **The walk of a face is as long as the face (edge-sides).** In a connected plane graph with an
edge, the walk of a dart has length `sideLen` of its left face. -/
theorem card_orbitIn_eq_sideLen {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hc : numComps V E = 1) (hE : E.Nonempty) {d : ℂ × ℂ} (hd : d ∈ darts V E) :
    (orbitIn (faceSucc V E) (darts V E) d).card = sideLen V E (leftFace V E d.1 d.2) := by
  rw [orbitIn_eq_filter hP hc hE hd, card_darts_leftFace hP]

/-- **The full turn at a degree-1 vertex:** if `w` is the only neighbour of `v`, then
`σ (w → v) = (v → w)`. -/
theorem faceSucc_of_leaf {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) {v w : ℂ}
    (hwv : s(w, v) ∈ E) (hleaf : ∀ x ∈ nbrs V E v, x = w) : faceSucc V E (w, v) = (v, w) := by
  have hwN : w ∈ nbrs V E v := mem_nbrs_of_mem hP (swap_mem_edges hwv)
  unfold faceSucc
  rw [rotCw_eq hP hwN (isCwSucc_of_subsingleton hwN hleaf)]

/- ### The unit graph `G[S]`: words and components -/

/-- The darts of `G[S]`. -/
noncomputable def uDarts (S : Finset ℝ²) : Finset (ℂ × ℂ) :=
  darts (Erdos99.cVerts S) (Erdos99.cUnitEdges S)

/-- The face-tracing map σ of `G[S]`. -/
noncomputable def uSucc (S : Finset ℝ²) : ℂ × ℂ → ℂ × ℂ :=
  faceSucc (Erdos99.cVerts S) (Erdos99.cUnitEdges S)

/-- The left face in `G[S]` of the dart `d`. -/
noncomputable def uLeft (S : Finset ℝ²) (d : ℂ × ℂ) : Set ℂ :=
  leftFace (Erdos99.cVerts S) (Erdos99.cUnitEdges S) d.1 d.2

/-- The face walk of `G[S]` through the dart `d`: its σ-orbit (as a set of darts; its number of
darts is its length). -/
noncomputable def walkOf (S : Finset ℝ²) (d : ℂ × ℂ) : Finset (ℂ × ℂ) :=
  orbitIn (uSucc S) (uDarts S) d

theorem mk_mem_cUnitEdges' (S : Finset ℝ²) (a b : ℂ) :
    s(a, b) ∈ Erdos99.cUnitEdges S ↔
      Erdos99.toC.symm a ∈ S ∧ Erdos99.toC.symm b ∈ S ∧ dist a b = 1 := by
  have h := mk_mem_cUnitEdges S (Erdos99.toC.symm a) (Erdos99.toC.symm b)
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply] at h
  rw [h, LinearIsometryEquiv.dist_map]

theorem cUnitEdges_dist (S : Finset ℝ²) (a b : ℂ) (h : s(a, b) ∈ Erdos99.cUnitEdges S) :
    dist a b = 1 :=
  ((mk_mem_cUnitEdges' S a b).1 h).2.2

/-- An edge of `G[S]` at a vertex of the component `K` is an edge of `G[K]`. -/
theorem mem_cUnitEdges_comp {S : Finset ℝ²} {p : ℝ²} {a b : ℂ}
    (ha : Erdos99.toC.symm a ∈ unitComp S p) (h : s(a, b) ∈ Erdos99.cUnitEdges S) :
    s(a, b) ∈ Erdos99.cUnitEdges (unitComp S p) := by
  obtain ⟨-, hb, hab⟩ := (mk_mem_cUnitEdges' S a b).1 h
  refine (mk_mem_cUnitEdges' _ a b).2 ⟨ha, mem_unitComp_of_dist ha hb ?_, hab⟩
  rw [LinearIsometryEquiv.dist_map]
  exact hab

/-- A vertex of a component has the same neighbours in `G[K]` as in `G[S]`. -/
theorem nbrs_comp {S : Finset ℝ²} {p : ℝ²} {z : ℂ} (hz : Erdos99.toC.symm z ∈ unitComp S p) :
    nbrs (Erdos99.cVerts (unitComp S p)) (Erdos99.cUnitEdges (unitComp S p)) z =
      nbrs (Erdos99.cVerts S) (Erdos99.cUnitEdges S) z := by
  ext x
  rw [mem_nbrs, mem_nbrs]
  constructor
  · rintro ⟨hx, he⟩
    exact ⟨cVerts_mono unitComp_subset hx, cUnitEdges_mono unitComp_subset he⟩
  · rintro ⟨-, he⟩
    have he' := mem_cUnitEdges_comp hz he
    exact ⟨Erdos99.mem_cVerts.2 ((mk_mem_cUnitEdges' _ z x).1 he').2.1, he'⟩

/-- **The rotation is local:** σ of `G[K]` agrees with σ of `G[S]` on the darts of `K`. -/
theorem uSucc_comp {S : Finset ℝ²} {p : ℝ²} {d : ℂ × ℂ} (hd : d ∈ uDarts (unitComp S p)) :
    uSucc (unitComp S p) d = uSucc S d := by
  have h2 : Erdos99.toC.symm d.2 ∈ unitComp S p := by
    unfold uDarts darts at hd
    exact Erdos99.mem_cVerts.1 (Finset.mem_product.1 (Finset.mem_filter.1 hd).1).2
  unfold uSucc faceSucc rotCw
  rw [nbrs_comp h2]

theorem iterate_uSucc_comp {S : Finset ℝ²} {p : ℝ²}
    (hPK : EstablishedExternalResults.IsPlaneGraph (Erdos99.cVerts (unitComp S p)) (Erdos99.cUnitEdges (unitComp S p)))
    {d : ℂ × ℂ} (hd : d ∈ uDarts (unitComp S p)) :
    ∀ n, (uSucc (unitComp S p))^[n] d = (uSucc S)^[n] d := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact uSucc_comp ((faceSucc_mapsTo hPK).iterate n hd)

/-- A path of `G[S]` from `p` stays in `G[K]`, `K` the component of `p`. -/
theorem reach_comp {S : Finset ℝ²} {p : ℝ²} {w : ℂ}
    (h : Relation.ReflTransGen (fun x y => s(x, y) ∈ Erdos99.cUnitEdges S) (Erdos99.toC p) w) :
    Relation.ReflTransGen (fun x y => s(x, y) ∈ Erdos99.cUnitEdges (unitComp S p))
      (Erdos99.toC p) w := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hpb hbc ih =>
    have hb : Erdos99.toC.symm b ∈ unitComp S p := by
      refine mem_unitComp.2 ⟨((mk_mem_cUnitEdges' S b c).1 hbc).1, ?_⟩
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact hpb
    exact ih.tail (mem_cUnitEdges_comp hb hbc)

/-- **A component is connected:** `G[K]` has one component. -/
theorem numComps_unitComp {S : Finset ℝ²} {p : ℝ²} (hp : p ∈ S) :
    numComps (Erdos99.cVerts (unitComp S p)) (Erdos99.cUnitEdges (unitComp S p)) = 1 := by
  apply numComps_eq_one_of_connected
  have key : ∀ w ∈ Erdos99.cVerts (unitComp S p), Relation.ReflTransGen
      (fun x y => s(x, y) ∈ Erdos99.cUnitEdges (unitComp S p)) (Erdos99.toC p) w := by
    intro w hw
    have h1 := (mem_unitComp.1 (Erdos99.mem_cVerts.1 hw)).2
    rw [LinearIsometryEquiv.apply_symm_apply] at h1
    exact reach_comp h1
  refine ⟨⟨Erdos99.toC p, Erdos99.mem_cVerts.2 ?_⟩, fun u hu v hv => ?_⟩
  · rw [LinearIsometryEquiv.symm_apply_apply]
    exact self_mem_unitComp hp
  · exact (EstablishedExternalResults.reach_symm (key u hu)).trans (key v hv)

/-- **Step 2 for a component.** For `S` with minimum distance at least 1 and a component `K` of
`G[S]` with an edge, the face walks of `G[K]` are as many as its faces, and two darts of `K` with the
same left face in `G[K]` are on one walk: one walk per face. -/
theorem unitComp_one_walk_per_face {S : Finset ℝ²} (hS : Erdos99.IsSeparated S) {p : ℝ²}
    (hp : p ∈ S) (hE : (Erdos99.cUnitEdges (unitComp S p)).Nonempty) :
    numOrbits (uSucc (unitComp S p)) (uDarts (unitComp S p)) = (unitFaces (unitComp S p)).ncard ∧
      ∀ d ∈ uDarts (unitComp S p), ∀ d' ∈ uDarts (unitComp S p),
        uLeft (unitComp S p) d = uLeft (unitComp S p) d' → Reach (uSucc (unitComp S p)) d d' :=
  numOrbits_eq_and_reach
    (Erdos99.cUnitEdges_isPlaneGraph (isSeparated_of_subset hS unitComp_subset))
    (numComps_unitComp hp) hE

/- ### Every component meets `T` -/

/-- **Every component meets `T`** (sk39's argument). For a pinned `A`, the component of `G` (the unit
graph on the core) through any core point `p` contains a diametral point: otherwise translate that
component rigidly and keep everything else fixed; no unit pair of `A` joins it to another point, so
this motion fixes `T`, is non-negative on every unit pair, and is not zero on the core. -/
theorem IsPinned.exists_diamPoint_mem_unitComp {A : Finset ℝ²} (hA : IsPinned A) {p : ℝ²}
    (hp : p ∈ core A) : ∃ t ∈ unitComp (core A) p, t ∈ diamPoints A := by
  by_contra hcon
  push Not at hcon
  have hc : Erdos99.toC.symm 1 ≠ 0 := by
    intro h
    have h1 := congrArg Erdos99.toC h
    rw [LinearIsometryEquiv.apply_symm_apply, map_zero] at h1
    exact one_ne_zero h1
  have h1 : ∀ q ∈ diamPoints A,
      (fun x => if x ∈ unitComp (core A) p then Erdos99.toC.symm 1 else 0) q = 0 := by
    intro q hq
    have hqK : q ∉ unitComp (core A) p := fun hqK => hcon q hqK hq
    simp only [hqK, if_false]
  have h2 : ∀ a ∈ A, ∀ b ∈ A, dist a b = 1 →
      0 ≤ inner ℝ (a - b)
        ((fun x => if x ∈ unitComp (core A) p then Erdos99.toC.symm 1 else 0) a -
          (fun x => if x ∈ unitComp (core A) p then Erdos99.toC.symm 1 else 0) b) := by
    intro a ha b hb hab
    have haC : a ∈ core A := (mem_core A a).2 ⟨ha, b, hb, hab⟩
    have hbC : b ∈ core A := (mem_core A b).2 ⟨hb, a, ha, by rw [dist_comm]; exact hab⟩
    have hiff : a ∈ unitComp (core A) p ↔ b ∈ unitComp (core A) p :=
      ⟨fun haK => mem_unitComp_of_dist haK hbC hab,
        fun hbK => mem_unitComp_of_dist hbK haC (by rw [dist_comm]; exact hab)⟩
    have : (fun x => if x ∈ unitComp (core A) p then Erdos99.toC.symm 1 else 0) a =
        (fun x => if x ∈ unitComp (core A) p then Erdos99.toC.symm 1 else 0) b := by
      simp only [hiff]
    rw [this, sub_self, inner_zero_right]
  have h3 := hA _ h1 h2 p hp
  simp only [self_mem_unitComp hp, if_true] at h3
  exact hc h3

/-- In normal form: every component of `G` contains a point of `T`. -/
theorem IsNormalForm.exists_diamPoint_mem_unitComp {A : Finset ℝ²} (hA : IsNormalForm A)
    {p : ℝ²} (hp : p ∈ core A) : ∃ t ∈ unitComp (core A) p, t ∈ diamPoints A :=
  hA.isPinned.exists_diamPoint_mem_unitComp hp

/- ### No diametral point in a bounded face; nesting -/

/-- **No diametral point lies in a bounded face** of `G[S]`, for any `S ⊆ A` with minimum distance at
least 1: a bounded face is open and lies in `conv S ⊆ conv A`, so in the interior of `conv A` (T0). -/
theorem diamPoint_not_mem_boundedFace {A S : Finset ℝ²} (hS : Erdos99.IsSeparated S) (hSA : S ⊆ A)
    {F : Set ℂ} (hF : F ∈ unitFaces S) (hb : Bornology.IsBounded F) {t : ℝ²}
    (ht : t ∈ diamPoints A) : Erdos99.toC t ∉ F := by
  intro htF
  have hP := Erdos99.cUnitEdges_isPlaneGraph hS
  have hsub := Erdos99.boundedFace_subset_hull hP hF hb
  have hU : IsOpen (Erdos99.toC ⁻¹' F) :=
    (EstablishedExternalResults.isOpen_face hF).preimage Erdos99.toC.continuous
  have hUsub : Erdos99.toC ⁻¹' F ⊆ convexHull ℝ (A : Set ℝ²) := by
    intro x hx
    have h1 := (toC_mem_convexHull_iff S x).1 (hsub hx)
    exact convexHull_mono (Finset.coe_subset.2 hSA) h1
  exact diamPoint_not_mem_interior_convexHull A ht (interior_maximal hUsub hU htF)

/-- **Nesting (`SCOPE:§2.2`, first sentence: no component of G lies in a bounded face of
another).** For a pinned `A` with minimum distance at least 1, and two components `K`, `K'` of `G`
(equal or not): the drawing of `G[K]` is not contained in any bounded face of `G[K']`; indeed the
diametral point of `K` lies outside it. -/
theorem IsPinned.nesting {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {p q : ℝ²} (hp : p ∈ core A) {F : Set ℂ}
    (hF : F ∈ unitFaces (unitComp (core A) q)) (hb : Bornology.IsBounded F) :
    ¬ (EstablishedExternalResults.drawing (Erdos99.cVerts (unitComp (core A) p)) (Erdos99.cUnitEdges (unitComp (core A) p)) ⊆
      F) := by
  obtain ⟨t, htK, ht⟩ := hA.exists_diamPoint_mem_unitComp hp
  intro hsub
  have hqA : unitComp (core A) q ⊆ A := unitComp_subset.trans (core_subset A)
  apply diamPoint_not_mem_boundedFace (isSeparated_of_subset hsep hqA) hqA hF hb ht
  apply hsub
  unfold EstablishedExternalResults.drawing
  refine Set.mem_union_left _ (Finset.mem_coe.2 (Erdos99.mem_cVerts.2 ?_))
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact htK

/-- Nesting in normal form. -/
theorem IsNormalForm.nesting {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {p q : ℝ²} (hp : p ∈ core A) {F : Set ℂ}
    (hF : F ∈ unitFaces (unitComp (core A) q)) (hb : Bornology.IsBounded F) :
    ¬ (EstablishedExternalResults.drawing (Erdos99.cVerts (unitComp (core A) p)) (Erdos99.cUnitEdges (unitComp (core A) p)) ⊆
      F) :=
  hA.isPinned.nesting hsep hp hF hb

/- ### The half-plane beyond a diametral point -/

/-- The open half-plane beyond `T`, away from `c`. -/
noncomputable def halfPlane (T c : ℂ) : Set ℂ := {y | 0 < ((y - T) * (starRingEnd ℂ) (T - c)).re}

theorem dist_lt_of_mem_halfPlane {T c y : ℂ} (hy : y ∈ halfPlane T c) : dist T c < dist y c := by
  have h1 := Complex.normSq_add (y - T) (T - c)
  rw [sub_add_sub_cancel, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq] at h1
  have hy' : 0 < ((y - T) * (starRingEnd ℂ) (T - c)).re := hy
  have h2 : ‖T - c‖ ^ 2 < ‖y - c‖ ^ 2 := by nlinarith [sq_nonneg ‖y - T‖]
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg (y - c), norm_nonneg (T - c)]

theorem convex_halfPlane (T c : ℂ) : Convex ℝ (halfPlane T c) := by
  intro x hx y hy a b ha hb hab
  have hx' : 0 < ((x - T) * (starRingEnd ℂ) (T - c)).re := hx
  have hy' : 0 < ((y - T) * (starRingEnd ℂ) (T - c)).re := hy
  show 0 < ((a • x + b • y - T) * (starRingEnd ℂ) (T - c)).re
  have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  have h : (a • x + b • y - T) * (starRingEnd ℂ) (T - c) =
      (a : ℂ) * ((x - T) * (starRingEnd ℂ) (T - c)) +
        (b : ℂ) * ((y - T) * (starRingEnd ℂ) (T - c)) := by
    rw [Complex.real_smul, Complex.real_smul]
    linear_combination (T * (starRingEnd ℂ) (T - c)) * hab'
  rw [h, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  rcases ha.lt_or_eq with ha' | ha'
  · nlinarith [mul_pos ha' hx', mul_nonneg hb hy'.le]
  · subst ha'
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy'

theorem mem_halfPlane_ray {T c : ℂ} (hTc : T ≠ c) {s : ℝ} (hs : 0 < s) :
    T + (s : ℂ) * (T - c) ∈ halfPlane T c := by
  show 0 < ((T + (s : ℂ) * (T - c) - T) * (starRingEnd ℂ) (T - c)).re
  rw [add_sub_cancel_left, mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_pos hs (Complex.normSq_pos.2 (sub_ne_zero.2 hTc))

theorem not_isBounded_halfPlane {T c : ℂ} (hTc : T ≠ c) : ¬ Bornology.IsBounded (halfPlane T c) := by
  intro hb
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
  have hw : 0 < ‖T - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hTc)
  have hspos : 0 < (|C| + ‖T‖ + 1) / ‖T - c‖ := div_pos (by positivity) hw
  have h1 := hC _ (mem_halfPlane_ray hTc hspos)
  have h2 : ‖(((|C| + ‖T‖ + 1) / ‖T - c‖ : ℝ) : ℂ) * (T - c)‖ = |C| + ‖T‖ + 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hspos.le, div_mul_cancel₀ _ hw.ne']
  have h3 := norm_sub_le (T + (((|C| + ‖T‖ + 1) / ‖T - c‖ : ℝ) : ℂ) * (T - c)) T
  rw [add_sub_cancel_left, h2] at h3
  have := le_abs_self C
  linarith

theorem exists_mem_halfPlane_near {T c : ℂ} (hTc : T ≠ c) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ y ∈ halfPlane T c, dist y T = ρ := by
  have hn : 0 < ‖T - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hTc)
  refine ⟨T + ((ρ / ‖T - c‖ : ℝ) : ℂ) * (T - c), mem_halfPlane_ray hTc (div_pos hρ hn), ?_⟩
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_pos hρ hn).le, div_mul_cancel₀ _ hn.ne']

theorem drawing_subset_closedBall {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    {c : ℂ} {R : ℝ} (hV : ∀ z ∈ V, dist z c ≤ R) : EstablishedExternalResults.drawing V E ⊆ Metric.closedBall c R := by
  intro z hz
  unfold EstablishedExternalResults.drawing at hz
  rw [Set.mem_union] at hz
  rcases hz with hz | hz
  · exact Metric.mem_closedBall.2 (hV z (Finset.mem_coe.1 hz))
  · rw [Set.mem_iUnion₂] at hz
    obtain ⟨e, he, hze⟩ := hz
    induction e using Sym2.ind with
    | _ a b =>
    rw [EstablishedExternalResults.edgeSeg_mk] at hze
    exact (convex_closedBall c R).segment_subset
      (Metric.mem_closedBall.2 (hV a (hP.mem_V _ he a (Sym2.mem_mk_left _ _))))
      (Metric.mem_closedBall.2 (hV b (hP.mem_V _ he b (Sym2.mem_mk_right _ _)))) hze

/-- The half-plane beyond `T = toC t` (away from `c`) lies in the outer face of `G[S]` when every
point of `S` is at most `|T - c|` from `c`: it misses the drawing, is connected and unbounded. -/
theorem halfPlane_subset_outerFace {S : Finset ℝ²} (hS : Erdos99.IsSeparated S) {T c : ℂ}
    (hTc : T ≠ c) (hV : ∀ x ∈ S, dist (Erdos99.toC x) c ≤ dist T c) :
    halfPlane T c ⊆ outerFace S := by
  have hP := Erdos99.cUnitEdges_isPlaneGraph hS
  have hV' : ∀ z ∈ Erdos99.cVerts S, dist z c ≤ dist T c := by
    intro z hz
    have h1 := hV _ (Erdos99.mem_cVerts.1 hz)
    rwa [LinearIsometryEquiv.apply_symm_apply] at h1
  have hdis : ∀ y ∈ halfPlane T c, y ∉ EstablishedExternalResults.drawing (Erdos99.cVerts S) (Erdos99.cUnitEdges S) :=
    fun y hy hyd => absurd (Metric.mem_closedBall.1 (drawing_subset_closedBall hP hV' hyd))
      (not_le.2 (dist_lt_of_mem_halfPlane hy))
  have hy0 := mem_halfPlane_ray hTc one_pos
  have hf : connectedComponentIn (EstablishedExternalResults.drawing (Erdos99.cVerts S) (Erdos99.cUnitEdges S))ᶜ
      (T + ((1 : ℝ) : ℂ) * (T - c)) ∈ unitFaces S := by
    unfold unitFaces
    exact EstablishedExternalResults.mem_faces_iff.2 ⟨_, hdis _ hy0, rfl⟩
  have hHf : halfPlane T c ⊆ connectedComponentIn (EstablishedExternalResults.drawing (Erdos99.cVerts S)
      (Erdos99.cUnitEdges S))ᶜ (T + ((1 : ℝ) : ℂ) * (T - c)) :=
    (convex_halfPlane T c).isPreconnected.subset_connectedComponentIn hy0 (fun y hy => hdis y hy)
  have hfb : ¬ Bornology.IsBounded (connectedComponentIn (EstablishedExternalResults.drawing (Erdos99.cVerts S)
      (Erdos99.cUnitEdges S))ᶜ (T + ((1 : ℝ) : ℂ) * (T - c))) :=
    fun hb => not_isBounded_halfPlane hTc (hb.subset hHf)
  rw [← eq_outerFace S hS hf hfb]
  exact hHf

/- ### The outer dart at a diametral point; the outer walk of a component -/

/-- **The outer dart at a diametral point.** Let `S ⊆ A` (minimum distance ≥ 1) and `t ∈ S ∩ T` with a
unit neighbour in `S`. Some dart `u → t` of `G[S]` has the outer face of `G[S]` on its left (the
sector at `t` holding the outward normal, away from `t`'s diametral partner). -/
theorem exists_outerDart {A S : Finset ℝ²} (hS : Erdos99.IsSeparated S) (hSA : S ⊆ A) {t : ℝ²}
    (htS : t ∈ S) (ht : t ∈ diamPoints A) {u0 : ℝ²} (hu0 : u0 ∈ S) (htu0 : dist t u0 = 1) :
    ∃ u : ℂ, s(u, Erdos99.toC t) ∈ Erdos99.cUnitEdges S ∧
      uLeft S (u, Erdos99.toC t) = outerFace S := by
  have hP := Erdos99.cUnitEdges_isPlaneGraph hS
  obtain ⟨-, t', ht'A, htt'⟩ := (mem_diamPoints A t).1 ht
  have hdiam1 : 1 ≤ dist t t' := by
    have h1 := dist_le_diam A t u0 (hSA htS) (hSA hu0)
    rw [htu0, ← htt'] at h1
    exact h1
  have hTc : Erdos99.toC t ≠ Erdos99.toC t' := by
    intro h
    rw [Erdos99.toC.injective h, dist_self] at hdiam1
    linarith
  have hball : ∀ x ∈ S, dist (Erdos99.toC x) (Erdos99.toC t') ≤
      dist (Erdos99.toC t) (Erdos99.toC t') := by
    intro x hx
    rw [LinearIsometryEquiv.dist_map, LinearIsometryEquiv.dist_map, htt']
    exact dist_le_diam A x t' (hSA hx) ht'A
  have hH := halfPlane_subset_outerFace hS hTc hball
  have hTV : Erdos99.toC t ∈ Erdos99.cVerts S := by
    refine Erdos99.mem_cVerts.2 ?_
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact htS
  obtain ⟨r, hr, hrV, hloc⟩ := exists_local_radius hP hTV
  have hdeg : (nbrs (Erdos99.cVerts S) (Erdos99.cUnitEdges S) (Erdos99.toC t)).Nonempty :=
    ⟨Erdos99.toC u0, mem_nbrs_of_mem hP ((mk_mem_cUnitEdges S t u0).2 ⟨htS, hu0, htu0⟩)⟩
  obtain ⟨y, hyH, hyT⟩ := exists_mem_halfPlane_near hTc (half_pos hr)
  have hyball : y ∈ Metric.ball (Erdos99.toC t) r := by
    rw [Metric.mem_ball, hyT]
    linarith
  have hyne : y ≠ Erdos99.toC t := by
    intro h
    rw [h, dist_self] at hyT
    linarith
  have hyO := hH hyH
  have hyd := face_subset_compl' (outerFace_spec S hS).1 hyO
  obtain ⟨u, huN, hyu⟩ := exists_leftFace_of_near hP hTV hdeg hr hrV hloc hyball hyne hyd
  have huT : s(u, Erdos99.toC t) ∈ Erdos99.cUnitEdges S := swap_mem_edges (mem_nbrs.1 huN).2
  exact ⟨u, huT, face_eq_of_mem (leftFace_mem_faces hP huT) (outerFace_spec S hS).1 hyu hyO⟩

/-- A dart of a component `K` whose left face in `G[S]` is the outer face of `G[S]` has the outer face
of `G[K]` on its left in `G[K]` (faces of `G[S]` refine faces of `G[K]`). -/
theorem uLeft_comp_of_outer {S : Finset ℝ²} (hS : Erdos99.IsSeparated S) {p : ℝ²} {d : ℂ × ℂ}
    (hd : d ∈ uDarts (unitComp S p)) (h : uLeft S d = outerFace S) :
    uLeft (unitComp S p) d = outerFace (unitComp S p) := by
  have hsK : Erdos99.IsSeparated (unitComp S p) := isSeparated_of_subset hS unitComp_subset
  have hPS := Erdos99.cUnitEdges_isPlaneGraph hS
  have hPK := Erdos99.cUnitEdges_isPlaneGraph hsK
  have hdK := (mem_darts hPK).1 hd
  have hsub := leftFace_subset hPS hPK (cVerts_mono unitComp_subset)
    (cUnitEdges_mono unitComp_subset) hdK
  have hsub' : outerFace S ⊆ uLeft (unitComp S p) d := by
    rw [← h]
    exact hsub
  exact eq_outerFace _ hsK (leftFace_mem_faces hPK hdK)
    (fun hb => (outerFace_spec S hS).2 (hb.subset hsub'))

/-- **The outer walk of a component through a diametral point (step 3).** Let `A` be pinned with
minimum distance at least 1, and `K` the component of `G` (the unit graph on the core) through the
core point `p`. There are a diametral point `t ∈ K` and a dart `d0 = (u → t)` of `K` such that:
* the left face of `d0` in `G` is the outer face `O(G)`;
* the walk `W_K` of `d0` in `G[K]` (its σ-orbit, the same in `G` and in `G[K]`) is the one walk of
  the outer face of `G[K]`: a dart of `K` is on `W_K` iff its left face in `G[K]` is `O(G[K])`;
* a dart of `K` is on `W_K` iff its left face in `G` is `O(G)`;
* every point `y` on a dart of `W_K` has `2|y - t| ≤ len W_K` (the number of darts of `W_K`). -/
theorem IsPinned.exists_outerWalk {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {p : ℝ²} (hp : p ∈ core A) :
    ∃ t ∈ unitComp (core A) p, t ∈ diamPoints A ∧
      ∃ d0 ∈ uDarts (unitComp (core A) p), d0.2 = Erdos99.toC t ∧
        uLeft (core A) d0 = outerFace (core A) ∧
        (∀ d ∈ uDarts (unitComp (core A) p),
          d ∈ walkOf (unitComp (core A) p) d0 ↔
            uLeft (unitComp (core A) p) d = outerFace (unitComp (core A) p)) ∧
        (∀ d ∈ uDarts (unitComp (core A) p),
          d ∈ walkOf (unitComp (core A) p) d0 ↔ uLeft (core A) d = outerFace (core A)) ∧
        (∀ d ∈ walkOf (unitComp (core A) p) d0, ∀ y ∈ segment ℝ d.1 d.2,
          2 * dist y (Erdos99.toC t) ≤ ((walkOf (unitComp (core A) p) d0).card : ℝ)) := by
  obtain ⟨t, htK, ht⟩ := hA.exists_diamPoint_mem_unitComp hp
  refine ⟨t, htK, ht, ?_⟩
  have hCA : core A ⊆ A := core_subset A
  have hsC : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep hCA
  have hKC : unitComp (core A) p ⊆ core A := unitComp_subset
  have hsK : Erdos99.IsSeparated (unitComp (core A) p) := isSeparated_of_subset hsep (hKC.trans hCA)
  have hPC := Erdos99.cUnitEdges_isPlaneGraph hsC
  have hPK := Erdos99.cUnitEdges_isPlaneGraph hsK
  have htC : t ∈ core A := hKC htK
  obtain ⟨-, u0, hu0A, htu0⟩ := (mem_core A t).1 htC
  have hu0C : u0 ∈ core A := (mem_core A u0).2 ⟨hu0A, t, hCA htC, by rw [dist_comm]; exact htu0⟩
  obtain ⟨u, huT, hLC⟩ := exists_outerDart hsC hCA htC ht hu0C htu0
  have htK' : Erdos99.toC.symm (Erdos99.toC t) ∈ unitComp (core A) p := by
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact htK
  have huTK : s(u, Erdos99.toC t) ∈ Erdos99.cUnitEdges (unitComp (core A) p) :=
    swap_mem_edges (mem_cUnitEdges_comp htK' (swap_mem_edges huT))
  have hd0 : (u, Erdos99.toC t) ∈ uDarts (unitComp (core A) p) := (mem_darts hPK).2 huTK
  have hd0C : (u, Erdos99.toC t) ∈ uDarts (core A) := (mem_darts hPC).2 huT
  have hLK := uLeft_comp_of_outer hsC hd0 hLC
  obtain ⟨-, hreach⟩ := numOrbits_eq_and_reach hPK (numComps_unitComp hp) ⟨_, huTK⟩
  have hiff : ∀ d ∈ uDarts (unitComp (core A) p),
      d ∈ walkOf (unitComp (core A) p) (u, Erdos99.toC t) ↔
        uLeft (unitComp (core A) p) d = outerFace (unitComp (core A) p) := by
    intro d hd
    constructor
    · intro hdW
      rw [← hLK]
      exact leftFace_of_reach hPK hd0 (mem_orbitIn.1 hdW).2
    · intro hdL
      exact mem_orbitIn.2 ⟨hd, hreach _ hd0 d hd (hLK.trans hdL.symm)⟩
  refine ⟨(u, Erdos99.toC t), hd0, rfl, hLC, hiff, ?_, ?_⟩
  · intro d hd
    constructor
    · intro hdW
      obtain ⟨n, rfl⟩ := (mem_orbitIn.1 hdW).2
      rw [iterate_uSucc_comp hPK hd0 n, ← hLC]
      exact leftFace_of_reach hPC hd0C ⟨n, rfl⟩
    · intro hdL
      exact (hiff d hd).2 (uLeft_comp_of_outer hsC hd hdL)
  · intro d hd y hy
    have hdW := mem_orbitIn.1 hd
    have heq : walkOf (unitComp (core A) p) d = walkOf (unitComp (core A) p) (u, Erdos99.toC t) :=
      orbitIn_eq_of_reach (faceSucc_mapsTo hPK) (faceSucc_injOn hPK) hd0 hdW.2
    have hback := reach_symm' (faceSucc_mapsTo hPK) (faceSucc_injOn hPK) hd0 hdW.2
    rw [← heq]
    exact two_mul_dist_le_card_orbit hPK (cUnitEdges_dist _) hdW.1 hback hy

/-- The outer walk in normal form. -/
theorem IsNormalForm.exists_outerWalk {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {p : ℝ²} (hp : p ∈ core A) :
    ∃ t ∈ unitComp (core A) p, t ∈ diamPoints A ∧
      ∃ d0 ∈ uDarts (unitComp (core A) p), d0.2 = Erdos99.toC t ∧
        uLeft (core A) d0 = outerFace (core A) ∧
        (∀ d ∈ uDarts (unitComp (core A) p),
          d ∈ walkOf (unitComp (core A) p) d0 ↔
            uLeft (unitComp (core A) p) d = outerFace (unitComp (core A) p)) ∧
        (∀ d ∈ uDarts (unitComp (core A) p),
          d ∈ walkOf (unitComp (core A) p) d0 ↔ uLeft (core A) d = outerFace (core A)) ∧
        (∀ d ∈ walkOf (unitComp (core A) p) d0, ∀ y ∈ segment ℝ d.1 d.2,
          2 * dist y (Erdos99.toC t) ≤ ((walkOf (unitComp (core A) p) d0).card : ℝ)) :=
  hA.isPinned.exists_outerWalk hsep hp

end Erdos99Lean
