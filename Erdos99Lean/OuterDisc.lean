module

public import Erdos99Lean.OuterWalk

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3: the disc law on every face walk, the depth bound on the outer walk

Workspace file `data/erdos-99/lean/Erdos99Lean/OuterDisc.lean` (stage 3, sixth push, optional item 6b,
2026-12-04). Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

Uses, from the Factory Droid chain (`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`,
Apache-2.0; their `NOTICE` credits N. Stewart's Erdos-99-Partial, Apache-2.0), vendored unchanged in
`data/erdos-99/lean/vendor/factory/`: `EstablishedExternalResults.IsPlaneGraph` and, from
`Reduction.Core03`, `Erdos99.cVerts`, `Erdos99.cUnitEdges`, `Erdos99.toC`, `Erdos99.mem_cVerts` and
`Erdos99.cUnitEdges_isPlaneGraph`. None is stated with `Core01`'s redefined `Erdos99.IsOptimal`, and
none is one of the 30 trap declarations of `Core03`. The argument is push 3's disc law
(`IsPinned.disc_law`, DiscLaw.lean) with a window of a walk (`exists_window`, OuterWalk.lean) in
place of a window of a face polygon, and push 5's one-face cut inequality in edge-sides.

## Setting and words

`A` is pinned, with minimum distance at least 1 and no unit triangle; `C = core A`, `T = diamPoints A`,
`G = G[C]` the unit graph on the core drawn in `ℂ`, `u` the number of unit pairs of `A`. A **face walk**
of `G` is a σ-orbit of darts (`walkOf C d`, OuterWalk.lean); its length is its number of darts. For a
disconnected `G` the walk through `y` is one walk, not the whole boundary of its face (sk39).

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `WALLS2:Z2`, both inequalities, for **every face walk of `G`**, the outer face included
  (`IsPinned.disc_law_walk`, `IsNormalForm.disc_law_walk`): `E_ρ(y) ≥ ρ²/2 - 1/8` and
  `|C ∩ B(y, ρ + 1)| ≥ ρ²/4 + 31/16`, the bounded-face constants. With push 3's bounded faces: COVERS.
* `WALLS2:Z2′` (i) (`IsPinned.depth_bound_outer`, `IsNormalForm.depth_bound_outer`): every point of an
  edge of `G` with the outer face on one side is within `ρ₀ = √(2u + 1/4)` of `T`. COVERS (i).
* `KCOUNT:K′` (a) (`IsPinned.outer_vertex_bound`, `IsNormalForm.outer_vertex_bound`): every vertex of
  the outer walk is within `2√u` of `T`. COVERS (a).

## Theorems, in plain words

* `dist_toC_symm`: distances in `ℂ` and in the plane agree.
* `card_darts_leftFace_in`: **push 5's `a_F(S)` counts darts**: the darts of `G` with left face `F`
  whose edge has both ends in `S`.
* `card_le_sideLenIn`: so a set of such darts has at most `a_F(S)` elements.
* `exists_window_near`: for `y` on a dart `d` of a walk `W` and `2j ≤ len W`, an end `z` of `d` within
  `1/2` of `y` and `2j` distinct darts of `W` whose ends lie within `j` of `z`.
* `card_walkOf_comp`: the walk of a dart of a component `K` is as long in `G` as in `G[K]`.
* `IsPinned.cut_disc_walk`: for `y` on a dart of a face walk `W` of `G`, no diametral point within `ρ`
  of `y`, `len W ≥ 2ρ` and `1/2 < r ≤ ρ`: `∂(C ∩ B(y, r)) ≥ r + 1`.
* `IsPinned.disc_edges_walk`: the first inequality alone, `E_ρ(y) ≥ ρ²/2 - 1/8` (coarea over `r ∈ (1/2, ρ)`).
* `IsPinned.disc_law_walk`, `IsNormalForm.disc_law_walk`: **the disc law on any face walk**:
  `E_ρ(y) ≥ ρ²/2 - 1/8` and `|C ∩ B(y, ρ + 1)| ≥ ρ²/4 + 31/16`.
* `IsPinned.outer_walk_long`: for a dart `d` of `G` with the outer face of `G` on its left, a diametral
  point `t` with `2|y - t| ≤ len W` for every `y` on `d`, `W` the walk of `d` in `G`.
* `IsPinned.depth_bound_outer`, `IsNormalForm.depth_bound_outer`: **`WALLS2:Z2′` (i)**: every point `y`
  of such a dart has `dist(y, T) ≤ √(2u + 1/4)`.
* `IsPinned.outer_vertex_bound`, `IsNormalForm.outer_vertex_bound`: **`KCOUNT:K′` (a)**: both ends of
  such a dart are within `2√u` of `T`.

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

theorem dist_toC_symm (a : ℂ) (y : ℝ²) : dist (Erdos99.toC.symm a) y = dist a (Erdos99.toC y) := by
  rw [← LinearIsometryEquiv.dist_map Erdos99.toC, LinearIsometryEquiv.apply_symm_apply]

/-- **`a_F(S)` counts darts.** For `S ⊆ C` and a face `F` of `G`, push 5's `a_F(S)` is the number of
darts of `G` with left face `F` whose edge has both ends in `S`. -/
theorem card_darts_leftFace_in {A S : Finset ℝ²}
    (hP : EstablishedExternalResults.IsPlaneGraph (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)))
    (hSC : S ⊆ core A) (F : Set ℂ) :
    (((darts (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A))).filter
        (fun d => s(d.1, d.2) ∈ Erdos99.cUnitEdges S)).filter
      (fun d => leftFace (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) d.1 d.2 = F)).card =
      sideLenIn A S F := by
  rw [sideLenIn_eq hSC, Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to
    (g := fun d : ℂ × ℂ => s(d.1, d.2)) (t := Erdos99.cUnitEdges S)
    (fun d hd => (Finset.mem_filter.1 hd).2)]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ a b =>
  have heE : s(a, b) ∈ Erdos99.cUnitEdges (core A) := cUnitEdges_mono hSC he
  have hpair : ((darts (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A))).filter
      (fun d => s(d.1, d.2) ∈ Erdos99.cUnitEdges S)).filter
        (fun d => s(d.1, d.2) = s(a, b)) = {(a, b), (b, a)} := by
    rw [Finset.filter_filter, ← filter_darts_eq_pair hP heE]
    refine Finset.filter_congr fun d _ => ?_
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h ▸ he, h⟩
  rw [hpair, Finset.sum_pair (pair_ne_swap hP heE), edgeSides_mk]

/-- A set of darts of `G` with left face `F` and both ends in `S` has at most `a_F(S)` elements. -/
theorem card_le_sideLenIn {A S : Finset ℝ²}
    (hP : EstablishedExternalResults.IsPlaneGraph (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)))
    (hSC : S ⊆ core A) {F : Set ℂ} {W : Finset (ℂ × ℂ)}
    (hW : ∀ e ∈ W, e ∈ darts (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) ∧
      leftFace (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) e.1 e.2 = F ∧
      Erdos99.toC.symm e.1 ∈ S ∧ Erdos99.toC.symm e.2 ∈ S) :
    W.card ≤ sideLenIn A S F := by
  rw [← card_darts_leftFace_in hP hSC F]
  apply Finset.card_le_card
  intro e he
  obtain ⟨hd, hL, h1, h2⟩ := hW e he
  refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hd, ?_⟩, hL⟩
  exact (mk_mem_cUnitEdges' S e.1 e.2).2 ⟨h1, h2, cUnitEdges_dist _ _ _ ((mem_darts hP).1 hd)⟩

/-- **A window near a point of a dart.** In a plane graph with unit edges, for `y` on a dart `d` and
`2j ≤ len W` (`W` the walk of `d`): an end `z` of `d` within `1/2` of `y`, and `2j` distinct darts of
`W` whose ends lie within `j` of `z`. -/
theorem exists_window_near {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hunit : ∀ a b : ℂ, s(a, b) ∈ E → dist a b = 1) {d : ℂ × ℂ} (hd : d ∈ darts V E) {y : ℂ}
    (hy : y ∈ segment ℝ d.1 d.2) {j : ℕ}
    (hj : 2 * j ≤ (orbitIn (faceSucc V E) (darts V E) d).card) :
    ∃ z, (z = d.1 ∨ z = d.2) ∧ dist z y ≤ 1 / 2 ∧
      ∃ W ⊆ orbitIn (faceSucc V E) (darts V E) d, W.card = 2 * j ∧
        ∀ e ∈ W, dist z e.1 ≤ j ∧ dist z e.2 ≤ j := by
  have hd1 : dist d.1 d.2 = 1 := hunit _ _ ((mem_darts hP).1 hd)
  have hseg := dist_add_dist_of_mem_segment hy
  rcases le_or_gt (dist d.1 y) (1 / 2) with h | h
  · obtain ⟨W, hW, hc, hW'⟩ := exists_window hP hunit hd hj
    exact ⟨d.1, Or.inl rfl, h, W, hW, hc, hW'⟩
  · have hd' : faceSucc V E d ∈ darts V E := faceSucc_mapsTo hP hd
    obtain ⟨m0, hm0, hm0d⟩ := exists_period (faceSucc_mapsTo hP) (faceSucc_injOn hP) hd
    have hper : d ∈ Function.periodicPts (faceSucc V E) := Function.mk_mem_periodicPts hm0 hm0d
    have hlen : (orbitIn (faceSucc V E) (darts V E) (faceSucc V E d)).card =
        (orbitIn (faceSucc V E) (darts V E) d).card := by
      rw [card_orbitIn_eq_minimalPeriod hP hd', card_orbitIn_eq_minimalPeriod hP hd,
        Function.minimalPeriod_apply hper]
    rw [← hlen] at hj
    obtain ⟨W, hW, hc, hW'⟩ := exists_window hP hunit hd' hj
    refine ⟨d.2, Or.inr rfl, ?_, W, ?_, hc, hW'⟩
    · rw [dist_comm]
      linarith
    · intro e he
      obtain ⟨heD, n, hn⟩ := mem_orbitIn.1 (hW he)
      refine mem_orbitIn.2 ⟨heD, n + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      exact hn

/-- **The walk of a dart of a component is as long in `G[S]` as in `G[K]`.** -/
theorem card_walkOf_comp {S : Finset ℝ²} {p : ℝ²}
    (hPS : EstablishedExternalResults.IsPlaneGraph (Erdos99.cVerts S) (Erdos99.cUnitEdges S))
    (hPK : EstablishedExternalResults.IsPlaneGraph (Erdos99.cVerts (unitComp S p))
      (Erdos99.cUnitEdges (unitComp S p)))
    {d : ℂ × ℂ} (hd : d ∈ uDarts (unitComp S p)) (hdS : d ∈ uDarts S) :
    (walkOf (unitComp S p) d).card = (walkOf S d).card := by
  unfold walkOf
  have h1 := card_orbitIn_eq_minimalPeriod hPK hd
  have h2 := card_orbitIn_eq_minimalPeriod hPS hdS
  unfold uSucc uDarts
  rw [h1, h2, Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  have h3 := iterate_uSucc_comp hPK hd n
  unfold uSucc at h3
  unfold Function.IsPeriodicPt Function.IsFixedPt
  rw [h3]

/-- **The cut step of `WALLS2:Z2` on any face walk.** For `y` on a dart `d` of `G`, no diametral point
within `ρ` of `y`, the walk `W` of `d` in `G` with `len W ≥ 2ρ`, and `1/2 < r ≤ ρ`:
`∂(C ∩ B(y, r)) ≥ r + 1`. -/
theorem IsPinned.cut_disc_walk {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {d : ℂ × ℂ} (hd : d ∈ uDarts (core A)) {y : ℝ²} (hy : Erdos99.toC y ∈ segment ℝ d.1 d.2)
    (ρ : ℝ) (ha : ∀ t ∈ diamPoints A, ρ ≤ dist y t) (hlen : 2 * ρ ≤ (walkOf (core A) d).card)
    (r : ℝ) (hr1 : 1 / 2 < r) (hr2 : r ≤ ρ) :
    r + 1 ≤ ((edgesLeaving A (sublevelCore A (fun v => dist v y) r)).card : ℝ) := by
  have hCA : core A ⊆ A := core_subset A
  have hsC : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep hCA
  have hP := Erdos99.cUnitEdges_isPlaneGraph hsC
  have hunit : ∀ a b : ℂ, s(a, b) ∈ Erdos99.cUnitEdges (core A) → dist a b = 1 :=
    cUnitEdges_dist (core A)
  have hj : (⌊r - 1⌋₊ : ℝ) + 1 / 2 < r := by
    rcases le_or_gt 1 r with h | h
    · have := Nat.floor_le (show (0 : ℝ) ≤ r - 1 by linarith)
      linarith
    · rw [Nat.floor_eq_zero.2 (by linarith : r - 1 < 1), Nat.cast_zero]
      linarith
  have hj2 : r - 1 < (⌊r - 1⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hjW : 2 * ⌊r - 1⌋₊ ≤ (walkOf (core A) d).card := by
    have h : (2 * ⌊r - 1⌋₊ : ℝ) ≤ (walkOf (core A) d).card := by linarith
    exact_mod_cast h
  obtain ⟨z, hz, hzy, W, hWsub, hWc, hW⟩ := exists_window_near hP hunit hd hy hjW
  have hdV := Finset.mem_product.1 (Finset.mem_filter.1 hd).1
  have hzV : z ∈ Erdos99.cVerts (core A) := by
    rcases hz with rfl | rfl
    · exact hdV.1
    · exact hdV.2
  have hzC : Erdos99.toC.symm z ∈ core A := Erdos99.mem_cVerts.1 hzV
  have hzS : Erdos99.toC.symm z ∈ sublevelCore A (fun v => dist v y) r := by
    refine (mem_sublevelCore A _ r _).2 ⟨hzC, ?_⟩
    show dist (Erdos99.toC.symm z) y < r
    rw [dist_toC_symm]
    linarith
  have hSC : sublevelCore A (fun v => dist v y) r ⊆ core A :=
    fun v hv => ((mem_sublevelCore A _ r v).1 hv).1
  have hST : ∀ p ∈ sublevelCore A (fun v => dist v y) r, p ∉ diamPoints A := by
    intro p hp hpT
    have h1 : dist p y < r := ((mem_sublevelCore A _ r p).1 hp).2
    have h2 := ha p hpT
    rw [dist_comm] at h2
    linarith
  have hmemS : ∀ x : ℂ, x ∈ Erdos99.cVerts (core A) → dist z x ≤ ⌊r - 1⌋₊ →
      Erdos99.toC.symm x ∈ sublevelCore A (fun v => dist v y) r := by
    intro x hx hzx
    refine (mem_sublevelCore A _ r _).2 ⟨Erdos99.mem_cVerts.1 hx, ?_⟩
    show dist (Erdos99.toC.symm x) y < r
    rw [dist_toC_symm]
    have := dist_triangle x z (Erdos99.toC y)
    rw [dist_comm x z] at this
    linarith
  have hF : leftFace (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) d.1 d.2 ∈ coreFaces A :=
    leftFace_mem_faces hP ((mem_darts hP).1 hd)
  have hcount : W.card ≤ sideLenIn A (sublevelCore A (fun v => dist v y) r)
      (leftFace (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) d.1 d.2) := by
    apply card_le_sideLenIn hP hSC
    intro e he
    obtain ⟨heD, hR⟩ := mem_orbitIn.1 (hWsub he)
    have heV := Finset.mem_product.1 (Finset.mem_filter.1 heD).1
    exact ⟨heD, leftFace_of_reach hP hd hR, hmemS _ heV.1 (hW e he).1, hmemS _ heV.2 (hW e he).2⟩
  have hcut := hA.cut_ineq_one_face_sides hsep htf _ ⟨_, hzS⟩ hSC hST _ hF
  have hc2 : 2 * ⌊r - 1⌋₊ ≤ sideLenIn A (sublevelCore A (fun v => dist v y) r)
      (leftFace (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) d.1 d.2) := by
    rw [← hWc]
    exact hcount
  have h1 : (2 * ⌊r - 1⌋₊ : ℝ) ≤ (sideLenIn A (sublevelCore A (fun v => dist v y) r)
      (leftFace (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) d.1 d.2) : ℝ) := by
    exact_mod_cast hc2
  have h2 : (6 : ℝ) + (sideLenIn A (sublevelCore A (fun v => dist v y) r)
      (leftFace (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) d.1 d.2) : ℝ) ≤
      2 * ((edgesLeaving A (sublevelCore A (fun v => dist v y) r)).card : ℝ) := by
    exact_mod_cast hcut
  linarith

/-- **`WALLS2:Z2` (disc law), first inequality, on any face walk of `G`** (bounded or outer face).
Let `y` lie on a dart `d` of `G`, `W` the walk of `d` in `G`, `ρ > 1/2`, no diametral point within `ρ`
of `y`, and `len W ≥ 2ρ`. Then `E_ρ(y) ≥ ρ²/2 - 1/8`. -/
theorem IsPinned.disc_edges_walk {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {d : ℂ × ℂ} (hd : d ∈ uDarts (core A)) {y : ℝ²} (hy : Erdos99.toC y ∈ segment ℝ d.1 d.2)
    (ρ : ℝ) (hρ : 1 / 2 < ρ) (ha : ∀ t ∈ diamPoints A, ρ ≤ dist y t)
    (hlen : 2 * ρ ≤ (walkOf (core A) d).card) :
    ρ ^ 2 / 2 - 1 / 8 ≤ ((discEdges A y ρ).card : ℝ) := by
  have hZ1 := coarea_sublevel A (fun v => dist v y) (lipschitz_dist_pt y) (1 / 2) ρ
  have hlow : ∫ r in (1 / 2 : ℝ)..ρ, r ≤
      ∫ r in (1 / 2 : ℝ)..ρ, ((edgesLeaving A (sublevelCore A (fun v => dist v y) r)).card : ℝ) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hρ.le
    · exact continuous_id.intervalIntegrable _ _
    · exact intervalIntegrable_card_edgesLeaving A _ (1 / 2) ρ
    · intro r hr
      have h := hA.cut_disc_walk hsep htf hd hy ρ ha hlen r hr.1 hr.2.le
      linarith
  have hI : ∫ r in (1 / 2 : ℝ)..ρ, r = ρ ^ 2 / 2 - 1 / 8 := by
    rw [integral_id]
    ring
  rw [hI] at hlow
  have hsub : touchedEdges A (fun v => dist v y) (1 / 2) ρ ⊆ discEdges A y ρ := by
    intro e he
    unfold touchedEdges at he
    rw [Finset.mem_filter] at he
    obtain ⟨x, hx, hxρ⟩ := he.2.1
    exact (mem_discEdges A y ρ e).2 ⟨he.1, x, hx, hxρ⟩
  have hE : ((touchedEdges A (fun v => dist v y) (1 / 2) ρ).card : ℝ) ≤
      ((discEdges A y ρ).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  linarith

/-- **`WALLS2:Z2` (disc law) on any face walk of `G`** (bounded or outer face), both inequalities:
with the hypotheses of `IsPinned.disc_edges_walk`, `E_ρ(y) ≥ ρ²/2 - 1/8` and
`|C ∩ B(y, ρ + 1)| ≥ ρ²/4 + 31/16` (so more than `ρ²/4` core points within `ρ + 1` of `y`). -/
theorem IsPinned.disc_law_walk {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {d : ℂ × ℂ} (hd : d ∈ uDarts (core A)) {y : ℝ²} (hy : Erdos99.toC y ∈ segment ℝ d.1 d.2)
    (ρ : ℝ) (hρ : 1 / 2 < ρ) (ha : ∀ t ∈ diamPoints A, ρ ≤ dist y t)
    (hlen : 2 * ρ ≤ (walkOf (core A) d).card) :
    ρ ^ 2 / 2 - 1 / 8 ≤ ((discEdges A y ρ).card : ℝ) ∧
      ρ ^ 2 / 4 + 31 / 16 ≤ ((coreDisc A y (ρ + 1)).card : ℝ) := by
  have hfirst := hA.disc_edges_walk hsep htf hd hy ρ hρ ha hlen
  refine ⟨hfirst, ?_⟩
  have hsubA : coreDisc A y (ρ + 1) ⊆ A :=
    fun v hv => core_subset A ((mem_coreDisc A y _ v).1 hv).1
  have hsubE : discEdges A y ρ ⊆ unitEdges (coreDisc A y (ρ + 1)) := by
    intro e he
    obtain ⟨heU, x, hx, hxy⟩ := (mem_discEdges A y ρ e).1 he
    obtain ⟨p, q, rfl, hp, hq, hpq⟩ := exists_rep_of_mem_unitEdges A e heU
    have hpC : p ∈ core A := (mem_core A p).2 ⟨hp, q, hq, hpq⟩
    have hqC : q ∈ core A := (mem_core A q).2 ⟨hq, p, hp, by rw [dist_comm]; exact hpq⟩
    have hqp : dist q p = 1 := by rw [dist_comm]; exact hpq
    have key : dist p y < ρ + 1 ∧ dist q y < ρ + 1 := by
      rcases Sym2.mem_iff.1 hx with h | h
      · rw [h] at hxy
        exact ⟨by linarith, by linarith [dist_triangle q p y]⟩
      · rw [h] at hxy
        exact ⟨by linarith [dist_triangle p q y], by linarith⟩
    rw [mk_mem_unitEdges]
    exact ⟨(mem_coreDisc A y _ p).2 ⟨hpC, key.1⟩, (mem_coreDisc A y _ q).2 ⟨hqC, key.2⟩, hpq⟩
  -- two unit pairs leave `C ∩ B(y, ρ)` (the cut step at `r = ρ`); their ends give three core points
  have hcut := hA.cut_disc_walk hsep htf hd hy ρ ha hlen ρ hρ le_rfl
  have h2 : 1 < (edgesLeaving A (sublevelCore A (fun v => dist v y) ρ)).card := by
    have h : (1 : ℝ) < ((edgesLeaving A (sublevelCore A (fun v => dist v y) ρ)).card : ℝ) := by
      linarith
    exact_mod_cast h
  obtain ⟨e1, he1, e2, he2, hne⟩ := Finset.one_lt_card.1 h2
  have hend : ∀ e ∈ edgesLeaving A (sublevelCore A (fun v => dist v y) ρ), ∃ p q : ℝ², e = s(p, q) ∧
      p ∈ core (coreDisc A y (ρ + 1)) ∧ q ∈ core (coreDisc A y (ρ + 1)) ∧ p ≠ q := by
    intro e he
    unfold edgesLeaving at he
    rw [Finset.mem_filter] at he
    obtain ⟨heU, ⟨x, hx, hxS⟩, -⟩ := he
    obtain ⟨p, q, rfl, hp, hq, hpq⟩ := exists_rep_of_mem_unitEdges A _ heU
    have hpC : p ∈ core A := (mem_core A p).2 ⟨hp, q, hq, hpq⟩
    have hqC : q ∈ core A := (mem_core A q).2 ⟨hq, p, hp, by rw [dist_comm]; exact hpq⟩
    have hqp : dist q p = 1 := by rw [dist_comm]; exact hpq
    have hxy : dist x y < ρ := ((mem_sublevelCore A _ ρ x).1 hxS).2
    have key : dist p y < ρ + 1 ∧ dist q y < ρ + 1 := by
      rcases Sym2.mem_iff.1 hx with h | h
      · rw [h] at hxy
        exact ⟨by linarith, by linarith [dist_triangle q p y]⟩
      · rw [h] at hxy
        exact ⟨by linarith [dist_triangle p q y], by linarith⟩
    have hpD : p ∈ coreDisc A y (ρ + 1) := (mem_coreDisc A y _ p).2 ⟨hpC, key.1⟩
    have hqD : q ∈ coreDisc A y (ρ + 1) := (mem_coreDisc A y _ q).2 ⟨hqC, key.2⟩
    refine ⟨p, q, rfl, (mem_core _ p).2 ⟨hpD, q, hqD, hpq⟩, (mem_core _ q).2 ⟨hqD, p, hpD, hqp⟩, ?_⟩
    intro h
    rw [h, dist_self] at hpq
    norm_num at hpq
  obtain ⟨p1, q1, rfl, hp1, hq1, hpq1⟩ := hend _ he1
  obtain ⟨p2, q2, rfl, hp2, hq2, hpq2⟩ := hend _ he2
  have h3 : 3 ≤ (core (coreDisc A y (ρ + 1))).card := by
    by_cases ha2 : p2 = p1 ∨ p2 = q1
    · by_cases hb2 : q2 = p1 ∨ q2 = q1
      · exfalso
        apply hne
        rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl <;>
          first | exact absurd rfl hpq2 | rfl | exact Sym2.eq_swap
      · push Not at hb2
        exact Finset.two_lt_card.2 ⟨p1, hp1, q1, hq1, q2, hq2, hpq1, hb2.1.symm, hb2.2.symm⟩
    · push Not at ha2
      exact Finset.two_lt_card.2 ⟨p1, hp1, q1, hq1, p2, hp2, hpq1, ha2.1.symm, ha2.2.symm⟩
  have hsep' : ∀ p ∈ coreDisc A y (ρ + 1), ∀ q ∈ coreDisc A y (ρ + 1), p ≠ q → 1 ≤ dist p q :=
    fun p hp q hq hpq => hsep p (hsubA hp) q (hsubA hq) hpq
  have htf' : TriangleFree (coreDisc A y (ρ + 1)) := by
    intro hX
    apply htf
    obtain ⟨p, hp, q, hq, r, hr, h⟩ := hX
    exact ⟨p, hsubA hp, q, hsubA hq, r, hsubA hr, h⟩
  have hedge := card_unitEdges_add_four_le _ hsep' htf' h3
  have hcore := card_core_le (coreDisc A y (ρ + 1))
  have hdisc := Finset.card_le_card hsubE
  have hN : (discEdges A y ρ).card + 4 ≤ 2 * (coreDisc A y (ρ + 1)).card := by omega
  have hR : ((discEdges A y ρ).card : ℝ) + 4 ≤ 2 * ((coreDisc A y (ρ + 1)).card : ℝ) := by
    exact_mod_cast hN
  linarith

theorem IsNormalForm.disc_law_walk {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {d : ℂ × ℂ} (hd : d ∈ uDarts (core A)) {y : ℝ²} (hy : Erdos99.toC y ∈ segment ℝ d.1 d.2)
    (ρ : ℝ) (hρ : 1 / 2 < ρ) (ha : ∀ t ∈ diamPoints A, ρ ≤ dist y t)
    (hlen : 2 * ρ ≤ (walkOf (core A) d).card) :
    ρ ^ 2 / 2 - 1 / 8 ≤ ((discEdges A y ρ).card : ℝ) ∧
      ρ ^ 2 / 4 + 31 / 16 ≤ ((coreDisc A y (ρ + 1)).card : ℝ) :=
  hA.isPinned.disc_law_walk hsep htf hd hy ρ hρ ha hlen

/-- **The outer walk is long.** For a dart `d` of `G` with the outer face of `G` on its left, there is
a diametral point `t` with `2|y - t| ≤ len W` for every point `y` of `d`, `W` the walk of `d` in `G`. -/
theorem IsPinned.outer_walk_long {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    {d : ℂ × ℂ} (hd : d ∈ uDarts (core A)) (hO : uLeft (core A) d = outerFace (core A)) :
    ∃ t ∈ diamPoints A, ∀ y ∈ segment ℝ d.1 d.2,
      2 * dist y (Erdos99.toC t) ≤ ((walkOf (core A) d).card : ℝ) := by
  have hCA : core A ⊆ A := core_subset A
  have hsC : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep hCA
  have hPC := Erdos99.cUnitEdges_isPlaneGraph hsC
  have hdV := Finset.mem_product.1 (Finset.mem_filter.1 hd).1
  have hpC : Erdos99.toC.symm d.1 ∈ core A := Erdos99.mem_cVerts.1 hdV.1
  have hKC : unitComp (core A) (Erdos99.toC.symm d.1) ⊆ core A := unitComp_subset
  have hsK : Erdos99.IsSeparated (unitComp (core A) (Erdos99.toC.symm d.1)) :=
    isSeparated_of_subset hsep (hKC.trans hCA)
  have hPK := Erdos99.cUnitEdges_isPlaneGraph hsK
  have hdK : d ∈ uDarts (unitComp (core A) (Erdos99.toC.symm d.1)) :=
    (mem_darts hPK).2 (mem_cUnitEdges_comp (self_mem_unitComp hpC) ((mem_darts hPC).1 hd))
  obtain ⟨t, -, ht, d0, hd0, -, -, -, hiffC, hlenK⟩ := hA.exists_outerWalk hsep hpC
  have hdW : d ∈ walkOf (unitComp (core A) (Erdos99.toC.symm d.1)) d0 := (hiffC d hdK).2 hO
  obtain ⟨-, n, hn⟩ := mem_orbitIn.1 hdW
  have hcard : (walkOf (unitComp (core A) (Erdos99.toC.symm d.1)) d0).card =
      (walkOf (core A) d).card := by
    rw [← card_walkOf_comp hPC hPK hdK hd]
    unfold walkOf uSucc uDarts
    obtain ⟨m0, hm0, hm0d⟩ := exists_period (faceSucc_mapsTo hPK) (faceSucc_injOn hPK) hd0
    rw [card_orbitIn_eq_minimalPeriod hPK hd0, card_orbitIn_eq_minimalPeriod hPK hdK]
    have h3 := Function.minimalPeriod_apply_iterate (Function.mk_mem_periodicPts hm0 hm0d) n
    unfold uSucc at hn
    rw [hn] at h3
    exact h3.symm
  refine ⟨t, ht, fun y hy => ?_⟩
  rw [← hcard]
  exact hlenK d hdW y hy

/-- **`WALLS2:Z2′` (i), the outer walk.** Every point `y` of an edge of `G` with the outer face of `G`
on one side (a dart `d` with left face `O(G)`) lies within `ρ₀ = √(2u + 1/4)` of `T`. -/
theorem IsPinned.depth_bound_outer {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {d : ℂ × ℂ} (hd : d ∈ uDarts (core A)) (hO : uLeft (core A) d = outerFace (core A))
    {y : ℝ²} (hy : Erdos99.toC y ∈ segment ℝ d.1 d.2) :
    Metric.infDist y (diamPoints A : Set ℝ²) ≤ Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) := by
  by_contra hcon
  have hc : Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) <
      Metric.infDist y (diamPoints A : Set ℝ²) := not_le.1 hcon
  have hsq : Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) ^ 2 =
      2 * ((unitEdges A).card : ℝ) + 1 / 4 := Real.sq_sqrt (by positivity)
  have hs0 := Real.sqrt_nonneg (2 * ((unitEdges A).card : ℝ) + 1 / 4)
  have hu0 : (0 : ℝ) ≤ ((unitEdges A).card : ℝ) := Nat.cast_nonneg _
  have hhalf : 1 / 2 ≤ Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) := by nlinarith
  have ha : ∀ t ∈ diamPoints A, Metric.infDist y (diamPoints A : Set ℝ²) ≤ dist y t :=
    fun t ht => Metric.infDist_le_dist_of_mem (Finset.mem_coe.2 ht)
  obtain ⟨t, ht, hlong⟩ := hA.outer_walk_long hsep hd hO
  have hl : 2 * Metric.infDist y (diamPoints A : Set ℝ²) ≤ ((walkOf (core A) d).card : ℝ) := by
    have h1 := hlong _ hy
    rw [LinearIsometryEquiv.dist_map] at h1
    have h2 := ha t ht
    linarith
  have h1 := hA.disc_edges_walk hsep htf hd hy _ (by linarith) ha hl
  have hU : ((discEdges A y (Metric.infDist y (diamPoints A : Set ℝ²))).card : ℝ) ≤
      ((unitEdges A).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  nlinarith [mul_pos (sub_pos.2 hc) (by linarith : (0 : ℝ) <
    Metric.infDist y (diamPoints A : Set ℝ²) + Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4))]

theorem IsNormalForm.depth_bound_outer {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {d : ℂ × ℂ} (hd : d ∈ uDarts (core A)) (hO : uLeft (core A) d = outerFace (core A))
    {y : ℝ²} (hy : Erdos99.toC y ∈ segment ℝ d.1 d.2) :
    Metric.infDist y (diamPoints A : Set ℝ²) ≤ Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) :=
  hA.isPinned.depth_bound_outer hsep htf hd hO hy

/-- **`KCOUNT:K′` (a), the outer walk.** Both ends of a dart `d` of `G` with the outer face of `G` on
its left (the vertices of the outer walks) lie within `2√u` of `T`. -/
theorem IsPinned.outer_vertex_bound {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {d : ℂ × ℂ} (hd : d ∈ uDarts (core A)) (hO : uLeft (core A) d = outerFace (core A)) :
    Metric.infDist (Erdos99.toC.symm d.1) (diamPoints A : Set ℝ²) ≤
        2 * Real.sqrt ((unitEdges A).card : ℝ) ∧
      Metric.infDist (Erdos99.toC.symm d.2) (diamPoints A : Set ℝ²) ≤
        2 * Real.sqrt ((unitEdges A).card : ℝ) := by
  have hCA : core A ⊆ A := core_subset A
  have hsC : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep hCA
  have hPC := Erdos99.cUnitEdges_isPlaneGraph hsC
  have he := (mem_darts hPC).1 hd
  obtain ⟨h1C, h2C, h12⟩ := (mk_mem_cUnitEdges' (core A) d.1 d.2).1 he
  have hU : s(Erdos99.toC.symm d.1, Erdos99.toC.symm d.2) ∈ unitEdges A := by
    rw [mk_mem_unitEdges]
    refine ⟨hCA h1C, hCA h2C, ?_⟩
    rw [dist_toC_symm, LinearIsometryEquiv.apply_symm_apply]
    exact h12
  have hu1 : (1 : ℝ) ≤ ((unitEdges A).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨_, hU⟩
  have hroot : Real.sqrt (2 * ((unitEdges A).card : ℝ) + 1 / 4) ≤
      2 * Real.sqrt ((unitEdges A).card : ℝ) := by
    have h := Real.sqrt_le_sqrt (show 2 * ((unitEdges A).card : ℝ) + 1 / 4 ≤
        (2 * Real.sqrt ((unitEdges A).card : ℝ)) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      linarith)
    rwa [Real.sqrt_sq (by positivity)] at h
  have hy1 : Erdos99.toC (Erdos99.toC.symm d.1) ∈ segment ℝ d.1 d.2 := by
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact left_mem_segment ℝ d.1 d.2
  have hy2 : Erdos99.toC (Erdos99.toC.symm d.2) ∈ segment ℝ d.1 d.2 := by
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact right_mem_segment ℝ d.1 d.2
  exact ⟨(hA.depth_bound_outer hsep htf hd hO hy1).trans hroot,
    (hA.depth_bound_outer hsep htf hd hO hy2).trans hroot⟩

theorem IsNormalForm.outer_vertex_bound {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {d : ℂ × ℂ} (hd : d ∈ uDarts (core A)) (hO : uLeft (core A) d = outerFace (core A)) :
    Metric.infDist (Erdos99.toC.symm d.1) (diamPoints A : Set ℝ²) ≤
        2 * Real.sqrt ((unitEdges A).card : ℝ) ∧
      Metric.infDist (Erdos99.toC.symm d.2) (diamPoints A : Set ℝ²) ≤
        2 * Real.sqrt ((unitEdges A).card : ℝ) :=
  hA.isPinned.outer_vertex_bound hsep htf hd hO

end Erdos99Lean
