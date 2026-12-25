module

public import Erdos99Lean.LC7KThm
public import Erdos99Lean.Z5Rim

@[expose] public section

/-!
# Erdős 99 in Lean, Lean catch-up push LC15: `KCOUNT:§K5` item 3 (the outer face), from `BAYS:B4.2` and `CAPS:C5(a)`

Workspace file `data/erdos-99/lean/Erdos99Lean/K5Outer.lean` (Lean push LC15, 2026-12-16).
Built against formal-conjectures at the pin of `repo/data/catalog.json`.

## Rows proposed (the registry holds the reviewed verdict)

* `KCOUNT:§K5` item 3 (`data/erdos-99/g3/KCOUNT.md`, section K5): the rattlers in the unbounded face of `G` number at
  most `(8.83ε + ε·tan(arcsin ε) + o(1))n` with `ε = (155δ)^{1/3}`. This is the named hypothesis `K5Outer` of
  `CaseH.lean`. Proved here as `k5Outer_of_b42` from three named hypotheses (rule 14):
  * `Bonnesen` (`S0a.lean`; Bonnesen's inequality, 1921), which LC7's `theoremK_asymptotic` needs;
  * `C5aCaps`: `CAPS:C5(a)` (CONFIRMED; its glue, cap area and perimeter through `CAPS:C4`, is not yet in Lean):
    when every edge of `conv T` has length at most `εD` (`0 < ε < 1` fixed), the cap rattlers number at most
    `(ε·tan(arcsin ε) + o(1))·n`;
  * `B42Pockets`: `BAYS:B4.2` (GAP in the registry), with the corrected constant `8.83 ≥ 16√3/π`: all pockets with
    `ℓ_i ≤ ηD` hold at most `8.83·η·n + O(√n)` rattlers (here: `≤ (8.83η + θ)n` for every `θ > 0`, `n` large).
* The outer split (`KCOUNT:§K5`, the sentence before item 1): a rattler of the unbounded face lies in a cap (off the
  interior of `conv T`) or in the pocket of a long edge of `conv T`. Proved here outright
  (`IsLexMinimalOptimum.exists_pocket_of_outer`, `IsLexMinimalOptimum.outer_subset`).
* `KCOUNT:K0.1` G3(o) ⇒ (H): LC12's composition with `K5Outer` discharged.

## Credit

The split and the count follow `KCOUNT.md` §K5. Theorem K (`KCOUNT:Theorem K`, LC7's `theoremK_asymptotic`) bounds
every edge of `conv T` by `ε'D` for any `ε' > ε`. Our `Pockets.lean` (`G′`, `pocket`, `pocket_subset_interior`'s
frontier argument), `OuterPockets.lean` (`edgesT`, `rightFace_ne_pocket`'s pattern), `Sides.lean` (`leftFace`,
`mem_bdryEdges_iff`), `Separation.lean` (`toC_mem_convexHull_iff`), `CaseH.lean`, `Z5Rim.lean`; the vendored
Factory lemma `mem_faces_bdryEdges` (a face of `G′` is a face of its own boundary edges).
Mathlib: `Real.tan_arcsin`, `Homeomorph.preimage_interior`, `IsPreconnected.subset_connectedComponentIn`.

## Theorems, in plain words

* `capRattlers`, `longEdgesT`, `pocketRattlers`: the rattlers off the interior of `conv T` (closed caps); the long
  edges of `conv T` (`IsEdgeT`, length `> 1`); the rattlers in the pocket of `(v, w)`.
* `C5aCaps`, `B42Pockets`: the two rows above, as named hypotheses.
* `toC_mem_interior_hull_iff`: for a normal form with `T ⊆ C`, `toC x` is interior to `conv C` in `ℂ` iff `x` is
  interior to `conv T`.
* `not_mem_openSegment_of_interior`: a point interior to `conv C` is on no open hull side of `C`.
* **`IsLexMinimalOptimum.exists_pocket_of_outer`**: for a lex-minimal optimum, a point `x` with `toC x` in the
  unbounded face of `G` and `x` interior to `conv T` lies in the pocket of some long edge of `conv T`.
* **`IsLexMinimalOptimum.outer_subset`**: if every edge of `conv T` has length at most `L`, the rattlers of the
  unbounded face lie among the cap rattlers and the rattlers of the pockets of long edges of length at most `L`.
* `k5Bound_eq`, `continuousAt_k5Bound`: `k5Bound x = 8.83x + x²/√(1-x²)`, continuous on `[0, 1)`.
* **`k5Outer_of_b42`**: `Bonnesen`, `C5aCaps` and `B42Pockets` imply `K5Outer` (`KCOUNT:§K5` item 3).
* `isCaseH_of_lexMin_seq_LC15`, `caseH_of_not_G3oLex_LC15`: LC12's `KCOUNT:K0.1` composition with `K5Outer`
  discharged.

Dialect: the site checker's (`context/checker-rules.md`); private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### The pieces of the outer face -/

/-- The cap rattlers: rattlers off the interior of `conv T` (the caps taken closed). -/
noncomputable def capRattlers (A : Finset ℝ²) : Finset ℝ² :=
  (rattlers A).filter (fun x => x ∉ interior (convexHull ℝ (diamPoints A : Set ℝ²)))

/-- The long edges of `conv T`: ordered ccw edges `(v, w)` with `|vw| > 1`. -/
noncomputable def longEdgesT (A : Finset ℝ²) : Finset (ℝ² × ℝ²) :=
  (edgesT A).filter (fun p => 1 < dist p.1 p.2)

/-- The rattlers in the pocket of `(v, w)`. -/
noncomputable def pocketRattlers (A : Finset ℝ²) (v w : ℝ²) : Finset ℝ² :=
  (rattlers A).filter (fun x => Erdos99.toC x ∈ pocket A v w)

/-- **`CAPS:C5(a)`, as a named hypothesis** (CONFIRMED; its glue is not yet in Lean): when every edge of `conv T`
has length at most `εD` (`0 < ε < 1` fixed), the cap rattlers number at most `(ε·tan(arcsin ε) + o(1))·n`. -/
def C5aCaps : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ θ : ℝ, 0 < θ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℝ²,
    IsLexMinimalOptimum n A →
    (∀ v w : ℝ², IsEdgeT A v w → dist v w ≤ ε * Metric.diam (A : Set ℝ²)) →
    ((capRattlers A).card : ℝ) ≤ (ε * Real.tan (Real.arcsin ε) + θ) * (n : ℝ)

/-- **`BAYS:B4.2`, as a named hypothesis** (GAP; constant `8.83 ≥ 16√3/π`): all pockets of long edges with
`ℓ ≤ ηD` hold at most `8.83·η·n + O(√n)` rattlers; here `≤ (8.83η + θ)n` for every `θ > 0` and `n` large. -/
def B42Pockets : Prop :=
  ∀ η : ℝ, 0 < η → ∀ θ : ℝ, 0 < θ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℝ²,
    IsLexMinimalOptimum n A →
    ((((longEdgesT A).filter (fun p => dist p.1 p.2 ≤ η * Metric.diam (A : Set ℝ²))).biUnion
      (fun p => pocketRattlers A p.1 p.2)).card : ℝ) ≤ (883 / 100 * η + θ) * (n : ℝ)

/- ### The outer split -/

/-- For a normal form with `T ⊆ C`: `toC x` is interior to `conv C` in `ℂ` iff `x` is interior to `conv T`. -/
theorem toC_mem_interior_hull_iff {A : Finset ℝ²} (hA : IsNormalForm A) (hTC : diamPoints A ⊆ core A)
    (x : ℝ²) :
    Erdos99.toC x ∈ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) ↔
      x ∈ interior (convexHull ℝ (diamPoints A : Set ℝ²)) := by
  have key : ∀ y : ℝ², (Erdos99.toC.toHomeomorph : ℝ² → ℂ) y = Erdos99.toC y := fun y => rfl
  have hpre : (Erdos99.toC.toHomeomorph : ℝ² → ℂ) ⁻¹' convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ) =
      convexHull ℝ (core A : Set ℝ²) := by
    ext y
    rw [Set.mem_preimage, key]
    exact toC_mem_convexHull_iff (core A) y
  have h := Erdos99.toC.toHomeomorph.preimage_interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ))
  rw [hpre, hA.convexHull_core_eq hTC] at h
  constructor
  · intro hx
    have hx' : x ∈ (Erdos99.toC.toHomeomorph : ℝ² → ℂ) ⁻¹'
        interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) := by
      rw [Set.mem_preimage, key]
      exact hx
    rw [h] at hx'
    exact hx'
  · intro hx
    rw [← h, Set.mem_preimage, key] at hx
    exact hx

/-- A point interior to `conv C` is on no open hull side of `C`. -/
theorem not_mem_openSegment_of_interior {A : Finset ℝ²} {v w : ℝ²}
    (hs : Erdos99.IsCcwHullSide (core A) v w) {z : ℂ}
    (hz : z ∈ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ))) :
    z ∉ openSegment ℝ (Erdos99.toC v) (Erdos99.toC w) := by
  intro hzs
  have hab : Erdos99.toC v ≠ Erdos99.toC w := Erdos99.toC.injective.ne hs.2.2.1
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  obtain ⟨y, hyb, hyim⟩ := exists_right_point hab hzs hρ
  have h1 := im_wc_nonneg_of_mem_convexHull hs (interior_subset (hball hyb))
  linarith

/-- **The outer split** (`KCOUNT:§K5`): for a lex-minimal optimum, a point `x` with `toC x` in the unbounded face of
`G` and `x` interior to `conv T` lies in the pocket of some long edge of `conv T`. -/
theorem IsLexMinimalOptimum.exists_pocket_of_outer {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hFb : ¬ Bornology.IsBounded F) {x : ℝ²}
    (hxF : Erdos99.toC x ∈ F) (hxI : x ∈ interior (convexHull ℝ (diamPoints A : Set ℝ²))) :
    ∃ p ∈ longEdgesT A, Erdos99.toC x ∈ pocket A p.1 p.2 := by
  have hA := h.isNormalForm
  have hsep := h.1.isOptimal.sep
  have hTC := diamPoints_subset_core n A h
  have hP := hA.primeEdges_isPlaneGraph hsep
  have hF' : F ∈ EstablishedExternalResults.faces (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) := hF
  have hxK : Erdos99.toC x ∈ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) :=
    (toC_mem_interior_hull_iff hA hTC x).2 hxI
  have hxG : Erdos99.toC x ∉
      EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) :=
    face_subset_compl' hF' hxF
  have hvS : ∀ {v w : ℝ²}, Erdos99.IsCcwHullSide (core A) v w →
      Erdos99.toC v ∈ Erdos99.cVerts (core A) ∧ Erdos99.toC w ∈ Erdos99.cVerts (core A) := by
    intro v w hs
    constructor
    · rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]
      exact Erdos99.mem_of_mem_hullVertices hs.1
    · rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]
      exact Erdos99.mem_of_mem_hullVertices hs.2.1
  -- `toC x` is off the drawing of `G′`
  have hxD : Erdos99.toC x ∉ EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (primeEdges A) := by
    intro hD
    unfold EstablishedExternalResults.drawing at hD hxG
    rcases (Set.mem_union _ _ _).1 hD with hD | hD
    · exact hxG (Set.mem_union_left _ hD)
    · rw [Set.mem_iUnion₂] at hD
      obtain ⟨e, he, hze⟩ := hD
      rcases (mem_primeEdges A e).1 he with ⟨a, ha, b, hb, hab, rfl⟩ | ⟨v, w, hs, rfl⟩
      · exact hxG (Set.mem_union_right _
          (Set.mem_iUnion₂.2 ⟨_, (mk_mem_cUnitEdges (core A) a b).2 ⟨ha, hb, hab⟩, hze⟩))
      · rw [EstablishedExternalResults.edgeSeg_mk, ← insert_endpoints_openSegment] at hze
        rcases Set.mem_insert_iff.1 hze with h1 | h1
        · rw [h1] at hxG
          exact hxG (Set.mem_union_left _ (Finset.mem_coe.2 (hvS hs).1))
        · rcases Set.mem_insert_iff.1 h1 with h2 | h2
          · rw [h2] at hxG
            exact hxG (Set.mem_union_left _ (Finset.mem_coe.2 (hvS hs).2))
          · exact not_mem_openSegment_of_interior hs hxK h2
  have hint : (interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ))).Nonempty := ⟨_, hxK⟩
  have hKc : IsCompact (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) :=
    (Erdos99.cVerts (core A)).finite_toSet.isCompact_convexHull ℝ
  -- the face `f` of `G′` at `toC x`
  obtain ⟨f, hfdef⟩ : ∃ f : Set ℂ, f = connectedComponentIn
      (EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (primeEdges A))ᶜ (Erdos99.toC x) :=
    ⟨_, rfl⟩
  have hf : f ∈ EstablishedExternalResults.faces (Erdos99.cVerts (core A)) (primeEdges A) :=
    EstablishedExternalResults.mem_faces_iff.2 ⟨_, hxD, hfdef⟩
  have hxf : Erdos99.toC x ∈ f := by
    rw [hfdef]
    exact mem_connectedComponentIn hxD
  -- `f` lies in the interior of `conv C`
  have hfI : f ⊆ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) := by
    have hfD := face_subset_compl' hf
    have hsplit : f ⊆ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) ∪
        (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ))ᶜ := by
      intro q hq
      by_cases hqK : q ∈ convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)
      · left
        by_contra hqi
        exact hfD hq (hA.mem_primeDrawing_of_frontier hint hqK hqi)
      · exact Or.inr hqK
    have hfpre : IsPreconnected f := by
      rw [hfdef]
      exact isPreconnected_connectedComponentIn
    exact hfpre.subset_left_of_subset_union isOpen_interior hKc.isClosed.isOpen_compl
      (Set.disjoint_left.2 (fun y hy hyc => hyc (interior_subset hy))) hsplit ⟨_, hxf, hxK⟩
  have hfb : Bornology.IsBounded f := hKc.isBounded.subset (hfI.trans interior_subset)
  have hf2 := EstablishedExternalResults.mem_faces_bdryEdges hP hf
  by_cases hall : ∀ e ∈ EstablishedExternalResults.bdryEdges (primeEdges A) f, e ∈ Erdos99.cUnitEdges (core A)
  · -- every boundary edge of `f` is a unit edge: then `F ⊆ f`, and `F` would be bounded
    exfalso
    apply hFb
    have hsub : EstablishedExternalResults.drawing (Erdos99.cVerts (core A))
        (EstablishedExternalResults.bdryEdges (primeEdges A) f) ⊆
        EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) :=
      EstablishedExternalResults.drawing_mono (fun e he => hall e he)
    have hxB : Erdos99.toC x ∉ EstablishedExternalResults.drawing (Erdos99.cVerts (core A))
        (EstablishedExternalResults.bdryEdges (primeEdges A) f) := fun hB => hxG (hsub hB)
    have hg : connectedComponentIn (EstablishedExternalResults.drawing (Erdos99.cVerts (core A))
        (EstablishedExternalResults.bdryEdges (primeEdges A) f))ᶜ (Erdos99.toC x) ∈
        EstablishedExternalResults.faces (Erdos99.cVerts (core A))
          (EstablishedExternalResults.bdryEdges (primeEdges A) f) :=
      EstablishedExternalResults.mem_faces_iff.2 ⟨_, hxB, rfl⟩
    have hfg := face_eq_of_mem hf2 hg hxf (mem_connectedComponentIn hxB)
    have hFpre : IsPreconnected F := by
      obtain ⟨y, -, rfl⟩ := EstablishedExternalResults.mem_faces_iff.1 hF'
      exact isPreconnected_connectedComponentIn
    have hFsub : F ⊆ f := by
      rw [hfg]
      exact hFpre.subset_connectedComponentIn hxF
        (fun y hy => Set.mem_compl (fun hyB => face_subset_compl' hF' hy (hsub hyB)))
    exact hfb.subset hFsub
  · -- some boundary edge of `f` is a long hull side `(v, w)`, and `f` is its pocket
    push Not at hall
    obtain ⟨e, heB, heU⟩ := hall
    have heP : e ∈ primeEdges A := (Finset.mem_filter.1 heB).1
    rcases (mem_primeEdges A e).1 heP with ⟨a, ha, b, hb, hab, rfl⟩ | ⟨v, w, hs, rfl⟩
    · exact absurd ((mk_mem_cUnitEdges (core A) a b).2 ⟨ha, hb, hab⟩) heU
    · have hvC := Erdos99.mem_of_mem_hullVertices hs.1
      have hwC := Erdos99.mem_of_mem_hullVertices hs.2.1
      have hne : dist v w ≠ 1 := fun h1 => heU ((mk_mem_cUnitEdges (core A) v w).2 ⟨hvC, hwC, h1⟩)
      have hT : IsEdgeT A v w := (hA.isCcwHullSide_core_iff_edgeT hTC v w).1 hs
      have hlong : 1 < dist v w := lt_of_le_of_ne (one_le_dist_of_edgeT hsep hT) (Ne.symm hne)
      refine ⟨(v, w), Finset.mem_filter.2 ⟨mem_edgesT.2 hT, hlong⟩, ?_⟩
      rcases (mem_bdryEdges_iff hP heP hf).1 heB with h1 | h1
      · show Erdos99.toC x ∈ pocket A v w
        unfold pocket
        rw [h1]
        exact hxf
      · exfalso
        have hab : Erdos99.toC v ≠ Erdos99.toC w := Erdos99.toC.injective.ne hs.2.2.1
        obtain ⟨z, hz⟩ := EstablishedExternalResults.exists_mem_openSegment hab
        obtain ⟨ρ, hρ, hright⟩ := leftFace_local_swap hP heP hz
        obtain ⟨y, hyb, hyim⟩ := exists_right_point hab hz hρ
        have hyL := hright y hyb hyim
        rw [h1] at hyL
        have h2 := im_wc_nonneg_of_mem_convexHull hs (interior_subset (hfI hyL))
        linarith

/-- **The outer face splits into caps and pockets**: if every edge of `conv T` has length at most `L`, the
rattlers of the unbounded face of `G` lie among the cap rattlers and the rattlers of the pockets of the long edges
of length at most `L`. -/
theorem IsLexMinimalOptimum.outer_subset {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hFb : ¬ Bornology.IsBounded F) {L : ℝ}
    (hL : ∀ v w : ℝ², IsEdgeT A v w → dist v w ≤ L) :
    (rattlers A).filter (fun x => Erdos99.toC x ∈ F) ⊆
      capRattlers A ∪ ((longEdgesT A).filter (fun p => dist p.1 p.2 ≤ L)).biUnion
        (fun p => pocketRattlers A p.1 p.2) := by
  intro x hx
  rw [Finset.mem_filter] at hx
  by_cases hxI : x ∈ interior (convexHull ℝ (diamPoints A : Set ℝ²))
  · apply Finset.mem_union_right
    obtain ⟨p, hp, hxp⟩ := h.exists_pocket_of_outer hF hFb hx.2 hxI
    rw [Finset.mem_biUnion]
    refine ⟨p, Finset.mem_filter.2 ⟨hp, hL _ _ (mem_edgesT.1 (Finset.mem_filter.1 hp).1)⟩, ?_⟩
    exact Finset.mem_filter.2 ⟨hx.1, hxp⟩
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx.1, hxI⟩)

/- ### `k5Bound` is continuous on `[0, 1)` -/

theorem k5Bound_eq (x : ℝ) : k5Bound x = 883 / 100 * x + x * (x / Real.sqrt (1 - x ^ 2)) := by
  unfold k5Bound
  rw [Real.tan_arcsin]

theorem continuousAt_k5Bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : ContinuousAt k5Bound x := by
  have hfun : k5Bound = fun y : ℝ => 883 / 100 * y + y * (y / Real.sqrt (1 - y ^ 2)) := by
    funext y
    exact k5Bound_eq y
  rw [hfun]
  have hs : Real.sqrt (1 - x ^ 2) ≠ 0 := by
    apply ne_of_gt
    apply Real.sqrt_pos.2
    nlinarith
  have h1 : ContinuousAt (fun y : ℝ => Real.sqrt (1 - y ^ 2)) x :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousAt
  have h2 : ContinuousAt (fun y : ℝ => y / Real.sqrt (1 - y ^ 2)) x := continuousAt_id.div h1 hs
  have h3 : ContinuousAt (fun y : ℝ => y * (y / Real.sqrt (1 - y ^ 2))) x := continuousAt_id.mul h2
  have h4 : ContinuousAt (fun y : ℝ => 883 / 100 * y) x := continuousAt_const.mul continuousAt_id
  exact h4.add h3

/- ### `KCOUNT:§K5` item 3 -/

/-- **`KCOUNT:§K5` item 3** (`K5Outer`) from `Bonnesen` (through Theorem K), `CAPS:C5(a)` and `BAYS:B4.2`. -/
theorem k5Outer_of_b42 (hBon : Bonnesen) (hC5 : C5aCaps) (hB42 : B42Pockets) : K5Outer := by
  intro δ hδ hδ1 θ hθ
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (155 * δ) ^ ((1 : ℝ) / 3) := ⟨_, rfl⟩
  rw [← hε]
  have h155 : 0 ≤ 155 * δ := by positivity
  have hε0 : 0 < ε := by
    rw [hε]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hε1 : ε < 1 := by
    rw [hε]
    exact Real.rpow_lt_one h155 hδ1 (by norm_num)
  have hε3 : ε ^ 3 = 155 * δ := by
    rw [hε, ← Real.rpow_natCast, ← Real.rpow_mul h155]
    norm_num
  -- `ε' ∈ (ε, 1)` with `k5Bound ε' < k5Bound ε + θ/2`
  obtain ⟨d, hd, hdc⟩ := Metric.continuousAt_iff.1 (continuousAt_k5Bound hε0.le hε1) (θ / 2) (by positivity)
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = ε + min d (1 - ε) / 2 := ⟨_, rfl⟩
  have hm0 : 0 < min d (1 - ε) := lt_min hd (by linarith)
  have hm1 : min d (1 - ε) ≤ 1 - ε := min_le_right _ _
  have hm2 : min d (1 - ε) ≤ d := min_le_left _ _
  have hεε' : ε < ε' := by rw [hε']; linarith
  have hε'1 : ε' < 1 := by rw [hε']; linarith
  have hε'0 : 0 < ε' := by linarith
  have hk : k5Bound ε' < k5Bound ε + θ / 2 := by
    have hdist : dist ε' ε < d := by
      rw [Real.dist_eq, hε', add_sub_cancel_left, abs_of_pos (by linarith)]
      linarith
    have h := hdc hdist
    rw [Real.dist_eq] at h
    linarith [le_abs_self (k5Bound ε' - k5Bound ε)]
  -- Theorem K at `ε'`
  have hε'3 : 0 < ε' ^ 3 := by positivity
  have hlt3 : ε ^ 3 < ε' ^ 3 := pow_lt_pow_left₀ hεε' hε0.le (by norm_num)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (1 - ε ^ 3 / ε' ^ 3) / 2 := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    have : ε ^ 3 / ε' ^ 3 < 1 := (div_lt_one hε'3).2 hlt3
    linarith
  obtain ⟨N1, hN1⟩ := theoremK_asymptotic hBon hε'0 hη0
  obtain ⟨N2, hN2⟩ := hC5 ε' hε'0 hε'1 (θ / 4) (by positivity)
  obtain ⟨N3, hN3⟩ := hB42 ε' hε'0 (θ / 4) (by positivity)
  refine ⟨max (max N1 N2) (max N3 1), fun n hn A h hC F hF hFb => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : N3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn4
  -- every edge of `conv T` is at most `ε' D`
  have hL : ∀ v w : ℝ², IsEdgeT A v w → dist v w ≤ ε' * Metric.diam (A : Set ℝ²) := by
    intro v w hT
    by_contra hcon
    push Not at hcon
    have hK := hN1 n hn1 A h v w hT hcon.le
    have hdiv : ε' ^ 3 * (ε ^ 3 / ε' ^ 3) = ε ^ 3 := mul_div_cancel₀ _ hε'3.ne'
    have key : ε' ^ 3 / 155 * (n : ℝ) * (1 - η) = (ε' ^ 3 + ε ^ 3) / 2 / 155 * n := by
      rw [hη]
      have e1 : ε' ^ 3 / 155 * (n : ℝ) * (1 - (1 - ε ^ 3 / ε' ^ 3) / 2) =
          (ε' ^ 3 + ε' ^ 3 * (ε ^ 3 / ε' ^ 3)) / 2 / 155 * n := by ring
      rw [e1, hdiv]
    have hδe : δ = ε ^ 3 / 155 := by rw [hε3]; ring
    have hgap : 0 < ((ε' ^ 3 + ε ^ 3) / 2 / 155 - δ) * (n : ℝ) := by
      refine mul_pos ?_ hnpos
      rw [hδe]
      linarith
    linarith
  -- the count
  have hsub := h.outer_subset hF hFb hL
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcardR : (((rattlers A).filter (fun x => Erdos99.toC x ∈ F)).card : ℝ) ≤
      ((capRattlers A).card : ℝ) +
        ((((longEdgesT A).filter (fun p => dist p.1 p.2 ≤ ε' * Metric.diam (A : Set ℝ²))).biUnion
          (fun p => pocketRattlers A p.1 p.2)).card : ℝ) := by
    exact_mod_cast hcard
  have hc := hN2 n hn2 A h hL
  have hp := hN3 n hn3 A h
  have hkb : k5Bound ε' = 883 / 100 * ε' + ε' * Real.tan (Real.arcsin ε') := rfl
  have hfin : (k5Bound ε' + θ / 2) * (n : ℝ) ≤ (k5Bound ε + θ) * n := by
    refine mul_le_mul_of_nonneg_right ?_ hnpos.le
    linarith
  rw [hkb] at hfin
  linarith

/- ### `KCOUNT:K0.1` with `K5Outer` discharged -/

/-- LC12's `KCOUNT:K0.1` composition (G3(o) fails along a sequence ⇒ case (H)), with `K5Outer` from
`k5Outer_of_b42`. -/
theorem isCaseH_of_lexMin_seq_LC15 (hR7 : RattlerFaceSeven) (hBon : Bonnesen) (hC5 : C5aCaps)
    (hB42 : B42Pockets) (hRF : RattlersPerFace) (hIso : Isoperimetric)
    {ν : ℕ → ℕ} {A : ℕ → Finset ℝ²} (hν : Filter.Tendsto ν Filter.atTop Filter.atTop)
    (hA : ∀ k, IsLexMinimalOptimum (ν k) (A k))
    (hδ : Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
      Filter.atTop (nhds 0)) :
    IsCaseH A :=
  isCaseH_of_lexMin_seq_LC12 hR7 (k5Outer_of_b42 hBon hC5 hB42) hRF hIso hν hA hδ

/-- LC12's `¬ G3oLex ⇒ (H)` along a sequence, with `K5Outer` from `k5Outer_of_b42`. -/
theorem caseH_of_not_G3oLex_LC15 (hR7 : RattlerFaceSeven) (hBon : Bonnesen) (hC5 : C5aCaps)
    (hB42 : B42Pockets) (hRF : RattlersPerFace) (hIso : Isoperimetric) (hG : ¬ G3oLex) :
    ∃ (ν : ℕ → ℕ) (A : ℕ → Finset ℝ²), Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k, IsLexMinimalOptimum (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0) ∧
      IsCaseH A :=
  caseH_of_not_G3oLex_LC12 hR7 (k5Outer_of_b42 hBon hC5 hB42) hRF hIso hG

end Erdos99Lean
