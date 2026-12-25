module

public import Erdos99Lean.Sides
public import Erdos99Lean.DiscLaw

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3: the rim law `WALLS2:Z6` for every face and several faces, and `WALLS2:Z7` (i)

Workspace file `data/erdos-99/lean/Erdos99Lean/Rim.lean` (stage 3, fifth push, 2026-12-04).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

Uses, from the Factory Droid chain (`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`,
Apache-2.0; their `NOTICE` credits N. Stewart's Erdos-99-Partial, Apache-2.0), vendored unchanged in
`data/erdos-99/lean/vendor/factory/`: `EstablishedExternalResults.IsPlaneGraph`, `bdryEdges`,
`Erdos99.cVerts`, `Erdos99.cUnitEdges`, `Erdos99.toC`, and the theorems
`Erdos99.cUnitEdges_isPlaneGraph` and `Erdos99.mem_cVerts`; the rest comes through `Sides.lean`
and push 3's `DiscLaw.lean` (their headers list it). None is stated with `Core01`'s redefined
`Erdos99.IsOptimal`, and none is one of the 30 trap declarations of `Core03`.

## Setting and words

As in `Sides.lean`: `A` is a pinned finite set with minimum distance at least 1 and no unit triangle,
`C = core A`, `T = diamPoints A`, `u = |unitEdges A|` (every unit pair of `A` joins two core points),
`G` the unit graph on `C`. For `R > 0`, `S^R = deepCore A R` is the set of core points farther than
`R` from `T` (push 3), and for a face `F` of `G` (bounded or the outer face) the rim count is
`a_F(R) = sideLenIn A (deepCore A R) F`, the number of edge-sides of `F` whose edge has both ends
in `S^R`. `ℓ(Y)` is the edge-side length of a face `Y` of `G` (`sideLen`); for a bounded face of a
set in normal form it is the number of corners (`IsFacePolygon.sideLen_eq`).

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `WALLS2:Z6` (rim law) for every face of `G`, bounded or outer: `a_F(R) < 4|C|/R` for a non-empty
  core (`IsPinned.rim_law_sides`), and for a finite set `𝓕` of faces
  `Σ_{F ∈ 𝓕} a_F(R) < 4|C|/R + 4|𝓕|` (`IsPinned.rim_law_faces`); the sharp forms
  `R (6 + a_F(R)) ≤ 2u` and `R (6 + Σ a_F(R) - 4|𝓕|) ≤ 2u` when `S^R ≠ ∅`. With an empty core the
  strict bound fails (`0 < 0`), hence the hypothesis `(core A).Nonempty`. For bounded faces with a
  face polygon it gives back push 3's `IsPinned.rim_law` (`IsPinned.rim_law_of_sides`).
* `WALLS2:Z7` (i) (deep faces): for a finite set `𝓨` of bounded faces of `G` all of whose boundary
  edges have both ends farther than `R` from `T`, `Σ_{Y ∈ 𝓨} (ℓ(Y) - 4) ≤ max(0, (4|C| - 8)/R - 6)`
  (`IsPinned.deep_faces`, the row's constant, from `|E(G)| ≤ 2|C| - 4`), so also `< 4|C|/R`
  (`IsPinned.deep_faces_lt`), and `R (6 + Σ (ℓ(Y) - 4)) ≤ 2u` when `𝓨 ≠ ∅`
  (`IsPinned.deep_faces_sharp`).

## Theorems, in plain words

* `sideLenIn_empty`: no edge has both ends in the empty set.
* `sideLenIn_eq_sideLen_of_bdry`: if every boundary edge of `F` has both ends in `S`, then
  `a_F(S) = ℓ(F)`.
* `three_le_card_of_two_le_card_edges`: a plane graph with two edges has at least three vertices.
* `four_le_sideLen_of_bounded`: a bounded face of `G` has `ℓ ≥ 4`.
* `rim_coarea`: the coarea step of push 3's rim law, abstracted: if `S^R ≠ ∅` and every `S` with
  `S^R ⊆ S ⊆ C` and `S ∩ T = ∅` has `K ≤ 2∂(S)`, then `R K ≤ 2u`.
* `IsPinned.rim_law_sides_sharp`, `IsPinned.rim_law_sides`: **`WALLS2:Z6` for one face of `G`,
  bounded or outer**, sharp form and the row's form (stated above).
* `IsFacePolygon.sideLenIn_deepCore`, `IsPinned.rim_law_of_sides`: on a face polygon `a_F(R)` is push
  3's `|sidesIn P S^R|`, and the new law gives back the first part of push 3's `IsPinned.rim_law`.
* `IsPinned.rim_law_faces_sharp`, `IsPinned.rim_law_faces`: **`WALLS2:Z6` for several faces**
  (stated above).
* `IsPinned.deep_faces_sharp`, `IsPinned.deep_faces`, `IsPinned.deep_faces_lt`: **`WALLS2:Z7` (i)**
  (stated above).
* `IsNormalForm.rim_law_sides`, `IsNormalForm.rim_law_faces`, `IsNormalForm.deep_faces`,
  `IsMinimalOptimum.rim_law_faces`, `IsMinimalOptimum.deep_faces`: the same for every set in normal
  form and for minimal optima.

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/-- No edge has both ends in the empty set. -/
theorem sideLenIn_empty (A : Finset ℝ²) (F : Set ℂ) : sideLenIn A ∅ F = 0 := by
  unfold sideLenIn
  rw [Finset.filter_false_of_mem, Finset.sum_empty]
  intro e _ h
  exact Finset.notMem_empty _ (h e.out.1 (Sym2.out_fst_mem e))

/-- If every boundary edge of `F` has both ends in `S`, then `a_F(S) = ℓ(F)`. -/
theorem sideLenIn_eq_sideLen_of_bdry {A S : Finset ℝ²}
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {F : Set ℂ} (hF : F ∈ coreFaces A)
    (hbd : ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) F,
      ∀ z ∈ e, Erdos99.toC.symm z ∈ S) :
    sideLenIn A S F = sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) F := by
  have hPl := Erdos99.cUnitEdges_isPlaneGraph (isSeparated_of_subset hsep (core_subset A))
  unfold sideLenIn sideLen
  exact Finset.sum_filter_of_ne fun e he hne =>
    hbd e ((one_le_edgeSides_iff hPl he hF).1 (Nat.one_le_iff_ne_zero.2 hne))

/-- A plane graph with two edges has at least three vertices. -/
theorem three_le_card_of_two_le_card_edges {V : Finset ℂ} {E : Finset (Sym2 ℂ)}
    (hP : EstablishedExternalResults.IsPlaneGraph V E) (h : 2 ≤ E.card) : 3 ≤ V.card := by
  obtain ⟨e1, he1, e2, he2, hne⟩ := Finset.one_lt_card.1 h
  induction e1 using Sym2.ind with
  | _ a b =>
    induction e2 using Sym2.ind with
    | _ c d =>
      have hab : a ≠ b := fun h => hP.not_diag _ he1 (Sym2.mk_isDiag_iff.2 h)
      have hcd : c ≠ d := fun h => hP.not_diag _ he2 (Sym2.mk_isDiag_iff.2 h)
      have ha := hP.mem_V _ he1 a (Sym2.mem_mk_left a b)
      have hb := hP.mem_V _ he1 b (Sym2.mem_mk_right a b)
      have hc := hP.mem_V _ he2 c (Sym2.mem_mk_left c d)
      have hd := hP.mem_V _ he2 d (Sym2.mem_mk_right c d)
      have key : ∃ x ∈ V, x ≠ a ∧ x ≠ b := by
        by_cases hca : c = a
        · subst hca
          exact ⟨d, hd, fun h => hcd h.symm, fun hdb => hne (by rw [hdb])⟩
        · by_cases hcb : c = b
          · subst hcb
            exact ⟨d, hd, fun hda => hne (by rw [hda, Sym2.eq_swap]), fun h => hcd h.symm⟩
          · exact ⟨c, hc, hca, hcb⟩
      obtain ⟨x, hx, hxa, hxb⟩ := key
      have hsub : ({a, b, x} : Finset ℂ) ⊆ V := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      have h3 : ({a, b, x} : Finset ℂ).card = 3 :=
        Finset.card_eq_three.2 ⟨a, b, x, hab, hxa.symm, hxb.symm, rfl⟩
      have := Finset.card_le_card hsub
      omega

/-- A bounded face of `G` has `ℓ ≥ 4`. -/
theorem four_le_sideLen_of_bounded {A : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) {Y : Set ℂ} (hY : Y ∈ coreFaces A) (hb : Bornology.IsBounded Y) :
    4 ≤ sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y := by
  obtain ⟨f0, hf0, hf0b⟩ := exists_unbounded_unitFace (core A)
    (isSeparated_of_subset hsep (core_subset A))
  exact four_le_unitSideLen hsep htf (core_subset A) hf0 hY (fun h => hf0b (h ▸ hb))

/-- **The coarea step of the rim law** (push 3's `rim_law` argument, abstracted). If `S^R` is
non-empty and every `S` with `S^R ⊆ S ⊆ C`, `S ∩ T = ∅` has `K ≤ 2 ∂(S)`, then `R K ≤ 2u`. -/
theorem rim_coarea (A : Finset ℝ²) (R : ℝ) (hR : 0 < R) (hne : (deepCore A R).Nonempty) (K : ℝ)
    (hK : ∀ S : Finset ℝ², S.Nonempty → deepCore A R ⊆ S → S ⊆ core A →
      (∀ p ∈ S, p ∉ diamPoints A) → K ≤ 2 * ((edgesLeaving A S).card : ℝ)) :
    R * K ≤ 2 * ((unitEdges A).card : ℝ) := by
  set ψ : ℝ² → ℝ := fun v => -Metric.infDist v (diamPoints A : Set ℝ²) with hψ
  have hψL : LipschitzWith 1 ψ := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [hψ, dist_neg_neg]
    exact (Metric.lipschitz_infDist_pt (diamPoints A : Set ℝ²)).dist_le_mul x y
  have hcut : ∀ r ∈ Set.Ioo (-R) 0, K / 2 ≤ ((edgesLeaving A (sublevelCore A ψ r)).card : ℝ) := by
    intro r hr
    have hsub : deepCore A R ⊆ sublevelCore A ψ r := by
      intro v hv
      have hv' := (mem_deepCore A R v).1 hv
      rw [mem_sublevelCore]
      refine ⟨hv'.1, ?_⟩
      show -Metric.infDist v (diamPoints A : Set ℝ²) < r
      linarith [hr.1, hv'.2]
    have hSC : sublevelCore A ψ r ⊆ core A := fun v hv => ((mem_sublevelCore A ψ r v).1 hv).1
    have hST : ∀ p ∈ sublevelCore A ψ r, p ∉ diamPoints A := by
      intro p hp hpT
      have h1 : -Metric.infDist p (diamPoints A : Set ℝ²) < r := ((mem_sublevelCore A ψ r p).1 hp).2
      rw [Metric.infDist_zero_of_mem (Finset.mem_coe.2 hpT)] at h1
      linarith [hr.2]
    have h := hK _ (hne.mono hsub) hsub hSC hST
    linarith
  have hint := intervalIntegral.integral_mono_on_of_le_Ioo (by linarith : -R ≤ (0 : ℝ))
    intervalIntegrable_const (intervalIntegrable_card_edgesLeaving A ψ (-R) 0) hcut
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, zero_add] at hint
  have hZ1 := coarea_sublevel A ψ hψL (-R) 0
  have hT : ((touchedEdges A ψ (-R) 0).card : ℝ) ≤ ((unitEdges A).card : ℝ) := by
    exact_mod_cast card_touchedEdges_le A ψ (-R) 0
  linarith

/- ### `WALLS2:Z6` for one face of `G`, bounded or outer -/

/-- **`WALLS2:Z6`, one face, sharp form.** For any face `F` of `G` (bounded or the outer face) and
`R > 0` with `S^R` non-empty: `R (6 + a_F(R)) ≤ 2u`, where `a_F(R)` counts the edge-sides of `F` with
both ends farther than `R` from `T`. -/
theorem IsPinned.rim_law_sides_sharp {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (R : ℝ) (hR : 0 < R) (hne : (deepCore A R).Nonempty) :
    R * (6 + (sideLenIn A (deepCore A R) F : ℝ)) ≤ 2 * ((unitEdges A).card : ℝ) := by
  refine rim_coarea A R hR hne _ fun S hS hsub hSC hST => ?_
  have h := hA.cut_ineq_one_face_sides hsep htf S hS hSC hST F hF
  have hmono : (sideLenIn A (deepCore A R) F : ℤ) ≤ (sideLenIn A S F : ℤ) := by
    exact_mod_cast sideLenIn_mono A hsub F
  have h' : (6 : ℤ) + (sideLenIn A (deepCore A R) F : ℤ) ≤ 2 * ((edgesLeaving A S).card : ℤ) := by
    linarith
  exact_mod_cast h'

/-- **`WALLS2:Z6` for every face of `G`** (bounded or outer): for `R > 0` and a non-empty core,
`a_F(R) < 4|C|/R`. (With an empty core the strict bound reads `0 < 0` and fails; then `G` has no
edges and `a_F(R) = 0`.) -/
theorem IsPinned.rim_law_sides {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hC : (core A).Nonempty) (R : ℝ) (hR : 0 < R) :
    (sideLenIn A (deepCore A R) F : ℝ) < 4 * ((core A).card : ℝ) / R := by
  have hU := card_unitEdges_add_two_le A hsep htf hC
  have hU' : ((unitEdges A).card : ℝ) + 2 ≤ 2 * ((core A).card : ℝ) := by exact_mod_cast hU
  have hC0 : (0 : ℝ) < ((core A).card : ℝ) := by exact_mod_cast hC.card_pos
  rw [lt_div_iff₀ hR]
  rcases (deepCore A R).eq_empty_or_nonempty with h0 | hne
  · rw [h0, sideLenIn_empty, Nat.cast_zero, zero_mul]
    linarith
  · have h := hA.rim_law_sides_sharp hsep htf hF R hR hne
    nlinarith

/-- On a face polygon, `a_F(R)` is push 3's count of sides with both ends in `S^R`. -/
theorem IsFacePolygon.sideLenIn_deepCore {A : Finset ℝ²} {F : Set ℂ} {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hF : F ∈ coreFaces A) (R : ℝ) :
    sideLenIn A (deepCore A R) F = (sidesIn P (deepCore A R)).card :=
  hP.sideLenIn_eq hsep hF _

/-- **Agreement with push 3:** for a bounded face with a face polygon, `IsPinned.rim_law_sides`
gives back the first part of `IsPinned.rim_law`. -/
theorem IsPinned.rim_law_of_sides {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hb : Bornology.IsBounded F) {P : Finset ℂ}
    (hP : IsFacePolygon A F P) (R : ℝ) (hR : 0 < R) :
    ((sidesIn P (deepCore A R)).card : ℝ) < 4 * ((core A).card : ℝ) / R := by
  have hC : (core A).Nonempty := by
    have h1 := Finset.card_le_card hP.1
    rw [cVerts_card] at h1
    have h4 := hP.four_le_card hsep htf hF hb
    exact Finset.card_pos.1 (by omega)
  rw [← hP.sideLenIn_deepCore hsep hF R]
  exact hA.rim_law_sides hsep htf hF hC R hR

/- ### `WALLS2:Z6` for several faces -/

/-- **`WALLS2:Z6`, several faces, sharp form.** For a finite set `𝓕` of faces of `G` and `R > 0`
with `S^R` non-empty: `R (6 + Σ_{F ∈ 𝓕} a_F(R) − 4|𝓕|) ≤ 2u`. -/
theorem IsPinned.rim_law_faces_sharp {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (𝓕 : Finset (Set ℂ)) (h𝓕 : ∀ F ∈ 𝓕, F ∈ coreFaces A) (R : ℝ) (hR : 0 < R)
    (hne : (deepCore A R).Nonempty) :
    R * (6 + ∑ F ∈ 𝓕, (sideLenIn A (deepCore A R) F : ℝ) - 4 * (𝓕.card : ℝ)) ≤
      2 * ((unitEdges A).card : ℝ) := by
  refine rim_coarea A R hR hne _ fun S hS hsub hSC hST => ?_
  have h := hA.cut_ineq_faces hsep htf S hS hSC hST 𝓕 h𝓕
  have hR' : ((6 + ∑ F ∈ 𝓕, (sideLenIn A S F : ℤ) - 4 * (𝓕.card : ℤ) : ℤ) : ℝ) ≤
      ((2 * ((edgesLeaving A S).card : ℤ) : ℤ) : ℝ) := Int.cast_le.2 h
  push_cast at hR'
  have hmono : ∑ F ∈ 𝓕, (sideLenIn A (deepCore A R) F : ℝ) ≤ ∑ F ∈ 𝓕, (sideLenIn A S F : ℝ) :=
    Finset.sum_le_sum fun F _ => by exact_mod_cast sideLenIn_mono A hsub F
  linarith

/-- **`WALLS2:Z6` for several faces:** for a finite set `𝓕` of faces of `G`, `R > 0` and a
non-empty core, `Σ_{F ∈ 𝓕} a_F(R) < 4|C|/R + 4|𝓕|`. -/
theorem IsPinned.rim_law_faces {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (𝓕 : Finset (Set ℂ)) (h𝓕 : ∀ F ∈ 𝓕, F ∈ coreFaces A) (hC : (core A).Nonempty)
    (R : ℝ) (hR : 0 < R) :
    ∑ F ∈ 𝓕, (sideLenIn A (deepCore A R) F : ℝ) < 4 * ((core A).card : ℝ) / R + 4 * (𝓕.card : ℝ) := by
  have hU := card_unitEdges_add_two_le A hsep htf hC
  have hU' : ((unitEdges A).card : ℝ) + 2 ≤ 2 * ((core A).card : ℝ) := by exact_mod_cast hU
  have hC0 : (0 : ℝ) < ((core A).card : ℝ) := by exact_mod_cast hC.card_pos
  have hdiv : 0 < 4 * ((core A).card : ℝ) / R := div_pos (by linarith) hR
  have hF0 : (0 : ℝ) ≤ 4 * (𝓕.card : ℝ) := by positivity
  rcases (deepCore A R).eq_empty_or_nonempty with h0 | hne
  · rw [h0]
    simp only [sideLenIn_empty, Nat.cast_zero, Finset.sum_const_zero]
    linarith
  · have h := hA.rim_law_faces_sharp hsep htf 𝓕 h𝓕 R hR hne
    have hlt : ∑ F ∈ 𝓕, (sideLenIn A (deepCore A R) F : ℝ) - 4 * (𝓕.card : ℝ) <
        4 * ((core A).card : ℝ) / R := by
      rw [lt_div_iff₀ hR]
      nlinarith
    linarith

/- ### `WALLS2:Z7` (i): deep bounded faces -/

/-- **`WALLS2:Z7` (i), sharp form.** For `R > 0` and a non-empty finite set `𝓨` of bounded faces of
`G` all of whose boundary edges have both ends farther than `R` from `T`:
`R (6 + Σ_{Y ∈ 𝓨} (ℓ(Y) − 4)) ≤ 2u`. -/
theorem IsPinned.deep_faces_sharp {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (R : ℝ) (hR : 0 < R)
    (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        R < Metric.infDist (Erdos99.toC.symm z) (diamPoints A : Set ℝ²))
    (hne : 𝓨.Nonempty) :
    R * (6 + ∑ Y ∈ 𝓨,
      ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4)) ≤
      2 * ((unitEdges A).card : ℝ) := by
  have hPl := Erdos99.cUnitEdges_isPlaneGraph (isSeparated_of_subset hsep (core_subset A))
  have hdeep : ∀ Y ∈ 𝓨, ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y,
      ∀ z ∈ e, Erdos99.toC.symm z ∈ deepCore A R := by
    intro Y hY e he z hz
    rw [mem_deepCore]
    refine ⟨Erdos99.mem_cVerts.1 (hPl.mem_V e (bdryEdges_subset _ Y he) z hz), (h𝓨 Y hY).2.2 e he z hz⟩
  have hsum : ∀ Y ∈ 𝓨, sideLenIn A (deepCore A R) Y =
      sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y :=
    fun Y hY => sideLenIn_eq_sideLen_of_bdry hsep (h𝓨 Y hY).1 (hdeep Y hY)
  obtain ⟨Y0, hY0⟩ := hne
  have hdne : (deepCore A R).Nonempty := by
    have h4 := four_le_sideLen_of_bounded hsep htf (h𝓨 Y0 hY0).1 (h𝓨 Y0 hY0).2.1
    have h2 := sideLen_le_two_mul_card_bdryEdges hPl (h𝓨 Y0 hY0).1
    obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega :
      0 < (EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y0).card)
    exact ⟨_, hdeep Y0 hY0 e he e.out.1 (Sym2.out_fst_mem e)⟩
  have h := hA.rim_law_faces_sharp hsep htf 𝓨 (fun Y hY => (h𝓨 Y hY).1) R hR hdne
  have heq : ∑ Y ∈ 𝓨, (sideLenIn A (deepCore A R) Y : ℝ) =
      ∑ Y ∈ 𝓨, (sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) :=
    Finset.sum_congr rfl fun Y hY => by rw [hsum Y hY]
  rw [heq] at h
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

/-- **`WALLS2:Z7` (i), the row's form:** for `R > 0` and any finite set `𝓨` of bounded faces of `G`
all of whose boundary edges have both ends farther than `R` from `T`:
`Σ_{Y ∈ 𝓨} (ℓ(Y) − 4) ≤ max(0, (4|C| − 8)/R − 6)` (the constant from `|E(G)| ≤ 2|C| − 4`). -/
theorem IsPinned.deep_faces {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (R : ℝ) (hR : 0 < R)
    (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        R < Metric.infDist (Erdos99.toC.symm z) (diamPoints A : Set ℝ²)) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      max 0 ((4 * ((core A).card : ℝ) - 8) / R - 6) := by
  rcases 𝓨.eq_empty_or_nonempty with h0 | hne
  · rw [h0, Finset.sum_empty]
    exact le_max_left _ _
  have hPl := Erdos99.cUnitEdges_isPlaneGraph (isSeparated_of_subset hsep (core_subset A))
  have h := hA.deep_faces_sharp hsep htf R hR 𝓨 h𝓨 hne
  obtain ⟨Y0, hY0⟩ := hne
  have hC3 : 3 ≤ (core A).card := by
    have h4 := four_le_sideLen_of_bounded hsep htf (h𝓨 Y0 hY0).1 (h𝓨 Y0 hY0).2.1
    have h2 := sideLen_le_two_mul_card_bdryEdges hPl (h𝓨 Y0 hY0).1
    have h3 := Finset.card_le_card (bdryEdges_subset (Erdos99.cUnitEdges (core A)) Y0)
    have h5 := three_le_card_of_two_le_card_edges hPl (by omega)
    rwa [cVerts_card] at h5
  have hU := card_unitEdges_add_four_le A hsep htf hC3
  have hU' : ((unitEdges A).card : ℝ) + 4 ≤ 2 * ((core A).card : ℝ) := by exact_mod_cast hU
  refine le_max_of_le_right ?_
  rw [le_sub_iff_add_le, le_div_iff₀ hR]
  nlinarith

/-- **`WALLS2:Z7` (i), the brief's strict form:** with a non-empty core,
`Σ_{Y ∈ 𝓨} (ℓ(Y) − 4) < 4|C|/R`. -/
theorem IsPinned.deep_faces_lt {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (R : ℝ) (hR : 0 < R)
    (hC : (core A).Nonempty) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        R < Metric.infDist (Erdos99.toC.symm z) (diamPoints A : Set ℝ²)) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) <
      4 * ((core A).card : ℝ) / R := by
  have h := hA.deep_faces hsep htf R hR 𝓨 h𝓨
  have hC0 : (0 : ℝ) < ((core A).card : ℝ) := by exact_mod_cast hC.card_pos
  have hdiv : 0 < 4 * ((core A).card : ℝ) / R := div_pos (by linarith) hR
  have hlt : (4 * ((core A).card : ℝ) - 8) / R - 6 < 4 * ((core A).card : ℝ) / R := by
    have : (4 * ((core A).card : ℝ) - 8) / R < 4 * ((core A).card : ℝ) / R :=
      div_lt_div_of_pos_right (by linarith) hR
    linarith
  exact lt_of_le_of_lt h (max_lt hdiv hlt)

/- ### The classes -/

theorem IsNormalForm.rim_law_sides {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hC : (core A).Nonempty) (R : ℝ) (hR : 0 < R) :
    (sideLenIn A (deepCore A R) F : ℝ) < 4 * ((core A).card : ℝ) / R :=
  hA.isPinned.rim_law_sides hsep htf hF hC R hR

theorem IsNormalForm.rim_law_faces {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (𝓕 : Finset (Set ℂ)) (h𝓕 : ∀ F ∈ 𝓕, F ∈ coreFaces A) (hC : (core A).Nonempty)
    (R : ℝ) (hR : 0 < R) :
    ∑ F ∈ 𝓕, (sideLenIn A (deepCore A R) F : ℝ) < 4 * ((core A).card : ℝ) / R + 4 * (𝓕.card : ℝ) :=
  hA.isPinned.rim_law_faces hsep htf 𝓕 h𝓕 hC R hR

theorem IsNormalForm.deep_faces {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (R : ℝ) (hR : 0 < R)
    (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        R < Metric.infDist (Erdos99.toC.symm z) (diamPoints A : Set ℝ²)) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      max 0 ((4 * ((core A).card : ℝ) - 8) / R - 6) :=
  hA.isPinned.deep_faces hsep htf R hR 𝓨 h𝓨

theorem IsMinimalOptimum.rim_law_faces {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A)
    (𝓕 : Finset (Set ℂ)) (h𝓕 : ∀ F ∈ 𝓕, F ∈ coreFaces A) (hC : (core A).Nonempty)
    (R : ℝ) (hR : 0 < R) :
    ∑ F ∈ 𝓕, (sideLenIn A (deepCore A R) F : ℝ) < 4 * ((core A).card : ℝ) / R + 4 * (𝓕.card : ℝ) :=
  h.isNormalForm.rim_law_faces h.isOptimal.sep h.triangleFree 𝓕 h𝓕 hC R hR

theorem IsMinimalOptimum.deep_faces {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A)
    (R : ℝ) (hR : 0 < R) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        R < Metric.infDist (Erdos99.toC.symm z) (diamPoints A : Set ℝ²)) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      max 0 ((4 * ((core A).card : ℝ) - 8) / R - 6) :=
  h.isNormalForm.deep_faces h.isOptimal.sep h.triangleFree R hR 𝓨 h𝓨

end Erdos99Lean
