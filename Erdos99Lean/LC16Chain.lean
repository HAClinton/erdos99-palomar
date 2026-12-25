module

public import Erdos99Lean.LC16Caps

@[expose] public section

/-!
# Erdős 99 in Lean, Lean catch-up push LC16 (part two): `RattlersPerFace` and `Isoperimetric` discharged

Workspace file `data/erdos-99/lean/Erdos99Lean/LC16Chain.lean` (Lean push LC16, 2026-12-16).
Built against formal-conjectures at the pin of `repo/data/catalog.json`.

## Rows proposed (the registry holds the reviewed verdict)

* `SCOPE:§2.4 Consequences (rattlers per face)`, the first inequality (`data/erdos-99/g3/SCOPE.md` §2.4): a bounded
  face `F` of `G` holds at most `(2/√3)·area(F)` rattlers. This is LC1's named hypothesis `RattlersPerFace`
  (`CaseH.lean`), its statement unchanged, proved here outright: `rattlersPerFace`.
* The isoperimetric inequality for convex polygons, LC1's named hypothesis `Isoperimetric` (`CaseH.lean`; classical,
  no registry row), its statement unchanged, proved here from the named hypothesis `Bonnesen` (`S0a.lean`):
  `isoperimetric_of_bonnesen` (Bonnesen's inequality `π²(R − r)² ≤ L² − 4πA` gives `4πA ≤ L²`).
* `KCOUNT:K0.1` G3(o) ⇒ (H): LC15's compositions with `C5aCaps` (LC16 part one), `RattlersPerFace` and
  `Isoperimetric` discharged. Three named hypotheses are left: `RattlerFaceSeven` (`P:Lemma 7`, last clause),
  `Bonnesen` (classical, 1921) and `B42Pockets` (`BAYS:B4.2`).

## Credit

`rattlersPerFace` is the write-up's proof (disjoint truncated cells of area at least `√3/2` inside the face): LC8's
`card_mul_le_volume` and `voronoiCell_subset_face` (`TruncCells.lean`; the Factory's `E99.DensityBound.voronoiCell`,
Apache-2.0, vendored). `isoperimetric_of_bonnesen` uses LC8's Cauchy formula for convex polygons
(`convexPerimeter_hull_eq`, `PolyPerimeter.lean`) and LC4's `Bonnesen`, `BonnesenAt` (`S0a.lean`). LC1's `cArea`,
`polyPerimeter`, `RattlersPerFace`, `Isoperimetric` (`CaseH.lean`); LC15's compositions (`K5Outer.lean`).

## Theorems, in plain words

* **`rattlersPerFace`**: for every lex-minimal optimum, every bounded face `F` of `G` holds at most `(2/√3)·area(F)`
  rattlers. That is LC1's `RattlersPerFace`.
* **`isoperimetric_of_bonnesen`**: `Bonnesen → Isoperimetric`: for a finite `S ⊆ ℂ` whose hull has interior points,
  `4π·area(int conv S) ≤ per(S)²`.
* `isCaseH_of_lexMin_seq_LC16`, `caseH_of_not_G3oLex_LC16`: LC15's `KCOUNT:K0.1` compositions under
  `RattlerFaceSeven`, `Bonnesen` and `B42Pockets` only.

Dialect: the site checker's (`context/checker-rules.md`); private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### `SCOPE:§2.4 Consequences (rattlers per face)` -/

/-- **`SCOPE:§2.4 Consequences (rattlers per face)`, first inequality** (LC1's `RattlersPerFace`): every bounded face
`F` of a lex-minimal optimum holds at most `(2/√3)·area(F)` rattlers. -/
theorem rattlersPerFace : RattlersPerFace := by
  intro n A h F hF hFb
  have hsep := h.1.1.sep
  have hsub : (rattlers A).filter (fun x => Erdos99.toC x ∈ F) ⊆ A :=
    fun y hy => ((mem_rattlers A y).1 (Finset.mem_filter.1 hy).1).1
  have hcells : ∀ y ∈ (rattlers A).filter (fun x => Erdos99.toC x ∈ F),
      E99.DensityBound.voronoiCell A y ⊆ Erdos99.toC ⁻¹' F := by
    intro y hy z hz
    obtain ⟨hyR, hyF⟩ := Finset.mem_filter.1 hy
    have hz' : Erdos99.toC z ∈ F := voronoiCell_subset_face hsep hyR hF hyF ⟨z, hz, rfl⟩
    exact hz'
  have hcount := card_mul_le_volume hsep hsub hcells
  have hbdd : Bornology.IsBounded (Erdos99.toC ⁻¹' F) :=
    Erdos99.toC.isometry.antilipschitz.isBounded_preimage hFb
  have hfin : MeasureTheory.volume (Erdos99.toC ⁻¹' F) ≠ ⊤ := hbdd.measure_lt_top.ne
  have hs0 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hN0 : (0 : ℝ) ≤ (((rattlers A).filter (fun x => Erdos99.toC x ∈ F)).card : ℝ) * (Real.sqrt 3 / 2) := by
    positivity
  have hreal := ENNReal.toReal_mono hfin hcount
  rw [ENNReal.toReal_ofReal hN0] at hreal
  show (((rattlers A).filter (fun x => Erdos99.toC x ∈ F)).card : ℝ) ≤ 2 / Real.sqrt 3 * cArea F
  unfold cArea
  rw [div_mul_eq_mul_div, le_div_iff₀ hs0]
  linarith

/- ### The isoperimetric inequality for convex polygons, from Bonnesen's inequality -/

/-- **The isoperimetric inequality for convex polygons** (LC1's `Isoperimetric`), from `Bonnesen`. -/
theorem isoperimetric_of_bonnesen (hBon : Bonnesen) : Isoperimetric := by
  intro S hS
  have hpre : ∀ s : Set ℂ, (Erdos99.toC.toHomeomorph : ℝ² → ℂ) ⁻¹' s = Erdos99.toC ⁻¹' s := fun s => rfl
  have hKc : IsCompact (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)) := by
    rw [← hpre]
    exact Erdos99.toC.toHomeomorph.isCompact_preimage.2 (S.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
  have hKconv : Convex ℝ (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)) := by
    intro x hx y hy a b ha hb hab
    show Erdos99.toC (a • x + b • y) ∈ convexHull ℝ (S : Set ℂ)
    rw [map_add, map_smul, map_smul]
    exact (convex_convexHull ℝ (S : Set ℂ)) hx hy ha hb hab
  have hKint : (interior (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ))).Nonempty := by
    obtain ⟨z, hz⟩ := hS
    have h := Erdos99.toC.toHomeomorph.preimage_interior (convexHull ℝ (S : Set ℂ))
    rw [hpre, hpre] at h
    refine ⟨Erdos99.toC.symm z, ?_⟩
    rw [← h]
    show Erdos99.toC (Erdos99.toC.symm z) ∈ interior (convexHull ℝ (S : Set ℂ))
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hz
  have hB : Real.pi ^ 2 * (encRadius (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)) -
      inRadius (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ))) ^ 2 ≤
      convexPerimeter (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)) ^ 2 -
        4 * Real.pi * planeArea (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)) := hBon _ hKc hKconv hKint
  rw [convexPerimeter_hull_eq hS] at hB
  have hmono : cArea (interior (convexHull ℝ (S : Set ℂ))) ≤
      planeArea (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)) := by
    unfold cArea planeArea
    exact ENNReal.toReal_mono hKc.measure_lt_top.ne
      (MeasureTheory.measure_mono (Set.preimage_mono interior_subset))
  have h1 : 0 ≤ Real.pi ^ 2 * (encRadius (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)) -
      inRadius (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ))) ^ 2 := by positivity
  have h4 : (0 : ℝ) ≤ 4 * Real.pi := by positivity
  have h2 := mul_le_mul_of_nonneg_left hmono h4
  linarith

/- ### `KCOUNT:K0.1` with three named hypotheses -/

/-- LC15's `KCOUNT:K0.1` composition (G3(o) fails along a sequence ⇒ case (H)) under `RattlerFaceSeven`, `Bonnesen`
and `B42Pockets` only. -/
theorem isCaseH_of_lexMin_seq_LC16 (hR7 : RattlerFaceSeven) (hBon : Bonnesen) (hB42 : B42Pockets)
    {ν : ℕ → ℕ} {A : ℕ → Finset ℝ²} (hν : Filter.Tendsto ν Filter.atTop Filter.atTop)
    (hA : ∀ k, IsLexMinimalOptimum (ν k) (A k))
    (hδ : Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
      Filter.atTop (nhds 0)) :
    IsCaseH A :=
  isCaseH_of_lexMin_seq_LC15 hR7 hBon (c5aCaps_of_bonnesen hBon) hB42 rattlersPerFace
    (isoperimetric_of_bonnesen hBon) hν hA hδ

/-- LC15's `¬ G3oLex ⇒ (H)` along a sequence under `RattlerFaceSeven`, `Bonnesen` and `B42Pockets` only. -/
theorem caseH_of_not_G3oLex_LC16 (hR7 : RattlerFaceSeven) (hBon : Bonnesen) (hB42 : B42Pockets)
    (hG : ¬ G3oLex) :
    ∃ (ν : ℕ → ℕ) (A : ℕ → Finset ℝ²), Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k, IsLexMinimalOptimum (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0) ∧
      IsCaseH A :=
  caseH_of_not_G3oLex_LC15 hR7 hBon (c5aCaps_of_bonnesen hBon) hB42 rattlersPerFace
    (isoperimetric_of_bonnesen hBon) hG

end Erdos99Lean
