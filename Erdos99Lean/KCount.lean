module

public import Erdos99Lean.Cut
public import Erdos99Lean.Coarea

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3: the count form of `KCOUNT:K2′` (`WALLS2:Z0` integrated by `WALLS2:Z1`)

Workspace file `data/erdos-99/lean/Erdos99Lean/KCount.lean` (stage 3, second push, 2026-12-03).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

The plane-graph facts behind `WALLS2:Z0` (`Cut.lean`) are the Factory chain's (commit `6ac62e9`,
Apache-2.0, vendored in `data/erdos-99/lean/vendor/factory/`). Of the Factory's theorems, only
`card_unitEdges_add_four_le` uses two directly (`EstablishedExternalResults.euler_ineq`,
`EstablishedExternalResults.isPlaneGraph_unitPairs`). The count form's derivation (SCOPING §4.1
item 1) was written by the stage 3 scoping run; it is not in the registry as a separate row.

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `KCOUNT:K2′`, PARTLY: its edge count `|U| ≥ (3 + a(I, F)/2)·d`, in the form
  `(6 + a′) · d ≤ 2 · #U` with `a′` counted in distinct boundary edges of `F` with both ends in
  `I`, `U` the unit pairs with an end where `φ < d` and an end where `φ > 0`, and `F` any face of the
  unit graph on the core. The literal statement of `KCOUNT:K2` (edge-disjoint paths, Menger) is
  not attempted.
* `WALLS2:Z1`, last sentence: `|E(G)| ≤ 2|C| - 4` when `|C| ≥ 3` (`card_unitEdges_add_four_le`), for any
  finite set with minimum distance at least 1 and no unit triangle. With `coarea_sublevel_le_card`
  (`Coarea.lean`) this completes the row.

## Setting and words

`A` is pinned (in particular, in normal form, or a minimal or lex-minimal optimum), has minimum
distance at least 1 and no unit triangle. `I` is a non-empty set of core points, `φ` a 1-Lipschitz
function with `φ ≤ 0` on `I` and `φ ≥ d` at every diametral point. For `0 < r ≤ d` the sublevel
set `S_r = {v ∈ C : φ v < r}` contains `I`, is a set of non-diametral core points, so `WALLS2:Z0`
(one-face form) gives `∂(S_r) ≥ 3 + a′(S_r, F)/2 ≥ 3 + a′(I, F)/2`; `WALLS2:Z1` integrates this
over `(0, d]`.

## Theorems, in plain words

* `intervalIntegrable_card_edgesLeaving`: `r ↦ ∂(S_r)` is interval integrable (a finite sum of
  indicators of intervals).
* `faceLenIn_mono`: `a′(S, F)` grows with `S`.
* `IsPinned.cut_sublevel`: for `0 < r ≤ d`, `∂(S_r) ≥ 3 + a′(I, F)/2`.
* `IsPinned.kcount`: `(6 + a′(I, F)) · d ≤ 2 · #U`, `U = touchedEdges A φ 0 d`.
* `IsPinned.kcount_dist`: the same with `φ = dist(·, I)`, under `d ≤ dist(p, I)` for every
  diametral point `p`.
* `IsNormalForm.kcount_dist`, `IsMinimalOptimum.kcount_dist`, `IsLexMinimalOptimum.kcount_dist`:
  the class corollaries.
* `card_unitEdges_add_four_le`: a triangle-free set with minimum distance at least 1 and at least
  3 core points has at most `2|C| - 4` unit pairs (two faces: one has at least 4 boundary edges,
  `plane_unit_count`; one face: Euler gives `e ≤ |C| - 1`).

Non-vacuity and sharpness: `CutExamples.lean` (`CutEx.kcount_nonvacuous`, `CutEx.kcount_sharp_A0`:
on sk35's `A0` with `I = {c0}` and `d = 1` the bound reads `6 ≤ 2 · #U` and holds with equality).

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

theorem intervalIntegrable_card_edgesLeaving (A : Finset ℝ²) (φ : ℝ² → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun r => ((edgesLeaving A (sublevelCore A φ r)).card : ℝ))
      MeasureTheory.volume a b := by
  have hfun : (fun r => ((edgesLeaving A (sublevelCore A φ r)).card : ℝ)) =
      ∑ e ∈ unitEdges A, (leaveSet φ e).indicator (fun _ => (1 : ℝ)) := by
    funext r
    rw [card_edgesLeaving_sublevelCore, Finset.sum_apply]
  rw [hfun]
  exact IntervalIntegrable.sum (unitEdges A) (fun e _ => intervalIntegrable_leaveSet φ e a b)

theorem faceLenIn_mono (A : Finset ℝ²) {S S' : Finset ℝ²} (h : S ⊆ S') (F : Set ℂ) :
    faceLenIn A S F ≤ faceLenIn A S' F := by
  unfold faceLenIn
  apply Finset.card_le_card
  intro e he
  rw [Finset.mem_filter] at he ⊢
  exact ⟨he.1, fun z hz => h (he.2 z hz)⟩

/-- **`WALLS2:Z0` on the sublevel sets.** For `0 < r ≤ d`, at least `3 + a′(I, F)/2` unit pairs
leave `S_r`. -/
theorem IsPinned.cut_sublevel {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (φ : ℝ² → ℝ) (I : Finset ℝ²) (hI : I.Nonempty) (hIC : I ⊆ core A) (hI0 : ∀ v ∈ I, φ v ≤ 0)
    (d : ℝ) (hD : ∀ p ∈ diamPoints A, d ≤ φ p) (F : Set ℂ) (hF : F ∈ coreFaces A)
    (r : ℝ) (hr0 : 0 < r) (hrd : r ≤ d) :
    3 + (faceLenIn A I F : ℝ) / 2 ≤ ((edgesLeaving A (sublevelCore A φ r)).card : ℝ) := by
  have hIS : I ⊆ sublevelCore A φ r := by
    intro v hv
    rw [mem_sublevelCore]
    exact ⟨hIC hv, lt_of_le_of_lt (hI0 v hv) hr0⟩
  have hSC : sublevelCore A φ r ⊆ core A := fun v hv => ((mem_sublevelCore A φ r v).1 hv).1
  have hST : ∀ p ∈ sublevelCore A φ r, p ∉ diamPoints A := by
    intro p hp hpd
    have h1 := ((mem_sublevelCore A φ r p).1 hp).2
    have h2 := hD p hpd
    linarith
  obtain ⟨v, hv⟩ := hI
  have h := hA.cut_ineq_one_face hsep htf (sublevelCore A φ r) ⟨v, hIS hv⟩ hSC hST F hF
  have hm := faceLenIn_mono A hIS F
  have h' : (6 : ℝ) + (faceLenIn A (sublevelCore A φ r) F : ℝ) ≤
      2 * ((edgesLeaving A (sublevelCore A φ r)).card : ℝ) := by
    exact_mod_cast h
  have hm' : (faceLenIn A I F : ℝ) ≤ (faceLenIn A (sublevelCore A φ r) F : ℝ) := by
    exact_mod_cast hm
  linarith

/-- **The count form of `KCOUNT:K2′`.** `(6 + a′(I, F)) · d ≤ 2 · #U`, where `U` is the set of unit
pairs with an end where `φ < d` and an end where `φ > 0`. -/
theorem IsPinned.kcount {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (φ : ℝ² → ℝ) (hφ : LipschitzWith 1 φ) (I : Finset ℝ²) (hI : I.Nonempty) (hIC : I ⊆ core A)
    (hI0 : ∀ v ∈ I, φ v ≤ 0) (d : ℝ) (hd : 0 ≤ d) (hD : ∀ p ∈ diamPoints A, d ≤ φ p)
    (F : Set ℂ) (hF : F ∈ coreFaces A) :
    (6 + (faceLenIn A I F : ℝ)) * d ≤ 2 * ((touchedEdges A φ 0 d).card : ℝ) := by
  have hZ1 := coarea_sublevel A φ hφ 0 d
  rw [intervalIntegral.integral_of_le hd] at hZ1
  have hlow := MeasureTheory.setIntegral_ge_of_const_le (μ := MeasureTheory.volume)
    (s := Set.Ioc (0 : ℝ) d) (c := 3 + (faceLenIn A I F : ℝ) / 2)
    (f := fun r => ((edgesLeaving A (sublevelCore A φ r)).card : ℝ)) measurableSet_Ioc
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    (fun r hr => hA.cut_sublevel hsep htf φ I hI hIC hI0 d hD F hF r hr.1 hr.2)
    (intervalIntegrable_card_edgesLeaving A φ 0 d).1
  rw [Real.volume_real_Ioc_of_le hd, sub_zero, smul_eq_mul] at hlow
  nlinarith [hlow, hZ1]

/-- **`KCOUNT:K2′`, count form, with `φ = dist(·, I)`.** If every diametral point is at distance at
least `d` from `I`, then `(6 + a′(I, F)) · d ≤ 2 · #U`. -/
theorem IsPinned.kcount_dist {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (I : Finset ℝ²) (hI : I.Nonempty) (hIC : I ⊆ core A) (d : ℝ) (hd : 0 ≤ d)
    (hD : ∀ p ∈ diamPoints A, d ≤ Metric.infDist p (I : Set ℝ²)) (F : Set ℂ) (hF : F ∈ coreFaces A) :
    (6 + (faceLenIn A I F : ℝ)) * d ≤
      2 * ((touchedEdges A (fun v => Metric.infDist v (I : Set ℝ²)) 0 d).card : ℝ) :=
  hA.kcount hsep htf _ (Metric.lipschitz_infDist_pt (I : Set ℝ²)) I hI hIC
    (fun _ hv => (Metric.infDist_zero_of_mem (Finset.mem_coe.2 hv)).le) d hd hD F hF

theorem IsNormalForm.kcount_dist {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (I : Finset ℝ²) (hI : I.Nonempty) (hIC : I ⊆ core A) (d : ℝ) (hd : 0 ≤ d)
    (hD : ∀ p ∈ diamPoints A, d ≤ Metric.infDist p (I : Set ℝ²)) (F : Set ℂ) (hF : F ∈ coreFaces A) :
    (6 + (faceLenIn A I F : ℝ)) * d ≤
      2 * ((touchedEdges A (fun v => Metric.infDist v (I : Set ℝ²)) 0 d).card : ℝ) :=
  hA.isPinned.kcount_dist hsep htf I hI hIC d hd hD F hF

theorem IsMinimalOptimum.kcount_dist {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A)
    (I : Finset ℝ²) (hI : I.Nonempty) (hIC : I ⊆ core A) (d : ℝ) (hd : 0 ≤ d)
    (hD : ∀ p ∈ diamPoints A, d ≤ Metric.infDist p (I : Set ℝ²)) (F : Set ℂ) (hF : F ∈ coreFaces A) :
    (6 + (faceLenIn A I F : ℝ)) * d ≤
      2 * ((touchedEdges A (fun v => Metric.infDist v (I : Set ℝ²)) 0 d).card : ℝ) :=
  h.isNormalForm.kcount_dist h.isOptimal.sep h.triangleFree I hI hIC d hd hD F hF

theorem IsLexMinimalOptimum.kcount_dist {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
    (I : Finset ℝ²) (hI : I.Nonempty) (hIC : I ⊆ core A) (d : ℝ) (hd : 0 ≤ d)
    (hD : ∀ p ∈ diamPoints A, d ≤ Metric.infDist p (I : Set ℝ²)) (F : Set ℂ) (hF : F ∈ coreFaces A) :
    (6 + (faceLenIn A I F : ℝ)) * d ≤
      2 * ((touchedEdges A (fun v => Metric.infDist v (I : Set ℝ²)) 0 d).card : ℝ) :=
  h.isMinimalOptimum.kcount_dist I hI hIC d hd hD F hF

/- ### `WALLS2:Z1`, last sentence -/

/-- **`WALLS2:Z1`, last sentence.** A triangle-free set with minimum distance at least 1 whose core
has at least 3 points has at most `2|C| - 4` unit pairs. -/
theorem card_unitEdges_add_four_le (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (hC : 3 ≤ (core A).card) :
    (unitEdges A).card + 4 ≤ 2 * (core A).card := by
  have hCA : core A ⊆ A := core_subset A
  have hS : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep hCA
  have hX := Erdos99.cVerts_sep hS
  have htri := Erdos99.cVerts_tri (not_hasUnitTriangle_of_subset htf hCA)
  have hCne : (core A).Nonempty := Finset.card_pos.1 (by omega)
  have hne : (Erdos99.cVerts (core A)).Nonempty := hCne.image _
  have hv : (Erdos99.cVerts (core A)).card = (core A).card := cVerts_card (core A)
  have he : (EstablishedExternalResults.unitPairs (Erdos99.cVerts (core A))).card =
      (unitEdges A).card := by
    have h1 : (EstablishedExternalResults.unitPairs (Erdos99.cVerts (core A))).card =
        (edgesWithin A (core A)).card := card_cUnitEdges_eq_edgesWithin A (core A) hCA
    rw [h1]
    congr 1
    ext e
    induction e using Sym2.ind with
    | _ p q =>
      rw [mk_mem_edgesWithin, mk_mem_unitEdges]
      constructor
      · exact fun h => h.1
      · intro h
        exact ⟨h, (mem_core A p).2 ⟨h.1, q, h.2.1, h.2.2⟩,
          (mem_core A q).2 ⟨h.2.1, p, h.1, by rw [dist_comm]; exact h.2.2⟩⟩
  obtain ⟨f0, hf0, -⟩ := exists_unbounded_unitFace (core A) hS
  by_cases h1 : ∃ f1 ∈ unitFaces (core A), f1 ≠ f0
  · obtain ⟨f1, hf1, hne1⟩ := h1
    have hc := plane_unit_count _ hX htri hne f1 hf1 ∅
      (fun f hf => absurd hf (Finset.notMem_empty f))
    have h4 : 4 ≤ planeFaceLen (Erdos99.cVerts (core A)) f1 :=
      four_le_bdryEdges_of_ne _ hX htri hf0 hf1 hne1
    rw [Finset.sum_empty, add_zero] at hc
    omega
  · simp only [not_exists, not_and, ne_eq, not_not] at h1
    have hP := EstablishedExternalResults.isPlaneGraph_unitPairs hX
    have heul := EstablishedExternalResults.euler_ineq _ rfl hP hne
    have hle : (EstablishedExternalResults.faces (Erdos99.cVerts (core A))
        (EstablishedExternalResults.unitPairs (Erdos99.cVerts (core A)))).encard ≤ 1 := by
      rw [Set.encard_le_one_iff]
      intro a b ha hb
      rw [h1 a ha, h1 b hb]
    have h2 : ((EstablishedExternalResults.unitPairs (Erdos99.cVerts (core A))).card : ℕ∞) + 2 ≤
        1 + ((Erdos99.cVerts (core A)).card : ℕ∞) := heul.trans (by gcongr)
    have h3 : (EstablishedExternalResults.unitPairs (Erdos99.cVerts (core A))).card + 2 ≤
        1 + (Erdos99.cVerts (core A)).card := by
      exact_mod_cast h2
    omega

end Erdos99Lean
