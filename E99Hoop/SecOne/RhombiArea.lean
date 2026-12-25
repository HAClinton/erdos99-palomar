module

public import Erdos99Lean.TruncCells
public import Erdos99Lean.Cut
public import Erdos99Lean.Hopf
public import Erdos99Lean.DiamBounds
public import Reduction.Core02

@[expose] public section

/-!
# Section 1.3.2, (1.15) and (1.16): the rhombi of a lex-minimal optimum are nearly lattice rhombi

Text: `data/erdos-99/hoop/gainreview/frozen/CHAIN2.md`, lines 409 to 426, by the route S4 of
`data/erdos-99/hoop/leanplan/h1/RESULT.md`. `D` is the diameter of `A`, `h = √3/2`, the rhombi are
`Erdos99.rhombi (core A)`. Private; the Lean version of a finished proof.

## Main theorems, in plain words

* `rhombusArea_eq`: the area of the hull of a unit rhombus `{a, a+u, a+w, a+u+w}` is `|cr u w|`, whichever
  representation is taken. `rhombusArea_bounds`: for a rhombus of the core it is in `(√3/2, 1]`.
* `packing_le`: `h * #rattlers + Σ area Q ≤ π (D + 2/√3)^2 / 4` for every 1-separated triangle-free set: the truncated
  Voronoi cells of the rattlers and the open rhombi are disjoint, and their union lies in a compact set of diameter
  at most `D + 2/√3`; then the isodiametric inequality (no perimeter is needed).
* `sum_area_sub_le`: (1.15), `Σ (area Q - √3/2) ≤ 10 D`, from the count `v ≤ #rhombi + 2 #edgesT + 1`, taken here as
  the hypothesis `hcount`.
* `card_flat_le`: (1.16), at most `40 D / η` rhombi have a representation with `|⟪u, w⟫| < 1/2 - η`.
* `sum_defect_le`: the total defect is at most `10240 D`; `track_clustering_core` is the Factory's
  `track_clustering` with this bound put in.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace E99Hoop.SecOne

open Erdos99Lean

/-- The area of the convex hull of a finite set `Q` (used for unit rhombi). -/
noncomputable def rhombusArea (Q : Finset ℝ²) : ℝ :=
  (MeasureTheory.volume (convexHull ℝ (Q : Set ℝ²))).toReal

/- ### The area of one rhombus -/

theorem convex_paraClosed (a u w : ℝ²) : Convex ℝ (Erdos99.paraClosed a u w) := by
  rintro _ ⟨s, t, h1, h2, h3, h4, rfl⟩ _ ⟨s', t', h1', h2', h3', h4', rfl⟩ α β hα hβ hαβ
  obtain ⟨c1, c2⟩ := convex_Icc (0 : ℝ) 1 ⟨h1, h2⟩ ⟨h1', h2'⟩ hα hβ hαβ
  obtain ⟨c3, c4⟩ := convex_Icc (0 : ℝ) 1 ⟨h3, h4⟩ ⟨h3', h4'⟩ hα hβ hαβ
  simp only [smul_eq_mul] at c1 c2 c3 c4
  refine ⟨α * s + β * s', α * t + β * t', c1, c2, c3, c4, ?_⟩
  have hβ' : β = 1 - α := by linarith
  subst hβ'
  module

theorem vertices_subset_paraClosed (a u w : ℝ²) :
    ((({a, a + u, a + w, a + u + w} : Finset ℝ²)) : Set ℝ²) ⊆ Erdos99.paraClosed a u w := by
  intro z hz
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact ⟨0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by simp⟩
  · exact ⟨1, 0, zero_le_one, le_rfl, le_rfl, zero_le_one, by simp⟩
  · exact ⟨0, 1, le_rfl, zero_le_one, zero_le_one, le_rfl, by simp⟩
  · exact ⟨1, 1, zero_le_one, le_rfl, zero_le_one, le_rfl, by simp⟩

theorem volume_hull_rep (a u w : ℝ²) :
    MeasureTheory.volume (convexHull ℝ ((({a, a + u, a + w, a + u + w} : Finset ℝ²)) : Set ℝ²)) =
      ENNReal.ofReal |Erdos99.cr u w| := by
  apply le_antisymm
  · have hsub : convexHull ℝ ((({a, a + u, a + w, a + u + w} : Finset ℝ²)) : Set ℝ²) ⊆
        closure (Erdos99.paraOpen a u w) :=
      (convexHull_min (vertices_subset_paraClosed a u w) (convex_paraClosed a u w)).trans
        (Erdos99.paraClosed_subset_closure a u w)
    have hcl : closure (Erdos99.paraOpen a u w) ⊆
        Erdos99.paraOpen a u w ∪ frontier (Erdos99.paraOpen a u w) := by
      rw [closure_eq_self_union_frontier]
    calc _ ≤ MeasureTheory.volume (Erdos99.paraOpen a u w ∪ frontier (Erdos99.paraOpen a u w)) :=
          MeasureTheory.measure_mono (hsub.trans hcl)
      _ ≤ MeasureTheory.volume (Erdos99.paraOpen a u w) +
          MeasureTheory.volume (frontier (Erdos99.paraOpen a u w)) := MeasureTheory.measure_union_le _ _
      _ = ENNReal.ofReal |Erdos99.cr u w| := by
          rw [(Erdos99.convex_paraOpen a u w).addHaar_frontier MeasureTheory.volume, add_zero,
            Erdos99.volume_paraOpen]
  · rw [← Erdos99.volume_paraOpen a u w]
    refine MeasureTheory.measure_mono ((Erdos99.paraOpen_subset_paraClosed a u w).trans
      ((Erdos99.paraClosed_subset_convexHull a u w).trans (convexHull_mono ?_)))
    intro v hv
    simpa using hv

/-- The area of a rhombus is `|cr u w|` for every representation. -/
theorem rhombusArea_eq (a u w : ℝ²) :
    rhombusArea {a, a + u, a + w, a + u + w} = |Erdos99.cr u w| := by
  unfold rhombusArea
  rw [volume_hull_rep, ENNReal.toReal_ofReal (abs_nonneg _)]

theorem sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem abs_cr_sq {u w : ℝ²} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    |Erdos99.cr u w| ^ 2 + |inner ℝ u w| ^ 2 = 1 := by
  have h := Erdos99.cr_sq_add_inner_sq u w
  rw [hu, hw] at h
  rw [sq_abs, sq_abs]
  linarith

theorem abs_cr_bounds {u w : ℝ²} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hi : |inner ℝ u w| < 1 / 2) :
    Real.sqrt 3 / 2 < |Erdos99.cr u w| ∧ |Erdos99.cr u w| ≤ 1 := by
  have h := abs_cr_sq hu hw
  have h0 := abs_nonneg (inner ℝ u w)
  have h1 := abs_nonneg (Erdos99.cr u w)
  have h3 := sqrt3_sq
  have h4 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

/-- `HasMinDist1` and triangle-freeness pass to the core. -/
theorem core_sep {A : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) :
    ∀ p ∈ core A, ∀ q ∈ core A, p ≠ q → 1 ≤ dist p q :=
  fun p hp q hq => hsep p (core_subset A hp) q (core_subset A hq)

/-- Every rhombus of the core has a representation, and its area is in `(√3/2, 1]`. -/
theorem rhombusArea_bounds {A : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) {Q : Finset ℝ²} (hQ : Q ∈ Erdos99.rhombi (core A)) :
    Real.sqrt 3 / 2 < rhombusArea Q ∧ rhombusArea Q ≤ 1 := by
  obtain ⟨a, u, w, rfl, hu, hw, hi⟩ :=
    Erdos99.rhombus_rep (core_sep hsep) (not_hasUnitTriangle_of_subset htf (core_subset A)) hQ
  rw [rhombusArea_eq]
  exact abs_cr_bounds hu hw hi

/- ### Cells of rattlers and open rhombi are disjoint -/

theorem cell_disjoint_rhombus {A : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    {x : ℝ²} (hx : x ∈ rattlers A) {a u w : ℝ²}
    (hV : ({a, a + u, a + w, a + u + w} : Finset ℝ²) ⊆ core A) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hi : |inner ℝ u w| < 1 / 2) :
    Disjoint (E99.DensityBound.voronoiCell A x) (Erdos99.paraOpen a u w) := by
  have hxA : x ∈ A := (Finset.mem_sdiff.1 hx).1
  have hxC : x ∉ core A := (Finset.mem_sdiff.1 hx).2
  have hcr := Erdos99.cr_ne_zero_of_rep hu hw hi
  rw [Set.disjoint_left]
  intro y hy hyP
  have hyx : dist y x ^ 2 < 1 / 3 := hy.1
  have hxP : x ∉ Erdos99.paraOpen a u w := fun h =>
    hxC (hV (Erdos99.mem_of_mem_paraClosed hsep hu hw (hV.trans (core_subset A)) hxA
      (Erdos99.paraOpen_subset_paraClosed a u w h)))
  obtain ⟨z, hz, hzc, hzo⟩ := Erdos99.exists_mem_segment_diff hcr hyP hxP
  have hzx : dist x z ≤ dist y x := by
    have h1 := dist_add_dist_of_mem_segment hz
    have h2 := dist_nonneg (x := y) (y := z)
    rw [dist_comm x z]
    linarith
  have key : ∀ p ∈ core A, ∀ q ∈ core A, dist p q = 1 → z ∈ segment ℝ p q → False := by
    intro p hp q hq hpq hzs
    have h1 := hsep x hxA p (core_subset A hp) (fun h => hxC (h ▸ hp))
    have h2 := hsep x hxA q (core_subset A hq) (fun h => hxC (h ▸ hq))
    have h3 := dist_sq_segment_ge hpq.le h1 h2 hzs
    nlinarith [dist_nonneg (x := x) (y := z)]
  have m1 : a ∈ core A := hV (by simp)
  have m2 : a + u ∈ core A := hV (by simp)
  have m3 : a + w ∈ core A := hV (by simp)
  have m4 : a + u + w ∈ core A := hV (by simp)
  rcases Erdos99.mem_sides_of_mem_paraClosed hzc hzo with h | h | h | h
  · exact key _ m1 _ m2 (by simp [hu]) h
  · exact key _ m2 _ m4 (by simp [hw]) h
  · refine key _ m3 _ m4 ?_ h
    rw [show a + u + w = (a + w) + u by abel]
    simp [hu]
  · exact key _ m1 _ m3 (by simp [hw]) h

/- ### The packing inequality -/

/-- `h * #rattlers + Σ area Q ≤ π (D + 2/√3)^2 / 4`. -/
theorem packing_le {A : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) (hne : A.Nonempty) :
    ((rattlers A).card : ℝ) * (Real.sqrt 3 / 2) +
        ∑ Q ∈ Erdos99.rhombi (core A), rhombusArea Q ≤
      Real.pi * (Metric.diam (A : Set ℝ²) + 2 * (Real.sqrt 3)⁻¹) ^ 2 / 4 := by
  set D := Metric.diam (A : Set ℝ²) with hD
  set ρ : ℝ := (Real.sqrt 3)⁻¹ with hρdef
  have hρ : 0 ≤ ρ := by positivity
  have hρ2 : ρ ^ 2 = 1 / 3 := by rw [hρdef, inv_pow, sqrt3_sq]; norm_num
  have hrepQ := fun Q (hQ : Q ∈ Erdos99.rhombi (core A)) =>
    Erdos99.rhombus_rep (core_sep hsep) (not_hasUnitTriangle_of_subset htf (core_subset A)) hQ
  choose! a U W hrep hu hw hi using hrepQ
  have hsubX : ∀ Q ∈ Erdos99.rhombi (core A), Q ⊆ core A ∧ Q.card = 4 := fun Q hQ =>
    Finset.mem_powersetCard.1 (Finset.mem_filter.1 hQ).1
  set P : Finset ℝ² → Set ℝ² := fun Q => Erdos99.paraOpen (a Q) (U Q) (W Q) with hP
  have hPm : ∀ Q ∈ Erdos99.rhombi (core A), MeasurableSet (P Q) := fun Q hQ =>
    (Erdos99.isOpen_paraOpen (Erdos99.cr_ne_zero_of_rep (hu Q hQ) (hw Q hQ) (hi Q hQ))).measurableSet
  have hdisj : (↑(Erdos99.rhombi (core A)) : Set (Finset ℝ²)).PairwiseDisjoint P := by
    intro Q hQ Q' hQ' hne
    have h1 := hsubX Q hQ
    have h2 := hsubX Q' hQ'
    rw [hrep Q hQ] at h1 hne
    rw [hrep Q' hQ'] at h2 hne
    exact Erdos99.paraOpen_disjoint (core_sep hsep) h1.1 (hu Q hQ) (hw Q hQ) (hi Q hQ) h2.1 (hu Q' hQ')
      (hw Q' hQ') (hi Q' hQ') h2.2 hne
  set K : Set ℝ² := Metric.cthickening ρ (convexHull ℝ (A : Set ℝ²)) with hK
  have hcomp : IsCompact (convexHull ℝ (A : Set ℝ²)) := A.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hKc : IsCompact K := hcomp.cthickening
  have hAK : (A : Set ℝ²) ⊆ K := (subset_convexHull ℝ _).trans (Metric.self_subset_cthickening _)
  have hKd : ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ D + 2 * ρ := by
    intro p hp q hq
    rw [hK, hcomp.cthickening_eq_biUnion_closedBall hρ] at hp hq
    obtain ⟨p', hp', hpp⟩ := Set.mem_iUnion₂.1 hp
    obtain ⟨q', hq', hqq⟩ := Set.mem_iUnion₂.1 hq
    rw [Metric.mem_closedBall] at hpp hqq
    have h1 : dist p' q' ≤ D := by
      have := Metric.dist_le_diam_of_mem hcomp.isBounded hp' hq'
      rwa [convexHull_diam] at this
    have h2 := dist_triangle4 p p' q' q
    rw [dist_comm q' q] at h2
    linarith
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  have hKv := Erdos99.volume_le_of_isCompact hKc ((Finset.coe_nonempty.2 hne).mono hAK)
    (by positivity : 0 ≤ D + 2 * ρ) hKd
  set S1 : Set ℝ² := ⋃ x ∈ rattlers A, E99.DensityBound.voronoiCell A x with hS1
  set S2 : Set ℝ² := ⋃ Q ∈ Erdos99.rhombi (core A), P Q with hS2
  have hratt : rattlers A ⊆ A := Finset.sdiff_subset
  have h1K : S1 ⊆ K := by
    refine Set.iUnion₂_subset fun x hx z hz => ?_
    have h1 : dist z x ^ 2 < 1 / 3 := hz.1
    refine Metric.mem_cthickening_of_dist_le z x ρ _ (subset_convexHull ℝ _ (hratt hx)) ?_
    nlinarith [dist_nonneg (x := z) (y := x)]
  have h2K : S2 ⊆ K := by
    refine Set.iUnion₂_subset fun Q hQ => ?_
    refine Set.Subset.trans ?_ (Metric.self_subset_cthickening _)
    refine (Erdos99.paraOpen_subset_paraClosed _ _ _).trans
      ((Erdos99.paraClosed_subset_convexHull _ _ _).trans (convexHull_mono ?_))
    intro v hv
    have h1 := (hsubX Q hQ).1
    rw [hrep Q hQ] at h1
    exact core_subset A (h1 (by simpa using hv))
  have h12 : Disjoint S1 S2 := by
    rw [hS1, hS2, Set.disjoint_iUnion₂_left]
    intro x hx
    rw [Set.disjoint_iUnion₂_right]
    intro Q hQ
    have h1 := (hsubX Q hQ).1
    rw [hrep Q hQ] at h1
    exact cell_disjoint_rhombus hsep hx h1 (hu Q hQ) (hw Q hQ) (hi Q hQ)
  have hS2m : MeasurableSet S2 := Finset.measurableSet_biUnion _ hPm
  have hv1 : ENNReal.ofReal (((rattlers A).card : ℝ) * (Real.sqrt 3 / 2)) ≤ MeasureTheory.volume S1 :=
    card_mul_le_volume hsep hratt fun y hy =>
      Set.subset_biUnion_of_mem (u := fun x => E99.DensityBound.voronoiCell A x) hy
  have hv2 : MeasureTheory.volume S2 =
      ENNReal.ofReal (∑ Q ∈ Erdos99.rhombi (core A), rhombusArea Q) := by
    rw [hS2, MeasureTheory.measure_biUnion_finset hdisj hPm,
      ENNReal.ofReal_sum_of_nonneg (f := rhombusArea) (fun Q _ => ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    have h1 : rhombusArea Q = |Erdos99.cr (U Q) (W Q)| := by
      conv_lhs => rw [hrep Q hQ]
      exact rhombusArea_eq _ _ _
    rw [h1, hP]
    exact Erdos99.volume_paraOpen _ _ _
  have hs0 : 0 ≤ ∑ Q ∈ Erdos99.rhombi (core A), rhombusArea Q :=
    Finset.sum_nonneg fun Q _ => ENNReal.toReal_nonneg
  have htot : ENNReal.ofReal (((rattlers A).card : ℝ) * (Real.sqrt 3 / 2) +
      ∑ Q ∈ Erdos99.rhombi (core A), rhombusArea Q) ≤
      ENNReal.ofReal (Real.pi * (D + 2 * ρ) ^ 2 / 4) := by
    rw [ENNReal.ofReal_add (by positivity) hs0, ← hv2]
    calc _ ≤ MeasureTheory.volume S1 + MeasureTheory.volume S2 := by gcongr
      _ = MeasureTheory.volume (S1 ∪ S2) := (MeasureTheory.measure_union h12 hS2m).symm
      _ ≤ MeasureTheory.volume K := MeasureTheory.measure_mono (Set.union_subset h1K h2K)
      _ ≤ _ := hKv
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 htot

/- ### (1.15) -/

/-- `π D² / 4 ≤ (√3/2) n` for an optimal set (the lattice comparison). -/
theorem pi_diam_sq_le {n : ℕ} {A : Finset ℝ²} (hA : IsOptimal n A) :
    Real.pi * Metric.diam (A : Set ℝ²) ^ 2 / 4 ≤ (n : ℝ) * (Real.sqrt 3 / 2) := by
  have h := hA.diam_le_sharp
  have hpi := Real.pi_pos
  have h0 : (0 : ℝ) ≤ 2 * Real.sqrt 3 * n / Real.pi := by positivity
  have h1 : Metric.diam (A : Set ℝ²) ^ 2 ≤ 2 * Real.sqrt 3 * n / Real.pi := by
    rw [← Real.sq_sqrt h0]
    exact pow_le_pow_left₀ Metric.diam_nonneg h 2
  rw [le_div_iff₀ hpi] at h1
  linarith

/-- **(1.15)**, `Σ (area Q - √3/2) ≤ 10 D`, from the count of the core. -/
theorem sum_area_sub_le {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A)
    (hcount : (core A).card ≤ (Erdos99.rhombi (core A)).card + 2 * (edgesT A).card + 1) :
    ∑ Q ∈ Erdos99.rhombi (core A), (rhombusArea Q - Real.sqrt 3 / 2) ≤
      10 * Metric.diam (A : Set ℝ²) := by
  have hO := hA.isMinimalOptimum.isOptimal
  have htf := hA.isMinimalOptimum.triangleFree
  have hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q := fun p hp q hq hpq => hO.2.1.1 p hp q hq hpq
  have hne : A.Nonempty := (core_nonempty A hO.2.1).mono (core_subset A)
  have hp := packing_le hsep htf hne
  have hl := pi_diam_sq_le hO
  have hq := hA.card_edgesT_le_pi_mul_diam
  have hD1 := one_le_diam A hO.2.1
  have hcard : ((rattlers A).card : ℝ) + ((core A).card : ℝ) = n := by
    have h1 := Finset.card_sdiff_add_card_eq_card (core_subset A)
    rw [hO.1] at h1
    exact_mod_cast h1
  have hc : ((core A).card : ℝ) ≤ ((Erdos99.rhombi (core A)).card : ℝ) + 2 * ((edgesT A).card : ℝ) + 1 := by
    exact_mod_cast hcount
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  set D := Metric.diam (A : Set ℝ²)
  set s := Real.sqrt 3 with hs
  have hs2 : s ^ 2 = 3 := sqrt3_sq
  have hs0 : 0 < s := by positivity
  have hsu : s ≤ 1.7321 := by nlinarith
  have hinv : s⁻¹ = s / 3 := by field_simp; linarith
  rw [hinv] at hp
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hexp : Real.pi * (D + 2 * (s / 3)) ^ 2 / 4 = Real.pi * D ^ 2 / 4 + Real.pi * s * D / 3 + Real.pi / 3 := by
    linear_combination (Real.pi / 9) * hs2
  rw [hexp] at hp
  have hps : Real.pi * s ≤ 5.457 := by nlinarith
  have hpsD : Real.pi * s * D ≤ 5.457 * D := mul_le_mul_of_nonneg_right hps (by linarith)
  have hv : ((core A).card : ℝ) * (s / 2) ≤
      (((Erdos99.rhombi (core A)).card : ℝ) + 2 * (Real.pi * D) + 1) * (s / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hn : (n : ℝ) * (s / 2) = ((rattlers A).card : ℝ) * (s / 2) + ((core A).card : ℝ) * (s / 2) := by
    rw [← hcard]; ring
  linarith

/-- (1.15) with the constant hidden, in the form of the plan, from the count. -/
theorem exists_sum_area_sub_le
    (hcount : ∀ (n : ℕ) (A : Finset ℝ²), IsLexMinimalOptimum n A → 3 ≤ n →
      (core A).card ≤ (Erdos99.rhombi (core A)).card + 2 * (edgesT A).card + 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (A : Finset ℝ²), IsLexMinimalOptimum n A → 3 ≤ n →
      ∑ Q ∈ Erdos99.rhombi (core A), (rhombusArea Q - Real.sqrt 3 / 2) ≤ C * Metric.diam (A : Set ℝ²) :=
  ⟨10, by norm_num, fun n A hA hn => sum_area_sub_le hA (hcount n A hA hn)⟩

/- ### (1.16) -/

/-- `Q` has a representation with `|⟪u, w⟫| < 1/2 - η`: its angles are away from 60° and 120°. -/
def IsFlat (η : ℝ) (Q : Finset ℝ²) : Prop :=
  ∃ a u w : ℝ², Q = {a, a + u, a + w, a + u + w} ∧ ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ |inner ℝ u w| < 1 / 2 - η

theorem IsFlat.area_ge {η : ℝ} (hη : 0 < η) {Q : Finset ℝ²} (h : IsFlat η Q) :
    η / 4 ≤ rhombusArea Q - Real.sqrt 3 / 2 := by
  obtain ⟨a, u, w, rfl, hu, hw, hi⟩ := h
  rw [rhombusArea_eq]
  have h0 := abs_nonneg (inner ℝ u w)
  obtain ⟨h1, h2⟩ := abs_cr_bounds hu hw (by linarith)
  have h3 := abs_cr_sq hu hw
  have h4 := sqrt3_sq
  have h5 := Real.sqrt_nonneg 3
  have h6 : |inner ℝ u w| ^ 2 ≤ (1 / 2 - η) ^ 2 := pow_le_pow_left₀ h0 hi.le 2
  have h7 : η / 2 ≤ |Erdos99.cr u w| ^ 2 - (Real.sqrt 3 / 2) ^ 2 := by nlinarith
  have h8 : |Erdos99.cr u w| ^ 2 - (Real.sqrt 3 / 2) ^ 2 ≤ 2 * (|Erdos99.cr u w| - Real.sqrt 3 / 2) := by
    nlinarith
  linarith

/-- **(1.16):** at most `40 D / η` rhombi have a representation with `|⟪u, w⟫| < 1/2 - η`. -/
theorem card_flat_le {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A)
    (hcount : (core A).card ≤ (Erdos99.rhombi (core A)).card + 2 * (edgesT A).card + 1)
    {η : ℝ} (hη : 0 < η) :
    (((Erdos99.rhombi (core A)).filter (IsFlat η)).card : ℝ) ≤ 40 / η * Metric.diam (A : Set ℝ²) := by
  have hO := hA.isMinimalOptimum.isOptimal
  have hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q := fun p hp q hq hpq => hO.2.1.1 p hp q hq hpq
  have h1 := sum_area_sub_le hA hcount
  have h2 : ∑ Q ∈ (Erdos99.rhombi (core A)).filter (IsFlat η), (η / 4) ≤
      ∑ Q ∈ (Erdos99.rhombi (core A)).filter (IsFlat η), (rhombusArea Q - Real.sqrt 3 / 2) :=
    Finset.sum_le_sum fun Q hQ => (Finset.mem_filter.1 hQ).2.area_ge hη
  have h3 : ∑ Q ∈ (Erdos99.rhombi (core A)).filter (IsFlat η), (rhombusArea Q - Real.sqrt 3 / 2) ≤
      ∑ Q ∈ Erdos99.rhombi (core A), (rhombusArea Q - Real.sqrt 3 / 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun Q hQ _ =>
      sub_nonneg.2 (rhombusArea_bounds hsep hA.isMinimalOptimum.triangleFree hQ).1.le
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ hη]
  linarith

/-- An instance: the unit square is flat for `η = 1/4`, and its area is 1. -/
theorem square_instance :
    IsFlat (1 / 4) {(0 : ℝ²), 0 + !₂[1, 0], 0 + !₂[0, 1], 0 + !₂[1, 0] + !₂[0, 1]} ∧
      rhombusArea {(0 : ℝ²), 0 + !₂[1, 0], 0 + !₂[0, 1], 0 + !₂[1, 0] + !₂[0, 1]} = 1 := by
  constructor
  · refine ⟨0, !₂[1, 0], !₂[0, 1], rfl, ?_, ?_, ?_⟩
    · simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    · simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    · rw [Erdos99.inner_coord]
      norm_num
  · rw [rhombusArea_eq]
    simp [Erdos99.cr]

/- ### The defect, and the Factory's clustering -/

/-- The total defect of the rhombi is at most `10240 D`. -/
theorem sum_defect_le {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A)
    (hcount : (core A).card ≤ (Erdos99.rhombi (core A)).card + 2 * (edgesT A).card + 1) :
    ∑ Q ∈ Erdos99.rhombi (core A), Erdos99.rhombusDefect Q ≤ 10240 * Metric.diam (A : Set ℝ²) := by
  have hO := hA.isMinimalOptimum.isOptimal
  have hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q := fun p hp q hq hpq => hO.2.1.1 p hp q hq hpq
  have h1 := sum_area_sub_le hA hcount
  have h2 : ∑ Q ∈ Erdos99.rhombi (core A), Erdos99.rhombusDefect Q ≤
      ∑ Q ∈ Erdos99.rhombi (core A), 1024 * (rhombusArea Q - Real.sqrt 3 / 2) := by
    refine Finset.sum_le_sum fun Q hQ => ?_
    obtain ⟨a, u, w, rfl, hu, hw, hi⟩ := Erdos99.rhombus_rep (core_sep hsep)
      (not_hasUnitTriangle_of_subset hA.isMinimalOptimum.triangleFree (core_subset A)) hQ
    rw [rhombusArea_eq]
    exact Erdos99.rhombusDefect_le hu hw hi
  rw [← Finset.mul_sum] at h2
  linarith

/-- The Factory's `track_clustering` for the core of a lex-minimal optimum, with the defect bound put in. -/
theorem track_clustering_core {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A)
    (hcount : (core A).card ≤ (Erdos99.rhombi (core A)).card + 2 * (edgesT A).card + 1)
    {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) :
    ∃ Disc ⊆ Erdos99.tracks (core A), ∃ Cs : Finset ℂ, (∀ c ∈ Cs, ‖c‖ = 1) ∧
      (Disc.card : ℝ) * (ε * L) ≤ 40960 * Metric.diam (A : Set ℝ²) ∧
      (Cs.card : ℝ) * L ≤ 2 * (Erdos99.tracks (core A)).card ∧
      ∀ T ∈ Erdos99.tracks (core A), T ∉ Disc → L ≤ Erdos99.trackLength (core A) T →
        ∃ c ∈ Cs, ‖Erdos99.tdir T - c‖ ≤ 2 * ε := by
  have hO := hA.isMinimalOptimum.isOptimal
  have hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q := fun p hp q hq hpq => hO.2.1.1 p hp q hq hpq
  obtain ⟨Disc, h1, Cs, h2, h3, h4, h5⟩ := Erdos99.track_clustering (core_sep hsep)
    (not_hasUnitTriangle_of_subset hA.isMinimalOptimum.triangleFree (core_subset A)) hε hL
    (sum_defect_le hA hcount)
  exact ⟨Disc, h1, Cs, h2, by linarith, h4, h5⟩

end E99Hoop.SecOne
