module

public import Erdos99Lean.LBonChain

@[expose] public section

/-!
# Erdős 99 in Lean, Lean push LBON2: `BonnesenRHull` reduced to hulls with interior

Workspace file `data/erdos-99/lean/Erdos99Lean/LBon2Core.lean` (Lean push LBON2, 2026-12-19).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Rows proposed (the registry holds the reviewed verdict)

* None moves. The degenerate (collinear) case of LBON's named hypothesis `BonnesenRHull` is proved, so
  `BonnesenRHull` is equivalent to `BonnesenRSolid`: Bonnesen's inequality `A ≤ L·R − π·R²` for the hull of a
  finite set whose hull has nonempty interior (a convex polygon with at least three corners). LBON's G3(o) chain
  now rests on `BonnesenRSolid` and `B42Pockets`. Classical (Bonnesen 1921 for the inequality); the degenerate
  case is elementary; no new result.

## Credit

Our own files only: LBON's `BonnesenRAt`, `BonnesenRHull`, `caseH_of_not_G3oLex_LBon`; S0a's `hull_facts`,
`hullRadius_ge`; Defs' `exists_dist_eq_diam`; Centre's `encRadius_le`; ConvexPerimeter's
`convexPerimeter_eq_integral_dirWidth`, `dirWidth_eq_supportFn_add`, `continuous_supportFn`,
`continuous_unitVec`; MinWidth's `inner_le_dirWidth`; and, vendored unchanged from the Factory Droid chain
(`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`, Apache-2.0), `Erdos99.integral_abs_lin`,
`Erdos99.inner_unitVec`, `Erdos99.norm_sq_coord`. The proof of `planeArea_hull_eq_zero_of_collinear` follows
S0a's `interior_convexHull_of_area`. Google DeepMind's formal-papers
`PaperLib/Geometry/Convex/MixedVolume/Bonnesen.lean` (Apache-2.0) was read for its route only (mixed volumes and
inner parallel bodies); nothing of it is used or followed here.

## Words

* `BonnesenRSolid`: for every finite `A ⊆ ℝ²` whose hull has nonempty interior,
  `planeArea (conv A) ≤ convexPerimeter (conv A) · encRadius (conv A) − π · encRadius (conv A)²`.

## Theorems, in plain words

* `abs_sub_half_le`: `|a| ≤ |b|` and `|a − b| ≤ |b|` give `|a − b/2| ≤ |b|/2`.
* `affineSpan_ne_top_of_collinear`: a collinear set in the plane does not span it.
* `planeArea_hull_eq_zero_of_collinear`: the hull of a collinear finite set has area 0.
* `collinear_of_interior_empty`: a nonempty finite set whose hull has empty interior is collinear.
* `exists_ball_of_collinear`: if `A` is collinear and `t, w ∈ A` realise its diameter `D`, the hull of `A` lies in
  a closed disc of radius `D/2`.
* `two_dist_le_convexPerimeter`: for a bounded `K` and `t, w ∈ K`, `2·|t − w| ≤ convexPerimeter K`.
* `bonnesenRAt_hull_of_collinear`: Bonnesen's `A ≤ L·R − π·R²` holds for the hull of every nonempty collinear
  finite set (there `A = 0`, `R = D/2`, `L ≥ 2D`, `π ≤ 4`).
* `bonnesenRAt_hull_of_interior_empty`: the same when the hull has empty interior.
* `bonnesenRAt_hull_pair`: the same for the hull of any two points (a segment).
* `bonnesenRHull_of_solid`, `bonnesenRHull_iff_solid`: `BonnesenRHull ↔ BonnesenRSolid`.
* `caseH_of_not_G3oLex_LBon2`: LBON's chain with `BonnesenRHull` replaced by `BonnesenRSolid`: given
  `BonnesenRSolid`, `B42Pockets` and the failure of `G3oLex`, a lex-minimal sequence with vanishing core density
  in case H exists.
* `bonnesenRAt_pair_instance`: non-vacuity, `bonnesenRAt_hull_pair` at LC4's explicit pair `{(−1, 0), (1, 0)}`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/-- **The named lemma left open:** Bonnesen's inequality (circumradius form) for convex polygons, the hulls of finite
sets with nonempty interior. -/
def BonnesenRSolid : Prop :=
  ∀ A : Finset ℝ², (interior (convexHull ℝ (A : Set ℝ²))).Nonempty → BonnesenRAt (convexHull ℝ (A : Set ℝ²))

theorem abs_sub_half_le {a b : ℝ} (h1 : |a| ≤ |b|) (h2 : |a - b| ≤ |b|) : |a - b / 2| ≤ |b| / 2 := by
  rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg hb] at h1 h2 ⊢
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [abs_of_nonpos hb] at h1 h2 ⊢
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem affineSpan_ne_top_of_collinear {s : Set ℝ²} (hc : Collinear ℝ s) : affineSpan ℝ s ≠ ⊤ := by
  intro htop
  have h1 : Module.finrank ℝ (vectorSpan ℝ s) ≤ 1 := collinear_iff_finrank_le_one.1 hc
  have h2 : vectorSpan ℝ s = ⊤ := by
    rw [← direction_affineSpan, htop, AffineSubspace.direction_top]
  rw [h2, finrank_top, finrank_euclideanSpace_fin] at h1
  omega

theorem planeArea_hull_eq_zero_of_collinear {A : Finset ℝ²} (hc : Collinear ℝ (A : Set ℝ²)) :
    planeArea (convexHull ℝ (A : Set ℝ²)) = 0 := by
  have h1 := MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume (affineSpan ℝ (A : Set ℝ²))
    (affineSpan_ne_top_of_collinear hc)
  have h2 := MeasureTheory.measure_mono_null (convexHull_subset_affineSpan (𝕜 := ℝ) (A : Set ℝ²)) h1
  unfold planeArea
  rw [h2, ENNReal.toReal_zero]

theorem collinear_of_interior_empty {A : Finset ℝ²} (hA : A.Nonempty)
    (h : ¬ (interior (convexHull ℝ (A : Set ℝ²))).Nonempty) : Collinear ℝ (A : Set ℝ²) := by
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty (k := ℝ) (V := ℝ²) (P := ℝ²)
      (Finset.coe_nonempty.2 hA)] at h
  rw [collinear_iff_finrank_le_one]
  by_contra hc
  apply h
  apply Submodule.eq_top_of_finrank_eq
  have hle := Submodule.finrank_le (vectorSpan ℝ (A : Set ℝ²))
  rw [finrank_euclideanSpace_fin] at hle ⊢
  omega

theorem exists_ball_of_collinear {A : Finset ℝ²} {t w : ℝ²} (ht : t ∈ A) (hw : w ∈ A)
    (htw : dist t w = Metric.diam (A : Set ℝ²)) (hc : Collinear ℝ (A : Set ℝ²)) :
    ∃ c : ℝ², convexHull ℝ (A : Set ℝ²) ⊆ Metric.closedBall c (Metric.diam (A : Set ℝ²) / 2) := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Finset.mem_coe.2 ht)).1 hc
  obtain ⟨b, hb⟩ := hv w (Finset.mem_coe.2 hw)
  rw [vadd_eq_add] at hb
  have hbdd : Bornology.IsBounded (A : Set ℝ²) := A.finite_toSet.isBounded
  have hD : Metric.diam (A : Set ℝ²) = |b| * ‖v‖ := by
    rw [← htw, dist_eq_norm, hb, show t - (b • v + t) = -(b • v) by abel, norm_neg, norm_smul,
      Real.norm_eq_abs]
  refine ⟨t + (b / 2) • v, convexHull_min (fun x hx => ?_) (convex_closedBall _ _)⟩
  obtain ⟨a, ha⟩ := hv x hx
  rw [vadd_eq_add] at ha
  have hxt := Metric.dist_le_diam_of_mem hbdd hx (Finset.mem_coe.2 ht)
  have hxw := Metric.dist_le_diam_of_mem hbdd hx (Finset.mem_coe.2 hw)
  rw [dist_eq_norm, ha, show a • v + t - t = a • v by abel, norm_smul, Real.norm_eq_abs, hD] at hxt
  rw [dist_eq_norm, ha, hb, show a • v + t - (b • v + t) = (a - b) • v by rw [sub_smul]; abel,
    norm_smul, Real.norm_eq_abs, hD] at hxw
  rw [Metric.mem_closedBall, dist_eq_norm, ha,
    show a • v + t - (t + (b / 2) • v) = (a - b / 2) • v by rw [sub_smul]; abel, norm_smul, Real.norm_eq_abs, hD]
  rcases (norm_nonneg v).eq_or_lt with hn | hn
  · rw [← hn]
    simp
  · have h1 := le_of_mul_le_mul_right hxt hn
    have h2 := le_of_mul_le_mul_right hxw hn
    have h3 := mul_le_mul_of_nonneg_right (abs_sub_half_le h1 h2) hn.le
    linarith

theorem two_dist_le_convexPerimeter {K : Set ℝ²} (hK : Bornology.IsBounded K) {t w : ℝ²} (ht : t ∈ K)
    (hw : w ∈ K) : 2 * dist t w ≤ convexPerimeter K := by
  have hne : K.Nonempty := ⟨t, ht⟩
  rw [convexPerimeter_eq_integral_dirWidth hne hK]
  have hfun : (fun θ : ℝ => dirWidth K (Erdos99.unitVec θ)) =
      fun θ => supportFn K (Erdos99.unitVec θ) + supportFn K (-Erdos99.unitVec θ) :=
    funext fun θ => dirWidth_eq_supportFn_add hne hK _
  have hcont : Continuous (fun θ : ℝ => dirWidth K (Erdos99.unitVec θ)) := by
    rw [hfun]
    have h := continuous_supportFn hne hK
    exact (h.comp continuous_unitVec).add (h.comp continuous_unitVec.neg)
  have hle : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      |(t - w) 0 * Real.cos θ + (t - w) 1 * Real.sin θ| ≤ dirWidth K (Erdos99.unitVec θ) := by
    intro θ _
    rw [← Erdos99.inner_unitVec, abs_le]
    refine ⟨?_, inner_le_dirWidth hK ht hw _⟩
    have h := inner_le_dirWidth hK hw ht (Erdos99.unitVec θ)
    rw [show w - t = -(t - w) by abel, inner_neg_left] at h
    linarith
  have hc : Continuous fun θ : ℝ => |(t - w) 0 * Real.cos θ + (t - w) 1 * Real.sin θ| := by fun_prop
  have hint := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) Real.pi_pos.le
    (hc.intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _) hle
  rw [Erdos99.integral_abs_lin, ← Erdos99.norm_sq_coord, Real.sqrt_sq (norm_nonneg _)] at hint
  rw [dist_eq_norm]
  exact hint

/-- **Bonnesen for collinear sets:** the hull of a nonempty collinear finite set satisfies `A ≤ L·R − π·R²`. -/
theorem bonnesenRAt_hull_of_collinear {A : Finset ℝ²} (hA : A.Nonempty) (hc : Collinear ℝ (A : Set ℝ²)) :
    BonnesenRAt (convexHull ℝ (A : Set ℝ²)) := by
  obtain ⟨hK, -, hne, -, hsub, -⟩ := hull_facts hA
  obtain ⟨t, ht, w, hw, htw⟩ := exists_dist_eq_diam A hA
  obtain ⟨c, hcb⟩ := exists_ball_of_collinear ht hw htw hc
  have hR1 : encRadius (convexHull ℝ (A : Set ℝ²)) ≤ Metric.diam (A : Set ℝ²) / 2 := encRadius_le hne hcb
  have hR0 : Metric.diam (A : Set ℝ²) / 2 ≤ encRadius (convexHull ℝ (A : Set ℝ²)) := hullRadius_ge hA
  have hper := two_dist_le_convexPerimeter hK.isBounded (hsub (Finset.mem_coe.2 ht)) (hsub (Finset.mem_coe.2 hw))
  rw [htw] at hper
  have hD : 0 ≤ Metric.diam (A : Set ℝ²) := Metric.diam_nonneg
  have hpi := Real.pi_le_four
  unfold BonnesenRAt
  rw [planeArea_hull_eq_zero_of_collinear hc, le_antisymm hR1 hR0]
  nlinarith [mul_le_mul_of_nonneg_right hper hD,
    mul_le_mul_of_nonneg_right hpi (sq_nonneg (Metric.diam (A : Set ℝ²)))]

theorem bonnesenRAt_hull_of_interior_empty {A : Finset ℝ²} (hA : A.Nonempty)
    (h : ¬ (interior (convexHull ℝ (A : Set ℝ²))).Nonempty) : BonnesenRAt (convexHull ℝ (A : Set ℝ²)) :=
  bonnesenRAt_hull_of_collinear hA (collinear_of_interior_empty hA h)

/-- **Segments:** the hull of two points satisfies `A ≤ L·R − π·R²`. -/
theorem bonnesenRAt_hull_pair (a b : ℝ²) :
    BonnesenRAt (convexHull ℝ (({a, b} : Finset ℝ²) : Set ℝ²)) := by
  apply bonnesenRAt_hull_of_collinear (Finset.insert_nonempty _ _)
  rw [Finset.coe_insert, Finset.coe_singleton]
  exact collinear_pair (k := ℝ) a b

/-- **The reduction:** `BonnesenRSolid` gives `BonnesenRHull`. -/
theorem bonnesenRHull_of_solid (h : BonnesenRSolid) : BonnesenRHull := by
  intro A hA
  by_cases hi : (interior (convexHull ℝ (A : Set ℝ²))).Nonempty
  · exact h A hi
  · exact bonnesenRAt_hull_of_interior_empty hA hi

theorem bonnesenRHull_iff_solid : BonnesenRHull ↔ BonnesenRSolid :=
  ⟨fun h A hi => h A (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 (hi.mono interior_subset))),
    bonnesenRHull_of_solid⟩

/-- **LBON's G3(o) chain on `BonnesenRSolid`:** given `BonnesenRSolid`, `B42Pockets` and `¬ G3oLex`, a lex-minimal
sequence with vanishing core density in case H exists. -/
theorem caseH_of_not_G3oLex_LBon2 (hS : BonnesenRSolid) (hB42 : B42Pockets) (hG : ¬ G3oLex) :
    ∃ (ν : ℕ → ℕ) (A : ℕ → Finset ℝ²), Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k, IsLexMinimalOptimum (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0) ∧
      IsCaseH A :=
  caseH_of_not_G3oLex_LBon (bonnesenRHull_of_solid hS) hB42 hG

/-- **Non-vacuity:** `bonnesenRAt_hull_of_collinear` applies to LC4's explicit pair `{(−1, 0), (1, 0)}`. -/
theorem bonnesenRAt_pair_instance : BonnesenRAt (convexHull ℝ ((LC4Ex.pair : Finset ℝ²) : Set ℝ²)) :=
  bonnesenRAt_hull_pair (LC4Ex.pt (-1) 0) (LC4Ex.pt 1 0)

end Erdos99Lean
