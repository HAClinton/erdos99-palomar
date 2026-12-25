module

public import Erdos99Lean.ConvexPerimeter
public import Erdos99Lean.CaseH
public import Erdos99Lean.FaceWalk

@[expose] public section

/-!
# Erdős 99 in Lean, Lean catch-up push LC8: Cauchy's formula for convex polygons, Barbier, monotonicity

Workspace file `data/erdos-99/lean/Erdos99Lean/PolyPerimeter.lean` (Lean push LC8, 2026-12-14).
Built against formal-conjectures at the pin of `repo/data/catalog.json`.

## Rows proposed (the registry holds the reviewed verdict)

* Discharges two named hypotheses of LC1 (`CaseH.lean`), inputs of `KCOUNT:K0.1`: `BarbierBound`
  (a convex polygon has perimeter at most `π` times its diameter) and `PerimeterMono` (a convex
  polygon inside another has the smaller perimeter), with LC1's definitions unchanged.
* Cauchy's formula for convex polygons: LC1's `polyPerimeter S` equals LC4's `convexPerimeter` of
  the hull of `S` drawn in `ℝ²`, the input of `WALLS2:Z5` (i) (per(K) ≤ πD) and of the collar sums
  of `WALLS2:Z4(a)`.

These are classical (Cauchy 1841; Barbier 1860); no new result.

## Credit

Uses, from the Factory Droid chain (`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`,
Apache-2.0; their `NOTICE` credits N. Stewart's Erdos-99-Partial, Apache-2.0), vendored unchanged in
`data/erdos-99/lean/vendor/factory/`: `Erdos99.hullPairs`, `Erdos99.hullPairs_mem`,
`Erdos99.card_crossing_le` (at most four ordered hull pairs cross a level), `Erdos99.CrossesLvl`,
`Erdos99.mem_Ioo_min_max_iff`, `Erdos99.integrable_indicator_one_Ioo`, `Erdos99.integral_abs_lin`,
`Erdos99.inner_unitVec`, `Erdos99.norm_unitVec`, `Erdos99.norm_sq_coord`, `Erdos99.det2`,
`Erdos99.hullVertices`, `Erdos99.mem_hullVertices_of_isHV`, `Erdos99.three_le_card_of_interior`,
`Erdos99.cVerts_image_symm`, `Erdos99.cSides`, `Erdos99.toC`. The lemma
`sum_abs_inner_hullPairs_le_width` is the Factory's `sum_abs_inner_hullPairs_le` with the width
between two levels in place of the diameter: its proof is theirs, adapted. None of these is stated
with `Core01`'s redefined `Erdos99.IsOptimal`. From our files: FaceWalk's successor map `polySucc`
and its cycle (`polySucc_cycle`, `polySucc_minimalPeriod`, `iterate_card`, `not_isSide_both`),
`cornersR`, `isSide_iff_isCSide`, `mk_mem_cSides_of_isSide`; LC4's `convexPerimeter`,
`convexPerimeter_eq_integral_dirWidth`, `continuous_unitVec`; MinWidth's `dirWidth`; LC1's
`polyPerimeter`, `hullCorners`, `BarbierBound`, `PerimeterMono`.

## Words

* `cornerPerimeter X`: for a finite `X ⊆ ℝ²`, `Σ_{a ∈ X} ‖σa − a‖`, `σ = polySucc X` the
  counter-clockwise successor (the perimeter of the polygon with corner set `X`, in convex position).
* `projSum X u`: `Σ_{a ∈ X} |⟨σa − a, u⟩|`, the total length of the sides projected on `u`.

## Theorems, in plain words

* `abs_sub_le_sum_Ico`: `|h n − h m| ≤ Σ_{m ≤ i < n} |h (i+1) − h i|` (the triangle inequality along a path).
* `image_range_iterate`: for `X` in convex position with at least 3 points and `y ∈ X`, the walk
  `i ↦ σ^i y`, `i < |X|`, is one-to-one onto `X`.
* `sum_eq_sum_range_iterate`: so a sum over `X` is the sum along the walk.
* `two_inner_le_projSum`: (convex position, at least 3 points) for `x, y ∈ X` and any `u`:
  `2⟨x − y, u⟩ ≤ projSum X u` (the walk goes from `y` to `x` and back).
* `det2_rev`: `det2 (a − b) (x − b) = −det2 (b − a) (x − a)`.
* `sum_abs_inner_hullPairs_le_width`: (the Factory's proof) if every hull vertex of `X` has
  `lo ≤ ⟨x, n⟩ ≤ hi`, `‖n‖ = 1`, `lo ≤ hi`, then `Σ_{hull pairs} |⟨p₂ − p₁, n⟩| ≤ 4(hi − lo)`.
* `projSum_le_two_mul`: (convex position, at least 3 points, `‖n‖ = 1`) if every point of `X` has
  `lo ≤ ⟨x, n⟩ ≤ hi`, then `projSum X n ≤ 2(hi − lo)` (the sides `(a, σa)` and `(σa, a)` are
  distinct hull pairs).
* `continuous_projSum`, `integral_projSum`: `∫₀^π projSum X (cos θ, sin θ) dθ = 2·cornerPerimeter X`.
* `inner_le_of_mem_convexHull`, `le_inner_of_mem_convexHull`: a linear bound on the points of a
  finite `P ⊆ ℂ`, read in `ℝ²`, holds on `conv P`.
* `extremePoints_convexHull_eq`, `convexHull_hullCorners`: for a finite `S ⊆ ℂ`, the extreme points of
  `conv S` are `hullCorners S`, and `conv (hullCorners S) = conv S` (Krein–Milman).
* `inConvexPosition_cornersR_hullCorners`, `three_le_card_cornersR_hullCorners`: (interior
  non-empty) the corners of `S`, drawn in `ℝ²`, are in convex position and number at least 3.
* `polyPerimeter_eq_cornerPerimeter`: (interior non-empty) `polyPerimeter S` is the corner perimeter
  of `hullCorners S` drawn in `ℝ²` (each side of the corner polygon counted once).
* `cornerPerimeter_le_pi_mul_diam`: (convex position, at least 3 points) `cornerPerimeter X ≤ π·diam X`.
* `barbierBound`: **LC1's `BarbierBound`, proved** (its statement is the definition, unchanged).
* `hullCorners_subset`, `mem_cornersR_hullCorners`, `diam_cornersR`: the corners lie in `S`; a point
  of `ℝ²` is a corner when its drawing is; drawing in `ℝ²` keeps the diameter.
* `exists_max_min_inner`: a non-empty finite set has a highest and a lowest point in direction `u`.
* `projSum_mono`: (both in convex position with at least 3 points, `X ⊆ conv X'` read through `toC`)
  `projSum X u ≤ projSum X' u` for unit `u`.
* `perimeterMono`: **LC1's `PerimeterMono`, proved** (its statement is the definition, unchanged).
* `dirWidth_hull_eq`: (interior non-empty) `2·width_u(K) = projSum X u` for `K` the hull of `S`
  drawn in `ℝ²` and `X` its corners.
* **`convexPerimeter_hull_eq`**: (interior non-empty) **Cauchy's formula for convex polygons**:
  `convexPerimeter (toC⁻¹(conv S)) = polyPerimeter S`.
* `polyPerimeter_le_pi_mul_diam_hull`: the same bound through LC4's Barbier (a check of the two routes).

Exists: the counter-clockwise successor: `polySucc X` (a definition, FaceWalk.lean).

Dialect: the site checker's (`context/checker-rules.md`); private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### Words -/

/-- The perimeter of the polygon with corner set `X`: `Σ_{a ∈ X} ‖σa − a‖`. -/
noncomputable def cornerPerimeter (X : Finset ℝ²) : ℝ :=
  ∑ a ∈ X, ‖polySucc X a - a‖

/-- The total projected length of the sides on `u`: `Σ_{a ∈ X} |⟨σa − a, u⟩|`. -/
noncomputable def projSum (X : Finset ℝ²) (u : ℝ²) : ℝ :=
  ∑ a ∈ X, |inner ℝ (polySucc X a - a) u|

/- ### The walk -/

theorem abs_sub_le_sum_Ico (h : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    |h n - h m| ≤ ∑ i ∈ Finset.Ico m n, |h (i + 1) - h i| := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn]
    have e : h (n + 1) - h m = (h n - h m) + (h (n + 1) - h n) := by ring
    rw [e]
    have := abs_add_le (h n - h m) (h (n + 1) - h n)
    linarith

theorem image_range_iterate {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {y : ℝ²}
    (hy : y ∈ X) :
    (Finset.range X.card).image (fun i => (polySucc X)^[i] y) = X ∧
      Set.InjOn (fun i => (polySucc X)^[i] y) (Finset.range X.card : Set ℕ) := by
  have hmp := polySucc_minimalPeriod hX h3 hy
  have hinj : Set.InjOn (fun i => (polySucc X)^[i] y) (Finset.range X.card : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i < Function.minimalPeriod (polySucc X) y := by
      rw [hmp]; exact Finset.mem_range.1 hi
    have hj' : j < Function.minimalPeriod (polySucc X) y := by
      rw [hmp]; exact Finset.mem_range.1 hj
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi' hj').1 hij
  refine ⟨?_, hinj⟩
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    exact polySucc_iterate_mem hX h3 hy i
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]

theorem sum_eq_sum_range_iterate {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {y : ℝ²}
    (hy : y ∈ X) (φ : ℝ² → ℝ) :
    ∑ a ∈ X, φ a = ∑ i ∈ Finset.range X.card, φ ((polySucc X)^[i] y) := by
  obtain ⟨himg, hinj⟩ := image_range_iterate hX h3 hy
  have h := Finset.sum_image (f := φ) hinj
  rw [himg] at h
  exact h

theorem two_inner_le_projSum {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {x y : ℝ²}
    (hx : x ∈ X) (hy : y ∈ X) (u : ℝ²) :
    2 * inner ℝ (x - y) u ≤ projSum X u := by
  obtain ⟨k, hk⟩ := polySucc_cycle hX h3 hy hx
  set N := X.card with hN
  have hNpos : 0 < N := by omega
  set h : ℕ → ℝ := fun i => inner ℝ ((polySucc X)^[i] y) u with hh
  have hsum : projSum X u = ∑ i ∈ Finset.range N, |h (i + 1) - h i| := by
    unfold projSum
    rw [sum_eq_sum_range_iterate hX h3 hy]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hh]
    rw [Function.iterate_succ_apply', inner_sub_left]
  have hkN : k % N < N := Nat.mod_lt _ hNpos
  have hK : h (k % N) = inner ℝ x u := by
    simp only [hh]
    rw [show N = Function.minimalPeriod (polySucc X) y from (polySucc_minimalPeriod hX h3 hy).symm,
      Function.iterate_mod_minimalPeriod_eq, hk]
  have h0 : h 0 = inner ℝ y u := by simp [hh]
  have hNN : h N = inner ℝ y u := by
    simp only [hh]
    rw [iterate_card hX h3 hy]
  have e1 := abs_sub_le_sum_Ico h (Nat.zero_le (k % N))
  have e2 := abs_sub_le_sum_Ico h hkN.le
  have hsplit : ∑ i ∈ Finset.Ico 0 (k % N), |h (i + 1) - h i| +
      ∑ i ∈ Finset.Ico (k % N) N, |h (i + 1) - h i| = ∑ i ∈ Finset.range N, |h (i + 1) - h i| := by
    rw [Finset.range_eq_Ico]
    exact Finset.sum_Ico_consecutive _ (Nat.zero_le _) hkN.le
  have a1 : h (k % N) - h 0 ≤ |h (k % N) - h 0| := le_abs_self _
  have a2 : -(h N - h (k % N)) ≤ |h N - h (k % N)| := neg_le_abs _
  rw [inner_sub_left]
  linarith

/- ### The upper bound: at most two sides cross a level -/

theorem det2_rev (a b x : ℝ²) : Erdos99.det2 (a - b) (x - b) = -Erdos99.det2 (b - a) (x - a) := by
  simp [Erdos99.det2]; ring

/-- The Factory's `sum_abs_inner_hullPairs_le`, with the width between two levels in place of the
diameter (their proof, adapted). -/
theorem sum_abs_inner_hullPairs_le_width {X : Finset ℝ²} {n : ℝ²} (hn : ‖n‖ = 1) {lo hi : ℝ}
    (hlev : ∀ x ∈ Erdos99.hullVertices X, lo ≤ inner ℝ x n ∧ inner ℝ x n ≤ hi) (hlohi : lo ≤ hi) :
    ∑ p ∈ Erdos99.hullPairs X, |inner ℝ (p.2 - p.1) n| ≤ 4 * (hi - lo) := by
  set a : ℝ² × ℝ² → ℝ := fun p => min (inner ℝ p.1 n) (inner ℝ p.2 n)
  set b : ℝ² × ℝ² → ℝ := fun p => max (inner ℝ p.1 n) (inner ℝ p.2 n)
  have habs : ∀ p : ℝ² × ℝ², |inner ℝ (p.2 - p.1) n| =
      ∫ t, (Set.Ioo (a p) (b p)).indicator (fun _ => (1:ℝ)) t := by
    intro p
    rw [MeasureTheory.integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le
      (min_le_max), smul_eq_mul, mul_one, inner_sub_left, max_sub_min_eq_abs]
  simp_rw [habs]
  rw [← MeasureTheory.integral_finsetSum _
    (fun p _ => Erdos99.integrable_indicator_one_Ioo _ _)]
  have hpt : ∀ t, ∑ p ∈ Erdos99.hullPairs X, (Set.Ioo (a p) (b p)).indicator (fun _ => (1:ℝ)) t ≤
      (Set.Icc lo hi).indicator (fun _ => (4:ℝ)) t := by
    intro t
    have hsum : ∑ p ∈ Erdos99.hullPairs X, (Set.Ioo (a p) (b p)).indicator (fun _ => (1:ℝ)) t =
        (((Erdos99.hullPairs X).filter (Erdos99.CrossesLvl n t)).card : ℝ) := by
      simp only [Set.indicator_apply]
      rw [Finset.sum_boole]
      congr 2
      ext p
      simp only [Finset.mem_filter, a, b, Erdos99.mem_Ioo_min_max_iff, Erdos99.CrossesLvl]
    rw [hsum]
    by_cases ht : t ∈ Set.Icc lo hi
    · rw [Set.indicator_of_mem ht]
      exact_mod_cast Erdos99.card_crossing_le hn t
    · rw [Set.indicator_of_notMem ht]
      have : (Erdos99.hullPairs X).filter (Erdos99.CrossesLvl n t) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hc
        obtain ⟨h1, h2, -⟩ := Erdos99.hullPairs_mem hp
        unfold Erdos99.CrossesLvl at hc
        rw [← Erdos99.mem_Ioo_min_max_iff] at hc
        apply ht
        obtain ⟨l1, u1⟩ := hlev _ h1
        obtain ⟨l2, u2⟩ := hlev _ h2
        exact ⟨le_trans (le_min l1 l2) hc.1.le, le_trans hc.2.le (max_le u1 u2)⟩
      rw [this]; simp
  refine (MeasureTheory.integral_mono
    (MeasureTheory.integrable_finsetSum _ fun p _ => Erdos99.integrable_indicator_one_Ioo _ _)
    ((MeasureTheory.integrable_indicator_iff measurableSet_Icc).2
      (MeasureTheory.integrableOn_const (by simp))) hpt).trans ?_
  rw [MeasureTheory.integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le hlohi,
    smul_eq_mul]
  linarith

theorem projSum_le_two_mul {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {n : ℝ²}
    (hn : ‖n‖ = 1) {lo hi : ℝ} (hlev : ∀ x ∈ X, lo ≤ inner ℝ x n ∧ inner ℝ x n ≤ hi) :
    projSum X n ≤ 2 * (hi - lo) := by
  have hhv := hullVertices_eq hX
  obtain ⟨x0, hx0⟩ : X.Nonempty := Finset.card_pos.1 (by omega)
  have hlohi : lo ≤ hi := le_trans (hlev x0 hx0).1 (hlev x0 hx0).2
  set f1 : ℝ² → ℝ² × ℝ² := fun a => (a, polySucc X a) with hf1
  set f2 : ℝ² → ℝ² × ℝ² := fun a => (polySucc X a, a) with hf2
  have hsub : X.image f1 ∪ X.image f2 ⊆ Erdos99.hullPairs X := by
    intro p hp
    unfold Erdos99.hullPairs
    rw [hhv]
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      have hs := isSide_polySucc hX h3 ha
      refine Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨ha, hs.2.1, hs.2.2.1⟩, Or.inl ?_⟩
      intro x hx
      exact hs.2.2.2 x hx
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      have hs := isSide_polySucc hX h3 ha
      refine Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hs.2.1, ha, fun h => hs.2.2.1 h.symm⟩,
        Or.inr ?_⟩
      intro x hx
      show Erdos99.det2 (a - polySucc X a) (x - polySucc X a) ≤ 0
      rw [det2_rev]
      have := hs.2.2.2 x hx
      linarith
  have hdisj : Disjoint (X.image f1) (X.image f2) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp1
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 hp2
    simp only [hf1, hf2, Prod.mk.injEq] at hba
    have hs1 := isSide_polySucc hX h3 ha
    have hs2 := isSide_polySucc hX h3 hb
    rw [hba.1] at hs2
    rw [← hba.2] at hs1
    exact not_isSide_both hX h3 hs1 hs2
  have hi1 : Set.InjOn f1 (X : Set ℝ²) := fun a _ b _ h => (Prod.mk.injEq _ _ _ _ ▸ h).1
  have hi2 : Set.InjOn f2 (X : Set ℝ²) := fun a _ b _ h => (Prod.mk.injEq _ _ _ _ ▸ h).2
  have hY : ∑ p ∈ X.image f1 ∪ X.image f2, |inner ℝ (p.2 - p.1) n| = 2 * projSum X n := by
    rw [Finset.sum_union hdisj, Finset.sum_image hi1, Finset.sum_image hi2]
    unfold projSum
    rw [two_mul]
    congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [hf2]
    rw [← abs_neg, ← inner_neg_left, neg_sub]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun p => |inner ℝ (p.2 - p.1) n|) (fun _ _ _ => abs_nonneg _)
  have hup := sum_abs_inner_hullPairs_le_width (X := X) hn (lo := lo) (hi := hi)
    (fun x hx => hlev x (by rw [← hhv]; exact hx)) hlohi
  linarith

/- ### Integrating over directions -/

theorem continuous_projSum (X : Finset ℝ²) :
    Continuous (fun θ : ℝ => projSum X (Erdos99.unitVec θ)) := by
  unfold projSum
  exact continuous_finsetSum _ fun a _ => (continuous_const.inner continuous_unitVec).abs

theorem integral_projSum (X : Finset ℝ²) :
    ∫ θ in (0 : ℝ)..Real.pi, projSum X (Erdos99.unitVec θ) = 2 * cornerPerimeter X := by
  have hcont : ∀ v : ℝ², Continuous (fun θ : ℝ => |v 0 * Real.cos θ + v 1 * Real.sin θ|) :=
    fun v => by fun_prop
  have hF : ∀ θ : ℝ, projSum X (Erdos99.unitVec θ) = ∑ a ∈ X,
      |(polySucc X a - a) 0 * Real.cos θ + (polySucc X a - a) 1 * Real.sin θ| := by
    intro θ
    simp only [projSum, Erdos99.inner_unitVec]
  simp_rw [hF]
  rw [intervalIntegral.integral_finsetSum fun a _ => (hcont _).intervalIntegrable _ _]
  unfold cornerPerimeter
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Erdos99.integral_abs_lin, ← Erdos99.norm_sq_coord, Real.sqrt_sq (norm_nonneg _)]

/- ### Linear bounds on a hull, read in `ℝ²` -/

theorem inner_le_of_mem_convexHull {P : Finset ℂ} {u : ℝ²} {c : ℝ}
    (h : ∀ w ∈ P, inner ℝ (Erdos99.toC.symm w) u ≤ c) {z : ℂ} (hz : z ∈ convexHull ℝ (P : Set ℂ)) :
    inner ℝ (Erdos99.toC.symm z) u ≤ c := by
  have hlin : IsLinearMap ℝ (fun w : ℂ => inner ℝ (Erdos99.toC.symm w) u) :=
    ⟨fun x y => by rw [map_add, inner_add_left],
      fun r x => by rw [map_smul, real_inner_smul_left, smul_eq_mul]⟩
  exact convexHull_min (fun w hw => h w hw) (convex_halfSpace_le hlin c) hz

theorem le_inner_of_mem_convexHull {P : Finset ℂ} {u : ℝ²} {c : ℝ}
    (h : ∀ w ∈ P, c ≤ inner ℝ (Erdos99.toC.symm w) u) {z : ℂ} (hz : z ∈ convexHull ℝ (P : Set ℂ)) :
    c ≤ inner ℝ (Erdos99.toC.symm z) u := by
  have hlin : IsLinearMap ℝ (fun w : ℂ => inner ℝ (Erdos99.toC.symm w) u) :=
    ⟨fun x y => by rw [map_add, inner_add_left],
      fun r x => by rw [map_smul, real_inner_smul_left, smul_eq_mul]⟩
  exact convexHull_min (fun w hw => h w hw) (convex_halfSpace_ge hlin c) hz

/- ### The corners of a finite set of `ℂ` -/

theorem extremePoints_convexHull_eq (S : Finset ℂ) :
    Set.extremePoints ℝ (convexHull ℝ (S : Set ℂ)) = (hullCorners S : Set ℂ) := by
  ext z
  constructor
  · intro hz
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨extremePoints_convexHull_subset hz, hz⟩)
  · intro hz
    exact (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2

theorem convexHull_hullCorners (S : Finset ℂ) :
    convexHull ℝ (hullCorners S : Set ℂ) = convexHull ℝ (S : Set ℂ) := by
  have hK := closure_convexHull_extremePoints (S.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
    (convex_convexHull ℝ (S : Set ℂ))
  rw [extremePoints_convexHull_eq] at hK
  rw [← hK, ((hullCorners S).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq]

theorem hullCorners_subset (S : Finset ℂ) : hullCorners S ⊆ S := Finset.filter_subset _ _

theorem mem_cornersR_hullCorners {S : Finset ℂ} {x : ℝ²} :
    x ∈ cornersR (hullCorners S) ↔ Erdos99.toC x ∈ hullCorners S :=
  mem_cornersR _ x

theorem inConvexPosition_cornersR_hullCorners (S : Finset ℂ) :
    InConvexPosition (cornersR (hullCorners S)) := by
  intro x hx
  have hc : Erdos99.cVerts (cornersR (hullCorners S)) = hullCorners S :=
    Erdos99.cVerts_image_symm (hullCorners S)
  have hx' := (mem_cornersR _ x).1 hx
  have hext : Erdos99.toC x ∈ Set.extremePoints ℝ (convexHull ℝ (hullCorners S : Set ℂ)) := by
    rw [convexHull_hullCorners]
    exact (Finset.mem_filter.1 hx').2
  have h := Erdos99.mem_hullVertices_of_isHV hx (by rw [hc]; exact hext)
  exact (Finset.mem_filter.1 h).2

theorem three_le_card_cornersR_hullCorners {S : Finset ℂ}
    (hS : (interior (convexHull ℝ (S : Set ℂ))).Nonempty) : 3 ≤ (cornersR (hullCorners S)).card := by
  rw [card_cornersR]
  apply Erdos99.three_le_card_of_interior
  rw [convexHull_hullCorners]
  exact hS

/- ### LC1's perimeter is the corner perimeter -/

theorem polyPerimeter_eq_cornerPerimeter {S : Finset ℂ}
    (hS : (interior (convexHull ℝ (S : Set ℂ))).Nonempty) :
    polyPerimeter S = cornerPerimeter (cornersR (hullCorners S)) := by
  set H := hullCorners S with hH
  set X := cornersR H with hXdef
  have hX : InConvexPosition X := inConvexPosition_cornersR_hullCorners S
  have h3 : 3 ≤ X.card := three_le_card_cornersR_hullCorners hS
  set φ : ℝ² → Sym2 ℂ := fun a => s(Erdos99.toC a, Erdos99.toC (polySucc X a)) with hφ
  have himg : Erdos99.cSides H = X.image φ := by
    ext e
    constructor
    · intro he
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 he
      have hs : Erdos99.IsCSide H p.1 p.2 := (Finset.mem_filter.1 hp).2
      have hs' : IsSide X (Erdos99.toC.symm p.1) (Erdos99.toC.symm p.2) := by
        rw [isSide_iff_isCSide, LinearIsometryEquiv.apply_symm_apply,
          LinearIsometryEquiv.apply_symm_apply]
        exact hs
      have ha : Erdos99.toC.symm p.1 ∈ X := hs'.1
      have hsucc := IsSide.succ_unique hX (isSide_polySucc hX h3 ha) hs'
      refine Finset.mem_image.2 ⟨Erdos99.toC.symm p.1, ha, ?_⟩
      simp only [hφ]
      rw [hsucc, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    · intro he
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
      exact mk_mem_cSides_of_isSide (isSide_polySucc hX h3 ha)
  have hinj : Set.InjOn φ (X : Set ℝ²) := by
    intro a ha b hb hab
    simp only [hφ] at hab
    rcases Sym2.eq_iff.1 hab with ⟨e1, -⟩ | ⟨e1, e2⟩
    · exact Erdos99.toC.injective e1
    · exfalso
      have e1' : a = polySucc X b := Erdos99.toC.injective e1
      have e2' : polySucc X a = b := Erdos99.toC.injective e2
      have hs1 := isSide_polySucc hX h3 (Finset.mem_coe.1 ha)
      have hs2 := isSide_polySucc hX h3 (Finset.mem_coe.1 hb)
      rw [e2'] at hs1
      rw [← e1'] at hs2
      exact not_isSide_both hX h3 hs1 hs2
  unfold polyPerimeter
  rw [← hH, himg, Finset.sum_image hinj]
  unfold cornerPerimeter
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [hφ]
  show dist (Erdos99.toC a) (Erdos99.toC (polySucc X a)) = ‖polySucc X a - a‖
  rw [LinearIsometryEquiv.dist_map, dist_eq_norm, norm_sub_rev]

/- ### Barbier for corner polygons -/

theorem exists_max_min_inner {X : Finset ℝ²} (hne : X.Nonempty) (u : ℝ²) :
    ∃ xM ∈ X, ∃ xm ∈ X, ∀ z ∈ X, inner ℝ xm u ≤ inner ℝ z u ∧ inner ℝ z u ≤ inner ℝ xM u := by
  obtain ⟨xM, hxM, hM⟩ := Finset.exists_max_image X (fun x => inner ℝ x u) hne
  obtain ⟨xm, hxm, hm⟩ := Finset.exists_min_image X (fun x => inner ℝ x u) hne
  exact ⟨xM, hxM, xm, hxm, fun z hz => ⟨hm z hz, hM z hz⟩⟩

theorem cornerPerimeter_le_pi_mul_diam {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) :
    cornerPerimeter X ≤ Real.pi * Metric.diam (X : Set ℝ²) := by
  have hne : X.Nonempty := Finset.card_pos.1 (by omega)
  have hb : Bornology.IsBounded (X : Set ℝ²) := X.finite_toSet.isBounded
  have hpt : ∀ θ : ℝ, projSum X (Erdos99.unitVec θ) ≤ 2 * Metric.diam (X : Set ℝ²) := by
    intro θ
    set u := Erdos99.unitVec θ
    have hu : ‖u‖ = 1 := Erdos99.norm_unitVec θ
    obtain ⟨xM, hxM, xm, hxm, hlev⟩ := exists_max_min_inner hne u
    have h1 := projSum_le_two_mul hX h3 hu hlev
    have h2 : inner ℝ xM u - inner ℝ xm u ≤ Metric.diam (X : Set ℝ²) := by
      rw [← inner_sub_left]
      have h4 := real_inner_le_norm (xM - xm) u
      rw [hu, mul_one, ← dist_eq_norm] at h4
      exact h4.trans (Metric.dist_le_diam_of_mem hb hxM hxm)
    linarith
  have hI := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) Real.pi_pos.le
    ((continuous_projSum X).intervalIntegrable 0 Real.pi)
    ((continuous_const (y := 2 * Metric.diam (X : Set ℝ²))).intervalIntegrable 0 Real.pi)
    (fun θ _ => hpt θ)
  rw [integral_projSum, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hI
  linarith

theorem diam_cornersR (P : Finset ℂ) :
    Metric.diam (cornersR P : Set ℝ²) = Metric.diam (P : Set ℂ) := by
  unfold cornersR
  rw [Finset.coe_image]
  exact Erdos99.toC.symm.diam_image _

/-- **LC1's `BarbierBound`, proved.** -/
theorem barbierBound : BarbierBound := by
  intro S hS
  rw [polyPerimeter_eq_cornerPerimeter hS]
  have h1 := cornerPerimeter_le_pi_mul_diam (inConvexPosition_cornersR_hullCorners S)
    (three_le_card_cornersR_hullCorners hS)
  rw [diam_cornersR] at h1
  have h2 : Metric.diam (hullCorners S : Set ℂ) ≤ Metric.diam (S : Set ℂ) :=
    Metric.diam_mono (Finset.coe_subset.2 (hullCorners_subset S)) S.finite_toSet.isBounded
  nlinarith [Real.pi_pos]

/- ### Monotonicity -/

theorem projSum_mono {S S' : Finset ℂ} (hS : (interior (convexHull ℝ (S : Set ℂ))).Nonempty)
    (hS' : (interior (convexHull ℝ (S' : Set ℂ))).Nonempty)
    (hSS' : (S : Set ℂ) ⊆ convexHull ℝ (S' : Set ℂ)) {u : ℝ²} (hu : ‖u‖ = 1) :
    projSum (cornersR (hullCorners S)) u ≤ projSum (cornersR (hullCorners S')) u := by
  set X := cornersR (hullCorners S)
  set X' := cornersR (hullCorners S')
  have hX' : InConvexPosition X' := inConvexPosition_cornersR_hullCorners S'
  have h3' : 3 ≤ X'.card := three_le_card_cornersR_hullCorners hS'
  have hne' : X'.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨xM, hxM, xm, hxm, hlev'⟩ := exists_max_min_inner hne' u
  have hHH : ∀ w ∈ hullCorners S', Erdos99.toC.symm w ∈ X' := by
    intro w hw
    rw [mem_cornersR, LinearIsometryEquiv.apply_symm_apply]
    exact hw
  have hlev : ∀ z ∈ X, inner ℝ xm u ≤ inner ℝ z u ∧ inner ℝ z u ≤ inner ℝ xM u := by
    intro z hz
    have hz1 : Erdos99.toC z ∈ hullCorners S := (mem_cornersR _ z).1 hz
    have hz2 : Erdos99.toC z ∈ convexHull ℝ (hullCorners S' : Set ℂ) := by
      rw [convexHull_hullCorners]
      exact hSS' (Finset.mem_coe.2 (hullCorners_subset S hz1))
    have a1 := le_inner_of_mem_convexHull (fun w hw => (hlev' _ (hHH w hw)).1) hz2
    have a2 := inner_le_of_mem_convexHull (fun w hw => (hlev' _ (hHH w hw)).2) hz2
    rw [LinearIsometryEquiv.symm_apply_apply] at a1 a2
    exact ⟨a1, a2⟩
  have h1 := projSum_le_two_mul (inConvexPosition_cornersR_hullCorners S)
    (three_le_card_cornersR_hullCorners hS) hu hlev
  have h2 := two_inner_le_projSum hX' h3' hxM hxm u
  rw [inner_sub_left] at h2
  linarith

/-- **LC1's `PerimeterMono`, proved.** -/
theorem perimeterMono : PerimeterMono := by
  intro S S' hS hSS'
  have hsub : convexHull ℝ (S : Set ℂ) ⊆ convexHull ℝ (S' : Set ℂ) :=
    convexHull_min hSS' (convex_convexHull ℝ _)
  have hS' : (interior (convexHull ℝ (S' : Set ℂ))).Nonempty := hS.mono (interior_mono hsub)
  rw [polyPerimeter_eq_cornerPerimeter hS, polyPerimeter_eq_cornerPerimeter hS']
  have hI := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) Real.pi_pos.le
    ((continuous_projSum (cornersR (hullCorners S))).intervalIntegrable 0 Real.pi)
    ((continuous_projSum (cornersR (hullCorners S'))).intervalIntegrable 0 Real.pi)
    (fun θ _ => projSum_mono hS hS' hSS' (Erdos99.norm_unitVec θ))
  rw [integral_projSum, integral_projSum] at hI
  linarith

/- ### Cauchy's formula for convex polygons -/

theorem dirWidth_hull_eq {S : Finset ℂ} (hS : (interior (convexHull ℝ (S : Set ℂ))).Nonempty)
    {u : ℝ²} (hu : ‖u‖ = 1) :
    2 * dirWidth (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)) u =
      projSum (cornersR (hullCorners S)) u := by
  set X := cornersR (hullCorners S)
  set K := Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)
  have hX : InConvexPosition X := inConvexPosition_cornersR_hullCorners S
  have h3 : 3 ≤ X.card := three_le_card_cornersR_hullCorners hS
  have hne : X.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨xM, hxM, xm, hxm, hlev⟩ := exists_max_min_inner hne u
  have hHH : ∀ w ∈ hullCorners S, Erdos99.toC.symm w ∈ X := by
    intro w hw
    rw [mem_cornersR, LinearIsometryEquiv.apply_symm_apply]
    exact hw
  have hK : ∀ p ∈ K, inner ℝ xm u ≤ inner ℝ p u ∧ inner ℝ p u ≤ inner ℝ xM u := by
    intro p hp
    have hp' : Erdos99.toC p ∈ convexHull ℝ (hullCorners S : Set ℂ) := by
      rw [convexHull_hullCorners]; exact hp
    have a1 := le_inner_of_mem_convexHull (fun w hw => (hlev _ (hHH w hw)).1) hp'
    have a2 := inner_le_of_mem_convexHull (fun w hw => (hlev _ (hHH w hw)).2) hp'
    rw [LinearIsometryEquiv.symm_apply_apply] at a1 a2
    exact ⟨a1, a2⟩
  have hXK : ∀ x ∈ X, x ∈ K := by
    intro x hx
    show Erdos99.toC x ∈ convexHull ℝ (S : Set ℂ)
    exact subset_convexHull ℝ _ (Finset.mem_coe.2 (hullCorners_subset S ((mem_cornersR _ x).1 hx)))
  have hW : dirWidth K u = inner ℝ (xM - xm) u := by
    apply le_antisymm
    · unfold dirWidth
      apply csSup_le (((Set.nonempty_of_mem (hXK xM hxM)).prod
        (Set.nonempty_of_mem (hXK xm hxm))).image _)
      rintro _ ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
      show inner ℝ (p - q) u ≤ inner ℝ (xM - xm) u
      rw [inner_sub_left, inner_sub_left]
      have := hK p hp; have := hK q hq
      linarith
    · unfold dirWidth
      apply le_csSup
      · refine ⟨inner ℝ xM u - inner ℝ xm u, ?_⟩
        rintro _ ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
        show inner ℝ (p - q) u ≤ _
        rw [inner_sub_left]
        have := hK p hp; have := hK q hq
        linarith
      · exact ⟨(xM, xm), ⟨hXK xM hxM, hXK xm hxm⟩, rfl⟩
  have h1 := projSum_le_two_mul hX h3 hu hlev
  have h2 := two_inner_le_projSum hX h3 hxM hxm u
  rw [hW]
  rw [inner_sub_left] at h2 ⊢
  linarith

/-- **Cauchy's formula for convex polygons:** for a finite `S ⊆ ℂ` whose hull has interior points,
LC4's perimeter of the hull of `S` drawn in `ℝ²` is LC1's `polyPerimeter S`. -/
theorem convexPerimeter_hull_eq {S : Finset ℂ} (hS : (interior (convexHull ℝ (S : Set ℂ))).Nonempty) :
    convexPerimeter (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)) = polyPerimeter S := by
  set K := Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)
  have hb : Bornology.IsBounded (convexHull ℝ (S : Set ℂ)) :=
    (S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded
  have hKb : Bornology.IsBounded K := by
    refine Metric.isBounded_iff.2 ⟨Metric.diam (convexHull ℝ (S : Set ℂ)), fun p hp q hq => ?_⟩
    rw [← LinearIsometryEquiv.dist_map Erdos99.toC p q]
    exact Metric.dist_le_diam_of_mem hb hp hq
  have hKne : K.Nonempty := by
    obtain ⟨z, hz⟩ := hS
    refine ⟨Erdos99.toC.symm z, ?_⟩
    show Erdos99.toC (Erdos99.toC.symm z) ∈ convexHull ℝ (S : Set ℂ)
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact interior_subset hz
  rw [convexPerimeter_eq_integral_dirWidth hKne hKb, polyPerimeter_eq_cornerPerimeter hS]
  have hc : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, dirWidth K (Erdos99.unitVec θ) =
      (1 / 2 : ℝ) * projSum (cornersR (hullCorners S)) (Erdos99.unitVec θ) := by
    intro θ _
    have := dirWidth_hull_eq hS (Erdos99.norm_unitVec θ)
    linarith
  rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const_mul, integral_projSum]
  ring

/-- The same bound as `barbierBound`, through LC4's `convexPerimeter_le_pi_mul_diam` (a check). -/
theorem polyPerimeter_le_pi_mul_diam_hull {S : Finset ℂ}
    (hS : (interior (convexHull ℝ (S : Set ℂ))).Nonempty) :
    polyPerimeter S ≤ Real.pi * Metric.diam (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)) := by
  rw [← convexPerimeter_hull_eq hS]
  have hb : Bornology.IsBounded (convexHull ℝ (S : Set ℂ)) :=
    (S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded
  have hKb : Bornology.IsBounded (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)) := by
    refine Metric.isBounded_iff.2 ⟨Metric.diam (convexHull ℝ (S : Set ℂ)), fun p hp q hq => ?_⟩
    rw [← LinearIsometryEquiv.dist_map Erdos99.toC p q]
    exact Metric.dist_le_diam_of_mem hb hp hq
  have hKne : (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)).Nonempty := by
    obtain ⟨z, hz⟩ := hS
    refine ⟨Erdos99.toC.symm z, ?_⟩
    show Erdos99.toC (Erdos99.toC.symm z) ∈ convexHull ℝ (S : Set ℂ)
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact interior_subset hz
  exact (convexPerimeter_le_pi_mul_diam hKne hKb).2

end Erdos99Lean
