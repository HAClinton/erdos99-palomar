module

public import Erdos99Lean.TruncCells
public import Erdos99Lean.DiamBounds
public import Erdos99Lean.S0a

@[expose] public section

/-!
# Erdős 99 in Lean, Lean twin push LC5: `SCOPE_G3o:L4`'s area half, and the hull variant of `FAMILIES:S0` (a)

Workspace file `data/erdos-99/lean/Erdos99Lean/L4Hull.lean` (Lean push LC5, 2026-12-16).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Rows proposed (the registry holds the reviewed verdict)

* `SCOPE_G3o:L4`, the area half (`data/erdos-99/g3/SCOPE_G3o.md`, L4): for every optimum with `D ≥ 2`,
  `area(conv A) ≥ πD²/4 − (2π/√3)·D`. This is LC4's named hypothesis `L4Area` (`S0a.lean`), discharged here:
  `l4Area`.
* `FAMILIES:S0` (a), the hull variant decided at log LC4R: with `L4Area` gone, `IsOptimal.s0a_hull` and its
  corollaries keep one named hypothesis, `Bonnesen` (`BonnesenAt` at `conv A` is what they use):
  `IsOptimal.s0a_hull_bon`, `IsOptimal.s0a_hull_pos_bon`, `IsOptimal.rho_hull_le_rpow_bon`.

## Credit

The proof is the write-up's (SCOPE_G3o, L4's proof): `n` disjoint truncated cells of area at least `√3/2` lie in
`conv A ⊕ B(1/√3)`, whose area is at most `area + (1/√3)·per + π/3` (Steiner), with `per ≤ πD` (Barbier) and
`P:Theorem 11`'s upper half `D ≤ √(2√3n/π)`; our proof uses LC3's sharp form, so the degenerate case needs its own
line. From LC8: `card_mul_le_volume` (`TruncCells.lean`), `volume_minkBall_le` (`Collars.lean`),
`cornerPerimeter_le_pi_mul_diam` (`PolyPerimeter.lean`), `InConvexPosition` (`FaceWalk.lean`). From LC3:
`IsOptimal.diam_le_sharp` (`DiamBounds.lean`). From LC4: `L4AreaAt`, `L4Area`, `IsOptimal.s0a_hull`,
`IsOptimal.s0a_hull_pos`, `IsOptimal.rho_hull_le_rpow` (`S0a.lean`). From the Factory Droid chain
(`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`, Apache-2.0), vendored unchanged:
`E99.DensityBound.voronoiCell`. The one-dimensional count of the degenerate case (`n ≤ D + 1` on a line) is classical;
the Factory proves its own form, `card_le_diam_add_one_of_collinear` (its `MainSix.lean`, not vendored; log E-21),
which we do not use. `cornersOf` repeats, in the plane, LC8's `hullCorners` and its two lemmas (`CaseH.lean`,
`PolyPerimeter.lean`), which live in `ℂ`.

## Definitions, in plain words

* `cornersOf A`: the points of `A` that are corners (extreme points) of `conv A`.

## Theorems, in plain words

* `cornersOf_subset`, `extremePoints_convexHull_eq_cornersOf`, `convexHull_cornersOf`, `inConvexPosition_cornersOf`:
  the corners lie in `A`, are the extreme points of `conv A`, have the same hull as `A` and are in convex position.
* `cornersOf_nonempty`: a nonempty `A` has a corner.
* **`card_le_of_sep_Icc`**: a finite set of reals, pairwise at least 1 apart, inside `[0, L]` (`L ≥ 0`) has at most
  `L + 1` points.
* **`card_le_of_subset_segment`**: a 1-separated finite set of the plane inside the segment `[a, b]` has at most
  `|a − b| + 1` points.
* **`card_mul_le_area_add`**: a 1-separated `A` whose hull has at least three corners has
  `|A|·√3/2 ≤ area(conv A) + (1/√3)·πD + π/3`.
* **`IsOptimal.l4AreaAt`**, **`l4Area`**: `SCOPE_G3o:L4`, area half: every optimal `n`-set with `D ≥ 2` has
  `πD²/4 − (2π/√3)·D ≤ area(conv A)`; that is LC4's `L4Area`.
* `IsOptimal.s0a_hull_bon`: (`Bonnesen`) every optimal `n`-set with `D ≥ 2` has `R_A − D/2 ≤ √(2D/√3)`, `R_A` the
  circumradius of `conv A`.
* `IsOptimal.s0a_hull_pos_bon`: the same for every `D > 0`.
* `IsOptimal.rho_hull_le_rpow_bon`: (`Bonnesen`) for `D ≥ 2`, the distance `ρ_A` of LC4's `hullRho` is at most
  `1.0367·D^{3/4} + 0.5571·D^{1/4}`.

Dialect: the site checker's (`context/checker-rules.md`); the Lean catch-up is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### The corners of a finite planar set -/

/-- The corners of `A`: the points of `A` that are extreme points of `conv A`. -/
noncomputable def cornersOf (A : Finset ℝ²) : Finset ℝ² :=
  A.filter (fun x => x ∈ Set.extremePoints ℝ (convexHull ℝ (A : Set ℝ²)))

theorem cornersOf_subset (A : Finset ℝ²) : cornersOf A ⊆ A := Finset.filter_subset _ _

theorem extremePoints_convexHull_eq_cornersOf (A : Finset ℝ²) :
    Set.extremePoints ℝ (convexHull ℝ (A : Set ℝ²)) = (cornersOf A : Set ℝ²) := by
  ext z
  constructor
  · intro hz
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨extremePoints_convexHull_subset hz, hz⟩)
  · intro hz
    exact (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2

theorem convexHull_cornersOf (A : Finset ℝ²) :
    convexHull ℝ (cornersOf A : Set ℝ²) = convexHull ℝ (A : Set ℝ²) := by
  have hK := closure_convexHull_extremePoints (A.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
    (convex_convexHull ℝ (A : Set ℝ²))
  rw [extremePoints_convexHull_eq_cornersOf] at hK
  rw [← hK, ((cornersOf A).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq]

theorem inConvexPosition_cornersOf (A : Finset ℝ²) : InConvexPosition (cornersOf A) := by
  intro x hx
  rw [convexHull_cornersOf]
  exact (Finset.mem_filter.1 hx).2

theorem cornersOf_nonempty {A : Finset ℝ²} (hA : A.Nonempty) : (cornersOf A).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hc := convexHull_cornersOf A
  rw [h, Finset.coe_empty, convexHull_empty] at hc
  obtain ⟨p, hp⟩ := hA
  have hpA := subset_convexHull ℝ (A : Set ℝ²) (Finset.mem_coe.2 hp)
  rw [← hc] at hpA
  exact hpA

/- ### The degenerate case: points on a segment -/

/-- **One-dimensional packing:** a finite set of reals, pairwise at least 1 apart, inside `[0, L]` (`L ≥ 0`), has at
most `L + 1` points. -/
theorem card_le_of_sep_Icc (T : Finset ℝ) : ∀ L : ℝ, 0 ≤ L →
    (∀ x ∈ T, ∀ y ∈ T, x ≠ y → 1 ≤ |x - y|) → (∀ x ∈ T, 0 ≤ x ∧ x ≤ L) → (T.card : ℝ) ≤ L + 1 := by
  induction T using Finset.induction_on_max with
  | empty =>
    intro L hL _ _
    simp only [Finset.card_empty, Nat.cast_zero]
    linarith
  | insert a s ha ih =>
    intro L hL hsep hT
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [Finset.card_insert_of_notMem has]
    push_cast
    have haL : a ≤ L := (hT a (Finset.mem_insert_self a s)).2
    rcases s.eq_empty_or_nonempty with hs | hs
    · rw [hs, Finset.card_empty]
      push_cast
      linarith
    · have hle : ∀ x ∈ s, x ≤ a - 1 := by
        intro x hx
        have hxa : x < a := ha x hx
        have h1 := hsep x (Finset.mem_insert_of_mem hx) a (Finset.mem_insert_self a s) (ne_of_lt hxa)
        rw [abs_of_neg (by linarith)] at h1
        linarith
      obtain ⟨x0, hx0⟩ := hs
      have h0 : 0 ≤ a - 1 := le_trans (hT x0 (Finset.mem_insert_of_mem hx0)).1 (hle x0 hx0)
      have hs' := ih (a - 1) h0
        (fun x hx y hy hxy => hsep x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
        (fun x hx => ⟨(hT x (Finset.mem_insert_of_mem hx)).1, hle x hx⟩)
      linarith

/-- **A 1-separated set on a segment:** if every point of `A` lies in `[a, b]`, then `|A| ≤ |a − b| + 1`. -/
theorem card_le_of_subset_segment {A : Finset ℝ²} (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y)
    {a b : ℝ²} (hA : ∀ x ∈ A, x ∈ segment ℝ a b) : (A.card : ℝ) ≤ dist a b + 1 := by
  have hpar : ∀ x ∈ A, ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ x = a + θ • (b - a) := by
    intro x hx
    have h := hA x hx
    rw [segment_eq_image'] at h
    obtain ⟨θ, ⟨h0, h1⟩, hθ⟩ := h
    exact ⟨θ, h0, h1, hθ.symm⟩
  choose! θ hθ0 hθ1 hθx using hpar
  have hdist : ∀ x ∈ A, ∀ y ∈ A, dist x y = |θ x * dist a b - θ y * dist a b| := by
    intro x hx y hy
    have e : x - y = (θ x - θ y) • (b - a) := by
      conv_lhs => rw [hθx x hx, hθx y hy]
      rw [sub_smul]
      abel
    rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm b a, ← sub_mul,
      abs_mul, abs_of_nonneg (dist_nonneg (x := a) (y := b))]
  set f : ℝ² → ℝ := fun x => θ x * dist a b with hf
  have hinj : Set.InjOn f (A : Set ℝ²) := by
    intro x hx y hy hxy
    by_contra hne
    have h1 := hsep x hx y hy hne
    rw [hdist x hx y hy] at h1
    have h2 : θ x * dist a b - θ y * dist a b = 0 := by
      have := hxy
      simp only [hf] at this
      linarith
    rw [h2, abs_zero] at h1
    linarith
  have hcard : (A.image f).card = A.card := Finset.card_image_of_injOn hinj
  have hT := card_le_of_sep_Icc (A.image f) (dist a b) dist_nonneg
    (by
      intro u hu v hv huv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
      have hxy : x ≠ y := fun h => huv (by rw [h])
      have h1 := hsep x hx y hy hxy
      rw [hdist x hx y hy] at h1
      exact h1)
    (by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
      have hd : 0 ≤ dist a b := dist_nonneg
      constructor
      · exact mul_nonneg (hθ0 x hx) hd
      · have := mul_le_mul_of_nonneg_right (hθ1 x hx) hd
        simp only [hf]
        linarith)
  rw [hcard] at hT
  exact hT

/- ### The truncated cells in `conv A ⊕ B(1/√3)` -/

/-- **The packing count with Steiner:** a 1-separated `A` whose hull has at least three corners has
`|A|·√3/2 ≤ area(conv A) + (1/√3)·πD + π/3`. -/
theorem card_mul_le_area_add {A : Finset ℝ²} (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y)
    (h3 : 3 ≤ (cornersOf A).card) :
    (A.card : ℝ) * (Real.sqrt 3 / 2) ≤ planeArea (convexHull ℝ (A : Set ℝ²)) +
      (Real.sqrt 3)⁻¹ * (Real.pi * Metric.diam (A : Set ℝ²)) + Real.pi / 3 := by
  set X := cornersOf A with hXdef
  set ρ : ℝ := (Real.sqrt 3)⁻¹ with hρdef
  have hρ : 0 ≤ ρ := by positivity
  have hρ2 : ρ * ρ = 1 / 3 := by
    rw [hρdef, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hcell : ∀ y ∈ A, E99.DensityBound.voronoiCell A y ⊆ minkBall (convexHull ℝ (X : Set ℝ²)) ρ := by
    intro y hy z hz
    refine ⟨y, ?_, ?_⟩
    · rw [hXdef, convexHull_cornersOf]
      exact subset_convexHull ℝ _ (Finset.mem_coe.2 hy)
    · have h1 : dist z y ^ 2 < 1 / 3 := hz.1
      by_contra hc
      push Not at hc
      have h2 := mul_self_lt_mul_self hρ hc
      nlinarith
  have hV := card_mul_le_volume hsep (Finset.Subset.refl A) hcell
  have hM := volume_minkBall_le (inConvexPosition_cornersOf A) h3 hρ
  have hfin : MeasureTheory.volume (convexHull ℝ (X : Set ℝ²)) ≠ ⊤ :=
    ((X.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).measure_lt_top).ne
  have hper0 : 0 ≤ cornerPerimeter X := Finset.sum_nonneg fun a _ => norm_nonneg _
  have hs : 0 ≤ ρ * cornerPerimeter X + Real.pi * ρ ^ 2 := by positivity
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hs] at hM
  have hle := hV.trans hM
  rw [ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg hs)] at hle
  have harea : (MeasureTheory.volume (convexHull ℝ (X : Set ℝ²))).toReal =
      planeArea (convexHull ℝ (A : Set ℝ²)) := by
    rw [hXdef, convexHull_cornersOf]
    rfl
  have hbA : Bornology.IsBounded (A : Set ℝ²) := A.finite_toSet.isBounded
  have hdX : Metric.diam (X : Set ℝ²) ≤ Metric.diam (A : Set ℝ²) :=
    Metric.diam_mono (Finset.coe_subset.2 (cornersOf_subset A)) hbA
  have hP : cornerPerimeter X ≤ Real.pi * Metric.diam (A : Set ℝ²) :=
    (cornerPerimeter_le_pi_mul_diam (inConvexPosition_cornersOf A) h3).trans
      (mul_le_mul_of_nonneg_left hdX Real.pi_pos.le)
  have hρP : ρ * cornerPerimeter X ≤ ρ * (Real.pi * Metric.diam (A : Set ℝ²)) :=
    mul_le_mul_of_nonneg_left hP hρ
  have hpi : Real.pi * ρ ^ 2 = Real.pi / 3 := by
    rw [sq, hρ2]
    ring
  rw [harea, hpi] at hle
  linarith

/- ### `SCOPE_G3o:L4`, the area half -/

/-- **`SCOPE_G3o:L4`, area half:** every optimal `n`-set with `D ≥ 2` has `πD²/4 − (2π/√3)·D ≤ area(conv A)`. -/
theorem IsOptimal.l4AreaAt {n : ℕ} {A : Finset ℝ²} (hA : IsOptimal n A) (hD : 2 ≤ Metric.diam (A : Set ℝ²)) :
    L4AreaAt A := by
  unfold L4AreaAt
  set D := Metric.diam (A : Set ℝ²) with hDdef
  set s := Real.sqrt 3 with hsdef
  have hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y := fun x hx y hy hxy => hA.2.1.1 x hx y hy hxy
  have hs0 : 0 < s := by positivity
  have hss : s * s = 3 := Real.mul_self_sqrt (by norm_num)
  have hs74 : s ≤ 7 / 4 := by nlinarith
  have hs2 : s < 2 := by linarith
  have hpi := Real.pi_gt_three
  have hD0 : 0 ≤ D := by linarith
  have hup := hA.diam_le_sharp
  have hD2 : D ^ 2 ≤ 2 * s * (n : ℝ) / Real.pi := by
    have h := pow_le_pow_left₀ hD0 hup 2
    rwa [Real.sq_sqrt (by positivity)] at h
  rw [le_div_iff₀ Real.pi_pos] at hD2
  have hn : (A.card : ℝ) = n := by rw [hA.1]
  have hcnt : Real.pi * D ^ 2 / 4 ≤ (A.card : ℝ) * (s / 2) := by
    rw [hn]
    nlinarith
  by_cases h3 : 3 ≤ (cornersOf A).card
  · have key := card_mul_le_area_add hsep h3
    have e1 : s⁻¹ * (Real.pi * D) = Real.pi * D / s := by
      rw [inv_mul_eq_div]
    have e3 : Real.pi / 3 ≤ Real.pi * D / s := by
      rw [le_div_iff₀ hs0]
      nlinarith
    have e2 : 2 * Real.pi / s * D = 2 * (Real.pi * D / s) := by ring
    rw [e1] at key
    rw [e2]
    linarith
  · exfalso
    have hAne : A.Nonempty := Finset.card_pos.1 (by have := two_le_card A hA.2.1; omega)
    have hXne := cornersOf_nonempty hAne
    have hpos := Finset.card_pos.2 hXne
    have hseg : ∃ a ∈ A, ∃ b ∈ A, ∀ x ∈ A, x ∈ segment ℝ a b := by
      rcases (show (cornersOf A).card = 1 ∨ (cornersOf A).card = 2 by omega) with h1 | h2
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
        have haA : a ∈ A := cornersOf_subset A (by rw [ha]; exact Finset.mem_singleton_self a)
        refine ⟨a, haA, a, haA, fun x hx => ?_⟩
        have hxc := subset_convexHull ℝ (A : Set ℝ²) (Finset.mem_coe.2 hx)
        rw [← convexHull_cornersOf, ha, Finset.coe_singleton, convexHull_singleton] at hxc
        rw [segment_same]
        exact hxc
      · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.1 h2
        have haA : a ∈ A := cornersOf_subset A (by rw [hab]; exact Finset.mem_insert_self a {b})
        have hbX : b ∈ cornersOf A := by
          rw [hab]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        have hbA : b ∈ A := cornersOf_subset A hbX
        refine ⟨a, haA, b, hbA, fun x hx => ?_⟩
        have hxc := subset_convexHull ℝ (A : Set ℝ²) (Finset.mem_coe.2 hx)
        rw [← convexHull_cornersOf, hab, Finset.coe_pair, convexHull_pair] at hxc
        exact hxc
    obtain ⟨a, ha, b, hb, hsub⟩ := hseg
    have hc := card_le_of_subset_segment hsep hsub
    have hab : dist a b ≤ D := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded ha hb
    have hcD : (A.card : ℝ) ≤ D + 1 := by linarith
    have h1 : (A.card : ℝ) * (s / 2) ≤ (D + 1) * (7 / 8) := by
      have hc0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
      nlinarith
    nlinarith

/-- **LC4's `L4Area` holds.** -/
theorem l4Area : L4Area := fun _ _ hA hD => hA.l4AreaAt hD

/- ### The hull variant of `FAMILIES:S0` (a) on `Bonnesen` alone -/

/-- (`Bonnesen`) every optimal `n`-set with `D ≥ 2` has `R_A − D/2 ≤ √(2D/√3)`. -/
theorem IsOptimal.s0a_hull_bon (hBon : Bonnesen) {n : ℕ} {A : Finset ℝ²} (hA : IsOptimal n A)
    (hD : 2 ≤ Metric.diam (A : Set ℝ²)) :
    hullRadius A - Metric.diam (A : Set ℝ²) / 2 ≤ Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) :=
  hA.s0a_hull hBon l4Area hD

/-- (`Bonnesen`) the same for every `D > 0`. -/
theorem IsOptimal.s0a_hull_pos_bon (hBon : Bonnesen) {n : ℕ} {A : Finset ℝ²} (hA : IsOptimal n A)
    (hD : 0 < Metric.diam (A : Set ℝ²)) :
    hullRadius A - Metric.diam (A : Set ℝ²) / 2 ≤ Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) :=
  hA.s0a_hull_pos hBon l4Area hD

/-- (`Bonnesen`) for `D ≥ 2`, `ρ_A ≤ 1.0367·D^{3/4} + 0.5571·D^{1/4}`. -/
theorem IsOptimal.rho_hull_le_rpow_bon (hBon : Bonnesen) {n : ℕ} {A : Finset ℝ²} (hA : IsOptimal n A)
    (hD : 2 ≤ Metric.diam (A : Set ℝ²)) :
    hullRho A ≤ 10367 / 10000 * Metric.diam (A : Set ℝ²) ^ ((3 : ℝ) / 4) +
      5571 / 10000 * Metric.diam (A : Set ℝ²) ^ ((1 : ℝ) / 4) :=
  hA.rho_hull_le_rpow hBon l4Area hD

end Erdos99Lean
