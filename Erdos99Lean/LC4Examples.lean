module

public import Erdos99Lean.S0a

@[expose] public section

/-!
# Erdős 99 in Lean, Lean catch-up push LC4: non-vacuity for `ConvexPerimeter.lean` and `S0a.lean`

Workspace file `data/erdos-99/lean/Erdos99Lean/LC4Examples.lean` (Lean push LC4, 2026-12-11).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

Each example applies a main theorem to an explicit instance of its hypotheses (`lean/WORKING_RULES.md` rule 4.6). The
body is the closed unit disc about the origin (`LC4Ex.disc`, a body of constant width 2); the finite set is the pair
`LC4Ex.pair = {(−1, 0), (1, 0)}` (diameter 2, the range `D ≥ 2` of `SCOPE_G3o:L4`).

## Rows proposed (the registry holds the reviewed verdict)

None: non-vacuity only, for the statements `ConvexPerimeter.lean` and `S0a.lean` propose for `FAMILIES:S0` (a).

## Theorems, in plain words

* `LC4Ex.pt_apply_zero`, `LC4Ex.pt_apply_one`, `LC4Ex.dist_pt`: the point `pt a b = (a, b)`, its coordinates, and the
  distance of two such points.
* `LC4Ex.norm_pt_one`: `‖(±1, 0)‖ = 1`.
* `LC4Ex.disc_width`: the unit disc has width 2 in every direction (`dirWidth_closedBall`).
* `LC4Ex.disc_barbier`: `barbier` at the disc: `per = π·2`.
* `LC4Ex.disc_perimeter`: `convexPerimeter_closedBall` at the disc: `per = 2π·1`, by direct integration (the two
  agree: the definition and Barbier's theorem checked against each other).
* `LC4Ex.disc_incircle`: `constWidth_incircle` at the disc.
* `LC4Ex.encRadius_disc`, `LC4Ex.inRadius_disc`: the disc's circumradius and inradius are 1.
* `LC4Ex.planeArea_disc`: the disc's area is `π`.
* `LC4Ex.bonnesen_hyps_disc`: the hypotheses of `Bonnesen` hold at the disc (compact, convex, interior points).
* `LC4Ex.bonnesenAt_disc`: **`Bonnesen`'s one-body form holds at the disc** (both sides 0: the equality case).
* `LC4Ex.diam_pair`, `LC4Ex.pair_nonempty`, `LC4Ex.pair_subset_disc`: the pair has diameter 2, is non-empty and lies
  in the disc.
* `LC4Ex.l4AreaAt_pair`: **`L4Area`'s one-set form holds at the pair** (`D = 2`: the bound `π − 4π/√3` is negative).
* `LC4Ex.s0a_of_body_instance`: **every hypothesis of `s0a_of_body` at once**, at the disc and the pair (T34): the
  conclusion `encRadius disc − 1 ≤ (4/√3)^{1/2}`.
* `LC4Ex.pair_instance`: `encRadius_le_of_pair` at the disc with `t, w = (±1, 0)`, `D = 2`.
* `LC4Ex.disc_widths`, `LC4Ex.disc_barbier_le`: Cauchy's formula as widths and Barbier's inequality at the disc.
* `LC4Ex.pair_perimeter_le`: monotonicity (`convexPerimeter_mono`) at the pair inside the disc.
* `LC4Ex.pair_s0b`: the hull variant of S0 (b) (`s0b_hull`) at the pair's diametral pair.
* `LC4Ex.sing`, `LC4Ex.sing_nonempty`, `LC4Ex.hull_sing`, `LC4Ex.diam_sing`, `LC4Ex.supportFn_zero`, `LC4Ex.convexPerimeter_zero`,
  `LC4Ex.planeArea_zero`, `LC4Ex.encRadius_zero`, `LC4Ex.inRadius_zero`: the one-point set `{0}`, its hull `{0}`, and
  that hull's support function, perimeter, area, circumradius and inradius, all 0.
* `LC4Ex.bonnesenAt_hull_sing`, `LC4Ex.l4AreaAt_sing`, `LC4Ex.s0a_hull_instance`: **every hypothesis of
  `s0a_hull_of_area` at once**, at `{0}` (T34). This instance is degenerate (`D = 0`, every term 0): a finite set with
  `D > 0` has a polygon or a segment as its hull, whose perimeter by Cauchy's formula is not computed in this push.

Not in reach, with the reason (stated in `data/erdos-99/lean/LC4_LEAN.md` §4 too):
* `s0a`, `IsOptimal.s0a`, `IsOptimal.s0a_rho`, `IsOptimal.s0a_decimal`, `IsOptimal.rho_le`, `IsOptimal.rho_le_rpow`,
  `palBody_incircle`, `palRadius_le_nine_tenths`, `palBody_interior`, `palRho_sq`: the hypothesis `PalCompletion`
  (Pál's theorem for every finite set) has no instance short of proving it (LC2's and LC3's reason); `Bonnesen` and
  `L4Area` are global statements (every convex body, every optimal set with `D ≥ 2`), whose one-set forms hold at the
  disc and the pair above. `s0a_of_body`, the composition's whole computation, is instantiated above with every
  hypothesis at once. `IsOptimal.s0a_hull` and `IsOptimal.rho_hull_le_rpow` have the global `Bonnesen` and `L4Area`
  as hypotheses (the same reason); their one-set form `s0a_hull_of_area` is instantiated at `{0}` above.
* The Reuleaux triangle: its constant width is not in our Lean (its `dirWidth` would need the support function of an
  intersection of three discs); the disc is the instance.
* A polygon against LC1's `polyPerimeter`: the support function of a polygon is a maximum of linear functions and its
  integral a sum over the angular sectors of its corners; not in reach in this push (the disc is checked instead).

Dialect: the site checker's (`context/checker-rules.md`); the Lean catch-up is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean.LC4Ex

/-- The point `(a, b)`. -/
noncomputable def pt (a b : ℝ) : ℝ² := !₂[a, b]

/-- The closed unit disc about the origin. -/
noncomputable def disc : Set ℝ² := Metric.closedBall (0 : ℝ²) 1

/-- The pair `{(−1, 0), (1, 0)}`. -/
noncomputable def pair : Finset ℝ² := {pt (-1) 0, pt 1 0}

theorem pt_apply_zero (a b : ℝ) : pt a b 0 = a := rfl

theorem pt_apply_one (a b : ℝ) : pt a b 1 = b := rfl

theorem dist_pt (a b c d : ℝ) : dist (pt a b) (pt c d) = Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, pt_apply_zero, pt_apply_zero, pt_apply_one, pt_apply_one,
    Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem norm_pt_one : ‖pt 1 0‖ = 1 ∧ ‖pt (-1) 0‖ = 1 := by
  constructor
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, pt_apply_zero, pt_apply_one, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    norm_num
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, pt_apply_zero, pt_apply_one, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    norm_num

/- ### `ConvexPerimeter.lean` at the disc -/

theorem disc_width : ∀ u : ℝ², ‖u‖ = 1 → dirWidth disc u = 2 := by
  intro u hu
  rw [disc, dirWidth_closedBall 0 zero_le_one hu]
  norm_num

theorem disc_barbier : convexPerimeter disc = Real.pi * 2 :=
  barbier ⟨0, Metric.mem_closedBall_self zero_le_one⟩ Metric.isBounded_closedBall disc_width

theorem disc_perimeter : convexPerimeter disc = 2 * Real.pi * 1 :=
  convexPerimeter_closedBall 0 zero_le_one

theorem disc_incircle :
    Metric.closedBall (encCentre disc) (2 - encRadius disc) ⊆ disc ∧ inRadius disc = 2 - encRadius disc :=
  constWidth_incircle ⟨0, Metric.mem_closedBall_self zero_le_one⟩ (isCompact_closedBall 0 1)
    (convex_closedBall 0 1) disc_width

theorem encRadius_disc : encRadius disc = 1 := by
  apply le_antisymm
  · exact encRadius_le ⟨0, Metric.mem_closedBall_self zero_le_one⟩ (subset_refl _)
  · have h1 : pt 1 0 ∈ disc := by
      rw [disc, Metric.mem_closedBall, dist_zero_right, norm_pt_one.1]
    have h2 : pt (-1) 0 ∈ disc := by
      rw [disc, Metric.mem_closedBall, dist_zero_right, norm_pt_one.2]
    have h := half_dist_le_encRadius (K := disc) Metric.isBounded_closedBall h1 h2
    rw [dist_pt] at h
    have e : Real.sqrt ((1 - -1) ^ 2 + (0 - 0) ^ 2) = 2 := by
      rw [show ((1 : ℝ) - -1) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [e] at h
    linarith

theorem inRadius_disc : inRadius disc = 1 := by
  rw [disc_incircle.2, encRadius_disc]
  norm_num

theorem planeArea_disc : planeArea disc = Real.pi := by
  rw [planeArea, disc, EuclideanSpace.volume_closedBall_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal Real.pi_pos.le]

theorem bonnesen_hyps_disc : IsCompact disc ∧ Convex ℝ disc ∧ (interior disc).Nonempty :=
  ⟨isCompact_closedBall 0 1, convex_closedBall 0 1,
    interior_nonempty_of_closedBall_subset zero_lt_one (subset_refl _)⟩

theorem bonnesenAt_disc : BonnesenAt disc := by
  unfold BonnesenAt
  rw [encRadius_disc, inRadius_disc, disc_perimeter, planeArea_disc]
  apply le_of_eq
  ring

/- ### `S0a.lean` at the disc and the pair -/

theorem diam_pair : Metric.diam (pair : Set ℝ²) = 2 := by
  rw [pair, Finset.coe_insert, Finset.coe_singleton, Metric.diam_pair, dist_pt,
    show ((-1 : ℝ) - 1) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem pair_nonempty : pair.Nonempty := ⟨pt (-1) 0, Finset.mem_insert_self _ _⟩

theorem pair_subset_disc : (pair : Set ℝ²) ⊆ disc := by
  intro z hz
  rw [pair, Finset.coe_insert, Finset.coe_singleton] at hz
  rw [disc, Metric.mem_closedBall, dist_zero_right]
  rcases Set.mem_insert_iff.1 hz with h | h
  · rw [h, norm_pt_one.2]
  · rw [Set.mem_singleton_iff.1 h, norm_pt_one.1]

theorem l4AreaAt_pair : L4AreaAt pair := by
  unfold L4AreaAt
  rw [diam_pair]
  have hp : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hs : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h1 : Real.pi ≤ 2 * Real.pi / Real.sqrt 3 * 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    nlinarith [Real.pi_pos]
  have h2 : (0 : ℝ) ≤ planeArea (convexHull ℝ (pair : Set ℝ²)) := ENNReal.toReal_nonneg
  linarith [h1, h2]

/-- Every hypothesis of `s0a_of_body` at once, at the disc and the pair. -/
theorem s0a_of_body_instance :
    encRadius disc - Metric.diam (pair : Set ℝ²) / 2 ≤
      Real.sqrt (2 * Metric.diam (pair : Set ℝ²) / Real.sqrt 3) :=
  s0a_of_body pair_nonempty pair_subset_disc (convex_closedBall 0 1) (isCompact_closedBall 0 1)
    (fun u hu => by rw [disc_width u hu, diam_pair]) bonnesenAt_disc l4AreaAt_pair

theorem pair_instance : encRadius disc ≤ 9 / 10 * 2 := by
  have h1 : pt 1 0 ∈ disc := by
    rw [disc, Metric.mem_closedBall, dist_zero_right, norm_pt_one.1]
  have h2 : pt (-1) 0 ∈ disc := by
    rw [disc, Metric.mem_closedBall, dist_zero_right, norm_pt_one.2]
  obtain ⟨hD0, hdist⟩ := dist_le_of_constWidth (K := disc) ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    Metric.isBounded_closedBall disc_width
  have h12 : dist (pt 1 0) (pt (-1) 0) = 2 := by
    rw [dist_pt, show ((1 : ℝ) - -1) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact encRadius_le_of_pair hD0 hdist h1 h2 h12

/- ### Cauchy's formula as widths and Barbier's inequality at the disc -/

theorem disc_widths : convexPerimeter disc = ∫ θ in (0 : ℝ)..Real.pi, dirWidth disc (Erdos99.unitVec θ) :=
  convexPerimeter_eq_integral_dirWidth ⟨0, Metric.mem_closedBall_self zero_le_one⟩ Metric.isBounded_closedBall

theorem disc_barbier_le : 0 ≤ convexPerimeter disc ∧ convexPerimeter disc ≤ Real.pi * Metric.diam disc :=
  convexPerimeter_le_pi_mul_diam ⟨0, Metric.mem_closedBall_self zero_le_one⟩ Metric.isBounded_closedBall

theorem pair_perimeter_le : convexPerimeter (pair : Set ℝ²) ≤ convexPerimeter disc :=
  convexPerimeter_mono (Finset.coe_nonempty.2 pair_nonempty) Metric.isBounded_closedBall pair_subset_disc

/- ### The hull variant: the pair and a one-point set -/

theorem pair_s0b :
    dist (midpoint ℝ (pt (-1) 0) (pt 1 0)) (hullCentre pair) ≤ hullRho pair ∧
      Metric.infDist (hullCentre pair) (affineSpan ℝ {pt (-1) 0, pt 1 0} : Set ℝ²) ≤ hullRho pair := by
  have h12 : dist (pt (-1) 0) (pt 1 0) = Metric.diam (pair : Set ℝ²) := by
    rw [diam_pair, dist_pt, show ((-1 : ℝ) - 1) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact s0b_hull (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) h12

/-- The one-point set `{0}`. -/
noncomputable def sing : Finset ℝ² := {0}

theorem sing_nonempty : sing.Nonempty := Finset.singleton_nonempty 0

theorem hull_sing : convexHull ℝ (sing : Set ℝ²) = {0} := by
  rw [sing, Finset.coe_singleton, convexHull_singleton]

theorem diam_sing : Metric.diam (sing : Set ℝ²) = 0 := by
  rw [sing, Finset.coe_singleton, Metric.diam_singleton]

theorem supportFn_zero (u : ℝ²) : supportFn ({0} : Set ℝ²) u = 0 := by
  unfold supportFn
  rw [Set.image_singleton, csSup_singleton, inner_zero_left]

theorem convexPerimeter_zero : convexPerimeter ({0} : Set ℝ²) = 0 := by
  unfold convexPerimeter
  simp only [supportFn_zero]
  exact intervalIntegral.integral_zero

theorem planeArea_zero : planeArea ({0} : Set ℝ²) = 0 := by
  unfold planeArea
  rw [MeasureTheory.measure_singleton, ENNReal.toReal_zero]

theorem encRadius_zero : encRadius ({0} : Set ℝ²) = 0 := by
  apply le_antisymm
  · exact encRadius_le (Set.singleton_nonempty 0)
      (Set.singleton_subset_iff.2 (Metric.mem_closedBall_self le_rfl))
  · have h := half_dist_le_encRadius (K := ({0} : Set ℝ²)) (Set.finite_singleton 0).isBounded
      (Set.mem_singleton 0) (Set.mem_singleton 0)
    rwa [dist_self, zero_div] at h

theorem inRadius_zero : inRadius ({0} : Set ℝ²) = 0 := by
  apply le_antisymm
  · have h := inRadius_le_sub (K := ({0} : Set ℝ²)) (D := 0) (Set.singleton_nonempty 0) (by
      intro x hx y hy
      rw [Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hy, dist_self])
    rwa [encRadius_zero, sub_zero] at h
  · exact le_inRadius (Set.finite_singleton 0).isBounded (by rw [Metric.closedBall_zero])

/-- `Bonnesen`'s one-body form at `conv {0} = {0}` (both sides 0). -/
theorem bonnesenAt_hull_sing : BonnesenAt (convexHull ℝ (sing : Set ℝ²)) := by
  unfold BonnesenAt
  rw [hull_sing, encRadius_zero, inRadius_zero, convexPerimeter_zero, planeArea_zero]
  norm_num

theorem l4AreaAt_sing : L4AreaAt sing := by
  unfold L4AreaAt
  rw [diam_sing]
  have h2 : (0 : ℝ) ≤ planeArea (convexHull ℝ (sing : Set ℝ²)) := ENNReal.toReal_nonneg
  norm_num
  exact h2

/-- Every hypothesis of `s0a_hull_of_area` at once, at `{0}` (degenerate: `D = 0`; see the header). -/
theorem s0a_hull_instance :
    hullRadius sing - Metric.diam (sing : Set ℝ²) / 2 ≤ Real.sqrt (2 * Metric.diam (sing : Set ℝ²) / Real.sqrt 3) :=
  s0a_hull_of_area sing_nonempty bonnesenAt_hull_sing l4AreaAt_sing

end Erdos99Lean.LC4Ex
