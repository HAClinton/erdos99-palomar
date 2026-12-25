module

public import Erdos99Lean.PocketDelta
public import Erdos99Lean.OuterPockets
public import Erdos99Lean.L4Hull

@[expose] public section

/-!
# Erdős 99 in Lean, Lean catch-up push LC7: `KCOUNT:K3` (a long edge of `conv T` has walk vertices far from `T`)

Workspace file `data/erdos-99/lean/Erdos99Lean/LC7K3.lean` (Lean push LC7, 2026-12-16).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

The statement and the route are the write-up's (`g3/KCOUNT.md` §K3, Lemma K3 and its proof, steps (i) to (v) and the
run; reviewed by referee sk32, log KCR). The Lean proofs are ours. This file uses, and does not re-prove: LC2's
`IsLexMinimalOptimum.b3a` (`PocketTriangle.lean`, `BAYS:B3(a)`: the pocket lies in three closed half-planes),
`IsLexMinimalOptimum.exists_angles` (`PocketSlice.lean`) and `IsLexMinimalOptimum.b3a_triangle` (`PocketDelta.lean`,
LC3); push 9's `IsLexMinimalOptimum.pocket_spec_T` (`PocketEdges.lean`, `BAYS:B1` for a pocket), push 10's
`IsLexMinimalOptimum.pocketSidesUnit` (`PocketSides.lean`, `BAYS:B3′`) and `polyOrbit` (`PocketCount.lean`; the
first half of the proof of `polygon_walk` follows the proof of `polygon_side_lt` there), push 11's
`IsNormalForm.edgeDarts_subset` (`OuterPockets.lean`, `FAMILIES:FD4`'s link to the outer walk); LC3's `s0b`,
`subset_palBall`, `palCentre`, `palRadius`, `palRho` (`Centre.lean`, `FAMILIES:S0` (b)) and LC4's `s0b_hull`,
`hull_facts`, `hullCentre`, `hullRadius`, `hullRho` (`S0a.lean`); the Factory chain
(`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`, Apache-2.0, vendored unchanged in
`data/erdos-99/lean/vendor/factory/`): the definitions `Erdos99.det2`, `Erdos99.toC`, `Erdos99.IsCSide`,
`Erdos99.cSides`, `Erdos99.cVerts`, `Erdos99.cUnitEdges`, the successor `Erdos99.PolyCycle.nxt` with its lemmas
`nxt_side`, `iterate_nxt_mem`, `nxt_injOn`, `iterate_nxt_cancel`, `exists_return`, `orbit_covers`,
`side_succ_unique`, and `Erdos99.im_wc_toC`, `Erdos99.three_le_card_of_interior`, `Erdos99.dist_sq_coord`,
`Erdos99.cUnitEdges_isPlaneGraph`, `E99.Skeleton.mem_extremePoints_of_dist_eq_diam`,
`EstablishedExternalResults.mem_faces_iff`. None is one of the Factory's trap declarations (T53).

## Rows proposed (the registry holds the reviewed verdict)

* `KCOUNT:K3` (the registry: a long edge of conv T has two runs of more than ℓ/4 − 1 walk vertices at distance at
  least 3ℓ²/(64D) − M − ρ from T): `IsLexMinimalOptimum.k3` with the row's `M = R* − D/2` and `ρ` (LC3's
  `palRadius`, `palRho`; needs LC2's named hypothesis `PalCompletion` only to name them), and
  `IsLexMinimalOptimum.k3_hull` with the hull variant `R_A`, `ρ_A` of LC4 (no named hypothesis at all). Both are
  cases of `IsLexMinimalOptimum.k3_of_disc`: any closed disc `B̄(o, R)` holding `A` and any `ρ` with every diametral
  pair's midpoint within `ρ` of `o`.

## Words

* `D = diam A`, `T = diamPoints A`, `C = core A`. An edge `v → w` of `conv T` is `IsEdgeT A v w` (counterclockwise:
  the core on its closed left), `ℓ = dist v w`; the write-up's `t_i = v`, `t_{i+1} = w`.
* The pocket `Q` of `v → w` is `pocket A v w ⊆ ℂ` (`Pockets.lean`), the interior of a convex polygon `S` whose
  sides other than `v w` are unit pairs of core points.
* `IsPocketWalk A v w S c m`: `c 0 = w, c 1, …, c (m − 1) = v` are the `m = |S|` corners of the pocket's polygon
  `S`, pairwise distinct, in the order of the polygon's boundary (each `c i → c (i + 1)` a side of `S`); every
  `c i` is a core point in the closure of the pocket; for `i + 1 < m` the step `c i → c (i + 1)` is a unit pair and
  an edge of the outer face `O` of the unit graph `G` on `C`. This is the write-up's walk `W_i`, read from
  `t_{i+1}` back to `t_i`; its interior vertices are the `c j` with `0 < j < m − 1`.
* A **run** is a set of consecutive indices `j₁ < j < j₂`; it has `j₂ − j₁ − 1` vertices.

Exists: the walk: `IsLexMinimalOptimum.pocket_walk` (for every edge of `conv T` longer than 1).
Exists: the partners `w⁻`, `w⁺` at the largest partner angles: `IsLexMinimalOptimum.exists_angles` (LC2).
Exists: a disc and a `ρ` as `k3_of_disc` asks: the hull variant (`hull_facts`, `s0b_hull`), with no hypothesis.

Named hypotheses (`lean/WORKING_RULES.md` rule 14): `PalCompletion` (LC2's, Pál 1920) in `k3_dist` and `k3` only,
where it names the row's `o`, `R*`, `ρ`. None in the hull variant or in any other theorem of this file.

## Theorems, in plain words

Plane algebra (real numbers):
* `k3_inner_arith`: for plane vectors `E`, `P`, `X` with `det(E, P) > 0`, `det(E, X) ≥ 0`, `det(X, P) ≥ 0`
  (`X` in the cone from `E` to `P`) and `⟨E, P⟩ ≥ |E|²/2`: `⟨X, P⟩ ≥ |X||E|/2`.
* `k3_inner_arith_sign`: the same for either orientation (`σ = ±1` multiplying the three determinants).

Steps (i) to (v) of Lemma K3 (any finite set):
* `dist_sq_midpoint_le`: if `|a p| = D`, `|b p| ≤ D` and `x` lies in the cone at `a` from `b` to `p`, then
  `|x − m|² ≤ D²/4 − r(ℓ/2 − r)`, `m` the midpoint of `a p`, `r = |x a|`, `ℓ = |a b|`.
* `k3_dist_of_halfplanes`: if moreover `a, b, p ∈ A`, `D = diam A`, `ℓ/8 ≤ r ≤ 3ℓ/8`, `A ⊆ B̄(o, R)` and
  `|m − o| ≤ ρ`, every diametral point `t` has `|x t| ≥ 3ℓ²/(64D) − (R − D/2) − ρ`.

The pocket (lex-minimal optima):
* `continuous_det2_toC`: `z ↦ det2(u, toC⁻¹ z − p)` is continuous on `ℂ`.
* `IsLexMinimalOptimum.b3a_closure`: `BAYS:B3(a)`'s three half-planes hold the closure of the pocket.
* `IsLexMinimalOptimum.k3_dist_of_disc`: **Lemma K3's distance, any disc.** A point `x` of the closed pocket of
  an edge `v → w` longer than 1, with `|x v|` or `|x w|` in `[ℓ/8, 3ℓ/8]`, is at distance at least
  `3ℓ²/(64D) − (R − D/2) − ρ` from every diametral point.
* `IsLexMinimalOptimum.k3_dist` (given `PalCompletion`), `IsLexMinimalOptimum.k3_dist_hull`: the same with the
  row's `R*`, `ρ`, and with `R_A`, `ρ_A`.

The walk and the runs:
* `exists_run`: a real sequence with steps at most 1 that starts below `lo` and reaches above `hi ≥ lo` has
  consecutive indices `j₁ < j < j₂`, more than `hi − lo − 1` of them, at which it lies in `[lo, hi]`.
* `polygon_walk`: round a convex polygon `S` (every corner extreme, non-empty interior) with a side `a → b`, the
  orbit of `b` under the Factory's successor lists the `|S| ≥ 3` corners once each, ends at `a`, each step is a
  side, and no step before the last is the side `a b`.
* `IsNormalForm.pocket_side_outer` (normal form, `T ⊆ C`, minimum distance at least 1, (St)),
  `IsLexMinimalOptimum.pocket_side_outer`: a side of a long edge's pocket other than the edge is a boundary edge
  of the outer face of `G`.
* `IsNormalForm.pocket_walk` (the same class), `IsLexMinimalOptimum.pocket_walk`: **the pocket's walk exists**
  (`IsPocketWalk`), and `ℓ + 1 < m`.
* `IsPocketWalk.exists_index`: every corner of the walk's polygon is some `c i` with `i < m`.
* `IsLexMinimalOptimum.pocket_corner_not_diam`: **an interior vertex of the walk is not diametral** (the last
  paragraph of Lemma K3's proof).
* `IsLexMinimalOptimum.k3_of_disc`: **`KCOUNT:K3`, any disc.** For an edge `v → w` of `conv T` with `ℓ > 8`
  the walk has a run of more than `ℓ/4 − 1` interior vertices with `|c j − v| ∈ [ℓ/8, 3ℓ/8]` and a run of more
  than `ℓ/4 − 1` interior vertices with `|c j − w| ∈ [ℓ/8, 3ℓ/8]`; the two runs are disjoint, no vertex of either
  is diametral, and every vertex of either is at distance at least `3ℓ²/(64D) − (R − D/2) − ρ` from every
  diametral point.
* `IsLexMinimalOptimum.k3` (given `PalCompletion`), `IsLexMinimalOptimum.k3_hull`: **`KCOUNT:K3`** with the row's
  `M = R* − D/2`, `ρ`, and with the hull variant.

Dialect: the site checker's (`context/checker-rules.md`); the Lean catch-up is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### Plane algebra -/

/-- For plane vectors `E = (e1, e2)`, `P = (p1, p2)`, `X = (x1, x2)` with `X` in the cone from `E` to `P`
(`det(E, P) > 0`, `det(E, X) ≥ 0`, `det(X, P) ≥ 0`) and `⟨E, P⟩ ≥ |E|²/2`: `⟨X, P⟩ ≥ |X||E|/2`. -/
theorem k3_inner_arith {e1 e2 p1 p2 x1 x2 ℓ r : ℝ} (hℓ : 0 < ℓ) (hℓ2 : ℓ ^ 2 = e1 ^ 2 + e2 ^ 2)
    (hr : 0 ≤ r) (hr2 : r ^ 2 = x1 ^ 2 + x2 ^ 2) (hδ : 0 < e1 * p2 - e2 * p1)
    (hβ : 0 ≤ e1 * x2 - e2 * x1) (hα : 0 ≤ x1 * p2 - x2 * p1) (hg : ℓ ^ 2 / 2 ≤ e1 * p1 + e2 * p2) :
    r * ℓ / 2 ≤ x1 * p1 + x2 * p2 := by
  have hp2 : 0 ≤ p1 ^ 2 + p2 ^ 2 := by positivity
  have hℓsq : 0 < ℓ ^ 2 := pow_pos hℓ 2
  have hg0 : 0 < e1 * p1 + e2 * p2 := by linarith
  have h1 : (e1 * p2 - e2 * p1) * (x1 * p1 + x2 * p2) =
      (x1 * p2 - x2 * p1) * (e1 * p1 + e2 * p2) + (e1 * x2 - e2 * x1) * (p1 ^ 2 + p2 ^ 2) := by ring
  have hs0 : 0 ≤ x1 * p1 + x2 * p2 := by
    have h0 : (e1 * p2 - e2 * p1) * 0 ≤ (e1 * p2 - e2 * p1) * (x1 * p1 + x2 * p2) := by
      rw [h1, mul_zero]
      exact add_nonneg (mul_nonneg hα hg0.le) (mul_nonneg hβ hp2)
    exact le_of_mul_le_mul_left h0 hδ
  have h2 : (x1 * p1 + x2 * p2) ^ 2 * ℓ ^ 2 - r ^ 2 * (e1 * p1 + e2 * p2) ^ 2 =
      2 * ((x1 * p2 - x2 * p1) * (e1 * x2 - e2 * x1) * (e1 * p1 + e2 * p2)) +
        (e1 * x2 - e2 * x1) ^ 2 * (p1 ^ 2 + p2 ^ 2) := by
    rw [hℓ2, hr2]
    ring
  have h2a : 0 ≤ (x1 * p2 - x2 * p1) * (e1 * x2 - e2 * x1) * (e1 * p1 + e2 * p2) :=
    mul_nonneg (mul_nonneg hα hβ) hg0.le
  have h2b : 0 ≤ (e1 * x2 - e2 * x1) ^ 2 * (p1 ^ 2 + p2 ^ 2) := mul_nonneg (sq_nonneg _) hp2
  have h3 : r * (e1 * p1 + e2 * p2) ≤ (x1 * p1 + x2 * p2) * ℓ := by
    by_contra hcon
    rw [not_le] at hcon
    have h5 : 0 ≤ (x1 * p1 + x2 * p2) * ℓ := mul_nonneg hs0 hℓ.le
    have h6 : 0 < (r * (e1 * p1 + e2 * p2) - (x1 * p1 + x2 * p2) * ℓ) *
        (r * (e1 * p1 + e2 * p2) + (x1 * p1 + x2 * p2) * ℓ) := mul_pos (by linarith) (by linarith)
    nlinarith [h6, h2, h2a, h2b]
  have h7 : r * ℓ / 2 * ℓ ≤ (x1 * p1 + x2 * p2) * ℓ := by
    have h8 := mul_le_mul_of_nonneg_left hg hr
    nlinarith [h8, h3]
  exact le_of_mul_le_mul_right h7 hℓ

/-- `k3_inner_arith` for either orientation: `σ = ±1` multiplies the three determinants. -/
theorem k3_inner_arith_sign {e1 e2 p1 p2 x1 x2 ℓ r σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hℓ : 0 < ℓ)
    (hℓ2 : ℓ ^ 2 = e1 ^ 2 + e2 ^ 2) (hr : 0 ≤ r) (hr2 : r ^ 2 = x1 ^ 2 + x2 ^ 2)
    (hδ : 0 < σ * (e1 * p2 - e2 * p1)) (hβ : 0 ≤ σ * (e1 * x2 - e2 * x1))
    (hα : 0 ≤ σ * (x1 * p2 - x2 * p1)) (hg : ℓ ^ 2 / 2 ≤ e1 * p1 + e2 * p2) :
    r * ℓ / 2 ≤ x1 * p1 + x2 * p2 := by
  rcases hσ with rfl | rfl
  · exact k3_inner_arith hℓ hℓ2 hr hr2 (by linarith) (by linarith) (by linarith) hg
  · have h := k3_inner_arith (e1 := e1) (e2 := -e2) (p1 := p1) (p2 := -p2) (x1 := x1) (x2 := -x2)
      (ℓ := ℓ) (r := r) hℓ (by rw [hℓ2]; ring) hr (by rw [hr2]; ring) (by linarith) (by linarith)
      (by linarith) (by linarith)
    linarith

/- ### Steps (i) to (v) of Lemma K3 -/

/-- **Lemma K3, steps (i) to (iii).** If `|a p| = D`, `|b p| ≤ D` and `x` lies in the cone at `a` from `b` to `p`
(for either orientation `σ`), then `|x − m|² ≤ D²/4 − r(ℓ/2 − r)`, `m` the midpoint of `a p`. -/
theorem dist_sq_midpoint_le {a b p x : ℝ²} {D σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hab : a ≠ b)
    (hap : dist a p = D) (hbp : dist b p ≤ D) (hdet : 0 < σ * Erdos99.det2 (b - a) (p - a))
    (hx1 : 0 ≤ σ * Erdos99.det2 (b - a) (x - a)) (hx2 : 0 ≤ σ * Erdos99.det2 (x - a) (p - a)) :
    dist x (midpoint ℝ a p) ^ 2 ≤ D ^ 2 / 4 - dist x a * (dist a b / 2 - dist x a) := by
  have hℓ : 0 < dist a b := dist_pos.2 hab
  have hℓ2 := Erdos99.dist_sq_coord a b
  have hr2 := Erdos99.dist_sq_coord x a
  have hD2 := Erdos99.dist_sq_coord a p
  rw [hap] at hD2
  have hbp2 : dist b p ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ dist_nonneg hbp 2
  rw [Erdos99.dist_sq_coord] at hbp2
  rw [det2_eq] at hdet hx1 hx2
  simp only [PiLp.sub_apply] at hdet hx1 hx2
  have key := k3_inner_arith_sign (e1 := b 0 - a 0) (e2 := b 1 - a 1) (p1 := p 0 - a 0) (p2 := p 1 - a 1)
    (x1 := x 0 - a 0) (x2 := x 1 - a 1) (ℓ := dist a b) (r := dist x a) hσ hℓ (by rw [hℓ2]; ring)
    dist_nonneg hr2 hdet hx1 hx2 (by nlinarith [hbp2, hD2, hℓ2])
  rw [Erdos99.dist_sq_coord, midpoint_apply, midpoint_apply]
  nlinarith [key, hr2, hD2]

/-- **Lemma K3, steps (i) to (v), for any disc.** `a, b, p ∈ A` with `|a p| = D = diam A`; `x` in the cone at `a`
from `b` to `p` with `ℓ/8 ≤ |x a| ≤ 3ℓ/8`, `ℓ = |a b|`; `A ⊆ B̄(o, R)`; the midpoint of `a p` within `ρ` of `o`.
Then every diametral point `t` has `|x t| ≥ 3ℓ²/(64D) − (R − D/2) − ρ`. -/
theorem k3_dist_of_halfplanes {A : Finset ℝ²} {a b p x o : ℝ²} {R ρ σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (haA : a ∈ A) (hbA : b ∈ A) (hpA : p ∈ A) (hab : a ≠ b)
    (hap : dist a p = Metric.diam (A : Set ℝ²)) (hdet : 0 < σ * Erdos99.det2 (b - a) (p - a))
    (hx1 : 0 ≤ σ * Erdos99.det2 (b - a) (x - a)) (hx2 : 0 ≤ σ * Erdos99.det2 (x - a) (p - a))
    (hr1 : dist a b / 8 ≤ dist x a) (hr2 : dist x a ≤ 3 * dist a b / 8)
    (hAo : (A : Set ℝ²) ⊆ Metric.closedBall o R) (hρ : dist (midpoint ℝ a p) o ≤ ρ)
    {t : ℝ²} (ht : t ∈ diamPoints A) :
    3 * dist a b ^ 2 / (64 * Metric.diam (A : Set ℝ²)) - (R - Metric.diam (A : Set ℝ²) / 2) - ρ ≤
      dist x t := by
  obtain ⟨D, hD⟩ : ∃ D, D = Metric.diam (A : Set ℝ²) := ⟨_, rfl⟩
  rw [← hD] at hap ⊢
  have hℓ : 0 < dist a b := dist_pos.2 hab
  have hℓD : dist a b ≤ D := by
    rw [hD]
    exact dist_le_diam A a b haA hbA
  have hD0 : 0 < D := lt_of_lt_of_le hℓ hℓD
  have hbp : dist b p ≤ D := by
    rw [hD]
    exact dist_le_diam A b p hbA hpA
  have h1 := dist_sq_midpoint_le hσ hab hap hbp hdet hx1 hx2
  have h2 : 3 * dist a b ^ 2 / 64 ≤ dist x a * (dist a b / 2 - dist x a) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hr1) (sub_nonneg.2 hr2)]
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 3 * dist a b ^ 2 / (64 * D) := ⟨_, rfl⟩
  have hτD : τ * D = 3 * dist a b ^ 2 / 64 := by
    rw [hτ, ← div_div, div_mul_cancel₀ _ hD0.ne']
  have hτle : τ ≤ D / 2 := by
    have h4 : τ * D ≤ D / 2 * D := by
      rw [hτD]
      nlinarith [mul_nonneg (sub_nonneg.2 hℓD) hℓ.le, mul_nonneg (sub_nonneg.2 hℓD) hD0.le]
    exact le_of_mul_le_mul_right h4 hD0
  rw [← hτ]
  have h3 : dist x (midpoint ℝ a p) ≤ D / 2 - τ := by
    by_contra hcon
    rw [not_le] at hcon
    have h5 : 0 < (dist x (midpoint ℝ a p) - (D / 2 - τ)) * (dist x (midpoint ℝ a p) + (D / 2 - τ)) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [h1, h2, hτD, sq_nonneg τ, h5]
  obtain ⟨-, q, hqA, htq⟩ := (mem_diamPoints A t).1 ht
  rw [← hD] at htq
  have hq := Metric.mem_closedBall.1 (hAo (Finset.mem_coe.2 hqA))
  have h7 := dist_triangle t o q
  rw [dist_comm o q, htq] at h7
  have h8 := dist_triangle x (midpoint ℝ a p) o
  have h9 := dist_triangle t x o
  rw [dist_comm t x] at h9
  linarith

/- ### The closed pocket -/

/-- `z ↦ det2(u, toC⁻¹ z − p)` is continuous. -/
theorem continuous_det2_toC (u p : ℝ²) :
    Continuous (fun z : ℂ => Erdos99.det2 u (Erdos99.toC.symm z - p)) := by
  have h : (fun z : ℂ => Erdos99.det2 u (Erdos99.toC.symm z - p)) =
      fun z : ℂ => inner ℝ (Erdos99.toC.symm z - p) (rot90 u) := by
    funext z
    rw [inner_rot90_eq_det2]
  rw [h]
  exact (Erdos99.toC.symm.continuous.sub continuous_const).inner continuous_const

/-- **`BAYS:B3(a)` on the closed pocket:** the three closed half-planes of `IsLexMinimalOptimum.b3a` hold the
closure of the pocket. -/
theorem IsLexMinimalOptimum.b3a_closure {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) {v w : ℝ²}
    (hs : IsEdgeT A v w) (hlong : 1 < dist v w) {θm θp : ℝ} (hθm : IsLargestPartnerAngle A v w θm)
    (hθp : IsLargestPartnerAngle A w v θp) {wm wp : ℝ²} (hwm : wm ∈ A)
    (hvwm : dist v wm = Metric.diam (A : Set ℝ²)) (hθwm : ∠ w v wm = θm) (hwp : wp ∈ A)
    (hwwp : dist w wp = Metric.diam (A : Set ℝ²)) (hθwp : ∠ v w wp = θp) :
    ∀ z ∈ closure (pocket A v w),
      0 ≤ Erdos99.det2 (w - v) (Erdos99.toC.symm z - v) ∧
      Erdos99.det2 (wm - v) (Erdos99.toC.symm z - v) ≤ 0 ∧
      0 ≤ Erdos99.det2 (wp - w) (Erdos99.toC.symm z - w) := by
  obtain ⟨-, -, -, -, -, hQ⟩ := h.b3a hs hlong hθm hθp hwm hvwm hθwm hwp hwwp hθwp
  intro z hz
  have c1 : IsClosed {z : ℂ | (0 : ℝ) ≤ Erdos99.det2 (w - v) (Erdos99.toC.symm z - v)} :=
    isClosed_le continuous_const (continuous_det2_toC (w - v) v)
  have c2 : IsClosed {z : ℂ | Erdos99.det2 (wm - v) (Erdos99.toC.symm z - v) ≤ (0 : ℝ)} :=
    isClosed_le (continuous_det2_toC (wm - v) v) continuous_const
  have c3 : IsClosed {z : ℂ | (0 : ℝ) ≤ Erdos99.det2 (wp - w) (Erdos99.toC.symm z - w)} :=
    isClosed_le continuous_const (continuous_det2_toC (wp - w) w)
  have hsub : pocket A v w ⊆
      {z : ℂ | (0 : ℝ) ≤ Erdos99.det2 (w - v) (Erdos99.toC.symm z - v)} ∩
        ({z : ℂ | Erdos99.det2 (wm - v) (Erdos99.toC.symm z - v) ≤ (0 : ℝ)} ∩
          {z : ℂ | (0 : ℝ) ≤ Erdos99.det2 (wp - w) (Erdos99.toC.symm z - w)}) :=
    fun y hy => ⟨(hQ y hy).1, (hQ y hy).2.1, (hQ y hy).2.2⟩
  obtain ⟨h1, h2, h3⟩ := closure_minimal hsub (c1.inter (c2.inter c3)) hz
  exact ⟨h1, h2, h3⟩

/-- **Lemma K3's distance, for any disc.** `A` lex-minimal, `v → w` an edge of `conv T` longer than 1,
`A ⊆ B̄(o, R)`, every diametral pair's midpoint within `ρ` of `o`. A point `x` of the closed pocket with `|x v|` or
`|x w|` in `[ℓ/8, 3ℓ/8]` is at distance at least `3ℓ²/(64D) − (R − D/2) − ρ` from every diametral point. -/
theorem IsLexMinimalOptimum.k3_dist_of_disc {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
    {v w : ℝ²} (hs : IsEdgeT A v w) (hlong : 1 < dist v w) {o : ℝ²} {R ρ : ℝ}
    (hAo : (A : Set ℝ²) ⊆ Metric.closedBall o R)
    (hρ : ∀ t ∈ A, ∀ u ∈ A, dist t u = Metric.diam (A : Set ℝ²) → dist (midpoint ℝ t u) o ≤ ρ)
    {x : ℝ²} (hx : Erdos99.toC x ∈ closure (pocket A v w))
    (hr : (dist v w / 8 ≤ dist x v ∧ dist x v ≤ 3 * dist v w / 8) ∨
      (dist v w / 8 ≤ dist x w ∧ dist x w ≤ 3 * dist v w / 8))
    {t : ℝ²} (ht : t ∈ diamPoints A) :
    3 * dist v w ^ 2 / (64 * Metric.diam (A : Set ℝ²)) - (R - Metric.diam (A : Set ℝ²) / 2) - ρ ≤
      dist x t := by
  obtain ⟨⟨θm, hθm⟩, -, ⟨θp, hθp⟩, -⟩ := h.exists_angles hs
  obtain ⟨wm, hwm, hvwm, hθwm⟩ := hθm.1
  obtain ⟨wp, hwp, hwwp, hθwp⟩ := hθp.1
  obtain ⟨-, -, -, hHm, hHp, -⟩ := h.b3a hs hlong hθm hθp hwm hvwm hθwm hwp hwwp hθwp
  have hcl := h.b3a_closure hs hlong hθm hθp hwm hvwm hθwm hwp hwwp hθwp _ hx
  rw [LinearIsometryEquiv.symm_apply_apply] at hcl
  obtain ⟨hc1, hc2, hc3⟩ := hcl
  have hvA : v ∈ A := diamPoints_subset A hs.1
  have hwA : w ∈ A := diamPoints_subset A hs.2.1
  have hvw : v ≠ w := hs.2.2.1
  rcases hr with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
  · refine k3_dist_of_halfplanes (σ := 1) (Or.inl rfl) hvA hwA hwm hvw hvwm ?_ ?_ ?_ hr1 hr2 hAo
      (hρ v hvA wm hwm hvwm) ht
    · simp only [det2_eq, PiLp.sub_apply] at hHm ⊢
      linarith
    · simp only [det2_eq, PiLp.sub_apply] at hc1 ⊢
      linarith
    · simp only [det2_eq, PiLp.sub_apply] at hc2 ⊢
      linarith
  · have key := k3_dist_of_halfplanes (σ := -1) (x := x) (Or.inr rfl) hwA hvA hwp (Ne.symm hvw) hwwp
      (by
        simp only [det2_eq, PiLp.sub_apply] at hHp ⊢
        linarith)
      (by
        simp only [det2_eq, PiLp.sub_apply] at hc1 ⊢
        linarith)
      (by
        simp only [det2_eq, PiLp.sub_apply] at hc3 ⊢
        linarith)
      (by rw [dist_comm w v]; exact hr1) (by rw [dist_comm w v]; exact hr2) hAo
      (hρ w hwA wp hwp hwwp) ht
    rw [dist_comm w v] at key
    exact key

/-- **Lemma K3's distance with the row's `M = R* − D/2` and `ρ`** (`FAMILIES:S0`'s objects, LC3; `PalCompletion`
names them). -/
theorem IsLexMinimalOptimum.k3_dist (hPal : PalCompletion) {n : ℕ} {A : Finset ℝ²}
    (h : IsLexMinimalOptimum n A) {v w : ℝ²} (hs : IsEdgeT A v w) (hlong : 1 < dist v w)
    {x : ℝ²} (hx : Erdos99.toC x ∈ closure (pocket A v w))
    (hr : (dist v w / 8 ≤ dist x v ∧ dist x v ≤ 3 * dist v w / 8) ∨
      (dist v w / 8 ≤ dist x w ∧ dist x w ≤ 3 * dist v w / 8))
    {t : ℝ²} (ht : t ∈ diamPoints A) :
    3 * dist v w ^ 2 / (64 * Metric.diam (A : Set ℝ²)) -
        (palRadius hPal A - Metric.diam (A : Set ℝ²) / 2) - palRho hPal A ≤ dist x t := by
  have hne : A.Nonempty := ⟨v, diamPoints_subset A hs.1⟩
  obtain ⟨hAK, hKB⟩ := subset_palBall hPal hne
  exact h.k3_dist_of_disc hs hlong (hAK.trans hKB)
    (fun t ht u hu htu => (Erdos99Lean.s0b hPal ht hu htu).1) hx hr ht

/-- **Lemma K3's distance in the hull variant** (`R_A`, `ρ_A` of LC4): no named hypothesis. -/
theorem IsLexMinimalOptimum.k3_dist_hull {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) {v w : ℝ²}
    (hs : IsEdgeT A v w) (hlong : 1 < dist v w) {x : ℝ²} (hx : Erdos99.toC x ∈ closure (pocket A v w))
    (hr : (dist v w / 8 ≤ dist x v ∧ dist x v ≤ 3 * dist v w / 8) ∨
      (dist v w / 8 ≤ dist x w ∧ dist x w ≤ 3 * dist v w / 8))
    {t : ℝ²} (ht : t ∈ diamPoints A) :
    3 * dist v w ^ 2 / (64 * Metric.diam (A : Set ℝ²)) -
        (hullRadius A - Metric.diam (A : Set ℝ²) / 2) - hullRho A ≤ dist x t := by
  have hne : A.Nonempty := ⟨v, diamPoints_subset A hs.1⟩
  obtain ⟨-, -, -, -, hsub, hball⟩ := hull_facts hne
  exact h.k3_dist_of_disc hs hlong (hsub.trans hball)
    (fun t ht u hu htu => (s0b_hull ht hu htu).1) hx hr ht

/- ### The run -/

/-- **The run.** A real sequence with steps at most 1 on `[0, M]` that starts below `lo` and ends above `hi ≥ lo`
has indices `j₁ < j₂ ≤ M` with `j₂ − j₁ > hi − lo` and `lo ≤ f j ≤ hi` for every `j₁ < j < j₂`. -/
theorem exists_run (f : ℕ → ℝ) (M : ℕ) {lo hi : ℝ} (hstep : ∀ i, i < M → |f (i + 1) - f i| ≤ 1)
    (h0 : f 0 < lo) (hM : hi < f M) (hlh : lo ≤ hi) :
    ∃ j₁ j₂ : ℕ, j₁ < j₂ ∧ j₂ ≤ M ∧ hi - lo < (j₂ : ℝ) - j₁ ∧
      ∀ j, j₁ < j → j < j₂ → lo ≤ f j ∧ f j ≤ hi := by
  have hex2 : ∃ j, hi < f j := ⟨M, hM⟩
  obtain ⟨j₂, hj₂spec, hj₂min⟩ : ∃ j₂, hi < f j₂ ∧ ∀ j, j < j₂ → f j ≤ hi :=
    ⟨Nat.find hex2, Nat.find_spec hex2, fun j hj => not_lt.1 (Nat.find_min hex2 hj)⟩
  have hj₂M : j₂ ≤ M := by
    by_contra hc
    rw [not_le] at hc
    linarith [hj₂min M hc]
  have hj₂pos : 0 < j₂ := by
    rcases Nat.eq_zero_or_pos j₂ with h | h
    · rw [h] at hj₂spec
      linarith
    · exact h
  obtain ⟨j₁, hj₁le, hj₁spec, hj₁max⟩ : ∃ j₁, j₁ ≤ j₂ - 1 ∧ f j₁ < lo ∧
      ∀ j, j₁ < j → j ≤ j₂ - 1 → ¬ f j < lo :=
    ⟨Nat.findGreatest (fun j => f j < lo) (j₂ - 1), Nat.findGreatest_le _,
      Nat.findGreatest_spec (P := fun j => f j < lo) (Nat.zero_le _) h0,
      fun j hj hjle => Nat.findGreatest_is_greatest hj hjle⟩
  have hlip : ∀ k : ℕ, j₁ + k ≤ j₂ → f (j₁ + k) - f j₁ ≤ (k : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep (j₁ + k) (by omega)
      have h3 := (abs_le.1 h2).2
      have e : j₁ + (k + 1) = j₁ + k + 1 := by omega
      rw [e]
      push_cast
      linarith
  have h4 := hlip (j₂ - j₁) (by omega)
  have e : j₁ + (j₂ - j₁) = j₂ := by omega
  rw [e] at h4
  have e2 : ((j₂ - j₁ : ℕ) : ℝ) = (j₂ : ℝ) - j₁ := Nat.cast_sub (by omega)
  rw [e2] at h4
  refine ⟨j₁, j₂, by omega, hj₂M, by linarith, fun j hj1 hj2 => ?_⟩
  exact ⟨not_lt.1 (hj₁max j hj1 (by omega)), hj₂min j hj2⟩

/- ### The walk round a convex polygon -/

/-- **The walk round a convex polygon from the far end of a side.** `S` a convex polygon (every corner extreme,
non-empty interior), `a → b` a side. The orbit of `b` under the Factory's successor lists the `|S| ≥ 3` corners once
each and ends at `a`; each step is a side; no step before the last is the side `a b`. -/
theorem polygon_walk {S : Finset ℂ}
    (hext : ∀ s ∈ S, s ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set ℂ)))
    (hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty) {a b : ℂ} (hab : Erdos99.IsCSide S a b) :
    3 ≤ S.card ∧ polyOrbit S b (S.card - 1) = a ∧ (∀ i, polyOrbit S b i ∈ S) ∧
    (∀ i j, i < j → j < S.card → polyOrbit S b i ≠ polyOrbit S b j) ∧
    (∀ i, Erdos99.IsCSide S (polyOrbit S b i) (polyOrbit S b (i + 1))) ∧
    (∀ i, i + 1 < S.card → s(polyOrbit S b i, polyOrbit S b (i + 1)) ≠ s(a, b)) := by
  obtain ⟨c, hc⟩ := hint
  have hint' : (interior (convexHull ℝ (S : Set ℂ))).Nonempty := ⟨c, hc⟩
  have ha : a ∈ S := hab.1
  have hb : b ∈ S := hab.2.1
  have hfS : ∀ i, polyOrbit S b i ∈ S := fun i => Erdos99.PolyCycle.iterate_nxt_mem hext hint' hb i
  have hex : ∃ m, 0 < m ∧ polyOrbit S b m = b := Erdos99.PolyCycle.exists_return hext hint' hb
  obtain ⟨hm0, hmb⟩ := Nat.find_spec hex
  have hmin : ∀ k, 0 < k → k < Nat.find hex → polyOrbit S b k ≠ b :=
    fun k hk hkm hfk => Nat.find_min hex hkm ⟨hk, hfk⟩
  set m := Nat.find hex with hmdef
  have hdist : ∀ i j, i < j → j < m → polyOrbit S b i ≠ polyOrbit S b j := by
    intro i j hij hjm he
    have e : polyOrbit S b j = (Erdos99.PolyCycle.nxt S)^[i] (polyOrbit S b (j - i)) := by
      rw [← polyOrbit_add, Nat.add_sub_of_le hij.le]
    rw [e] at he
    have h := Erdos99.PolyCycle.iterate_nxt_cancel hext hint' hb (hfS (j - i)) i he
    exact hmin (j - i) (by omega) (by omega) h.symm
  have hnxt : Erdos99.PolyCycle.nxt S a = b :=
    Erdos99.PolyCycle.side_succ_unique hext hc (Erdos99.PolyCycle.nxt_side hext hint' ha) hab
  have hlast : polyOrbit S b (m - 1) = a := by
    apply Erdos99.PolyCycle.nxt_injOn hext hint' (hfS _) ha
    have e1 : m - 1 + 1 = m := by omega
    rw [hnxt, ← polyOrbit_succ, e1]
    exact hmb
  have hcardS : S.card ≤ m := by
    have hsub : S ⊆ (Finset.range m).image (polyOrbit S b) := by
      intro x hx
      obtain ⟨i, hi, hix⟩ := Erdos99.PolyCycle.orbit_covers hext hint' hb hm0 hmb hx
      exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, hix⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range m).le)
  have hcardm : m ≤ S.card := by
    have hinj : Set.InjOn (polyOrbit S b) (Finset.range m : Set ℕ) := by
      intro i hi j hj hij
      rw [Finset.coe_range, Set.mem_Iio] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hdist i j h hj hij
      · exact hdist j i h hi hij.symm
    have hci := Finset.card_image_of_injOn hinj
    rw [Finset.card_range] at hci
    rw [← hci]
    refine Finset.card_le_card (fun x hx => ?_)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hfS i
  have hcard : S.card = m := le_antisymm hcardS hcardm
  have hm3 : 3 ≤ m := (Erdos99.three_le_card_of_interior hint').trans hcardS
  rw [hcard]
  refine ⟨hm3, hlast, hfS, hdist, fun i => ?_, fun i hi he => ?_⟩
  · rw [polyOrbit_succ]
    exact Erdos99.PolyCycle.nxt_side hext hint' (hfS i)
  · rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hdist 0 (i + 1) (by omega) hi ((polyOrbit_zero S b).trans h2.symm)
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact hdist 1 (m - 1) (by omega) (by omega) (h2.trans hlast.symm)
      · exact hdist 0 i hi0 (by omega) ((polyOrbit_zero S b).trans h1.symm)

/- ### The pocket's walk -/

/-- **The pocket's boundary walk** `W`, read from `w` round to `v`: `c 0 = w, …, c (m − 1) = v` are the `m` corners
of the pocket's polygon `S`, pairwise distinct, in boundary order; each is a core point of the closed pocket; each step
before the last is a unit pair and an edge of the outer face of the unit graph on the core. -/
def IsPocketWalk (A : Finset ℝ²) (v w : ℝ²) (S : Finset ℂ) (c : ℕ → ℝ²) (m : ℕ) : Prop :=
  pocket A v w = interior (convexHull ℝ (S : Set ℂ)) ∧
  EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w) = Erdos99.cSides S ∧
  S.card = m ∧ 3 ≤ m ∧ c 0 = w ∧ c (m - 1) = v ∧
  (∀ i j, i < j → j < m → c i ≠ c j) ∧
  (∀ i, Erdos99.toC (c i) ∈ S) ∧
  (∀ i, c i ∈ core A) ∧
  (∀ i, Erdos99.toC (c i) ∈ closure (pocket A v w)) ∧
  (∀ i, Erdos99.IsCSide S (Erdos99.toC (c i)) (Erdos99.toC (c (i + 1)))) ∧
  (∀ i, i + 1 < m → dist (c i) (c (i + 1)) = 1) ∧
  (∀ i, i + 1 < m → s(Erdos99.toC (c i), Erdos99.toC (c (i + 1))) ∈
    EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) (outerFace (core A)))

/-- A side of a long edge's pocket other than the edge itself is a boundary edge of the outer face of the unit graph
on the core (`FAMILIES:FD4`'s link, from push 11's `IsNormalForm.edgeDarts_subset`). -/
theorem IsNormalForm.pocket_side_outer {A : Finset ℝ²} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hSt : ∀ p ∈ core A, ∀ q ∈ core A,
      Relation.ReflTransGen (fun x y : ℝ² => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) p q)
    {v w : ℝ²} (hs : IsEdgeT A v w) (hlong : 1 < dist v w) {x y : ℂ}
    (hb : s(x, y) ∈ EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w))
    (hne : s(x, y) ≠ s(Erdos99.toC v, Erdos99.toC w)) :
    s(x, y) ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) (outerFace (core A)) := by
  have hsC : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep (core_subset A)
  have hPC := Erdos99.cUnitEdges_isPlaneGraph hsC
  have hP := hA.primeEdges_isPlaneGraph hsep
  have hcc := (hA.isCcwHullSide_core_iff_edgeT hTC v w).2 hs
  have hPf : pocket A v w ∈ EstablishedExternalResults.faces (Erdos99.cVerts (core A)) (primeEdges A) :=
    hA.pocket_mem_primeFaces hsep hcc
  have hE' : s(x, y) ∈ primeEdges A := bdryEdges_subset (primeEdges A) (pocket A v w) hb
  have h1 : ¬ dist v w = 1 := ne_of_gt hlong
  have hsub := hA.edgeDarts_subset hTC hsep hSt hs
  unfold edgeDarts at hsub
  rw [if_neg h1] at hsub
  have hO : outerFace (core A) ∈
      EstablishedExternalResults.faces (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) :=
    (outerFace_spec (core A) hsC).1
  have key : ∀ a b : ℂ, s(a, b) ∈ primeEdges A → s(a, b) ≠ s(Erdos99.toC v, Erdos99.toC w) →
      leftFace (Erdos99.cVerts (core A)) (primeEdges A) a b = pocket A v w →
      s(a, b) ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) (outerFace (core A)) := by
    intro a b hE hn hL
    have hd : (a, b) ∈ pocketDarts A v w := by
      unfold pocketDarts
      refine Finset.mem_erase.2 ⟨fun e => hn ?_, Finset.mem_filter.2 ⟨(mem_darts hP).2 hE, hL⟩⟩
      rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2]
    obtain ⟨hdD, hdL⟩ := Finset.mem_filter.1 (hsub hd)
    have hdE : s(a, b) ∈ Erdos99.cUnitEdges (core A) := (mem_darts hPC).1 hdD
    exact (mem_bdryEdges_iff hPC hdE hO).2 (Or.inl hdL)
  rcases (mem_bdryEdges_iff hP hE' hPf).1 hb with hL | hL
  · exact key x y hE' hne hL
  · have h2 := key y x (swap_mem_edges hE') (by rw [Sym2.eq_swap]; exact hne) hL
    rwa [Sym2.eq_swap] at h2

/-- The same for every lex-minimal optimum. -/
theorem IsLexMinimalOptimum.pocket_side_outer {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
    {v w : ℝ²} (hs : IsEdgeT A v w) (hlong : 1 < dist v w) {x y : ℂ}
    (hb : s(x, y) ∈ EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w))
    (hne : s(x, y) ≠ s(Erdos99.toC v, Erdos99.toC w)) :
    s(x, y) ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) (outerFace (core A)) :=
  h.isNormalForm.pocket_side_outer (diamPoints_subset_core n A h) h.1.1.2.1.1
    (fun p hp q hq => core_unit_chain h p q hp hq) hs hlong hb hne

/-- **The pocket's walk exists** (normal form, `T ⊆ C`, minimum distance at least 1, (St)). For an edge `v → w` of
`conv T` longer than 1 there are a polygon `S`, corners `c 0 = w, …, c (m − 1) = v` and `m` with
`IsPocketWalk A v w S c m`; and `ℓ + 1 < m` (`FAMILIES:FD4`'s count). -/
theorem IsNormalForm.pocket_walk {A : Finset ℝ²} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hSt : ∀ p ∈ core A, ∀ q ∈ core A,
      Relation.ReflTransGen (fun x y : ℝ² => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) p q)
    {v w : ℝ²} (hs : IsEdgeT A v w) (hlong : 1 < dist v w) :
    ∃ (S : Finset ℂ) (c : ℕ → ℝ²) (m : ℕ), IsPocketWalk A v w S c m ∧ dist v w + 1 < (m : ℝ) := by
  obtain ⟨hPf, -, -, -, -, -, S, hSC, hext, hFS, hbd, hside, -⟩ := hA.pocket_spec_T hTC hsep hs hlong
  have hPSU := hA.pocketSidesUnit hTC hsep hSt hs hlong
  rw [pocketSidesUnit_iff hbd] at hPSU
  have hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty := by
    obtain ⟨x, hx, hxP⟩ := EstablishedExternalResults.mem_faces_iff.1 hPf
    refine ⟨x, ?_⟩
    rw [← hFS, hxP]
    exact mem_connectedComponentIn hx
  have hsC := (hA.isCcwHullSide_core_iff_edgeT hTC v w).2 hs
  have hleft : ∀ x ∈ core A, 0 ≤ Erdos99.det2 (w - v) (x - v) := hsC.2.2.2
  obtain ⟨hvS, hwS⟩ := mem_of_mem_cSides hside
  have hvw : v ≠ w := hs.2.2.1
  have hab : Erdos99.IsCSide S (Erdos99.toC v) (Erdos99.toC w) := by
    refine ⟨hvS, hwS, fun e => hvw (Erdos99.toC.injective e), fun z hz => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (hSC hz)
    rw [Erdos99.im_wc_toC]
    exact div_nonneg (hleft y hy) (Complex.normSq_nonneg _)
  obtain ⟨hm3, hlast, hfS, hdist, hsides, hne⟩ := polygon_walk hext hint hab
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ², ∀ i, c i = Erdos99.toC.symm (polyOrbit S (Erdos99.toC w) i) :=
    ⟨_, fun _ => rfl⟩
  have hcz : ∀ i, Erdos99.toC (c i) = polyOrbit S (Erdos99.toC w) i := fun i => by
    rw [hc, LinearIsometryEquiv.apply_symm_apply]
  have hmemS : ∀ x y : ℂ, Erdos99.IsCSide S x y → s(x, y) ∈ Erdos99.cSides S := fun x y hxy =>
    Finset.mem_image.2 ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hxy.1, hxy.2.1⟩, hxy⟩, rfl⟩
  have hstepS : ∀ i, i + 1 < S.card →
      s(Erdos99.toC (c i), Erdos99.toC (c (i + 1))) ∈ Erdos99.cSides S ∧
      s(Erdos99.toC (c i), Erdos99.toC (c (i + 1))) ≠ s(Erdos99.toC v, Erdos99.toC w) := by
    intro i hi
    rw [hcz, hcz]
    exact ⟨hmemS _ _ (hsides i), hne i hi⟩
  have hunit : ∀ i, i + 1 < S.card → dist (c i) (c (i + 1)) = 1 := by
    intro i hi
    obtain ⟨hmem, hn⟩ := hstepS i hi
    obtain ⟨p, -, q, -, hpq, heq⟩ := hPSU _ hmem hn
    rw [← Erdos99.toC.dist_map]
    rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, Erdos99.toC.dist_map, hpq]
    · rw [h1, h2, Erdos99.toC.dist_map, dist_comm, hpq]
  have hcl : ∀ i, Erdos99.toC (c i) ∈ closure (pocket A v w) := by
    intro i
    rw [hcz, hFS, (convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hint]
    exact subset_closure (subset_convexHull ℝ _ (Finset.mem_coe.2 (hfS i)))
  have hc0 : c 0 = w := by
    rw [hc, polyOrbit_zero, LinearIsometryEquiv.symm_apply_apply]
  have hcm : c (S.card - 1) = v := by
    rw [hc, hlast, LinearIsometryEquiv.symm_apply_apply]
  have hinjc : ∀ i j, i < j → j < S.card → c i ≠ c j := by
    intro i j hij hj e
    exact hdist i j hij hj (by rw [← hcz, ← hcz, e])
  have hcS : ∀ i, Erdos99.toC (c i) ∈ S := by
    intro i
    rw [hcz]
    exact hfS i
  have hcC : ∀ i, c i ∈ core A := by
    intro i
    obtain ⟨y, hy, hyz⟩ := Finset.mem_image.1 (hSC (hfS i))
    rw [hc, ← hyz, LinearIsometryEquiv.symm_apply_apply]
    exact hy
  have hsidec : ∀ i, Erdos99.IsCSide S (Erdos99.toC (c i)) (Erdos99.toC (c (i + 1))) := by
    intro i
    rw [hcz, hcz]
    exact hsides i
  have houter : ∀ i, i + 1 < S.card → s(Erdos99.toC (c i), Erdos99.toC (c (i + 1))) ∈
      EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) (outerFace (core A)) := by
    intro i hi
    obtain ⟨hmem, hn⟩ := hstepS i hi
    rw [← hbd] at hmem
    exact hA.pocket_side_outer hTC hsep hSt hs hlong hmem hn
  have hW : IsPocketWalk A v w S c S.card := by
    unfold IsPocketWalk
    exact ⟨hFS, hbd, rfl, hm3, hc0, hcm, hinjc, hcS, hcC, hcl, hsidec, hunit, houter⟩
  refine ⟨S, c, S.card, hW, ?_⟩
  -- `FAMILIES:FD4`'s count: `w = c 0`, then the unit path from `c 1` to `c (m − 1) = v`; equality would put
  -- `c 1` on the open segment from `w` to `v`, which holds no core point
  have hm : 3 ≤ S.card := hm3
  by_contra hge0
  have hge := not_lt.1 hge0
  have h01 : dist (c 0) (c 1) = 1 := hunit 0 (by omega)
  have hpath2 : dist (c 1) (c (S.card - 2 + 1)) ≤
      ∑ i ∈ Finset.range (S.card - 2), dist (c (i + 1)) (c (i + 1 + 1)) :=
    dist_le_range_sum_dist (fun i => c (i + 1)) (S.card - 2)
  have hsum2 : ∀ i ∈ Finset.range (S.card - 2), dist (c (i + 1)) (c (i + 1 + 1)) = 1 :=
    fun i hi => hunit (i + 1) (by rw [Finset.mem_range] at hi; omega)
  have e2 : S.card - 2 + 1 = S.card - 1 := by omega
  rw [Finset.sum_congr rfl hsum2, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, e2, hcm,
    Nat.cast_sub (by omega : 2 ≤ S.card)] at hpath2
  push_cast at hpath2
  have htri := dist_triangle w (c 1) v
  rw [hc0] at h01
  have hcomm := dist_comm w v
  have heq : dist w (c 1) + dist (c 1) v = dist w v := by linarith
  have hseg : c 1 ∈ segment ℝ w v := mem_segment_iff_wbtw.2 (dist_add_dist_eq_iff.1 heq)
  have hne_w : w ≠ c 1 := by
    intro e
    rw [← e, dist_self] at h01
    norm_num at h01
  have hne_v : v ≠ c 1 := by
    intro e
    exact hinjc 1 (S.card - 1) (by omega) (by omega) (by rw [hcm]; exact e.symm)
  have hopen := mem_openSegment_of_ne_left_right hne_w hne_v hseg
  exact hA.edgeT_not_mem_openSegment hTC hs (hcC 1) (by rw [openSegment_symm]; exact hopen)

/-- **The pocket's walk exists for every lex-minimal optimum** and every edge of `conv T` longer than 1. -/
theorem IsLexMinimalOptimum.pocket_walk {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) {v w : ℝ²}
    (hs : IsEdgeT A v w) (hlong : 1 < dist v w) :
    ∃ (S : Finset ℂ) (c : ℕ → ℝ²) (m : ℕ), IsPocketWalk A v w S c m ∧ dist v w + 1 < (m : ℝ) :=
  h.isNormalForm.pocket_walk (diamPoints_subset_core n A h) h.1.1.2.1.1
    (fun p hp q hq => core_unit_chain h p q hp hq) hs hlong

/-- The corners of the polygon of a pocket walk are exactly `c 0, …, c (m − 1)`. -/
theorem IsPocketWalk.exists_index {A : Finset ℝ²} {v w : ℝ²} {S : Finset ℂ} {c : ℕ → ℝ²} {m : ℕ}
    (hW : IsPocketWalk A v w S c m) {y : ℂ} (hy : y ∈ S) : ∃ i, i < m ∧ Erdos99.toC (c i) = y := by
  obtain ⟨-, -, hcard, -, -, -, hinj, hcS, -⟩ := hW
  have hinj' : Set.InjOn (fun i => Erdos99.toC (c i)) (Finset.range m : Set ℕ) := by
    intro i hi k hk hik
    rw [Finset.coe_range, Set.mem_Iio] at hi hk
    have hik' : c i = c k := Erdos99.toC.injective hik
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hinj i k hlt hk hik'
    · exact hinj k i hlt hi hik'.symm
  have hsub : (Finset.range m).image (fun i => Erdos99.toC (c i)) ⊆ S := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hcS i
  have hcardI : ((Finset.range m).image (fun i => Erdos99.toC (c i))).card = m := by
    rw [Finset.card_image_of_injOn hinj', Finset.card_range]
  have heq : (Finset.range m).image (fun i => Erdos99.toC (c i)) = S :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [hcardI, hcard]))
  rw [← heq] at hy
  obtain ⟨i, hi, hiy⟩ := Finset.mem_image.1 hy
  exact ⟨i, Finset.mem_range.1 hi, hiy⟩

/-- **An interior vertex of the pocket's walk is not diametral** (the last paragraph of Lemma K3's proof). A
diametral corner `p ≠ v, w` would be an extreme point of `conv A` inside the triangle `Δ = conv{v, w, z}` of
`BAYS:B3(a)`, so `p = z`, and `z ∈ [v, w⁻]` gives `p = w⁻`; then the whole polygon lies on one closed side of the
line `v p`, so `p v` is a side of the pocket other than `v w`, a unit pair; but `|v p| = D > 1`. -/
theorem IsLexMinimalOptimum.pocket_corner_not_diam {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
    {v w : ℝ²} (hs : IsEdgeT A v w) (hlong : 1 < dist v w) {S : Finset ℂ} {c : ℕ → ℝ²} {m : ℕ}
    (hW : IsPocketWalk A v w S c m) {j : ℕ} (hj0 : 0 < j) (hjm : j < m - 1) : c j ∉ diamPoints A := by
  intro hT
  obtain ⟨-, hbd, -, -, hc0, hcm, hinj, hcS, -, hcl, -, -, -⟩ := id hW
  obtain ⟨⟨θm, hθm⟩, -, ⟨θp, hθp⟩, -⟩ := h.exists_angles hs
  obtain ⟨wm, hwm, hvwm, hθwm⟩ := hθm.1
  obtain ⟨wp, hwp, hwwp, hθwp⟩ := hθp.1
  obtain ⟨z, hz1, -, hT3, -, -, -, -⟩ := h.b3a_triangle hs hlong hθm hθp hwm hvwm hθwm hwp hwwp hθwp
  have hclo := h.b3a_closure hs hlong hθm hθp hwm hvwm hθwm hwp hwwp hθwp
  have hvA : v ∈ A := diamPoints_subset A hs.1
  have hwA : w ∈ A := diamPoints_subset A hs.2.1
  have hpv : c j ≠ v := by
    intro e
    exact hinj j (m - 1) hjm (by omega) (by rw [hcm]; exact e)
  have hpw : c j ≠ w := by
    intro e
    exact hinj 0 j hj0 (by omega) (by rw [hc0]; exact e.symm)
  -- `c j` lies in the triangle `Δ`
  have hpΔ : c j ∈ convexHull ℝ ({v, w, z} : Set ℝ²) := by
    rw [← hT3]
    have h1 := hclo _ (hcl j)
    rw [LinearIsometryEquiv.symm_apply_apply] at h1
    exact h1
  -- `c j` is an extreme point of `conv A`
  obtain ⟨hpA, q, hqA, hpq⟩ := (mem_diamPoints A (c j)).1 hT
  have hD1 : 1 < Metric.diam (A : Set ℝ²) := lt_of_lt_of_le hlong (dist_le_diam A v w hvA hwA)
  have hpq_ne : c j ≠ q := by
    intro e
    rw [← e, dist_self] at hpq
    linarith
  have hext := E99.Skeleton.mem_extremePoints_of_dist_eq_diam hpA hqA hpq hpq_ne
  have hvK : v ∈ convexHull ℝ (A : Set ℝ²) := subset_convexHull ℝ _ (Finset.mem_coe.2 hvA)
  have hwK : w ∈ convexHull ℝ (A : Set ℝ²) := subset_convexHull ℝ _ (Finset.mem_coe.2 hwA)
  have hwmK : wm ∈ convexHull ℝ (A : Set ℝ²) := subset_convexHull ℝ _ (Finset.mem_coe.2 hwm)
  have hzK : z ∈ convexHull ℝ (A : Set ℝ²) := (convex_convexHull ℝ _).segment_subset hvK hwmK hz1
  have hsubΔ : convexHull ℝ ({v, w, z} : Set ℝ²) ⊆ convexHull ℝ (A : Set ℝ²) := by
    refine convexHull_min (fun y hy => ?_) (convex_convexHull ℝ _)
    rcases hy with rfl | rfl | rfl
    · exact hvK
    · exact hwK
    · exact hzK
  have hpext : c j ∈ Set.extremePoints ℝ (convexHull ℝ ({v, w, z} : Set ℝ²)) :=
    inter_extremePoints_subset_extremePoints_of_subset hsubΔ ⟨hpΔ, hext⟩
  have hp3 : c j ∈ ({v, w, z} : Set ℝ²) := extremePoints_convexHull_subset hpext
  have hpz : c j = z := by
    rcases hp3 with e | e | e
    · exact absurd e hpv
    · exact absurd e hpw
    · exact e
  -- `z ∈ [v, w⁻]` and extreme: `c j = w⁻`
  have hzwm : c j = wm := by
    by_contra hne
    have hopen : c j ∈ openSegment ℝ v wm :=
      mem_openSegment_of_ne_left_right (Ne.symm hpv) (Ne.symm hne) (by rw [hpz]; exact hz1)
    have h2 := (mem_extremePoints.1 hext).2 v hvK wm hwmK hopen
    exact hpv h2.1.symm
  -- every corner on the closed left of `c j → v`: a side of the pocket
  have hsideP : Erdos99.IsCSide S (Erdos99.toC (c j)) (Erdos99.toC v) := by
    refine ⟨hcS j, ?_, fun e => hpv (Erdos99.toC.injective e), fun y hy => ?_⟩
    · rw [← hcm]
      exact hcS (m - 1)
    · obtain ⟨i, -, rfl⟩ := hW.exists_index hy
      rw [Erdos99.im_wc_toC]
      refine div_nonneg ?_ (Complex.normSq_nonneg _)
      have h1 := (hclo _ (hcl i)).2.1
      rw [LinearIsometryEquiv.symm_apply_apply] at h1
      rw [hzwm]
      simp only [det2_eq, PiLp.sub_apply] at h1 ⊢
      linarith
  have hmemS : s(Erdos99.toC (c j), Erdos99.toC v) ∈ Erdos99.cSides S :=
    Finset.mem_image.2 ⟨(Erdos99.toC (c j), Erdos99.toC v),
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hsideP.1, hsideP.2.1⟩, hsideP⟩, rfl⟩
  have hPSU := h.pocketSidesUnit hs hlong
  rw [pocketSidesUnit_iff hbd] at hPSU
  have hne' : s(Erdos99.toC (c j), Erdos99.toC v) ≠ s(Erdos99.toC v, Erdos99.toC w) := by
    intro e
    rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hpv (Erdos99.toC.injective h1)
    · exact hpw (Erdos99.toC.injective h1)
  obtain ⟨a, -, b, -, hab1, heq⟩ := hPSU _ hmemS hne'
  have hd1 : dist (c j) v = 1 := by
    rw [← Erdos99.toC.dist_map (c j) v]
    rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, Erdos99.toC.dist_map, hab1]
    · rw [h1, h2, Erdos99.toC.dist_map, dist_comm, hab1]
  rw [hzwm, dist_comm, hvwm] at hd1
  linarith

/- ### `KCOUNT:K3` -/

/-- **`KCOUNT:K3`, for any disc.** `A` lex-minimal, `v → w` an edge of `conv T` with `ℓ = |v w| > 8`,
`A ⊆ B̄(o, R)`, every diametral pair's midpoint within `ρ` of `o`. The pocket's walk `c 0 = w, …, c (m − 1) = v` has
a run `j₁ < j < j₂` of more than `ℓ/4 − 1` interior vertices with `|c j − v| ∈ [ℓ/8, 3ℓ/8]` and a run `k₁ < j < k₂`
of more than `ℓ/4 − 1` interior vertices with `|c j − w| ∈ [ℓ/8, 3ℓ/8]`; the runs are disjoint; no vertex of either
is diametral, and each is at distance at least `3ℓ²/(64D) − (R − D/2) − ρ` from every diametral point. -/
theorem IsLexMinimalOptimum.k3_of_disc {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) {v w : ℝ²}
    (hs : IsEdgeT A v w) (hℓ : 8 < dist v w) {o : ℝ²} {R ρ : ℝ}
    (hAo : (A : Set ℝ²) ⊆ Metric.closedBall o R)
    (hρ : ∀ t ∈ A, ∀ u ∈ A, dist t u = Metric.diam (A : Set ℝ²) → dist (midpoint ℝ t u) o ≤ ρ) :
    ∃ (S : Finset ℂ) (c : ℕ → ℝ²) (m j₁ j₂ k₁ k₂ : ℕ), IsPocketWalk A v w S c m ∧
      j₁ < j₂ ∧ j₂ ≤ m - 1 ∧ k₁ < k₂ ∧ k₂ ≤ m - 1 ∧
      dist v w / 4 - 1 < (j₂ : ℝ) - j₁ - 1 ∧ dist v w / 4 - 1 < (k₂ : ℝ) - k₁ - 1 ∧
      (∀ j, j₁ < j → j < j₂ → dist v w / 8 ≤ dist (c j) v ∧ dist (c j) v ≤ 3 * dist v w / 8) ∧
      (∀ j, k₁ < j → j < k₂ → dist v w / 8 ≤ dist (c j) w ∧ dist (c j) w ≤ 3 * dist v w / 8) ∧
      (∀ j, ¬ ((j₁ < j ∧ j < j₂) ∧ (k₁ < j ∧ j < k₂))) ∧
      (∀ j, (j₁ < j ∧ j < j₂) ∨ (k₁ < j ∧ j < k₂) → c j ∉ diamPoints A ∧
        ∀ t ∈ diamPoints A,
          3 * dist v w ^ 2 / (64 * Metric.diam (A : Set ℝ²)) - (R - Metric.diam (A : Set ℝ²) / 2) - ρ ≤
            dist (c j) t) := by
  have hlong : 1 < dist v w := by linarith
  obtain ⟨S, c, m, hW, -⟩ := h.pocket_walk hs hlong
  obtain ⟨-, -, -, hm3, hc0, hcm, -, -, -, hcl, -, hunit, -⟩ := id hW
  have hstep : ∀ p : ℝ², ∀ i, i < m - 1 → |dist (c (i + 1)) p - dist (c i) p| ≤ 1 := by
    intro p i hi
    have h1 := hunit i (by omega)
    have h2 := abs_dist_sub_le (c (i + 1)) (c i) p
    rw [dist_comm (c (i + 1)) (c i), h1] at h2
    exact h2
  -- the run measured from `w`: `|c i − w|` goes from `0` at `i = 0` to `ℓ` at `i = m − 1`
  obtain ⟨k₁, k₂, hk12, hk2m, hkq, hkrun⟩ := exists_run (fun i => dist (c i) w) (m - 1)
    (lo := dist v w / 8) (hi := 3 * dist v w / 8) (hstep w)
    (by
      show dist (c 0) w < dist v w / 8
      rw [hc0, dist_self]
      linarith)
    (by
      show 3 * dist v w / 8 < dist (c (m - 1)) w
      rw [hcm]
      linarith)
    (by linarith)
  -- the run measured from `v`: the same walk read backwards
  obtain ⟨i₁, i₂, hi12, hi2m, hiq, hirun⟩ := exists_run (fun i => dist (c (m - 1 - i)) v) (m - 1)
    (lo := dist v w / 8) (hi := 3 * dist v w / 8)
    (by
      intro i hi
      show |dist (c (m - 1 - (i + 1))) v - dist (c (m - 1 - i)) v| ≤ 1
      have e : m - 1 - i = m - 1 - (i + 1) + 1 := by omega
      rw [e, abs_sub_comm]
      exact hstep v (m - 1 - (i + 1)) (by omega))
    (by
      show dist (c (m - 1 - 0)) v < dist v w / 8
      rw [Nat.sub_zero, hcm, dist_self]
      linarith)
    (by
      show 3 * dist v w / 8 < dist (c (m - 1 - (m - 1))) v
      rw [Nat.sub_self, hc0, dist_comm w v]
      linarith)
    (by linarith)
  have hjrun : ∀ j, m - 1 - i₂ < j → j < m - 1 - i₁ →
      dist v w / 8 ≤ dist (c j) v ∧ dist (c j) v ≤ 3 * dist v w / 8 := by
    intro j hj1 hj2
    have hr : dist v w / 8 ≤ dist (c (m - 1 - (m - 1 - j))) v ∧
        dist (c (m - 1 - (m - 1 - j))) v ≤ 3 * dist v w / 8 := hirun (m - 1 - j) (by omega) (by omega)
    have e : m - 1 - (m - 1 - j) = j := by omega
    rw [e] at hr
    exact hr
  have hkrun' : ∀ j, k₁ < j → j < k₂ →
      dist v w / 8 ≤ dist (c j) w ∧ dist (c j) w ≤ 3 * dist v w / 8 := fun j a b => hkrun j a b
  refine ⟨S, c, m, m - 1 - i₂, m - 1 - i₁, k₁, k₂, hW, by omega, by omega, hk12, hk2m, ?_, by linarith,
    hjrun, hkrun', ?_, ?_⟩
  · have e1 : ((m - 1 - i₁ : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) - (i₁ : ℝ) := Nat.cast_sub (by omega)
    have e2 : ((m - 1 - i₂ : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) - (i₂ : ℝ) := Nat.cast_sub (by omega)
    rw [e1, e2]
    linarith
  · rintro j ⟨⟨hj1, hj2⟩, ⟨hk1, hk2⟩⟩
    have ha := (hjrun j hj1 hj2).2
    have hb := (hkrun' j hk1 hk2).2
    have htri := dist_triangle v (c j) w
    rw [dist_comm v (c j)] at htri
    linarith
  · intro j hj
    have h0m : 0 < j ∧ j < m - 1 := by
      rcases hj with ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
    refine ⟨h.pocket_corner_not_diam hs hlong hW h0m.1 h0m.2, fun t ht => ?_⟩
    rcases hj with ⟨a, b⟩ | ⟨a, b⟩
    · exact h.k3_dist_of_disc hs hlong hAo hρ (hcl j) (Or.inl (hjrun j a b)) ht
    · exact h.k3_dist_of_disc hs hlong hAo hρ (hcl j) (Or.inr (hkrun' j a b)) ht

/-- **`KCOUNT:K3`** with the row's `M = R* − D/2` and `ρ` (`FAMILIES:S0`'s objects; `PalCompletion` names them): a
long edge of `conv T` has two disjoint runs of more than `ℓ/4 − 1` interior walk vertices, none diametral, at
distance at least `3ℓ²/(64D) − M − ρ` from `T`. -/
theorem IsLexMinimalOptimum.k3 (hPal : PalCompletion) {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
    {v w : ℝ²} (hs : IsEdgeT A v w) (hℓ : 8 < dist v w) :
    ∃ (S : Finset ℂ) (c : ℕ → ℝ²) (m j₁ j₂ k₁ k₂ : ℕ), IsPocketWalk A v w S c m ∧
      j₁ < j₂ ∧ j₂ ≤ m - 1 ∧ k₁ < k₂ ∧ k₂ ≤ m - 1 ∧
      dist v w / 4 - 1 < (j₂ : ℝ) - j₁ - 1 ∧ dist v w / 4 - 1 < (k₂ : ℝ) - k₁ - 1 ∧
      (∀ j, j₁ < j → j < j₂ → dist v w / 8 ≤ dist (c j) v ∧ dist (c j) v ≤ 3 * dist v w / 8) ∧
      (∀ j, k₁ < j → j < k₂ → dist v w / 8 ≤ dist (c j) w ∧ dist (c j) w ≤ 3 * dist v w / 8) ∧
      (∀ j, ¬ ((j₁ < j ∧ j < j₂) ∧ (k₁ < j ∧ j < k₂))) ∧
      (∀ j, (j₁ < j ∧ j < j₂) ∨ (k₁ < j ∧ j < k₂) → c j ∉ diamPoints A ∧
        ∀ t ∈ diamPoints A,
          3 * dist v w ^ 2 / (64 * Metric.diam (A : Set ℝ²)) -
            (palRadius hPal A - Metric.diam (A : Set ℝ²) / 2) - palRho hPal A ≤ dist (c j) t) := by
  have hne : A.Nonempty := ⟨v, diamPoints_subset A hs.1⟩
  obtain ⟨hAK, hKB⟩ := subset_palBall hPal hne
  exact h.k3_of_disc hs hℓ (hAK.trans hKB) (fun t ht u hu htu => (Erdos99Lean.s0b hPal ht hu htu).1)

/-- **`KCOUNT:K3` in the hull variant** (`R_A`, `ρ_A` of LC4 in place of `R*`, `ρ`): no named hypothesis. -/
theorem IsLexMinimalOptimum.k3_hull {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
    {v w : ℝ²} (hs : IsEdgeT A v w) (hℓ : 8 < dist v w) :
    ∃ (S : Finset ℂ) (c : ℕ → ℝ²) (m j₁ j₂ k₁ k₂ : ℕ), IsPocketWalk A v w S c m ∧
      j₁ < j₂ ∧ j₂ ≤ m - 1 ∧ k₁ < k₂ ∧ k₂ ≤ m - 1 ∧
      dist v w / 4 - 1 < (j₂ : ℝ) - j₁ - 1 ∧ dist v w / 4 - 1 < (k₂ : ℝ) - k₁ - 1 ∧
      (∀ j, j₁ < j → j < j₂ → dist v w / 8 ≤ dist (c j) v ∧ dist (c j) v ≤ 3 * dist v w / 8) ∧
      (∀ j, k₁ < j → j < k₂ → dist v w / 8 ≤ dist (c j) w ∧ dist (c j) w ≤ 3 * dist v w / 8) ∧
      (∀ j, ¬ ((j₁ < j ∧ j < j₂) ∧ (k₁ < j ∧ j < k₂))) ∧
      (∀ j, (j₁ < j ∧ j < j₂) ∨ (k₁ < j ∧ j < k₂) → c j ∉ diamPoints A ∧
        ∀ t ∈ diamPoints A,
          3 * dist v w ^ 2 / (64 * Metric.diam (A : Set ℝ²)) -
            (hullRadius A - Metric.diam (A : Set ℝ²) / 2) - hullRho A ≤ dist (c j) t) := by
  have hne : A.Nonempty := ⟨v, diamPoints_subset A hs.1⟩
  obtain ⟨-, -, -, -, hsub, hball⟩ := hull_facts hne
  exact h.k3_of_disc hs hℓ (hsub.trans hball) (fun t ht u hu htu => (s0b_hull ht hu htu).1)

end Erdos99Lean
