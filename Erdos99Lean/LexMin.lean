module

public import Erdos99Lean.Split

@[expose] public section

/-!
# Erdős 99 in Lean, Tier 1: in a lex-minimal optimum every diametral point is a core point

Workspace file `data/erdos-99/lean/Erdos99Lean/LexMin.lean` (pilot, optional item, 2026-12-03).

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `SCOPE_G3o:L1` (CONFIRMED): in a lex-minimal optimum every diametral point is a core point,
  `T ⊆ C`: `diamPoints_subset_core`.
* `SCOPE_G3o:§1.1 Consequence` (registry status AMBIGUOUS), its last clause: in the split, G3(o)
  may assume `T ⊆ C`: `erdos_99_iff_split_diamCore`. (Its first clause is `erdos_99_iff_split_lex`
  in `Split.lean`.)

The proof follows the prose with one change. The prose moves the point `t` in a direction `v₀`
that has positive inner product with every partner direction. Here `t` moves towards one fixed
partner `w`, and the bound `|t' - q| < D` comes from strict convexity of the Euclidean norm
(`norm_combo_lt_of_ne`), for every `q` at once: `t' - q` is a proper convex combination of the two
different vectors `t - q` and `w - q`, both of length at most `D`.

## Definitions, in plain words

* `IsFreeSpot A t t'`: every point `q ≠ t` of `A` has `1 < dist t' q < diam A`. (A position to
  which `t` can be moved without creating a unit pair or a diametral pair.)
* `moveTo A t t'`: the set `A` with `t` removed and `t'` added.
* `G3oT`: there is no sequence of minimal optima `A k` of sizes `ν k`, each with all its diametral
  points in its core, with `ν k → ∞` and `|C(A k)| / ν k → 0`.

## Theorems, in plain words

* `exists_moved_point`: let `t`, `w` be points of `A` at distance `D > 1`, let no two points of `A`
  be more than `D` apart, and let every other point of `A` be more than 1 away from `t`. Then there
  is a point `t'` with `1 < dist t' q < D` for every point `q ≠ t` of `A`.
* `not_mem_erase_of_isFreeSpot`: a free spot is not a point of `A` other than `t`.
* `card_moveTo`: moving `t` to a free spot keeps the number of points.
* `mem_erase_of_dist_eq_one`: after the move, the two ends of a unit pair are old points other
  than `t`.
* `hasMinDist1_moveTo`: if `A` has minimum distance exactly 1 and `t` is in no unit pair, the moved
  set has minimum distance exactly 1.
* `diam_moveTo_le`: the move does not increase the diameter.
* `triangleFree_moveTo`: the move keeps a triangle-free set triangle-free.
* `numUnitPairs_moveTo_le`: the move does not increase the number of unit pairs.
* `numDiamPairs_moveTo_lt`: if `t` was in a diametral pair and the diameter stayed the same, the
  move strictly decreases the number of diametral pairs.
* `diamPoints_subset_core`: **Lemma L1.** In a lex-minimal optimum every diametral point is a
  core point.
* `erdos_99_iff_split_diamCore`: Erdős 99 (formal-conjectures' statement) ⇔ ((`G2 ε` for every
  `ε > 0`) and `G3oT`).

Dialect: the site checker's (`context/checker-rules.md`).
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/-- Moving `t` a little towards a far point `w` keeps it more than 1 away from the other points
and brings it closer than `D` to all of them. -/
theorem exists_moved_point (A : Finset ℝ²) (t w : ℝ²) (D : ℝ) (ht : t ∈ A) (hw : w ∈ A)
    (htw : dist t w = D) (hD : 1 < D) (hle : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D)
    (hfar : ∀ q ∈ A, q ≠ t → 1 < dist t q) :
    ∃ t' : ℝ², ∀ q ∈ A, q ≠ t → 1 < dist t' q ∧ dist t' q < D := by
  have hDpos : 0 < D := by linarith
  have hDne : D ≠ 0 := hDpos.ne'
  have hwt : w ≠ t := by
    intro h
    rw [h, dist_self] at htw
    linarith
  have hS : (A.erase t).Nonempty := ⟨w, Finset.mem_erase.2 ⟨hwt, hw⟩⟩
  obtain ⟨q₀, hq₀, hmin⟩ := Finset.exists_min_image (A.erase t) (fun q => dist t q) hS
  have hq₀' := Finset.mem_erase.1 hq₀
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = dist t q₀ - 1 := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    have h1 := hfar q₀ hq₀'.2 hq₀'.1
    linarith
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min (1 / 2) (δ / (2 * D)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hεdef]
    exact lt_min (by norm_num) (div_pos hδ (mul_pos two_pos hDpos))
  have hε1 : ε ≤ 1 / 2 := by
    rw [hεdef]
    exact min_le_left _ _
  have hε2 : ε * D ≤ δ / 2 := by
    have h1 : ε ≤ δ / (2 * D) := by
      rw [hεdef]
      exact min_le_right _ _
    have h2 : ε * D ≤ δ / (2 * D) * D := mul_le_mul_of_nonneg_right h1 hDpos.le
    have h3 : δ / (2 * D) * D = δ / 2 := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hDne]
    linarith
  have hnorm : ‖w - t‖ = D := by
    rw [← dist_eq_norm, dist_comm]
    exact htw
  refine ⟨t + ε • (w - t), fun q hq hqt => ⟨?_, ?_⟩⟩
  · have h1 : dist t (t + ε • (w - t)) = ε * D := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hε0.le,
        hnorm]
    have h2 : dist t q ≤ dist t (t + ε • (w - t)) + dist (t + ε • (w - t)) q :=
      dist_triangle _ _ _
    have h3 : dist t q₀ ≤ dist t q := hmin q (Finset.mem_erase.2 ⟨hqt, hq⟩)
    linarith
  · have hcomb : t + ε • (w - t) - q = (1 - ε) • (t - q) + ε • (w - q) := by
      module
    rw [dist_eq_norm, hcomb]
    refine norm_combo_lt_of_ne ?_ ?_ ?_ (by linarith) hε0 (by ring)
    · rw [← dist_eq_norm]
      exact hle t ht q hq
    · rw [← dist_eq_norm]
      exact hle w hw q hq
    · intro h
      exact hwt (sub_left_inj.1 h).symm

/-- `t'` is a free spot for `t`: strictly between 1 and the diameter away from every other point
of `A`. -/
def IsFreeSpot (A : Finset ℝ²) (t t' : ℝ²) : Prop :=
  ∀ q ∈ A, q ≠ t → 1 < dist t' q ∧ dist t' q < Metric.diam (A : Set ℝ²)

/-- The set `A` with `t` replaced by `t'`. -/
noncomputable def moveTo (A : Finset ℝ²) (t t' : ℝ²) : Finset ℝ² := insert t' (A.erase t)

theorem not_mem_erase_of_isFreeSpot (A : Finset ℝ²) (t t' : ℝ²) (hs : IsFreeSpot A t t') :
    t' ∉ A.erase t := by
  intro h
  have h1 := (hs t' (Finset.mem_erase.1 h).2 (Finset.mem_erase.1 h).1).1
  rw [dist_self] at h1
  linarith

theorem card_moveTo (A : Finset ℝ²) (t t' : ℝ²) (hs : IsFreeSpot A t t') (ht : t ∈ A) :
    (moveTo A t t').card = A.card := by
  unfold moveTo
  rw [Finset.card_insert_of_notMem (not_mem_erase_of_isFreeSpot A t t' hs),
    Finset.card_erase_add_one ht]

/-- After the move, both ends of a unit pair are old points other than `t`. -/
theorem mem_erase_of_dist_eq_one (A : Finset ℝ²) (t t' : ℝ²) (hs : IsFreeSpot A t t')
    (x y : ℝ²) (hx : x ∈ moveTo A t t') (hy : y ∈ moveTo A t t') (hd : dist x y = 1) :
    x ∈ A.erase t ∧ y ∈ A.erase t := by
  have aux : ∀ z ∈ moveTo A t t', dist t' z ≠ 1 := by
    intro z hz hdz
    rcases Finset.mem_insert.1 hz with hzt | hz'
    · rw [hzt, dist_self] at hdz
      exact zero_ne_one hdz
    · have h1 := (hs z (Finset.mem_erase.1 hz').2 (Finset.mem_erase.1 hz').1).1
      linarith
  constructor
  · rcases Finset.mem_insert.1 hx with hxt | hx'
    · rw [hxt] at hd
      exact (aux y hy hd).elim
    · exact hx'
  · rcases Finset.mem_insert.1 hy with hyt | hy'
    · rw [hyt, dist_comm] at hd
      exact (aux x hx hd).elim
    · exact hy'

theorem hasMinDist1_moveTo (A : Finset ℝ²) (t t' : ℝ²) (hs : IsFreeSpot A t t')
    (hmd : Erdos99.HasMinDist1 A) (hno : ∀ q ∈ A, dist t q ≠ 1) :
    Erdos99.HasMinDist1 (moveTo A t t') := by
  constructor
  · intro x hx y hy hxy
    rcases Finset.mem_insert.1 hx with hxt | hx'
    · rcases Finset.mem_insert.1 hy with hyt | hy'
      · exact (hxy (hxt.trans hyt.symm)).elim
      · rw [hxt]
        exact (hs y (Finset.mem_erase.1 hy').2 (Finset.mem_erase.1 hy').1).1.le
    · rcases Finset.mem_insert.1 hy with hyt | hy'
      · rw [hyt, dist_comm]
        exact (hs x (Finset.mem_erase.1 hx').2 (Finset.mem_erase.1 hx').1).1.le
      · exact hmd.1 x (Finset.mem_erase.1 hx').2 y (Finset.mem_erase.1 hy').2 hxy
  · obtain ⟨p, hp, q, hq, hd⟩ := hmd.2
    have hpt : p ≠ t := by
      intro h
      rw [h] at hd
      exact hno q hq hd
    have hqt : q ≠ t := by
      intro h
      rw [h, dist_comm] at hd
      exact hno p hp hd
    exact ⟨p, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hpt, hp⟩),
      q, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hqt, hq⟩), hd⟩

theorem diam_moveTo_le (A : Finset ℝ²) (t t' : ℝ²) (hs : IsFreeSpot A t t') :
    Metric.diam ((moveTo A t t' : Finset ℝ²) : Set ℝ²) ≤ Metric.diam (A : Set ℝ²) := by
  refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_
  intro x hx y hy
  rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with hxt | hx'
  · rcases Finset.mem_insert.1 (Finset.mem_coe.1 hy) with hyt | hy'
    · rw [hxt, hyt, dist_self]
      exact Metric.diam_nonneg
    · rw [hxt]
      exact (hs y (Finset.mem_erase.1 hy').2 (Finset.mem_erase.1 hy').1).2.le
  · rcases Finset.mem_insert.1 (Finset.mem_coe.1 hy) with hyt | hy'
    · rw [hyt, dist_comm]
      exact (hs x (Finset.mem_erase.1 hx').2 (Finset.mem_erase.1 hx').1).2.le
    · exact dist_le_diam A x y (Finset.mem_erase.1 hx').2 (Finset.mem_erase.1 hy').2

theorem triangleFree_moveTo (A : Finset ℝ²) (t t' : ℝ²) (hs : IsFreeSpot A t t')
    (hA : TriangleFree A) : TriangleFree (moveTo A t t') := by
  rintro ⟨p, hp, q, hq, r, hr, h1, h2, h3⟩
  have hpq := mem_erase_of_dist_eq_one A t t' hs p q hp hq h1
  have hqr := mem_erase_of_dist_eq_one A t t' hs q r hq hr h2
  exact hA ⟨p, (Finset.mem_erase.1 hpq.1).2, q, (Finset.mem_erase.1 hpq.2).2,
    r, (Finset.mem_erase.1 hqr.2).2, h1, h2, h3⟩

theorem numUnitPairs_moveTo_le (A : Finset ℝ²) (t t' : ℝ²) (hs : IsFreeSpot A t t') :
    numUnitPairs (moveTo A t t') ≤ numUnitPairs A := by
  unfold numUnitPairs
  apply Finset.card_le_card
  intro pq hpq
  obtain ⟨x, y⟩ := pq
  rw [mem_unitPairs] at hpq ⊢
  have h := mem_erase_of_dist_eq_one A t t' hs x y hpq.1 hpq.2.1 hpq.2.2
  exact ⟨(Finset.mem_erase.1 h.1).2, (Finset.mem_erase.1 h.2).2, hpq.2.2⟩

theorem numDiamPairs_moveTo_lt (A : Finset ℝ²) (t t' w : ℝ²) (hs : IsFreeSpot A t t')
    (ht : t ∈ A) (hw : w ∈ A) (hwt : w ≠ t)
    (htw : dist t w = Metric.diam (A : Set ℝ²))
    (hpos : 0 < Metric.diam (A : Set ℝ²))
    (hdiam : Metric.diam ((moveTo A t t' : Finset ℝ²) : Set ℝ²) = Metric.diam (A : Set ℝ²)) :
    numDiamPairs (moveTo A t t') < numDiamPairs A := by
  unfold numDiamPairs
  apply Finset.card_lt_card
  have hsub : diamPairs (moveTo A t t') ⊆ diamPairs A := by
    intro pq hpq
    obtain ⟨x, y⟩ := pq
    rw [mem_diamPairs, hdiam] at hpq
    rw [mem_diamPairs]
    obtain ⟨hx, hy, hd⟩ := hpq
    have key : ∀ z ∈ moveTo A t t', dist t' z ≠ Metric.diam (A : Set ℝ²) := by
      intro z hz hdz
      rcases Finset.mem_insert.1 hz with hzt | hz'
      · rw [hzt, dist_self] at hdz
        linarith
      · have h1 := (hs z (Finset.mem_erase.1 hz').2 (Finset.mem_erase.1 hz').1).2
        linarith
    have hx' : x ∈ A.erase t := by
      rcases Finset.mem_insert.1 hx with hxt | hx'
      · rw [hxt] at hd
        exact (key y hy hd).elim
      · exact hx'
    have hy' : y ∈ A.erase t := by
      rcases Finset.mem_insert.1 hy with hyt | hy'
      · rw [hyt, dist_comm] at hd
        exact (key x hx hd).elim
      · exact hy'
    exact ⟨(Finset.mem_erase.1 hx').2, (Finset.mem_erase.1 hy').2, hd⟩
  rw [Finset.ssubset_iff_of_subset hsub]
  refine ⟨(t, w), (mem_diamPairs A t w).2 ⟨ht, hw, htw⟩, ?_⟩
  intro hmem
  rw [mem_diamPairs] at hmem
  rcases Finset.mem_insert.1 hmem.1 with htt | ht'
  · have h1 := (hs w hw hwt).2
    rw [← htt, htw] at h1
    linarith
  · exact (Finset.mem_erase.1 ht').1 rfl

/-- **Lemma L1** (`SCOPE_G3o:L1`). In a lex-minimal optimum every diametral point is a core
point. -/
theorem diamPoints_subset_core (n : ℕ) (A : Finset ℝ²) (h : IsLexMinimalOptimum n A) :
    diamPoints A ⊆ core A := by
  intro t htT
  by_contra htC
  obtain ⟨ht, w, hw, htw⟩ := (mem_diamPoints A t).1 htT
  have hmin : IsMinimalOptimum n A := h.1
  have hopt : IsOptimal n A := hmin.1
  have hcard : A.card = n := hopt.1
  have hmd : Erdos99.HasMinDist1 A := hopt.2.1
  have hAmin := ((isOptimal_iff n A).1 hopt).2.2
  have hno : ∀ q ∈ A, dist t q ≠ 1 := by
    intro q hq hd
    exact htC ((mem_core A t).2 ⟨ht, q, hq, hd⟩)
  have hfar : ∀ q ∈ A, q ≠ t → 1 < dist t q := by
    intro q hq hqt
    have h1 : 1 ≤ dist t q := hmd.1 t ht q hq (Ne.symm hqt)
    exact lt_of_le_of_ne h1 (Ne.symm (hno q hq))
  have hD1 : 1 ≤ Metric.diam (A : Set ℝ²) := one_le_diam A hmd
  have hwt : w ≠ t := by
    intro hEq
    rw [hEq, dist_self] at htw
    linarith
  have hD : 1 < Metric.diam (A : Set ℝ²) := by
    rw [← htw]
    exact hfar w hw hwt
  obtain ⟨t', hs⟩ := exists_moved_point A t w (Metric.diam (A : Set ℝ²)) ht hw htw hD
    (fun p hp q hq => dist_le_diam A p q hp hq) hfar
  have hs' : IsFreeSpot A t t' := hs
  have hcardB : (moveTo A t t').card = n := by
    rw [card_moveTo A t t' hs' ht, hcard]
  have hmdB : Erdos99.HasMinDist1 (moveTo A t t') := hasMinDist1_moveTo A t t' hs' hmd hno
  have hdiam : Metric.diam ((moveTo A t t' : Finset ℝ²) : Set ℝ²) = Metric.diam (A : Set ℝ²) :=
    le_antisymm (diam_moveTo_le A t t' hs') (hAmin _ hcardB hmdB)
  have hoptB : IsOptimal n (moveTo A t t') := by
    refine (isOptimal_iff n _).2 ⟨hcardB, hmdB, fun C hC1 hC2 => ?_⟩
    rw [hdiam]
    exact hAmin C hC1 hC2
  have hminB : IsMinimalOptimum n (moveTo A t t') :=
    ⟨hoptB, triangleFree_moveTo A t t' hs' hmin.2.1,
      fun C hC1 hC2 => le_trans (numUnitPairs_moveTo_le A t t' hs') (hmin.2.2 C hC1 hC2)⟩
  have hlt : numDiamPairs (moveTo A t t') < numDiamPairs A :=
    numDiamPairs_moveTo_lt A t t' w hs' ht hw hwt htw (by linarith) hdiam
  exact absurd (h.2 _ hminB) (not_le.2 hlt)

/- ### The split, with `G3(o)` asked only of minimal optima whose diametral points are core points -/

/-- `G3(o)` for minimal optima with `T ⊆ C`: no sequence of minimal optima whose diametral points
are all core points has sizes tending to infinity and core density tending to 0. -/
def G3oT : Prop :=
  ¬ ∃ (ν : ℕ → ℕ) (A : ℕ → Finset ℝ²),
      Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k : ℕ, IsMinimalOptimum (ν k) (A k) ∧ diamPoints (A k) ⊆ core (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0)

/-- `SCOPE_G3o:§1.1 Consequence`: in the split, `G3(o)` may assume `T ⊆ C`. -/
theorem erdos_99_iff_split_diamCore :
    Erdos99.Statement ↔ ((∀ ε > 0, G2 ε) ∧ G3oT) := by
  constructor
  · intro h
    have h1 := erdos_99_iff_split.1 h
    refine ⟨h1.1, ?_⟩
    rintro ⟨ν, A, hν, hA, hlim⟩
    exact h1.2 ⟨ν, A, hν, fun k => (hA k).1, hlim⟩
  · rintro ⟨h2, h3⟩
    refine erdos_99_iff_split_lex.2 ⟨h2, ?_⟩
    rintro ⟨ν, A, hν, hA, hlim⟩
    exact h3 ⟨ν, A, hν,
      fun k => ⟨(hA k).1, diamPoints_subset_core (ν k) (A k) (hA k)⟩, hlim⟩

end Erdos99Lean
