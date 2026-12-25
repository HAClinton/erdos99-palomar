module

public import Erdos99Lean.Counts

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3: the coarea step `WALLS2:Z1`

Workspace file `data/erdos-99/lean/Erdos99Lean/Coarea.lean` (stage 3, second push, 2026-12-03).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

Pure counting and one-variable integration: no plane graph, no optimality, no hypothesis on `A`
at all. `A` is any finite set of points, `C = core A` its points in at least one unit pair.

## Credit

Nothing of the Factory chain is used here. The counts `edgesLeaving`, `unitEdges` are those of
`Counts.lean` (push 1).

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `WALLS2:Z1` (coarea step): for `φ` 1-Lipschitz and `S_r = {v ∈ C : φ v < r}`,
  `∫_a^b ∂(S_r) dr ≤ #{unit pairs uv with min(φ u, φ v) < b and max(φ u, φ v) > a}`;
  the same for the sets `{v ∈ C : φ v > r}`; and the right side is at most the number of unit
  pairs. (The row's last bound, `|E(G)| ≤ 2|C| - 4` for `|C| ≥ 3`, needs the plane graph: it is
  `card_unitEdges_add_four_le` in `KCount.lean`; `Cut.lean` has the Factory's weaker
  `card_unitEdges_add_two_le`.)

## Definitions, in plain words

* `sublevelCore A φ r`: the core points `v` with `φ v < r` (the set S_r of the row).
* `superlevelCore A φ r`: the core points `v` with `r < φ v`.
* `touchedEdges A φ a b`: the unit pairs `s(u, v)` of `A` with an end where `φ < b` and an end
  where `φ > a`, that is, with `min(φ u, φ v) < b` and `max(φ u, φ v) > a`.
* `leaveSet φ e`: the values `r` with an end of `e` where `φ < r` and an end where `φ ≥ r`; for
  `e = s(u, v)` it is the interval `(min, max]` of `φ u`, `φ v` (`leaveSet_mk`).

## Theorems, in plain words

* `sym2_exists_iff`: some end of `s(p, q)` has a property iff `p` or `q` has it.
* `mem_sublevelCore`, `mem_superlevelCore`, `mk_mem_touchedEdges`: membership in the three sets.
* `leaveSet_mk`: `leaveSet φ s(u, v)` is the interval `(min(φ u, φ v), max(φ u, φ v)]`.
* `measurableSet_leaveSet`, `intervalIntegrable_leaveSet`: the indicator of `leaveSet φ e` can be
  integrated over every interval.
* `mem_edgesLeaving_sublevelCore`: a unit pair of `A` leaves `S_r` iff `r ∈ leaveSet φ e`.
* `card_edgesLeaving_sublevelCore`: `∂(S_r)` is the sum over the unit pairs `e` of the indicator
  of `leaveSet φ e` at `r` (a finite sum of indicators of intervals).
* `integral_indicator_Ioc_le`: the integral over `[a, b]` of the indicator of `(min x y, max x y]`
  is at most 1 if `|x - y| ≤ 1`, `min x y < b` and `max x y > a`, and 0 if one of the last two
  fails.
* `coarea_sublevel` (**`WALLS2:Z1`**): for `φ` 1-Lipschitz and all reals `a`, `b`,
  `∫_a^b ∂(S_r) dr ≤ #touchedEdges A φ a b`. For `b < a` the left side is `≤ 0`.
* `superlevelCore_eq`: `{φ > r}` is the set `{-φ < -r}`.
* `touchedEdges_neg`: the pairs touched by `-φ` on `(-b, -a)` are those touched by `φ` on `(a, b)`.
* `coarea_superlevel` (**`WALLS2:Z1`, second sentence**): the same bound for
  `S'_r = {v ∈ C : φ v > r}`.
* `card_touchedEdges_le`: the right side is at most the number of unit pairs of `A`.
* `coarea_sublevel_le_card`: `∫_a^b ∂(S_r) dr ≤ |unit pairs of A|`.

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/-- Some end of `s(p, q)` has property `P` iff `p` or `q` has it. -/
theorem sym2_exists_iff (P : ℝ² → Prop) (p q : ℝ²) :
    (∃ x ∈ s(p, q), P x) ↔ P p ∨ P q := by
  constructor
  · rintro ⟨x, hx, hPx⟩
    rcases Sym2.mem_iff.1 hx with h | h
    · rw [h] at hPx
      exact Or.inl hPx
    · rw [h] at hPx
      exact Or.inr hPx
  · rintro (h | h)
    · exact ⟨p, Sym2.mem_mk_left p q, h⟩
    · exact ⟨q, Sym2.mem_mk_right p q, h⟩

/-- `S_r = {v ∈ C : φ v < r}`. -/
noncomputable def sublevelCore (A : Finset ℝ²) (φ : ℝ² → ℝ) (r : ℝ) : Finset ℝ² :=
  (core A).filter (fun v => φ v < r)

/-- `{v ∈ C : φ v > r}`. -/
noncomputable def superlevelCore (A : Finset ℝ²) (φ : ℝ² → ℝ) (r : ℝ) : Finset ℝ² :=
  (core A).filter (fun v => r < φ v)

/-- The unit pairs of `A` with `min φ < b` and `max φ > a`. -/
noncomputable def touchedEdges (A : Finset ℝ²) (φ : ℝ² → ℝ) (a b : ℝ) : Finset (Sym2 ℝ²) :=
  (unitEdges A).filter (fun e => (∃ x ∈ e, φ x < b) ∧ ∃ x ∈ e, a < φ x)

/-- The values `r` at which the pair `e` has an end below `r` and an end at or above `r`. -/
def leaveSet (φ : ℝ² → ℝ) (e : Sym2 ℝ²) : Set ℝ :=
  {r | (∃ x ∈ e, φ x < r) ∧ ∃ x ∈ e, r ≤ φ x}

theorem mem_sublevelCore (A : Finset ℝ²) (φ : ℝ² → ℝ) (r : ℝ) (v : ℝ²) :
    v ∈ sublevelCore A φ r ↔ v ∈ core A ∧ φ v < r := by
  unfold sublevelCore
  rw [Finset.mem_filter]

theorem mem_superlevelCore (A : Finset ℝ²) (φ : ℝ² → ℝ) (r : ℝ) (v : ℝ²) :
    v ∈ superlevelCore A φ r ↔ v ∈ core A ∧ r < φ v := by
  unfold superlevelCore
  rw [Finset.mem_filter]

theorem mk_mem_touchedEdges (A : Finset ℝ²) (φ : ℝ² → ℝ) (a b : ℝ) (p q : ℝ²) :
    s(p, q) ∈ touchedEdges A φ a b ↔
      (p ∈ A ∧ q ∈ A ∧ dist p q = 1) ∧ (φ p < b ∨ φ q < b) ∧ (a < φ p ∨ a < φ q) := by
  unfold touchedEdges
  simp only [Finset.mem_filter, mk_mem_unitEdges, sym2_exists_iff]

theorem leaveSet_mk (φ : ℝ² → ℝ) (p q : ℝ²) :
    leaveSet φ s(p, q) = Set.Ioc (min (φ p) (φ q)) (max (φ p) (φ q)) := by
  ext r
  simp only [leaveSet, Set.mem_ofPred_eq, sym2_exists_iff, Set.mem_Ioc, min_lt_iff, le_max_iff]

theorem measurableSet_leaveSet (φ : ℝ² → ℝ) (e : Sym2 ℝ²) : MeasurableSet (leaveSet φ e) := by
  induction e using Sym2.ind with
  | _ p q =>
    rw [leaveSet_mk]
    exact measurableSet_Ioc

theorem intervalIntegrable_leaveSet (φ : ℝ² → ℝ) (e : Sym2 ℝ²) (a b : ℝ) :
    IntervalIntegrable ((leaveSet φ e).indicator (fun _ => (1 : ℝ))) MeasureTheory.volume a b :=
  ⟨(MeasureTheory.integrable_const (1 : ℝ)).indicator (measurableSet_leaveSet φ e),
    (MeasureTheory.integrable_const (1 : ℝ)).indicator (measurableSet_leaveSet φ e)⟩

/-- A unit pair of `A` leaves `S_r` iff `r ∈ leaveSet φ e`. -/
theorem mem_edgesLeaving_sublevelCore (A : Finset ℝ²) (φ : ℝ² → ℝ) (r : ℝ) (e : Sym2 ℝ²) :
    e ∈ edgesLeaving A (sublevelCore A φ r) ↔ e ∈ unitEdges A ∧ r ∈ leaveSet φ e := by
  constructor
  · intro he
    have heU := edgesLeaving_subset A _ he
    obtain ⟨p, q, rfl, hp, hq, hpq⟩ := exists_rep_of_mem_unitEdges A e heU
    refine ⟨heU, ?_⟩
    rw [leaveSet_mk, Set.mem_Ioc, min_lt_iff, le_max_iff]
    rcases ((mk_mem_edgesLeaving A _ p q).1 he).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [mem_sublevelCore] at h1 h2
      have hqC : q ∈ core A := (mem_core A q).2 ⟨hq, p, hp, by rw [dist_comm]; exact hpq⟩
      exact ⟨Or.inl h1.2, Or.inr (not_lt.1 fun h => h2 ⟨hqC, h⟩)⟩
    · rw [mem_sublevelCore] at h1 h2
      have hpC : p ∈ core A := (mem_core A p).2 ⟨hp, q, hq, hpq⟩
      exact ⟨Or.inr h2.2, Or.inl (not_lt.1 fun h => h1 ⟨hpC, h⟩)⟩
  · rintro ⟨heU, hr⟩
    obtain ⟨p, q, rfl, hp, hq, hpq⟩ := exists_rep_of_mem_unitEdges A e heU
    have hpC : p ∈ core A := (mem_core A p).2 ⟨hp, q, hq, hpq⟩
    have hqC : q ∈ core A := (mem_core A q).2 ⟨hq, p, hp, by rw [dist_comm]; exact hpq⟩
    rw [leaveSet_mk, Set.mem_Ioc, min_lt_iff, le_max_iff] at hr
    rw [mk_mem_edgesLeaving, mem_sublevelCore, mem_sublevelCore]
    refine ⟨⟨hp, hq, hpq⟩, ?_⟩
    rcases hr with ⟨h1 | h1, h2 | h2⟩
    · exact absurd h2 (not_le.2 h1)
    · exact Or.inl ⟨⟨hpC, h1⟩, fun h => absurd h.2 (not_lt.2 h2)⟩
    · exact Or.inr ⟨fun h => absurd h.2 (not_lt.2 h2), ⟨hqC, h1⟩⟩
    · exact absurd h2 (not_le.2 h1)

/-- `∂(S_r)` is a finite sum of indicators of intervals. -/
theorem card_edgesLeaving_sublevelCore (A : Finset ℝ²) (φ : ℝ² → ℝ) (r : ℝ) :
    ((edgesLeaving A (sublevelCore A φ r)).card : ℝ) =
      ∑ e ∈ unitEdges A, (leaveSet φ e).indicator (fun _ => (1 : ℝ)) r := by
  have hset : edgesLeaving A (sublevelCore A φ r) = (unitEdges A).filter (fun e => r ∈ leaveSet φ e) := by
    ext e
    rw [mem_edgesLeaving_sublevelCore, Finset.mem_filter]
  rw [hset, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Set.indicator_apply]

/-- The integral over `[a, b]` of the indicator of `(min x y, max x y]`. -/
theorem integral_indicator_Ioc_le (x y a b : ℝ) (hab : a ≤ b) (hxy : |x - y| ≤ 1) :
    ∫ r in a..b, (Set.Ioc (min x y) (max x y)).indicator (fun _ => (1 : ℝ)) r ≤
      if (x < b ∨ y < b) ∧ (a < x ∨ a < y) then 1 else 0 := by
  rw [intervalIntegral.integral_of_le hab,
    MeasureTheory.integral_indicator_const (1 : ℝ) measurableSet_Ioc, smul_eq_mul, mul_one,
    MeasureTheory.measureReal_restrict_apply measurableSet_Ioc]
  split_ifs with h
  · have hlen : max x y - min x y ≤ 1 := by
      rcases le_total x y with hle | hle
      · rw [max_eq_right hle, min_eq_left hle]
        rw [abs_sub_comm] at hxy
        linarith [le_abs_self (y - x)]
      · rw [max_eq_left hle, min_eq_right hle]
        linarith [le_abs_self (x - y)]
    calc MeasureTheory.volume.real (Set.Ioc (min x y) (max x y) ∩ Set.Ioc a b)
        ≤ MeasureTheory.volume.real (Set.Ioc (min x y) (max x y)) :=
          MeasureTheory.measureReal_mono Set.inter_subset_left
            (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      _ = max (max x y - min x y) 0 := Real.volume_real_Ioc
      _ ≤ 1 := max_le hlen zero_le_one
  · have he : Set.Ioc (min x y) (max x y) ∩ Set.Ioc a b = ∅ := by
      ext r
      rw [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact absurd ⟨min_lt_iff.1 (lt_of_lt_of_le h1 h4), lt_max_iff.1 (lt_of_lt_of_le h3 h2)⟩ h
      · intro hr
        exact absurd hr (Set.notMem_empty r)
    rw [he, MeasureTheory.measureReal_empty]

/-- **`WALLS2:Z1`, the coarea step.** For `φ` 1-Lipschitz, `S_r = {v ∈ C : φ v < r}` and any
reals `a`, `b`: `∫_a^b ∂(S_r) dr` is at most the number of unit pairs `uv` with
`min(φ u, φ v) < b` and `max(φ u, φ v) > a`. -/
theorem coarea_sublevel (A : Finset ℝ²) (φ : ℝ² → ℝ) (hφ : LipschitzWith 1 φ) (a b : ℝ) :
    ∫ r in a..b, ((edgesLeaving A (sublevelCore A φ r)).card : ℝ) ≤
      ((touchedEdges A φ a b).card : ℝ) := by
  rcases le_or_gt a b with hab | hab
  · simp only [card_edgesLeaving_sublevelCore]
    rw [intervalIntegral.integral_finsetSum (fun e _ => intervalIntegrable_leaveSet φ e a b)]
    unfold touchedEdges
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum (fun e he => ?_)
    obtain ⟨p, q, rfl, -, -, hpq⟩ := exists_rep_of_mem_unitEdges A e he
    rw [leaveSet_mk]
    simp only [sym2_exists_iff]
    have hlip : |φ p - φ q| ≤ 1 := by
      have h := hφ.dist_le_mul p q
      rw [NNReal.coe_one, one_mul, hpq, Real.dist_eq] at h
      exact h
    exact integral_indicator_Ioc_le (φ p) (φ q) a b hab hlip
  · rw [intervalIntegral.integral_symm b a]
    have h0 : 0 ≤ ∫ r in b..a, ((edgesLeaving A (sublevelCore A φ r)).card : ℝ) :=
      intervalIntegral.integral_nonneg hab.le (fun r _ => Nat.cast_nonneg _)
    have h1 : (0 : ℝ) ≤ ((touchedEdges A φ a b).card : ℝ) := Nat.cast_nonneg _
    linarith

/-- `{v ∈ C : φ v > r}` is `{v ∈ C : -φ v < -r}`. -/
theorem superlevelCore_eq (A : Finset ℝ²) (φ : ℝ² → ℝ) (r : ℝ) :
    superlevelCore A φ r = sublevelCore A (fun x => -φ x) (-r) := by
  ext v
  rw [mem_superlevelCore, mem_sublevelCore, neg_lt_neg_iff]

/-- The pairs touched by `-φ` on `(-b, -a)` are those touched by `φ` on `(a, b)`. -/
theorem touchedEdges_neg (A : Finset ℝ²) (φ : ℝ² → ℝ) (a b : ℝ) :
    touchedEdges A (fun x => -φ x) (-b) (-a) = touchedEdges A φ a b := by
  ext e
  unfold touchedEdges
  rw [Finset.mem_filter, Finset.mem_filter]
  refine and_congr_right (fun _ => ?_)
  constructor
  · rintro ⟨⟨x, hx, h1⟩, ⟨y, hy, h2⟩⟩
    exact ⟨⟨y, hy, neg_lt_neg_iff.1 h2⟩, ⟨x, hx, neg_lt_neg_iff.1 h1⟩⟩
  · rintro ⟨⟨x, hx, h1⟩, ⟨y, hy, h2⟩⟩
    exact ⟨⟨y, hy, neg_lt_neg_iff.2 h2⟩, ⟨x, hx, neg_lt_neg_iff.2 h1⟩⟩

/-- **`WALLS2:Z1`, second sentence.** The same bound for `S'_r = {v ∈ C : φ v > r}`. -/
theorem coarea_superlevel (A : Finset ℝ²) (φ : ℝ² → ℝ) (hφ : LipschitzWith 1 φ) (a b : ℝ) :
    ∫ r in a..b, ((edgesLeaving A (superlevelCore A φ r)).card : ℝ) ≤
      ((touchedEdges A φ a b).card : ℝ) := by
  have hneg : LipschitzWith 1 (fun x => -φ x) := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [dist_neg_neg]
    exact hφ.dist_le_mul x y
  have key := coarea_sublevel A (fun x => -φ x) hneg (-b) (-a)
  rw [touchedEdges_neg] at key
  have hcomp : (∫ r in a..b, ((edgesLeaving A (sublevelCore A (fun x => -φ x) (-r))).card : ℝ)) =
      ∫ s in -b..-a, ((edgesLeaving A (sublevelCore A (fun x => -φ x) s)).card : ℝ) :=
    intervalIntegral.integral_comp_neg
      (f := fun s => ((edgesLeaving A (sublevelCore A (fun x => -φ x) s)).card : ℝ))
  simp only [superlevelCore_eq]
  rw [hcomp]
  exact key

theorem card_touchedEdges_le (A : Finset ℝ²) (φ : ℝ² → ℝ) (a b : ℝ) :
    (touchedEdges A φ a b).card ≤ (unitEdges A).card :=
  Finset.card_le_card (Finset.filter_subset _ _)

/-- `∫_a^b ∂(S_r) dr` is at most the number of unit pairs of `A`. -/
theorem coarea_sublevel_le_card (A : Finset ℝ²) (φ : ℝ² → ℝ) (hφ : LipschitzWith 1 φ)
    (a b : ℝ) :
    ∫ r in a..b, ((edgesLeaving A (sublevelCore A φ r)).card : ℝ) ≤ ((unitEdges A).card : ℝ) :=
  (coarea_sublevel A φ hφ a b).trans (by exact_mod_cast card_touchedEdges_le A φ a b)

end Erdos99Lean
