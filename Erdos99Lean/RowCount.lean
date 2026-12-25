module

public import Erdos99Lean.PCBPlus
public import Erdos99Lean.OuterPockets

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3 push 15: the Factory's row count (H8) in our definitions, and the count `L + X ≤ 2|Δ|`

Workspace file `data/erdos-99/lean/Erdos99Lean/RowCount.lean` (stage 3, push 15, 2026-12-06).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

No new mathematics is claimed here.

* **The row count H8** is the Factory Droid team's (`factory-ahmet-demirbas/erdos99-reduction`,
  commit `6ac62e9`, Apache-2.0): `E99.SkeletonMain.skeleton_rowCount`
  (`SkeletonChain/SkeletonMain.lean` line 73, their experiment E-27; proved in their E-39's
  `PointwiseStress.lean` and E-27's `SkeletonEHyp.lean`, `SkeletonGlue.lean`, on N. Stewart's
  theorems `stress_sign` and `secondOrder_extension`, copied by them from his Erdos-99-Partial,
  Apache-2.0, per their `NOTICE`). The prose source of the strict stress behind it is their E-05
  Theorem 2 (`logs/E-05.md` line 46). The fifteen modules are vendored unchanged in
  `data/erdos-99/lean/vendor/factory/` with their LICENSE and NOTICE.
* **The count `L + X ≤ 2|Δ|`** is also theirs: in prose their E-03 C4 (`logs/E-03.md` line 110, the
  locking defect `2b - L - σ ≥ 2(b - t) ≥ 0`, where the row count is used) and E-02 C10; in Lean
  their E-28 `face_excess_skeleton_of_row_count` (`Σ_f (|∂f| - 4) + 4 ≤ 2t` over all faces; their
  write-up, appendix Theorems 2.5.5 (d) and 2.5.7; the E-28 files are not in the clone we hold and
  are not compiled by us), and the step `h1` inside `lockingDefect_nonneg_of_rowCount`
  (`Reduction/Core04.lean` line 5668, not vendored). Their E-30 has it with its exact defect
  (`logs/E-30.md` line 15, the budget `Σ_F (j_F - 4) + b = 2k + 2 - 2s`, with `b` the outer walk,
  `k` the diametral pairs and `s ≥ 1` the dimension of the stresses; our saved copy
  `data/erdos-99/scratch/g3/fam/outside/fac_E-30.md`), and its Proposition 7 (b) (line 155:
  `2D ≤ per(conv S) ≤ b ≤ 2k + 2 - 2s - Σ_F (j_F - 4)`, hence `k ≥ D + s - 1`) is the last theorem
  below. The G2 board's expert RIGIDITY restated the count
  (`data/erdos-99/g2/board/B_RIGIDITY.md` §2.2). Here it is derived again, in our vocabulary, from
  their H8 and our own Euler inequality in edge-sides.
* **The bridge** between their `IsContactMinimal` and our `IsLexMinimalOptimum` is push 1's
  `isLexMinimalOptimum_iff_isContactMinimal`, with `core_eq_skeleton` (`Bridge.lean`).
* **Euler's inequality in edge-sides with components** is `plane_unit_count_sides` (`Sides.lean`,
  on the Factory's plane-graph layer); `ellOut`, `excessB`, `numUnitComps` are `Sides.lean`'s;
  `two_mul_diam_le_ellOut` is `OuterPockets.lean`'s.
* What is ours: the definition `diamEdges`, the identifications of the counts, the statements
  below and their short proofs.

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `G2BOARD:S-C9` (NOT REVIEWED), **the count only** (its first clause, `L + X ≤ 2|Δ|`):
  `IsLexMinimalOptimum.ellOut_add_excessB_le`, for every lex-minimal optimum, with `L = ellOut (core A)`
  (the edge-side length of the outer face of the unit graph on the core), `X = excessB (core A)`
  (the sum over its bounded faces of length minus 4) and `|Δ| = (diamEdges A).card` (unordered
  diametral pairs). The row's corollary (the bound on thin chords with short-walk ends) is NOT here.
* The Factory's H8 has no registry row yet (the report `data/erdos-99/lean/ROWCOUNT.md` drafts a
  QUOTED row): `IsLexMinimalOptimum.rowCount` is H8 in our definitions.
* `DEFECTS:D1` (ii) (CONFIRMED), the inequality `2|U| + 4c + L + X ≤ 4|C|` only, for the whole core
  of any set of minimum distance at least 1 with no unit triangle: `core_euler_sides`. The row
  states an equality per component; the other direction is not here.

## Definitions, in plain words

* `diamEdges A`: the diametral pairs of `A` as unordered pairs `s(p, q)` (`p, q ∈ A` at distance
  `diam A`). `unitEdges A` (`Counts.lean`) is the same for distance 1.

## Theorems, in plain words

The first check: the hypothesis of `E99.SkeletonMain.skeleton_rowCount` is
`E99.ContactMinimal.IsContactMinimal n A`, the constant push 1 bridged (the statement of
`IsLexMinimalOptimum.skeleton_rowCount` type-checks with the name written in full).

* `IsLexMinimalOptimum.skeleton_rowCount`: **the Factory's H8 for a lex-minimal optimum with
  `3 ≤ n`, in their words:** `2 |S| ≤ m + t + 2`, where `S` is their skeleton of `A`, `m` the
  number of unordered unit pairs of `S` and `t` the number of unordered pairs of distinct points of
  `S` at distance `diam S`.
* `mk_mem_diamEdges`, `mk_mem_factory_diamPairs`: membership in `diamEdges A` and in the Factory's
  `Erdos99.diamPairs X`.
* `factory_unitEdges_core`: the Factory's unit pairs of the core are the unit pairs of `A` (every
  unit pair of `A` has both ends in the core). No hypothesis on `A`.
* `diam_core`, `factory_diamPairs_core`: in a lex-minimal optimum the core has the diameter of `A`,
  and the Factory's diametral pairs of the core are the diametral pairs of `A` (every diametral
  point is a core point: `diamPoints_subset_core`).
* `edgesWithin_core`, `numUnitPairs_eq_two_mul`, `numDiamPairs_eq_two_mul`: the unit pairs inside
  the core are all unit pairs; the ordered counts of `Defs.lean` are twice the unordered ones (for
  diametral pairs when `diam A > 0`).
* `IsLexMinimalOptimum.rowCount`: **H8 in our definitions**, `3 ≤ n`:
  `2 |C| ≤ |U| + |Δ| + 2`, with `C = core A`, `U = unitEdges A`, `Δ = diamEdges A`.
* `IsLexMinimalOptimum.rowCount_all`: the same with no size bound (below 3 the size is 2 and the
  count reads `4 ≤ 1 + 1 + 2`).
* `IsLexMinimalOptimum.rowCount_ordered`: in the ordered counts of `Defs.lean`:
  `4 |C| ≤ numUnitPairs A + numDiamPairs A + 4`.
* `core_euler_sides`: for a set of minimum distance at least 1 with no unit triangle,
  `2 |U| + 4 c + L + X ≤ 4 |C|`, with `c = numUnitComps (core A)` the number of components of the
  unit graph on the core. No optimality.
* `IsLexMinimalOptimum.comps_ellOut_add_excessB_le`: `4 c + L + X ≤ 2 |Δ| + 4`.
* `IsLexMinimalOptimum.ellOut_add_excessB_le`: **`L + X ≤ 2 |Δ|`** (`G2BOARD:S-C9`'s count).
* `IsLexMinimalOptimum.ellOut_add_excessB_le_numDiamPairs`: `L + X ≤ numDiamPairs A` (ordered).
* `IsLexMinimalOptimum.ellOut_le`: `L ≤ 2 |Δ|` (the face excess is at least 0).
* `IsLexMinimalOptimum.diam_le_card_diamEdges`: `diam A ≤ |Δ|` (from `2 diam A ≤ L`,
  `OuterPockets.lean`). The Factory's E-30 Proposition 7 (b) (`k ≥ D + s - 1`); RIGIDITY noted it
  too (§2.2). It has no registry row.

## Proofs

The bridge is one substitution of push 1's equivalence into the Factory's theorem. Their skeleton
is our core; their unit pairs of the core are ours of `A`; their diametral pairs of the core are
ours of `A` because diametral points are core points and `diam A ≥ 1 > 0`. Euler's inequality for
the unit graph on the core, `2|U| + 4c + L + X ≤ 4|C|`, and H8, `4|C| ≤ 2|U| + 2|Δ| + 4`, add up to
`4c + L + X ≤ 2|Δ| + 4`, and `c ≥ 1`.

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private. Names of the Factory
are always written in full; nothing of theirs is opened.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### 1. The bridge: the Factory's H8 for a lex-minimal optimum -/

/-- **The Factory's row count H8 for a lex-minimal optimum with at least three points, in their
words** (`E99.SkeletonMain.skeleton_rowCount`, through push 1's bridge): `2 |S| ≤ m + t + 2` for
their skeleton `S`, its unordered unit pairs and its unordered diametral pairs. -/
theorem IsLexMinimalOptimum.skeleton_rowCount {n : ℕ} {A : Finset ℝ²}
    (hA : IsLexMinimalOptimum n A) (hn : 3 ≤ n) :
    2 * (E99.Skeleton.skeleton A).card ≤
      (Erdos99.unitEdges (E99.Skeleton.skeleton A)).card +
        (Erdos99.diamPairs (E99.Skeleton.skeleton A)).card + 2 :=
  E99.SkeletonMain.skeleton_rowCount (n := n) (A := A)
    ((isLexMinimalOptimum_iff_isContactMinimal n A).1 hA :
      E99.ContactMinimal.IsContactMinimal n A) hn

/- ### 2. The counts in our definitions -/

/-- The diametral pairs of `A` as unordered pairs. -/
noncomputable def diamEdges (A : Finset ℝ²) : Finset (Sym2 ℝ²) :=
  (diamPairs A).image (fun z => s(z.1, z.2))

theorem mk_mem_diamEdges (A : Finset ℝ²) (p q : ℝ²) :
    s(p, q) ∈ diamEdges A ↔ p ∈ A ∧ q ∈ A ∧ dist p q = Metric.diam (A : Set ℝ²) := by
  unfold diamEdges
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, hzpq⟩
    have hz' := (mem_diamPairs A z.1 z.2).1 hz
    rcases Sym2.eq_iff.mp hzpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
      exact hz'
    · rw [← h1, ← h2]
      exact ⟨hz'.2.1, hz'.1, by rw [dist_comm]; exact hz'.2.2⟩
  · intro h
    exact ⟨(p, q), (mem_diamPairs A p q).2 h, rfl⟩

/-- Membership in the Factory's `Erdos99.diamPairs X`: the unordered pairs of distinct points of
`X` at distance `diam X`. -/
theorem mk_mem_factory_diamPairs (X : Finset ℝ²) (p q : ℝ²) :
    s(p, q) ∈ Erdos99.diamPairs X ↔
      p ∈ X ∧ q ∈ X ∧ p ≠ q ∧ dist p q = Metric.diam (X : Set ℝ²) := by
  unfold Erdos99.diamPairs Erdos99.diam
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, hzpq⟩
    obtain ⟨hz1, hz2, hz3⟩ := Finset.mem_filter.1 hz
    obtain ⟨hz4, hz5⟩ := Finset.mem_product.1 hz1
    rcases Sym2.eq_iff.mp hzpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
      exact ⟨hz4, hz5, hz2, hz3⟩
    · rw [← h1, ← h2]
      exact ⟨hz5, hz4, fun h => hz2 h.symm, by rw [dist_comm]; exact hz3⟩
  · rintro ⟨hp, hq, hne, hd⟩
    exact ⟨(p, q), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hne, hd⟩, rfl⟩

/-- The Factory's unit pairs of the core are the unit pairs of `A` (no hypothesis on `A`). -/
theorem factory_unitEdges_core (A : Finset ℝ²) : Erdos99.unitEdges (core A) = unitEdges A := by
  rw [← unitEdges_eq_factory]
  ext e
  induction e using Sym2.ind with
  | _ p q =>
    rw [mk_mem_unitEdges, mk_mem_unitEdges, mem_core, mem_core]
    constructor
    · rintro ⟨⟨hp, -⟩, ⟨hq, -⟩, hd⟩
      exact ⟨hp, hq, hd⟩
    · rintro ⟨hp, hq, hd⟩
      exact ⟨⟨hp, q, hq, hd⟩, ⟨hq, p, hp, by rw [dist_comm]; exact hd⟩, hd⟩

/-- In a lex-minimal optimum the core has the diameter of `A`. -/
theorem diam_core {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A) :
    Metric.diam (core A : Set ℝ²) = Metric.diam (A : Set ℝ²) := by
  apply le_antisymm
  · exact Metric.diam_mono (Finset.coe_subset.2 (core_subset A)) A.finite_toSet.isBounded
  · obtain ⟨p0, hp0, -⟩ := hA.1.1.2.1.2
    obtain ⟨p, hp, q, hq, hd⟩ := exists_dist_eq_diam A ⟨p0, hp0⟩
    have hsub := diamPoints_subset_core n A hA
    have hpC : p ∈ core A := hsub ((mem_diamPoints A p).2 ⟨hp, q, hq, hd⟩)
    have hqC : q ∈ core A :=
      hsub ((mem_diamPoints A q).2 ⟨hq, p, hp, by rw [dist_comm]; exact hd⟩)
    rw [← hd]
    exact dist_le_diam (core A) p q hpC hqC

/-- In a lex-minimal optimum the Factory's diametral pairs of the core are the diametral pairs of
`A`. -/
theorem factory_diamPairs_core {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A) :
    Erdos99.diamPairs (core A) = diamEdges A := by
  have hsub := diamPoints_subset_core n A hA
  have hD : 1 ≤ Metric.diam (A : Set ℝ²) := one_le_diam A hA.1.1.2.1
  ext e
  induction e using Sym2.ind with
  | _ p q =>
    rw [mk_mem_factory_diamPairs, mk_mem_diamEdges, diam_core hA]
    constructor
    · rintro ⟨hp, hq, -, hd⟩
      exact ⟨core_subset A hp, core_subset A hq, hd⟩
    · rintro ⟨hp, hq, hd⟩
      refine ⟨hsub ((mem_diamPoints A p).2 ⟨hp, q, hq, hd⟩),
        hsub ((mem_diamPoints A q).2 ⟨hq, p, hp, by rw [dist_comm]; exact hd⟩), ?_, hd⟩
      intro hpq
      rw [hpq, dist_self] at hd
      linarith

/-- The unit pairs of `A` inside the core are all the unit pairs of `A`. -/
theorem edgesWithin_core (A : Finset ℝ²) : edgesWithin A (core A) = unitEdges A := by
  ext e
  induction e using Sym2.ind with
  | _ p q =>
    rw [mk_mem_edgesWithin, mk_mem_unitEdges, mem_core, mem_core]
    constructor
    · intro h
      exact h.1
    · intro h
      exact ⟨h, ⟨h.1, q, h.2.1, h.2.2⟩, ⟨h.2.1, p, h.1, by rw [dist_comm]; exact h.2.2⟩⟩

/-- The number of ordered unit pairs is twice the number of unordered unit pairs. -/
theorem numUnitPairs_eq_two_mul (A : Finset ℝ²) : numUnitPairs A = 2 * (unitEdges A).card := by
  have h := card_pairsWithin A A
  have h1 : pairsWithin A A = unitPairs A := by
    unfold pairsWithin
    exact Finset.filter_true_of_mem (fun z hz =>
      ⟨((mem_unitPairs A z.1 z.2).1 hz).1, ((mem_unitPairs A z.1 z.2).1 hz).2.1⟩)
  have h2 : edgesWithin A A = unitEdges A := by
    ext e
    induction e using Sym2.ind with
    | _ p q =>
      rw [mk_mem_edgesWithin, mk_mem_unitEdges]
      exact ⟨fun h => h.1, fun h => ⟨h, h.1, h.2.1⟩⟩
  rw [h1, h2] at h
  exact h

/-- When `diam A > 0`, the number of ordered diametral pairs is twice the number of unordered
diametral pairs. -/
theorem numDiamPairs_eq_two_mul (A : Finset ℝ²) (hD : 0 < Metric.diam (A : Set ℝ²)) :
    numDiamPairs A = 2 * (diamEdges A).card := by
  have hmaps : ∀ z ∈ diamPairs A, s(z.1, z.2) ∈ diamEdges A := by
    intro z hz
    exact (mk_mem_diamEdges A z.1 z.2).2 ((mem_diamPairs A z.1 z.2).1 hz)
  have hcount := Finset.card_eq_sum_card_fiberwise
    (f := fun z : ℝ² × ℝ² => s(z.1, z.2)) (s := diamPairs A) (t := diamEdges A) hmaps
  unfold numDiamPairs
  rw [hcount, Finset.sum_const_nat (m := 2), mul_comm]
  intro e he
  induction e using Sym2.ind with
  | _ p q =>
    obtain ⟨hp, hq, hd⟩ := (mk_mem_diamEdges A p q).1 he
    have hne : p ≠ q := by
      intro hEq
      rw [hEq, dist_self] at hd
      linarith
    rw [Finset.card_eq_two]
    refine ⟨(p, q), (q, p), fun hEq => hne (Prod.mk.inj hEq).1, ?_⟩
    ext z
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hz⟩
      have hz' : s(z.1, z.2) = s(p, q) := hz
      rcases Sym2.eq_iff.mp hz' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Prod.ext h1 h2)
    · rintro (hz | hz)
      · rw [hz]
        exact ⟨(mem_diamPairs A p q).2 ⟨hp, hq, hd⟩, rfl⟩
      · rw [hz]
        exact ⟨(mem_diamPairs A q p).2 ⟨hq, hp, by rw [dist_comm]; exact hd⟩, Sym2.eq_swap⟩

/- ### 3. H8 in our definitions -/

/-- **The row count H8 in our definitions** (lex-minimal optima with at least three points):
`2 |C| ≤ |U| + |Δ| + 2`, with `C` the core, `U` the unordered unit pairs and `Δ` the unordered
diametral pairs of `A`. -/
theorem IsLexMinimalOptimum.rowCount {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A)
    (hn : 3 ≤ n) : 2 * (core A).card ≤ (unitEdges A).card + (diamEdges A).card + 2 := by
  have h := hA.skeleton_rowCount hn
  rw [← core_eq_skeleton, factory_unitEdges_core, factory_diamPairs_core hA] at h
  exact h

/-- **The row count with no size bound.** A lex-minimal optimum of size below 3 has two points, and
the count reads `4 ≤ 1 + 1 + 2`. -/
theorem IsLexMinimalOptimum.rowCount_all {n : ℕ} {A : Finset ℝ²}
    (hA : IsLexMinimalOptimum n A) :
    2 * (core A).card ≤ (unitEdges A).card + (diamEdges A).card + 2 := by
  by_cases hn : 3 ≤ n
  · exact hA.rowCount hn
  · have hc : A.card = n := hA.1.1.1
    have h1 : (core A).card ≤ A.card := card_core_le A
    obtain ⟨p, hp, q, hq, hd⟩ := hA.1.1.2.1.2
    have hU : 0 < (unitEdges A).card :=
      Finset.card_pos.2 ⟨s(p, q), (mk_mem_unitEdges A p q).2 ⟨hp, hq, hd⟩⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_dist_eq_diam A ⟨p, hp⟩
    have hΔ : 0 < (diamEdges A).card :=
      Finset.card_pos.2 ⟨s(x, y), (mk_mem_diamEdges A x y).2 ⟨hx, hy, hxy⟩⟩
    omega

/-- The row count in the ordered counts of `Defs.lean`:
`4 |C| ≤ numUnitPairs A + numDiamPairs A + 4`. -/
theorem IsLexMinimalOptimum.rowCount_ordered {n : ℕ} {A : Finset ℝ²}
    (hA : IsLexMinimalOptimum n A) :
    4 * (core A).card ≤ numUnitPairs A + numDiamPairs A + 4 := by
  have h := hA.rowCount_all
  have h1 := numUnitPairs_eq_two_mul A
  have h2 := numDiamPairs_eq_two_mul A (lt_of_lt_of_le one_pos (one_le_diam A hA.1.1.2.1))
  omega

/- ### 4. Euler in edge-sides for the whole core, and the count `L + X ≤ 2|Δ|` -/

/-- **Euler's inequality in edge-sides for the unit graph on the core** of a set of minimum
distance at least 1 with no unit triangle: `2 |U| + 4 c + L + X ≤ 4 |C|`, with `c` the number of
components, `L = ellOut (core A)` the edge-side length of the outer face and
`X = excessB (core A)` the sum over the bounded faces of length minus 4. No optimality. -/
theorem core_euler_sides {A : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) :
    2 * ((unitEdges A).card : ℤ) + 4 * (numUnitComps (core A) : ℤ) + (ellOut (core A) : ℤ) +
      excessB (core A) ≤ 4 * ((core A).card : ℤ) := by
  have hSA : core A ⊆ A := core_subset A
  have hS : Erdos99.IsSeparated (core A) := isSeparated_of_subset hsep hSA
  have hFs : ∀ f ∈ boundedFaces (core A),
      f ∈ unitFaces (core A) ∧ f ≠ outerFace (core A) := by
    intro f hf
    have hf' := (mem_boundedFaces (core A) hS f).1 hf
    exact ⟨hf'.1, fun h => (outerFace_spec (core A) hS).2 (h ▸ hf'.2)⟩
  have h := plane_unit_count_sides (Erdos99.cVerts (core A)) (Erdos99.cVerts_sep hS)
    (Erdos99.cVerts_tri (not_hasUnitTriangle_of_subset htf hSA)) (outerFace (core A))
    (outerFace_spec (core A) hS).1 (boundedFaces (core A)) hFs
  have hE : ((EstablishedExternalResults.unitPairs (Erdos99.cVerts (core A))).card : ℤ) =
      (edgesWithin A (core A)).card := by
    exact_mod_cast card_cUnitEdges_eq_edgesWithin A (core A) hSA
  have hV : ((Erdos99.cVerts (core A)).card : ℤ) = (core A).card := by
    exact_mod_cast cVerts_card (core A)
  rw [hE, hV, edgesWithin_core] at h
  exact h

/-- **The count with components** (every lex-minimal optimum): `4 c + L + X ≤ 2 |Δ| + 4`. -/
theorem IsLexMinimalOptimum.comps_ellOut_add_excessB_le {n : ℕ} {A : Finset ℝ²}
    (hA : IsLexMinimalOptimum n A) :
    4 * (numUnitComps (core A) : ℤ) + (ellOut (core A) : ℤ) + excessB (core A) ≤
      2 * ((diamEdges A).card : ℤ) + 4 := by
  have h1 := core_euler_sides hA.1.1.sep hA.1.2.1
  have h2 : (2 : ℤ) * ((core A).card : ℤ) ≤
      ((unitEdges A).card : ℤ) + ((diamEdges A).card : ℤ) + 2 := by
    exact_mod_cast hA.rowCount_all
  linarith

/-- **`G2BOARD:S-C9`'s count, `L + X ≤ 2 |Δ|`** (every lex-minimal optimum): the edge-side length
of the outer face of the unit graph on the core plus the face excess of its bounded faces is at
most twice the number of unordered diametral pairs. The Factory's (E-03 C4, E-28), derived here
from their H8 and Euler's inequality. -/
theorem IsLexMinimalOptimum.ellOut_add_excessB_le {n : ℕ} {A : Finset ℝ²}
    (hA : IsLexMinimalOptimum n A) :
    (ellOut (core A) : ℤ) + excessB (core A) ≤ 2 * ((diamEdges A).card : ℤ) := by
  have h := hA.comps_ellOut_add_excessB_le
  have hc : (1 : ℤ) ≤ numUnitComps (core A) := by
    exact_mod_cast numUnitComps_pos (core_nonempty A hA.1.1.2.1)
  linarith

/-- The count against the ordered diametral pairs of `Defs.lean`: `L + X ≤ numDiamPairs A`. -/
theorem IsLexMinimalOptimum.ellOut_add_excessB_le_numDiamPairs {n : ℕ} {A : Finset ℝ²}
    (hA : IsLexMinimalOptimum n A) :
    (ellOut (core A) : ℤ) + excessB (core A) ≤ (numDiamPairs A : ℤ) := by
  have h := hA.ellOut_add_excessB_le
  have h2 : (numDiamPairs A : ℤ) = 2 * ((diamEdges A).card : ℤ) := by
    exact_mod_cast numDiamPairs_eq_two_mul A
      (lt_of_lt_of_le one_pos (one_le_diam A hA.1.1.2.1))
  linarith

/-- The outer walk alone: `L ≤ 2 |Δ|` (the face excess is at least 0). -/
theorem IsLexMinimalOptimum.ellOut_le {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A) :
    ellOut (core A) ≤ 2 * (diamEdges A).card := by
  have h := hA.ellOut_add_excessB_le
  have hB := excessB_nonneg hA.1.1.sep hA.1.2.1 (core_subset A)
  have h3 : (ellOut (core A) : ℤ) ≤ 2 * ((diamEdges A).card : ℤ) := by linarith
  exact_mod_cast h3

/-- **A lex-minimal optimum has at least `diam A` diametral pairs** (unordered), from
`2 diam A ≤ L` (`OuterPockets.lean`) and `L ≤ 2 |Δ|`. -/
theorem IsLexMinimalOptimum.diam_le_card_diamEdges {n : ℕ} {A : Finset ℝ²}
    (hA : IsLexMinimalOptimum n A) :
    Metric.diam (A : Set ℝ²) ≤ ((diamEdges A).card : ℝ) := by
  have h1 := hA.two_mul_diam_le_ellOut
  have h2 : (ellOut (core A) : ℝ) ≤ 2 * ((diamEdges A).card : ℝ) := by
    exact_mod_cast hA.ellOut_le
  linarith

end Erdos99Lean
