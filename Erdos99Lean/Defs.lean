module

public import Erdos99Lean.PlaneStatement
public import Mathlib

@[expose] public section

/-!
# Erdős 99 in Lean, Tier 1: the definitions

Workspace file `data/erdos-99/lean/Erdos99Lean/Defs.lean` (pilot, 2026-12-03).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `CHORDS:C1`, first half only: if a triangle-free optimal n-set exists, a minimal optimum exists
  (`exists_isMinimalOptimum`). The second half (a minimal optimum is in normal form) is NOT here.
* `SCOPE_G3o:§1.1`, the existence sentence only: a lex-minimal optimum exists whenever a
  triangle-free optimal n-set exists (`exists_isLexMinimalOptimum`).
* The definitions behind `G2:§2 case split`, `CHORDS:C2` and the T36 split (used by `Split.lean`).

## Definitions, in plain words

Throughout, `ℝ²` is formal-conjectures' notation for `EuclideanSpace ℝ (Fin 2)`, and the two
predicates `Erdos99.HasMinDist1` and `Erdos99.FormsEquilateralTriangle` are formal-conjectures' own.

* `IsOptimal n A`: `A` has `n` points, minimum distance exactly 1, and its diameter is least among
  all `n`-point sets of minimum distance exactly 1. These are word for word the three hypotheses on
  `A` in `Erdos99.erdos_99`.
* `HasUnitTriangle A`: three points of `A` are pairwise at distance 1. Word for word the conclusion
  of `Erdos99.erdos_99`. `TriangleFree A` is its negation.
* `unitPairs A`: the ordered pairs `(p, q)` of points of `A` with `dist p q = 1`. The set is
  symmetric and misses the diagonal (`swap_mem_unitPairs`, `ne_of_mem_unitPairs`), so its size
  `numUnitPairs A` is twice the number of unordered unit pairs (a remark: that count identity is
  not a theorem of this file).
* `core A`: the points of `A` that lie in at least one unit pair. `rattlers A` is the rest.
* `diamPairs A`, `numDiamPairs A`, `diamPoints A`: the same three notions with distance
  `Metric.diam A` in place of 1 (diametral pairs, their number, the set T of diametral points).
* `IsMinimalOptimum n A`: a triangle-free optimal n-set with the fewest unit pairs among all
  triangle-free optimal n-sets (`g2/CHORDS.md`, hypothesis (M)).
* `IsLexMinimalOptimum n A`: a minimal optimum with the fewest diametral pairs among all minimal
  optima of the same size (`g3/SCOPE_G3o.md` §1.1).

## Theorems, in plain words

* `erdos_99_iff_isOptimal`: the formal-conjectures statement of Erdős 99 says exactly: for all large
  `n`, every optimal n-set has a unit triangle.
* `isOptimal_iff`: `IsOptimal n A` unfolded: `n` points, minimum distance exactly 1, and
  `diam A ≤ diam B` for every `n`-point set `B` of minimum distance exactly 1.
* `mem_unitPairs`, `mem_core`, `mem_rattlers`, `mem_diamPairs`, `mem_diamPoints`: membership.
* `core_subset`, `diamPoints_subset`, `card_core_le`: the core and the set of diametral points are
  subsets of `A`, so `|C(A)| ≤ |A|`.
* `swap_mem_unitPairs`, `ne_of_mem_unitPairs`: the set of ordered unit pairs is symmetric and
  misses the diagonal.
* `mem_core_iff_exists_unitPair`: the core is the set of first entries of unit pairs.
* `dist_le_diam`: two points of a finite set are at most its diameter apart.
* `exists_dist_eq_diam`: in a non-empty finite set some pair of points realizes the diameter.
* `one_le_diam`, `two_le_card`, `numUnitPairs_pos`, `core_nonempty`: a set of minimum distance
  exactly 1 has diameter at least 1, at least 2 points, a unit pair and a non-empty core.
* `exists_isMinimalOptimum`: if a triangle-free optimal n-set exists, a minimal optimum exists.
* `exists_isLexMinimalOptimum`: if a triangle-free optimal n-set exists, a lex-minimal optimum
  exists.
* `IsMinimalOptimum.isOptimal`, `IsMinimalOptimum.triangleFree`,
  `IsLexMinimalOptimum.isMinimalOptimum`: the forgetful maps.

Dialect: the site checker's (`context/checker-rules.md`). `open scoped Classical`, never
`open Classical`: with the namespace open, Lean prints the axiom `Classical.choice` as `choice`,
and the site's axiom check would reject the file.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/-- `A` is an optimal `n`-set: `n` points, minimum distance exactly 1, least diameter among all
such sets. The three conjuncts are the three hypotheses on `A` in `Erdos99.erdos_99`. -/
def IsOptimal (n : ℕ) (A : Finset ℝ²) : Prop :=
  A.card = n ∧ Erdos99.HasMinDist1 A ∧
    IsMinOn (fun B : Finset ℝ² => Metric.diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = n ∧ Erdos99.HasMinDist1 B} A

/-- `A` contains three points pairwise at distance 1 (the conclusion of `Erdos99.erdos_99`). -/
def HasUnitTriangle (A : Finset ℝ²) : Prop :=
  ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, Erdos99.FormsEquilateralTriangle p q r

/-- `A` contains no three points pairwise at distance 1. -/
def TriangleFree (A : Finset ℝ²) : Prop := ¬ HasUnitTriangle A

/-- The ordered unit pairs of `A`. -/
noncomputable def unitPairs (A : Finset ℝ²) : Finset (ℝ² × ℝ²) :=
  (A ×ˢ A).filter (fun pq => dist pq.1 pq.2 = 1)

/-- The number of ordered unit pairs of `A`. -/
noncomputable def numUnitPairs (A : Finset ℝ²) : ℕ := (unitPairs A).card

/-- The core `C(A)`: the points of `A` in at least one unit pair. -/
noncomputable def core (A : Finset ℝ²) : Finset ℝ² :=
  A.filter (fun p => ∃ q ∈ A, dist p q = 1)

/-- The rattlers: the points of `A` in no unit pair. -/
noncomputable def rattlers (A : Finset ℝ²) : Finset ℝ² := A \ core A

/-- The ordered diametral pairs of `A`. -/
noncomputable def diamPairs (A : Finset ℝ²) : Finset (ℝ² × ℝ²) :=
  (A ×ˢ A).filter (fun pq => dist pq.1 pq.2 = Metric.diam (A : Set ℝ²))

/-- The number of ordered diametral pairs of `A`. -/
noncomputable def numDiamPairs (A : Finset ℝ²) : ℕ := (diamPairs A).card

/-- The diametral points `T(A)`: the points of `A` in at least one diametral pair. -/
noncomputable def diamPoints (A : Finset ℝ²) : Finset ℝ² :=
  A.filter (fun p => ∃ q ∈ A, dist p q = Metric.diam (A : Set ℝ²))

/-- A minimal optimum: a triangle-free optimal `n`-set with the fewest unit pairs among all
triangle-free optimal `n`-sets. -/
def IsMinimalOptimum (n : ℕ) (A : Finset ℝ²) : Prop :=
  IsOptimal n A ∧ TriangleFree A ∧
    ∀ B : Finset ℝ², IsOptimal n B → TriangleFree B → numUnitPairs A ≤ numUnitPairs B

/-- A lex-minimal optimum: a minimal optimum with the fewest diametral pairs among all minimal
optima of the same size. -/
def IsLexMinimalOptimum (n : ℕ) (A : Finset ℝ²) : Prop :=
  IsMinimalOptimum n A ∧
    ∀ B : Finset ℝ², IsMinimalOptimum n B → numDiamPairs A ≤ numDiamPairs B

/- ### The link to formal-conjectures' statement -/

/-- Erdős 99, as stated in formal-conjectures, says exactly: for all large `n`, every optimal
`n`-set has a unit triangle. -/
theorem erdos_99_iff_isOptimal :
    Erdos99.Statement ↔
      ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ², IsOptimal n A → HasUnitTriangle A := by
  constructor
  · intro h
    filter_upwards [h] with n hn A hA
    exact hn A hA.1 hA.2.1 hA.2.2
  · intro h
    filter_upwards [h] with n hn A h1 h2 h3
    exact hn A ⟨h1, h2, h3⟩

/-- `IsOptimal` unfolded. -/
theorem isOptimal_iff (n : ℕ) (A : Finset ℝ²) :
    IsOptimal n A ↔
      A.card = n ∧ Erdos99.HasMinDist1 A ∧
        ∀ B : Finset ℝ², B.card = n → Erdos99.HasMinDist1 B →
          Metric.diam (A : Set ℝ²) ≤ Metric.diam (B : Set ℝ²) := by
  unfold IsOptimal
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun B hB1 hB2 => h3 ⟨hB1, hB2⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun B hB => h3 B hB.1 hB.2⟩

/- ### Membership -/

theorem mem_unitPairs (A : Finset ℝ²) (p q : ℝ²) :
    (p, q) ∈ unitPairs A ↔ p ∈ A ∧ q ∈ A ∧ dist p q = 1 := by
  simp [unitPairs, and_assoc]

theorem mem_core (A : Finset ℝ²) (p : ℝ²) :
    p ∈ core A ↔ p ∈ A ∧ ∃ q ∈ A, dist p q = 1 := by
  simp [core]

theorem mem_rattlers (A : Finset ℝ²) (p : ℝ²) :
    p ∈ rattlers A ↔ p ∈ A ∧ ∀ q ∈ A, dist p q ≠ 1 := by
  unfold rattlers
  rw [Finset.mem_sdiff, mem_core]
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun q hq hd => h ⟨hp, q, hq, hd⟩⟩
  · rintro ⟨hp, h⟩
    refine ⟨hp, ?_⟩
    rintro ⟨_, q, hq, hd⟩
    exact h q hq hd

theorem mem_diamPairs (A : Finset ℝ²) (p q : ℝ²) :
    (p, q) ∈ diamPairs A ↔ p ∈ A ∧ q ∈ A ∧ dist p q = Metric.diam (A : Set ℝ²) := by
  simp [diamPairs, and_assoc]

theorem mem_diamPoints (A : Finset ℝ²) (p : ℝ²) :
    p ∈ diamPoints A ↔ p ∈ A ∧ ∃ q ∈ A, dist p q = Metric.diam (A : Set ℝ²) := by
  simp [diamPoints]

theorem core_subset (A : Finset ℝ²) : core A ⊆ A := Finset.filter_subset _ _

theorem diamPoints_subset (A : Finset ℝ²) : diamPoints A ⊆ A := Finset.filter_subset _ _

theorem card_core_le (A : Finset ℝ²) : (core A).card ≤ A.card :=
  Finset.card_le_card (core_subset A)

/-- The set of ordered unit pairs is symmetric. -/
theorem swap_mem_unitPairs (A : Finset ℝ²) (p q : ℝ²) (h : (p, q) ∈ unitPairs A) :
    (q, p) ∈ unitPairs A := by
  rw [mem_unitPairs] at h ⊢
  exact ⟨h.2.1, h.1, by rw [dist_comm]; exact h.2.2⟩

/-- No ordered unit pair lies on the diagonal. -/
theorem ne_of_mem_unitPairs (A : Finset ℝ²) (p q : ℝ²) (h : (p, q) ∈ unitPairs A) : p ≠ q := by
  rw [mem_unitPairs] at h
  intro hpq
  have h1 := h.2.2
  rw [hpq, dist_self] at h1
  exact zero_ne_one h1

/-- The core is the set of first entries of the unit pairs. -/
theorem mem_core_iff_exists_unitPair (A : Finset ℝ²) (p : ℝ²) :
    p ∈ core A ↔ ∃ q, (p, q) ∈ unitPairs A := by
  rw [mem_core]
  constructor
  · rintro ⟨hp, q, hq, hd⟩
    exact ⟨q, (mem_unitPairs A p q).2 ⟨hp, hq, hd⟩⟩
  · rintro ⟨q, h⟩
    rw [mem_unitPairs] at h
    exact ⟨h.1, q, h.2.1, h.2.2⟩

/- ### Diameter of a finite set -/

/-- Two points of a finite set are at most its diameter apart. -/
theorem dist_le_diam (A : Finset ℝ²) (p q : ℝ²) (hp : p ∈ A) (hq : q ∈ A) :
    dist p q ≤ Metric.diam (A : Set ℝ²) :=
  Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq

/-- In a non-empty finite set, some pair of points realizes the diameter. -/
theorem exists_dist_eq_diam (A : Finset ℝ²) (hA : A.Nonempty) :
    ∃ p ∈ A, ∃ q ∈ A, dist p q = Metric.diam (A : Set ℝ²) := by
  obtain ⟨pq, hpq, hmax⟩ :=
    Finset.exists_max_image (A ×ˢ A) (fun pq : ℝ² × ℝ² => dist pq.1 pq.2) (hA.product hA)
  rw [Finset.mem_product] at hpq
  refine ⟨pq.1, hpq.1, pq.2, hpq.2, le_antisymm (dist_le_diam A _ _ hpq.1 hpq.2) ?_⟩
  refine Metric.diam_le_of_forall_dist_le dist_nonneg ?_
  intro x hx y hy
  exact hmax (x, y) (Finset.mem_product.2 ⟨hx, hy⟩)

/- ### Sets of minimum distance exactly 1 -/

/-- A set of minimum distance exactly 1 has diameter at least 1. -/
theorem one_le_diam (A : Finset ℝ²) (h : Erdos99.HasMinDist1 A) :
    1 ≤ Metric.diam (A : Set ℝ²) := by
  obtain ⟨p, hp, q, hq, hd⟩ := h.2
  rw [← hd]
  exact dist_le_diam A p q hp hq

/-- A set of minimum distance exactly 1 has a unit pair. -/
theorem numUnitPairs_pos (A : Finset ℝ²) (h : Erdos99.HasMinDist1 A) : 0 < numUnitPairs A := by
  obtain ⟨p, hp, q, hq, hd⟩ := h.2
  exact Finset.card_pos.2 ⟨(p, q), (mem_unitPairs A p q).2 ⟨hp, hq, hd⟩⟩

/-- A set of minimum distance exactly 1 has a non-empty core. -/
theorem core_nonempty (A : Finset ℝ²) (h : Erdos99.HasMinDist1 A) : (core A).Nonempty := by
  obtain ⟨p, hp, q, hq, hd⟩ := h.2
  exact ⟨p, (mem_core A p).2 ⟨hp, q, hq, hd⟩⟩

/-- A set of minimum distance exactly 1 has at least two points. -/
theorem two_le_card (A : Finset ℝ²) (h : Erdos99.HasMinDist1 A) : 2 ≤ A.card := by
  obtain ⟨p, hp, q, hq, hd⟩ := h.2
  have hne : p ≠ q := by
    intro hpq
    rw [hpq, dist_self] at hd
    exact zero_ne_one hd
  exact Finset.one_lt_card.2 ⟨p, hp, q, hq, hne⟩

/- ### Minimal and lex-minimal optima -/

theorem IsMinimalOptimum.isOptimal {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A) :
    IsOptimal n A := h.1

theorem IsMinimalOptimum.triangleFree {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A) :
    TriangleFree A := h.2.1

theorem IsLexMinimalOptimum.isMinimalOptimum {n : ℕ} {A : Finset ℝ²}
    (h : IsLexMinimalOptimum n A) : IsMinimalOptimum n A := h.1

/-- `CHORDS:C1`, first half: if a triangle-free optimal `n`-set exists, a minimal optimum exists. -/
theorem exists_isMinimalOptimum (n : ℕ)
    (h : ∃ A : Finset ℝ², IsOptimal n A ∧ TriangleFree A) :
    ∃ A : Finset ℝ², IsMinimalOptimum n A := by
  have hex : ∃ m : ℕ, ∃ A : Finset ℝ², IsOptimal n A ∧ TriangleFree A ∧ numUnitPairs A = m := by
    obtain ⟨A, hA1, hA2⟩ := h
    exact ⟨numUnitPairs A, A, hA1, hA2, rfl⟩
  obtain ⟨A, hA1, hA2, hA3⟩ := Nat.find_spec hex
  refine ⟨A, hA1, hA2, ?_⟩
  intro B hB1 hB2
  rw [hA3]
  exact Nat.find_min' hex ⟨B, hB1, hB2, rfl⟩

/-- `SCOPE_G3o:§1.1`, existence: if a triangle-free optimal `n`-set exists, a lex-minimal optimum
exists. -/
theorem exists_isLexMinimalOptimum (n : ℕ)
    (h : ∃ A : Finset ℝ², IsOptimal n A ∧ TriangleFree A) :
    ∃ A : Finset ℝ², IsLexMinimalOptimum n A := by
  have hex : ∃ m : ℕ, ∃ A : Finset ℝ², IsMinimalOptimum n A ∧ numDiamPairs A = m := by
    obtain ⟨A, hA⟩ := exists_isMinimalOptimum n h
    exact ⟨numDiamPairs A, A, hA, rfl⟩
  obtain ⟨A, hA1, hA2⟩ := Nat.find_spec hex
  refine ⟨A, hA1, ?_⟩
  intro B hB
  rw [hA2]
  exact Nat.find_min' hex ⟨B, hB, rfl⟩

end Erdos99Lean
