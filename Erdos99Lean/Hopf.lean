module

public import Erdos99Lean.Ledger

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3 push 17: Hopf and Pannwitz at the optimum (`|Δ| ≤ m`) and `m ≤ πD`

Workspace file `data/erdos-99/lean/Erdos99Lean/Hopf.lean` (stage 3, push 17, 2026-12-06).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

Both bounds are classical. `|Δ| ≤ |hull vertices|` is H. Hopf and E. Pannwitz's (1934): a finite plane set has at most
as many diameter pairs as points; the perimeter bound gives at most `π·diam` hull vertices for a separated set. This
file uses, and does not re-prove, theorems of the Factory Droid chain (`factory-ahmet-demirbas/erdos99-reduction`,
commit `6ac62e9`, Apache-2.0; their `NOTICE` credits N. Stewart's Erdos-99-Partial, Apache-2.0), vendored unchanged in
`data/erdos-99/lean/vendor/factory/`:
`Erdos99.diamPairs_card_le_hullVertices` (`Reduction/Core01.lean` line 329, Hopf and Pannwitz for any finite set),
`Erdos99.hullVertices_card_le_pi_mul_diam` (Core01 line 1693, the perimeter bound for a separated set),
`Erdos99.card_ccwHullSides` (`Reduction/Core03.lean` line 951, as many counterclockwise hull sides as hull vertices when
there are at least 3), `Erdos99.card_ccwHullSides_le` (Core03 line 1863, never more sides than vertices) and
`Erdos99.mem_ccwHullSides`. None of them is stated with Core01's redefined `Erdos99.IsOptimal`, `numOptimalClasses` or
`EHypR` (T53). The bridges to our objects are earlier pushes': `factory_diamPairs_core` and `diam_core` (push 15,
`RowCount.lean`), `diamPoints_eq_hullVertices_core` (push 1, `Bridge.lean`) and
`IsLexMinimalOptimum.isCcwHullSide_core_iff_edgeT` (push 9, `PocketEdges.lean`). The census is push 16's
(`Ledger.lean`). **Nothing here is new mathematics:** two classical counting bounds and bookkeeping.

## Rows proposed (the registry holds the reviewed verdict)

* `PBOARD:L2 ledger (given the count)` and `PBOARD:L3 size (given the count)` (both CONFIRMED in prose, Lean PARTLY as
  implications, log LLR): two more of `LedgerCensus`'s named steps hold at every lex-minimal optimum with the numbers
  read in Lean, the field `hopf` (`IsLexMinimalOptimum.ledger_hopf`) and the field `mPi`
  (`IsLexMinimalOptimum.ledger_mPi`); with push 16's `ledger_count` and `ledger_walk`, four fields
  (`IsLexMinimalOptimum.ledger_fields`). No status is proposed here; the other fields stay prose.
* `CAPS:Hopf–Pannwitz` (NOT REVIEWED) is a different statement (two diameters of a finite plane set meet); it is not
  proved here and no status is proposed. This file uses the counting form, `|Δ| ≤ |T|`, which follows from it.

## Correction to `Ledger.lean`'s doc (the file is frozen; referee sk64, log LLR)

The doc of `LedgerCensus.cellsLin` (frozen `Ledger.lean` line 274) reads: every cell has a ribbon in `𝓞`
(`PBOARD:NT-N3`) and lies on two ribbons (`DEFECTS:D4` (a)). It should also cite `DEFECTS:D4` (c). The field's
statement, `cells ≤ nO * nR`, is unchanged; only its credit line was short.

## Words

`T = diamPoints A`, `C = core A`, `m = (edgesT A).card` (the edges of `conv T`, directed counterclockwise; two directed
edges when `|T| = 2`), `|Δ| = (diamEdges A).card` (unordered diametral pairs), `D = Metric.diam A` (the same `D` as
`diam_core` and `LedgerCensus.D` at an optimum). No hypothesis on `n` is needed: a lex-minimal optimum has minimum
distance exactly 1, so it has two distinct diametral points (`IsLexMinimalOptimum.two_le_card_diamPoints`). Three
collinear diametral points cannot occur there, since every diametral point is a hull vertex of the core
(`diamPoints_eq_hullVertices_core`) and the Factory's `hullVertices_not_collinear` holds for hull vertices.

## Theorems, in plain words

* `IsLexMinimalOptimum.edgesT_eq_ccwHullSides`: the edges of `conv T` are exactly the Factory's counterclockwise hull
  sides of the core.
* `IsLexMinimalOptimum.two_le_card_diamPoints`: `|T| ≥ 2`.
* `IsLexMinimalOptimum.card_edgesT_le_card_diamPoints`: `m ≤ |T|` (each point of `T` starts at most one edge).
* `IsLexMinimalOptimum.card_edgesT_of_card_diamPoints_two`: if `|T| = 2` then `m = 2` (the two directed edges).
* `IsLexMinimalOptimum.card_edgesT_eq_card_diamPoints`: **`m = |T|`**, the number of hull vertices of the core.
* `IsLexMinimalOptimum.three_le_card_diamPoints`: if `n ≥ 3` then `|T| ≥ 3` (`|Δ| ≥ D > 1` rules out `|T| = 2`).
* `IsLexMinimalOptimum.card_diamEdges_le_card_diamPoints`: **Hopf and Pannwitz, `|Δ| ≤ |T|`**.
* `IsLexMinimalOptimum.card_diamEdges_le_card_edgesT`: **`|Δ| ≤ m`** (the census field `hopf`, in ℕ).
* `IsLexMinimalOptimum.ledger_hopf`: the same in ℝ, the shape of the field `hopf`.
* `IsLexMinimalOptimum.card_diamPoints_le_pi_mul_diam`: `|T| ≤ π·D`.
* `IsLexMinimalOptimum.card_edgesT_le_pi_mul_diam`: **`m ≤ π·D`** (the census field `mPi`).
* `IsLexMinimalOptimum.ledger_mPi`: the same statement under the field's name.
* `IsLexMinimalOptimum.ledger_fields`: **four fields of `LedgerCensus` at once** (`count`, `walk`, `hopf`, `mPi`),
  with `L`, `X`, `|Δ|`, `m`, `n_1`, `W3` and `D` read in Lean.

Namespaces: everything here is `Erdos99Lean`. Dialect: the site checker's (`context/checker-rules.md`); stage 3 is
private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/-- At a lex-minimal optimum the edges of `conv T` are exactly the Factory's counterclockwise hull sides of the
core. -/
theorem IsLexMinimalOptimum.edgesT_eq_ccwHullSides {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A) :
    edgesT A = Erdos99.ccwHullSides (core A) := by
  ext p
  rw [mem_edgesT, Erdos99.mem_ccwHullSides]
  exact (hA.isCcwHullSide_core_iff_edgeT p.1 p.2).symm

/-- A lex-minimal optimum has at least two diametral points. -/
theorem IsLexMinimalOptimum.two_le_card_diamPoints {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A) :
    2 ≤ (diamPoints A).card := by
  have hm : Erdos99.HasMinDist1 A := hA.1.1.2.1
  obtain ⟨p0, hp0, -⟩ := hm.2
  obtain ⟨p, hp, q, hq, hd⟩ := exists_dist_eq_diam A ⟨p0, hp0⟩
  have hD : 1 ≤ Metric.diam (A : Set ℝ²) := one_le_diam A hm
  have hne : p ≠ q := by
    intro h
    rw [h, dist_self] at hd
    linarith
  have hpT : p ∈ diamPoints A := (mem_diamPoints A p).2 ⟨hp, q, hq, hd⟩
  have hqT : q ∈ diamPoints A := (mem_diamPoints A q).2 ⟨hq, p, hp, by rw [dist_comm]; exact hd⟩
  exact Finset.one_lt_card.2 ⟨p, hpT, q, hqT, hne⟩

/-- `m ≤ |T|`: each diametral point starts at most one edge of `conv T` (the Factory's `card_ccwHullSides_le`). -/
theorem IsLexMinimalOptimum.card_edgesT_le_card_diamPoints {n : ℕ} {A : Finset ℝ²}
    (hA : IsLexMinimalOptimum n A) : (edgesT A).card ≤ (diamPoints A).card := by
  rw [hA.edgesT_eq_ccwHullSides, diamPoints_eq_hullVertices_core hA]
  exact Erdos99.card_ccwHullSides_le (core A)

/-- If `|T| = 2` then `m = 2`: the two directed edges of the one segment `conv T`. -/
theorem IsLexMinimalOptimum.card_edgesT_of_card_diamPoints_two {n : ℕ} {A : Finset ℝ²}
    (hA : IsLexMinimalOptimum n A) (h2 : (diamPoints A).card = 2) : (edgesT A).card = 2 := by
  obtain ⟨a, b, hab, hT⟩ := Finset.card_eq_two.1 h2
  have hdet : ∀ v ∈ ({a, b} : Finset ℝ²), ∀ w ∈ ({a, b} : Finset ℝ²), ∀ y ∈ ({a, b} : Finset ℝ²),
      0 ≤ Erdos99.det2 (w - v) (y - v) := by
    intro v hv w hw y hy
    rw [Finset.mem_insert, Finset.mem_singleton] at hv hw hy
    apply le_of_eq
    unfold Erdos99.det2
    simp only [PiLp.sub_apply]
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases hy with rfl | rfl <;> ring
  have ha : a ∈ ({a, b} : Finset ℝ²) := Finset.mem_insert_self a {b}
  have hb : b ∈ ({a, b} : Finset ℝ²) := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have haT : a ∈ diamPoints A := by
    rw [hT]
    exact ha
  have hbT : b ∈ diamPoints A := by
    rw [hT]
    exact hb
  have he1 : IsEdgeT A a b := ⟨haT, hbT, hab, fun y hy => hdet a ha b hb y (by rw [hT] at hy; exact hy)⟩
  have he2 : IsEdgeT A b a := ⟨hbT, haT, Ne.symm hab, fun y hy => hdet b hb a ha y (by rw [hT] at hy; exact hy)⟩
  have hne : ((a, b) : ℝ² × ℝ²) ≠ (b, a) := fun h => hab (Prod.ext_iff.1 h).1
  have hsub : ({(a, b), (b, a)} : Finset (ℝ² × ℝ²)) ⊆ edgesT A := by
    intro p hp
    rw [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact mem_edgesT.2 he1
    · exact mem_edgesT.2 he2
  have hlo := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hlo
  have hhi := hA.card_edgesT_le_card_diamPoints
  omega

/-- **`m = |T|`** at every lex-minimal optimum: the edges of `conv T` number as many as the diametral points (the
hull vertices of the core). -/
theorem IsLexMinimalOptimum.card_edgesT_eq_card_diamPoints {n : ℕ} {A : Finset ℝ²}
    (hA : IsLexMinimalOptimum n A) : (edgesT A).card = (diamPoints A).card := by
  by_cases h3 : 3 ≤ (diamPoints A).card
  · rw [hA.edgesT_eq_ccwHullSides, diamPoints_eq_hullVertices_core hA]
    rw [diamPoints_eq_hullVertices_core hA] at h3
    exact Erdos99.card_ccwHullSides h3
  · have h2 := hA.two_le_card_diamPoints
    have h : (diamPoints A).card = 2 := by omega
    rw [h]
    exact hA.card_edgesT_of_card_diamPoints_two h

/-- If `n ≥ 3` a lex-minimal optimum has at least three diametral points: `|T| = 2` would give one diametral pair,
while `|Δ| ≥ D > 1`. -/
theorem IsLexMinimalOptimum.three_le_card_diamPoints {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A)
    (hn : 3 ≤ n) : 3 ≤ (diamPoints A).card := by
  by_contra h3
  have h2 := hA.two_le_card_diamPoints
  have hT2 : (diamPoints A).card = 2 := by omega
  obtain ⟨a, b, hab, hT⟩ := Finset.card_eq_two.1 hT2
  have hD : 1 ≤ Metric.diam (A : Set ℝ²) := one_le_diam A hA.1.1.2.1
  have hsub : diamEdges A ⊆ {s(a, b)} := by
    intro e
    induction e using Sym2.ind with
    | _ p q =>
      intro he
      obtain ⟨hp, hq, hd⟩ := (mk_mem_diamEdges A p q).1 he
      have hpT : p ∈ diamPoints A := (mem_diamPoints A p).2 ⟨hp, q, hq, hd⟩
      have hqT : q ∈ diamPoints A := (mem_diamPoints A q).2 ⟨hq, p, hp, by rw [dist_comm]; exact hd⟩
      have hpq : p ≠ q := by
        intro h
        rw [h, dist_self] at hd
        linarith
      rw [hT, Finset.mem_insert, Finset.mem_singleton] at hpT hqT
      rw [Finset.mem_singleton]
      rcases hpT with rfl | rfl <;> rcases hqT with rfl | rfl
      · exact absurd rfl hpq
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hpq
  have hc := Finset.card_le_card hsub
  rw [Finset.card_singleton] at hc
  have hD1 := one_lt_diam_of_triangleFree n A hA.1.1 hA.1.2.1 hn
  have hle := hA.diam_le_card_diamEdges
  have h1 : (1 : ℝ) < ((diamEdges A).card : ℝ) := lt_of_lt_of_le hD1 hle
  have h1' : 1 < (diamEdges A).card := by exact_mod_cast h1
  omega

/-- **Hopf and Pannwitz at every lex-minimal optimum, `|Δ| ≤ |T|`** (the Factory's
`diamPairs_card_le_hullVertices` on the core). -/
theorem IsLexMinimalOptimum.card_diamEdges_le_card_diamPoints {n : ℕ} {A : Finset ℝ²}
    (hA : IsLexMinimalOptimum n A) : (diamEdges A).card ≤ (diamPoints A).card := by
  rw [← factory_diamPairs_core hA, diamPoints_eq_hullVertices_core hA]
  exact Erdos99.diamPairs_card_le_hullVertices (core A)

/-- **`|Δ| ≤ m` at every lex-minimal optimum** (the census field `hopf`, in ℕ). -/
theorem IsLexMinimalOptimum.card_diamEdges_le_card_edgesT {n : ℕ} {A : Finset ℝ²}
    (hA : IsLexMinimalOptimum n A) : (diamEdges A).card ≤ (edgesT A).card := by
  rw [hA.card_edgesT_eq_card_diamPoints]
  exact hA.card_diamEdges_le_card_diamPoints

/-- The census field `hopf` (`nDiam ≤ m`) at every lex-minimal optimum, in ℝ. -/
theorem IsLexMinimalOptimum.ledger_hopf {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A) :
    ((diamEdges A).card : ℝ) ≤ ((edgesT A).card : ℝ) := by
  exact_mod_cast hA.card_diamEdges_le_card_edgesT

/-- `|T| ≤ π·D` at every lex-minimal optimum (the Factory's `hullVertices_card_le_pi_mul_diam` on the core, which is
separated and has the diameter of `A`). -/
theorem IsLexMinimalOptimum.card_diamPoints_le_pi_mul_diam {n : ℕ} {A : Finset ℝ²}
    (hA : IsLexMinimalOptimum n A) : ((diamPoints A).card : ℝ) ≤ Real.pi * Metric.diam (A : Set ℝ²) := by
  have hsep : Erdos99.IsSeparated (core A) := fun x hx y hy hxy =>
    hA.1.1.2.1.1 x (core_subset A hx) y (core_subset A hy) hxy
  have h2 : 2 ≤ (core A).card :=
    le_trans hA.two_le_card_diamPoints (Finset.card_le_card (diamPoints_subset_core n A hA))
  have h := Erdos99.hullVertices_card_le_pi_mul_diam hsep h2
  rw [← diamPoints_eq_hullVertices_core hA] at h
  unfold Erdos99.diam at h
  rw [diam_core hA] at h
  exact h

/-- **`m ≤ π·D` at every lex-minimal optimum** (the census field `mPi`). -/
theorem IsLexMinimalOptimum.card_edgesT_le_pi_mul_diam {n : ℕ} {A : Finset ℝ²}
    (hA : IsLexMinimalOptimum n A) : ((edgesT A).card : ℝ) ≤ Real.pi * Metric.diam (A : Set ℝ²) := by
  rw [hA.card_edgesT_eq_card_diamPoints]
  exact hA.card_diamPoints_le_pi_mul_diam

/-- The census field `mPi` (`m ≤ π·D`) at every lex-minimal optimum, under the field's name. -/
theorem IsLexMinimalOptimum.ledger_mPi {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A) :
    ((edgesT A).card : ℝ) ≤ Real.pi * Metric.diam (A : Set ℝ²) :=
  hA.card_edgesT_le_pi_mul_diam

/-- **Four fields of `LedgerCensus` at every lex-minimal optimum**: `count` (`L + X ≤ 2|Δ|`), `walk`
(`X + W3 + 2(m − |Δ|) ≤ n_1`), `hopf` (`|Δ| ≤ m`) and `mPi` (`m ≤ π·D`), with `L = ellOut (core A)`,
`X = excessB (core A)`, `|Δ| = (diamEdges A).card`, `m = (edgesT A).card`, `n_1 = walkNum A 1`,
`W3 = Σ_{3 ≤ k ≤ L} (k − 2)·walkNum A k` and `D = Metric.diam A`. -/
theorem IsLexMinimalOptimum.ledger_fields {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A) :
    (ellOut (core A) : ℝ) + (excessB (core A) : ℝ) ≤ 2 * ((diamEdges A).card : ℝ) ∧
    (excessB (core A) : ℝ) + ∑ k ∈ Finset.Icc 3 (ellOut (core A)), ((k : ℝ) - 2) * (walkNum A k : ℝ) +
      2 * (((edgesT A).card : ℝ) - ((diamEdges A).card : ℝ)) ≤ (walkNum A 1 : ℝ) ∧
    ((diamEdges A).card : ℝ) ≤ ((edgesT A).card : ℝ) ∧
    ((edgesT A).card : ℝ) ≤ Real.pi * Metric.diam (A : Set ℝ²) :=
  ⟨hA.ledger_count, hA.ledger_walk, hA.ledger_hopf, hA.ledger_mPi⟩

end Erdos99Lean
