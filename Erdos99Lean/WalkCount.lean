module

public import Erdos99Lean.RowCount

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3 push 16: the walk form of the count, `PBOARD:L1 walk form`

Workspace file `data/erdos-99/lean/Erdos99Lean/WalkCount.lean` (stage 3, push 16, 2026-12-06).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

No new mathematics is claimed here.

* **The two count lemmas in walk terms** are referee sk58's (`Sk58W.walk_count`, `Sk58W.diam_excess_count`,
  compiled in sk58's referee file `data/erdos-99/scratch/g2/review/lean-rowcount/sk58/sk58_meta3.lean`, not in the
  tree): push 15's count `IsLexMinimalOptimum.ellOut_add_excessB_le` (`RowCount.lean`) composed with push 11's
  `IsLexMinimalOptimum.sum_pocketB_le_ellOut` and `IsLexMinimalOptimum.two_mul_diam_le_ellOut`
  (`OuterPockets.lean`). They are re-proved here, in our names, with sk58's proofs.
* **The walk form** `n_1 ≥ X + Σ_{c ≥ 3} (c - 2) n_c + 2 (m - |Δ|)` is the G2 pockets board's step 1 (route L), as
  referee LR reviewed it (`PBOARD:L1 walk form`); its source is the Factory's E-03 C4 (their `logs/E-03.md`, the
  locking defect; their `Reduction/Core05.lean` line 5568 in prose: unit hull sides = face excess + return excess +
  locking defect), and the count behind it is theirs too (see `RowCount.lean`). RIGIDITY's form is in
  `data/erdos-99/g2/board/B_RIGIDITY.md` line 129. The arithmetic below (each length at least 1, then
  `2 - c = [c = 1] - [c ≥ 3] (c - 2)`) is the board's, and the Factory has it in Lean in their own definitions:
  `Erdos99.returnLength`, `Erdos99.hullReturns`, `Erdos99.returnExcess`, `Erdos99.lockingDefect`,
  `Erdos99.hullReturns_one` and `Erdos99.outerWalkLength_eq` (`Reduction/Core01.lean` lines 4498 to 4540, vendored),
  on the hull sides of the whole set where ours are on the hull of `T`. `walk_form_of_sum` is their
  `outerWalkLength_eq` in kind; no Factory theorem is used here.
* What is ours: the statements below in our definitions, the check that every walk has length at least 1, and the
  short proofs.

## Rows proposed (the registry holds the reviewed verdict)

* `PBOARD:L1 walk form` (CONFIRMED, given the count): `IsLexMinimalOptimum.walk_form` (the `n_c` form) and
  `IsLexMinimalOptimum.walk_form_sum` (the same sum written over the walks), for every lex-minimal optimum, with
  `c_k = pocketB A v w` (`OuterPockets.lean`: 1 for a unit edge `v → w` of `conv T`, else the number of sides of its
  pocket other than `vw`), `m = (edgesT A).card` (the edges of `conv T`, one walk each), `n_c = walkNum A c`,
  `X = excessB (core A)` and `|Δ| = (diamEdges A).card`. The row's count is push 15's Lean statement; the row's
  `L = Σ c_k` (`G2:Fact O`) is used only as `Σ c_k ≤ L` (push 11). Proposed as COVERS for lex-minimal optima;
  the statement review decides.
* **Correction to `RowCount.lean`'s header (frozen, reviewed by sk58; not edited):** the heading of its section of
  rows should have been the heading of this one (backtrack audit 3, fix 4; audit 4's BT4-14). Its content is a proposal; the registry's rows `G2BOARD:S-C9`, `FACTORY:H8
  skeleton_rowCount`, `DEFECTS:D1` hold the reviewed verdicts (log LKR in `data/erdos-99/lean/ROWCOUNT.md`).
* Not here: Hopf and Pannwitz (`|Δ| ≤ m`), which the row cites as classical and route L's ledger uses. Our files do
  not state it; the vendored Factory module has it for any finite set, `Erdos99.diamPairs_card_le_hullVertices`
  (`Reduction/Core01.lean` line 329), and the report `data/erdos-99/lean/LEDGER.md` §7 costs the bridge to `m`.

## Definitions, in plain words

* `walkNum A c`: `n_c`, the number of edges `v → w` of `conv T` whose walk has length `c` (`pocketB A v w = c`).

## Theorems, in plain words

The count in walk terms (sk58's two lemmas):
* `IsLexMinimalOptimum.walk_count`: **`Σ_{v → w} b(v, w) + X ≤ 2 |Δ|`** for every lex-minimal optimum.
* `IsLexMinimalOptimum.diam_excess_count`: **`2 D + X ≤ 2 |Δ|`** (reals), `D = diam A`.
The lengths of the walks:
* `IsLexMinimalOptimum.dist_le_pocketB`: `|vw| ≤ b(v, w)` for every edge of `conv T` (push 11's, for the class).
* `IsLexMinimalOptimum.one_le_pocketB`: **every walk has length at least 1** (`c_k ≥ 1`; no zero).
* `IsLexMinimalOptimum.pocketB_eq_one_iff`: a walk has length 1 exactly when its edge of `conv T` is a unit pair.
* `IsLexMinimalOptimum.pocketB_le_ellOut`: every walk has length at most `L = ellOut (core A)`.
* `IsLexMinimalOptimum.card_edgesT_le_ellOut`, `IsLexMinimalOptimum.card_edgesT_add_excessB_le`: `m ≤ L` and
  `m + X ≤ 2 |Δ|`.
The walk form, for any finite family and then for the class:
* `walk_form_of_sum`: for a finite family of lengths `c_i ≥ 1` with `Σ c_i + X ≤ 2 Δ` (integers),
  `X + Σ_{c_i ≥ 3} (c_i - 2) + 2 (m - Δ) ≤ n_1`.
* `sum_Icc_mul_card_filter`: `Σ_{3 ≤ k ≤ M} (k - 2) n_k = Σ_{c_i ≥ 3} (c_i - 2)` when every `c_i ≤ M`.
* `IsLexMinimalOptimum.walk_form_sum`: the walk form over the walks: `X + Σ_{c_k ≥ 3} (c_k - 2) + 2 (m - |Δ|) ≤ n_1`.
* `IsLexMinimalOptimum.walk_form`: **`PBOARD:L1 walk form`, `n_1 ≥ X + Σ_{c ≥ 3} (c - 2) n_c + 2 (m - |Δ|)`**, the
  sum over `3 ≤ c ≤ L` (every walk is at most `L` long, so no walk is left out).

## Proofs

`c_k ≥ 1`: an edge of `conv T` has length at least 1 (minimum distance) and `|vw| ≤ b(v, w)` (push 11). Then
`Σ_k (2 - c_k) = n_1 - Σ_{c_k ≥ 3} (c_k - 2)` term by term, and the count gives `Σ_k c_k + X ≤ 2 |Δ|`.

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private. Names of the Factory are always written
in full; nothing of theirs is opened. This file names neither the Factory's class-form `E99.Skeleton.IsStrictStress`
nor our pointwise `Erdos99Lean.IsStrictStress` (backtrack audit 4's naming trap).
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### 1. The count in walk terms (referee sk58's two lemmas) -/

/-- **The count in walk terms** (referee sk58's `Sk58W.walk_count`, re-proved in our names): for every lex-minimal
optimum, `Σ_{v → w edge of conv T} b(v, w) + X ≤ 2|Δ|`. -/
theorem IsLexMinimalOptimum.walk_count {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A) :
    ((∑ p ∈ edgesT A, pocketB A p.1 p.2 : ℕ) : ℤ) + excessB (core A) ≤
      2 * ((diamEdges A).card : ℤ) := by
  have h1 := hA.sum_pocketB_le_ellOut
  have h2 := hA.ellOut_add_excessB_le
  have h3 : ((∑ p ∈ edgesT A, pocketB A p.1 p.2 : ℕ) : ℤ) ≤ (ellOut (core A) : ℤ) := by
    exact_mod_cast h1
  linarith

/-- **`2D + X ≤ 2|Δ|`** (referee sk58's `Sk58W.diam_excess_count`, re-proved in our names), reals. -/
theorem IsLexMinimalOptimum.diam_excess_count {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A) :
    2 * Metric.diam (A : Set ℝ²) + (excessB (core A) : ℝ) ≤ 2 * ((diamEdges A).card : ℝ) := by
  have h1 := hA.two_mul_diam_le_ellOut
  have h2 := hA.ellOut_add_excessB_le
  have h3 : ((ellOut (core A) : ℕ) : ℝ) + ((excessB (core A) : ℤ) : ℝ) ≤
      2 * (((diamEdges A).card : ℕ) : ℝ) := by exact_mod_cast h2
  linarith

/- ### 2. The lengths of the walks -/

/-- `|vw| ≤ b(v, w)` for every edge of `conv T` of a lex-minimal optimum (push 11's `IsNormalForm.dist_le_pocketB`). -/
theorem IsLexMinimalOptimum.dist_le_pocketB {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A)
    {v w : ℝ²} (hs : IsEdgeT A v w) : dist v w ≤ (pocketB A v w : ℝ) :=
  hA.isNormalForm.dist_le_pocketB (diamPoints_subset_core n A hA) hA.1.1.2.1.1
    (fun p hp q hq => core_unit_chain hA p q hp hq) hs

/-- **Every walk has length at least 1**: `1 ≤ b(v, w)` for every edge `v → w` of `conv T`. -/
theorem IsLexMinimalOptimum.one_le_pocketB {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A)
    {v w : ℝ²} (hs : IsEdgeT A v w) : 1 ≤ pocketB A v w := by
  have h1 := one_le_dist_of_edgeT hA.1.1.2.1.1 hs
  have h2 := hA.dist_le_pocketB hs
  have h3 : (1 : ℝ) ≤ (pocketB A v w : ℝ) := le_trans h1 h2
  exact_mod_cast h3

/-- A walk has length 1 exactly when its edge of `conv T` is a unit pair. -/
theorem IsLexMinimalOptimum.pocketB_eq_one_iff {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A)
    {v w : ℝ²} (hs : IsEdgeT A v w) : pocketB A v w = 1 ↔ dist v w = 1 := by
  constructor
  · intro h
    by_contra hne
    have hlong : 1 < dist v w := lt_of_le_of_ne (one_le_dist_of_edgeT hA.1.1.2.1.1 hs) (Ne.symm hne)
    have h2 := hA.dist_le_pocketB hs
    rw [h, Nat.cast_one] at h2
    linarith
  · intro h
    unfold pocketB
    rw [if_pos h]

/-- Every walk has length at most `L = ellOut (core A)`. -/
theorem IsLexMinimalOptimum.pocketB_le_ellOut {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A)
    {p : ℝ² × ℝ²} (hp : p ∈ edgesT A) : pocketB A p.1 p.2 ≤ ellOut (core A) :=
  le_trans (Finset.single_le_sum (f := fun q : ℝ² × ℝ² => pocketB A q.1 q.2) (fun _ _ => Nat.zero_le _) hp)
    hA.sum_pocketB_le_ellOut

/-- `m ≤ L`: the edges of `conv T` are at most as many as the edge-sides of the outer walk. -/
theorem IsLexMinimalOptimum.card_edgesT_le_ellOut {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A) :
    (edgesT A).card ≤ ellOut (core A) := by
  have h1 : (edgesT A).card ≤ ∑ p ∈ edgesT A, pocketB A p.1 p.2 := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (fun p hp => hA.one_le_pocketB (mem_edgesT.1 hp))
  exact le_trans h1 hA.sum_pocketB_le_ellOut

/-- `m + X ≤ 2|Δ|`. -/
theorem IsLexMinimalOptimum.card_edgesT_add_excessB_le {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A) :
    ((edgesT A).card : ℤ) + excessB (core A) ≤ 2 * ((diamEdges A).card : ℤ) := by
  have h1 : (edgesT A).card ≤ ∑ p ∈ edgesT A, pocketB A p.1 p.2 := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (fun p hp => hA.one_le_pocketB (mem_edgesT.1 hp))
  have h2 : ((edgesT A).card : ℤ) ≤ ((∑ p ∈ edgesT A, pocketB A p.1 p.2 : ℕ) : ℤ) := by exact_mod_cast h1
  have h3 := hA.walk_count
  linarith

/- ### 3. The walk form -/

/-- `n_c`: the number of edges `v → w` of `conv T` whose walk has length `c`. -/
noncomputable def walkNum (A : Finset ℝ²) (c : ℕ) : ℕ :=
  ((edgesT A).filter (fun p => pocketB A p.1 p.2 = c)).card

/-- **The arithmetic of the walk form**, for any finite family of lengths `c_i ≥ 1` with `Σ c_i + X ≤ 2Δ`:
`X + Σ_{c_i ≥ 3} (c_i - 2) + 2(m - Δ) ≤ n_1`. -/
theorem walk_form_of_sum {ι : Type*} (E : Finset ι) (c : ι → ℕ) (X Δ : ℤ) (hc : ∀ i ∈ E, 1 ≤ c i)
    (h : ((∑ i ∈ E, c i : ℕ) : ℤ) + X ≤ 2 * Δ) :
    X + ∑ i ∈ E.filter (fun i => 3 ≤ c i), ((c i : ℤ) - 2) + 2 * ((E.card : ℤ) - Δ) ≤
      ((E.filter (fun i => c i = 1)).card : ℤ) := by
  have key : ∀ i ∈ E, (2 : ℤ) - (c i : ℤ) =
      (if c i = 1 then (1 : ℤ) else 0) - (if 3 ≤ c i then ((c i : ℤ) - 2) else 0) := by
    intro i hi
    have h1 := hc i hi
    rcases (by omega : c i = 1 ∨ c i = 2 ∨ 3 ≤ c i) with h2 | h2 | h2
    · rw [if_pos h2, if_neg (by omega), h2]
      norm_num
    · rw [if_neg (by omega), if_neg (by omega), h2]
      norm_num
    · rw [if_neg (by omega), if_pos h2]
      ring
  have hsum : ∑ i ∈ E, ((2 : ℤ) - (c i : ℤ)) = ((E.filter (fun i => c i = 1)).card : ℤ) -
      ∑ i ∈ E.filter (fun i => 3 ≤ c i), ((c i : ℤ) - 2) := by
    rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_filter]
  have hl : ∑ i ∈ E, ((2 : ℤ) - (c i : ℤ)) = 2 * (E.card : ℤ) - ((∑ i ∈ E, c i : ℕ) : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_sum]
    ring
  linarith

/-- `Σ_{3 ≤ k ≤ M} (k - 2) n_k = Σ_{c_i ≥ 3} (c_i - 2)` when every `c_i ≤ M`. -/
theorem sum_Icc_mul_card_filter {ι : Type*} (E : Finset ι) (c : ι → ℕ) (M : ℕ) (hM : ∀ i ∈ E, c i ≤ M) :
    ∑ k ∈ Finset.Icc 3 M, ((k : ℤ) - 2) * ((E.filter (fun i => c i = k)).card : ℤ) =
      ∑ i ∈ E.filter (fun i => 3 ≤ c i), ((c i : ℤ) - 2) := by
  have h1 : ∀ k ∈ Finset.Icc 3 M, ((k : ℤ) - 2) * ((E.filter (fun i => c i = k)).card : ℤ) =
      ∑ i ∈ E.filter (fun i => c i = k), ((k : ℤ) - 2) := by
    intro k _
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_fiberwise_eq_sum_filter']
  apply Finset.sum_congr
  · ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hi, h3, -⟩
      exact ⟨hi, h3⟩
    · rintro ⟨hi, h3⟩
      exact ⟨hi, h3, hM i hi⟩
  · intro i _
    rfl

/-- The walk form over the walks: `X + Σ_{c_k ≥ 3} (c_k - 2) + 2(m - |Δ|) ≤ n_1`, every lex-minimal optimum. -/
theorem IsLexMinimalOptimum.walk_form_sum {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A) :
    excessB (core A) + ∑ p ∈ (edgesT A).filter (fun p => 3 ≤ pocketB A p.1 p.2), ((pocketB A p.1 p.2 : ℤ) - 2) +
        2 * (((edgesT A).card : ℤ) - ((diamEdges A).card : ℤ)) ≤ (walkNum A 1 : ℤ) :=
  walk_form_of_sum (edgesT A) (fun p => pocketB A p.1 p.2) (excessB (core A)) ((diamEdges A).card : ℤ)
    (fun _ hp => hA.one_le_pocketB (mem_edgesT.1 hp)) hA.walk_count

/-- **`PBOARD:L1 walk form`**: `n_1 ≥ X + Σ_{c ≥ 3} (c - 2) n_c + 2(m - |Δ|)` for every lex-minimal optimum, the sum
over `3 ≤ c ≤ L`. -/
theorem IsLexMinimalOptimum.walk_form {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A) :
    excessB (core A) + ∑ k ∈ Finset.Icc 3 (ellOut (core A)), ((k : ℤ) - 2) * (walkNum A k : ℤ) +
        2 * (((edgesT A).card : ℤ) - ((diamEdges A).card : ℤ)) ≤ (walkNum A 1 : ℤ) := by
  have h := hA.walk_form_sum
  have he := sum_Icc_mul_card_filter (edgesT A) (fun p => pocketB A p.1 p.2) (ellOut (core A))
    (fun p hp => hA.pocketB_le_ellOut hp)
  unfold walkNum
  rw [he]
  exact h

end Erdos99Lean
