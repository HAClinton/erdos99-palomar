module

public import Erdos99Lean.PocketSides

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3, push 10: `FAMILIES:FD4`'s count (the brief's optional step 2)

Workspace file `data/erdos-99/lean/Erdos99Lean/PocketCount.lean` (stage 3, tenth push, 2026-12-04).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

This file uses, and does not re-prove, theorems of the Factory Droid chain
(`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`, Apache-2.0; their `NOTICE` credits N. Stewart's
Erdos-99-Partial, Apache-2.0), vendored unchanged in `data/erdos-99/lean/vendor/factory/`: the definitions
`Erdos99.IsCSide`, `Erdos99.cSides`, `Erdos99.toC` and the successor `Erdos99.PolyCycle.nxt` on a convex polygon's
corners, and the theorems `Erdos99.card_cSides`, `Erdos99.three_le_card_of_interior`, `Erdos99.PolyCycle.nxt_side`,
`Erdos99.PolyCycle.iterate_nxt_mem`, `Erdos99.PolyCycle.nxt_injOn`, `Erdos99.PolyCycle.iterate_nxt_cancel`,
`Erdos99.PolyCycle.exists_return`, `Erdos99.PolyCycle.orbit_covers`, `Erdos99.PolyCycle.side_succ_unique`,
`EstablishedExternalResults.mem_faces_iff`; and Mathlib's `dist_add_dist_eq_iff` (equality in the triangle inequality in a
strictly convex space). What is ours: the statements below and their proofs.

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `FAMILIES:FD4`, the count (the pocket is a convex polygon with `e_i` and `b` unit sides, and `ℓ_i < b`), for every
  lex-minimal optimum: `IsLexMinimalOptimum.pocket_count`. Wider: every set in normal form with `T ⊆ C`, minimum distance at
  least 1 and (St): `IsNormalForm.pocket_count`. The row's link to the outer boundary walk is not covered.

## Theorems, in plain words

* `polyOrbit_zero`, `polyOrbit_succ`, `polyOrbit_add`: the orbit `polyOrbit S b i` of a corner `b` under the Factory's
  successor on the corners of a convex polygon `S` (the `i`-th corner after `b`, counterclockwise).
* `polygon_side_lt`: **in a convex polygon (every corner extreme, nonempty interior), if every side other than `a → b` has
  length 1, then `|ab| + 1` is less than the number of corners.** (The other sides form a path of unit steps from `b` back to
  `a`, one step per corner but one; equality in the triangle inequality would put the corner after `b` on the segment
  `[b, a]`, which no extreme point is.)
* `IsNormalForm.pocket_count`, `IsLexMinimalOptimum.pocket_count`: **`FAMILIES:FD4`'s count.** For an edge `v → w` of
  `conv T` longer than 1, the pocket is the interior of a convex polygon `S` of `G′` with `s(v, w)` among its sides, every other
  side a unit pair of core points, and `|vw| + 1 < #sides`, i.e. `ℓ_i < b` with `b = #sides − 1` the number of unit sides.

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/-- The `i`-th corner after `b` of a convex polygon `S`, under the Factory's successor. -/
noncomputable def polyOrbit (S : Finset ℂ) (b : ℂ) (i : ℕ) : ℂ := (Erdos99.PolyCycle.nxt S)^[i] b

theorem polyOrbit_zero (S : Finset ℂ) (b : ℂ) : polyOrbit S b 0 = b := rfl

theorem polyOrbit_succ (S : Finset ℂ) (b : ℂ) (i : ℕ) :
    polyOrbit S b (i + 1) = Erdos99.PolyCycle.nxt S (polyOrbit S b i) :=
  Function.iterate_succ_apply' _ _ _

theorem polyOrbit_add (S : Finset ℂ) (b : ℂ) (i k : ℕ) :
    polyOrbit S b (i + k) = (Erdos99.PolyCycle.nxt S)^[i] (polyOrbit S b k) :=
  Function.iterate_add_apply _ _ _ _

/-- **A side of a convex polygon whose other sides all have length 1 is shorter than their number:**
`|ab| + 1 < #S`. -/
theorem polygon_side_lt {S : Finset ℂ}
    (hext : ∀ s ∈ S, s ∈ Set.extremePoints ℝ (convexHull ℝ (S : Set ℂ)))
    (hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty) {a b : ℂ} (hab : Erdos99.IsCSide S a b)
    (hunit : ∀ x y, Erdos99.IsCSide S x y → s(x, y) ≠ s(a, b) → dist x y = 1) :
    dist a b + 1 < (S.card : ℝ) := by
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
  -- the first `m` corners of the orbit are distinct
  have hdist : ∀ i j, i < j → j < m → polyOrbit S b i ≠ polyOrbit S b j := by
    intro i j hij hjm he
    have e : polyOrbit S b j = (Erdos99.PolyCycle.nxt S)^[i] (polyOrbit S b (j - i)) := by
      rw [← polyOrbit_add, Nat.add_sub_of_le hij.le]
    rw [e] at he
    have h := Erdos99.PolyCycle.iterate_nxt_cancel hext hint' hb (hfS (j - i)) i he
    exact hmin (j - i) (by omega) (by omega) h.symm
  -- the corner before `b` is `a`
  have hnxt : Erdos99.PolyCycle.nxt S a = b :=
    Erdos99.PolyCycle.side_succ_unique hext hc (Erdos99.PolyCycle.nxt_side hext hint' ha) hab
  have hlast : polyOrbit S b (m - 1) = a := by
    apply Erdos99.PolyCycle.nxt_injOn hext hint' (hfS _) ha
    have e1 : m - 1 + 1 = m := by omega
    rw [hnxt, ← polyOrbit_succ, e1]
    exact hmb
  -- the orbit has exactly `#S` corners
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
  have hm3 : 3 ≤ m := (Erdos99.three_le_card_of_interior hint').trans hcardS
  -- every step of the orbit before `a` is a unit side
  have hstep : ∀ i, i + 1 < m → dist (polyOrbit S b i) (polyOrbit S b (i + 1)) = 1 := by
    intro i hi
    have hside : Erdos99.IsCSide S (polyOrbit S b i) (polyOrbit S b (i + 1)) := by
      rw [polyOrbit_succ]
      exact Erdos99.PolyCycle.nxt_side hext hint' (hfS i)
    apply hunit _ _ hside
    intro he
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hdist 0 (i + 1) (by omega) hi ((polyOrbit_zero S b).trans h2.symm)
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact hdist 1 (m - 1) (by omega) (by omega) (h2.trans hlast.symm)
      · exact hdist 0 i hi0 (by omega) ((polyOrbit_zero S b).trans h1.symm)
  -- the unit path from the corner after `b` to `a`
  have hpath : dist (polyOrbit S b 1) (polyOrbit S b (m - 2 + 1)) ≤
      ∑ i ∈ Finset.range (m - 2), dist (polyOrbit S b (i + 1)) (polyOrbit S b (i + 1 + 1)) :=
    dist_le_range_sum_dist (fun i => polyOrbit S b (i + 1)) (m - 2)
  have hsum : ∀ i ∈ Finset.range (m - 2), dist (polyOrbit S b (i + 1)) (polyOrbit S b (i + 1 + 1)) = 1 :=
    fun i hi => hstep (i + 1) (by rw [Finset.mem_range] at hi; omega)
  have e2 : m - 2 + 1 = m - 1 := by omega
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, e2, hlast,
    Nat.cast_sub (by omega : 2 ≤ m)] at hpath
  have hb1 : dist b (polyOrbit S b 1) = 1 := hstep 0 (by omega)
  have hcard : (S.card : ℝ) = m := by exact_mod_cast le_antisymm hcardS hcardm
  rw [hcard]
  by_contra hge0
  have hge := not_lt.1 hge0
  have htri := dist_triangle b (polyOrbit S b 1) a
  have hba : dist b a = dist a b := dist_comm b a
  have heq : dist b (polyOrbit S b 1) + dist (polyOrbit S b 1) a = dist b a := by
    push_cast at hpath
    linarith
  have hseg : polyOrbit S b 1 ∈ segment ℝ b a := mem_segment_iff_wbtw.2 (dist_add_dist_eq_iff.1 heq)
  have hne_b : b ≠ polyOrbit S b 1 :=
    fun h => hdist 0 1 (by norm_num) (by omega) ((polyOrbit_zero S b).trans h)
  have hne_a : a ≠ polyOrbit S b 1 :=
    fun h => hdist 1 (m - 1) (by omega) (by omega) (h.symm.trans hlast.symm)
  have hopen := mem_openSegment_of_ne_left_right hne_b hne_a hseg
  have hx := (mem_extremePoints.1 (hext _ (hfS 1))).2 b (subset_convexHull ℝ _ (Finset.mem_coe.2 hb)) a
    (subset_convexHull ℝ _ (Finset.mem_coe.2 ha)) hopen
  exact hne_b hx.1

/-- **`FAMILIES:FD4`'s count for every set in normal form with `T ⊆ C`, minimum distance at least 1 and
(St).** For an edge `v → w` of `conv T` longer than 1, the pocket is the interior of a convex polygon `S` with
`s(v, w)` among its sides and every other side a unit pair of core points, and `|vw| + 1 < #sides`. -/
theorem IsNormalForm.pocket_count {A : Finset ℝ²} (hA : IsNormalForm A)
    (hTC : diamPoints A ⊆ core A) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hSt : ∀ p ∈ core A, ∀ q ∈ core A,
      Relation.ReflTransGen (fun x y : ℝ² => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) p q)
    {v w : ℝ²} (hs : IsEdgeT A v w) (hlong : 1 < dist v w) :
    ∃ S : Finset ℂ, pocket A v w = interior (convexHull ℝ (S : Set ℂ)) ∧
      EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w) = Erdos99.cSides S ∧
      s(Erdos99.toC v, Erdos99.toC w) ∈ Erdos99.cSides S ∧
      (∀ e ∈ Erdos99.cSides S, e ≠ s(Erdos99.toC v, Erdos99.toC w) →
        ∃ a ∈ core A, ∃ b ∈ core A, dist a b = 1 ∧ e = s(Erdos99.toC a, Erdos99.toC b)) ∧
      dist v w + 1 < ((Erdos99.cSides S).card : ℝ) := by
  obtain ⟨hPf, -, -, -, -, -, S, -, hext, hFS, hbd, hside, -⟩ := hA.pocket_spec_T hTC hsep hs hlong
  have hPSU := hA.pocketSidesUnit hTC hsep hSt hs hlong
  rw [pocketSidesUnit_iff hbd] at hPSU
  have hint : (interior (convexHull ℝ (S : Set ℂ))).Nonempty := by
    obtain ⟨x, hx, hxP⟩ := EstablishedExternalResults.mem_faces_iff.1 hPf
    refine ⟨x, ?_⟩
    rw [← hFS, hxP]
    exact mem_connectedComponentIn hx
  refine ⟨S, hFS, hbd, hside, hPSU, ?_⟩
  rw [Erdos99.card_cSides hext hint]
  obtain ⟨⟨p, q⟩, hpq, he⟩ := Finset.mem_image.1 hside
  have hpqS : Erdos99.IsCSide S p q := (Finset.mem_filter.1 hpq).2
  have he' : s(p, q) = s(Erdos99.toC v, Erdos99.toC w) := he
  have hd : dist v w = dist p q := by
    rcases Sym2.eq_iff.1 he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, Erdos99.toC.dist_map]
    · rw [h1, h2, Erdos99.toC.dist_map, dist_comm]
  have key := polygon_side_lt hext hint hpqS (fun x y hxy hne => by
    have hmem : s(x, y) ∈ Erdos99.cSides S :=
      Finset.mem_image.2 ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hxy.1, hxy.2.1⟩, hxy⟩, rfl⟩
    obtain ⟨a, -, b, -, hab, hxyab⟩ := hPSU _ hmem (by rw [← he']; exact hne)
    rcases Sym2.eq_iff.1 hxyab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, Erdos99.toC.dist_map, hab]
    · rw [h1, h2, Erdos99.toC.dist_map, dist_comm, hab])
  rw [hd]
  exact key

/-- **`FAMILIES:FD4`'s count for every lex-minimal optimum:** for an edge `v → w` of `conv T` longer than 1, the
pocket is the interior of a convex polygon with `s(v, w)` and `b` unit sides, and `ℓ = |vw| < b`. -/
theorem IsLexMinimalOptimum.pocket_count {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
    {v w : ℝ²} (hs : IsEdgeT A v w) (hlong : 1 < dist v w) :
    ∃ S : Finset ℂ, pocket A v w = interior (convexHull ℝ (S : Set ℂ)) ∧
      EstablishedExternalResults.bdryEdges (primeEdges A) (pocket A v w) = Erdos99.cSides S ∧
      s(Erdos99.toC v, Erdos99.toC w) ∈ Erdos99.cSides S ∧
      (∀ e ∈ Erdos99.cSides S, e ≠ s(Erdos99.toC v, Erdos99.toC w) →
        ∃ a ∈ core A, ∃ b ∈ core A, dist a b = 1 ∧ e = s(Erdos99.toC a, Erdos99.toC b)) ∧
      dist v w + 1 < ((Erdos99.cSides S).card : ℝ) :=
  h.isNormalForm.pocket_count (diamPoints_subset_core n A h) h.1.1.2.1.1
    (fun p hp q hq => core_unit_chain h p q hp hq) hs hlong

end Erdos99Lean
