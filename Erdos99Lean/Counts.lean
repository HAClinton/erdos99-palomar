module

public import Erdos99Lean.Bridge

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3: counting unit pairs around a set S

Workspace file `data/erdos-99/lean/Erdos99Lean/Counts.lean` (stage 3, first push, 2026-12-03).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

Pure counting: no theorem of this file has a hypothesis about optimality. It fixes how `M1.lean`
counts the unit pairs inside a set `S` and the unit pairs leaving `S`, and proves that the
unordered counts used there agree with counts of ordered pairs and with the sum of the degrees.

## Credit

Nothing of the Factory chain is used in a proof here. `unitEdges_eq_factory` only records that our
set of unordered unit pairs is the Factory's `Erdos99.unitEdges` (`SkeletonChain/Interface.lean`,
commit `6ac62e9`, Apache-2.0, vendored in `data/erdos-99/lean/vendor/factory/`). The count
identity between ordered and unordered pairs follows the pattern of referee sk34's `card_ordered`
(`data/erdos-99/scratch/g3/review/lean-pilot/sk34_tail.lean`).

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

None by itself. These are the definitions of e(S), ∂(S) and deg in `MANTLE:M1`
(`g2/MANTLE.md` §M1: for S let e(S) be the number of unit pairs with both ends in S and ∂(S)
the number with exactly one end in S; deg is the degree in the unit graph), and the identity
`Σ_{v ∈ S} deg v = 2e(S) + ∂(S)` used in its proof.

## Definitions, in plain words

An unordered pair is an element of Mathlib's `Sym2`; `s(p, q)` is the unordered pair of `p`, `q`.

* `unitEdges A`: the unordered pairs `s(p, q)` of points of `A` with `dist p q = 1`.
* `edgesWithin A S`: the unit pairs of `A` with both ends in `S`. Its size is e(S).
* `edgesLeaving A S`: the unit pairs of `A` with an end in `S` and an end outside `S`, that is,
  with exactly one end in `S`. Its size is ∂(S).
* `edgesMeeting A S`: the unit pairs of `A` with at least one end in `S` (the set Q in the proof
  of `MANTLE:M1`).
* `pairsWithin A S`: the ordered unit pairs `(p, q)` of `A` with `p ∈ S` and `q ∈ S`.
* `pairsLeaving A S`: the ordered unit pairs `(p, q)` of `A` with `p ∈ S` and `q ∉ S`.

## Theorems, in plain words

* `sym2_forall_mem`, `sym2_exists_mem`, `sym2_exists_not_mem`: both ends of `s(p, q)` lie in `S`
  iff `p ∈ S` and `q ∈ S`; some end lies in `S` iff `p ∈ S` or `q ∈ S`; some end lies outside
  `S` iff `p ∉ S` or `q ∉ S`.
* `mk_mem_unitEdges`: `s(p, q)` is in `unitEdges A` iff `p, q ∈ A` and `dist p q = 1`.
* `exists_rep_of_mem_unitEdges`: every element of `unitEdges A` is such an `s(p, q)`.
* `unitEdges_eq_factory`: `unitEdges A` is the Factory's `Erdos99.unitEdges A`.
* `edgesWithin_subset`, `edgesLeaving_subset`, `edgesMeeting_subset`: the three sets are subsets
  of `unitEdges A`.
* `mk_mem_edgesWithin`, `mk_mem_edgesLeaving`, `mk_mem_edgesMeeting`: `s(p, q)` is in the set iff
  `p, q` is a unit pair of `A` and, in turn: `p ∈ S` and `q ∈ S`; exactly one of `p`, `q` is in
  `S`; `p ∈ S` or `q ∈ S`.
* `card_edgesMeeting`: the number of unit pairs meeting `S` is e(S) + ∂(S).
* `mem_pairsWithin`, `mem_pairsLeaving`: membership in the two sets of ordered pairs.
* `card_pairsWithin`: the number of ordered unit pairs inside `S` is `2 * e(S)`.
* `card_pairsLeaving`: the number of ordered unit pairs from `S` to its complement is ∂(S).
* `sum_unitDegree_eq_pairs`: for `S ⊆ A`, the sum over `p ∈ S` of the unit degree of `p` in `A`
  is the number of ordered unit pairs that start in `S`.
* `sum_unitDegree`: for `S ⊆ A`, `Σ_{p ∈ S} deg p = 2 e(S) + ∂(S)`.

Dialect: the site checker's (`context/checker-rules.md`); the Factory import comes through
`Bridge.lean` (stage 3 is private).
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### Unordered pairs -/

/-- Both ends of `s(p, q)` are in `S` iff `p` and `q` are. -/
theorem sym2_forall_mem (S : Finset ℝ²) (p q : ℝ²) :
    (∀ x ∈ s(p, q), x ∈ S) ↔ p ∈ S ∧ q ∈ S := by
  constructor
  · intro h
    exact ⟨h p (Sym2.mem_mk_left p q), h q (Sym2.mem_mk_right p q)⟩
  · rintro ⟨hp, hq⟩ x hx
    rcases Sym2.mem_iff.1 hx with h | h
    · rw [h]
      exact hp
    · rw [h]
      exact hq

/-- Some end of `s(p, q)` is in `S` iff `p` or `q` is. -/
theorem sym2_exists_mem (S : Finset ℝ²) (p q : ℝ²) :
    (∃ x ∈ s(p, q), x ∈ S) ↔ p ∈ S ∨ q ∈ S := by
  constructor
  · rintro ⟨x, hx, hxS⟩
    rcases Sym2.mem_iff.1 hx with h | h
    · rw [h] at hxS
      exact Or.inl hxS
    · rw [h] at hxS
      exact Or.inr hxS
  · rintro (h | h)
    · exact ⟨p, Sym2.mem_mk_left p q, h⟩
    · exact ⟨q, Sym2.mem_mk_right p q, h⟩

/-- Some end of `s(p, q)` is outside `S` iff `p` or `q` is. -/
theorem sym2_exists_not_mem (S : Finset ℝ²) (p q : ℝ²) :
    (∃ x ∈ s(p, q), x ∉ S) ↔ p ∉ S ∨ q ∉ S := by
  constructor
  · rintro ⟨x, hx, hxS⟩
    rcases Sym2.mem_iff.1 hx with h | h
    · rw [h] at hxS
      exact Or.inl hxS
    · rw [h] at hxS
      exact Or.inr hxS
  · rintro (h | h)
    · exact ⟨p, Sym2.mem_mk_left p q, h⟩
    · exact ⟨q, Sym2.mem_mk_right p q, h⟩

/-- The unit pairs of `A` as unordered pairs. -/
noncomputable def unitEdges (A : Finset ℝ²) : Finset (Sym2 ℝ²) :=
  (unitPairs A).image (fun z => s(z.1, z.2))

theorem mk_mem_unitEdges (A : Finset ℝ²) (p q : ℝ²) :
    s(p, q) ∈ unitEdges A ↔ p ∈ A ∧ q ∈ A ∧ dist p q = 1 := by
  unfold unitEdges
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, hzpq⟩
    have hz' := (mem_unitPairs A z.1 z.2).1 hz
    rcases Sym2.eq_iff.mp hzpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
      exact hz'
    · rw [← h1, ← h2]
      exact ⟨hz'.2.1, hz'.1, by rw [dist_comm]; exact hz'.2.2⟩
  · intro h
    exact ⟨(p, q), (mem_unitPairs A p q).2 h, rfl⟩

/-- Every element of `unitEdges A` is the unordered pair of a unit pair of `A`. -/
theorem exists_rep_of_mem_unitEdges (A : Finset ℝ²) (e : Sym2 ℝ²) (he : e ∈ unitEdges A) :
    ∃ p q : ℝ², e = s(p, q) ∧ p ∈ A ∧ q ∈ A ∧ dist p q = 1 := by
  unfold unitEdges at he
  obtain ⟨z, hz, hze⟩ := Finset.mem_image.1 he
  exact ⟨z.1, z.2, hze.symm, (mem_unitPairs A z.1 z.2).1 hz⟩

/-- Our set of unordered unit pairs is the Factory's `Erdos99.unitEdges`. -/
theorem unitEdges_eq_factory (A : Finset ℝ²) : unitEdges A = Erdos99.unitEdges A := by
  ext e
  unfold unitEdges unitPairs Erdos99.unitEdges
  simp only [Finset.mem_image, Finset.mem_filter]

/-- The unit pairs of `A` with both ends in `S`; their number is e(S). -/
noncomputable def edgesWithin (A S : Finset ℝ²) : Finset (Sym2 ℝ²) :=
  (unitEdges A).filter (fun e => ∀ x ∈ e, x ∈ S)

/-- The unit pairs of `A` with exactly one end in `S`; their number is ∂(S). -/
noncomputable def edgesLeaving (A S : Finset ℝ²) : Finset (Sym2 ℝ²) :=
  (unitEdges A).filter (fun e => (∃ x ∈ e, x ∈ S) ∧ ∃ x ∈ e, x ∉ S)

/-- The unit pairs of `A` with at least one end in `S`. -/
noncomputable def edgesMeeting (A S : Finset ℝ²) : Finset (Sym2 ℝ²) :=
  (unitEdges A).filter (fun e => ∃ x ∈ e, x ∈ S)

theorem edgesWithin_subset (A S : Finset ℝ²) : edgesWithin A S ⊆ unitEdges A :=
  Finset.filter_subset _ _

theorem edgesLeaving_subset (A S : Finset ℝ²) : edgesLeaving A S ⊆ unitEdges A :=
  Finset.filter_subset _ _

theorem edgesMeeting_subset (A S : Finset ℝ²) : edgesMeeting A S ⊆ unitEdges A :=
  Finset.filter_subset _ _

theorem mk_mem_edgesWithin (A S : Finset ℝ²) (p q : ℝ²) :
    s(p, q) ∈ edgesWithin A S ↔ (p ∈ A ∧ q ∈ A ∧ dist p q = 1) ∧ p ∈ S ∧ q ∈ S := by
  unfold edgesWithin
  rw [Finset.mem_filter, mk_mem_unitEdges, sym2_forall_mem S p q]

theorem mk_mem_edgesLeaving (A S : Finset ℝ²) (p q : ℝ²) :
    s(p, q) ∈ edgesLeaving A S ↔
      (p ∈ A ∧ q ∈ A ∧ dist p q = 1) ∧ ((p ∈ S ∧ q ∉ S) ∨ (p ∉ S ∧ q ∈ S)) := by
  unfold edgesLeaving
  rw [Finset.mem_filter, mk_mem_unitEdges, sym2_exists_mem S p q, sym2_exists_not_mem S p q]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hp | hq, hp' | hq'⟩
    · exact absurd hp hp'
    · exact Or.inl ⟨hp, hq'⟩
    · exact Or.inr ⟨hp', hq⟩
    · exact absurd hq hq'
  · rintro (⟨hp, hq⟩ | ⟨hp, hq⟩)
    · exact ⟨Or.inl hp, Or.inr hq⟩
    · exact ⟨Or.inr hq, Or.inl hp⟩

theorem mk_mem_edgesMeeting (A S : Finset ℝ²) (p q : ℝ²) :
    s(p, q) ∈ edgesMeeting A S ↔ (p ∈ A ∧ q ∈ A ∧ dist p q = 1) ∧ (p ∈ S ∨ q ∈ S) := by
  unfold edgesMeeting
  rw [Finset.mem_filter, mk_mem_unitEdges, sym2_exists_mem S p q]

/-- The unit pairs meeting `S` are those inside `S` and those leaving `S`:
`|Q| = e(S) + ∂(S)`. -/
theorem card_edgesMeeting (A S : Finset ℝ²) :
    (edgesMeeting A S).card = (edgesWithin A S).card + (edgesLeaving A S).card := by
  have hdisj : Disjoint (edgesWithin A S) (edgesLeaving A S) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨p, q, hpq, -⟩ := exists_rep_of_mem_unitEdges A e (edgesWithin_subset A S h1)
    rw [hpq, mk_mem_edgesWithin] at h1
    rw [hpq, mk_mem_edgesLeaving] at h2
    obtain ⟨-, hp, hq⟩ := h1
    rcases h2.2 with ⟨-, hq'⟩ | ⟨hp', -⟩
    · exact hq' hq
    · exact hp' hp
  have hunion : edgesMeeting A S = edgesWithin A S ∪ edgesLeaving A S := by
    ext e
    rw [Finset.mem_union]
    by_cases he : e ∈ unitEdges A
    · obtain ⟨p, q, hpq, -⟩ := exists_rep_of_mem_unitEdges A e he
      rw [hpq, mk_mem_edgesMeeting, mk_mem_edgesWithin, mk_mem_edgesLeaving]
      constructor
      · rintro ⟨h, hor⟩
        by_cases hp : p ∈ S
        · by_cases hq : q ∈ S
          · exact Or.inl ⟨h, hp, hq⟩
          · exact Or.inr ⟨h, Or.inl ⟨hp, hq⟩⟩
        · exact Or.inr ⟨h, Or.inr ⟨hp, hor.resolve_left hp⟩⟩
      · rintro (⟨h, hp, -⟩ | ⟨h, ⟨hp, -⟩ | ⟨-, hq⟩⟩)
        · exact ⟨h, Or.inl hp⟩
        · exact ⟨h, Or.inl hp⟩
        · exact ⟨h, Or.inr hq⟩
    · constructor
      · intro h
        exact absurd (edgesMeeting_subset A S h) he
      · rintro (h | h)
        · exact absurd (edgesWithin_subset A S h) he
        · exact absurd (edgesLeaving_subset A S h) he
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/- ### Ordered pairs -/

/-- The ordered unit pairs of `A` inside `S`. -/
noncomputable def pairsWithin (A S : Finset ℝ²) : Finset (ℝ² × ℝ²) :=
  (unitPairs A).filter (fun z => z.1 ∈ S ∧ z.2 ∈ S)

/-- The ordered unit pairs of `A` from `S` to its complement. -/
noncomputable def pairsLeaving (A S : Finset ℝ²) : Finset (ℝ² × ℝ²) :=
  (unitPairs A).filter (fun z => z.1 ∈ S ∧ z.2 ∉ S)

theorem mem_pairsWithin (A S : Finset ℝ²) (p q : ℝ²) :
    (p, q) ∈ pairsWithin A S ↔ (p ∈ A ∧ q ∈ A ∧ dist p q = 1) ∧ p ∈ S ∧ q ∈ S := by
  simp only [pairsWithin, Finset.mem_filter, mem_unitPairs]

theorem mem_pairsLeaving (A S : Finset ℝ²) (p q : ℝ²) :
    (p, q) ∈ pairsLeaving A S ↔ (p ∈ A ∧ q ∈ A ∧ dist p q = 1) ∧ p ∈ S ∧ q ∉ S := by
  simp only [pairsLeaving, Finset.mem_filter, mem_unitPairs]

/-- Each unordered unit pair inside `S` is counted twice as an ordered pair. -/
theorem card_pairsWithin (A S : Finset ℝ²) :
    (pairsWithin A S).card = 2 * (edgesWithin A S).card := by
  have hmaps : ∀ z ∈ pairsWithin A S, s(z.1, z.2) ∈ edgesWithin A S := by
    intro z hz
    exact (mk_mem_edgesWithin A S z.1 z.2).2 ((mem_pairsWithin A S z.1 z.2).1 hz)
  have hcount := Finset.card_eq_sum_card_fiberwise
    (f := fun z : ℝ² × ℝ² => s(z.1, z.2)) (s := pairsWithin A S) (t := edgesWithin A S) hmaps
  rw [hcount, Finset.sum_const_nat (m := 2), mul_comm]
  intro e he
  obtain ⟨p, q, hpq, -⟩ := exists_rep_of_mem_unitEdges A e (edgesWithin_subset A S he)
  rw [hpq] at he ⊢
  obtain ⟨h, hp, hq⟩ := (mk_mem_edgesWithin A S p q).1 he
  have hne : p ≠ q := by
    intro hEq
    have hd := h.2.2
    rw [hEq, dist_self] at hd
    exact zero_ne_one hd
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
      exact ⟨(mem_pairsWithin A S p q).2 ⟨h, hp, hq⟩, rfl⟩
    · rw [hz]
      exact ⟨(mem_pairsWithin A S q p).2
        ⟨⟨h.2.1, h.1, by rw [dist_comm]; exact h.2.2⟩, hq, hp⟩, Sym2.eq_swap⟩

/-- Each unordered unit pair with exactly one end in `S` is one ordered pair from `S` outwards. -/
theorem card_pairsLeaving (A S : Finset ℝ²) :
    (pairsLeaving A S).card = (edgesLeaving A S).card := by
  refine Finset.card_bij (fun z _ => s(z.1, z.2)) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hz1, hz2, hz3⟩ := (mem_pairsLeaving A S z.1 z.2).1 hz
    exact (mk_mem_edgesLeaving A S z.1 z.2).2 ⟨hz1, Or.inl ⟨hz2, hz3⟩⟩
  · intro z hz z' hz' heq
    have heq' : s(z.1, z.2) = s(z'.1, z'.2) := heq
    obtain ⟨-, hz2, -⟩ := (mem_pairsLeaving A S z.1 z.2).1 hz
    obtain ⟨-, -, hz3'⟩ := (mem_pairsLeaving A S z'.1 z'.2).1 hz'
    rcases Sym2.eq_iff.mp heq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · rw [h1] at hz2
      exact absurd hz2 hz3'
  · intro e he
    obtain ⟨p, q, hpq, -⟩ := exists_rep_of_mem_unitEdges A e (edgesLeaving_subset A S he)
    rw [hpq] at he ⊢
    obtain ⟨h, hor⟩ := (mk_mem_edgesLeaving A S p q).1 he
    rcases hor with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact ⟨(p, q), (mem_pairsLeaving A S p q).2 ⟨h, hp, hq⟩, rfl⟩
    · exact ⟨(q, p), (mem_pairsLeaving A S q p).2
        ⟨⟨h.2.1, h.1, by rw [dist_comm]; exact h.2.2⟩, hq, hp⟩, Sym2.eq_swap⟩

/- ### Degrees -/

/-- For `S ⊆ A`, the sum of the unit degrees over `S` is the number of ordered unit pairs of `A`
that start in `S`. -/
theorem sum_unitDegree_eq_pairs (A S : Finset ℝ²) (hS : S ⊆ A) :
    ∑ p ∈ S, unitDegree A p = (pairsWithin A S).card + (pairsLeaving A S).card := by
  have hO : (pairsWithin A S).card + (pairsLeaving A S).card =
      ((unitPairs A).filter (fun z => z.1 ∈ S)).card := by
    have h1 : pairsWithin A S =
        ((unitPairs A).filter (fun z => z.1 ∈ S)).filter (fun z => z.2 ∈ S) := by
      ext z
      simp only [pairsWithin, Finset.mem_filter, and_assoc]
    have h2 : pairsLeaving A S =
        ((unitPairs A).filter (fun z => z.1 ∈ S)).filter (fun z => ¬ z.2 ∈ S) := by
      ext z
      simp only [pairsLeaving, Finset.mem_filter, and_assoc]
    rw [h1, h2]
    exact Finset.card_filter_add_card_filter_not _
  rw [hO]
  have hmaps : ∀ z ∈ (unitPairs A).filter (fun z => z.1 ∈ S), z.1 ∈ S :=
    fun z hz => (Finset.mem_filter.1 hz).2
  have hcount := Finset.card_eq_sum_card_fiberwise (f := fun z : ℝ² × ℝ² => z.1)
    (s := (unitPairs A).filter (fun z => z.1 ∈ S)) (t := S) hmaps
  rw [hcount]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  unfold unitDegree
  refine Finset.card_bij (fun q _ => (p, q)) ?_ ?_ ?_
  · intro q hq
    obtain ⟨hqA, hpq⟩ := Finset.mem_filter.1 hq
    exact Finset.mem_filter.2
      ⟨Finset.mem_filter.2 ⟨(mem_unitPairs A p q).2 ⟨hS hp, hqA, hpq⟩, hp⟩, rfl⟩
  · intro a _ b _ hab
    exact (Prod.mk.inj hab).2
  · intro z hz
    obtain ⟨hz1, hzp⟩ := Finset.mem_filter.1 hz
    obtain ⟨hz2, -⟩ := Finset.mem_filter.1 hz1
    obtain ⟨-, hzA, hzd⟩ := (mem_unitPairs A z.1 z.2).1 hz2
    have hzp' : z.1 = p := hzp
    rw [hzp'] at hzd
    exact ⟨z.2, Finset.mem_filter.2 ⟨hzA, hzd⟩, Prod.ext hzp'.symm rfl⟩

/-- **The degree identity** on a set `S ⊆ A`: `Σ_{p ∈ S} deg p = 2 e(S) + ∂(S)`. -/
theorem sum_unitDegree (A S : Finset ℝ²) (hS : S ⊆ A) :
    ∑ p ∈ S, unitDegree A p = 2 * (edgesWithin A S).card + (edgesLeaving A S).card := by
  rw [sum_unitDegree_eq_pairs A S hS, card_pairsWithin, card_pairsLeaving]

end Erdos99Lean
