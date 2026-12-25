module

public import Erdos99Lean.M1

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3: the sub-patch count for every set in normal form

Workspace file `data/erdos-99/lean/Erdos99Lean/NF.lean` (stage 3, first push, 2026-12-03).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

`M1.lean` proves `MANTLE:M1` (a), (b) for lex-minimal optima on the Factory's `pinned_locking`,
which needs the connectedness of the whole core and so the lex-minimal class. This file proves
the same for the class the registry row names, every set in normal form, component by component
as in the prose. No theorem here assumes optimality: the property (NF) alone is used.

## Credit

The Factory Droid chain (`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`,
Apache-2.0, vendored unchanged in `data/erdos-99/lean/vendor/factory/`) has the half-plane
property and the three neighbours for contact-minimal sets only
(`E99.ContactMinimal.unit_neighbours_not_in_half_plane`, `three_unit_neighbours`). The proofs of
`IsNormalForm.not_in_closed_half_plane` and `IsNormalForm.exists_three_unit_neighbours` follow
theirs, with the hypothesis weakened to (NF). Lemmas of theirs used and not re-proved, all
stated there for arbitrary finite sets: `E99.ContactMinimal.exists_perp`,
`E99.Skeleton.exists_support_of_mem_frontier`, `E99.Skeleton.mem_extremePoints_of_dist_eq_diam`.
The counting step is `sub_patch_count_of_isPinned` of `M1.lean` (see the credit there).

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `P:Proposition 5(b)`, second half, in the row's own class (every set in normal form): a
  non-diametral point is a rattler or has at least 3 unit neighbours, not all in any closed
  half-plane: `IsNormalForm.not_in_closed_half_plane`,
  `IsNormalForm.exists_three_unit_neighbours`, `IsNormalForm.three_le_unitDegree`. The first half
  (the strictly positive stress ω) is NOT here.
* `G2:Lemma 13 (a)–(c)`, part (a), in the row's own class (normal form, K a component of the
  unit graph on the core): `IsNormalForm.mem_diamPoints_iff_extremePoint_component`. Parts (b),
  (c) are NOT here.
* `MANTLE:M1` (CONFIRMED, MR, sk10), parts (a) and (b), in the row's own class and a little
  more: `IsNormalForm.sub_patch_count`, `IsNormalForm.sub_patch_count_cyclomatic`. The row asks
  that `A` be optimal and that `S` lie in one component K; neither is needed. Parts (c), (d) are
  NOT here.

## Definitions, in plain words

* `UnitChain A x y`: `x` and `y` are joined by a chain of core points of `A` with consecutive
  distances 1 (the chain may have length 0, so `UnitChain A x x` holds for every `x`).
* `unitComponent A x`: the core points `y` of `A` with `UnitChain A x y`. For a core point `x`
  this is the component of `x` in the unit graph on the core.

## Theorems, in plain words

* `UnitChain.refl`, `UnitChain.tail`: a chain of length 0; a chain extended by one unit step
  between core points.
* `UnitChain.eq_of_forall_unit`: a velocity field that agrees at the two ends of every unit pair
  of `A` agrees at the two ends of every chain.
* `mem_unitComponent`: membership in `unitComponent A x`.

For a finite set `A` in normal form (`IsNormalForm A`, defined in `Bridge.lean`):

* `IsNormalForm.not_in_closed_half_plane`: if `p` is a core point and not diametral, then for
  every vector `w ≠ 0` some unit neighbour `q` of `p` has `⟨q - p, w⟩ > 0`.
* `IsNormalForm.exists_three_unit_neighbours`, `IsNormalForm.three_le_unitDegree`: such a point
  has three distinct unit neighbours; `unitDegree A p ≥ 3`.
* `IsNormalForm.diamPoint_of_extremePoint_component`: a point of a component K that is an
  extreme point of the convex hull of K is diametral.
* `extremePoint_component_of_diamPoint`: conversely, for every finite set `A` (no normal form
  needed), a diametral point of a component K is an extreme point of the convex hull of K.
* `IsNormalForm.mem_diamPoints_iff_extremePoint_component`: **`G2:Lemma 13 (a)–(c)` (a).** A point
  of a component K is diametral if and only if it is an extreme point of the convex hull of K
  (Mathlib's `Set.extremePoints`, the strict reading).
* `IsNormalForm.exists_chain_to_diamPoint`: every core point is joined by a chain to a diametral
  point, that is, every component contains a diametral point.
* `IsNormalForm.isPinned`: the pinned-locking property (`IsPinned`, defined in `M1.lean`): a
  velocity field that is zero at the diametral points and non-negative on every unit pair is
  zero on the core.
* `IsNormalForm.sub_patch_count`: **`MANTLE:M1` (a).** If `S` is a non-empty set of core points
  of `A`, none diametral, then `e(S) + ∂(S) ≥ 2|S| + 1` (the counts of `Counts.lean`).
* `IsNormalForm.sub_patch_count_degree`: `Σ_{v ∈ S} deg v ≥ e(S) + 2|S| + 1`.
* `IsNormalForm.sub_patch_count_cyclomatic`: **`MANTLE:M1` (b).**
  `Σ_{v ∈ S} (deg v - 3) ≥ e(S) - |S| + 1`, in the integers (no connectedness of `S` is needed).
* `IsMinimalOptimum.sub_patch_count`, `IsMinimalOptimum.sub_patch_count_cyclomatic`: the same two
  statements for a minimal optimum, which is in normal form (`IsMinimalOptimum.isNormalForm`).

Dialect: the site checker's (`context/checker-rules.md`); the Factory import comes through
`Bridge.lean` (stage 3 is private).
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### Chains and components of the unit graph on the core -/

/-- `x` and `y` are joined by a chain of core points of `A` with consecutive distances 1. -/
def UnitChain (A : Finset ℝ²) (x y : ℝ²) : Prop :=
  Relation.ReflTransGen (fun a b : ℝ² => a ∈ core A ∧ b ∈ core A ∧ dist a b = 1) x y

theorem UnitChain.refl (A : Finset ℝ²) (x : ℝ²) : UnitChain A x x := by
  unfold UnitChain
  exact Relation.ReflTransGen.refl

theorem UnitChain.tail {A : Finset ℝ²} {x y z : ℝ²} (h : UnitChain A x y) (hy : y ∈ core A)
    (hz : z ∈ core A) (hd : dist y z = 1) : UnitChain A x z := by
  unfold UnitChain at h ⊢
  exact Relation.ReflTransGen.tail h ⟨hy, hz, hd⟩

/-- A field that agrees across every unit pair of `A` agrees at the two ends of a chain. -/
theorem UnitChain.eq_of_forall_unit {A : Finset ℝ²} {x y : ℝ²} (h : UnitChain A x y)
    (v : ℝ² → ℝ²) (hv : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → v p = v q) : v x = v y := by
  unfold UnitChain at h
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    exact ih.trans (hv _ (core_subset A hstep.1) _ (core_subset A hstep.2.1) hstep.2.2)

/-- The core points joined to `x` by a chain: the component of `x` in the unit graph on the
core. -/
noncomputable def unitComponent (A : Finset ℝ²) (x : ℝ²) : Finset ℝ² :=
  (core A).filter (fun y => UnitChain A x y)

theorem mem_unitComponent (A : Finset ℝ²) (x y : ℝ²) :
    y ∈ unitComponent A x ↔ y ∈ core A ∧ UnitChain A x y := by
  unfold unitComponent
  exact Finset.mem_filter

/- ### `P:Proposition 5(b)`, second half, for every set in normal form -/

/-- **`P:Proposition 5(b)`, second half.** In a set in normal form the unit neighbours of a
non-diametral core point `p` lie in no closed half-plane through `p`: for every `w ≠ 0` some unit
neighbour `q` has `⟨q - p, w⟩ > 0`. -/
theorem IsNormalForm.not_in_closed_half_plane {A : Finset ℝ²} (hA : IsNormalForm A) (p : ℝ²)
    (hp : p ∈ core A) (hpd : p ∉ diamPoints A) (w : ℝ²) (hw : w ≠ 0) :
    ∃ q ∈ A, dist p q = 1 ∧ 0 < inner ℝ (q - p) w := by
  by_contra hcon
  have hcon' : ∀ q ∈ A, dist p q = 1 → inner ℝ (q - p) w ≤ 0 := by
    intro q hq hpq
    by_contra hneg
    exact hcon ⟨q, hq, hpq, not_le.mp hneg⟩
  obtain ⟨hpA, q₀, hq₀, hpq₀⟩ := (mem_core A p).1 hp
  -- the velocity field: `w` at `p`, zero elsewhere
  obtain ⟨v, hvp, hv0⟩ : ∃ v : ℝ² → ℝ², v p = w ∧ ∀ x, x ≠ p → v x = 0 :=
    ⟨fun x => if x = p then w else 0, if_pos rfl, fun x hx => if_neg hx⟩
  have hunit : ∀ a ∈ A, ∀ b ∈ A, dist a b = 1 → 0 ≤ inner ℝ (a - b) (v a - v b) := by
    intro a ha b hb hab
    by_cases hap : a = p
    · by_cases hbp : b = p
      · have h0 : v a - v b = 0 := by rw [hap, hbp, sub_self]
        rw [h0, inner_zero_right]
      · have h1 := hcon' b hb (by rw [← hap]; exact hab)
        have h2 : inner ℝ (p - b) w = - inner ℝ (b - p) w := by
          rw [← inner_neg_left, neg_sub]
        rw [hap, hvp, hv0 b hbp, sub_zero, h2]
        linarith
    · by_cases hbp : b = p
      · have h1 := hcon' a ha (by rw [dist_comm, ← hbp]; exact hab)
        rw [hbp, hvp, hv0 a hap, zero_sub, inner_neg_right]
        linarith
      · rw [hv0 a hap, hv0 b hbp, sub_self, inner_zero_right]
  have hdiam : ∀ a ∈ A, ∀ b ∈ A, dist a b = Metric.diam (A : Set ℝ²) → v a = v b := by
    intro a ha b hb hab
    have hap : a ≠ p := by
      intro h
      rw [h] at hab
      exact hpd ((mem_diamPoints A p).2 ⟨hpA, b, hb, hab⟩)
    have hbp : b ≠ p := by
      intro h
      rw [h, dist_comm] at hab
      exact hpd ((mem_diamPoints A p).2 ⟨hpA, a, ha, hab⟩)
    rw [hv0 a hap, hv0 b hbp]
  have hv := hA v hunit hdiam p hpA q₀ hq₀ hpq₀
  have hq₀p : q₀ ≠ p := by
    intro h
    rw [h, dist_self] at hpq₀
    exact zero_ne_one hpq₀
  rw [hvp, hv0 q₀ hq₀p] at hv
  exact hw hv

/-- **`P:Proposition 5(b)`, second half.** In a set in normal form a non-diametral core point has
three distinct unit neighbours. -/
theorem IsNormalForm.exists_three_unit_neighbours {A : Finset ℝ²} (hA : IsNormalForm A)
    (p : ℝ²) (hp : p ∈ core A) (hpd : p ∉ diamPoints A) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      dist p a = 1 ∧ dist p b = 1 ∧ dist p c = 1 := by
  obtain ⟨-, a, ha, hpa⟩ := (mem_core A p).1 hp
  have hne : a - p ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h, dist_self] at hpa
    exact zero_ne_one hpa
  obtain ⟨w, hw, hperp⟩ := E99.ContactMinimal.exists_perp hne
  obtain ⟨b, hb, hpb, hbpos⟩ := hA.not_in_closed_half_plane p hp hpd w hw
  obtain ⟨c, hc, hpc, hcpos⟩ :=
    hA.not_in_closed_half_plane p hp hpd (-w) (neg_ne_zero.mpr hw)
  rw [inner_neg_right] at hcpos
  refine ⟨a, ha, b, hb, c, hc, ?_, ?_, ?_, hpa, hpb, hpc⟩
  · intro h
    rw [← h, hperp] at hbpos
    exact lt_irrefl 0 hbpos
  · intro h
    rw [← h, hperp] at hcpos
    linarith
  · intro h
    rw [h] at hbpos
    linarith

/-- The same as a count: unit degree at least 3. -/
theorem IsNormalForm.three_le_unitDegree {A : Finset ℝ²} (hA : IsNormalForm A)
    (p : ℝ²) (hp : p ∈ core A) (hpd : p ∉ diamPoints A) : 3 ≤ unitDegree A p := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hpa, hpb, hpc⟩ :=
    hA.exists_three_unit_neighbours p hp hpd
  unfold unitDegree
  exact Finset.two_lt_card.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hpa⟩,
    b, Finset.mem_filter.mpr ⟨hb, hpb⟩, c, Finset.mem_filter.mpr ⟨hc, hpc⟩, hab, hac, hbc⟩

/- ### `G2:Lemma 13 (a)–(c)`, part (a), for a component of a set in normal form -/

/-- In a set in normal form, a point of a component `K` that is an extreme point of the convex
hull of `K` is diametral. -/
theorem IsNormalForm.diamPoint_of_extremePoint_component {A : Finset ℝ²} (hA : IsNormalForm A)
    (x t : ℝ²) (ht : t ∈ unitComponent A x)
    (hext : t ∈ Set.extremePoints ℝ (convexHull ℝ (unitComponent A x : Set ℝ²))) :
    t ∈ diamPoints A := by
  obtain ⟨htC, htchain⟩ := (mem_unitComponent A x t).1 ht
  by_contra htd
  have hfr : t ∈ frontier (convexHull ℝ ((unitComponent A x : Finset ℝ²) : Set ℝ²)) :=
    ⟨subset_closure hext.1, fun hi =>
      Set.disjoint_left.mp (disjoint_interior_extremePoints _) hi hext⟩
  obtain ⟨w, hw, hsupp⟩ := E99.Skeleton.exists_support_of_mem_frontier hfr
  obtain ⟨q, hq, htq, hpos⟩ := hA.not_in_closed_half_plane t htC htd w hw
  have htA : t ∈ A := core_subset A htC
  have hqC : q ∈ core A := (mem_core A q).2 ⟨hq, t, htA, by rw [dist_comm]; exact htq⟩
  have hqK : q ∈ unitComponent A x :=
    (mem_unitComponent A x q).2 ⟨hqC, htchain.tail htC hqC htq⟩
  exact absurd (hsupp q hqK) (not_le.mpr hpos)

/-- In any finite set, a diametral point of a component `K` is an extreme point of the convex
hull of `K`. -/
theorem extremePoint_component_of_diamPoint (A : Finset ℝ²) (x t : ℝ²)
    (ht : t ∈ unitComponent A x) (htd : t ∈ diamPoints A) :
    t ∈ Set.extremePoints ℝ (convexHull ℝ (unitComponent A x : Set ℝ²)) := by
  obtain ⟨htC, -⟩ := (mem_unitComponent A x t).1 ht
  obtain ⟨htA, q, hq, htq⟩ := (mem_core A t).1 htC
  obtain ⟨-, b, hb, htb⟩ := (mem_diamPoints A t).1 htd
  have hne : t ≠ b := by
    intro h
    have h1 := dist_le_diam A t q htA hq
    rw [h, dist_self] at htb
    rw [htq, ← htb] at h1
    exact absurd h1 (by norm_num)
  have hextA : t ∈ Set.extremePoints ℝ (convexHull ℝ (A : Set ℝ²)) :=
    E99.Skeleton.mem_extremePoints_of_dist_eq_diam htA hb htb hne
  have hsub : convexHull ℝ (unitComponent A x : Set ℝ²) ⊆ convexHull ℝ (A : Set ℝ²) :=
    convexHull_mono (fun y hy => core_subset A ((mem_unitComponent A x y).1 hy).1)
  exact inter_extremePoints_subset_extremePoints_of_subset hsub
    ⟨subset_convexHull ℝ _ (Finset.mem_coe.2 ht), hextA⟩

/-- **`G2:Lemma 13 (a)–(c)`, part (a).** In a set in normal form, a point of a component `K` of
the unit graph on the core is diametral if and only if it is an extreme point of the convex hull
of `K`. -/
theorem IsNormalForm.mem_diamPoints_iff_extremePoint_component {A : Finset ℝ²}
    (hA : IsNormalForm A) (x t : ℝ²) (ht : t ∈ unitComponent A x) :
    t ∈ diamPoints A ↔
      t ∈ Set.extremePoints ℝ (convexHull ℝ (unitComponent A x : Set ℝ²)) :=
  ⟨fun htd => extremePoint_component_of_diamPoint A x t ht htd,
    fun hext => hA.diamPoint_of_extremePoint_component x t ht hext⟩

/-- In a set in normal form every core point is joined by a chain to a diametral point: every
component of the unit graph on the core contains a diametral point. -/
theorem IsNormalForm.exists_chain_to_diamPoint {A : Finset ℝ²} (hA : IsNormalForm A) (x : ℝ²)
    (hx : x ∈ core A) : ∃ t ∈ diamPoints A, UnitChain A x t := by
  have hxK : x ∈ unitComponent A x := (mem_unitComponent A x x).2 ⟨hx, UnitChain.refl A x⟩
  have hcomp : IsCompact (convexHull ℝ (unitComponent A x : Set ℝ²)) :=
    (unitComponent A x).finite_toSet.isCompact_convexHull ℝ
  obtain ⟨t, ht⟩ := hcomp.extremePoints_nonempty
    ⟨x, subset_convexHull ℝ _ (Finset.mem_coe.2 hxK)⟩
  have htK : t ∈ unitComponent A x := Finset.mem_coe.1 (extremePoints_convexHull_subset ht)
  exact ⟨t, hA.diamPoint_of_extremePoint_component x t htK ht,
    ((mem_unitComponent A x t).1 htK).2⟩

/- ### `MANTLE:M1` (a), (b) for every set in normal form -/

/-- A set in normal form has the pinned-locking property: a velocity field that is zero at the
diametral points and non-negative on every unit pair is zero on the core. -/
theorem IsNormalForm.isPinned {A : Finset ℝ²} (hA : IsNormalForm A) : IsPinned A := by
  intro v hH hunit x hx
  have hv := hA v hunit (fun p hp q hq hpq => by
    rw [hH p ((mem_diamPoints A p).2 ⟨hp, q, hq, hpq⟩),
      hH q ((mem_diamPoints A q).2 ⟨hq, p, hp, by rw [dist_comm]; exact hpq⟩)])
  obtain ⟨t, ht, hchain⟩ := hA.exists_chain_to_diamPoint x hx
  rw [hchain.eq_of_forall_unit v hv]
  exact hH t ht

/-- **`MANTLE:M1` (a), for every set in normal form.** If `S` is a non-empty set of non-diametral
core points of a set `A` in normal form, then `e(S) + ∂(S) ≥ 2|S| + 1`. -/
theorem IsNormalForm.sub_patch_count {A : Finset ℝ²} (hA : IsNormalForm A) (S : Finset ℝ²)
    (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    2 * S.card + 1 ≤ (edgesWithin A S).card + (edgesLeaving A S).card :=
  sub_patch_count_of_isPinned hA.isPinned S hne hSC hST

/-- `MANTLE:M1` (a), second equivalent form, for every set in normal form:
`Σ_{v ∈ S} deg v ≥ e(S) + 2|S| + 1`. -/
theorem IsNormalForm.sub_patch_count_degree {A : Finset ℝ²} (hA : IsNormalForm A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    (edgesWithin A S).card + 2 * S.card + 1 ≤ ∑ p ∈ S, unitDegree A p :=
  degree_of_count A S (fun _ hp => core_subset A (hSC hp)) (hA.sub_patch_count S hne hSC hST)

/-- **`MANTLE:M1` (b), for every set in normal form.**
`Σ_{v ∈ S} (deg v - 3) ≥ e(S) - |S| + 1`, in the integers. -/
theorem IsNormalForm.sub_patch_count_cyclomatic {A : Finset ℝ²} (hA : IsNormalForm A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    ((edgesWithin A S).card : ℤ) - (S.card : ℤ) + 1 ≤ ∑ p ∈ S, ((unitDegree A p : ℤ) - 3) :=
  cyclomatic_of_count A S (fun _ hp => core_subset A (hSC hp))
    (hA.sub_patch_count S hne hSC hST)

/-- `MANTLE:M1` (a) for a minimal optimum. -/
theorem IsMinimalOptimum.sub_patch_count {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A)
    (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A) (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    2 * S.card + 1 ≤ (edgesWithin A S).card + (edgesLeaving A S).card :=
  h.isNormalForm.sub_patch_count S hne hSC hST

/-- `MANTLE:M1` (b) for a minimal optimum. -/
theorem IsMinimalOptimum.sub_patch_count_cyclomatic {n : ℕ} {A : Finset ℝ²}
    (h : IsMinimalOptimum n A) (S : Finset ℝ²) (hne : S.Nonempty) (hSC : S ⊆ core A)
    (hST : ∀ p ∈ S, p ∉ diamPoints A) :
    ((edgesWithin A S).card : ℤ) - (S.card : ℤ) + 1 ≤ ∑ p ∈ S, ((unitDegree A p : ℤ) - 3) :=
  h.isNormalForm.sub_patch_count_cyclomatic S hne hSC hST

end Erdos99Lean
