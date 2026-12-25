module

public import Erdos99Lean.FaceWalk
public import E99Hoop.Basic

@[expose] public section

/-!
# E99Hoop, Section 1: the directed sides of a convex polygon (Lean push HSECA)

A convex polygon is its corner set `X : Finset ℝ²` with `InConvexPosition X` and `3 ≤ X.card` (`Erdos99Lean.FaceWalk`);
`IsSide X a b` says that `a → b` is a side with all of `X` on its closed left.

* `ccwSides X`: the finset of the directed sides (counterclockwise); `card_ccwSides`: as many as corners.
* `sum_ccwSides_sub`: the side vectors add up to 0.
* `sum_fst`, `sum_snd`: a sum over the sides of a function of the first (second) corner is the sum over the corners.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition polySucc isSide_polySucc polySucc_mem polySucc_injOn)

namespace E99Hoop.SecOne

/-- The directed sides of the convex polygon with corner set `X`, counterclockwise. -/
noncomputable def ccwSides (X : Finset ℝ²) : Finset (ℝ² × ℝ²) :=
  (X ×ˢ X).filter (fun p => IsSide X p.1 p.2)

theorem mem_ccwSides {X : Finset ℝ²} {p : ℝ² × ℝ²} : p ∈ ccwSides X ↔ IsSide X p.1 p.2 := by
  unfold ccwSides
  rw [Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.1, h.2.1⟩, h⟩⟩

theorem ccwSides_eq_image {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) :
    ccwSides X = X.image (fun a => (a, polySucc X a)) := by
  ext ⟨a, b⟩
  rw [mem_ccwSides, Finset.mem_image]
  constructor
  · intro h
    exact ⟨a, h.1, Prod.ext rfl ((isSide_polySucc hX h3 h.1).succ_unique hX h)⟩
  · rintro ⟨c, hc, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact isSide_polySucc hX h3 hc

theorem sum_ccwSides {M : Type*} [AddCommMonoid M] {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
    (f : ℝ² × ℝ² → M) : ∑ p ∈ ccwSides X, f p = ∑ a ∈ X, f (a, polySucc X a) := by
  rw [ccwSides_eq_image hX h3, Finset.sum_image]
  intro a _ b _ h
  exact (Prod.ext_iff.1 h).1

theorem card_ccwSides {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) :
    (ccwSides X).card = X.card := by
  rw [Finset.card_eq_sum_ones, sum_ccwSides hX h3, ← Finset.card_eq_sum_ones]

theorem image_polySucc {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) :
    X.image (polySucc X) = X := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact polySucc_mem hX h3 ha
  · rw [Finset.card_image_of_injOn]
    intro a ha b hb h
    exact polySucc_injOn hX h3 ha hb h

theorem sum_fst {M : Type*} [AddCommMonoid M] {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
    (f : ℝ² → M) : ∑ p ∈ ccwSides X, f p.1 = ∑ a ∈ X, f a := sum_ccwSides hX h3 _

theorem sum_snd {M : Type*} [AddCommMonoid M] {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card)
    (f : ℝ² → M) : ∑ p ∈ ccwSides X, f p.2 = ∑ a ∈ X, f a := by
  rw [sum_ccwSides hX h3]
  conv_rhs => rw [← image_polySucc hX h3]
  rw [Finset.sum_image]
  intro a ha b hb h
  exact polySucc_injOn hX h3 ha hb h

/-- The side vectors of a convex polygon add up to 0. -/
theorem sum_ccwSides_sub {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) :
    ∑ p ∈ ccwSides X, (p.2 - p.1) = 0 := by
  rw [Finset.sum_sub_distrib, sum_fst hX h3 (fun a => a), sum_snd hX h3 (fun a => a), sub_self]

/-- Every corner is the end of exactly one side. -/
theorem exists_pred {X : Finset ℝ²} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {b : ℝ²} (hb : b ∈ X) :
    ∃ a, IsSide X a b := by
  rw [← image_polySucc hX h3] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨a, isSide_polySucc hX h3 ha⟩

end E99Hoop.SecOne
