module

public import Erdos99Lean.Z3

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3: `WALLS2:Z3` corollary (b), the hull form

Workspace file `data/erdos-99/lean/Erdos99Lean/Z3Hull.lean` (stage 3, seventh push, 2026-12-04).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

Mathlib only, beyond the earlier files of this folder: Carathéodory with positive weights
(`eq_pos_convex_span_of_mem_convexHull`, `convexHull_eq_union`), the interior of the hull of an
affine basis (`AffineBasis.interior_convexHull`), `AffineIndependent.card_le_finrank_succ`. Push 6's
`IsPinned.exists_diamPoint_mem_unitComp` (every component of `G` meets `T`, referee sk39's lemma) and
push 4's `meets_frontier_of_isPreconnected`, `subset_coreFace` and T0. No Factory declaration is
named in this file.

## Setting and words

As in `Z3.lean`. `innerBody A ρ` is the inner parallel body `{z : B(z, ρ) ⊆ conv A}`;
`freeCentres A ρ` is the prose's `Ω_ρ = {z : B(z, ρ) ⊆ conv A and B(z, ρ) misses G}` (open discs).

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `WALLS2:Z3`, corollary (b) (the hull form): `IsPinned.hull_form` (pinned, every bounded face with a
  face polygon), `IsNormalForm.hull_form` (`ρ > 0`, `ρ² > 4|C| - 31/4`) and
  `IsNormalForm.hull_form_of_le` (the registry's `ρ ≥ 2√|C|`).

## Theorems, in plain words

* `exists_mem_segment_of_not_mem_interior`: a point of `conv s` in the plane that is not interior to
  it lies on a segment between two points of `s`.
* `exists_isPreconnected_of_chain`: a chain of unit steps in the core spans a preconnected part of
  the drawing.
* `IsPinned.exists_isPreconnected_diamPoint`: every point of the drawing is joined to a diametral
  point by a preconnected part of the drawing (pinned `A`).
* `mem_innerBody`, `convex_innerBody`, `innerBody_subset_interior`: the inner parallel body; it is
  convex and, for `ρ > 0`, inside the interior of `conv A`.
* `mem_freeCentres`, `freeCentres_subset_innerBody`: membership in `Ω_ρ`; `Ω_ρ` lies in the inner
  parallel body.
* `two_le_card_core`: a non-empty core has at least two points.
* `half_lt_of_sq_gt`: `ρ > 0`, `ρ² > 4|C| - 31/4` and a non-empty core give `ρ > 1/2`.
* `IsPinned.segment_freeCentres`: no segment between two points of `Ω_ρ` meets `G`.
* `IsPinned.hull_form`, `IsNormalForm.hull_form`: segments, `conv(Ω_ρ) ∩ G = ∅`, and `conv(Ω_ρ)` in
  one face of `G` when `Ω_ρ` is non-empty.
* `IsNormalForm.hull_form_of_le`: the same for every `ρ ≥ 2√|C|` (no positivity hypothesis).

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### A boundary point of a planar convex hull lies on a segment between two of its points -/

/-- **A point of `conv s` (in the plane) that is not in its interior lies on a segment between two
points of `s`.** By Carathéodory with positive weights (Mathlib's
`eq_pos_convex_span_of_mem_convexHull`): at most three affinely independent points carry it; with
three, all barycentric coordinates are positive and the point is interior
(`AffineBasis.interior_convexHull`); with one or two, it lies on a segment. -/
theorem exists_mem_segment_of_not_mem_interior {s : Set ℝ²} {x : ℝ²}
    (hx : x ∈ convexHull ℝ s) (hxi : x ∉ interior (convexHull ℝ s)) :
    ∃ a ∈ s, ∃ b ∈ s, x ∈ segment ℝ a b := by
  obtain ⟨ι, hι, z, w, hzs, hai, hw0, hw1, hxw⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hcard : Fintype.card ι ≤ 3 := by
    have h1 := hai.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    rw [finrank_euclideanSpace_fin] at h2
    omega
  rcases (show Fintype.card ι = 3 ∨ Fintype.card ι ≤ 2 by omega) with h3 | h2
  · exfalso
    have htot : affineSpan ℝ (Set.range z) = ⊤ := by
      rw [hai.affineSpan_eq_top_iff_card_eq_finrank_add_one, finrank_euclideanSpace_fin, h3]
    let b : AffineBasis ι ℝ ℝ² := ⟨z, hai, htot⟩
    have hbz : ⇑b = z := rfl
    have hxa : x = Finset.univ.affineCombination ℝ z w := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
      exact hxw.symm
    have hcoord : ∀ i, 0 < b.coord i x := by
      intro i
      rw [hxa, ← hbz, b.coord_apply_combination_of_mem (Finset.mem_univ i) hw1]
      exact hw0 i
    have hint : x ∈ interior (convexHull ℝ (Set.range b)) := by
      rw [b.interior_convexHull]
      exact hcoord
    rw [hbz] at hint
    exact hxi (interior_mono (convexHull_mono hzs) hint)
  · have hpos : 0 < Fintype.card ι := by
      by_contra h0
      have he : IsEmpty ι := Fintype.card_eq_zero_iff.1 (by omega)
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hw1
      exact zero_ne_one hw1
    rcases (show Fintype.card ι = 1 ∨ Fintype.card ι = 2 by omega) with h1 | h2'
    · rw [← Finset.card_univ] at h1
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
      rw [hi, Finset.sum_singleton] at hw1 hxw
      rw [hw1, one_smul] at hxw
      exact ⟨z i, hzs ⟨i, rfl⟩, z i, hzs ⟨i, rfl⟩, hxw ▸ left_mem_segment ℝ _ _⟩
    · rw [← Finset.card_univ] at h2'
      obtain ⟨i, j, hij, hu⟩ := Finset.card_eq_two.1 h2'
      rw [hu, Finset.sum_pair hij] at hw1 hxw
      exact ⟨z i, hzs ⟨i, rfl⟩, z j, hzs ⟨j, rfl⟩,
        ⟨w i, w j, (hw0 i).le, (hw0 j).le, hw1, hxw⟩⟩

/- ### The drawing of a component as a preconnected set -/

/-- **A chain of unit steps in the core spans a preconnected part of the drawing:** if
`ReflTransGen` of unit steps in `C` leads from `a` to `w`, and `a` lies on the drawing, some
preconnected subset of the drawing holds `a` and `w` (a union of unit segments sharing ends). -/
theorem exists_isPreconnected_of_chain {A : Finset ℝ²} {a w : ℝ²} (ha : a ∈ coreDrawingR A)
    (h : Relation.ReflTransGen (fun x y => x ∈ core A ∧ y ∈ core A ∧ dist x y = 1) a w) :
    ∃ S ⊆ coreDrawingR A, IsPreconnected S ∧ a ∈ S ∧ w ∈ S := by
  induction h with
  | refl =>
    exact ⟨{a}, Set.singleton_subset_iff.2 ha, isPreconnected_singleton, rfl, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨S, hSD, hS, haS, hbS⟩ := ih
    refine ⟨S ∪ segment ℝ b c, Set.union_subset hSD ?_, ?_, Or.inl haS,
      Or.inr (right_mem_segment ℝ b c)⟩
    · intro x hx
      exact (mem_coreDrawingR A x).2 (Or.inr ⟨b, hbc.1, c, hbc.2.1, hbc.2.2, hx⟩)
    · exact hS.union b hbS (left_mem_segment ℝ b c) (convex_segment b c).isPreconnected

/-- **Every point of the drawing of `G` is joined, inside the drawing, to a diametral point** (pinned
`A`): some preconnected subset of the drawing holds `x` and a point of `T`. The component of `G`
through `x` holds a diametral point (push 6's `IsPinned.exists_diamPoint_mem_unitComp`), and a chain
of unit segments leads there. -/
theorem IsPinned.exists_isPreconnected_diamPoint {A : Finset ℝ²} (hA : IsPinned A) {x : ℝ²}
    (hx : x ∈ coreDrawingR A) :
    ∃ S ⊆ coreDrawingR A, IsPreconnected S ∧ x ∈ S ∧ ∃ t ∈ diamPoints A, t ∈ S := by
  obtain ⟨a, haC, S₀, hS₀D, hS₀, hxS₀, haS₀⟩ : ∃ a ∈ core A, ∃ S₀ ⊆ coreDrawingR A,
      IsPreconnected S₀ ∧ x ∈ S₀ ∧ a ∈ S₀ := by
    rcases (mem_coreDrawingR A x).1 hx with h | ⟨p, hp, q, hq, hpq, hxs⟩
    · exact ⟨x, h, {x}, Set.singleton_subset_iff.2 hx, isPreconnected_singleton, rfl, rfl⟩
    · refine ⟨p, hp, segment ℝ p q, ?_, (convex_segment p q).isPreconnected, hxs,
        left_mem_segment ℝ p q⟩
      intro w hw
      exact (mem_coreDrawingR A w).2 (Or.inr ⟨p, hp, q, hq, hpq, hw⟩)
  obtain ⟨t, htK, htT⟩ := hA.exists_diamPoint_mem_unitComp haC
  have haD : a ∈ coreDrawingR A := (mem_coreDrawingR A a).2 (Or.inl haC)
  obtain ⟨S, hSD, hS, haS, htS⟩ := exists_isPreconnected_of_chain haD (mem_unitComp_iff.1 htK).2
  exact ⟨S₀ ∪ S, Set.union_subset hS₀D hSD, hS₀.union a haS₀ haS hS, Or.inl hxS₀, t, htT,
    Or.inr htS⟩

/- ### The inner parallel body and the free centres -/

/-- The inner parallel body of `conv A` at depth `ρ`: the centres of open `ρ`-discs inside `conv A`. -/
noncomputable def innerBody (A : Finset ℝ²) (ρ : ℝ) : Set ℝ² :=
  {z | Metric.ball z ρ ⊆ convexHull ℝ (A : Set ℝ²)}

theorem mem_innerBody (A : Finset ℝ²) (ρ : ℝ) (z : ℝ²) :
    z ∈ innerBody A ρ ↔ Metric.ball z ρ ⊆ convexHull ℝ (A : Set ℝ²) := Iff.rfl

/-- The inner parallel body is convex (the stadium). -/
theorem convex_innerBody (A : Finset ℝ²) (ρ : ℝ) : Convex ℝ (innerBody A ρ) :=
  convex_iff_segment_subset.2 fun _ hx _ hy _ hz =>
    ball_subset_of_mem_segment (convex_convexHull ℝ _) hx hy hz

/-- For `ρ > 0`, the inner parallel body lies in the interior of `conv A`. -/
theorem innerBody_subset_interior (A : Finset ℝ²) {ρ : ℝ} (hρ : 0 < ρ) :
    innerBody A ρ ⊆ interior (convexHull ℝ (A : Set ℝ²)) :=
  fun _ hz => interior_maximal hz Metric.isOpen_ball (Metric.mem_ball_self hρ)

/-- `Ω_ρ`: the centres `z` of the open discs `B(z, ρ)` that lie in `conv A` and miss the drawing
of `G`. -/
noncomputable def freeCentres (A : Finset ℝ²) (ρ : ℝ) : Set ℝ² :=
  {z | Metric.ball z ρ ⊆ convexHull ℝ (A : Set ℝ²) ∧ ∀ x ∈ Metric.ball z ρ, x ∉ coreDrawingR A}

theorem mem_freeCentres (A : Finset ℝ²) (ρ : ℝ) (z : ℝ²) :
    z ∈ freeCentres A ρ ↔ Metric.ball z ρ ⊆ convexHull ℝ (A : Set ℝ²) ∧
      ∀ x ∈ Metric.ball z ρ, x ∉ coreDrawingR A := Iff.rfl

theorem freeCentres_subset_innerBody (A : Finset ℝ²) (ρ : ℝ) :
    freeCentres A ρ ⊆ innerBody A ρ := fun _ hz => hz.1

/-- A non-empty core has at least two points (a core point has a unit partner, itself a core
point). -/
theorem two_le_card_core {A : Finset ℝ²} (hC : (core A).Nonempty) : 2 ≤ (core A).card := by
  obtain ⟨p, hp⟩ := hC
  obtain ⟨hpA, q, hqA, hpq⟩ := (mem_core A p).1 hp
  have hqC : q ∈ core A := (mem_core A q).2 ⟨hqA, p, hpA, by rw [dist_comm]; exact hpq⟩
  have hne : p ≠ q := by
    rintro rfl
    rw [dist_self] at hpq
    exact zero_ne_one hpq
  have h1 := Finset.one_lt_card.2 ⟨p, hp, q, hqC, hne⟩
  omega

/-- `ρ > 0` and `ρ² > 4|C| - 31/4` with a non-empty core give `ρ > 1/2`. -/
theorem half_lt_of_sq_gt {A : Finset ℝ²} (hC : (core A).Nonempty) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : 4 * ((core A).card : ℝ) - 31 / 4 < ρ ^ 2) : 1 / 2 < ρ := by
  have h2 : (2 : ℝ) ≤ ((core A).card : ℝ) := by exact_mod_cast two_le_card_core hC
  nlinarith

/- ### `WALLS2:Z3` corollary (b), the hull form -/

/-- **No segment between two free centres meets `G`** (pinned, every bounded face with a face
polygon; `ρ > 0` and `ρ² > 4|C| - 31/4`): `WALLS2:Z3` from either end. -/
theorem IsPinned.segment_freeCentres {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (hpoly : ∀ F ∈ coreFaces A, Bornology.IsBounded F → ∃ P : Finset ℂ, IsFacePolygon A F P)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : 4 * ((core A).card : ℝ) - 31 / 4 < ρ ^ 2)
    {z₁ z₂ : ℝ²} (hz₁ : z₁ ∈ freeCentres A ρ) (hz₂ : z₂ ∈ freeCentres A ρ) :
    ∀ x ∈ segment ℝ z₁ z₂, x ∉ coreDrawingR A := by
  intro x hxs hxD
  have hρ' := half_lt_of_sq_gt (core_nonempty_of_mem_coreDrawingR hxD) hρ0 hρ
  have hb := hA.separation_bound_any hsep htf hpoly ρ hρ' hz₁.1 hz₂.1 ⟨x, hxs, hxD⟩
    (Or.inl hz₁.2)
  linarith

/-- **`WALLS2:Z3` corollary (b), the hull form (pinned, every bounded face with a face polygon).** Let
`ρ > 0` with `ρ² > 4|C| - 31/4` (so every `ρ ≥ 2√|C|` with `ρ > 0`), and let `Ω_ρ` be the set of
centres `z` of open discs `B(z, ρ)` inside `conv A` that miss `G`. Then no segment between two points
of `Ω_ρ` meets `G`, **`conv(Ω_ρ)` misses `G`**, and, if `Ω_ρ` is non-empty, `conv(Ω_ρ)` lies in one
face of `G`. Proof as the prose: a point `p` of `G` in `conv(Ω_ρ)` lies in the hull `Δ` of finitely
many free centres; `Δ` lies in the inner parallel body, inside `int conv A`, so it holds no diametral
point (T0); a preconnected part of the drawing joins `p` to a diametral point, so it meets the
frontier of `Δ`, which lies on segments between free centres: a contradiction. -/
theorem IsPinned.hull_form {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (hpoly : ∀ F ∈ coreFaces A, Bornology.IsBounded F → ∃ P : Finset ℂ, IsFacePolygon A F P)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ : 4 * ((core A).card : ℝ) - 31 / 4 < ρ ^ 2) :
    (∀ z₁ ∈ freeCentres A ρ, ∀ z₂ ∈ freeCentres A ρ, ∀ x ∈ segment ℝ z₁ z₂,
        x ∉ coreDrawingR A) ∧
      (∀ x ∈ convexHull ℝ (freeCentres A ρ), x ∉ coreDrawingR A) ∧
      ((freeCentres A ρ).Nonempty → ∃ F ∈ coreFaces A,
        ∀ x ∈ convexHull ℝ (freeCentres A ρ), Erdos99.toC x ∈ F) := by
  have hseg : ∀ z₁ ∈ freeCentres A ρ, ∀ z₂ ∈ freeCentres A ρ, ∀ x ∈ segment ℝ z₁ z₂,
      x ∉ coreDrawingR A :=
    fun z₁ hz₁ z₂ hz₂ => hA.segment_freeCentres hsep htf hpoly hρ0 hρ hz₁ hz₂
  have hhull : ∀ x ∈ convexHull ℝ (freeCentres A ρ), x ∉ coreDrawingR A := by
    intro p hp hpD
    rw [convexHull_eq_union (𝕜 := ℝ)] at hp
    simp only [Set.mem_iUnion] at hp
    obtain ⟨t, hts, -, hpt⟩ := hp
    have hΔc : IsClosed (convexHull ℝ (t : Set ℝ²)) :=
      (t.finite_toSet.isCompact_convexHull ℝ).isClosed
    have hΔint : convexHull ℝ (t : Set ℝ²) ⊆ interior (convexHull ℝ (A : Set ℝ²)) :=
      (convexHull_min (hts.trans (freeCentres_subset_innerBody A ρ)) (convex_innerBody A ρ)).trans
        (innerBody_subset_interior A hρ0)
    obtain ⟨S, hSD, hS, hpS, t₀, ht₀T, ht₀S⟩ := hA.exists_isPreconnected_diamPoint hpD
    have ht₀Δ : t₀ ∉ convexHull ℝ (t : Set ℝ²) :=
      fun h => diamPoint_not_mem_interior_convexHull A ht₀T (hΔint h)
    obtain ⟨x, hxS, hxfr⟩ := meets_frontier_of_isPreconnected hS hpS hpt ht₀S ht₀Δ
    have hxΔ : x ∈ convexHull ℝ (t : Set ℝ²) := hΔc.closure_eq ▸ frontier_subset_closure hxfr
    have hxni : x ∉ interior (convexHull ℝ (t : Set ℝ²)) := by
      rw [← closure_sdiff_interior] at hxfr
      exact hxfr.2
    obtain ⟨a, ha, b, hb, hxab⟩ := exists_mem_segment_of_not_mem_interior hxΔ hxni
    exact hseg a (hts ha) b (hts hb) x hxab (hSD hxS)
  refine ⟨hseg, hhull, ?_⟩
  rintro ⟨z, hz⟩
  have hzD : z ∉ coreDrawingR A := hz.2 z (Metric.mem_ball_self hρ0)
  obtain ⟨F, hF, hzF⟩ := exists_mem_coreFace hzD
  exact ⟨F, hF, subset_coreFace hF (convex_convexHull ℝ _).isPreconnected hhull
    (subset_convexHull ℝ _ hz) hzF⟩

/-- **`WALLS2:Z3` corollary (b), the hull form, for every set in normal form** (no face hypothesis):
for `ρ > 0` with `ρ² > 4|C| - 31/4`, no segment between two points of `Ω_ρ` meets `G`, `conv(Ω_ρ)`
misses `G`, and a non-empty `Ω_ρ` has `conv(Ω_ρ)` in one face of `G`. -/
theorem IsNormalForm.hull_form {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ : 4 * ((core A).card : ℝ) - 31 / 4 < ρ ^ 2) :
    (∀ z₁ ∈ freeCentres A ρ, ∀ z₂ ∈ freeCentres A ρ, ∀ x ∈ segment ℝ z₁ z₂,
        x ∉ coreDrawingR A) ∧
      (∀ x ∈ convexHull ℝ (freeCentres A ρ), x ∉ coreDrawingR A) ∧
      ((freeCentres A ρ).Nonempty → ∃ F ∈ coreFaces A,
        ∀ x ∈ convexHull ℝ (freeCentres A ρ), Erdos99.toC x ∈ F) :=
  hA.isPinned.hull_form hsep htf (fun _ hF hb => hA.exists_facePolygon hsep hF hb) ρ hρ0 hρ

/-- **`WALLS2:Z3` corollary (b) in the registry's words (normal form):** for every `ρ ≥ 2√|C|`,
`conv(Ω_ρ)` misses `G`, and a non-empty `Ω_ρ` has `conv(Ω_ρ)` in one face of `G`. No positivity
hypothesis: an empty core has an empty drawing, and a non-empty one makes `ρ ≥ 2√2 > 0`. -/
theorem IsNormalForm.hull_form_of_le {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A)
    (ρ : ℝ) (hρ : 2 * Real.sqrt ((core A).card : ℝ) ≤ ρ) :
    (∀ x ∈ convexHull ℝ (freeCentres A ρ), x ∉ coreDrawingR A) ∧
      ((freeCentres A ρ).Nonempty → ∃ F ∈ coreFaces A,
        ∀ x ∈ convexHull ℝ (freeCentres A ρ), Erdos99.toC x ∈ F) := by
  rcases (core A).eq_empty_or_nonempty with hC | hC
  · have hnone : ∀ x, x ∉ coreDrawingR A := fun x hx => by
      have := core_nonempty_of_mem_coreDrawingR hx
      rw [hC] at this
      exact Finset.not_nonempty_empty this
    refine ⟨fun x _ => hnone x, ?_⟩
    rintro ⟨z, hz⟩
    obtain ⟨F, hF, hzF⟩ := exists_mem_coreFace (hnone z)
    exact ⟨F, hF, subset_coreFace hF (convex_convexHull ℝ _).isPreconnected (fun x _ => hnone x)
      (subset_convexHull ℝ _ hz) hzF⟩
  · have h2 : (2 : ℝ) ≤ ((core A).card : ℝ) := by exact_mod_cast two_le_card_core hC
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ ((core A).card : ℝ) by positivity)
    have hs0 : 0 < Real.sqrt ((core A).card : ℝ) := Real.sqrt_pos.2 (by linarith)
    have hρ0 : 0 < ρ := by linarith
    have hsq : 4 * ((core A).card : ℝ) - 31 / 4 < ρ ^ 2 := by nlinarith
    exact (hA.hull_form hsep htf ρ hρ0 hsq).2

end Erdos99Lean
