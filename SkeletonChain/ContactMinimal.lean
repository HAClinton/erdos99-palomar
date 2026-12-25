/- Changed again for https://github.com/HAClinton/erdos99-palomar by Hunter Clinton, December 2026: converted to Lean's module system, to Lean 4.37.1 and Mathlib v4.37.1; see NOTICE. -/
module

public import Erdos99Lean.PlaneStatement
public import Mathlib
public import SkeletonChain.Interface

@[expose] public section

/-!
# Erdős Problem 99: the contact-minimal choice and the perturbation lemma

Written by the agent of experiment E-12 of the Erdős 99 workstream,
29 Nov 2026. Report: the project log E-12 (statement (★) is the one of the findings file of the project, section 9.2).
Check: `oma_local_check.py lemmas` on this file, 29 Nov 2026 (UTC), last line:
`PASSED: compiles as on the site; every declaration uses only propext, Classical.choice, Quot.sound`

The file imports only the problem file and uses no lemma of the public reduction R2, so it can
be pasted after R2 or after the toolbox template without change (`oma_local_check.py assemble`).

Main declarations (namespace `E99.ContactMinimal`):

* `unitPairs A`, `diamPairs A`: the numbers of ordered pairs of points of `A` at distance `1`
  and at distance `diam A` (the expressions used in R2; an unordered pair is counted twice).
* `TriangleFreeMinimizer n A`: the hypotheses of the target on `A` and the negation of its
  conclusion. `IsContactMinimal n A`: moreover `(unitPairs A, diamPairs A)` is lexicographically
  least among all triangle-free minimizers with `n` points.
* `exists_isContactMinimal`: if a triangle-free minimizer with `n` points exists, a
  contact-minimal one exists. `no_isContactMinimal_iff`: the target is equivalent to the
  statement that for all large `n` there is no contact-minimal triangle-free minimizer.
* `TriangleFreeMinimizer.image`, `IsContactMinimal.contacts_preserved`: a map that keeps the
  points 1-separated, does not exceed the diameter and creates no new unit pair and no new
  diametral pair sends a triangle-free minimizer to a triangle-free minimizer; on a
  contact-minimal one it keeps every unit pair and every diametral pair.
* `perturbation` (statement (★)), `perturbation_strong` (its variant with shortening diametral
  pairs), `perturbation_of_unit_min` (only the number of unit pairs is minimal).
* `exists_crossing_unit_pair`, `unit_neighbours_not_in_half_plane`, `three_unit_neighbours`,
  `diametral_or_free_of_supporting_line`, `diametral_or_free_of_hull_vertex`: consequences for
  a set of points closed under diametral partners, for a point in no diametral pair, and for
  the vertices of the convex hull.
-/
namespace E99.ContactMinimal

open Set Metric EuclideanGeometry Filter
open scoped InnerProductSpace Topology

/- ### Definitions -/

/-- The number of ordered pairs `(p, q)` of points of `A` with `dist p q = 1`. Every unordered
unit pair is counted twice. This is the expression used in the public reduction R2. -/
noncomputable def unitPairs (A : Finset ℝ²) : ℕ :=
  ((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)).card

/-- The number of ordered pairs `(p, q)` of points of `A` with `dist p q = diam A`. Every
unordered diametral pair is counted twice (when `A` has at least two points). -/
noncomputable def diamPairs (A : Finset ℝ²) : ℕ :=
  ((A ×ˢ A).filter (fun z => dist z.1 z.2 = diam (A : Set ℝ²))).card

/-- `A` is a triangle-free minimizer with `n` points: `A` satisfies the three hypotheses of the
target (`n` points, minimum distance `1`, least diameter) and contains no unit triangle. -/
def TriangleFreeMinimizer (n : ℕ) (A : Finset ℝ²) : Prop :=
  A.card = n ∧ Erdos99.HasMinDist1 A ∧
    IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = n ∧ Erdos99.HasMinDist1 B} A ∧
    ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1

/-- `A` is a contact-minimal triangle-free minimizer with `n` points: among all triangle-free
minimizers with `n` points it has the fewest unit pairs and, among those with that number of
unit pairs, the fewest diametral pairs. -/
def IsContactMinimal (n : ℕ) (A : Finset ℝ²) : Prop :=
  TriangleFreeMinimizer n A ∧ ∀ B : Finset ℝ², TriangleFreeMinimizer n B →
    unitPairs A ≤ unitPairs B ∧ (unitPairs B = unitPairs A → diamPairs A ≤ diamPairs B)

/-- The condition in `IsContactMinimal` is minimality of the pair `(unitPairs, diamPairs)` in the
lexicographic order. -/
lemma isContactMinimal_iff_lex {n : ℕ} {A : Finset ℝ²} :
    IsContactMinimal n A ↔ TriangleFreeMinimizer n A ∧
      ∀ B : Finset ℝ², TriangleFreeMinimizer n B →
        toLex (unitPairs A, diamPairs A) ≤ toLex (unitPairs B, diamPairs B) := by
  unfold IsContactMinimal
  refine and_congr_right fun _ => forall_congr' fun B => imp_congr_right fun _ => ?_
  rw [Prod.Lex.toLex_le_toLex]
  constructor
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_or_eq_of_le h1 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, h2 h.symm⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact ⟨le_of_lt h, fun h' => absurd h'.symm (ne_of_lt h)⟩
    · exact ⟨le_of_eq h1, fun _ => h2⟩

/- ### Part 1: the contact-minimal choice exists -/

/-- A nonempty family has a member that minimises a function with values in `ℕ`. -/
lemma exists_min_nat {α : Type*} (P : α → Prop) (f : α → ℕ) (h : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → f a ≤ f b := by
  classical
  have hex : ∃ k, ∃ a, P a ∧ f a = k := by
    obtain ⟨a, ha⟩ := h
    exact ⟨f a, a, ha, rfl⟩
  obtain ⟨a, ha, hfa⟩ := Nat.find_spec hex
  refine ⟨a, ha, fun b hb => ?_⟩
  rw [hfa]
  exact Nat.find_min' hex ⟨b, hb, rfl⟩

/-- If some triangle-free minimizer with `n` points exists, then a contact-minimal one exists. -/
theorem exists_isContactMinimal {n : ℕ} (h : ∃ A : Finset ℝ², TriangleFreeMinimizer n A) :
    ∃ A : Finset ℝ², IsContactMinimal n A := by
  obtain ⟨A₁, hA₁, hmin₁⟩ := exists_min_nat (TriangleFreeMinimizer n) unitPairs h
  obtain ⟨A, ⟨hA, hAu⟩, hmin⟩ := exists_min_nat
    (fun B : Finset ℝ² => TriangleFreeMinimizer n B ∧ unitPairs B = unitPairs A₁) diamPairs
    ⟨A₁, hA₁, rfl⟩
  refine ⟨A, hA, fun B hB => ⟨?_, fun hBu => ?_⟩⟩
  · rw [hAu]
    exact hmin₁ B hB
  · exact hmin B ⟨hB, hBu.trans hAu⟩

/-- The target is equivalent to: for all large `n` there is no contact-minimal triangle-free
minimizer with `n` points. -/
theorem no_isContactMinimal_iff :
    (∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², ¬ IsContactMinimal n A) ↔
      Erdos99.Statement := by
  constructor
  · intro h
    filter_upwards [h] with n hn
    intro A hcard hA hmin
    by_contra htri
    have htri' : ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A,
        dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1 := by
      rintro ⟨p, hp, q, hq, r, hr, h⟩
      exact htri ⟨p, hp, q, hq, r, hr, h⟩
    obtain ⟨B, hB⟩ := exists_isContactMinimal ⟨A, hcard, hA, hmin, htri'⟩
    exact hn B hB
  · intro h
    filter_upwards [h] with n hn
    intro A hA
    obtain ⟨⟨hcard, hmd, hmin, htri⟩, -⟩ := hA
    obtain ⟨p, hp, q, hq, r, hr, hpqr⟩ := hn A hcard hmd hmin
    exact htri ⟨p, hp, q, hq, r, hr, hpqr⟩

/- ### Part 2: maps that create no contact -/

lemma one_le_diam {A : Finset ℝ²} (hA : Erdos99.HasMinDist1 A) :
    1 ≤ diam (A : Set ℝ²) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hA.2
  have h := dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
  linarith

/-- A 1-separated set with as many points as a minimizer `A` and diameter at most `diam A`
has a pair at distance exactly `1` and diameter exactly `diam A`. (Otherwise shrinking it by its
least distance would beat `A`.) -/
lemma minimizer_of_sep_of_diam_le {A B : Finset ℝ²}
    (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun C : Finset ℝ² => diam (C : Set ℝ²))
      {C : Finset ℝ² | C.card = A.card ∧ Erdos99.HasMinDist1 C} A)
    (hcard : B.card = A.card)
    (hsep : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q)
    (hdiam : diam (B : Set ℝ²) ≤ diam (A : Set ℝ²)) :
    Erdos99.HasMinDist1 B ∧ diam (B : Set ℝ²) = diam (A : Set ℝ²) := by
  have hD : 1 ≤ diam (A : Set ℝ²) := one_le_diam hA
  obtain ⟨p0, hp0, q0, hq0, hpq0⟩ := hA.2
  have hne0 : p0 ≠ q0 := by
    intro h
    rw [h, dist_self] at hpq0
    norm_num at hpq0
  have hcardB : 1 < B.card := by
    rw [hcard]
    exact Finset.one_lt_card.mpr ⟨p0, hp0, q0, hq0, hne0⟩
  obtain ⟨x0, hx0, y0, hy0, hxy0⟩ := Finset.one_lt_card.mp hcardB
  have hpair : ((B ×ˢ B).filter (fun z => z.1 ≠ z.2)).Nonempty :=
    ⟨(x0, y0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx0, hy0⟩, hxy0⟩⟩
  obtain ⟨z, hz, hzmin⟩ := Finset.exists_min_image ((B ×ˢ B).filter (fun z => z.1 ≠ z.2))
    (fun w => dist w.1 w.2) hpair
  have hz_mem := Finset.mem_filter.mp hz
  have hz1 : z.1 ∈ B := (Finset.mem_product.mp hz_mem.1).1
  have hz2 : z.2 ∈ B := (Finset.mem_product.mp hz_mem.1).2
  have hzne : z.1 ≠ z.2 := hz_mem.2
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = dist z.1 z.2 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by
    rw [hm]
    exact hsep z.1 hz1 z.2 hz2 hzne
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  have hmi : 0 ≤ m⁻¹ := inv_nonneg.mpr hm0.le
  have hmle : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → m ≤ dist x y := by
    intro x hx y hy hxy
    rw [hm]
    exact hzmin (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩)
  have hds : ∀ x y : ℝ², dist (m⁻¹ • x) (m⁻¹ • y) = m⁻¹ * dist x y := by
    intro x y
    rw [dist_smul₀, Real.norm_of_nonneg hmi]
  have hinj : Set.InjOn (fun x : ℝ² => m⁻¹ • x) B := by
    intro x _ y _ hxy
    exact smul_right_injective ℝ² (inv_ne_zero hm0.ne') hxy
  have hB'card : (B.image (fun x : ℝ² => m⁻¹ • x)).card = A.card := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  have hB'sep : ∀ u ∈ B.image (fun x : ℝ² => m⁻¹ • x),
      ∀ w ∈ B.image (fun x : ℝ² => m⁻¹ • x), u ≠ w → dist u w ≥ 1 := by
    intro u hu w hw huw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    have hxy : x ≠ y := fun h => huw (by rw [h])
    have hle : m ≤ dist x y := hmle x hx y hy hxy
    show 1 ≤ dist (m⁻¹ • x) (m⁻¹ • y)
    rw [hds]
    calc (1 : ℝ) = m⁻¹ * m := (inv_mul_cancel₀ hm0.ne').symm
      _ ≤ m⁻¹ * dist x y := mul_le_mul_of_nonneg_left hle hmi
  have hB'unit : ∃ u ∈ B.image (fun x : ℝ² => m⁻¹ • x),
      ∃ w ∈ B.image (fun x : ℝ² => m⁻¹ • x), dist u w = 1 := by
    refine ⟨m⁻¹ • z.1, Finset.mem_image_of_mem (fun x : ℝ² => m⁻¹ • x) hz1,
      m⁻¹ • z.2, Finset.mem_image_of_mem (fun x : ℝ² => m⁻¹ • x) hz2, ?_⟩
    rw [hds, ← hm]
    exact inv_mul_cancel₀ hm0.ne'
  have hB'mem : B.image (fun x : ℝ² => m⁻¹ • x) ∈
      {C : Finset ℝ² | C.card = A.card ∧ Erdos99.HasMinDist1 C} :=
    ⟨hB'card, hB'sep, hB'unit⟩
  have h1 : diam (A : Set ℝ²) ≤
      diam ((B.image (fun x : ℝ² => m⁻¹ • x) : Finset ℝ²) : Set ℝ²) := hmin hB'mem
  have h2 : diam ((B.image (fun x : ℝ² => m⁻¹ • x) : Finset ℝ²) : Set ℝ²) ≤
      m⁻¹ * diam (B : Set ℝ²) := by
    refine diam_le_of_forall_dist_le (mul_nonneg hmi diam_nonneg) ?_
    intro u hu w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    show dist (m⁻¹ • x) (m⁻¹ • y) ≤ m⁻¹ * diam (B : Set ℝ²)
    rw [hds]
    exact mul_le_mul_of_nonneg_left
      (dist_le_diam_of_mem B.finite_toSet.isBounded hx hy) hmi
  have h3 : m * diam (A : Set ℝ²) ≤ diam (B : Set ℝ²) := by
    have h := mul_le_mul_of_nonneg_left (h1.trans h2) hm0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hm0.ne', one_mul] at h
  have hm_le : m ≤ 1 := by
    by_contra hgt
    have hgt' : 1 < m := not_le.mp hgt
    nlinarith [mul_nonneg (sub_nonneg.mpr hgt'.le) (sub_nonneg.mpr hD)]
  have hm_eq : m = 1 := le_antisymm hm_le hm1
  refine ⟨⟨fun p hp q hq hpq => hsep p hp q hq hpq, z.1, hz1, z.2, hz2, ?_⟩,
    le_antisymm hdiam ?_⟩
  · rw [← hm, hm_eq]
  · rw [hm_eq, one_mul] at h3
    exact h3

/-- Counting pairs at a given distance in an injective image. -/
lemma card_dist_eq_image {A : Finset ℝ²} {f : ℝ² → ℝ²} (hf : Set.InjOn f A) (c : ℝ) :
    ((A.image f ×ˢ A.image f).filter (fun z => dist z.1 z.2 = c)).card =
      ((A ×ˢ A).filter (fun z => dist (f z.1) (f z.2) = c)).card := by
  symm
  refine Finset.card_bij (fun z _ => (f z.1, f z.2)) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hzA, hzc⟩ := Finset.mem_filter.mp hz
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hzA
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem f h1, Finset.mem_image_of_mem f h2⟩, hzc⟩
  · intro z hz w hw hzw
    obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
    obtain ⟨hw1, hw2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hw).1
    have h1 : f z.1 = f w.1 := congrArg Prod.fst hzw
    have h2 : f z.2 = f w.2 := congrArg Prod.snd hzw
    exact Prod.ext (hf hz1 hw1 h1) (hf hz2 hw2 h2)
  · intro y hy
    obtain ⟨hyB, hyc⟩ := Finset.mem_filter.mp hy
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hyB
    obtain ⟨p, hp, hp'⟩ := Finset.mem_image.mp h1
    obtain ⟨q, hq, hq'⟩ := Finset.mem_image.mp h2
    refine ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩, ?_⟩
    · show dist (f p) (f q) = c
      rw [hp', hq']
      exact hyc
    · exact Prod.ext hp' hq'

/-- **Transfer.** Let `A` be a triangle-free minimizer and let `f` keep the points of `A`
1-separated, not exceed the diameter, and create no new unit pair and no new diametral pair.
Then the image of `A` is a triangle-free minimizer with the same diameter, with at most as many
unit pairs and at most as many diametral pairs; and if a count does not drop, the pairs of that
kind are all kept. -/
theorem TriangleFreeMinimizer.image {n : ℕ} {A : Finset ℝ²}
    (hA : TriangleFreeMinimizer n A) (f : ℝ² → ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist (f p) (f q))
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = 1 → dist p q = 1)
    (hle : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) ≤ diam (A : Set ℝ²))
    (hdiam : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = diam (A : Set ℝ²) →
      dist p q = diam (A : Set ℝ²)) :
    TriangleFreeMinimizer n (A.image f) ∧
      diam ((A.image f : Finset ℝ²) : Set ℝ²) = diam (A : Set ℝ²) ∧
      unitPairs (A.image f) ≤ unitPairs A ∧
      (unitPairs A ≤ unitPairs (A.image f) →
        ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → dist (f p) (f q) = 1) ∧
      diamPairs (A.image f) ≤ diamPairs A ∧
      (diamPairs A ≤ diamPairs (A.image f) →
        ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) →
          dist (f p) (f q) = diam (A : Set ℝ²)) := by
  obtain ⟨hcard, hmd, hmin, htri⟩ := hA
  have hD : 1 ≤ diam (A : Set ℝ²) := one_le_diam hmd
  have hinj : Set.InjOn f A := by
    intro x hx y hy hxy
    by_contra hne
    have h1 := hsep x hx y hy hne
    rw [hxy, dist_self] at h1
    linarith
  have hBcard : (A.image f).card = A.card := Finset.card_image_of_injOn hinj
  have hmin' : IsMinOn (fun C : Finset ℝ² => diam (C : Set ℝ²))
      {C : Finset ℝ² | C.card = A.card ∧ Erdos99.HasMinDist1 C} A := by
    simpa only [hcard] using hmin
  have hBsep : ∀ x ∈ A.image f, ∀ y ∈ A.image f, x ≠ y → 1 ≤ dist x y := by
    intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    exact hsep p hp q hq (fun h => hxy (by rw [h]))
  have hBdiam : diam ((A.image f : Finset ℝ²) : Set ℝ²) ≤ diam (A : Set ℝ²) := by
    refine diam_le_of_forall_dist_le (by linarith) ?_
    intro x hx y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact hle p hp q hq
  obtain ⟨hBmd, hBD⟩ := minimizer_of_sep_of_diam_le hmd hmin' hBcard hBsep hBdiam
  have hcount : ∀ c : ℝ, (∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = c → dist p q = c) →
      ((A.image f ×ˢ A.image f).filter (fun z => dist z.1 z.2 = c)).card ≤
        ((A ×ˢ A).filter (fun z => dist z.1 z.2 = c)).card ∧
      (((A ×ˢ A).filter (fun z => dist z.1 z.2 = c)).card ≤
        ((A.image f ×ˢ A.image f).filter (fun z => dist z.1 z.2 = c)).card →
        ∀ p ∈ A, ∀ q ∈ A, dist p q = c → dist (f p) (f q) = c) := by
    intro c hc
    have hsub : (A ×ˢ A).filter (fun z => dist (f z.1) (f z.2) = c) ⊆
        (A ×ˢ A).filter (fun z => dist z.1 z.2 = c) := by
      intro z hz
      obtain ⟨hzA, hz1⟩ := Finset.mem_filter.mp hz
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hzA
      exact Finset.mem_filter.mpr ⟨hzA, hc z.1 h1 z.2 h2 hz1⟩
    rw [card_dist_eq_image hinj c]
    refine ⟨Finset.card_le_card hsub, fun hcle p hp q hq hpq => ?_⟩
    have heq := Finset.eq_of_subset_of_card_le hsub hcle
    have hmem : (p, q) ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = c) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩
    rw [← heq] at hmem
    exact (Finset.mem_filter.mp hmem).2
  obtain ⟨hU1, hU2⟩ := hcount 1 hunit
  obtain ⟨hD1, hD2⟩ := hcount (diam (A : Set ℝ²)) hdiam
  refine ⟨⟨hBcard.trans hcard, hBmd, ?_, ?_⟩, hBD, hU1, hU2, ?_, ?_⟩
  · intro C hC
    show diam ((A.image f : Finset ℝ²) : Set ℝ²) ≤ diam (C : Set ℝ²)
    rw [hBD]
    exact hmin hC
  · rintro ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    exact htri ⟨p, hp, q, hq, r, hr, hunit p hp q hq hxy, hunit q hq r hr hyz,
      hunit p hp r hr hxz⟩
  · unfold diamPairs
    rw [hBD]
    exact hD1
  · intro h
    unfold diamPairs at h
    rw [hBD] at h
    exact hD2 h

/-- If `A` has the fewest unit pairs among the triangle-free minimizers with `n` points, then a
map as in `TriangleFreeMinimizer.image` keeps every unit pair of `A`. -/
theorem TriangleFreeMinimizer.unit_pairs_preserved {n : ℕ} {A : Finset ℝ²}
    (hA : TriangleFreeMinimizer n A)
    (hminU : ∀ B : Finset ℝ², TriangleFreeMinimizer n B → unitPairs A ≤ unitPairs B)
    (f : ℝ² → ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist (f p) (f q))
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = 1 → dist p q = 1)
    (hle : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) ≤ diam (A : Set ℝ²))
    (hdiam : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = diam (A : Set ℝ²) →
      dist p q = diam (A : Set ℝ²)) :
    ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → dist (f p) (f q) = 1 := by
  obtain ⟨hB, -, -, hU2, -, -⟩ := TriangleFreeMinimizer.image hA f hsep hunit hle hdiam
  exact hU2 (hminU (A.image f) hB)

/-- On a contact-minimal triangle-free minimizer, a map as in `TriangleFreeMinimizer.image`
keeps every unit pair and every diametral pair. -/
theorem IsContactMinimal.contacts_preserved {n : ℕ} {A : Finset ℝ²}
    (hA : IsContactMinimal n A) (f : ℝ² → ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist (f p) (f q))
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = 1 → dist p q = 1)
    (hle : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) ≤ diam (A : Set ℝ²))
    (hdiam : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = diam (A : Set ℝ²) →
      dist p q = diam (A : Set ℝ²)) :
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → dist (f p) (f q) = 1) ∧
    (∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) →
      dist (f p) (f q) = diam (A : Set ℝ²)) := by
  obtain ⟨hB, -, hU1, hU2, -, hD2⟩ := TriangleFreeMinimizer.image hA.1 f hsep hunit hle hdiam
  obtain ⟨hU, hDm⟩ := hA.2 (A.image f) hB
  exact ⟨hU2 hU, hD2 (hDm (le_antisymm hU1 hU))⟩

/- ### Part 3: the perturbation lemma -/

/-- **First-order motion.** Let `A` have minimum distance `1` and let `v` be a velocity field
that does not shorten unit pairs to first order and, on every diametral pair, is either equal at
both ends or strictly shortening to first order. Then for some `t > 0` the motion
`p ↦ p + t • v p` keeps `A` 1-separated and within the diameter, and the unit (diametral) pairs
of the moved set are exactly the unit (diametral) pairs of `A` on which `v` is equal at both
ends. -/
lemma exists_motion {A : Finset ℝ²} (hA : Erdos99.HasMinDist1 A) (v : ℝ² → ℝ²)
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ)
    (hdiam : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) →
      v p = v q ∨ ⟪p - q, v p - v q⟫_ℝ < 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ p ∈ A, ∀ q ∈ A,
      (p ≠ q → 1 ≤ dist (p + t • v p) (q + t • v q)) ∧
      (dist (p + t • v p) (q + t • v q) = 1 ↔ dist p q = 1 ∧ v p = v q) ∧
      dist (p + t • v p) (q + t • v q) ≤ diam (A : Set ℝ²) ∧
      (dist (p + t • v p) (q + t • v q) = diam (A : Set ℝ²) ↔
        dist p q = diam (A : Set ℝ²) ∧ v p = v q) := by
  have hD : 1 ≤ diam (A : Set ℝ²) := one_le_diam hA
  have hdist_sq : ∀ (t : ℝ) (p q : ℝ²),
      dist (p + t • v p) (q + t • v q) ^ 2 =
        dist p q ^ 2 + 2 * t * ⟪p - q, v p - v q⟫_ℝ + t ^ 2 * ‖v p - v q‖ ^ 2 := by
    intro t p q
    have hsub : (p + t • v p) - (q + t • v q) = (p - q) + t • (v p - v q) := by
      rw [smul_sub]
      abel
    rw [dist_eq_norm, dist_eq_norm, hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      inner_smul_right, mul_pow, sq_abs]
    ring
  have hsame : ∀ (t : ℝ) (p q : ℝ²), v p = v q →
      dist (p + t • v p) (q + t • v q) = dist p q := by
    intro t p q h
    rw [h, dist_add_right]
  have hlim : ∀ p q : ℝ², Tendsto (fun t : ℝ => dist (p + t • v p) (q + t • v q))
      (𝓝[>] 0) (𝓝 (dist p q)) := by
    intro p q
    have hc : Continuous (fun t : ℝ => dist (p + t • v p) (q + t • v q)) := by fun_prop
    have h := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h
  have hpairs : ∀ p ∈ A, ∀ q ∈ A, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (p ≠ q → 1 ≤ dist (p + t • v p) (q + t • v q)) ∧
      (dist (p + t • v p) (q + t • v q) = 1 ↔ dist p q = 1 ∧ v p = v q) ∧
      dist (p + t • v p) (q + t • v q) ≤ diam (A : Set ℝ²) ∧
      (dist (p + t • v p) (q + t • v q) = diam (A : Set ℝ²) ↔
        dist p q = diam (A : Set ℝ²) ∧ v p = v q) := by
    intro p hp q hq
    have h12 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (p ≠ q → 1 ≤ dist (p + t • v p) (q + t • v q)) ∧
        (dist (p + t • v p) (q + t • v q) = 1 → dist p q = 1 ∧ v p = v q) := by
      by_cases hpq : p = q
      · refine Eventually.of_forall fun t => ⟨fun h => (h hpq).elim, fun h => ?_⟩
        rw [hpq, dist_self] at h
        exact absurd h (by norm_num)
      · have hge : 1 ≤ dist p q := hA.1 p hp q hq hpq
        rcases eq_or_lt_of_le hge with h1eq | h1lt
        · filter_upwards [eventually_mem_nhdsWithin] with t ht
          have ht0 : 0 < t := ht
          have h0 : 0 ≤ ⟪p - q, v p - v q⟫_ℝ := hunit p hp q hq h1eq.symm
          have hsq := hdist_sq t p q
          rw [← h1eq] at hsq
          have hti : 0 ≤ t * ⟪p - q, v p - v q⟫_ℝ := mul_nonneg ht0.le h0
          refine ⟨fun _ => ?_, fun h => ⟨h1eq.symm, ?_⟩⟩
          · have h1 : (1 : ℝ) ≤ dist (p + t • v p) (q + t • v q) ^ 2 := by
              rw [hsq]
              nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg ‖v p - v q‖)]
            nlinarith [dist_nonneg (x := p + t • v p) (y := q + t • v q)]
          · rw [h] at hsq
            have ht2 : 0 < t ^ 2 := by positivity
            have hn : ‖v p - v q‖ ^ 2 ≤ 0 := by
              by_contra hcon
              have hpos : 0 < t ^ 2 * ‖v p - v q‖ ^ 2 := mul_pos ht2 (not_le.mp hcon)
              nlinarith
            have hn0 : ‖v p - v q‖ ≤ 0 := by
              nlinarith [norm_nonneg (v p - v q)]
            exact sub_eq_zero.mp (norm_le_zero_iff.mp hn0)
        · filter_upwards [(hlim p q).eventually (Ioi_mem_nhds h1lt)] with t ht
          have ht' : 1 < dist (p + t • v p) (q + t • v q) := ht
          exact ⟨fun _ => ht'.le, fun h => absurd h (ne_of_gt ht')⟩
    have h34 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        dist (p + t • v p) (q + t • v q) ≤ diam (A : Set ℝ²) ∧
        (dist (p + t • v p) (q + t • v q) = diam (A : Set ℝ²) →
          dist p q = diam (A : Set ℝ²) ∧ v p = v q) := by
      have hle : dist p q ≤ diam (A : Set ℝ²) :=
        dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
      rcases eq_or_lt_of_le hle with hdeq | hdlt
      · rcases hdiam p hp q hq hdeq with hv | hneg
        · refine Eventually.of_forall fun t => ?_
          rw [hsame t p q hv]
          exact ⟨hle, fun _ => ⟨hdeq, hv⟩⟩
        · have hten : Tendsto
              (fun t : ℝ => 2 * ⟪p - q, v p - v q⟫_ℝ + t * ‖v p - v q‖ ^ 2)
              (𝓝[>] 0) (𝓝 (2 * ⟪p - q, v p - v q⟫_ℝ)) := by
            have hc : Continuous
                (fun t : ℝ => 2 * ⟪p - q, v p - v q⟫_ℝ + t * ‖v p - v q‖ ^ 2) := by
              fun_prop
            have h := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
              (nhdsWithin_le_nhds (s := Set.Ioi 0))
            simpa using h
          have hneg2 : 2 * ⟪p - q, v p - v q⟫_ℝ < 0 := by linarith
          filter_upwards [hten.eventually (Iio_mem_nhds hneg2), eventually_mem_nhdsWithin]
            with t ht ht0'
          have ht0 : 0 < t := ht0'
          have ht' : 2 * ⟪p - q, v p - v q⟫_ℝ + t * ‖v p - v q‖ ^ 2 < 0 := ht
          have hsq := hdist_sq t p q
          rw [hdeq] at hsq
          have hlt : dist (p + t • v p) (q + t • v q) < diam (A : Set ℝ²) := by
            have h1 : dist (p + t • v p) (q + t • v q) ^ 2 < diam (A : Set ℝ²) ^ 2 := by
              rw [hsq]
              nlinarith [mul_neg_of_pos_of_neg ht0 ht']
            nlinarith [dist_nonneg (x := p + t • v p) (y := q + t • v q)]
          exact ⟨hlt.le, fun h => absurd h (ne_of_lt hlt)⟩
      · filter_upwards [(hlim p q).eventually (Iio_mem_nhds hdlt)] with t ht
        have ht' : dist (p + t • v p) (q + t • v q) < diam (A : Set ℝ²) := ht
        exact ⟨ht'.le, fun h => absurd h (ne_of_lt ht')⟩
    filter_upwards [h12, h34] with t ht12 ht34
    refine ⟨ht12.1, ⟨ht12.2, fun h => ?_⟩, ht34.1, ⟨ht34.2, fun h => ?_⟩⟩
    · rw [hsame t p q h.2]
      exact h.1
    · rw [hsame t p q h.2]
      exact h.1
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p ∈ A, ∀ q ∈ A,
      (p ≠ q → 1 ≤ dist (p + t • v p) (q + t • v q)) ∧
      (dist (p + t • v p) (q + t • v q) = 1 ↔ dist p q = 1 ∧ v p = v q) ∧
      dist (p + t • v p) (q + t • v q) ≤ diam (A : Set ℝ²) ∧
      (dist (p + t • v p) (q + t • v q) = diam (A : Set ℝ²) ↔
        dist p q = diam (A : Set ℝ²) ∧ v p = v q) :=
    (Finset.eventually_all A).mpr fun p hp =>
      (Finset.eventually_all A).mpr fun q hq => hpairs p hp q hq
  obtain ⟨t, ht, ht0⟩ := (hall.and eventually_mem_nhdsWithin).exists
  exact ⟨t, ht0, ht⟩

/-- **Perturbation lemma, strong form.** Let `A` be a contact-minimal triangle-free minimizer
and let `v` be a velocity field with `⟪p - q, v p - v q⟫ ≥ 0` on every unit pair such that on
every diametral pair either `v p = v q` or `⟪p - q, v p - v q⟫ < 0`. Then `v p = v q` on every
unit pair and on every diametral pair. -/
theorem perturbation_strong {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) (v : ℝ² → ℝ²)
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ)
    (hdiam : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) →
      v p = v q ∨ ⟪p - q, v p - v q⟫_ℝ < 0) :
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → v p = v q) ∧
    (∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → v p = v q) := by
  obtain ⟨t, -, ht⟩ := exists_motion hA.1.2.1 v hunit hdiam
  obtain ⟨h1, h2⟩ := IsContactMinimal.contacts_preserved hA (fun p => p + t • v p)
    (fun p hp q hq => (ht p hp q hq).1)
    (fun p hp q hq h => ((ht p hp q hq).2.1.mp h).1)
    (fun p hp q hq => (ht p hp q hq).2.2.1)
    (fun p hp q hq h => ((ht p hp q hq).2.2.2.mp h).1)
  exact ⟨fun p hp q hq h => ((ht p hp q hq).2.1.mp (h1 p hp q hq h)).2,
    fun p hp q hq h => ((ht p hp q hq).2.2.2.mp (h2 p hp q hq h)).2⟩

/-- **Perturbation lemma (★).** Let `A` be a contact-minimal triangle-free minimizer and let
`v` be a velocity field with `⟪p - q, v p - v q⟫ ≥ 0` on every unit pair and `v p = v q` on
every diametral pair. Then `v p = v q` on every unit pair. -/
theorem perturbation {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) (v : ℝ² → ℝ²)
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ)
    (hdiam : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → v p = v q) :
    ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → v p = v q :=
  (perturbation_strong hA v hunit (fun p hp q hq h => Or.inl (hdiam p hp q hq h))).1

/-- The conclusion on unit pairs needs only that `A` has the fewest unit pairs among the
triangle-free minimizers with `n` points. -/
theorem perturbation_of_unit_min {n : ℕ} {A : Finset ℝ²} (hA : TriangleFreeMinimizer n A)
    (hminU : ∀ B : Finset ℝ², TriangleFreeMinimizer n B → unitPairs A ≤ unitPairs B)
    (v : ℝ² → ℝ²)
    (hunit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ)
    (hdiam : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) →
      v p = v q ∨ ⟪p - q, v p - v q⟫_ℝ < 0) :
    ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → v p = v q := by
  obtain ⟨t, -, ht⟩ := exists_motion hA.2.1 v hunit hdiam
  have h1 := TriangleFreeMinimizer.unit_pairs_preserved hA hminU (fun p => p + t • v p)
    (fun p hp q hq => (ht p hp q hq).1)
    (fun p hp q hq h => ((ht p hp q hq).2.1.mp h).1)
    (fun p hp q hq => (ht p hp q hq).2.2.1)
    (fun p hp q hq h => ((ht p hp q hq).2.2.2.mp h).1)
  exact fun p hp q hq h => ((ht p hp q hq).2.1.mp (h1 p hp q hq h)).2

/- ### Part 4: consequences -/

/-- Let `A` be contact-minimal and let `S` be a set of points closed under diametral partners
in `A`. If some unit pair of `A` joins `S` to its complement, then for every nonzero `w` some
unit pair `(p, q)` with `p ∈ S`, `q ∉ S` has `⟪p - q, w⟫ < 0`. (Otherwise translating `S` by a
small multiple of `w` would lose a unit pair.) -/
theorem exists_crossing_unit_pair {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
    (S : Set ℝ²)
    (hS : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → (p ∈ S ↔ q ∈ S))
    (hcross : ∃ p ∈ A, ∃ q ∈ A, dist p q = 1 ∧ p ∈ S ∧ q ∉ S)
    (w : ℝ²) (hw : w ≠ 0) :
    ∃ p ∈ A, ∃ q ∈ A, dist p q = 1 ∧ p ∈ S ∧ q ∉ S ∧ ⟪p - q, w⟫_ℝ < 0 := by
  classical
  by_contra hcon
  have hcon' : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → p ∈ S → q ∉ S → 0 ≤ ⟪p - q, w⟫_ℝ := by
    intro p hp q hq hpq hpS hqS
    by_contra hneg
    exact hcon ⟨p, hp, q, hq, hpq, hpS, hqS, not_le.mp hneg⟩
  obtain ⟨v, hv1, hv0⟩ : ∃ v : ℝ² → ℝ², (∀ x, x ∈ S → v x = w) ∧ (∀ x, x ∉ S → v x = 0) :=
    ⟨fun x => if x ∈ S then w else 0, fun x hx => if_pos hx, fun x hx => if_neg hx⟩
  have hunit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ := by
    intro p hp q hq hpq
    by_cases hpS : p ∈ S
    · by_cases hqS : q ∈ S
      · exact le_of_eq (by rw [hv1 p hpS, hv1 q hqS, sub_self, inner_zero_right])
      · rw [hv1 p hpS, hv0 q hqS, sub_zero]
        exact hcon' p hp q hq hpq hpS hqS
    · by_cases hqS : q ∈ S
      · have h := hcon' q hq p hp (by rw [dist_comm]; exact hpq) hqS hpS
        have h2 : ⟪p - q, v p - v q⟫_ℝ = ⟪q - p, w⟫_ℝ := by
          rw [hv0 p hpS, hv1 q hqS, zero_sub, inner_neg_right, ← inner_neg_left, neg_sub]
        rw [h2]
        exact h
      · exact le_of_eq (by rw [hv0 p hpS, hv0 q hqS, sub_self, inner_zero_right])
  have hdiam : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → v p = v q := by
    intro p hp q hq hpq
    by_cases hpS : p ∈ S
    · rw [hv1 p hpS, hv1 q ((hS p hp q hq hpq).mp hpS)]
    · rw [hv0 p hpS, hv0 q (fun h => hpS ((hS p hp q hq hpq).mpr h))]
  obtain ⟨p, hp, q, hq, hpq, hpS, hqS⟩ := hcross
  have h := perturbation hA v hunit hdiam p hp q hq hpq
  rw [hv1 p hpS, hv0 q hqS] at h
  exact hw h

/-- Let `A` be contact-minimal and let `p ∈ A` lie in no diametral pair and have a unit
neighbour. Then the unit neighbours of `p` lie in no closed half-plane through `p`: for every
nonzero `w` some unit neighbour `q` has `⟪q - p, w⟫ > 0`. -/
theorem unit_neighbours_not_in_half_plane {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
    {p : ℝ²} (hp : p ∈ A) (hpd : ∀ q ∈ A, dist p q ≠ diam (A : Set ℝ²))
    (hpu : ∃ q ∈ A, dist p q = 1) (w : ℝ²) (hw : w ≠ 0) :
    ∃ q ∈ A, dist p q = 1 ∧ 0 < ⟪q - p, w⟫_ℝ := by
  have hS : ∀ a ∈ A, ∀ b ∈ A, dist a b = diam (A : Set ℝ²) →
      (a ∈ ({p} : Set ℝ²) ↔ b ∈ ({p} : Set ℝ²)) := by
    intro a ha b hb hab
    constructor
    · intro h
      rw [Set.mem_singleton_iff] at h
      rw [h] at hab
      exact absurd hab (hpd b hb)
    · intro h
      rw [Set.mem_singleton_iff] at h
      rw [h, dist_comm] at hab
      exact absurd hab (hpd a ha)
  obtain ⟨q, hq, hpq⟩ := hpu
  have hqp : q ∉ ({p} : Set ℝ²) := by
    intro h
    rw [Set.mem_singleton_iff] at h
    rw [h, dist_self] at hpq
    norm_num at hpq
  obtain ⟨a, ha, b, hb, hab, haS, hbS, hneg⟩ := exists_crossing_unit_pair hA {p} hS
    ⟨p, hp, q, hq, hpq, Set.mem_singleton p, hqp⟩ w hw
  rw [Set.mem_singleton_iff] at haS
  rw [haS] at hab hneg
  refine ⟨b, hb, hab, ?_⟩
  have h2 : ⟪b - p, w⟫_ℝ = -⟪p - b, w⟫_ℝ := by
    rw [← inner_neg_left, neg_sub]
  linarith

/-- A nonzero vector of the plane has a nonzero perpendicular vector. -/
lemma exists_perp {u : ℝ²} (hu : u ≠ 0) : ∃ w : ℝ², w ≠ 0 ∧ ⟪u, w⟫_ℝ = 0 := by
  refine ⟨WithLp.toLp 2 ![-u 1, u 0], fun h => hu ?_, ?_⟩
  · have h0 : -u 1 = 0 := by simpa using congrArg (fun x : ℝ² => x 0) h
    have h1 : u 0 = 0 := by simpa using congrArg (fun x : ℝ² => x 1) h
    ext i
    fin_cases i
    · simpa using h1
    · simpa using h0
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, mul_comm]

/-- Let `A` be contact-minimal and let `p ∈ A` lie in no diametral pair and have a unit
neighbour. Then `p` has at least three unit neighbours. -/
theorem three_unit_neighbours {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
    {p : ℝ²} (hp : p ∈ A) (hpd : ∀ q ∈ A, dist p q ≠ diam (A : Set ℝ²))
    (hpu : ∃ q ∈ A, dist p q = 1) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      dist p a = 1 ∧ dist p b = 1 ∧ dist p c = 1 := by
  obtain ⟨a, ha, hpa⟩ := hpu
  have hne : a - p ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h, dist_self] at hpa
    norm_num at hpa
  obtain ⟨w, hw, hperp⟩ := exists_perp hne
  obtain ⟨b, hb, hpb, hbpos⟩ :=
    unit_neighbours_not_in_half_plane hA hp hpd ⟨a, ha, hpa⟩ w hw
  obtain ⟨c, hc, hpc, hcpos⟩ :=
    unit_neighbours_not_in_half_plane hA hp hpd ⟨a, ha, hpa⟩ (-w) (neg_ne_zero.mpr hw)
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

/-- The same as a count: such a point has at least three unit neighbours in `A`. -/
theorem three_le_card_unit_neighbours {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
    {p : ℝ²} (hp : p ∈ A) (hpd : ∀ q ∈ A, dist p q ≠ diam (A : Set ℝ²))
    (hpu : ∃ q ∈ A, dist p q = 1) :
    3 ≤ (A.filter (fun q => dist p q = 1)).card := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hpa, hpb, hpc⟩ :=
    three_unit_neighbours hA hp hpd hpu
  exact Finset.two_lt_card.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hpa⟩,
    b, Finset.mem_filter.mpr ⟨hb, hpb⟩, c, Finset.mem_filter.mpr ⟨hc, hpc⟩, hab, hac, hbc⟩

/-- Let `A` be contact-minimal and let `p ∈ A` lie on a supporting line of `A`: for some nonzero
`w` every point `q` of `A` has `⟪q - p, w⟫ ≤ 0`. Then `p` is an endpoint of a diametral pair or
`p` has no unit neighbour. -/
theorem diametral_or_free_of_supporting_line {n : ℕ} {A : Finset ℝ²}
    (hA : IsContactMinimal n A) {p : ℝ²} (hp : p ∈ A) (w : ℝ²) (hw : w ≠ 0)
    (hsupp : ∀ q ∈ A, ⟪q - p, w⟫_ℝ ≤ 0) :
    (∃ q ∈ A, dist p q = diam (A : Set ℝ²)) ∨ ∀ q ∈ A, dist p q ≠ 1 := by
  by_cases hpd : ∃ q ∈ A, dist p q = diam (A : Set ℝ²)
  · exact Or.inl hpd
  · refine Or.inr fun q hq hpq => ?_
    have hpd' : ∀ q ∈ A, dist p q ≠ diam (A : Set ℝ²) := fun q hq h => hpd ⟨q, hq, h⟩
    obtain ⟨b, hb, -, hpos⟩ :=
      unit_neighbours_not_in_half_plane hA hp hpd' ⟨q, hq, hpq⟩ w hw
    exact absurd (hsupp b hb) (not_le.mpr hpos)

/-- Let `A` be contact-minimal. A point `p` of `A` that is not in the convex hull of the other
points of `A` (that is, a vertex of the convex hull of `A`) is an endpoint of a diametral pair
or has no unit neighbour. -/
theorem diametral_or_free_of_hull_vertex {n : ℕ} {A : Finset ℝ²}
    (hA : IsContactMinimal n A) {p : ℝ²} (hp : p ∈ A)
    (hext : p ∉ convexHull ℝ ((A : Set ℝ²) \ {p})) :
    (∃ q ∈ A, dist p q = diam (A : Set ℝ²)) ∨ ∀ q ∈ A, dist p q ≠ 1 := by
  by_cases hother : ∃ q ∈ A, q ≠ p
  · have hfin : ((A : Set ℝ²) \ {p}).Finite := A.finite_toSet.subset Set.sdiff_subset
    have hclosed : IsClosed (convexHull ℝ ((A : Set ℝ²) \ {p})) :=
      (hfin.isCompact_convexHull ℝ).isClosed
    obtain ⟨f, s, hfp, hfs⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ ((A : Set ℝ²) \ {p})) hclosed hext
    obtain ⟨g, hg⟩ : ∃ g : ℝ², ∀ x : ℝ², ⟪g, x⟫_ℝ = f x :=
      ⟨(InnerProductSpace.toDual ℝ ℝ²).symm f, fun x =>
        InnerProductSpace.toDual_symm_apply⟩
    have hval : ∀ q : ℝ², ⟪q - p, -g⟫_ℝ = f p - f q := by
      intro q
      rw [inner_neg_right, real_inner_comm, hg, map_sub]
      ring
    have hlt : ∀ q ∈ A, q ≠ p → ⟪q - p, -g⟫_ℝ < 0 := by
      intro q hq hqp
      have hmem : q ∈ convexHull ℝ ((A : Set ℝ²) \ {p}) :=
        subset_convexHull ℝ _ ⟨Finset.mem_coe.mpr hq, hqp⟩
      rw [hval]
      linarith [hfs q hmem]
    have hw : -g ≠ 0 := by
      obtain ⟨q, hq, hqp⟩ := hother
      intro h0
      have h := hlt q hq hqp
      rw [h0, inner_zero_right] at h
      exact lt_irrefl 0 h
    refine diametral_or_free_of_supporting_line hA hp (-g) hw fun q hq => ?_
    by_cases hqp : q = p
    · rw [hqp, sub_self, inner_zero_left]
    · exact (hlt q hq hqp).le
  · refine Or.inr fun q hq hpq => ?_
    have hqp : q = p := by
      by_contra hne
      exact hother ⟨q, hq, hne⟩
    rw [hqp, dist_self] at hpq
    norm_num at hpq
end E99.ContactMinimal
