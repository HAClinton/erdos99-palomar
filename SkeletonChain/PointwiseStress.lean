/- Changed again for https://github.com/HAClinton/erdos99-palomar by Hunter Clinton, December 2026: converted to Lean's module system, to Lean 4.37.1 and Mathlib v4.37.1; see NOTICE. -/
module

public import Erdos99Lean.PlaneStatement
public import Mathlib
public import SkeletonChain.SkeletonEHyp

@[expose] public section

/-
# Erdős Problem 99: the pointwise strict stress of a contact-minimal minimizer

Written by the agent of experiment E-39 of the Erdős 99 workstream,
29 Nov 2026. Report: the project log E-39.

This file uses `Interface.lean` (experiment E-26), `ContactMinimal.lean`
(E-12), `StrictStress.lean` (E-19), `SkeletonRelease.lean` and
`SkeletonEHyp.lean` (E-27) and does not compile alone. Check:
  oma_local_check.py assemble Joined.lean Interface.lean ContactMinimal.lean \
      StrictStress.lean SkeletonRelease.lean SkeletonEHyp.lean PointwiseStress.lean
  oma_local_check.py lemmas Joined.lean
The result of this check is recorded in the project note README-pointwise-stress and the project log E-39.

The definitions `HasPointwiseStress`, `StressSign`, `SecondOrderExtension`, `IsFlex` are those
of `SkeletonEHyp.lean` (namespace `E99.Skeleton`), unchanged.

Main declarations (namespace `E99.PointwiseStress`):

* `isFlex_of_admissible` (first-order locking): let `A` be contact-minimal with
  `SecondOrderExtension A`. A field `v` with `⟪x - y, v x - v y⟫ ≥ 0` on the unit pairs and
  `≤ 0` on the diametral pairs of `A` has `⟪x - y, v x - v y⟫ = 0` on all of them
  (`IsFlex A v`).
* `hasPointwiseStress`: a contact-minimal `A` with `SecondOrderExtension A` has
  `HasPointwiseStress A`: symmetric weights `lam, mu ≥ 0`, `lam` supported on the pairs at
  distance `1` and `mu` on the pairs at distance `diam A`, `lam > 0` on every unit pair of `A`,
  `mu > 0` on every diametral pair of `A`, in equilibrium at every point of `A`.
  (Stiemke's lemma `E99.StrictStress.stiemke_pointwise` applied to first-order locking.)
* `skeleton_rowCount_of_sign`, `skeleton_ehyp_of_sign`: so H8 (`rowCount`) and the hypotheses
  of Theorem E for the skeleton need only `StressSign A` and `SecondOrderExtension A` (and the
  density bound H3) besides contact-minimality.

`SecondOrderExtension A` and `StressSign A` stay hypotheses here: they are the conclusions of
N. Stewart's theorems `secondOrder_extension` and `stress_sign` for the set `A`.
-/

namespace E99.PointwiseStress

open Set Metric EuclideanGeometry Filter
open scoped InnerProductSpace Topology
open E99.ContactMinimal E99.StrictStress E99.Skeleton

/- ### Part 1: first-order locking -/

/-- Let the displacements `zp, zq` of the two ends `p, q` of a pair keep its length, and let
them be, up to an error `M * t ^ 2`, `t` times velocities `vp, vq` of norm at most `N`, where
`0 < t < 1`. Then `|⟪p - q, vp - vq⟫| ≤ (2 * |M| * dist p q + 2 * (|M| + N) ^ 2) * t`. -/
lemma abs_inner_le_of_dist_eq {p q zp zq vp vq : ℝ²} {t M N : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hlen : dist (p + zp) (q + zq) = dist p q)
    (hp : ‖zp - t • vp‖ ≤ M * t ^ 2) (hq : ‖zq - t • vq‖ ≤ M * t ^ 2)
    (hvp : ‖vp‖ ≤ N) (hvq : ‖vq‖ ≤ N) :
    |⟪p - q, vp - vq⟫_ℝ| ≤ (2 * |M| * dist p q + 2 * (|M| + N) ^ 2) * t := by
  have hd : dist p q = ‖p - q‖ := dist_eq_norm p q
  have hζ : zp - zq = t • (vp - vq) + ((zp - t • vp) - (zq - t • vq)) := by
    rw [smul_sub]
    abel
  have hsq : ‖(p - q) + (zp - zq)‖ ^ 2 = ‖p - q‖ ^ 2 := by
    have h2 : (p - q) + (zp - zq) = (p + zp) - (q + zq) := by abel
    rw [h2, ← dist_eq_norm, ← dist_eq_norm, hlen]
  rw [norm_add_sq_real] at hsq
  have hin : ⟪p - q, zp - zq⟫_ℝ =
      t * ⟪p - q, vp - vq⟫_ℝ + ⟪p - q, (zp - t • vp) - (zq - t • vq)⟫_ℝ := by
    have h := congrArg (fun u : ℝ² => ⟪p - q, u⟫_ℝ) hζ
    simp only [inner_add_right, real_inner_smul_right] at h
    exact h
  have key : 2 * (t * ⟪p - q, vp - vq⟫_ℝ) =
      -(2 * ⟪p - q, (zp - t • vp) - (zq - t • vq)⟫_ℝ) - ‖zp - zq‖ ^ 2 := by
    rw [hin] at hsq
    linarith
  have ht2 : t ^ 2 ≤ t := by nlinarith
  have hM : M * t ^ 2 ≤ |M| * t ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self M) (sq_nonneg t)
  have hr : ‖(zp - t • vp) - (zq - t • vq)‖ ≤ 2 * (|M| * t ^ 2) := by
    have h := norm_sub_le (zp - t • vp) (zq - t • vq)
    linarith
  have hdr : |⟪p - q, (zp - t • vp) - (zq - t • vq)⟫_ℝ| ≤ ‖p - q‖ * (2 * (|M| * t ^ 2)) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
  have hz : ∀ {z v : ℝ²}, ‖z - t • v‖ ≤ M * t ^ 2 → ‖v‖ ≤ N → ‖z‖ ≤ t * (|M| + N) := by
    intro z v hzv hv
    have h1 : ‖z‖ ≤ ‖z - t • v‖ + ‖t • v‖ := by
      have h := norm_add_le (z - t • v) (t • v)
      rw [sub_add_cancel] at h
      exact h
    have h2 : ‖t • v‖ = t * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le]
    have h3 : |M| * t ^ 2 ≤ |M| * t := mul_le_mul_of_nonneg_left ht2 (abs_nonneg M)
    have h4 : t * ‖v‖ ≤ t * N := mul_le_mul_of_nonneg_left hv ht0.le
    rw [h2] at h1
    linarith
  have hζn : ‖zp - zq‖ ≤ 2 * (t * (|M| + N)) := by
    have h := norm_sub_le zp zq
    linarith [hz hp hvp, hz hq hvq]
  have hζ2 : ‖zp - zq‖ ^ 2 ≤ (2 * (t * (|M| + N))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hζn 2
  have hζ0 : 0 ≤ ‖zp - zq‖ ^ 2 := sq_nonneg _
  have hC : t * ((2 * |M| * dist p q + 2 * (|M| + N) ^ 2) * t) =
      ‖p - q‖ * (2 * (|M| * t ^ 2)) + (2 * (t * (|M| + N))) ^ 2 / 2 := by
    rw [hd]
    ring
  obtain ⟨hdr1, hdr2⟩ := abs_le.mp hdr
  rw [abs_le]
  constructor
  · refine le_of_mul_le_mul_left ?_ ht0
    rw [mul_neg, hC]
    linarith
  · refine le_of_mul_le_mul_left ?_ ht0
    rw [hC]
    linarith

/-- **First-order locking.** Let `A` be a contact-minimal triangle-free minimizer that has the
second-order extension property. If a field `v` has `⟪x - y, v x - v y⟫ ≥ 0` on every unit pair
and `⟪x - y, v x - v y⟫ ≤ 0` on every diametral pair of `A`, then all these products are `0`:
`v` is a first-order flex. (The extension gives feasible configurations `x + z x` near `A` with
`z = t • v + O(t ^ 2)`; by the locking principle they keep the length of every unit pair and of
every diametral pair; divide by `t` and let `t → 0`.) -/
theorem isFlex_of_admissible {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
    (hext : SecondOrderExtension A) {v : ℝ² → ℝ²}
    (hU : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → 0 ≤ ⟪x - y, v x - v y⟫_ℝ)
    (hT : ∀ x ∈ A, ∀ y ∈ A, dist x y = diam (A : Set ℝ²) → ⟪x - y, v x - v y⟫_ℝ ≤ 0) :
    IsFlex A v := by
  obtain ⟨M, δ₁, hδ₁, hz⟩ := hext v hU hT
  obtain ⟨δ, hδ⟩ := exists_isGap hA.1.2.1.1
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ∑ x ∈ A, ‖v x‖ := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by
    rw [hN]
    exact Finset.sum_nonneg fun x _ => norm_nonneg _
  have hvN : ∀ x ∈ A, ‖v x‖ ≤ N := by
    intro x hx
    rw [hN]
    exact Finset.single_le_sum (f := fun x => ‖v x‖) (fun y _ => norm_nonneg _) hx
  have hD : 0 < diam (A : Set ℝ²) := lt_of_lt_of_le one_pos (one_le_diam hA.1.2.1)
  have hc : 0 < |M| + N + 1 := by linarith [abs_nonneg M]
  have hδ₂ : 0 < min δ₁ (min 1 (δ / (4 * (|M| + N + 1)))) :=
    lt_min hδ₁ (lt_min one_pos (div_pos hδ.1 (mul_pos four_pos hc)))
  have hbound : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 ∨ dist p q = diam (A : Set ℝ²) →
      ∀ t : ℝ, 0 < t → t < min δ₁ (min 1 (δ / (4 * (|M| + N + 1)))) →
        |⟪p - q, v p - v q⟫_ℝ| ≤ (2 * |M| * dist p q + 2 * (|M| + N) ^ 2) * t := by
    intro p hp q hq hpq t ht0 ht
    have ht1 : t < δ₁ := lt_of_lt_of_le ht (min_le_left _ _)
    have ht2 : t < 1 := lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _))
    have ht3 : t < δ / (4 * (|M| + N + 1)) :=
      lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨z, hzv, hzU, hzT⟩ := hz t ⟨ht0, ht1⟩
    -- the displacement `z` is small
    have hsmall : ∀ x ∈ A, ‖z x‖ < δ / 4 := by
      intro x hx
      have h1 : ‖z x‖ ≤ ‖z x - t • v x‖ + ‖t • v x‖ := by
        have h := norm_add_le (z x - t • v x) (t • v x)
        rw [sub_add_cancel] at h
        exact h
      have h2 : ‖t • v x‖ = t * ‖v x‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht0.le]
      have h4 : M * t ^ 2 ≤ |M| * t := by
        have h5 : t ^ 2 ≤ t := by nlinarith
        exact (mul_le_mul_of_nonneg_right (le_abs_self M) (sq_nonneg t)).trans
          (mul_le_mul_of_nonneg_left h5 (abs_nonneg M))
      have h6 : t * ‖v x‖ ≤ t * N := mul_le_mul_of_nonneg_left (hvN x hx) ht0.le
      have h7 : t * (4 * (|M| + N + 1)) < δ := (lt_div_iff₀ (mul_pos four_pos hc)).mp ht3
      have h8 := hzv x hx
      rw [h2] at h1
      linarith
    have hf : ∀ x ∈ A, dist (x + z x) x < δ / 4 := by
      intro x hx
      rw [dist_eq_norm, add_sub_cancel_left]
      exact hsmall x hx
    -- so the configuration `x + z x` is feasible, and the locking principle applies
    have hlock := (locking hA hδ (fun x => x + z x) hf).mp
      ⟨fun x hx y hy hne => by
          by_cases h1 : dist x y = 1
          · exact hzU x hx y hy h1
          · exact (hδ.one_lt_dist (f := fun x => x + z x) hf hx hy hne h1).le,
        fun x hx y hy => by
          by_cases hne : x = y
          · rw [hne, dist_self]
            exact hD.le
          · by_cases h1 : dist x y = diam (A : Set ℝ²)
            · exact hzT x hx y hy h1
            · exact (hδ.dist_lt_diam (f := fun x => x + z x) hf hx hy hne h1).le⟩
    have hlen : dist (p + z p) (q + z q) = dist p q := by
      rcases hpq with h1 | h1
      · rw [h1]
        exact hlock.1 p hp q hq h1
      · rw [h1]
        exact hlock.2 p hp q hq h1
    exact abs_inner_le_of_dist_eq ht0 ht2 hlen (hzv p hp) (hzv q hq) (hvN p hp) (hvN q hq)
  have hzero : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 ∨ dist p q = diam (A : Set ℝ²) →
      ⟪p - q, v p - v q⟫_ℝ = 0 := by
    intro p hp q hq hpq
    exact abs_eq_zero.mp (le_antisymm (le_zero_of_forall_small hδ₂ (hbound p hp q hq hpq))
      (abs_nonneg _))
  exact ⟨fun p hp q hq h => hzero p hp q hq (Or.inl h),
    fun p hp q hq h => hzero p hp q hq (Or.inr h)⟩

/- ### Part 2: weights on the pairs at a given distance -/

/-- The weight `|μ (x, y)|` on the pairs at distance `D`, and `0` on all other pairs. -/
noncomputable def cutWeight (D : ℝ) (μ : ℝ² × ℝ² → ℝ) (x y : ℝ²) : ℝ :=
  if dist x y = D then |μ (x, y)| else 0

lemma cutWeight_of_eq {D : ℝ} {μ : ℝ² × ℝ² → ℝ} {x y : ℝ²} (h : dist x y = D) :
    cutWeight D μ x y = |μ (x, y)| := if_pos h

lemma cutWeight_of_ne {D : ℝ} {μ : ℝ² × ℝ² → ℝ} {x y : ℝ²} (h : dist x y ≠ D) :
    cutWeight D μ x y = 0 := if_neg h

lemma cutWeight_nonneg (D : ℝ) (μ : ℝ² × ℝ² → ℝ) (x y : ℝ²) : 0 ≤ cutWeight D μ x y := by
  by_cases h : dist x y = D
  · rw [cutWeight_of_eq h]
    exact abs_nonneg _
  · exact (cutWeight_of_ne h).ge

/-- The symmetric weight `cutWeight D μ x y + cutWeight D μ y x`. -/
noncomputable def symWeight (D : ℝ) (μ : ℝ² × ℝ² → ℝ) (x y : ℝ²) : ℝ :=
  cutWeight D μ x y + cutWeight D μ y x

lemma symWeight_nonneg (D : ℝ) (μ : ℝ² × ℝ² → ℝ) (x y : ℝ²) : 0 ≤ symWeight D μ x y :=
  add_nonneg (cutWeight_nonneg D μ x y) (cutWeight_nonneg D μ y x)

lemma symWeight_comm (D : ℝ) (μ : ℝ² × ℝ² → ℝ) (x y : ℝ²) :
    symWeight D μ x y = symWeight D μ y x := add_comm _ _

lemma symWeight_of_ne {D : ℝ} {μ : ℝ² × ℝ² → ℝ} {x y : ℝ²} (h : dist x y ≠ D) :
    symWeight D μ x y = 0 := by
  have h' : dist y x ≠ D := by
    rw [dist_comm]
    exact h
  unfold symWeight
  rw [cutWeight_of_ne h, cutWeight_of_ne h', add_zero]

lemma symWeight_pos {D : ℝ} {μ : ℝ² × ℝ² → ℝ} {x y : ℝ²} (h : dist x y = D)
    (hpos : 0 < μ (x, y)) : 0 < symWeight D μ x y := by
  unfold symWeight
  rw [cutWeight_of_eq h]
  exact add_pos_of_pos_of_nonneg (abs_pos.mpr hpos.ne') (cutWeight_nonneg D μ y x)

/- ### Part 3: virtual work -/

/-- Summation by parts over the ordered pairs of `A`, for a weight `c` that need not be
symmetric: the sum of `c x y * ⟪x - y, v x - v y⟫` is the virtual work of the forces of the
symmetrised weight `c x y + c y x`. -/
lemma sum_pairs_inner (A : Finset ℝ²) (c : ℝ² → ℝ² → ℝ) (v : ℝ² → ℝ²) :
    ∑ x ∈ A, ∑ y ∈ A, c x y * ⟪x - y, v x - v y⟫_ℝ =
      ∑ x ∈ A, ⟪∑ y ∈ A, (c x y + c y x) • (x - y), v x⟫_ℝ := by
  have h1 : ∀ x ∈ A, ⟪∑ y ∈ A, (c x y + c y x) • (x - y), v x⟫_ℝ =
      ∑ y ∈ A, c x y * ⟪x - y, v x⟫_ℝ + ∑ y ∈ A, c y x * ⟪x - y, v x⟫_ℝ := by
    intro x _
    rw [sum_inner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [real_inner_smul_left, add_mul]
  have h2 : ∑ x ∈ A, ∑ y ∈ A, c x y * ⟪x - y, v y⟫_ℝ =
      -∑ x ∈ A, ∑ y ∈ A, c y x * ⟪x - y, v x⟫_ℝ := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← neg_sub x y, inner_neg_left, mul_neg]
  have h3 : ∑ x ∈ A, ∑ y ∈ A, c x y * ⟪x - y, v x - v y⟫_ℝ =
      ∑ x ∈ A, ∑ y ∈ A, c x y * ⟪x - y, v x⟫_ℝ -
        ∑ x ∈ A, ∑ y ∈ A, c x y * ⟪x - y, v y⟫_ℝ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [inner_sub_right, mul_sub]
  rw [h3, h2, sub_neg_eq_add, Finset.sum_congr rfl h1, Finset.sum_add_distrib]

/-- For a weight `μ` that is positive on the ordered pairs of `A` at distance `D`, the weighted
sum of `⟪x - y, v x - v y⟫` over these pairs is the virtual work of the forces of the symmetric
weight `symWeight D μ`. -/
lemma sum_filter_eq_sum_force (A : Finset ℝ²) (D : ℝ) (μ : ℝ² × ℝ² → ℝ)
    (hμ : ∀ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = D), 0 < μ z) (v : ℝ² → ℝ²) :
    ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = D), μ z * ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ =
      ∑ x ∈ A, ⟪∑ y ∈ A, symWeight D μ x y • (x - y), v x⟫_ℝ := by
  have h1 : ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = D),
        μ z * ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ =
      ∑ x ∈ A, ∑ y ∈ A, cutWeight D μ x y * ⟪x - y, v x - v y⟫_ℝ := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    by_cases h : dist x y = D
    · have hpos := hμ (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, h⟩)
      rw [cutWeight_of_eq h, abs_of_pos hpos]
      exact if_pos h
    · rw [cutWeight_of_ne h, zero_mul]
      exact if_neg h
  rw [h1]
  exact sum_pairs_inner A (cutWeight D μ) v

/- ### Part 4: the pointwise strict stress -/

/-- The rows of the first-order system of `A`: the functional `v ↦ ⟪x - y, v x - v y⟫` for a
pair `(x, y)` in the left summand (the unit pairs), and its negative for a pair in the right
summand (the diametral pairs). -/
noncomputable def row : (ℝ² × ℝ²) ⊕ (ℝ² × ℝ²) → (ℝ² → ℝ²) →ₗ[ℝ] ℝ :=
  Sum.elim (fun z => edgeFun z.1 z.2) (fun z => -edgeFun z.1 z.2)

lemma row_inl (z : ℝ² × ℝ²) (v : ℝ² → ℝ²) :
    row (Sum.inl z) v = ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ := rfl

lemma row_inr (z : ℝ² × ℝ²) (v : ℝ² → ℝ²) :
    row (Sum.inr z) v = -⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ := rfl

/-- **The pointwise strict stress of a contact-minimal minimizer.** A contact-minimal
triangle-free minimizer `A` that has the second-order extension property has a strict
equilibrium stress in pointwise form: symmetric weights `lam, mu ≥ 0` on the pairs of points,
`lam x y = 0` unless `dist x y = 1`, `mu x y = 0` unless `dist x y = diam A`, with `lam > 0` on
every unit pair of `A` and `mu > 0` on every diametral pair of `A`, such that
`∑ y ∈ A, lam x y • (x - y) = ∑ y ∈ A, mu x y • (x - y)` at every point `x` of `A`.
(Stiemke's lemma for the rows `row`; its hypothesis is first-order locking.) -/
theorem hasPointwiseStress {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
    (hext : SecondOrderExtension A) : HasPointwiseStress A := by
  have hmemU : ∀ z : ℝ² × ℝ², z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1) ↔
      z.1 ∈ A ∧ z.2 ∈ A ∧ dist z.1 z.2 = 1 := by
    intro z
    rw [Finset.mem_filter, Finset.mem_product, and_assoc]
  have hmemT : ∀ z : ℝ² × ℝ²,
      z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = diam (A : Set ℝ²)) ↔
        z.1 ∈ A ∧ z.2 ∈ A ∧ dist z.1 z.2 = diam (A : Set ℝ²) := by
    intro z
    rw [Finset.mem_filter, Finset.mem_product, and_assoc]
  obtain ⟨μ₀, hμ₀, hsum⟩ := stiemke_pointwise
    (((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)).disjSum
      ((A ×ˢ A).filter (fun z => dist z.1 z.2 = diam (A : Set ℝ²)))) row (by
      intro v hv
      have hflex : IsFlex A v := isFlex_of_admissible hA hext
        (fun x hx y hy hxy =>
          hv (Sum.inl (x, y)) (Finset.inl_mem_disjSum.mpr ((hmemU _).mpr ⟨hx, hy, hxy⟩)))
        (fun x hx y hy hxy => by
          have h0 := hv (Sum.inr (x, y))
            (Finset.inr_mem_disjSum.mpr ((hmemT _).mpr ⟨hx, hy, hxy⟩))
          rw [row_inr] at h0
          exact neg_nonneg.mp h0)
      intro e he
      rcases Finset.mem_disjSum.mp he with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · obtain ⟨h1, h2, h3⟩ := (hmemU z).mp hz
        rw [row_inl]
        exact hflex.1 z.1 h1 z.2 h2 h3
      · obtain ⟨h1, h2, h3⟩ := (hmemT z).mp hz
        rw [row_inr, hflex.2 z.1 h1 z.2 h2 h3, neg_zero])
  -- the two weights have the same virtual work on every field
  have hforce : ∀ v : ℝ² → ℝ²,
      ∑ x ∈ A, ⟪∑ y ∈ A, symWeight 1 (fun z => μ₀ (Sum.inl z)) x y • (x - y), v x⟫_ℝ =
        ∑ x ∈ A, ⟪∑ y ∈ A,
          symWeight (diam (A : Set ℝ²)) (fun z => μ₀ (Sum.inr z)) x y • (x - y), v x⟫_ℝ := by
    intro v
    have h1 := hsum v
    rw [Finset.sum_disjSum] at h1
    have hU : ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
          μ₀ (Sum.inl z) * row (Sum.inl z) v =
        ∑ x ∈ A, ⟪∑ y ∈ A, symWeight 1 (fun z => μ₀ (Sum.inl z)) x y • (x - y), v x⟫_ℝ :=
      sum_filter_eq_sum_force A 1 (fun z => μ₀ (Sum.inl z))
        (fun z hz => hμ₀ _ (Finset.inl_mem_disjSum.mpr hz)) v
    have hT : ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = diam (A : Set ℝ²)),
          μ₀ (Sum.inr z) * row (Sum.inr z) v =
        -∑ x ∈ A, ⟪∑ y ∈ A,
          symWeight (diam (A : Set ℝ²)) (fun z => μ₀ (Sum.inr z)) x y • (x - y), v x⟫_ℝ := by
      rw [← sum_filter_eq_sum_force A (diam (A : Set ℝ²)) (fun z => μ₀ (Sum.inr z))
        (fun z hz => hμ₀ _ (Finset.inr_mem_disjSum.mpr hz)) v, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [row_inr, mul_neg]
    rw [hU, hT] at h1
    exact add_neg_eq_zero.mp h1
  -- so they have the same force at every point: test with the difference of the forces
  have heq : ∀ x ∈ A, ∑ y ∈ A, symWeight 1 (fun z => μ₀ (Sum.inl z)) x y • (x - y) =
      ∑ y ∈ A, symWeight (diam (A : Set ℝ²)) (fun z => μ₀ (Sum.inr z)) x y • (x - y) := by
    obtain ⟨F, hF⟩ : ∃ F : ℝ² → ℝ², ∀ x, F x =
        ∑ y ∈ A, symWeight 1 (fun z => μ₀ (Sum.inl z)) x y • (x - y) -
          ∑ y ∈ A, symWeight (diam (A : Set ℝ²)) (fun z => μ₀ (Sum.inr z)) x y • (x - y) :=
      ⟨_, fun _ => rfl⟩
    have h0 : ∑ x ∈ A, ⟪F x, F x⟫_ℝ = 0 := by
      have h1 : ∀ x ∈ A, ⟪F x, F x⟫_ℝ =
          ⟪∑ y ∈ A, symWeight 1 (fun z => μ₀ (Sum.inl z)) x y • (x - y), F x⟫_ℝ -
            ⟪∑ y ∈ A, symWeight (diam (A : Set ℝ²)) (fun z => μ₀ (Sum.inr z)) x y • (x - y),
              F x⟫_ℝ := by
        intro x _
        rw [← inner_sub_left, ← hF x]
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, hforce F, sub_self]
    intro x hx
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => real_inner_self_nonneg)).mp h0 x hx
    have h3 : F x = 0 := inner_self_eq_zero.mp h2
    rw [hF x] at h3
    exact sub_eq_zero.mp h3
  exact ⟨symWeight 1 (fun z => μ₀ (Sum.inl z)),
    symWeight (diam (A : Set ℝ²)) (fun z => μ₀ (Sum.inr z)),
    fun x y => symWeight_nonneg _ _ x y, fun x y => symWeight_nonneg _ _ x y,
    fun x y => symWeight_comm _ _ x y, fun x y => symWeight_comm _ _ x y,
    fun x y h => symWeight_of_ne h, fun x y h => symWeight_of_ne h,
    fun x hx y hy h => symWeight_pos h
      (hμ₀ _ (Finset.inl_mem_disjSum.mpr ((hmemU _).mpr ⟨hx, hy, h⟩))),
    fun x hx y hy h => symWeight_pos h
      (hμ₀ _ (Finset.inr_mem_disjSum.mpr ((hmemT _).mpr ⟨hx, hy, h⟩))),
    heq⟩

/- ### Part 5: the row count and the hypotheses of Theorem E -/

/-- **H8** (field `rowCount`) **for the skeleton of a contact-minimal minimizer**, from the
conclusions of N. Stewart's theorems `stress_sign` and `secondOrder_extension` for the set `A`
alone: `2 * |S| ≤ m + t + 2`, where `m` is the number of unit pairs and `t` the number of
diametral pairs of the skeleton `S`. -/
theorem skeleton_rowCount_of_sign {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
    (hsign : StressSign A) (hext : SecondOrderExtension A) :
    2 * (skeleton A).card ≤
      (Erdos99.unitEdges (skeleton A)).card + (Erdos99.diamPairs (skeleton A)).card + 2 :=
  skeleton_rowCount_of_stress hA (hasPointwiseStress hA hext) hsign hext

/-- **The skeleton of a contact-minimal minimizer has the hypotheses of Theorem E**, given H3
(`density`), `StressSign A` and `SecondOrderExtension A`. -/
theorem skeleton_ehyp_of_sign {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) (hn : 3 ≤ n)
    (hdensity : Real.pi / (2 * Real.sqrt 3) * Erdos99.diam (skeleton A) ^ 2 ≤
      ((skeleton A).card : ℝ))
    (hsign : StressSign A) (hext : SecondOrderExtension A) :
    Erdos99.EHyp (skeleton A) :=
  skeleton_ehyp_of_stress hA hn hdensity (hasPointwiseStress hA hext) hsign hext

end E99.PointwiseStress
