module

public import Erdos99Lean.Defs

@[expose] public section

/-!
# Erdős 99 in Lean, Tier 3: the k = 47 lattice certificate

Workspace file `data/erdos-99/lean/Erdos99Lean/CertK47.lean` (pilot, 2026-12-03).

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `NUMBER_THEORY:NT4 k = 47 certificate` (registry status CONFIRMED-NUMERICAL): there is a set of
  210 points of the unit triangular lattice whose squared diameter is at most 223, below
  `D_47² = 1 / (2 sin (π/94))²`. Here it is proved in full: `exists_certK47`.
  The other certificates of NT4 (k = 17, 23, 29, 31, 35, ...) are NOT here.
* `HOOPS2:k = 47 210-point set` (CONFIRMED-NUMERICAL), its conclusion only (`P_47 + m` is not
  optimal for any `m ≤ 163`), by this lattice certificate and not by the set of HOOPS2:
  `not_isOptimal_of_D47_le_diam_of_le_210`, and `Hoop47.lean` for the hoop itself.

The points are those of `data/erdos-99/scratch/g3/experts/number_theory/cert_k47.txt`, in the same
order (`audit.py` compares the two lists). `(a, b)` stands for the point `a + b e^{iπ/3}`, that is
`(a + b/2, b √3/2)`.

## Definitions, in plain words

* `certK47Coords`: the 210 pairs `(a, b)` of the certificate file.
* `latNorm p q`: for `p = (a, b)` and `q = (c, d)`, the integer `x² + x y + y²` with `x = a - c` and
  `y = b - d`. It is the squared distance of the two lattice points (`dist_latPt_sq`).
* `certK47DiamCheck`: the Bool `true` exactly when `latNorm p q ≤ 223` for all 210 · 210 ordered
  pairs of listed points.
* `pairwiseNeB l`: the Bool `true` exactly when the entries of the list `l` are pairwise different.
* `latPt (a, b)`: the point `(a + b/2, b √3/2)` of the plane.
* `certK47`: the finite set of the points `latPt p` for `p` in `certK47Coords`.

## Theorems, in plain words

* `certK47DiamCheck_eq_true`: the Bool `certK47DiamCheck` is `true`. The kernel evaluates all
  44,100 ordered pairs (the 21,945 unordered pairs twice, and the diagonal); proved by `decide`.
* `certK47_pairwiseNeB`: the 210 listed pairs are pairwise different; proved by `decide`.
* `certK47Coords_length`: the list has 210 entries.
* `nodup_of_pairwiseNeB`: a list that passes `pairwiseNeB` has no repeated entry.
* `latPt_apply_zero`, `latPt_apply_one`: the two coordinates of `latPt (a, b)`.
* `dist_latPt_sq`, `dist_latPt`: the distance of two lattice points is `√(latNorm p q)`.
* `latNorm_pos`: `latNorm p q ≥ 1` for different `p`, `q` (the form `x² + xy + y²` is positive).
* `one_le_dist_latPt`: two different lattice points are at least 1 apart.
* `latPt_injective`: different pairs give different points.
* `mem_certK47`: membership in `certK47`.
* `certK47_card`: `certK47` has exactly 210 points.
* `certK47_hasMinDist1`: `certK47` has minimum distance exactly 1 (formal-conjectures'
  `Erdos99.HasMinDist1`).
* `latNorm_le_of_mem`: any two listed pairs have `latNorm ≤ 223`.
* `certK47_diam_le`: the diameter of `certK47` is at most `√223`.
* `sqrt_223_lt_D47`: `√223 < 1 / (2 sin (π/94))`. Uses only `sin x < x` and `π < 3.1416`.
* `certK47_diam_lt`: the diameter of `certK47` is less than `1 / (2 sin (π/94))`.
* `exists_certK47`: there is a set of 210 points of the plane with minimum distance exactly 1 and
  diameter less than `1 / (2 sin (π/94))`.
* `not_isOptimal_of_D47_le_diam`: a finite set of diameter at least `1 / (2 sin (π/94))` is not an
  optimal 210-set.
* `not_isMinOn_of_D47_le_diam`: the same in the words of `Erdos99.erdos_99`: a 210-point set of
  minimum distance exactly 1 and diameter at least `1 / (2 sin (π/94))` does not minimize the
  diameter among such sets.
* `exists_certK47_of_le_210`: for every `n` with `2 ≤ n ≤ 210` there is an `n`-point set with
  minimum distance exactly 1 and diameter less than `1 / (2 sin (π/94))` (a subset of `certK47`).
* `not_isOptimal_of_D47_le_diam_of_le_210`: for every `n ≤ 210`, a finite set of diameter at least
  `1 / (2 sin (π/94))` is not an optimal `n`-set.

Dialect: the site checker's (`context/checker-rules.md`). The two big checks are plain `decide`
on a Bool, with the recursion and heartbeat limits lifted; no `native_decide`.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/-- The certificate: lattice coordinates `(a, b)` of 210 points, `(a, b)` standing for
`a + b e^{iπ/3}`. Same entries, same order as `cert_k47.txt`. -/
def certK47Coords : List (ℤ × ℤ) := [
  (-2, 5), (-2, 6), (-1, 2), (-1, 3), (-1, 4), (-1, 5), (-1, 6), (-1, 7), (-1, 8), (0, 0),
  (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, -1),
  (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9),
  (2, -2), (2, -1), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7),
  (2, 8), (2, 9), (2, 10), (3, -3), (3, -2), (3, -1), (3, 0), (3, 1), (3, 2), (3, 3),
  (3, 4), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (4, -4), (4, -3), (4, -2),
  (4, -1), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (4, 7), (4, 8),
  (4, 9), (5, -5), (5, -4), (5, -3), (5, -2), (5, -1), (5, 0), (5, 1), (5, 2), (5, 3),
  (5, 4), (5, 5), (5, 6), (5, 7), (5, 8), (5, 9), (6, -5), (6, -4), (6, -3), (6, -2),
  (6, -1), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (6, 7), (6, 8),
  (6, 9), (7, -6), (7, -5), (7, -4), (7, -3), (7, -2), (7, -1), (7, 0), (7, 1), (7, 2),
  (7, 3), (7, 4), (7, 5), (7, 6), (7, 7), (7, 8), (8, -6), (8, -5), (8, -4), (8, -3),
  (8, -2), (8, -1), (8, 0), (8, 1), (8, 2), (8, 3), (8, 4), (8, 5), (8, 6), (8, 7),
  (8, 8), (9, -7), (9, -6), (9, -5), (9, -4), (9, -3), (9, -2), (9, -1), (9, 0), (9, 1),
  (9, 2), (9, 3), (9, 4), (9, 5), (9, 6), (9, 7), (10, -7), (10, -6), (10, -5), (10, -4),
  (10, -3), (10, -2), (10, -1), (10, 0), (10, 1), (10, 2), (10, 3), (10, 4), (10, 5), (10, 6),
  (11, -7), (11, -6), (11, -5), (11, -4), (11, -3), (11, -2), (11, -1), (11, 0), (11, 1), (11, 2),
  (11, 3), (11, 4), (11, 5), (11, 6), (12, -7), (12, -6), (12, -5), (12, -4), (12, -3), (12, -2),
  (12, -1), (12, 0), (12, 1), (12, 2), (12, 3), (12, 4), (13, -7), (13, -6), (13, -5), (13, -4),
  (13, -3), (13, -2), (13, -1), (13, 0), (13, 1), (13, 2), (13, 3), (14, -6), (14, -5), (14, -4),
  (14, -3), (14, -2), (14, -1), (14, 0), (14, 1), (15, -5), (15, -4), (15, -3), (15, -2), (15, -1)]

/-- The squared distance of the lattice points `p` and `q`: `x² + x y + y²` for the coordinate
differences `x`, `y`. -/
def latNorm (p q : ℤ × ℤ) : ℤ :=
  (p.1 - q.1) * (p.1 - q.1) + (p.1 - q.1) * (p.2 - q.2) + (p.2 - q.2) * (p.2 - q.2)

/-- `true` exactly when every ordered pair of listed points has squared distance at most 223. -/
def certK47DiamCheck : Bool :=
  certK47Coords.all (fun p => certK47Coords.all (fun q => decide (latNorm p q ≤ 223)))

/-- `true` exactly when the entries of the list are pairwise different. -/
def pairwiseNeB : List (ℤ × ℤ) → Bool
  | [] => true
  | p :: l => l.all (fun q => decide (p ≠ q)) && pairwiseNeB l

/- ### The kernel checks -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The kernel evaluates all 44,100 ordered pairs. -/
theorem certK47DiamCheck_eq_true : certK47DiamCheck = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certK47_pairwiseNeB : pairwiseNeB certK47Coords = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certK47Coords_length : certK47Coords.length = 210 := by decide

theorem nodup_of_pairwiseNeB (l : List (ℤ × ℤ)) (h : pairwiseNeB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons p l ih =>
    simp only [pairwiseNeB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact List.nodup_cons.2 ⟨fun hp => h.1 p hp rfl, ih h.2⟩

/- ### Lattice points in the plane -/

/-- The point `a + b e^{iπ/3} = (a + b/2, b √3/2)` of the plane. -/
noncomputable def latPt (p : ℤ × ℤ) : ℝ² :=
  !₂[(p.1 : ℝ) + (p.2 : ℝ) / 2, (p.2 : ℝ) * (Real.sqrt 3 / 2)]

theorem latPt_apply_zero (p : ℤ × ℤ) : latPt p 0 = (p.1 : ℝ) + (p.2 : ℝ) / 2 := rfl

theorem latPt_apply_one (p : ℤ × ℤ) : latPt p 1 = (p.2 : ℝ) * (Real.sqrt 3 / 2) := rfl

/-- The squared distance of two lattice points is `latNorm`. -/
theorem dist_latPt_sq (p q : ℤ × ℤ) :
    dist (latPt p) (latPt q) ^ 2 = ((latNorm p q : ℤ) : ℝ) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [latPt_apply_zero, latPt_apply_one, Real.dist_eq, sq_abs]
  unfold latNorm
  push_cast
  linear_combination (((p.2 : ℝ) - (q.2 : ℝ)) ^ 2 / 4) * h3

theorem dist_latPt (p q : ℤ × ℤ) :
    dist (latPt p) (latPt q) = Real.sqrt ((latNorm p q : ℤ) : ℝ) := by
  rw [← dist_latPt_sq, Real.sqrt_sq dist_nonneg]

/-- The form `x² + x y + y²` is positive: different lattice points have `latNorm ≥ 1`. -/
theorem latNorm_pos (p q : ℤ × ℤ) (h : p ≠ q) : 0 < latNorm p q := by
  unfold latNorm
  have hne : p.1 - q.1 ≠ 0 ∨ p.2 - q.2 ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact h (Prod.ext (sub_eq_zero.1 hcon.1) (sub_eq_zero.1 hcon.2))
  rcases hne with hx | hy
  · nlinarith [sq_nonneg (p.1 - q.1 + 2 * (p.2 - q.2)), mul_self_pos.2 hx]
  · nlinarith [sq_nonneg (2 * (p.1 - q.1) + (p.2 - q.2)), mul_self_pos.2 hy]

/-- Two different lattice points are at least 1 apart. -/
theorem one_le_dist_latPt (p q : ℤ × ℤ) (h : p ≠ q) : 1 ≤ dist (latPt p) (latPt q) := by
  rw [dist_latPt, Real.one_le_sqrt]
  have h1 : (1 : ℤ) ≤ latNorm p q := by
    have h0 := latNorm_pos p q h
    omega
  exact_mod_cast h1

theorem latPt_injective : Function.Injective latPt := by
  intro p q h
  by_contra hne
  have h1 := one_le_dist_latPt p q hne
  rw [h, dist_self] at h1
  linarith

/- ### The certificate set -/

/-- The certificate: the 210 lattice points, as a finite set of the plane. -/
noncomputable def certK47 : Finset ℝ² :=
  certK47Coords.toFinset.map ⟨latPt, latPt_injective⟩

theorem mem_certK47 (x : ℝ²) : x ∈ certK47 ↔ ∃ p ∈ certK47Coords, latPt p = x := by
  unfold certK47
  rw [Finset.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, List.mem_toFinset.1 hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, List.mem_toFinset.2 hp, rfl⟩

/-- The certificate has exactly 210 points. -/
theorem certK47_card : certK47.card = 210 := by
  unfold certK47
  rw [Finset.card_map,
    List.toFinset_card_of_nodup (nodup_of_pairwiseNeB _ certK47_pairwiseNeB)]
  exact certK47Coords_length

/-- The certificate has minimum distance exactly 1. -/
theorem certK47_hasMinDist1 : Erdos99.HasMinDist1 certK47 := by
  constructor
  · intro x hx y hy hxy
    obtain ⟨p, _, rfl⟩ := (mem_certK47 x).1 hx
    obtain ⟨q, _, rfl⟩ := (mem_certK47 y).1 hy
    have hpq : p ≠ q := fun h => hxy (by rw [h])
    exact one_le_dist_latPt p q hpq
  · have h00 : ((0, 0) : ℤ × ℤ) ∈ certK47Coords := by decide
    have h01 : ((0, 1) : ℤ × ℤ) ∈ certK47Coords := by decide
    refine ⟨latPt (0, 0), (mem_certK47 _).2 ⟨(0, 0), h00, rfl⟩,
      latPt (0, 1), (mem_certK47 _).2 ⟨(0, 1), h01, rfl⟩, ?_⟩
    have h : latNorm (0, 0) (0, 1) = 1 := by decide
    rw [dist_latPt, h, Int.cast_one, Real.sqrt_one]

/-- Any two listed points have squared distance at most 223. -/
theorem latNorm_le_of_mem (p q : ℤ × ℤ) (hp : p ∈ certK47Coords) (hq : q ∈ certK47Coords) :
    latNorm p q ≤ 223 := by
  have h := certK47DiamCheck_eq_true
  unfold certK47DiamCheck at h
  rw [List.all_eq_true] at h
  have h1 := h p hp
  rw [List.all_eq_true] at h1
  exact of_decide_eq_true (h1 q hq)

/-- The diameter of the certificate is at most `√223`. -/
theorem certK47_diam_le : Metric.diam (certK47 : Set ℝ²) ≤ Real.sqrt 223 := by
  refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) ?_
  intro x hx y hy
  obtain ⟨p, hp, rfl⟩ := (mem_certK47 x).1 (Finset.mem_coe.1 hx)
  obtain ⟨q, hq, rfl⟩ := (mem_certK47 y).1 (Finset.mem_coe.1 hy)
  rw [dist_latPt]
  apply Real.sqrt_le_sqrt
  have h := latNorm_le_of_mem p q hp hq
  exact_mod_cast h

/-- `√223 < D_47 = 1 / (2 sin (π/94))`, from `sin x < x` and `π < 3.1416`. -/
theorem sqrt_223_lt_D47 : Real.sqrt 223 < 1 / (2 * Real.sin (Real.pi / 94)) := by
  have hpos : 0 < Real.pi / 94 := by positivity
  have hsin_pos : 0 < Real.sin (Real.pi / 94) :=
    Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin (Real.pi / 94) < Real.pi / 94 := Real.sin_lt hpos
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have h1 : Real.sqrt 223 < 47 / 3.1416 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h2 : (47 : ℝ) / 3.1416 < 47 / Real.pi :=
    div_lt_div_of_pos_left (by norm_num) Real.pi_pos hpi
  have h3 : 47 / Real.pi ≤ 1 / (2 * Real.sin (Real.pi / 94)) := by
    rw [div_le_div_iff₀ Real.pi_pos (by positivity)]
    nlinarith
  linarith

/-- The diameter of the certificate is less than `D_47 = 1 / (2 sin (π/94))`. -/
theorem certK47_diam_lt :
    Metric.diam (certK47 : Set ℝ²) < 1 / (2 * Real.sin (Real.pi / 94)) :=
  lt_of_le_of_lt certK47_diam_le sqrt_223_lt_D47

/-- **The k = 47 certificate.** There is a set of 210 points with minimum distance exactly 1 and
diameter less than `D_47 = 1 / (2 sin (π/94))`. -/
theorem exists_certK47 :
    ∃ A : Finset ℝ², A.card = 210 ∧ Erdos99.HasMinDist1 A ∧
      Metric.diam (A : Set ℝ²) < 1 / (2 * Real.sin (Real.pi / 94)) :=
  ⟨certK47, certK47_card, certK47_hasMinDist1, certK47_diam_lt⟩

/-- A set of diameter at least `D_47` is not an optimal 210-set. -/
theorem not_isOptimal_of_D47_le_diam (A : Finset ℝ²)
    (h : 1 / (2 * Real.sin (Real.pi / 94)) ≤ Metric.diam (A : Set ℝ²)) :
    ¬ IsOptimal 210 A := by
  intro hA
  have h1 := ((isOptimal_iff 210 A).1 hA).2.2 certK47 certK47_card certK47_hasMinDist1
  linarith [certK47_diam_lt]

/-- The same in the words of `Erdos99.erdos_99`: a 210-point set of minimum distance exactly 1 and
diameter at least `D_47` does not minimize the diameter among such sets. -/
theorem not_isMinOn_of_D47_le_diam (A : Finset ℝ²) (hcard : A.card = 210)
    (hmin : Erdos99.HasMinDist1 A)
    (h : 1 / (2 * Real.sin (Real.pi / 94)) ≤ Metric.diam (A : Set ℝ²)) :
    ¬ IsMinOn (fun B : Finset ℝ² => Metric.diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = 210 ∧ Erdos99.HasMinDist1 B} A :=
  fun hA => not_isOptimal_of_D47_le_diam A h ⟨hcard, hmin, hA⟩

/- ### Every size up to 210 -/

/-- For every `n` from 2 to 210 there is an `n`-point set with minimum distance exactly 1 and
diameter less than `D_47`: a subset of the certificate that keeps one unit pair. -/
theorem exists_certK47_of_le_210 (n : ℕ) (h2 : 2 ≤ n) (h210 : n ≤ 210) :
    ∃ A : Finset ℝ², A.card = n ∧ Erdos99.HasMinDist1 A ∧
      Metric.diam (A : Set ℝ²) < 1 / (2 * Real.sin (Real.pi / 94)) := by
  have h00 : ((0, 0) : ℤ × ℤ) ∈ certK47Coords := by decide
  have h01 : ((0, 1) : ℤ × ℤ) ∈ certK47Coords := by decide
  have hm0 : latPt (0, 0) ∈ certK47 := (mem_certK47 _).2 ⟨(0, 0), h00, rfl⟩
  have hm1 : latPt (0, 1) ∈ certK47 := (mem_certK47 _).2 ⟨(0, 1), h01, rfl⟩
  have hne : latPt (0, 0) ≠ latPt (0, 1) := by
    intro h
    have h1 : ((0, 0) : ℤ × ℤ) = (0, 1) := latPt_injective h
    exact absurd h1 (by decide)
  have hsub : ({latPt (0, 0), latPt (0, 1)} : Finset ℝ²) ⊆ certK47 := by
    intro x hx
    rcases Finset.mem_insert.1 hx with h | h
    · rw [h]
      exact hm0
    · rw [Finset.mem_singleton.1 h]
      exact hm1
  have hcard2 : ({latPt (0, 0), latPt (0, 1)} : Finset ℝ²).card = 2 :=
    Finset.card_pair_eq_two_iff.2 hne
  have hlo : ({latPt (0, 0), latPt (0, 1)} : Finset ℝ²).card ≤ n := by
    rw [hcard2]
    exact h2
  have hhi : n ≤ certK47.card := by
    rw [certK47_card]
    exact h210
  obtain ⟨A, hsA, hAs, hA⟩ := Finset.exists_subsuperset_card_eq hsub hlo hhi
  refine ⟨A, hA, ⟨?_, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    exact certK47_hasMinDist1.1 x (hAs hx) y (hAs hy) hxy
  · refine ⟨latPt (0, 0), hsA (Finset.mem_insert_self _ _),
      latPt (0, 1), hsA (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), ?_⟩
    have h : latNorm (0, 0) (0, 1) = 1 := by decide
    rw [dist_latPt, h, Int.cast_one, Real.sqrt_one]
  · exact lt_of_le_of_lt
      (Metric.diam_mono (Finset.coe_subset.2 hAs) certK47.finite_toSet.isBounded)
      certK47_diam_lt

/-- For every `n ≤ 210`: a set of diameter at least `D_47` is not an optimal `n`-set. -/
theorem not_isOptimal_of_D47_le_diam_of_le_210 (n : ℕ) (h210 : n ≤ 210) (A : Finset ℝ²)
    (h : 1 / (2 * Real.sin (Real.pi / 94)) ≤ Metric.diam (A : Set ℝ²)) :
    ¬ IsOptimal n A := by
  intro hA
  have h2 : 2 ≤ n := by
    have h0 := two_le_card A hA.2.1
    rw [hA.1] at h0
    exact h0
  obtain ⟨B, hB1, hB2, hB3⟩ := exists_certK47_of_le_210 n h2 h210
  have h1 := ((isOptimal_iff n A).1 hA).2.2 B hB1 hB2
  linarith

end Erdos99Lean
