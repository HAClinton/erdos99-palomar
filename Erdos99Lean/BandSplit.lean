module

public import Erdos99Lean.PlaneStatement
public import Mathlib

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3 push 19: branch A of the band split

Workspace file `data/erdos-99/lean/Erdos99Lean/BandSplit.lean` (stage 3, push 19, 2026-12-06).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

**Nothing here is new mathematics:** transcriptions of reviewed rows of Push BSP's write-up
`data/erdos-99/g3/BANDSPLIT.md` (the band expert board's GAMMA, TOPOLOGY and CALCULUS lemmas as referee sk75 fixed them,
written once by Push BSP and reviewed by referee sk76, log BSR). The identity `4R·area = abc` is classical (the law of
sines); here it is proved in coordinates from the vanishing Gram determinant of three plane vectors. `ex ≥ 0` on `𝒯₁`
is Lemma 1 of the Factory's refereed log E-62 (prose; our RG7 (a)). No Factory theorem and no other file of ours is
used.

## Rows proposed (the registry holds the reviewed verdict)

* `BANDSPLIT:BSP-T` (CONFIRMED): `BandSplit.bspT` (and `BandSplit.bspT_points` in the point form of BANDSPLIT §6 item 1).
* `BANDSPLIT:BSP-CQ` (CONFIRMED): `BandSplit.bspCQ`, for any map `Rψ` (a rotation in the row) and any subgroup `Λ₁`.
* `BANDSPLIT:BSP-BC` (CONFIRMED; Lean hypothesis per referee sk76's fix (b)): `BandSplit.bspBC`, with the payer rule
  obtuse with `ex ≤ 0.008` and `RIGFLOOR:RG7, RG7b` (b) in its ex-form as the hypothesis `hRG7b`.
* `BANDSPLIT:BSP-SA` (CONFIRMED): `BandSplit.bspSA`, with `RIGFLOOR:RG7, RG7b` (b) as the hypothesis `hRG7b`.
* `BANDSPLIT:BSP-A` (CONFIRMED): `BandSplit.bspA`, with (Sat_B) weakened to every triangle of the set in `𝒯₁` (the
  registry note allows it).
* `BANDSPLIT:BSP-AW` (CONFIRMED (fix)): `BandSplit.bspAW`, with sk76's fix: the neighbour hypothesis only across the
  longest side of each obtuse `T_i` with `ex(T_i) < τ₀`.
* `RIGFLOOR:RG7, RG7b` (a)'s consequence `ex ≥ 0` on `𝒯₁` is proved here (`BandSplit.ex_nonneg`), not assumed.

Decimal constants, written as fractions in Lean: `0.008 = 8/1000` and `0.004 = 4/1000` are the rows' own exact
constants; `0.3986 = 3986/10000` in `hRG7b` is RG7 (b)'s `p₀ = 0.3986201…` rounded down, which makes the hypothesis
weaker (the safe way for a hypothesis). No other decimal appears.

## Words

A triangle is an ordered vertex triple `Tri = Fin 3 → ℝ²`; a set of triangles lists each triangle once. `area` is
`|cross (t 1 − t 0) (t 2 − t 0)| / 2`, `ex = area − √3/4`, `longest` the longest side (the diameter of the vertex
set), `InT1` membership of `𝒯₁` (every side at least 1, a point at the same distance `R ≤ 1` from the three vertices),
`Obtuse` some angle above 90° (a negative inner product at a vertex), `Bad τ₀` obtuse or `ex > τ₀`, `Dirty τ₀`
`ex ≥ τ₀`, `kappa τ₀ = τ₀/(√3 + 4τ₀)`, `proj u x = ⟨x, u⟩`, `width u t = h_u(T)`, `shift t v` the translate by `v`,
`TwoPerEdge D`: no two distinct points are vertices of three distinct triangles of `D` (a triangulation), and
`IsWrapChain X P m T n`: `T 0, …, T m` in `X`, consecutive ones sharing a vertex, `T m = T 0 + n•P`, `n ≠ 0`.

## Theorems, in plain words

Coordinates: `BandSplit.coord_sub`, `BandSplit.coord_add`, `BandSplit.dist_sq_coord`, `BandSplit.inner_coord`.
The area (`BSP-T`):
* `BandSplit.alg_circum`: the algebra behind `4R·area = abc`; `BandSplit.circum_identity`: `4R²·cross² = a²b²c²`.
* `BandSplit.cross_cycle`: the cross product is invariant under a cyclic relabelling.
* `BandSplit.side_le_two_abs_cross`: a side is at most `2|cross|` when the other two are at least 1 and `R ≤ 1`.
* `BandSplit.bspT_points`: the longest side is at most `4·area` (BANDSPLIT §6 item 1).
* `BandSplit.longest_le_four_mul_area`: the same for a triangle of `𝒯₁`.
* `BandSplit.heron`: `16·area² = 2(a²b² + b²c² + c²a²) − a⁴ − b⁴ − c⁴`.
* `BandSplit.ex_nonneg`: every triangle of `𝒯₁` has `ex ≥ 0`.
* `BandSplit.kappa_pos`, `BandSplit.kappa_le`, `BandSplit.kappa_mul_le`: `κ > 0`, `κ ≤ τ₀`, and `τ₀ ≤ e`,
  `c − √3 ≤ 4e` give `κc ≤ e`.
* `BandSplit.proj_sub_le`, `BandSplit.lo_le`, `BandSplit.le_hi`, `BandSplit.width_le_longest`: `h_u(T) ≤` the longest
  side for a unit `u`; `BandSplit.longest_le_two`: the longest side of a `𝒯₁` triangle is at most 2.
* `BandSplit.bspT`: **`BSP-T`**: `ex ≥ (c − √3)/4`, and `ex ≥ τ₀ > 0` gives `ex ≥ κ(τ₀)c ≥ κ(τ₀)h_u` for every unit `u`.
`BSP-CQ`: `BandSplit.bspCQ`: `M − τ = μ − λ_γ ∈ Λ₁` and `infDist τ Λ₁ ≤ ‖M‖`.
The payer count:
* `BandSplit.payer_sum`: charges with at most one self-payer and three neighbour payers per payer, each charge at
  most `M`, `4M ≤ P0`, sum to at most the payers' excess.
* `BandSplit.InT1.vert_ne`: a `𝒯₁` triangle has distinct vertices.
* `BandSplit.card_across_le_three`: in a triangulation, at most three triangles other than `U` share a side with `U`.
* `BandSplit.card_le_three_of_injOn`: the same count for an injectively indexed family.
* `BandSplit.payer_sum_geom`: `payer_sum` for triangles of a triangulation and a neighbour map.
* `BandSplit.bspBC`: **`BSP-BC`** with sk76's fix (b): `E(𝒞⁺) ≥ 0.004·Σ diam(T)`.
Chains and translates:
* `BandSplit.shift_shift`, `BandSplit.shift_zero`, `BandSplit.ex_shift`, `BandSplit.proj_add`, `BandSplit.lo_shift`,
  `BandSplit.hi_shift`, `BandSplit.width_shift`, `BandSplit.InT1_shift`, `BandSplit.hasVertex_shift`,
  `BandSplit.sharesEdge_shift`: translation invariance.
* `BandSplit.lo_le_hi_of_shares`, `BandSplit.chain_up`, `BandSplit.chain_down`: a chain's projections overlap, so the
  sum of the widths is at least the spread (topology-free, sk76's suggestion).
* `BandSplit.proj_concaveOn`, `BandSplit.proj_convexOn`, `BandSplit.lo_le_of_mem_convexHull`,
  `BandSplit.le_hi_of_mem_convexHull`: a point of the triangle projects between `lo` and `hi`.
* `BandSplit.norm_unit`, `BandSplit.wrap_width`: a wrapping chain has `Σ_{l<m} h_u(T_l) ≥ ℓ`, `u = P/ℓ`.
* `BandSplit.exists_minimal_wrap`: a shortest wrapping chain has `T_0, …, T_{m−1}` distinct mod `P`.
* `BandSplit.bspA`: **`BSP-A`**: a wrapping chain of dirty triangles gives `E(B) ≥ κ(τ₀)ℓ` (any finite set `R` of the
  triangles meeting every class mod `P`; a set of representatives gives `E(B)`).
* `BandSplit.bspAW`: **`BSP-AW`** with sk76's fix: `E({T_i} ∪ 𝒫′) ≥ κ(τ₀)(s₂ − s₁)`.
* `BandSplit.bspSA`: **`BSP-SA`**: a wrapping chain of bad triangles gives `E(B⁺) ≥ κ(τ₀)ℓ`.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean.BandSplit

noncomputable section

/-- A triangle, by its three vertices. -/
abbrev Tri := Fin 3 → ℝ²

theorem coord_sub (x y : ℝ²) (i : Fin 2) : (x - y) i = x i - y i := rfl

theorem coord_add (x y : ℝ²) (i : Fin 2) : (x + y) i = x i + y i := rfl

theorem dist_sq_coord (x y : ℝ²) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

theorem inner_coord (x y : ℝ²) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

/-- The cross product of two plane vectors. -/
def cross (v w : ℝ²) : ℝ := v 0 * w 1 - v 1 * w 0

/-- The area of a triangle. -/
def area (t : Tri) : ℝ := |cross (t 1 - t 0) (t 2 - t 0)| / 2

/-- The excess `ex(T) = area(T) − √3/4`. -/
def ex (t : Tri) : ℝ := area t - Real.sqrt 3 / 4

/-- The longest side (the diameter of the vertex set). -/
def longest (t : Tri) : ℝ := max (max (dist (t 0) (t 1)) (dist (t 1) (t 2))) (dist (t 2) (t 0))

/-- `T ∈ 𝒯₁`: every side at least 1 and circumradius at most 1. -/
def InT1 (t : Tri) : Prop :=
  (∀ i j : Fin 3, i ≠ j → 1 ≤ dist (t i) (t j)) ∧ ∃ O : ℝ², ∃ R : ℝ, R ≤ 1 ∧ ∀ i, dist O (t i) = R

/-- Some angle of the triangle exceeds 90 degrees. -/
def Obtuse (t : Tri) : Prop :=
  inner ℝ (t 1 - t 0) (t 2 - t 0) < 0 ∨ inner ℝ (t 2 - t 1) (t 0 - t 1) < 0 ∨
    inner ℝ (t 0 - t 2) (t 1 - t 2) < 0

/-- `bad(τ₀)`: obtuse, or excess above `τ₀`. -/
def Bad (τ₀ : ℝ) (t : Tri) : Prop := Obtuse t ∨ τ₀ < ex t

/-- `dirty(τ₀)`: excess at least `τ₀`. -/
def Dirty (τ₀ : ℝ) (t : Tri) : Prop := τ₀ ≤ ex t

/-- `κ(τ₀) = τ₀/(√3 + 4τ₀)`. -/
def kappa (τ₀ : ℝ) : ℝ := τ₀ / (Real.sqrt 3 + 4 * τ₀)

/-- The projection `⟨x, u⟩`. -/
def proj (u x : ℝ²) : ℝ := inner ℝ x u

/-- The least projection of a vertex. -/
def lo (u : ℝ²) (t : Tri) : ℝ := min (min (proj u (t 0)) (proj u (t 1))) (proj u (t 2))

/-- The largest projection of a vertex. -/
def hi (u : ℝ²) (t : Tri) : ℝ := max (max (proj u (t 0)) (proj u (t 1))) (proj u (t 2))

/-- The width `h_u(T)`. -/
def width (u : ℝ²) (t : Tri) : ℝ := hi u t - lo u t

/-- `x` is a vertex of `t`. -/
def HasVertex (t : Tri) (x : ℝ²) : Prop := ∃ i, t i = x

/-- Two triangles share a vertex. -/
def SharesVertex (s t : Tri) : Prop := ∃ i j, s i = t j

/-- Two triangles share a side (two distinct common vertices). -/
def SharesEdge (s t : Tri) : Prop :=
  ∃ x y : ℝ², x ≠ y ∧ HasVertex s x ∧ HasVertex s y ∧ HasVertex t x ∧ HasVertex t y

/-- No side lies in three distinct triangles of `D` (a triangulation). -/
def TwoPerEdge (D : Set Tri) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a ≠ b → b ≠ c → a ≠ c → ∀ x y : ℝ², x ≠ y →
    ¬ (HasVertex a x ∧ HasVertex a y ∧ HasVertex b x ∧ HasVertex b y ∧ HasVertex c x ∧ HasVertex c y)

/-- The translate of a triangle by `v`. -/
def shift (t : Tri) (v : ℝ²) : Tri := fun k => t k + v

/-- A wrapping chain: `T 0, …, T m` in `X`, consecutive ones sharing a vertex, `T m = T 0 + n•P`, `n ≠ 0`. -/
def IsWrapChain (X : Set Tri) (P : ℝ²) (m : ℕ) (T : ℕ → Tri) (n : ℤ) : Prop :=
  n ≠ 0 ∧ (∀ l ≤ m, T l ∈ X) ∧ (∀ l < m, SharesVertex (T l) (T (l + 1))) ∧
    T m = shift (T 0) ((n : ℝ) • P)

/- ## BSP-T -/

theorem alg_circum (r1 r2 r3 p q s c : ℝ)
    (hc : c ^ 2 = r1 * r2 + r2 * r3 + r3 * r1 - p ^ 2 - q ^ 2 - s ^ 2 + 2 * (p * q + q * s + s * p) -
      2 * (s * r2 + p * r3 + q * r1))
    (hG : r1 * r2 * r3 + 2 * p * q * s - r1 * q ^ 2 - r2 * s ^ 2 - r3 * p ^ 2 = 0)
    (h2 : r2 = r1) (h3 : r3 = r1) :
    4 * r1 * c ^ 2 = (r1 + r2 - 2 * p) * (r2 + r3 - 2 * q) * (r3 + r1 - 2 * s) := by
  rw [h2, h3] at hc hG ⊢
  linear_combination (4 * r1) * hc + 4 * hG

theorem circum_identity (a b c O : ℝ²) (hb : dist O b = dist O a) (hc : dist O c = dist O a) :
    4 * dist O a ^ 2 * cross (b - a) (c - a) ^ 2 = dist a b ^ 2 * dist b c ^ 2 * dist c a ^ 2 := by
  have hb2 : dist O b ^ 2 = dist O a ^ 2 := by rw [hb]
  have hc2 : dist O c ^ 2 = dist O a ^ 2 := by rw [hc]
  simp only [dist_sq_coord] at hb2 hc2 ⊢
  simp only [cross, coord_sub]
  have key := alg_circum ((a 0 - O 0) ^ 2 + (a 1 - O 1) ^ 2) ((b 0 - O 0) ^ 2 + (b 1 - O 1) ^ 2)
    ((c 0 - O 0) ^ 2 + (c 1 - O 1) ^ 2)
    ((a 0 - O 0) * (b 0 - O 0) + (a 1 - O 1) * (b 1 - O 1))
    ((b 0 - O 0) * (c 0 - O 0) + (b 1 - O 1) * (c 1 - O 1))
    ((c 0 - O 0) * (a 0 - O 0) + (c 1 - O 1) * (a 1 - O 1))
    ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) (by ring) (by ring)
    (by linear_combination hb2) (by linear_combination hc2)
  linear_combination key

theorem cross_cycle (a b c : ℝ²) : cross (c - b) (a - b) = cross (b - a) (c - a) := by
  simp only [cross, coord_sub]
  ring

theorem side_le_two_abs_cross (a b c O : ℝ²) (R : ℝ) (hR : R ≤ 1) (ha : dist O a = R)
    (hb : dist O b = R) (hc : dist O c = R) (hbc : 1 ≤ dist b c) (hca : 1 ≤ dist c a) :
    dist a b ≤ 2 * |cross (b - a) (c - a)| := by
  have key := circum_identity a b c O (hb.trans ha.symm) (hc.trans ha.symm)
  rw [ha] at key
  have hR0 : 0 ≤ R := ha ▸ dist_nonneg
  have hR2 : R ^ 2 ≤ 1 := by nlinarith
  have hb1 : 1 ≤ dist b c ^ 2 := by nlinarith
  have hc1 : 1 ≤ dist c a ^ 2 := by nlinarith
  have h1 : 1 ≤ dist b c ^ 2 * dist c a ^ 2 := by nlinarith
  have hx := sq_nonneg (cross (b - a) (c - a))
  have h2 : dist a b ^ 2 ≤ (2 * |cross (b - a) (c - a)|) ^ 2 := by
    rw [mul_pow, sq_abs]
    nlinarith [mul_nonneg (sq_nonneg (dist a b)) (sub_nonneg.2 h1), mul_nonneg hx (sub_nonneg.2 hR2)]
  have hd := dist_nonneg (x := a) (y := b)
  have hab := abs_nonneg (cross (b - a) (c - a))
  nlinarith

theorem bspT_points (a b c O : ℝ²) (R : ℝ) (hR : R ≤ 1) (ha : dist O a = R) (hb : dist O b = R)
    (hc : dist O c = R) (hab : 1 ≤ dist a b) (hbc : 1 ≤ dist b c) (hca : 1 ≤ dist c a) :
    max (max (dist a b) (dist b c)) (dist c a) / 4 ≤ |cross (b - a) (c - a)| / 2 := by
  have h01 := side_le_two_abs_cross a b c O R hR ha hb hc hbc hca
  have h12 := side_le_two_abs_cross b c a O R hR hb hc ha hca hab
  have h20 := side_le_two_abs_cross c a b O R hR hc ha hb hab hbc
  rw [cross_cycle] at h12
  rw [cross_cycle, cross_cycle] at h20
  have := max_le (max_le h01 h12) h20
  linarith

theorem longest_le_four_mul_area (t : Tri) (ht : InT1 t) : longest t ≤ 4 * area t := by
  obtain ⟨hs, O, R, hR, hO⟩ := ht
  have := bspT_points (t 0) (t 1) (t 2) O R hR (hO 0) (hO 1) (hO 2) (hs 0 1 (by decide))
    (hs 1 2 (by decide)) (hs 2 0 (by decide))
  unfold longest area
  linarith

theorem heron (a b c : ℝ²) : 4 * cross (b - a) (c - a) ^ 2 =
    2 * (dist a b ^ 2 * dist b c ^ 2 + dist b c ^ 2 * dist c a ^ 2 + dist c a ^ 2 * dist a b ^ 2) -
      (dist a b ^ 2) ^ 2 - (dist b c ^ 2) ^ 2 - (dist c a ^ 2) ^ 2 := by
  simp only [dist_sq_coord, cross, coord_sub]
  ring

theorem ex_nonneg (t : Tri) (ht : InT1 t) : 0 ≤ ex t := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hL := longest_le_four_mul_area t ht
  unfold ex
  by_cases hbig : Real.sqrt 3 ≤ longest t
  · linarith
  · push_neg at hbig
    obtain ⟨hs, -⟩ := ht
    unfold longest at hbig
    have d01 := hs 0 1 (by decide)
    have d12 := hs 1 2 (by decide)
    have d20 := hs 2 0 (by decide)
    have l01 : dist (t 0) (t 1) < Real.sqrt 3 :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hbig
    have l12 : dist (t 1) (t 2) < Real.sqrt 3 :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hbig
    have l20 : dist (t 2) (t 0) < Real.sqrt 3 := lt_of_le_of_lt (le_max_right _ _) hbig
    have e01 := dist_nonneg (x := t 0) (y := t 1)
    have e12 := dist_nonneg (x := t 1) (y := t 2)
    have e20 := dist_nonneg (x := t 2) (y := t 0)
    have hA1 : 1 ≤ dist (t 0) (t 1) ^ 2 := by nlinarith
    have hB1 : 1 ≤ dist (t 1) (t 2) ^ 2 := by nlinarith
    have hC1 : 1 ≤ dist (t 2) (t 0) ^ 2 := by nlinarith
    have hA3 : dist (t 0) (t 1) ^ 2 ≤ 3 := by nlinarith
    have hB3 : dist (t 1) (t 2) ^ 2 ≤ 3 := by nlinarith
    have hC3 : dist (t 2) (t 0) ^ 2 ≤ 3 := by nlinarith
    have hH := heron (t 0) (t 1) (t 2)
    have hf : 3 ≤ 4 * cross (t 1 - t 0) (t 2 - t 0) ^ 2 := by
      rw [hH]
      nlinarith [mul_nonneg (sub_nonneg.2 hC1) (sub_nonneg.2 hC3),
        mul_nonneg (sub_nonneg.2 hA1)
          (show (0 : ℝ) ≤ 2 * dist (t 2) (t 0) ^ 2 - dist (t 0) (t 1) ^ 2 + 1 by linarith),
        mul_nonneg (sub_nonneg.2 hB1)
          (show (0 : ℝ) ≤ 2 * dist (t 2) (t 0) ^ 2 - dist (t 1) (t 2) ^ 2 + 1 by linarith),
        mul_nonneg (sub_nonneg.2 hA1) (sub_nonneg.2 hB1)]
    have hsq := sq_abs (cross (t 1 - t 0) (t 2 - t 0))
    have habs0 := abs_nonneg (cross (t 1 - t 0) (t 2 - t 0))
    have habs : Real.sqrt 3 / 2 ≤ |cross (t 1 - t 0) (t 2 - t 0)| := by nlinarith
    unfold area
    linarith

theorem kappa_pos (τ₀ : ℝ) (hτ : 0 < τ₀) : 0 < kappa τ₀ :=
  div_pos hτ (by linarith [Real.sqrt_nonneg 3])

theorem kappa_le (τ₀ : ℝ) (hτ : 0 < τ₀) : kappa τ₀ ≤ τ₀ := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have h1 : 1 ≤ Real.sqrt 3 + 4 * τ₀ := by nlinarith
  exact div_le_self hτ.le h1

theorem kappa_mul_le (τ₀ c e : ℝ) (hτ : 0 < τ₀) (he1 : τ₀ ≤ e) (he2 : c - Real.sqrt 3 ≤ 4 * e) :
    kappa τ₀ * c ≤ e := by
  have hs := Real.sqrt_nonneg 3
  have hD : 0 < Real.sqrt 3 + 4 * τ₀ := by linarith
  unfold kappa
  rw [div_mul_eq_mul_div, div_le_iff₀ hD]
  by_cases hc : c ≤ Real.sqrt 3 + 4 * τ₀
  · nlinarith [mul_le_mul_of_nonneg_left hc hτ.le]
  · push_neg at hc
    nlinarith [mul_nonneg hs (sub_nonneg.2 hc.le)]

theorem proj_sub_le (u x y : ℝ²) (hu : ‖u‖ = 1) : proj u x - proj u y ≤ dist x y := by
  have h := abs_real_inner_le_norm (x - y) u
  rw [hu, mul_one, ← dist_eq_norm, inner_sub_left] at h
  exact (le_abs_self _).trans h

theorem lo_le (u : ℝ²) (t : Tri) (j : Fin 3) : lo u t ≤ proj u (t j) := by
  unfold lo
  fin_cases j
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact min_le_right _ _

theorem le_hi (u : ℝ²) (t : Tri) (j : Fin 3) : proj u (t j) ≤ hi u t := by
  unfold hi
  fin_cases j
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact le_max_right _ _

theorem width_le_longest (u : ℝ²) (hu : ‖u‖ = 1) (t : Tri) : width u t ≤ longest t := by
  have d01 : dist (t 0) (t 1) ≤ longest t := (le_max_left _ _).trans (le_max_left _ _)
  have d12 : dist (t 1) (t 2) ≤ longest t := (le_max_right _ _).trans (le_max_left _ _)
  have d20 : dist (t 2) (t 0) ≤ longest t := le_max_right _ _
  have hL0 : 0 ≤ longest t := dist_nonneg.trans d01
  have hd : ∀ i j : Fin 3, dist (t i) (t j) ≤ longest t := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact d01 | exact d12 | exact d20
      | (rw [dist_comm]; exact d01) | (rw [dist_comm]; exact d12) | (rw [dist_comm]; exact d20)
      | (rw [dist_self]; exact hL0)
  have key : ∀ i j : Fin 3, proj u (t i) - longest t ≤ proj u (t j) := fun i j => by
    have h1 := proj_sub_le u (t i) (t j) hu
    have h2 := hd i j
    linarith
  have hlo : ∀ i : Fin 3, proj u (t i) - longest t ≤ lo u t := fun i => by
    unfold lo
    exact le_min (le_min (key i 0) (key i 1)) (key i 2)
  have hhi : hi u t ≤ longest t + lo u t := by
    unfold hi
    have a0 := hlo 0
    have a1 := hlo 1
    have a2 := hlo 2
    exact max_le (max_le (by linarith) (by linarith)) (by linarith)
  unfold width
  linarith

theorem longest_le_two (t : Tri) (ht : InT1 t) : longest t ≤ 2 := by
  obtain ⟨-, O, R, hR, hO⟩ := ht
  have hd : ∀ i j, dist (t i) (t j) ≤ 2 := fun i j => by
    have h := dist_triangle (t i) O (t j)
    rw [dist_comm (t i) O, hO i, hO j] at h
    linarith
  exact max_le (max_le (hd 0 1) (hd 1 2)) (hd 2 0)

/-- **`BSP-T`.** -/
theorem bspT (t : Tri) (ht : InT1 t) :
    (longest t - Real.sqrt 3) / 4 ≤ ex t ∧
      ∀ τ₀ : ℝ, 0 < τ₀ → τ₀ ≤ ex t →
        kappa τ₀ * longest t ≤ ex t ∧ ∀ u : ℝ², ‖u‖ = 1 → kappa τ₀ * width u t ≤ ex t := by
  have hL := longest_le_four_mul_area t ht
  have h1 : (longest t - Real.sqrt 3) / 4 ≤ ex t := by
    unfold ex
    linarith
  refine ⟨h1, fun τ₀ hτ he => ?_⟩
  have hk := kappa_mul_le τ₀ (longest t) (ex t) hτ he (by linarith)
  refine ⟨hk, fun u hu => le_trans ?_ hk⟩
  exact mul_le_mul_of_nonneg_left (width_le_longest u hu t) (kappa_pos τ₀ hτ).le

/- ## BSP-CQ -/

/-- **`BSP-CQ`.** -/
theorem bspCQ (L1 : AddSubgroup ℝ²) (Rψ : ℝ² → ℝ²) (tr μ lam : ℝ²) (hμ : μ ∈ L1) (hlam : lam ∈ L1) :
    (Rψ μ + tr - lam) - ((Rψ μ - μ) + tr) = μ - lam ∧ μ - lam ∈ L1 ∧
      Metric.infDist ((Rψ μ - μ) + tr) (L1 : Set ℝ²) ≤ ‖Rψ μ + tr - lam‖ := by
  refine ⟨by abel, L1.sub_mem hμ hlam, ?_⟩
  have hmem : lam - μ ∈ (L1 : Set ℝ²) := L1.sub_mem hlam hμ
  refine (Metric.infDist_le_dist_of_mem hmem).trans (le_of_eq ?_)
  rw [dist_eq_norm]
  congr 1
  abel

/- ## The payer count -/

theorem payer_sum {ι β : Type*} [DecidableEq β] (s : Finset ι) (payer : ι → β) (cond : ι → Prop)
    [DecidablePred cond] (w : ι → ℝ)
    (e : β → ℝ) (M P0 : ℝ)
    (hself1 : ∀ U, (s.filter (fun i => ¬ cond i ∧ payer i = U)).card ≤ 1)
    (hnb3 : ∀ U, (s.filter (fun i => cond i ∧ payer i = U)).card ≤ 3)
    (hw : ∀ i ∈ s, w i ≤ M) (hM : 4 * M ≤ P0) (hM0 : 0 ≤ M)
    (hself : ∀ i ∈ s, ¬ cond i → w i ≤ e (payer i))
    (hnb : ∀ i ∈ s, cond i → P0 ≤ e (payer i)) :
    ∑ i ∈ s, w i ≤ ∑ U ∈ s.image payer, e U := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem payer hi) w]
  apply Finset.sum_le_sum
  intro U hU
  by_cases hc : ∃ i ∈ s, cond i ∧ payer i = U
  · obtain ⟨i, hi, hci, hpi⟩ := hc
    have hsplit : s.filter (fun j => payer j = U) ⊆
        s.filter (fun j => ¬ cond j ∧ payer j = U) ∪ s.filter (fun j => cond j ∧ payer j = U) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_union] at hj ⊢
      by_cases h : cond j
      · exact Or.inr ⟨hj.1, h, hj.2⟩
      · exact Or.inl ⟨hj.1, h, hj.2⟩
    have hcard : (s.filter (fun j => payer j = U)).card ≤ 4 :=
      calc (s.filter (fun j => payer j = U)).card
          ≤ (s.filter (fun j => ¬ cond j ∧ payer j = U) ∪ s.filter (fun j => cond j ∧ payer j = U)).card :=
            Finset.card_le_card hsplit
        _ ≤ (s.filter (fun j => ¬ cond j ∧ payer j = U)).card +
              (s.filter (fun j => cond j ∧ payer j = U)).card := Finset.card_union_le _ _
        _ ≤ 1 + 3 := Nat.add_le_add (hself1 U) (hnb3 U)
    have hP0 : P0 ≤ e U := by
      rw [← hpi]
      exact hnb i hi hci
    have hsum := Finset.sum_le_card_nsmul (s.filter (fun j => payer j = U)) w M
      (fun j hj => hw j (Finset.mem_filter.1 hj).1)
    rw [nsmul_eq_mul] at hsum
    have hc4 : ((s.filter (fun j => payer j = U)).card : ℝ) ≤ 4 := by exact_mod_cast hcard
    nlinarith
  · push_neg at hc
    have hsub : s.filter (fun j => payer j = U) = s.filter (fun j => ¬ cond j ∧ payer j = U) := by
      ext j
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hj, hp⟩
        exact ⟨hj, fun hcj => hc j hj hcj hp, hp⟩
      · rintro ⟨hj, -, hp⟩
        exact ⟨hj, hp⟩
    rw [hsub]
    obtain ⟨i, hi, hpi⟩ := Finset.mem_image.1 hU
    have hmem : i ∈ s.filter (fun j => ¬ cond j ∧ payer j = U) :=
      Finset.mem_filter.2 ⟨hi, fun hci => hc i hi hci hpi, hpi⟩
    have hone : s.filter (fun j => ¬ cond j ∧ payer j = U) = {i} :=
      Finset.eq_singleton_iff_unique_mem.2
        ⟨hmem, fun j hj => Finset.card_le_one.1 (hself1 U) j hj i hmem⟩
    rw [hone, Finset.sum_singleton, ← hpi]
    exact hself i hi (fun hci => hc i hi hci hpi)

theorem InT1.vert_ne {t : Tri} (ht : InT1 t) (i j : Fin 3) (hij : i ≠ j) : t i ≠ t j := by
  intro h
  have := ht.1 i j hij
  rw [h, dist_self] at this
  linarith

theorem card_across_le_three (D : Set Tri) (hD : TwoPerEdge D) (U : Tri) (hU : U ∈ D)
    (hUinj : ∀ i j : Fin 3, i ≠ j → U i ≠ U j) (S : Finset Tri)
    (hS : ∀ T ∈ S, T ∈ D ∧ T ≠ U ∧ SharesEdge T U) : S.card ≤ 3 := by
  have hone : ∀ a b : Fin 3, a ≠ b →
      (S.filter (fun T => HasVertex T (U a) ∧ HasVertex T (U b))).card ≤ 1 := by
    intro a b hab
    rw [Finset.card_le_one]
    intro T₁ h₁ T₂ h₂
    rw [Finset.mem_filter] at h₁ h₂
    by_contra hne
    obtain ⟨hD1, hne1, -⟩ := hS T₁ h₁.1
    obtain ⟨hD2, hne2, -⟩ := hS T₂ h₂.1
    exact hD T₁ hD1 T₂ hD2 U hU hne hne2 hne1 (U a) (U b) (hUinj a b hab)
      ⟨h₁.2.1, h₁.2.2, h₂.2.1, h₂.2.2, ⟨a, rfl⟩, ⟨b, rfl⟩⟩
  have hcover : S ⊆ S.filter (fun T => HasVertex T (U 0) ∧ HasVertex T (U 1)) ∪
      S.filter (fun T => HasVertex T (U 1) ∧ HasVertex T (U 2)) ∪
      S.filter (fun T => HasVertex T (U 0) ∧ HasVertex T (U 2)) := by
    intro T hT
    obtain ⟨-, -, x, y, hxy, hTx, hTy, ⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hS T hT
    have hab : a ≠ b := fun h => hxy (congrArg U h)
    have key : ∀ a b : Fin 3, a ≠ b → HasVertex T (U a) → HasVertex T (U b) →
        (HasVertex T (U 0) ∧ HasVertex T (U 1)) ∨ (HasVertex T (U 1) ∧ HasVertex T (U 2)) ∨
        (HasVertex T (U 0) ∧ HasVertex T (U 2)) := by
      intro a b hab ha hb
      fin_cases a <;> fin_cases b
      all_goals first
        | exact absurd rfl hab
        | exact Or.inl ⟨ha, hb⟩ | exact Or.inl ⟨hb, ha⟩
        | exact Or.inr (Or.inl ⟨ha, hb⟩) | exact Or.inr (Or.inl ⟨hb, ha⟩)
        | exact Or.inr (Or.inr ⟨ha, hb⟩) | exact Or.inr (Or.inr ⟨hb, ha⟩)
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases key a b hab hTx hTy with h | h | h
    · exact Or.inl (Or.inl ⟨hT, h⟩)
    · exact Or.inl (Or.inr ⟨hT, h⟩)
    · exact Or.inr ⟨hT, h⟩
  calc S.card
      ≤ (S.filter (fun T => HasVertex T (U 0) ∧ HasVertex T (U 1)) ∪
          S.filter (fun T => HasVertex T (U 1) ∧ HasVertex T (U 2)) ∪
          S.filter (fun T => HasVertex T (U 0) ∧ HasVertex T (U 2))).card := Finset.card_le_card hcover
    _ ≤ (S.filter (fun T => HasVertex T (U 0) ∧ HasVertex T (U 1)) ∪
          S.filter (fun T => HasVertex T (U 1) ∧ HasVertex T (U 2))).card +
        (S.filter (fun T => HasVertex T (U 0) ∧ HasVertex T (U 2))).card := Finset.card_union_le _ _
    _ ≤ ((S.filter (fun T => HasVertex T (U 0) ∧ HasVertex T (U 1))).card +
          (S.filter (fun T => HasVertex T (U 1) ∧ HasVertex T (U 2))).card) +
        (S.filter (fun T => HasVertex T (U 0) ∧ HasVertex T (U 2))).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ (1 + 1) + 1 := Nat.add_le_add (Nat.add_le_add (hone 0 1 (by decide)) (hone 1 2 (by decide)))
          (hone 0 2 (by decide))
    _ = 3 := rfl

theorem card_le_three_of_injOn {ι : Type*} (D : Set Tri) (hD : TwoPerEdge D) (U : Tri) (hU : U ∈ D)
    (hUinj : ∀ i j : Fin 3, i ≠ j → U i ≠ U j) (F : Finset ι) (g : ι → Tri) (hg : Set.InjOn g F)
    (hS : ∀ l ∈ F, g l ∈ D ∧ g l ≠ U ∧ SharesEdge (g l) U) : F.card ≤ 3 := by
  rw [← Finset.card_image_of_injOn hg]
  refine card_across_le_three D hD U hU hUinj _ ?_
  intro V hV
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hV
  exact hS l hl

theorem payer_sum_geom {ι : Type*} (D : Set Tri) (hD : TwoPerEdge D) (nb : Tri → Tri) (s : Finset ι)
    (T : ι → Tri) (hinj : Set.InjOn T s) (cond : ι → Prop) (w : ι → ℝ) (M P0 : ℝ)
    (hw : ∀ i ∈ s, w i ≤ M) (hM : 4 * M ≤ P0) (hM0 : 0 ≤ M) (hT : ∀ i ∈ s, T i ∈ D)
    (hself : ∀ i ∈ s, ¬ cond i → w i ≤ ex (T i))
    (hnb : ∀ i ∈ s, cond i → nb (T i) ∈ D ∧ nb (T i) ≠ T i ∧ SharesEdge (T i) (nb (T i)) ∧
      InT1 (nb (T i)) ∧ P0 ≤ ex (nb (T i))) :
    ∑ i ∈ s, w i ≤ ∑ U ∈ s.image (fun i => if cond i then nb (T i) else T i), ex U := by
  refine payer_sum s (fun i => if cond i then nb (T i) else T i) cond w ex M P0 ?_ ?_ hw hM hM0 ?_ ?_
  · intro U
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [Finset.mem_filter] at hi hj
    rw [if_neg hi.2.1] at hi
    rw [if_neg hj.2.1] at hj
    exact hinj (Finset.mem_coe.2 hi.1) (Finset.mem_coe.2 hj.1) (hi.2.2.trans hj.2.2.symm)
  · intro U
    by_cases hne : ∃ i ∈ s, cond i ∧ nb (T i) = U
    · obtain ⟨i₀, hi₀, hc₀, hU₀⟩ := hne
      obtain ⟨hU, -, -, hU1, -⟩ := hnb i₀ hi₀ hc₀
      rw [hU₀] at hU hU1
      refine card_le_three_of_injOn D hD U hU (fun i j hij => hU1.vert_ne i j hij) _ T ?_ ?_
      · intro a ha b hb hab
        exact hinj (Finset.mem_coe.2 (Finset.mem_filter.1 ha).1) (Finset.mem_coe.2 (Finset.mem_filter.1 hb).1) hab
      · intro i hi
        have hi' := Finset.mem_filter.1 hi
        rw [if_pos hi'.2.1] at hi'
        obtain ⟨-, hne', hedge, -, -⟩ := hnb i hi'.1 hi'.2.1
        refine ⟨hT i hi'.1, fun h => hne' (hi'.2.2.trans h.symm), ?_⟩
        rw [← hi'.2.2]
        exact hedge
    · push_neg at hne
      refine le_trans (Finset.card_le_card (show _ ⊆ (∅ : Finset _) from ?_)) (by simp)
      intro i hi
      have hi' := Finset.mem_filter.1 hi
      rw [if_pos hi'.2.1] at hi'
      exact absurd hi'.2.2 (hne i hi'.1 hi'.2.1)
  · intro i hi hci
    rw [if_neg hci]
    exact hself i hi hci
  · intro i hi hci
    rw [if_pos hci]
    exact (hnb i hi hci).2.2.2.2

/-- **`BSP-BC`** with referee sk76's fix (b): the payer of `T` is the triangle across its longest side when `T` is
obtuse with `ex(T) ≤ (8 / 1000)`, else `T`; RG7 (b) in its ex-form is the hypothesis `hRG7b`. -/
theorem bspBC (D : Set Tri) (hD : TwoPerEdge D) (nb : Tri → Tri) (C : Finset Tri)
    (hC : ∀ T ∈ C, T ∈ D ∧ InT1 T ∧ Bad (8 / 1000) T)
    (hpay : ∀ T ∈ C, Obtuse T → ex T ≤ (8 / 1000) →
      nb T ∈ D ∧ nb T ≠ T ∧ SharesEdge T (nb T) ∧ InT1 (nb T))
    (hRG7b : ∀ t ∈ D, InT1 t → Obtuse t → ex t ≤ (8 / 1000) → InT1 (nb t) → (3986 / 10000) ≤ ex (nb t)) :
    (4 / 1000) * ∑ T ∈ C, longest T ≤
      ∑ U ∈ C ∪ (C.filter (fun T => Obtuse T ∧ ex T ≤ (8 / 1000))).image nb, ex U := by
  have hmain := payer_sum_geom D hD nb C id (Set.injOn_id _) (fun T => Obtuse T ∧ ex T ≤ (8 / 1000))
    (fun T => (4 / 1000) * longest T) (8 / 1000) (3986 / 10000)
    (fun T hT => by
      have := longest_le_two T (hC T hT).2.1
      show (4 / 1000 : ℝ) * longest T ≤ 8 / 1000
      linarith)
    (by norm_num) (by norm_num) (fun T hT => (hC T hT).1)
    (fun T hT hc => by
      obtain ⟨-, h1, hbad⟩ := hC T hT
      have h2 := longest_le_two T h1
      have hex : (8 / 1000) < ex T := by
        rcases hbad with hob | hlt
        · by_contra hle
          push_neg at hle
          exact hc ⟨hob, hle⟩
        · exact hlt
      show (4 / 1000 : ℝ) * longest T ≤ ex T
      linarith)
    (fun T hT hc => by
      obtain ⟨hD1, hne, hedge, h1⟩ := hpay T hT hc.1 hc.2
      exact ⟨hD1, hne, hedge, h1, hRG7b T (hC T hT).1 (hC T hT).2.1 hc.1 hc.2 h1⟩)
  rw [Finset.mul_sum]
  refine hmain.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro U hU
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hU
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, id]
    by_cases hc : Obtuse T ∧ ex T ≤ (8 / 1000)
    · rw [if_pos hc]
      exact Or.inr ⟨T, ⟨hT, hc⟩, rfl⟩
    · rw [if_neg hc]
      exact Or.inl hT
  · intro U hU _
    rcases Finset.mem_union.1 hU with h | h
    · exact ex_nonneg U (hC U h).2.1
    · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨hT', hc⟩ := Finset.mem_filter.1 hT
      exact ex_nonneg _ (hpay T hT' hc.1 hc.2).2.2.2

/- ## Translates and chains -/

theorem shift_shift (t : Tri) (v w : ℝ²) : shift (shift t v) w = shift t (v + w) := by
  funext k
  simp only [shift, add_assoc]

theorem shift_zero (t : Tri) : shift t 0 = t := by
  funext k
  simp only [shift, add_zero]

theorem ex_shift (t : Tri) (v : ℝ²) : ex (shift t v) = ex t := by
  simp only [ex, area, shift, add_sub_add_right_eq_sub]

theorem proj_add (u x v : ℝ²) : proj u (x + v) = proj u x + proj u v := inner_add_left x v u

theorem lo_shift (u : ℝ²) (t : Tri) (v : ℝ²) : lo u (shift t v) = lo u t + proj u v := by
  simp only [lo, shift, proj_add, min_add_add_right]

theorem hi_shift (u : ℝ²) (t : Tri) (v : ℝ²) : hi u (shift t v) = hi u t + proj u v := by
  simp only [hi, shift, proj_add, max_add_add_right]

theorem width_shift (u : ℝ²) (t : Tri) (v : ℝ²) : width u (shift t v) = width u t := by
  simp only [width, lo_shift, hi_shift]
  ring

theorem InT1_shift (t : Tri) (v : ℝ²) (ht : InT1 t) : InT1 (shift t v) := by
  obtain ⟨hs, O, R, hR, hO⟩ := ht
  refine ⟨fun i j hij => ?_, O + v, R, hR, fun i => ?_⟩
  · simp only [shift, dist_add_right]
    exact hs i j hij
  · simp only [shift, dist_add_right]
    exact hO i

theorem hasVertex_shift (t : Tri) (v x : ℝ²) (h : HasVertex t x) : HasVertex (shift t v) (x + v) := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨i, rfl⟩

theorem sharesEdge_shift (s t : Tri) (v : ℝ²) (h : SharesEdge s t) :
    SharesEdge (shift s v) (shift t v) := by
  obtain ⟨x, y, hxy, h1, h2, h3, h4⟩ := h
  exact ⟨x + v, y + v, fun h => hxy (add_right_cancel h), hasVertex_shift s v x h1,
    hasVertex_shift s v y h2, hasVertex_shift t v x h3, hasVertex_shift t v y h4⟩

theorem lo_le_hi_of_shares (u : ℝ²) (s t : Tri) (h : SharesVertex s t) : lo u t ≤ hi u s := by
  obtain ⟨i, j, hij⟩ := h
  calc lo u t ≤ proj u (t j) := lo_le u t j
    _ = proj u (s i) := by rw [hij]
    _ ≤ hi u s := le_hi u s i

theorem chain_up (u : ℝ²) (T : ℕ → Tri) (m : ℕ) (h : ∀ l < m, SharesVertex (T l) (T (l + 1))) :
    hi u (T m) - lo u (T 0) ≤ ∑ l ∈ Finset.range (m + 1), width u (T l) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_one]
    exact le_rfl
  | succ m ih =>
    have ih' := ih (fun l hl => h l (by omega))
    have hs := lo_le_hi_of_shares u (T m) (T (m + 1)) (h m (by omega))
    have hw : width u (T (m + 1)) = hi u (T (m + 1)) - lo u (T (m + 1)) := rfl
    rw [Finset.sum_range_succ]
    linarith

theorem chain_down (u : ℝ²) (T : ℕ → Tri) (m : ℕ) (h : ∀ l < m, SharesVertex (T l) (T (l + 1))) :
    hi u (T 0) - lo u (T m) ≤ ∑ l ∈ Finset.range (m + 1), width u (T l) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_one]
    exact le_rfl
  | succ m ih =>
    have ih' := ih (fun l hl => h l (by omega))
    obtain ⟨i, j, hij⟩ := h m (by omega)
    have hs := lo_le_hi_of_shares u (T (m + 1)) (T m) ⟨j, i, hij.symm⟩
    have hw : width u (T (m + 1)) = hi u (T (m + 1)) - lo u (T (m + 1)) := rfl
    rw [Finset.sum_range_succ]
    linarith

theorem proj_convexOn (u : ℝ²) : ConvexOn ℝ Set.univ (proj u) :=
  ⟨convex_univ, fun x _ y _ a b _ _ _ => le_of_eq (by
    simp only [proj, inner_add_left, real_inner_smul_left, smul_eq_mul])⟩

theorem proj_concaveOn (u : ℝ²) : ConcaveOn ℝ Set.univ (proj u) :=
  ⟨convex_univ, fun x _ y _ a b _ _ _ => le_of_eq (by
    simp only [proj, inner_add_left, real_inner_smul_left, smul_eq_mul])⟩

theorem lo_le_of_mem_convexHull (u : ℝ²) (t : Tri) (x : ℝ²) (hx : x ∈ convexHull ℝ (Set.range t)) :
    lo u t ≤ proj u x := by
  obtain ⟨y, ⟨j, rfl⟩, hy⟩ := (proj_concaveOn u).exists_le_of_mem_convexHull (Set.subset_univ _) hx
  exact (lo_le u t j).trans hy

theorem le_hi_of_mem_convexHull (u : ℝ²) (t : Tri) (x : ℝ²) (hx : x ∈ convexHull ℝ (Set.range t)) :
    proj u x ≤ hi u t := by
  obtain ⟨y, ⟨j, rfl⟩, hy⟩ := (proj_convexOn u).exists_ge_of_mem_convexHull (Set.subset_univ _) hx
  exact hy.trans (le_hi u t j)

theorem norm_unit (P : ℝ²) (hP : P ≠ 0) : ‖(‖P‖)⁻¹ • P‖ = 1 := by
  have hℓ : 0 < ‖P‖ := norm_pos_iff.2 hP
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hℓ.ne']

theorem wrap_width (X : Set Tri) (P : ℝ²) (hP : P ≠ 0) (m : ℕ) (T : ℕ → Tri) (n : ℤ)
    (hw : IsWrapChain X P m T n) :
    ‖P‖ ≤ ∑ l ∈ Finset.range m, width ((‖P‖)⁻¹ • P) (T l) := by
  obtain ⟨hn, -, hsh, hend⟩ := hw
  have hℓ : 0 < ‖P‖ := norm_pos_iff.2 hP
  set u := (‖P‖)⁻¹ • P with hu
  have hPu : proj u P = ‖P‖ := by
    simp only [proj, hu, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hℓ.ne', one_mul]
  have hnP : proj u ((n : ℝ) • P) = n * ‖P‖ := by
    rw [← hPu]
    exact real_inner_smul_left P u (n : ℝ)
  have up := chain_up u T m hsh
  have down := chain_down u T m hsh
  have hhi : hi u (T m) = hi u (T 0) + n * ‖P‖ := by rw [hend, hi_shift, hnP]
  have hlo : lo u (T m) = lo u (T 0) + n * ‖P‖ := by rw [hend, lo_shift, hnP]
  have hwm : width u (T m) = width u (T 0) := by rw [hend, width_shift]
  rw [Finset.sum_range_succ, hwm] at up down
  rw [hhi] at up
  rw [hlo] at down
  have hw0 : width u (T 0) = hi u (T 0) - lo u (T 0) := rfl
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    nlinarith
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
    nlinarith

theorem exists_minimal_wrap (X : Set Tri) (P : ℝ²) (hP : P ≠ 0)
    (hex : ∃ m T n, IsWrapChain X P m T n) :
    ∃ m T n, IsWrapChain X P m T n ∧
      ∀ i j, i < j → j < m → ∀ a : ℤ, T j ≠ shift (T i) ((a : ℝ) • P) := by
  have hex' : ∃ m, ∃ T n, IsWrapChain X P m T n := hex
  obtain ⟨T, n, hw⟩ := Nat.find_spec hex'
  refine ⟨Nat.find hex', T, n, hw, ?_⟩
  intro i j hij hjm a hT
  obtain ⟨hn, hX, hsh, hend⟩ := hw
  by_cases ha : a = 0
  · have hTij : T j = T i := by rw [hT, ha, Int.cast_zero, zero_smul, shift_zero]
    have hc : IsWrapChain X P (Nat.find hex' - (j - i))
        (fun l => if l ≤ i then T l else T (l + (j - i))) n := by
      refine ⟨hn, ?_, ?_, ?_⟩
      · intro l hl
        dsimp only
        split_ifs with h
        · exact hX l (by omega)
        · exact hX _ (by omega)
      · intro l hl
        dsimp only
        split_ifs with h1 h2 h2
        · exact hsh l (by omega)
        · have e1 : l + 1 + (j - i) = j + 1 := by omega
          have e2 : l = i := by omega
          rw [e1, e2, ← hTij]
          exact hsh j hjm
        · omega
        · have e : l + 1 + (j - i) = l + (j - i) + 1 := by omega
          rw [e]
          exact hsh _ (by omega)
      · dsimp only
        rw [if_neg (show ¬ (Nat.find hex' - (j - i) ≤ i) by omega), if_pos (Nat.zero_le i)]
        have e : Nat.find hex' - (j - i) + (j - i) = Nat.find hex' := by omega
        rw [e]
        exact hend
    have hmin := Nat.find_min' hex' ⟨_, n, hc⟩
    omega
  · have hc : IsWrapChain X P (j - i) (fun l => T (i + l)) a := by
      refine ⟨ha, ?_, ?_, ?_⟩
      · intro l hl
        exact hX _ (by omega)
      · intro l hl
        exact hsh (i + l) (by omega)
      · dsimp only
        have e : i + (j - i) = j := by omega
        rw [e]
        exact hT
    have hmin := Nat.find_min' hex' ⟨_, a, hc⟩
    omega

/-- **`BSP-A`**: a wrapping chain of dirty triangles of a set `Tset` of `𝒯₁` triangles gives
`κ(τ₀)ℓ ≤ Σ_{r ∈ R} ex r` for every finite `R ⊆ Tset` meeting every class mod `P` (for a set of representatives the
sum is `E(B)`). -/
theorem bspA (Tset : Set Tri) (hT1 : ∀ t ∈ Tset, InT1 t) (P : ℝ²) (hP : P ≠ 0) (τ₀ : ℝ) (hτ : 0 < τ₀)
    (R : Finset Tri) (hR : ∀ r ∈ R, r ∈ Tset)
    (hcov : ∀ t ∈ Tset, ∃ r ∈ R, ∃ a : ℤ, t = shift r ((a : ℝ) • P))
    (hwrap : ∃ m T n, IsWrapChain {t | t ∈ Tset ∧ Dirty τ₀ t} P m T n) :
    kappa τ₀ * ‖P‖ ≤ ∑ r ∈ R, ex r := by
  obtain ⟨m, T, n, hw, hdist⟩ := exists_minimal_wrap _ P hP hwrap
  have hwidth := wrap_width _ P hP m T n hw
  obtain ⟨-, hX, -, -⟩ := hw
  have hX' : ∀ l ≤ m, T l ∈ Tset ∧ Dirty τ₀ (T l) := fun l hl => hX l hl
  have hunit := norm_unit P hP
  have hex : ∀ l ∈ Finset.range m, kappa τ₀ * width ((‖P‖)⁻¹ • P) (T l) ≤ ex (T l) := by
    intro l hl
    have hl' : l ≤ m := (Finset.mem_range.1 hl).le
    exact ((bspT (T l) (hT1 _ (hX' l hl').1)).2 τ₀ hτ (hX' l hl').2).2 _ hunit
  choose! rep hrepR a ha using hcov
  have key : ∀ i j, i < j → j < m → rep (T i) = rep (T j) → False := by
    intro i j hij hjm heq
    have hmi : T i ∈ Tset := (hX' i (by omega)).1
    have hmj : T j ∈ Tset := (hX' j (by omega)).1
    apply hdist i j hij hjm (a (T j) - a (T i))
    calc T j = shift (rep (T j)) ((a (T j) : ℝ) • P) := ha (T j) hmj
      _ = shift (shift (rep (T i)) ((a (T i) : ℝ) • P)) (((a (T j) - a (T i) : ℤ) : ℝ) • P) := by
          rw [shift_shift, heq]
          congr 1
          rw [Int.cast_sub, sub_smul]
          abel
      _ = shift (T i) (((a (T j) - a (T i) : ℤ) : ℝ) • P) := by rw [← ha (T i) hmi]
  have hinj : Set.InjOn (fun l => rep (T l)) (Finset.range m) := by
    intro i hi j hj hij
    have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
    rcases lt_trichotomy i j with h | h | h
    · exact (key i j h hj' hij).elim
    · exact h
    · exact (key j i h hi' hij.symm).elim
  calc kappa τ₀ * ‖P‖ ≤ kappa τ₀ * ∑ l ∈ Finset.range m, width ((‖P‖)⁻¹ • P) (T l) :=
        mul_le_mul_of_nonneg_left hwidth (kappa_pos τ₀ hτ).le
    _ = ∑ l ∈ Finset.range m, kappa τ₀ * width ((‖P‖)⁻¹ • P) (T l) := Finset.mul_sum _ _ _
    _ ≤ ∑ l ∈ Finset.range m, ex (T l) := Finset.sum_le_sum hex
    _ = ∑ l ∈ Finset.range m, ex (rep (T l)) := by
        refine Finset.sum_congr rfl (fun l hl => ?_)
        have hm : T l ∈ Tset := (hX' l (Finset.mem_range.1 hl).le).1
        exact (congrArg ex (ha (T l) hm)).trans (ex_shift _ _)
    _ = ∑ r ∈ (Finset.range m).image (fun l => rep (T l)), ex r := (Finset.sum_image hinj).symm
    _ ≤ ∑ r ∈ R, ex r := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r hr _ => ex_nonneg r (hT1 r (hR r hr)))
        intro r hr
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hr
        exact hrepR (T l) (hX' l (Finset.mem_range.1 hl).le).1

/-- **`BSP-AW`** with referee sk76's fix: pairwise distinct bad triangles `T 0, …, T (k−1)` of a triangulation `D`,
consecutive ones sharing a vertex, the first meeting `⟨x, u⟩ ≤ s₁` and the last meeting `⟨x, u⟩ ≥ s₂`; the
neighbour across the longest side is asked for only at the obtuse `T_i` with `ex(T_i) < τ₀`. -/
theorem bspAW (D : Set Tri) (hD : TwoPerEdge D) (nb : Tri → Tri) (u : ℝ²) (hu : ‖u‖ = 1)
    (s₁ s₂ τ₀ : ℝ) (hτ : 0 < τ₀) (hτ8 : τ₀ ≤ (8 / 1000)) (k : ℕ) (hk : 1 ≤ k) (T : ℕ → Tri)
    (hinj : Set.InjOn T (Finset.range k))
    (hT : ∀ i < k, T i ∈ D ∧ InT1 (T i) ∧ Bad τ₀ (T i))
    (hchain : ∀ i, i + 1 < k → SharesVertex (T i) (T (i + 1)))
    (hfirst : ∃ x ∈ convexHull ℝ (Set.range (T 0)), inner ℝ x u ≤ s₁)
    (hlast : ∃ x ∈ convexHull ℝ (Set.range (T (k - 1))), s₂ ≤ inner ℝ x u)
    (hnb : ∀ i < k, Obtuse (T i) → ex (T i) < τ₀ →
      nb (T i) ∈ D ∧ nb (T i) ≠ T i ∧ SharesEdge (T i) (nb (T i)) ∧ InT1 (nb (T i)))
    (hRG7b : ∀ t ∈ D, InT1 t → Obtuse t → ex t ≤ (8 / 1000) → InT1 (nb t) → (3986 / 10000) ≤ ex (nb t)) :
    kappa τ₀ * (s₂ - s₁) ≤
      ∑ U ∈ (Finset.range k).image T ∪
        ((Finset.range k).filter (fun i => Obtuse (T i) ∧ ex (T i) < τ₀)).image (fun i => nb (T i)), ex U := by
  have hκ := kappa_pos τ₀ hτ
  have hκ8 : kappa τ₀ ≤ (8 / 1000) := (kappa_le τ₀ hτ).trans hτ8
  -- the projection step
  have hspread : s₂ - s₁ ≤ ∑ l ∈ Finset.range k, width u (T l) := by
    obtain ⟨x, hx, hxs⟩ := hfirst
    obtain ⟨y, hy, hys⟩ := hlast
    have h1 := lo_le_of_mem_convexHull u (T 0) x hx
    have h2 := le_hi_of_mem_convexHull u (T (k - 1)) y hy
    have hup := chain_up u T (k - 1) (fun l hl => hchain l (by omega))
    rw [Nat.sub_add_cancel hk] at hup
    unfold proj at h1 h2
    linarith
  have hmain := payer_sum_geom D hD nb (Finset.range k) T hinj (fun i => Obtuse (T i) ∧ ex (T i) < τ₀)
    (fun i => kappa τ₀ * width u (T i)) (2 * kappa τ₀) (3986 / 10000)
    (fun i hi => by
      have h1 := width_le_longest u hu (T i)
      have h2 := longest_le_two (T i) (hT i (Finset.mem_range.1 hi)).2.1
      show kappa τ₀ * width u (T i) ≤ 2 * kappa τ₀
      nlinarith)
    (by linarith) (by linarith) (fun i hi => (hT i (Finset.mem_range.1 hi)).1)
    (fun i hi hc => by
      obtain ⟨-, h1, hbad⟩ := hT i (Finset.mem_range.1 hi)
      have hd : τ₀ ≤ ex (T i) := by
        rcases hbad with hob | hlt
        · by_contra hle
          push_neg at hle
          exact hc ⟨hob, hle⟩
        · exact hlt.le
      exact ((bspT (T i) h1).2 τ₀ hτ hd).2 u hu)
    (fun i hi hc => by
      have hi' := Finset.mem_range.1 hi
      obtain ⟨hD1, hne, hedge, h1⟩ := hnb i hi' hc.1 hc.2
      exact ⟨hD1, hne, hedge, h1,
        hRG7b (T i) (hT i hi').1 (hT i hi').2.1 hc.1 (hc.2.le.trans hτ8) h1⟩)
  calc kappa τ₀ * (s₂ - s₁) ≤ kappa τ₀ * ∑ l ∈ Finset.range k, width u (T l) :=
        mul_le_mul_of_nonneg_left hspread hκ.le
    _ = ∑ l ∈ Finset.range k, kappa τ₀ * width u (T l) := Finset.mul_sum _ _ _
    _ ≤ _ := hmain
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro U hU
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hU
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
          by_cases hc : Obtuse (T i) ∧ ex (T i) < τ₀
          · rw [if_pos hc]
            exact Or.inr ⟨i, ⟨hi, hc⟩, rfl⟩
          · rw [if_neg hc]
            exact Or.inl ⟨i, hi, rfl⟩
        · intro U hU _
          rcases Finset.mem_union.1 hU with h | h
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
            exact ex_nonneg _ (hT i (Finset.mem_range.1 hi)).2.1
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
            obtain ⟨hi', hc⟩ := Finset.mem_filter.1 hi
            exact ex_nonneg _ (hnb i (Finset.mem_range.1 hi') hc.1 hc.2).2.2.2

/-- **`BSP-SA`**: a wrapping chain of bad triangles of a set `Tset` of `𝒯₁` triangles of a `P`-invariant
triangulation `D` gives `κ(τ₀)ℓ ≤ Σ_{r ∈ R} ex r` for every finite `R ⊆ B⁺` meeting every class of `B⁺` mod `P`,
`B⁺ = Tset ∪ 𝒫`, `𝒫` the triangles across the longest sides of the obtuse `T ∈ Tset` with `ex(T) < τ₀`. -/
theorem bspSA (D : Set Tri) (hD : TwoPerEdge D) (nb : Tri → Tri) (P : ℝ²) (hP : P ≠ 0)
    (hDshift : ∀ t ∈ D, ∀ a : ℤ, shift t ((a : ℝ) • P) ∈ D)
    (Tset : Set Tri) (hTD : Tset ⊆ D) (hT1 : ∀ t ∈ Tset, InT1 t) (τ₀ : ℝ) (hτ : 0 < τ₀)
    (hτ8 : τ₀ ≤ (8 / 1000))
    (hnb : ∀ t ∈ Tset, Obtuse t → ex t < τ₀ → nb t ∈ D ∧ nb t ≠ t ∧ SharesEdge t (nb t) ∧ InT1 (nb t))
    (hRG7b : ∀ t ∈ D, InT1 t → Obtuse t → ex t ≤ (8 / 1000) → InT1 (nb t) → (3986 / 10000) ≤ ex (nb t))
    (R : Finset Tri)
    (hR : ∀ r ∈ R, r ∈ Tset ∪ {t' | ∃ t ∈ Tset, Obtuse t ∧ ex t < τ₀ ∧ t' = nb t})
    (hcov : ∀ t ∈ Tset ∪ {t' | ∃ t ∈ Tset, Obtuse t ∧ ex t < τ₀ ∧ t' = nb t},
      ∃ r ∈ R, ∃ a : ℤ, t = shift r ((a : ℝ) • P))
    (hwrap : ∃ m T n, IsWrapChain {t | t ∈ Tset ∧ Bad τ₀ t} P m T n) :
    kappa τ₀ * ‖P‖ ≤ ∑ r ∈ R, ex r := by
  obtain ⟨m, T, n, hw, hdist⟩ := exists_minimal_wrap _ P hP hwrap
  have hwidth := wrap_width _ P hP m T n hw
  obtain ⟨-, hX, -, -⟩ := hw
  have hX' : ∀ l ≤ m, T l ∈ Tset ∧ Bad τ₀ (T l) := fun l hl => hX l hl
  have hunit := norm_unit P hP
  have hκ := kappa_pos τ₀ hτ
  have hκ8 : kappa τ₀ ≤ (8 / 1000) := (kappa_le τ₀ hτ).trans hτ8
  choose! rep hrepR a ha using hcov
  -- the members of B⁺: the chain's triangles and their payers
  have hmemT : ∀ l < m, T l ∈ Tset ∪ {t' | ∃ t ∈ Tset, Obtuse t ∧ ex t < τ₀ ∧ t' = nb t} :=
    fun l hl => Or.inl (hX' l hl.le).1
  have hmemN : ∀ l < m, Obtuse (T l) → ex (T l) < τ₀ →
      nb (T l) ∈ Tset ∪ {t' | ∃ t ∈ Tset, Obtuse t ∧ ex t < τ₀ ∧ t' = nb t} :=
    fun l hl ho he => Or.inr ⟨T l, (hX' l hl.le).1, ho, he, rfl⟩
  -- R lies in D and in 𝒯₁
  have hRD : ∀ r ∈ R, r ∈ D ∧ InT1 r := by
    intro r hr
    rcases hR r hr with h | ⟨t, ht, ho, he, rfl⟩
    · exact ⟨hTD h, hT1 r h⟩
    · exact ⟨(hnb t ht ho he).1, (hnb t ht ho he).2.2.2⟩
  -- distinct mod P
  have hmod : ∀ i j, i < m → j < m → ∀ x y : ℤ,
      shift (T i) ((x : ℝ) • P) = shift (T j) ((y : ℝ) • P) → i = j := by
    have key : ∀ i j, i < j → j < m → ∀ x y : ℤ,
        shift (T i) ((x : ℝ) • P) = shift (T j) ((y : ℝ) • P) → False := by
      intro i j hij hjm x y h
      apply hdist i j hij hjm (x - y)
      calc T j = shift (shift (T j) ((y : ℝ) • P)) (((-y : ℤ) : ℝ) • P) := by
            rw [shift_shift, Int.cast_neg, neg_smul, add_neg_cancel, shift_zero]
        _ = shift (shift (T i) ((x : ℝ) • P)) (((-y : ℤ) : ℝ) • P) := by rw [h]
        _ = shift (T i) (((x - y : ℤ) : ℝ) • P) := by
            rw [shift_shift]
            congr 1
            rw [Int.cast_neg, Int.cast_sub, sub_smul, neg_smul]
            abel
    intro i j hi hj x y h
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (key i j hlt hj x y h).elim
    · exact heq
    · exact (key j i hgt hi y x h.symm).elim
  -- shifting back to the representative
  have hback : ∀ t ∈ Tset ∪ {t' | ∃ t ∈ Tset, Obtuse t ∧ ex t < τ₀ ∧ t' = nb t},
      shift t (((-a t : ℤ) : ℝ) • P) = rep t := by
    intro t ht
    have e : shift t (((-a t : ℤ) : ℝ) • P) =
        shift (shift (rep t) ((a t : ℝ) • P)) (((-a t : ℤ) : ℝ) • P) :=
      congrArg (fun s => shift s (((-a t : ℤ) : ℝ) • P)) (ha t ht)
    rw [e, shift_shift, Int.cast_neg, neg_smul, add_neg_cancel, shift_zero]
  -- the four inputs of the payer count
  have h1 : ∀ U, ((Finset.range m).filter (fun l => ¬ (Obtuse (T l) ∧ ex (T l) < τ₀) ∧
      rep (if Obtuse (T l) ∧ ex (T l) < τ₀ then nb (T l) else T l) = U)).card ≤ 1 := by
    intro U
    rw [Finset.card_le_one]
    intro i hi j hj
    have hi' := Finset.mem_filter.1 hi
    have hj' := Finset.mem_filter.1 hj
    rw [if_neg hi'.2.1] at hi'
    rw [if_neg hj'.2.1] at hj'
    have him := Finset.mem_range.1 hi'.1
    have hjm := Finset.mem_range.1 hj'.1
    refine hmod i j him hjm (-a (T i)) (-a (T j)) ?_
    rw [hback _ (hmemT i him), hback _ (hmemT j hjm), hi'.2.2, hj'.2.2]
  have h3 : ∀ U, ((Finset.range m).filter (fun l => (Obtuse (T l) ∧ ex (T l) < τ₀) ∧
      rep (if Obtuse (T l) ∧ ex (T l) < τ₀ then nb (T l) else T l) = U)).card ≤ 3 := by
    intro U
    by_cases hne : ∃ l < m, (Obtuse (T l) ∧ ex (T l) < τ₀) ∧ rep (nb (T l)) = U
    · obtain ⟨i₀, hi₀, hc₀, hr₀⟩ := hne
      have hU : U ∈ R := by
        rw [← hr₀]
        exact hrepR _ (hmemN i₀ hi₀ hc₀.1 hc₀.2)
      obtain ⟨hUD, hU1⟩ := hRD U hU
      have memF : ∀ l ∈ (Finset.range m).filter (fun l => (Obtuse (T l) ∧ ex (T l) < τ₀) ∧
          rep (if Obtuse (T l) ∧ ex (T l) < τ₀ then nb (T l) else T l) = U),
          l < m ∧ (Obtuse (T l) ∧ ex (T l) < τ₀) ∧ rep (nb (T l)) = U := by
        intro l hl
        have hl' := Finset.mem_filter.1 hl
        rw [if_pos hl'.2.1] at hl'
        exact ⟨Finset.mem_range.1 hl'.1, hl'.2.1, hl'.2.2⟩
      refine card_le_three_of_injOn D hD U hUD (fun i j hij => hU1.vert_ne i j hij) _
        (fun l => shift (T l) (((-a (nb (T l)) : ℤ) : ℝ) • P)) ?_ ?_
      · intro i hi j hj hij
        exact hmod i j (memF i hi).1 (memF j hj).1 _ _ hij
      · intro l hl
        obtain ⟨hlm, hc, hrep⟩ := memF l hl
        have hTl : T l ∈ Tset := (hX' l hlm.le).1
        obtain ⟨-, hne', hedge, -⟩ := hnb (T l) hTl hc.1 hc.2
        have hgU : shift (nb (T l)) (((-a (nb (T l)) : ℤ) : ℝ) • P) = U := by
          rw [hback _ (hmemN l hlm hc.1 hc.2), hrep]
        refine ⟨hDshift _ (hTD hTl) _, fun h => hne' ?_, ?_⟩
        · have h1 : shift (T l) (((-a (nb (T l)) : ℤ) : ℝ) • P) =
              shift (nb (T l)) (((-a (nb (T l)) : ℤ) : ℝ) • P) := h.trans hgU.symm
          funext k
          have h2 := congrFun h1 k
          simp only [shift] at h2
          exact (add_right_cancel h2).symm
        · rw [← hgU]
          exact sharesEdge_shift _ _ _ hedge
    · push_neg at hne
      refine le_trans (Finset.card_le_card (show _ ⊆ (∅ : Finset ℕ) from ?_)) (by simp)
      intro l hl
      have hl' := Finset.mem_filter.1 hl
      rw [if_pos hl'.2.1] at hl'
      exact absurd hl'.2.2 (hne l (Finset.mem_range.1 hl'.1) hl'.2.1)
  have hw : ∀ l ∈ Finset.range m, kappa τ₀ * width ((‖P‖)⁻¹ • P) (T l) ≤ 2 * kappa τ₀ := by
    intro l hl
    have h1 := width_le_longest _ hunit (T l)
    have h2 := longest_le_two (T l) (hT1 _ (hX' l (Finset.mem_range.1 hl).le).1)
    nlinarith
  have hself : ∀ l ∈ Finset.range m, ¬ (Obtuse (T l) ∧ ex (T l) < τ₀) →
      kappa τ₀ * width ((‖P‖)⁻¹ • P) (T l) ≤
        ex (rep (if Obtuse (T l) ∧ ex (T l) < τ₀ then nb (T l) else T l)) := by
    intro l hl hc
    have hl' := Finset.mem_range.1 hl
    obtain ⟨hTl, hbad⟩ := hX' l hl'.le
    have hd : τ₀ ≤ ex (T l) := by
      rcases hbad with hob | hlt
      · by_contra hle
        push_neg at hle
        exact hc ⟨hob, hle⟩
      · exact hlt.le
    rw [if_neg hc, ← ex_shift (rep (T l)) (((a (T l)) : ℝ) • P), ← ha (T l) (hmemT l hl')]
    exact ((bspT (T l) (hT1 _ hTl)).2 τ₀ hτ hd).2 _ hunit
  have hpay : ∀ l ∈ Finset.range m, (Obtuse (T l) ∧ ex (T l) < τ₀) →
      (3986 / 10000 : ℝ) ≤ ex (rep (if Obtuse (T l) ∧ ex (T l) < τ₀ then nb (T l) else T l)) := by
    intro l hl hc
    have hl' := Finset.mem_range.1 hl
    have hTl : T l ∈ Tset := (hX' l hl'.le).1
    obtain ⟨-, -, -, h1⟩ := hnb (T l) hTl hc.1 hc.2
    rw [if_pos hc, ← ex_shift (rep (nb (T l))) (((a (nb (T l))) : ℝ) • P),
      ← ha (nb (T l)) (hmemN l hl' hc.1 hc.2)]
    exact hRG7b (T l) (hTD hTl) (hT1 _ hTl) hc.1 (hc.2.le.trans hτ8) h1
  have hmain := payer_sum (Finset.range m)
    (fun l => rep (if Obtuse (T l) ∧ ex (T l) < τ₀ then nb (T l) else T l))
    (fun l => Obtuse (T l) ∧ ex (T l) < τ₀) (fun l => kappa τ₀ * width ((‖P‖)⁻¹ • P) (T l)) ex
    (2 * kappa τ₀) (3986 / 10000) h1 h3 hw (by linarith) (by linarith) hself hpay
  calc kappa τ₀ * ‖P‖ ≤ kappa τ₀ * ∑ l ∈ Finset.range m, width ((‖P‖)⁻¹ • P) (T l) :=
        mul_le_mul_of_nonneg_left hwidth hκ.le
    _ = ∑ l ∈ Finset.range m, kappa τ₀ * width ((‖P‖)⁻¹ • P) (T l) := Finset.mul_sum _ _ _
    _ ≤ _ := hmain
    _ ≤ ∑ r ∈ R, ex r := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun r hr _ => ex_nonneg r (hRD r hr).2)
        intro r hr
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hr
        have hl' := Finset.mem_range.1 hl
        by_cases hc : Obtuse (T l) ∧ ex (T l) < τ₀
        · rw [if_pos hc]
          exact hrepR _ (hmemN l hl' hc.1 hc.2)
        · rw [if_neg hc]
          exact hrepR _ (hmemT l hl')

end

end Erdos99Lean.BandSplit
