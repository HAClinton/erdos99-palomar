module

public import Erdos99Lean.L4Hull

@[expose] public section

/-!
# Erdős 99 in Lean, Lean twin push LC13: `CAPS:C1`, `C2`, `C3(a)`–`(c)` and `C4`

Workspace file `data/erdos-99/lean/Erdos99Lean/Caps.lean` (Lean push LC13, 2026-12-16).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Rows proposed (the registry holds the reviewed verdict)

* `CAPS:C1` (acute tips, `data/erdos-99/g3/CAPS.md`, C1): in a minimal optimum, a core point `t` and any other point
  `r` of `conv A` have a unit neighbour `a` of `t` with `⟨r − t, a − t⟩ > 0`, so the angle between `r − t` and the
  nearest unit-neighbour direction is `< π/2`: `IsMinimalOptimum.c1`, `IsMinimalOptimum.c1_angle`. This is stronger
  than the row (no diametral point, no hull edge needed).
* `CAPS:C2` (a), (b) (base points of a cap), in the write-up's coordinates `t_i = (0,0)`, `t_{i+1} = (ℓ,0)`, a cap
  point `(x, y)` in the triangle `0 < y ≤ x tan α`, `y ≤ (ℓ − x) tan β`: `c2a`, `one_add_cos_le_cos_add_cos`,
  `c2b`, `side_sum_le`. The comparison of the hull arc's length with the two sides is left.
* `CAPS:C3` (a), (b), (c) (normals of a near-disc), with `o`, `R*` of `Centre.lean` and `r* = D − R*`:
  `IsMinimalOptimum.c3a`, `IsMinimalOptimum.c3b`, `IsMinimalOptimum.c3b_frontier`, `IsMinimalOptimum.c3b_angle`,
  `IsMinimalOptimum.c3c`; the forms with `M_D = √(2D/√3)` (`κ_D`, `L_D`): `IsMinimalOptimum.c3b_kappa`,
  `IsMinimalOptimum.c3c_LD`. The asymptotic forms `2.93·D^{−1/4}`, `2.93·D^{3/4}` are left.
* `CAPS:C4` (caps are slivers): `c4_normals`, `angle_le_two_arcsin`, `IsMinimalOptimum.c4`,
  `IsMinimalOptimum.c4_cap`, `c4_height`.

Named hypotheses: `PalCompletion` (`MinWidth.lean`) for C3 and C4, and `Bonnesen` (`S0a.lean`) for the forms with
`M_D`, through `IsOptimal.s0a` with LC5's `l4Area` (`L4Hull.lean`).

## Credit

The proofs are the write-up's (`CAPS.md`, C1 to C4; C1 is 1337isnot1337's acute tips, re-derived from L5; C2 is the
Factory's Lemma B1, re-derived). C1's Lean proof uses `SCOPE_G3o:L5(a)` (`IsMinimalOptimum.l5a`, `MinWidth.lean`) at
a point `t + ε(r − t)`. C3 uses LC2's `PalCompletion`, `omegaD`, `dist_le_of_dirWidth_le`,
`IsMinimalOptimum.l5a_cover` (`MinWidth.lean`), `palBody_spec`, `subset_palBall`, `palRadius_ge`,
`midpoint_apply` (`Centre.lean`), LC4's `palBody_incircle`, `Bonnesen`, `IsOptimal.s0a` (`S0a.lean`), LC5's `l4Area`
and the Factory chain's `Erdos99.dist_sq_coord`. Mathlib supplies the separation theorem, the angle triangle inequality and
the trigonometry.

## Theorems, in plain words

* **`IsMinimalOptimum.c1`**: in a minimal optimum, for a core point `t` and a point `r ≠ t` of `conv A`, some `a ∈ A`
  with `|t − a| = 1` has `⟨r − t, a − t⟩ > 0`.
* `IsMinimalOptimum.c1_angle`: the same with the angle between `r − t` and `a − t` below `π/2`.
* `mul_cos_le_of_le_mul_tan`: `y ≤ x tan a` with `0 < a < π/2` gives `y cos a ≤ x sin a`.
* `c2_base`: if `0 < a < π/2`, `0 < y ≤ x tan a` and `x² + y² > 1`, then `cos a < x`.
* **`c2a`**: C2 (a): a cap point has `cos α < x < ℓ − cos β`, so `cos α + cos β < ℓ`.
* `one_add_cos_le_cos_add_cos`: for `a, b ≥ 0` with `a + b ≤ π`, `1 + cos(a + b) ≤ cos a + cos b`.
* `two_cot_half_le`: for `a, b ∈ (0, π/2)`, `2 cot((a + b)/2) ≤ cot a + cot b`.
* `c2_core`: a cap point has `y (cot α + cot β) ≤ ℓ`, with `cot α + cot β > 0` and `ℓ ≥ 0`.
* **`c2b`**: C2 (b): a cap point has `y ≤ ℓ/(cot α + cot β) ≤ (ℓ/2) tan(σ/2)`, `σ = α + β`, and the triangle's area
  `ℓ·(ℓ/(cot α + cot β))/2` is at most `(ℓ²/4) tan(σ/2)`.
* `side_sum_le`: the triangle's two upper sides, `ℓ(sin α + sin β)/sin σ`, sum to at most `ℓ/cos(σ/2)`.
* `IsMinimalOptimum.palBody_cover`: (`PalCompletion`) every point of the Pál body `K*` is within 1 of `A`.
* **`IsMinimalOptimum.c3a`**: C3 (a): `B̄(o, r* − 1) ⊆ conv A`.
* `convexHull_subset_palBall`: `conv A ⊆ B̄(o, R*)`.
* **`IsMinimalOptimum.c3b`**: C3 (b): if `x ∈ conv A` has outward unit normal `n` and `r* ≥ 1`, then
  `⟨x − o, n⟩ ≥ r* − 1`, `|x − o| ≥ r* − 1` and `|x − o| ≤ R*`.
* `IsMinimalOptimum.c3b_frontier`: every `x` on the frontier of `conv A` has `r* − 1 ≤ |x − o| ≤ R*`.
* `IsMinimalOptimum.c3b_angle`: with `r* > 1`, the angle between `n` and `x − o` is at most `arccos((r* − 1)/R*)`.
* `kappa_le`: (`Bonnesen`) for an optimum with `D ≥ 2` and `D/2 − M_D − 1 > 0`,
  `arccos((r* − 1)/R*) ≤ κ_D = arccos((D/2 − M_D − 1)/(D/2 + M_D))`.
* **`IsMinimalOptimum.c3b_kappa`**: (`Bonnesen`) the normal's angle is at most `κ_D`.
* **`IsMinimalOptimum.c3c`**: C3 (c): a segment in the frontier of `conv A` has length at most
  `2√(R*² − (r* − 1)²)` (when `r* ≥ 1`).
* **`IsMinimalOptimum.c3c_LD`**: (`Bonnesen`) the same segment has length at most
  `L_D = 2√((D/2 + M_D)² − (D/2 − M_D − 1)²)`.
* `c4_normals`: for orthonormal `e`, `f` and `α, β ≥ 0` with `α + β ≤ π`, the unit vectors `−sin α·e + cos α·f` and
  `sin β·e + cos β·f` make the angle `α + β`.
* `angle_le_two_arcsin`: two vectors of length at least `c > 0` make an angle at most
  `2 arcsin(min(1, |x − y|/(2c)))`.
* **`IsMinimalOptimum.c4`**: C4: outward unit normals `n` at `t` and `n′` at `t′` (points of `conv A`) make an angle at
  most `2 arccos((r* − 1)/R*) + 2 arcsin(min(1, |t − t′|/(2(r* − 1))))`, when `r* > 1`.
* **`IsMinimalOptimum.c4_cap`**: (`Bonnesen`) C4 for a cap: if the normals are those of the cap's end edges, at angles
  `α`, `β` to the chord, then `α + β ≤ 2κ_D + 2 arcsin(min(1, ℓ/(2(D/2 − M_D − 1))))`, `ℓ = |t − t′|`.
* **`c4_height`**: a cap point of C2 (b) with `α + β ≤ σ̄ < π` lies within `(ℓ/2) tan(σ̄/2)` of the chord.

Dialect: the site checker's (`context/checker-rules.md`); the Lean catch-up is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### C1: acute tips -/

/-- **`CAPS:C1`, strong form.** In a minimal optimum, a core point `t` and a point `r ≠ t` of `conv A`: some unit
neighbour `a` of `t` has `⟨r − t, a − t⟩ > 0`. -/
theorem IsMinimalOptimum.c1 {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A) {t : ℝ²} (ht : t ∈ core A)
    {r : ℝ²} (hr : r ∈ convexHull ℝ (A : Set ℝ²)) (hrt : r ≠ t) :
    ∃ a ∈ A, dist t a = 1 ∧ 0 < inner ℝ (r - t) (a - t) := by
  by_contra hcon
  push Not at hcon
  have htA : t ∈ A := core_subset A ht
  have hvpos : 0 < ‖r - t‖ := norm_pos_iff.2 (sub_ne_zero.2 hrt)
  have hev : ∀ᶠ ε in nhds (0 : ℝ), ε < 1 ∧
      ∀ a ∈ A.filter (fun a => 1 < dist t a), ε * ‖r - t‖ < dist t a - 1 := by
    refine (gt_mem_nhds one_pos).and ((Filter.eventually_all_finset _).2 (fun a ha => ?_))
    have h1 : 0 < dist t a - 1 := by
      have := (Finset.mem_filter.1 ha).2
      linarith
    have htend : Filter.Tendsto (fun ε : ℝ => ε * ‖r - t‖) (nhds 0) (nhds 0) := by
      have hc : Continuous (fun ε : ℝ => ε * ‖r - t‖) := continuous_id.mul continuous_const
      have := hc.tendsto 0
      rwa [zero_mul] at this
    exact htend.eventually (gt_mem_nhds h1)
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 hev
  have hε0 : (0 : ℝ) < δ / 2 := by linarith
  have hdist : dist (δ / 2) (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
    linarith
  obtain ⟨hε1, hεF⟩ := hδP hdist
  have hx : t + (δ / 2) • (r - t) ∈ convexHull ℝ (A : Set ℝ²) := by
    have htc : t ∈ convexHull ℝ (A : Set ℝ²) := subset_convexHull ℝ _ (Finset.mem_coe.2 htA)
    have hmem := convex_convexHull ℝ (A : Set ℝ²) htc hr (by linarith : (0 : ℝ) ≤ 1 - δ / 2) hε0.le
      (by ring)
    have e : (1 - δ / 2) • t + (δ / 2) • r = t + (δ / 2) • (r - t) := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [e] at hmem
    exact hmem
  obtain ⟨y, hyA, hyt, hxy⟩ := h.l5a ht (convexHull_subset_omegaD A hx)
  have hsep : 1 ≤ dist t y := h.1.2.1.1 t htA y hyA (Ne.symm hyt)
  rcases hsep.lt_or_eq with hlt | heq
  · have hyF : y ∈ A.filter (fun a => 1 < dist t a) := Finset.mem_filter.2 ⟨hyA, hlt⟩
    have h1 := hεF y hyF
    have h2 : dist t (t + (δ / 2) • (r - t)) = δ / 2 * ‖r - t‖ := by
      have e : t - (t + (δ / 2) • (r - t)) = -((δ / 2) • (r - t)) := by abel
      rw [dist_eq_norm, e, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
    have h3 := dist_triangle t (t + (δ / 2) • (r - t)) y
    linarith
  · have hneg := hcon y hyA heq.symm
    have hc : inner ℝ (t - y) (r - t) = -inner ℝ (r - t) (y - t) := by
      have e1 : t - y = -(y - t) := by abel
      rw [e1, inner_neg_left, real_inner_comm]
    have hd : dist (t + (δ / 2) • (r - t)) y ^ 2 =
        dist t y ^ 2 - 2 * (δ / 2) * inner ℝ (r - t) (y - t) + (δ / 2) ^ 2 * ‖r - t‖ ^ 2 := by
      have e : t + (δ / 2) • (r - t) - y = (t - y) + (δ / 2) • (r - t) := by abel
      rw [dist_eq_norm, dist_eq_norm, e, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs, hc]
      ring
    have hgt : 1 < dist (t + (δ / 2) • (r - t)) y ^ 2 := by
      rw [hd, ← heq]
      nlinarith [pow_pos hvpos 2, pow_pos hε0 2]
    nlinarith [hxy, dist_nonneg (x := t + (δ / 2) • (r - t)) (y := y)]

/-- `CAPS:C1` in the row's words: the angle between `r − t` and the nearest unit-neighbour direction is `< π/2`. -/
theorem IsMinimalOptimum.c1_angle {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A) {t : ℝ²}
    (ht : t ∈ core A) {r : ℝ²} (hr : r ∈ convexHull ℝ (A : Set ℝ²)) (hrt : r ≠ t) :
    ∃ a ∈ A, dist t a = 1 ∧ InnerProductGeometry.angle (r - t) (a - t) < Real.pi / 2 := by
  obtain ⟨a, haA, hta, hpos⟩ := h.c1 ht hr hrt
  refine ⟨a, haA, hta, ?_⟩
  by_contra hge
  push Not at hge
  have hc : Real.cos (InnerProductGeometry.angle (r - t) (a - t)) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hge
      (by linarith [InnerProductGeometry.angle_le_pi (r - t) (a - t), Real.pi_pos])
  have hcm := InnerProductGeometry.cos_angle_mul_norm_mul_norm (r - t) (a - t)
  nlinarith [mul_nonneg (norm_nonneg (r - t)) (norm_nonneg (a - t))]

/- ### C2: base points of a cap, in coordinates -/

/-- `y ≤ x tan a` with `0 < a < π/2` gives `y cos a ≤ x sin a`. -/
theorem mul_cos_le_of_le_mul_tan {a x y : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) (hya : y ≤ x * Real.tan a) :
    y * Real.cos a ≤ x * Real.sin a := by
  have hc : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ha⟩
  rw [Real.tan_eq_sin_div_cos] at hya
  have := mul_le_mul_of_nonneg_right hya hc.le
  rwa [mul_assoc, div_mul_cancel₀ _ hc.ne'] at this

/-- One end of `CAPS:C2` (a): `0 < a < π/2`, `0 < y ≤ x tan a`, `x² + y² > 1` give `cos a < x`. -/
theorem c2_base {a x y : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) (hy : 0 < y) (hya : y ≤ x * Real.tan a)
    (h1 : 1 < x ^ 2 + y ^ 2) : Real.cos a < x := by
  have hc : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ha⟩
  have hs : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith [Real.pi_pos])
  have hyc := mul_cos_le_of_le_mul_tan ha0 ha hya
  have hyc0 : 0 ≤ y * Real.cos a := (mul_pos hy hc).le
  have hx : 0 < x := by
    by_contra hx
    push Not at hx
    nlinarith [mul_pos hy hc, mul_nonpos_iff.2 (Or.inr ⟨hx, hs.le⟩)]
  have e : x ^ 2 = x ^ 2 * Real.sin a ^ 2 + x ^ 2 * Real.cos a ^ 2 := by
    have := Real.sin_sq_add_cos_sq a
    calc x ^ 2 = x ^ 2 * (Real.sin a ^ 2 + Real.cos a ^ 2) := by rw [this, mul_one]
      _ = _ := by ring
  have key : Real.cos a ^ 2 < x ^ 2 := by
    nlinarith [mul_le_mul hyc hyc hyc0 (le_trans hyc0 hyc), mul_lt_mul_of_pos_left h1 (pow_pos hc 2)]
  exact lt_of_pow_lt_pow_left₀ 2 hx.le key

/-- **`CAPS:C2` (a).** A cap point `(x, y)` with `0 < y ≤ x tan α`, `y ≤ (ℓ − x) tan β`, at distance `> 1` from
`(0,0)` and `(ℓ,0)`, has `cos α < x < ℓ − cos β`; so `cos α + cos β < ℓ`. -/
theorem c2a {a b ℓ x y : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) (hb0 : 0 < b) (hb : b < Real.pi / 2)
    (hy : 0 < y) (hya : y ≤ x * Real.tan a) (hyb : y ≤ (ℓ - x) * Real.tan b)
    (h1 : 1 < x ^ 2 + y ^ 2) (h2 : 1 < (ℓ - x) ^ 2 + y ^ 2) :
    Real.cos a < x ∧ x < ℓ - Real.cos b ∧ Real.cos a + Real.cos b < ℓ := by
  have hA := c2_base ha0 ha hy hya h1
  have hB := c2_base hb0 hb hy hyb h2
  exact ⟨hA, by linarith, by linarith⟩

/-- `CAPS:C2` (a), second half: `a, b ≥ 0`, `a + b ≤ π` give `1 + cos(a + b) ≤ cos a + cos b`. -/
theorem one_add_cos_le_cos_add_cos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ Real.pi) :
    1 + Real.cos (a + b) ≤ Real.cos a + Real.cos b := by
  have key : ∀ s d : ℝ, Real.cos (s + d) + Real.cos (s - d) = 2 * Real.cos s * Real.cos d := by
    intro s d
    rw [Real.cos_add, Real.cos_sub]
    ring
  have e1 := key ((a + b) / 2) ((a - b) / 2)
  rw [show (a + b) / 2 + (a - b) / 2 = a by ring, show (a + b) / 2 - (a - b) / 2 = b by ring] at e1
  have e2 : 1 + Real.cos (a + b) = 2 * Real.cos ((a + b) / 2) ^ 2 := by
    have := Real.cos_two_mul ((a + b) / 2)
    rw [show 2 * ((a + b) / 2) = a + b by ring] at this
    linarith
  have hs0 : 0 ≤ Real.cos ((a + b) / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hd : Real.cos ((a + b) / 2) ≤ Real.cos ((a - b) / 2) := by
    rw [← Real.cos_abs ((a - b) / 2)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
    rw [abs_le]
    constructor <;> linarith
  nlinarith [mul_le_mul_of_nonneg_left hd hs0]

/-- `cot` is convex on `(0, π/2)`, in the form used: `2 cot((a + b)/2) ≤ cot a + cot b`. -/
theorem two_cot_half_le {a b : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) (hb0 : 0 < b) (hb : b < Real.pi / 2) :
    2 * (Real.cos ((a + b) / 2) / Real.sin ((a + b) / 2)) ≤ Real.cot a + Real.cot b := by
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith [Real.pi_pos])
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith [Real.pi_pos])
  have hS : 0 < Real.sin ((a + b) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hC : 0 < Real.cos ((a + b) / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hprod : Real.sin a * Real.sin b ≤ Real.sin ((a + b) / 2) ^ 2 := by
    have e1 := Real.cos_sub a b
    have e2 := Real.cos_add a b
    have e3 := Real.cos_two_mul ((a + b) / 2)
    rw [show 2 * ((a + b) / 2) = a + b by ring] at e3
    have e4 := Real.sin_sq_add_cos_sq ((a + b) / 2)
    have e5 := Real.cos_le_one (a - b)
    linarith
  have hsum : Real.cot a + Real.cot b = Real.sin (a + b) / (Real.sin a * Real.sin b) := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_add]
    field_simp
    ring
  have hsig : Real.sin (a + b) = 2 * Real.sin ((a + b) / 2) * Real.cos ((a + b) / 2) := by
    rw [← Real.sin_two_mul, show 2 * ((a + b) / 2) = a + b by ring]
  rw [hsum, hsig, show 2 * (Real.cos ((a + b) / 2) / Real.sin ((a + b) / 2)) =
    2 * Real.cos ((a + b) / 2) / Real.sin ((a + b) / 2) by ring, div_le_div_iff₀ hS (mul_pos hsa hsb)]
  nlinarith [mul_le_mul_of_nonneg_left hprod (mul_pos two_pos hC).le]

/-- The base inequality of `CAPS:C2` (b): `y (cot α + cot β) ≤ ℓ`, with `cot α + cot β > 0` and `ℓ ≥ 0`. -/
theorem c2_core {a b ℓ x y : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) (hb0 : 0 < b) (hb : b < Real.pi / 2)
    (hy : 0 ≤ y) (hya : y ≤ x * Real.tan a) (hyb : y ≤ (ℓ - x) * Real.tan b) :
    y * (Real.cot a + Real.cot b) ≤ ℓ ∧ 0 < Real.cot a + Real.cot b ∧ 0 ≤ ℓ := by
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith [Real.pi_pos])
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith [Real.pi_pos])
  have hS : 0 < Real.sin ((a + b) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hC : 0 < Real.cos ((a + b) / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have h1 : y * Real.cot a ≤ x := by
    rw [Real.cot_eq_cos_div_sin, mul_div_assoc', div_le_iff₀ hsa]
    exact mul_cos_le_of_le_mul_tan ha0 ha hya
  have h2 : y * Real.cot b ≤ ℓ - x := by
    rw [Real.cot_eq_cos_div_sin, mul_div_assoc', div_le_iff₀ hsb]
    exact mul_cos_le_of_le_mul_tan hb0 hb hyb
  have hpos : 0 < Real.cot a + Real.cot b :=
    lt_of_lt_of_le (mul_pos two_pos (div_pos hC hS)) (two_cot_half_le ha0 ha hb0 hb)
  have hcore : y * (Real.cot a + Real.cot b) ≤ ℓ := by
    rw [mul_add]
    linarith
  exact ⟨hcore, hpos, le_trans (mul_nonneg hy hpos.le) hcore⟩

/-- **`CAPS:C2` (b).** A cap point has height `y ≤ ℓ/(cot α + cot β) ≤ (ℓ/2) tan(σ/2)`, `σ = α + β`, and the
triangle's area `ℓ·(ℓ/(cot α + cot β))/2` is at most `(ℓ²/4) tan(σ/2)`. -/
theorem c2b {a b ℓ x y : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) (hb0 : 0 < b) (hb : b < Real.pi / 2)
    (hy : 0 ≤ y) (hya : y ≤ x * Real.tan a) (hyb : y ≤ (ℓ - x) * Real.tan b) :
    y ≤ ℓ / (Real.cot a + Real.cot b) ∧
      ℓ / (Real.cot a + Real.cot b) ≤ ℓ / 2 * Real.tan ((a + b) / 2) ∧
      ℓ * (ℓ / (Real.cot a + Real.cot b)) / 2 ≤ ℓ ^ 2 / 4 * Real.tan ((a + b) / 2) := by
  obtain ⟨hcore, hpos, hℓ⟩ := c2_core ha0 ha hb0 hb hy hya hyb
  have hS : 0 < Real.sin ((a + b) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hC : 0 < Real.cos ((a + b) / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hH : ℓ / (Real.cot a + Real.cot b) ≤ ℓ / 2 * Real.tan ((a + b) / 2) := by
    have h1 := div_le_div_of_nonneg_left hℓ (mul_pos two_pos (div_pos hC hS)) (two_cot_half_le ha0 ha hb0 hb)
    have e : ℓ / (2 * (Real.cos ((a + b) / 2) / Real.sin ((a + b) / 2))) = ℓ / 2 * Real.tan ((a + b) / 2) := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp
    linarith
  refine ⟨(le_div_iff₀ hpos).2 hcore, hH, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hH hℓ]

/-- `CAPS:C2` (b), the side sum: `ℓ(sin α + sin β)/sin σ ≤ ℓ/cos(σ/2)` for `α, β ∈ (0, π/2)`, `ℓ ≥ 0`. -/
theorem side_sum_le {a b ℓ : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) (hb0 : 0 < b) (hb : b < Real.pi / 2)
    (hℓ : 0 ≤ ℓ) :
    ℓ * (Real.sin a + Real.sin b) / Real.sin (a + b) ≤ ℓ / Real.cos ((a + b) / 2) := by
  have hS : 0 < Real.sin ((a + b) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hC : 0 < Real.cos ((a + b) / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsig : Real.sin (a + b) = 2 * Real.sin ((a + b) / 2) * Real.cos ((a + b) / 2) := by
    rw [← Real.sin_two_mul, show 2 * ((a + b) / 2) = a + b by ring]
  have key : ∀ s d : ℝ, Real.sin (s + d) + Real.sin (s - d) = 2 * Real.sin s * Real.cos d := by
    intro s d
    rw [Real.sin_add, Real.sin_sub]
    ring
  have e1 := key ((a + b) / 2) ((a - b) / 2)
  rw [show (a + b) / 2 + (a - b) / 2 = a by ring, show (a + b) / 2 - (a - b) / 2 = b by ring] at e1
  have hd := Real.cos_le_one ((a - b) / 2)
  have hsp : 0 < Real.sin (a + b) := by
    rw [hsig]
    positivity
  rw [div_le_div_iff₀ hsp hC, e1, hsig]
  have h0 : 0 ≤ ℓ * (2 * Real.sin ((a + b) / 2)) * Real.cos ((a + b) / 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hd h0]

/- ### C3: normals of a near-disc -/

/-- The Pál body `K*` of a minimal optimum lies in `Ω`, and each point of `Ω` is within 1 of `A`. -/
theorem IsMinimalOptimum.palBody_cover (hPal : PalCompletion) {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A) :
    ∀ z ∈ palBody hPal A, ∃ a ∈ A, dist z a ≤ 1 := by
  have hne : A.Nonempty := (core_nonempty A h.1.2.1).mono (core_subset A)
  obtain ⟨hAK, -, hKc, hKw⟩ := palBody_spec hPal hne
  have hKb : Bornology.IsBounded (palBody hPal A) := hKc.isBounded
  obtain ⟨-, hcover⟩ := h.l5a_cover
  intro z hz
  have hzΩ : z ∈ omegaD A := by
    rw [mem_omegaD]
    intro y hy
    exact dist_le_of_dirWidth_le hKb Metric.diam_nonneg (fun v hv => (hKw v hv).le) hz
      (hAK (Finset.mem_coe.2 hy))
  obtain ⟨a, ha, hza⟩ := Set.mem_iUnion₂.1 (hcover hzΩ)
  exact ⟨a, ha, Metric.mem_closedBall.1 hza⟩

/-- **`CAPS:C3` (a).** In a minimal optimum, `B̄(o, r* − 1) ⊆ conv A`, `o` the Pál centre, `r* = D − R*`. -/
theorem IsMinimalOptimum.c3a (hPal : PalCompletion) {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A) :
    Metric.closedBall (palCentre hPal A) (Metric.diam (A : Set ℝ²) - palRadius hPal A - 1) ⊆
      convexHull ℝ (A : Set ℝ²) := by
  have hne : A.Nonempty := (core_nonempty A h.1.2.1).mono (core_subset A)
  have hin := (palBody_incircle hPal hne).1
  have hcov := h.palBody_cover hPal
  intro z hz
  by_contra hzc
  obtain ⟨f, c0, hfY, hfz⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (A : Set ℝ²))
    (A.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed hzc
  have hwf : ∀ x : ℝ², inner ℝ ((InnerProductSpace.toDual ℝ ℝ²).symm f) x = f x :=
    fun x => InnerProductSpace.toDual_symm_apply
  generalize (InnerProductSpace.toDual ℝ ℝ²).symm f = w at hwf
  have hlt : ∀ a ∈ A, inner ℝ w a < inner ℝ w z := by
    intro a ha
    rw [hwf, hwf]
    have := hfY a (subset_convexHull ℝ _ (Finset.mem_coe.2 ha))
    linarith
  have hw0 : w ≠ 0 := by
    rintro rfl
    obtain ⟨a, ha⟩ := hne
    have := hlt a ha
    rw [inner_zero_left, inner_zero_left] at this
    exact lt_irrefl 0 this
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hun : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne']
  generalize hu : ‖w‖⁻¹ • w = u at hun
  have hltu : ∀ a ∈ A, inner ℝ u a < inner ℝ u z := by
    intro a ha
    rw [← hu, real_inner_smul_left, real_inner_smul_left]
    exact mul_lt_mul_of_pos_left (hlt a ha) (inv_pos.2 hwn)
  set o := palCentre hPal A
  set c := Metric.diam (A : Set ℝ²) - palRadius hPal A
  have hr1 : 0 ≤ c - 1 := le_trans dist_nonneg (Metric.mem_closedBall.1 hz)
  have hpK : o + c • u ∈ palBody hPal A := by
    apply hin
    have e : o + c • u - o = c • u := by abel
    rw [Metric.mem_closedBall, dist_eq_norm, e, norm_smul, hun, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
  obtain ⟨a, ha, hpa⟩ := hcov _ hpK
  have h1 : inner ℝ u (o + c • u) = inner ℝ u o + c := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hun]
    ring
  have h2 : inner ℝ u (o + c • u) - inner ℝ u a ≤ 1 := by
    rw [← inner_sub_right]
    calc inner ℝ u (o + c • u - a) ≤ ‖u‖ * ‖o + c • u - a‖ := real_inner_le_norm _ _
      _ = dist (o + c • u) a := by rw [hun, one_mul, dist_eq_norm]
      _ ≤ 1 := hpa
  have h3 : inner ℝ u z - inner ℝ u o ≤ c - 1 := by
    rw [← inner_sub_right]
    calc inner ℝ u (z - o) ≤ ‖u‖ * ‖z - o‖ := real_inner_le_norm _ _
      _ = dist z o := by rw [hun, one_mul, dist_eq_norm]
      _ ≤ c - 1 := Metric.mem_closedBall.1 hz
  have h4 := hltu a ha
  linarith

/-- `conv A ⊆ B̄(o, R*)`. -/
theorem convexHull_subset_palBall (hPal : PalCompletion) {A : Finset ℝ²} (hA : A.Nonempty) :
    convexHull ℝ (A : Set ℝ²) ⊆ Metric.closedBall (palCentre hPal A) (palRadius hPal A) := by
  obtain ⟨hAK, hconv, -, -⟩ := palBody_spec hPal hA
  exact (convexHull_min hAK hconv).trans (subset_palBall hPal hA).2

/-- **`CAPS:C3` (b).** If `x ∈ conv A` has outward unit normal `n` (`⟨y − x, n⟩ ≤ 0` on `conv A`) and `r* ≥ 1`, then
`⟨x − o, n⟩ ≥ r* − 1`, `|x − o| ≥ r* − 1` and `|x − o| ≤ R*`. -/
theorem IsMinimalOptimum.c3b (hPal : PalCompletion) {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A)
    {x nrm : ℝ²} (hx : x ∈ convexHull ℝ (A : Set ℝ²)) (hn : ‖nrm‖ = 1)
    (hnor : ∀ y ∈ convexHull ℝ (A : Set ℝ²), inner ℝ (y - x) nrm ≤ 0)
    (hr : 0 ≤ Metric.diam (A : Set ℝ²) - palRadius hPal A - 1) :
    Metric.diam (A : Set ℝ²) - palRadius hPal A - 1 ≤ inner ℝ (x - palCentre hPal A) nrm ∧
      Metric.diam (A : Set ℝ²) - palRadius hPal A - 1 ≤ dist x (palCentre hPal A) ∧
      dist x (palCentre hPal A) ≤ palRadius hPal A := by
  have hne : A.Nonempty := (core_nonempty A h.1.2.1).mono (core_subset A)
  set o := palCentre hPal A
  set c := Metric.diam (A : Set ℝ²) - palRadius hPal A - 1
  have hy : o + c • nrm ∈ convexHull ℝ (A : Set ℝ²) := by
    apply h.c3a hPal
    have e : o + c • nrm - o = c • nrm := by abel
    rw [Metric.mem_closedBall, dist_eq_norm, e, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
  have h1 := hnor _ hy
  have e2 : inner ℝ (o + c • nrm - x) nrm = c - inner ℝ (x - o) nrm := by
    have e : o + c • nrm - x = c • nrm - (x - o) := by abel
    rw [e, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
    ring
  have hin : c ≤ inner ℝ (x - o) nrm := by linarith
  have hcs : inner ℝ (x - o) nrm ≤ dist x o := by
    calc inner ℝ (x - o) nrm ≤ ‖x - o‖ * ‖nrm‖ := real_inner_le_norm _ _
      _ = dist x o := by rw [hn, mul_one, dist_eq_norm]
  exact ⟨hin, le_trans hin hcs, Metric.mem_closedBall.1 (convexHull_subset_palBall hPal hne hx)⟩

/-- `CAPS:C3` (b), the frontier form: every `x` on the frontier of `conv A` has `r* − 1 ≤ |x − o| ≤ R*`. -/
theorem IsMinimalOptimum.c3b_frontier (hPal : PalCompletion) {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A)
    {x : ℝ²} (hx : x ∈ frontier (convexHull ℝ (A : Set ℝ²))) :
    Metric.diam (A : Set ℝ²) - palRadius hPal A - 1 ≤ dist x (palCentre hPal A) ∧
      dist x (palCentre hPal A) ≤ palRadius hPal A := by
  have hne : A.Nonempty := (core_nonempty A h.1.2.1).mono (core_subset A)
  have hcl : IsClosed (convexHull ℝ (A : Set ℝ²)) := (A.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hxc : x ∈ convexHull ℝ (A : Set ℝ²) := by
    have := frontier_subset_closure hx
    rwa [hcl.closure_eq] at this
  refine ⟨?_, Metric.mem_closedBall.1 (convexHull_subset_palBall hPal hne hxc)⟩
  by_contra hlt
  push Not at hlt
  have hint : x ∈ interior (convexHull ℝ (A : Set ℝ²)) := by
    have hball : Metric.ball (palCentre hPal A) (Metric.diam (A : Set ℝ²) - palRadius hPal A - 1) ⊆
        interior (convexHull ℝ (A : Set ℝ²)) := by
      rw [← Metric.isOpen_ball.interior_eq]
      exact interior_mono (Metric.ball_subset_closedBall.trans (h.c3a hPal))
    exact hball (Metric.mem_ball.2 hlt)
  exact hx.2 hint

/-- `CAPS:C3` (b), the angle: with `r* > 1`, an outward unit normal `n` at `x ∈ conv A` makes an angle at most
`arccos((r* − 1)/R*)` with `x − o`. -/
theorem IsMinimalOptimum.c3b_angle (hPal : PalCompletion) {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A)
    {x nrm : ℝ²} (hx : x ∈ convexHull ℝ (A : Set ℝ²)) (hn : ‖nrm‖ = 1)
    (hnor : ∀ y ∈ convexHull ℝ (A : Set ℝ²), inner ℝ (y - x) nrm ≤ 0)
    (hr : 0 < Metric.diam (A : Set ℝ²) - palRadius hPal A - 1) :
    InnerProductGeometry.angle nrm (x - palCentre hPal A) ≤
      Real.arccos ((Metric.diam (A : Set ℝ²) - palRadius hPal A - 1) / palRadius hPal A) := by
  obtain ⟨h1, h2, h3⟩ := h.c3b hPal hx hn hnor hr.le
  set o := palCentre hPal A
  set c := Metric.diam (A : Set ℝ²) - palRadius hPal A - 1
  have hd : 0 < ‖x - o‖ := by
    rw [← dist_eq_norm]
    linarith
  have h3' : ‖x - o‖ ≤ palRadius hPal A := by
    rw [← dist_eq_norm]
    exact h3
  unfold InnerProductGeometry.angle
  apply Real.arccos_le_arccos
  rw [hn, one_mul, real_inner_comm]
  calc c / palRadius hPal A ≤ c / ‖x - o‖ := div_le_div_of_nonneg_left hr.le hd h3'
    _ ≤ inner ℝ (x - o) nrm / ‖x - o‖ := div_le_div_of_nonneg_right h1 hd.le

/-- `κ_D`: with `M_D = √(2D/√3)` (`Bonnesen`), an optimum with `D ≥ 2` and `D/2 − M_D − 1 > 0` has
`arccos((r* − 1)/R*) ≤ arccos((D/2 − M_D − 1)/(D/2 + M_D))`, and `r* − 1 ≥ D/2 − M_D − 1`,
`R* ≤ D/2 + M_D`. -/
theorem kappa_le (hPal : PalCompletion) (hBon : Bonnesen) {n : ℕ} {A : Finset ℝ²} (hA : IsOptimal n A)
    (hD : 2 ≤ Metric.diam (A : Set ℝ²))
    (hM : 0 < Metric.diam (A : Set ℝ²) / 2 - Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) - 1) :
    Metric.diam (A : Set ℝ²) / 2 - Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) - 1 ≤
        Metric.diam (A : Set ℝ²) - palRadius hPal A - 1 ∧
      palRadius hPal A ≤ Metric.diam (A : Set ℝ²) / 2 + Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) ∧
      Real.arccos ((Metric.diam (A : Set ℝ²) - palRadius hPal A - 1) / palRadius hPal A) ≤
        Real.arccos ((Metric.diam (A : Set ℝ²) / 2 - Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) - 1) /
          (Metric.diam (A : Set ℝ²) / 2 + Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3))) := by
  have hne : A.Nonempty := nonempty_of_diam_pos (by linarith)
  have hs0a := IsOptimal.s0a hPal hBon l4Area hA hD
  have hge := palRadius_ge hPal hne
  set D := Metric.diam (A : Set ℝ²)
  set M := Real.sqrt (2 * D / Real.sqrt 3)
  set R := palRadius hPal A
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have h1 : D / 2 - M - 1 ≤ D - R - 1 := by linarith
  have h2 : R ≤ D / 2 + M := by linarith
  refine ⟨h1, h2, Real.arccos_le_arccos ?_⟩
  have hR : 0 < R := by linarith
  have hE : 0 < D / 2 + M := by linarith
  rw [div_le_div_iff₀ hE hR]
  nlinarith [mul_le_mul_of_nonneg_left h2 hM.le, mul_le_mul_of_nonneg_right h1 hE.le]

/-- **`CAPS:C3` (b), the `κ_D` form.** (`Bonnesen`) In a minimal optimum with `D ≥ 2` and `D/2 − M_D − 1 > 0`, an
outward unit normal at a point `x` of `conv A` makes an angle at most `κ_D` with `x − o`. -/
theorem IsMinimalOptimum.c3b_kappa (hPal : PalCompletion) (hBon : Bonnesen) {n : ℕ} {A : Finset ℝ²}
    (h : IsMinimalOptimum n A) (hD : 2 ≤ Metric.diam (A : Set ℝ²))
    (hM : 0 < Metric.diam (A : Set ℝ²) / 2 - Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) - 1)
    {x nrm : ℝ²} (hx : x ∈ convexHull ℝ (A : Set ℝ²)) (hn : ‖nrm‖ = 1)
    (hnor : ∀ y ∈ convexHull ℝ (A : Set ℝ²), inner ℝ (y - x) nrm ≤ 0) :
    InnerProductGeometry.angle nrm (x - palCentre hPal A) ≤
      Real.arccos ((Metric.diam (A : Set ℝ²) / 2 - Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) - 1) /
        (Metric.diam (A : Set ℝ²) / 2 + Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3))) := by
  obtain ⟨h1, -, h3⟩ := kappa_le hPal hBon h.1 hD hM
  exact (h.c3b_angle hPal hx hn hnor (by linarith)).trans h3

/-- **`CAPS:C3` (c).** In a minimal optimum with `r* ≥ 1`, a segment inside the frontier of `conv A` has length at
most `2√(R*² − (r* − 1)²)`. -/
theorem IsMinimalOptimum.c3c (hPal : PalCompletion) {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A)
    (hr : 0 ≤ Metric.diam (A : Set ℝ²) - palRadius hPal A - 1) {p q : ℝ²}
    (hseg : segment ℝ p q ⊆ frontier (convexHull ℝ (A : Set ℝ²))) :
    dist p q ≤ 2 * Real.sqrt (palRadius hPal A ^ 2 - (Metric.diam (A : Set ℝ²) - palRadius hPal A - 1) ^ 2) := by
  have hp := (h.c3b_frontier hPal (hseg (left_mem_segment ℝ p q))).2
  have hq := (h.c3b_frontier hPal (hseg (right_mem_segment ℝ p q))).2
  have hm := (h.c3b_frontier hPal (hseg (midpoint_mem_segment p q))).1
  set o := palCentre hPal A
  set R := palRadius hPal A
  set c := Metric.diam (A : Set ℝ²) - palRadius hPal A - 1
  have h1' : dist p o ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg hp 2
  have h2' : dist q o ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg hq 2
  have h3' : c ^ 2 ≤ dist (midpoint ℝ p q) o ^ 2 := pow_le_pow_left₀ hr hm 2
  have h3 := Erdos99.dist_sq_coord p q
  rw [Erdos99.dist_sq_coord] at h1' h2' h3'
  rw [midpoint_apply, midpoint_apply] at h3'
  have key : (dist p q / 2) ^ 2 ≤ R ^ 2 - c ^ 2 := by
    rw [div_pow, h3]
    nlinarith [h1', h2', h3']
  have := le_trans (le_abs_self _) (Real.abs_le_sqrt key)
  linarith

/-- **`CAPS:C3` (c), the `L_D` form.** (`Bonnesen`) In a minimal optimum with `D ≥ 2` and `D/2 − M_D − 1 ≥ 0`, a
segment inside the frontier of `conv A` has length at most `L_D = 2√((D/2 + M_D)² − (D/2 − M_D − 1)²)`. -/
theorem IsMinimalOptimum.c3c_LD (hPal : PalCompletion) (hBon : Bonnesen) {n : ℕ} {A : Finset ℝ²}
    (h : IsMinimalOptimum n A) (hD : 2 ≤ Metric.diam (A : Set ℝ²))
    (hM : 0 ≤ Metric.diam (A : Set ℝ²) / 2 - Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) - 1)
    {p q : ℝ²} (hseg : segment ℝ p q ⊆ frontier (convexHull ℝ (A : Set ℝ²))) :
    dist p q ≤ 2 * Real.sqrt ((Metric.diam (A : Set ℝ²) / 2 + Real.sqrt (2 * Metric.diam (A : Set ℝ²) /
      Real.sqrt 3)) ^ 2 - (Metric.diam (A : Set ℝ²) / 2 - Real.sqrt (2 * Metric.diam (A : Set ℝ²) /
      Real.sqrt 3) - 1) ^ 2) := by
  have hne : A.Nonempty := nonempty_of_diam_pos (by linarith)
  have hs0a := IsOptimal.s0a hPal hBon l4Area h.1 hD
  have hge := palRadius_ge hPal hne
  have hM0 : 0 ≤ Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) := Real.sqrt_nonneg _
  have hr : 0 ≤ Metric.diam (A : Set ℝ²) - palRadius hPal A - 1 := by linarith
  have hc := h.c3c hPal hr hseg
  set D := Metric.diam (A : Set ℝ²)
  set M := Real.sqrt (2 * D / Real.sqrt 3)
  set R := palRadius hPal A
  have hR0 : 0 ≤ R := by linarith
  have h1 : R ^ 2 ≤ (D / 2 + M) ^ 2 := pow_le_pow_left₀ hR0 (by linarith) 2
  have h2 : (D / 2 - M - 1) ^ 2 ≤ (D - R - 1) ^ 2 := pow_le_pow_left₀ hM (by linarith) 2
  have hs := Real.sqrt_le_sqrt (show R ^ 2 - (D - R - 1) ^ 2 ≤ (D / 2 + M) ^ 2 - (D / 2 - M - 1) ^ 2 by linarith)
  linarith

/- ### C4: caps are slivers over short chords -/

/-- The coordinate lemma of `CAPS:C4`: for orthonormal `e`, `f` and `α, β ≥ 0` with `α + β ≤ π`, the unit vectors
`−sin α·e + cos α·f` and `sin β·e + cos β·f` make the angle `α + β`. -/
theorem c4_normals {e f : ℝ²} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 0) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ Real.pi) :
    ‖(-Real.sin a) • e + Real.cos a • f‖ = 1 ∧ ‖Real.sin b • e + Real.cos b • f‖ = 1 ∧
      InnerProductGeometry.angle ((-Real.sin a) • e + Real.cos a • f) (Real.sin b • e + Real.cos b • f) = a + b := by
  have hfe : inner ℝ f e = 0 := by
    rw [real_inner_comm]
    exact hef
  have hee : inner ℝ e e = 1 := by
    rw [real_inner_self_eq_norm_sq, he]
    norm_num
  have hff : inner ℝ f f = 1 := by
    rw [real_inner_self_eq_norm_sq, hf]
    norm_num
  have key : ∀ p q r s : ℝ, inner ℝ (p • e + q • f) (r • e + s • f) = p * r + q * s := by
    intro p q r s
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hee, hff, hef, hfe]
    ring
  have hn : ∀ p q : ℝ, p ^ 2 + q ^ 2 = 1 → ‖p • e + q • f‖ = 1 := by
    intro p q hpq
    have h1 := key p q p q
    rw [real_inner_self_eq_norm_sq] at h1
    have h2 : ‖p • e + q • f‖ ^ 2 = 1 := by
      rw [h1]
      nlinarith [hpq]
    have h3 := norm_nonneg (p • e + q • f)
    nlinarith [h2, h3]
  have hna : ‖(-Real.sin a) • e + Real.cos a • f‖ = 1 :=
    hn _ _ (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq a)
  have hnb : ‖Real.sin b • e + Real.cos b • f‖ = 1 := hn _ _ (Real.sin_sq_add_cos_sq b)
  refine ⟨hna, hnb, ?_⟩
  unfold InnerProductGeometry.angle
  rw [key, hna, hnb, mul_one, div_one,
    show -Real.sin a * Real.sin b + Real.cos a * Real.cos b = Real.cos (a + b) by rw [Real.cos_add]; ring]
  exact Real.arccos_cos (by linarith) hab

/-- Two vectors of length at least `c > 0` make an angle at most `2 arcsin(min(1, |x − y|/(2c)))`, from
`|x − y|² ≥ 2|x||y|(1 − cos θ) = 4|x||y| sin²(θ/2)`. -/
theorem angle_le_two_arcsin {x y : ℝ²} {c : ℝ} (hc : 0 < c) (hx : c ≤ ‖x‖) (hy : c ≤ ‖y‖) :
    InnerProductGeometry.angle x y ≤ 2 * Real.arcsin (min 1 (‖x - y‖ / (2 * c))) := by
  have hθ0 := InnerProductGeometry.angle_nonneg x y
  have hθπ := InnerProductGeometry.angle_le_pi x y
  have hcos := InnerProductGeometry.cos_angle_mul_norm_mul_norm x y
  have hsub := norm_sub_sq_real x y
  generalize InnerProductGeometry.angle x y = θ at hθ0 hθπ hcos ⊢
  have hhalf : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have e1 := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at e1
    have e2 := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  have hin : inner ℝ x y = (1 - 2 * Real.sin (θ / 2) ^ 2) * (‖x‖ * ‖y‖) := by
    rw [← hcos, hhalf]
  have hs0 : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs1 : Real.sin (θ / 2) ≤ 1 := Real.sin_le_one _
  have hxy : c * c ≤ ‖x‖ * ‖y‖ := mul_le_mul hx hy hc.le (by linarith)
  have key : (2 * c * Real.sin (θ / 2)) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [hsub, hin]
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_le_mul_of_nonneg_right hxy (sq_nonneg (Real.sin (θ / 2)))]
  have key2 : 2 * c * Real.sin (θ / 2) ≤ ‖x - y‖ :=
    (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 key
  have hsle : Real.sin (θ / 2) ≤ min 1 (‖x - y‖ / (2 * c)) := by
    refine le_min hs1 ?_
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hmin0 : 0 ≤ min 1 (‖x - y‖ / (2 * c)) := le_min zero_le_one (by positivity)
  have harc : θ / 2 ≤ Real.arcsin (min 1 (‖x - y‖ / (2 * c))) :=
    (Real.le_arcsin_iff_sin_le ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith, min_le_left _ _⟩).2 hsle
  linarith

/-- **`CAPS:C4`.** In a minimal optimum with `r* > 1`, outward unit normals `n` at `t` and `n′` at `t′` (points of
`conv A`) make an angle at most `2 arccos((r* − 1)/R*) + 2 arcsin(min(1, |t − t′|/(2(r* − 1))))`. -/
theorem IsMinimalOptimum.c4 (hPal : PalCompletion) {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A)
    (hr : 0 < Metric.diam (A : Set ℝ²) - palRadius hPal A - 1) {t t' nrm nrm' : ℝ²}
    (ht : t ∈ convexHull ℝ (A : Set ℝ²)) (ht' : t' ∈ convexHull ℝ (A : Set ℝ²)) (hn : ‖nrm‖ = 1)
    (hn' : ‖nrm'‖ = 1) (hnor : ∀ y ∈ convexHull ℝ (A : Set ℝ²), inner ℝ (y - t) nrm ≤ 0)
    (hnor' : ∀ y ∈ convexHull ℝ (A : Set ℝ²), inner ℝ (y - t') nrm' ≤ 0) :
    InnerProductGeometry.angle nrm nrm' ≤
      2 * Real.arccos ((Metric.diam (A : Set ℝ²) - palRadius hPal A - 1) / palRadius hPal A) +
        2 * Real.arcsin (min 1 (dist t t' / (2 * (Metric.diam (A : Set ℝ²) - palRadius hPal A - 1)))) := by
  have hA1 := h.c3b_angle hPal ht hn hnor hr
  have hA2 := h.c3b_angle hPal ht' hn' hnor' hr
  have hb1 := (h.c3b hPal ht hn hnor hr.le).2.1
  have hb2 := (h.c3b hPal ht' hn' hnor' hr.le).2.1
  rw [dist_eq_norm] at hb1 hb2
  have hT := InnerProductGeometry.angle_le_angle_add_angle nrm (t - palCentre hPal A) nrm'
  have hT2 := InnerProductGeometry.angle_le_angle_add_angle (t - palCentre hPal A) (t' - palCentre hPal A) nrm'
  have hθ := angle_le_two_arcsin hr hb1 hb2
  rw [show t - palCentre hPal A - (t' - palCentre hPal A) = t - t' by abel, ← dist_eq_norm] at hθ
  rw [InnerProductGeometry.angle_comm (t' - palCentre hPal A) nrm'] at hT2
  linarith

/-- **`CAPS:C4` for a cap.** (`Bonnesen`) In a minimal optimum with `D ≥ 2` and `D/2 − M_D − 1 > 0`: let `e` be the
unit chord direction and `f` the unit normal to the chord on the cap's side, and let the outward unit normals at the
chord ends `t`, `t′` be those of the cap's end edges, `−sin α·e + cos α·f` and `sin β·e + cos β·f` (`α, β ≥ 0`,
`α + β ≤ π`). Then `α + β ≤ 2κ_D + 2 arcsin(min(1, |t − t′|/(2(D/2 − M_D − 1))))`. -/
theorem IsMinimalOptimum.c4_cap (hPal : PalCompletion) (hBon : Bonnesen) {n : ℕ} {A : Finset ℝ²}
    (h : IsMinimalOptimum n A) (hD : 2 ≤ Metric.diam (A : Set ℝ²))
    (hM : 0 < Metric.diam (A : Set ℝ²) / 2 - Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) - 1)
    {t t' e f : ℝ²} (ht : t ∈ convexHull ℝ (A : Set ℝ²)) (ht' : t' ∈ convexHull ℝ (A : Set ℝ²))
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ Real.pi)
    (hnor : ∀ y ∈ convexHull ℝ (A : Set ℝ²), inner ℝ (y - t) ((-Real.sin a) • e + Real.cos a • f) ≤ 0)
    (hnor' : ∀ y ∈ convexHull ℝ (A : Set ℝ²), inner ℝ (y - t') (Real.sin b • e + Real.cos b • f) ≤ 0) :
    a + b ≤ 2 * Real.arccos ((Metric.diam (A : Set ℝ²) / 2 -
        Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) - 1) /
        (Metric.diam (A : Set ℝ²) / 2 + Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3))) +
      2 * Real.arcsin (min 1 (dist t t' / (2 * (Metric.diam (A : Set ℝ²) / 2 -
        Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) - 1)))) := by
  obtain ⟨hna, hnb, hang⟩ := c4_normals he hf hef ha hb hab
  obtain ⟨h1, -, h3⟩ := kappa_le hPal hBon h.1 hD hM
  have hr : 0 < Metric.diam (A : Set ℝ²) - palRadius hPal A - 1 := by linarith
  have hc4 := h.c4 hPal hr ht ht' hna hnb hnor hnor'
  rw [hang] at hc4
  have hdiv : dist t t' / (2 * (Metric.diam (A : Set ℝ²) - palRadius hPal A - 1)) ≤
      dist t t' / (2 * (Metric.diam (A : Set ℝ²) / 2 -
        Real.sqrt (2 * Metric.diam (A : Set ℝ²) / Real.sqrt 3) - 1)) :=
    div_le_div_of_nonneg_left dist_nonneg (by linarith) (by linarith)
  have hasin := Real.arcsin_le_arcsin (min_le_min_left 1 hdiv)
  linarith

/-- **`CAPS:C4`, the height.** A cap point `(x, y)` of `CAPS:C2` (b) (`α, β ∈ (0, π/2)`) with `α + β ≤ σ̄ < π` lies
within height `H = (ℓ/2) tan(σ̄/2)` of the chord. -/
theorem c4_height {a b ℓ x y s : ℝ} (ha0 : 0 < a) (ha : a < Real.pi / 2) (hb0 : 0 < b) (hb : b < Real.pi / 2)
    (hy : 0 ≤ y) (hya : y ≤ x * Real.tan a) (hyb : y ≤ (ℓ - x) * Real.tan b) (hs : a + b ≤ s)
    (hsπ : s < Real.pi) :
    y ≤ ℓ / 2 * Real.tan (s / 2) := by
  obtain ⟨-, -, hℓ⟩ := c2_core ha0 ha hb0 hb hy hya hyb
  obtain ⟨h1, h2, -⟩ := c2b ha0 ha hb0 hb hy hya hyb
  have htan : Real.tan ((a + b) / 2) ≤ Real.tan (s / 2) :=
    Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)
  have := mul_le_mul_of_nonneg_left htan (by linarith : (0 : ℝ) ≤ ℓ / 2)
  linarith

end Erdos99Lean
