module

public import Erdos99Lean.NF
public import Erdos99Lean.Hinge

@[expose] public section

/-!
# Erdős 99 in Lean, Lean catch-up push LC2: `G2:Lemma 13 (a)–(c)`, parts (b) and (c)

Workspace file `data/erdos-99/lean/Erdos99Lean/Lemma13.lean` (Lean push LC2, 2026-12-11).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

This file uses the Factory Droid chain (`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`, Apache-2.0,
vendored unchanged in `data/erdos-99/lean/vendor/factory/`) only through `E99.Skeleton.inner_eq_coord` (the dot product
of the plane in coordinates) and through the earlier files it imports (`NF.lean`, `Hinge.lean`: `rot90`). Mathlib's
`EuclideanGeometry.angle_le_angle_add_angle` (the triangle inequality for angles) is used for the second half of (b).
What is ours: the statements below and their proofs, which follow the write-up's (`g2/G2.md` §14.1): (b) by expanding
`|s − w|² ≤ D² = |t − w|²`; (c) by the angle bound of (b) and the 60° separation of unit neighbours.

## Rows proposed (the registry holds the reviewed verdict)

* `G2:Lemma 13 (a)–(c)`, parts (b) and (c). Part (a) is push 1's `IsNormalForm.mem_diamPoints_iff_extremePoint_component`
  (`NF.lean`), restated here in the bundle `IsNormalForm.lemma13`. Which class each clause holds in:
  * (b), both sentences but the last bound: every finite set `A`, at a point `t` with a partner `w ∈ A`
    (`dist t w = diam A > 0`); no minimum distance, no normal form, no optimality.
  * (b)'s last bound `≤ π − β`, and (c)'s first sentence (at most three unit neighbours, in a closed arc of length
    `π − β`): every finite set of minimum distance at least 1 (`hsep`) with `diam A > 0`, at a diametral point.
  * (c)'s last sentence (a core point with at most two unit neighbours is diametral): every finite set **in normal
    form** (`IsNormalForm`, `Bridge.lean`). It is the contrapositive of `P:Proposition 5(b)`'s count
    (`IsNormalForm.three_le_unitDegree`, `NF.lean`). It is not stated for every optimum: the registry row's note
    records three saved KKT sets where it fails, all of them failing a normal-form certificate.
  * The bundle `IsNormalForm.lemma13` states (a), (b), (c) together in the write-up's setting: an optimal set in
    normal form (G2.md §14.1: a normal-form optimum, `D > 1`; the bundle needs only `D ≥ 1`, which an optimal set
    has).

## Words

* `D = diam A`; a **diametral point** `t` is a point of `A` with a **partner** `w ∈ A`, `dist t w = D`
  (`diamPoints`, `Defs.lean`); a **unit neighbour** of `t` is a `u ∈ A` with `dist t u = 1`.
* `betaD D = 2 arcsin(1/(2D))`: the write-up's `β` (G2.md §14.1, line `β := 2 arcsin(1/(2D))`), defined exactly so.
* `∠ s t w` is Mathlib's unoriented angle at `t` (`EuclideanGeometry.angle`), the angle between `s − t` and `w − t`,
  in `[0, π]`; `InnerProductGeometry.angle x y` is the same for two vectors.
* A **closed arc of length `π − β`** of directions is written as a unit vector `c` (its centre) with every direction
  within angle `(π − β)/2` of `c`.

Exists: the partner `w`: the hypotheses `hw`, `htw` (for `t ∈ diamPoints A`, `mem_diamPoints` gives one).
Exists: the arc's centre `c`: the conclusion supplies it.
Exists: the angle between two vectors: always defined (Mathlib's convention puts `π/2` at a zero vector).

Named hypotheses (`lean/WORKING_RULES.md` rule 14): none; every input is in Lean.

## Theorems, in plain words

* `half_sq_le_inner_of_dist_le`: if `|s − w| ≤ |t − w|` then `⟨s − t, w − t⟩ ≥ |s − t|²/2` (any three points).
* `lemma13b_inner`: **(b), first form.** If `w ∈ A` is a partner of `t`, every `s ∈ A` has
  `⟨s − t, w − t⟩ ≥ |s − t|²/2`.
* `lemma13b_angle`: **(b), angle form.** With `D > 0`: `∠ s t w ≤ π/2 − arcsin(|s − t|/(2D))` for every `s ∈ A`.
* `lemma13b_angle_pair`: **(b), second sentence.** With `D > 0`: for `s₁, s₂ ∈ A`,
  `∠ s₁ t s₂ ≤ π − arcsin(|s₁ − t|/(2D)) − arcsin(|s₂ − t|/(2D))` (the write-up asks `s₁, s₂ ∈ A ∖ {t}`; not needed).
* `lemma13b_le_pi_sub_beta`: **(b), last bound.** With minimum distance at least 1, `t ∈ A` and `D > 0`: for
  `s₁, s₂ ∈ A ∖ {t}`, `∠ s₁ t s₂ ≤ π − β`.
* `lemma13c_arc`: **(c), the arc.** At a point with a partner (`D > 0`), the directions `u − t` of the unit neighbours
  lie in a closed arc of length `π − β`: some unit vector `c` has `angle (u − t) c ≤ (π − β)/2` for each of them.
* `inner_eq_frame`: the plane's dot product in the orthonormal frame `n`, `rot90 n` (`‖n‖ = 1`).
* `inner_le_half_of_unit`: two distinct unit neighbours `u, u′` of `t` in a set of minimum distance at least 1 have
  `⟨u − t, u′ − t⟩ ≤ 1/2` (their directions differ by at least `π/3`).
* `lemma13c_card`: **(c), the count.** At a point `t ∈ A` with a partner, in a set of minimum distance at least 1 with
  `D > 0`, `t` has at most three unit neighbours (`unitDegree A t ≤ 3`).
* `IsNormalForm.diamPoint_of_unitDegree_le_two`: **(c), last sentence, in normal form.** A core point with at most two
  unit neighbours is diametral.
* `IsNormalForm.lemma13`: **the bundle** for an optimal set in normal form: (a) for every component `K` of the unit
  graph on the core; (b)'s two bounds and `π − β`; (c)'s count, arc and last sentence.

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/-- The write-up's `β = 2 arcsin(1/(2D))` (`g2/G2.md` §14.1). -/
noncomputable def betaD (D : ℝ) : ℝ := 2 * Real.arcsin (1 / (2 * D))

/- ### (b) -/

/-- If `|s − w| ≤ |t − w|` then `⟨s − t, w − t⟩ ≥ |s − t|²/2`. -/
theorem half_sq_le_inner_of_dist_le {s t w : ℝ²} (h : dist s w ≤ dist t w) :
    ‖s - t‖ ^ 2 / 2 ≤ inner ℝ (s - t) (w - t) := by
  have h2 : dist s w ^ 2 ≤ dist t w ^ 2 := pow_le_pow_left₀ dist_nonneg h 2
  rw [dist_eq_norm, dist_eq_norm] at h2
  have e1 : s - w = (s - t) - (w - t) := by abel
  have e2 : t - w = -(w - t) := by abel
  rw [e1, e2, norm_neg, norm_sub_sq_real] at h2
  linarith

/-- **`G2:Lemma 13 (a)–(c)` (b), first form.** If `w ∈ A` is a partner of `t` (`dist t w = diam A`), every
`s ∈ A` satisfies `⟨s − t, w − t⟩ ≥ |s − t|²/2`. -/
theorem lemma13b_inner {A : Finset ℝ²} {s t w : ℝ²} (hs : s ∈ A) (hw : w ∈ A)
    (htw : dist t w = Metric.diam (A : Set ℝ²)) :
    ‖s - t‖ ^ 2 / 2 ≤ inner ℝ (s - t) (w - t) :=
  half_sq_le_inner_of_dist_le (by rw [htw]; exact dist_le_diam A s w hs hw)

/-- **`G2:Lemma 13 (a)–(c)` (b), angle form.** If `w ∈ A` is a partner of `t` and `D = diam A > 0`, every `s ∈ A`
has `∠ s t w ≤ π/2 − arcsin(|s − t|/(2D))`. -/
theorem lemma13b_angle {A : Finset ℝ²} {s t w : ℝ²} (hs : s ∈ A) (hw : w ∈ A)
    (htw : dist t w = Metric.diam (A : Set ℝ²)) (hD : 0 < Metric.diam (A : Set ℝ²)) :
    ∠ s t w ≤ Real.pi / 2 - Real.arcsin (dist s t / (2 * Metric.diam (A : Set ℝ²))) := by
  have key := lemma13b_inner hs hw htw
  set D := Metric.diam (A : Set ℝ²)
  have hwt : ‖w - t‖ = D := by rw [← dist_eq_norm, dist_comm]; exact htw
  rw [← Real.arccos_eq_pi_div_two_sub_arcsin]
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  apply Real.arccos_le_arccos
  rw [vsub_eq_sub, vsub_eq_sub, hwt, dist_eq_norm]
  rcases eq_or_lt_of_le (norm_nonneg (s - t)) with h0 | hpos
  · rw [← h0]
    simp
  · rw [div_le_div_iff₀ (by linarith) (mul_pos hpos hD)]
    have h1 := mul_le_mul_of_nonneg_right key hD.le
    nlinarith

/-- **`G2:Lemma 13 (a)–(c)` (b), second sentence.** If `w ∈ A` is a partner of `t` and `D > 0`, then for
`s₁, s₂ ∈ A`, `∠ s₁ t s₂ ≤ π − arcsin(|s₁ − t|/(2D)) − arcsin(|s₂ − t|/(2D))`. -/
theorem lemma13b_angle_pair {A : Finset ℝ²} {s₁ s₂ t w : ℝ²} (hs₁ : s₁ ∈ A) (hs₂ : s₂ ∈ A)
    (hw : w ∈ A) (htw : dist t w = Metric.diam (A : Set ℝ²)) (hD : 0 < Metric.diam (A : Set ℝ²)) :
    ∠ s₁ t s₂ ≤ Real.pi - Real.arcsin (dist s₁ t / (2 * Metric.diam (A : Set ℝ²))) -
      Real.arcsin (dist s₂ t / (2 * Metric.diam (A : Set ℝ²))) := by
  have h1 := lemma13b_angle hs₁ hw htw hD
  have h2 := lemma13b_angle hs₂ hw htw hD
  have h3 := EuclideanGeometry.angle_le_angle_add_angle t s₁ w s₂
  rw [EuclideanGeometry.angle_comm w t s₂] at h3
  linarith

/-- **`G2:Lemma 13 (a)–(c)` (b), the bound `π − β`.** In a set of minimum distance at least 1, if `w ∈ A` is a
partner of `t ∈ A` and `D > 0`, then `∠ s₁ t s₂ ≤ π − β` for all `s₁, s₂ ∈ A ∖ {t}`. -/
theorem lemma13b_le_pi_sub_beta {A : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    {s₁ s₂ t w : ℝ²} (hs₁ : s₁ ∈ A.erase t) (hs₂ : s₂ ∈ A.erase t) (ht : t ∈ A) (hw : w ∈ A)
    (htw : dist t w = Metric.diam (A : Set ℝ²)) (hD : 0 < Metric.diam (A : Set ℝ²)) :
    ∠ s₁ t s₂ ≤ Real.pi - betaD (Metric.diam (A : Set ℝ²)) := by
  obtain ⟨hne₁, hA₁⟩ := Finset.mem_erase.1 hs₁
  obtain ⟨hne₂, hA₂⟩ := Finset.mem_erase.1 hs₂
  have h := lemma13b_angle_pair hA₁ hA₂ hw htw hD
  set D := Metric.diam (A : Set ℝ²)
  have hmono : ∀ s ∈ A, s ≠ t → Real.arcsin (1 / (2 * D)) ≤ Real.arcsin (dist s t / (2 * D)) := by
    intro s hs hst
    apply Real.arcsin_le_arcsin
    exact div_le_div_of_nonneg_right (hsep s hs t ht hst) (by linarith)
  have e1 := hmono s₁ hA₁ hne₁
  have e2 := hmono s₂ hA₂ hne₂
  unfold betaD
  linarith

/- ### (c) -/

/-- **`G2:Lemma 13 (a)–(c)` (c), the arc.** If `w ∈ A` is a partner of `t` and `D > 0`, the directions of the unit
neighbours of `t` lie in a closed arc of length `π − β`: there is a unit vector `c` with
`angle (u − t) c ≤ (π − β)/2` for every unit neighbour `u` of `t`. -/
theorem lemma13c_arc {A : Finset ℝ²} {t w : ℝ²} (hw : w ∈ A)
    (htw : dist t w = Metric.diam (A : Set ℝ²)) (hD : 0 < Metric.diam (A : Set ℝ²)) :
    ∃ c : ℝ², ‖c‖ = 1 ∧ ∀ u ∈ A, dist t u = 1 →
      InnerProductGeometry.angle (u - t) c ≤ (Real.pi - betaD (Metric.diam (A : Set ℝ²))) / 2 := by
  set D := Metric.diam (A : Set ℝ²) with hDdef
  have hwt : ‖w - t‖ = D := by rw [← dist_eq_norm, dist_comm]; exact htw
  refine ⟨(1 / D) • (w - t), ?_, ?_⟩
  · rw [norm_smul, hwt, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hD)]
    exact one_div_mul_cancel hD.ne'
  · intro u hu htu
    rw [InnerProductGeometry.angle_smul_right_of_pos _ _ (one_div_pos.2 hD)]
    have h := lemma13b_angle hu hw htw hD
    rw [← hDdef] at h
    have hut : dist u t = 1 := by rw [dist_comm]; exact htu
    rw [hut] at h
    unfold EuclideanGeometry.angle at h
    rw [vsub_eq_sub, vsub_eq_sub] at h
    unfold betaD
    linarith

/-- The plane's dot product in the orthonormal frame `n`, `rot90 n`, for `‖n‖ = 1`. -/
theorem inner_eq_frame {n : ℝ²} (hn : ‖n‖ = 1) (d d' : ℝ²) :
    inner ℝ d d' = inner ℝ d n * inner ℝ d' n + inner ℝ d (rot90 n) * inner ℝ d' (rot90 n) := by
  have h1 : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  rw [E99.Skeleton.inner_eq_coord] at h1
  simp only [E99.Skeleton.inner_eq_coord, rot90_apply_zero, rot90_apply_one]
  linear_combination (-(d 0 * d' 0 + d 1 * d' 1)) * h1

/-- Two distinct unit neighbours `u, u′` of `t` in a set of minimum distance at least 1 have
`⟨u − t, u′ − t⟩ ≤ 1/2`. -/
theorem inner_le_half_of_unit {A : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    {t u u' : ℝ²} (hu : u ∈ A) (hu' : u' ∈ A) (huu' : u ≠ u') (htu : dist t u = 1)
    (htu' : dist t u' = 1) : inner ℝ (u - t) (u' - t) ≤ 1 / 2 := by
  have h1 : ‖u - t‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact htu
  have h2 : ‖u' - t‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact htu'
  have h3 : 1 ≤ ‖(u - t) - (u' - t)‖ := by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
    exact hsep u hu u' hu' huu'
  have h4 : 1 ≤ ‖(u - t) - (u' - t)‖ ^ 2 := by nlinarith
  rw [norm_sub_sq_real, h1, h2] at h4
  linarith

/-- **`G2:Lemma 13 (a)–(c)` (c), the count.** In a set of minimum distance at least 1 with `D = diam A > 0`, a
point `t ∈ A` with a partner `w ∈ A` has at most three unit neighbours. -/
theorem lemma13c_card {A : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {t w : ℝ²}
    (hw : w ∈ A) (htw : dist t w = Metric.diam (A : Set ℝ²)) (hD : 0 < Metric.diam (A : Set ℝ²)) :
    unitDegree A t ≤ 3 := by
  set D := Metric.diam (A : Set ℝ²)
  have hwt : ‖w - t‖ = D := by rw [← dist_eq_norm, dist_comm]; exact htw
  set n : ℝ² := (1 / D) • (w - t) with hndef
  have hn : ‖n‖ = 1 := by
    rw [hndef, norm_smul, hwt, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hD)]
    exact one_div_mul_cancel hD.ne'
  set N := A.filter (fun q => dist t q = 1) with hNdef
  have hmemN : ∀ u, u ∈ N ↔ u ∈ A ∧ dist t u = 1 := fun u => Finset.mem_filter
  -- the two coordinates of a unit direction in the frame `n`, `rot90 n`
  have ha : ∀ u ∈ N, 1 / (2 * D) ≤ inner ℝ (u - t) n := by
    intro u huN
    obtain ⟨hu, htu⟩ := (hmemN u).1 huN
    have key := lemma13b_inner hu hw htw
    have hut : ‖u - t‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact htu
    rw [hut] at key
    rw [hndef, real_inner_smul_right]
    have e : 1 / (2 * D) = (1 / D) * (1 / 2) := by rw [one_div_mul_one_div, mul_comm D 2]
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (one_div_pos.2 hD).le
  have hab : ∀ u ∈ N, inner ℝ (u - t) n ^ 2 + inner ℝ (u - t) (rot90 n) ^ 2 = 1 := by
    intro u huN
    obtain ⟨-, htu⟩ := (hmemN u).1 huN
    have hut : ‖u - t‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact htu
    have e := inner_eq_frame hn (u - t) (u - t)
    rw [real_inner_self_eq_norm_sq, hut] at e
    nlinarith
  have hpos2 : 0 < 1 / (2 * D) := one_div_pos.2 (by linarith)
  have hb1 : ∀ u ∈ N, -1 < inner ℝ (u - t) (rot90 n) ∧ inner ℝ (u - t) (rot90 n) < 1 := by
    intro u huN
    have h1 := ha u huN
    have h2 := hab u huN
    have ha0 : 0 < inner ℝ (u - t) n := lt_of_lt_of_le hpos2 h1
    have h3 : inner ℝ (u - t) (rot90 n) ^ 2 < 1 := by nlinarith [mul_pos ha0 ha0]
    exact abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).1 h3)
  -- the angle `φ u` of the direction `u − t` from `n`
  set φ : ℝ² → ℝ := fun u => Real.arcsin (inner ℝ (u - t) (rot90 n)) with hφdef
  have hcos : ∀ u ∈ N, Real.cos (φ u) = inner ℝ (u - t) n := by
    intro u huN
    simp only [hφdef]
    rw [Real.cos_arcsin]
    have h2 := hab u huN
    have e : 1 - inner ℝ (u - t) (rot90 n) ^ 2 = inner ℝ (u - t) n ^ 2 := by linarith
    rw [e, Real.sqrt_sq (le_trans hpos2.le (ha u huN))]
  have hsin : ∀ u ∈ N, Real.sin (φ u) = inner ℝ (u - t) (rot90 n) := by
    intro u huN
    simp only [hφdef]
    exact Real.sin_arcsin (hb1 u huN).1.le (hb1 u huN).2.le
  have hrange : ∀ u ∈ N, -(Real.pi / 2) < φ u ∧ φ u < Real.pi / 2 := by
    intro u huN
    simp only [hφdef]
    exact ⟨Real.neg_pi_div_two_lt_arcsin.2 (hb1 u huN).1, Real.arcsin_lt_pi_div_two.2 (hb1 u huN).2⟩
  -- two distinct unit neighbours: their angles differ by at least `π/3`
  have hgap : ∀ u ∈ N, ∀ u' ∈ N, u ≠ u' → Real.pi / 3 ≤ |φ u - φ u'| := by
    intro u huN u' hu'N huu'
    obtain ⟨hu, htu⟩ := (hmemN u).1 huN
    obtain ⟨hu', htu'⟩ := (hmemN u').1 hu'N
    have hle := inner_le_half_of_unit hsep hu hu' huu' htu htu'
    have hc : Real.cos (φ u - φ u') = inner ℝ (u - t) (u' - t) := by
      rw [Real.cos_sub, hcos u huN, hcos u' hu'N, hsin u huN, hsin u' hu'N]
      exact (inner_eq_frame hn (u - t) (u' - t)).symm
    by_contra hlt
    push Not at hlt
    have hlt2 : Real.cos (Real.pi / 3) < Real.cos (|φ u - φ u'|) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hlt
    rw [Real.cos_abs, hc, Real.cos_pi_div_three] at hlt2
    linarith
  -- pigeonhole: the boxes `⌊(φ u + π/2)/(π/3)⌋ ∈ {0, 1, 2}`
  by_contra hgt
  push Not at hgt
  have hcard : (Finset.Ico (0 : ℤ) 3).card < N.card := by
    have h3 : (Finset.Ico (0 : ℤ) 3).card = 3 := by simp
    rw [h3]
    unfold unitDegree at hgt
    rw [← hNdef] at hgt
    exact hgt
  have hpi3 : 0 < Real.pi / 3 := by positivity
  set box : ℝ² → ℤ := fun u => ⌊(φ u + Real.pi / 2) / (Real.pi / 3)⌋ with hboxdef
  have hmaps : Set.MapsTo box (N : Set ℝ²) (Finset.Ico (0 : ℤ) 3 : Set ℤ) := by
    intro u huN
    have huN' : u ∈ N := Finset.mem_coe.1 huN
    obtain ⟨hlo, hhi⟩ := hrange u huN'
    rw [Finset.coe_Ico, Set.mem_Ico]
    simp only [hboxdef]
    constructor
    · apply Int.floor_nonneg.2
      apply div_nonneg _ hpi3.le
      linarith
    · apply Int.floor_lt.2
      rw [div_lt_iff₀ hpi3]
      push_cast
      linarith
  obtain ⟨u, huN, u', hu'N, huu', hbox⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hlt1 : |(φ u + Real.pi / 2) / (Real.pi / 3) - (φ u' + Real.pi / 2) / (Real.pi / 3)| < 1 :=
    Int.abs_sub_lt_one_of_floor_eq_floor hbox
  have e : (φ u + Real.pi / 2) / (Real.pi / 3) - (φ u' + Real.pi / 2) / (Real.pi / 3) =
      (φ u - φ u') / (Real.pi / 3) := by ring
  rw [e, abs_div, abs_of_pos hpi3, div_lt_one hpi3] at hlt1
  have := hgap u huN u' hu'N huu'
  linarith

/-- **`G2:Lemma 13 (a)–(c)` (c), last sentence, in normal form.** In a set in normal form, a core point with at most
two unit neighbours is diametral. -/
theorem IsNormalForm.diamPoint_of_unitDegree_le_two {A : Finset ℝ²} (hA : IsNormalForm A) {p : ℝ²}
    (hp : p ∈ core A) (hdeg : unitDegree A p ≤ 2) : p ∈ diamPoints A := by
  by_contra hpd
  have h3 := hA.three_le_unitDegree p hp hpd
  omega

/-- **`G2:Lemma 13 (a)–(c)`, the bundle**, in the write-up's setting: `A` an optimal set in normal form, `D = diam A`.
(a) for every component `K` of the unit graph on the core; (b) at every diametral point `t` with partner `w`, the inner
product bound, the angle bound and `∠ s₁ t s₂ ≤ π − β` on `A ∖ {t}`; (c) at every diametral point, at most three unit
neighbours, their directions in a closed arc of length `π − β`; and every core point with at most two unit neighbours
is diametral. -/
theorem IsNormalForm.lemma13 {n : ℕ} {A : Finset ℝ²} (hopt : IsOptimal n A) (hA : IsNormalForm A) :
    (∀ x t : ℝ², t ∈ unitComponent A x →
      (t ∈ diamPoints A ↔ t ∈ Set.extremePoints ℝ (convexHull ℝ (unitComponent A x : Set ℝ²)))) ∧
    (∀ t ∈ A, ∀ w ∈ A, dist t w = Metric.diam (A : Set ℝ²) →
      (∀ s ∈ A, ‖s - t‖ ^ 2 / 2 ≤ inner ℝ (s - t) (w - t)) ∧
      (∀ s ∈ A, ∠ s t w ≤ Real.pi / 2 - Real.arcsin (dist s t / (2 * Metric.diam (A : Set ℝ²)))) ∧
      (∀ s₁ ∈ A.erase t, ∀ s₂ ∈ A.erase t, ∠ s₁ t s₂ ≤ Real.pi - betaD (Metric.diam (A : Set ℝ²)))) ∧
    (∀ t ∈ diamPoints A, unitDegree A t ≤ 3 ∧
      ∃ c : ℝ², ‖c‖ = 1 ∧ ∀ u ∈ A, dist t u = 1 →
        InnerProductGeometry.angle (u - t) c ≤ (Real.pi - betaD (Metric.diam (A : Set ℝ²))) / 2) ∧
    (∀ p ∈ core A, unitDegree A p ≤ 2 → p ∈ diamPoints A) := by
  have hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q := hopt.2.1.1
  have hD : 0 < Metric.diam (A : Set ℝ²) := lt_of_lt_of_le zero_lt_one (one_le_diam A hopt.2.1)
  refine ⟨fun x t ht => hA.mem_diamPoints_iff_extremePoint_component x t ht, ?_, ?_,
    fun p hp hdeg => hA.diamPoint_of_unitDegree_le_two hp hdeg⟩
  · intro t ht w hw htw
    exact ⟨fun s hs => lemma13b_inner hs hw htw, fun s hs => lemma13b_angle hs hw htw hD,
      fun s₁ hs₁ s₂ hs₂ => lemma13b_le_pi_sub_beta hsep hs₁ hs₂ ht hw htw hD⟩
  · intro t ht
    obtain ⟨-, w, hw, htw⟩ := (mem_diamPoints A t).1 ht
    exact ⟨lemma13c_card hsep hw htw hD, lemma13c_arc hw htw hD⟩

end Erdos99Lean
