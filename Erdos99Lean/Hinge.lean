module

public import Erdos99Lean.Bridge

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3 push 12: the hinge lemma for lex-minimal optima (one cut)

Workspace file `data/erdos-99/lean/Erdos99Lean/Hinge.lean` (stage 3, push 12, 2026-12-05).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

The hinge remark is referee sk50's sketch (`data/erdos-99/scratch/g2/review/pc/sk50_notes.md` §2,
NOT REVIEWED). This file uses two theorems of the Factory Droid chain
(`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`, Apache-2.0), vendored unchanged in
`data/erdos-99/lean/vendor/factory/`: `E99.ContactMinimal.perturbation_strong`
(`SkeletonChain/ContactMinimal.lean`, the strong form of their perturbation lemma: on a
contact-minimal set, a velocity that does not shorten any unit pair to first order and, on every
diametral pair, is equal at both ends or strictly shortening, is equal at the two ends of every unit
pair), and `E99.Skeleton.inner_eq_coord` (`SkeletonChain/SkeletonEHyp.lean`). Contact-minimal is
our lex-minimal (`isLexMinimalOptimum_iff_isContactMinimal`, `Bridge.lean`). The Factory's
`E99.ContactMinimal.exists_crossing_unit_pair` is the closest statement to step 1 (for
contact-minimal sets); it is not used here. What is ours: the definitions below, step 1 for every
set in normal form, the flex, and the hinge statement.

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `SCOPE_PC:PCR: referee sk50's hinge remark` (NOT REVIEWED): its ribbon-free core, for one cut:
  `IsLexMinimalOptimum.hinge`. The ribbon setting (the rungs of a through ribbon are one oriented
  vector and the ribbon is a cut: `G2:Lemma 3 (i),(ii)`, `DEFECTS:D4` (a)) is prose and is NOT
  here: the theorem takes the cut as its hypotheses `hcut` and `hrung`. The closed-cone form of the
  remark is NOT here either (see `HINGE.md`).
* `G2:Lemma 4` (iv) (NOT REVIEWED), for one cut, for every set in normal form:
  `IsNormalForm.exists_diam_cross`.
* `G2:Lemma 2` (NOT REVIEWED), for one cut, for every finite set whose distinct points are at least
  1 apart: `exists_flex`, `exists_flex_image`.

## Definitions, in plain words

* `rot90 u`: the vector `u` turned a quarter turn counterclockwise, `(x, y) ↦ (-y, x)` (the
  brief's `perp u`, the prose's `Ju`).
* `cutVel H c`: the velocity field equal to `c` on `H` and to `0` elsewhere.
* `cutMove H e`: the map that moves every point of `H` by the vector `e` and fixes every other
  point (with `e = w - u` it is the prose's `f_w`).
* `flexSlack D p q`: how far the rung vector may turn before the pair `p, q` changes kind (see
  `flexSlack_pos`).

## The cut hypotheses (one place, used by every main theorem)

`H ⊆ A` and a vector `u` with
* `hcut`: every unit pair `p ∈ H`, `q ∈ A`, `q ∉ H` has `p - q = u` (every unit pair leaving `H`
  is the same vector `u`, as the rungs of a through ribbon are, with `H` one side of it);
* `hrung`: at least one such unit pair exists.

## Theorems, in plain words

* `rot90_apply_zero`, `rot90_apply_one`: the coordinates of `rot90 u` are `-u 1` and `u 0`.
* `inner_rot90_self`: `⟨u, rot90 u⟩ = 0`.
* `rot90_ne_zero`: `rot90 u ≠ 0` when `u ≠ 0`.
* `cutVel_of_mem`, `cutVel_of_not_mem`, `cutMove_of_mem`, `cutMove_of_not_mem`: the values.
* `cutVel_inner_unit`: under `hcut`, if `⟨u, c⟩ = 0` then the field `v = cutVel H c` has
  `⟨p - q, v p - v q⟩ = 0` on every unit pair `p, q` of `A`.
* `exists_rung_ne`: under `hcut` and `hrung`, `u ≠ 0`, and some rung `p ∈ H`, `q ∈ A \ H` has
  `dist p q = 1` and `p - q = u`.
* `IsNormalForm.exists_diam_cross` (**step 1**, `G2:Lemma 4` (iv) for one cut): if `A` is in normal
  form and `H ⊆ A`, `u` satisfy `hcut` and `hrung`, some diametral pair `(t, t')` of `A` has
  `t ∈ H` and `t' ∉ H`.
* `dist_cutMove_cases`: after the move, a pair with `p ∈ H`, `q ∉ H` is `‖p - q + e‖` apart, a pair
  with `p ∉ H`, `q ∈ H` is `‖q - p + e‖` apart, and a pair on one side keeps its distance.
* `flexSlack_pos`: the slack `flexSlack D p q` of a pair at distance at least 1 is positive (the
  slack is the smaller of `1` for a unit pair or `dist p q - 1` for another pair, and of
  `D - dist p q` for a pair below `D` or `1` for another pair).
* `flex_cross`: one crossing pair: if `‖w‖ = 1`, `dist p q = 1` forces `p - q = u`, and
  `dist w u` is below the pair's slack, then `‖p - q + (w - u)‖ ≥ 1`, it equals 1
  exactly when `dist p q = 1`, and it stays below `D` when `dist p q < D`.
* `exists_flex` (**step 2**, `G2:Lemma 2` for one cut): if every two distinct points of `A` are at
  least 1 apart and `H ⊆ A`, `u` satisfy `hcut`, there is `δ > 0` such that for every unit vector
  `w` with `dist w u < δ` the map `f = cutMove H (w - u)` (a) is injective on `A`; (b) keeps any
  two distinct points of `A` at least 1 apart; (c) makes `p, q` unit after the move exactly when
  they were unit before; (d) keeps every pair below the diameter of `A` below it; (e) keeps the
  distance of every pair inside `H` or inside `A \ H` (in particular every such diametral pair).
* `unitPairs_image_of_iff`, `numUnitPairs_image_of_iff`: for any map `f` injective on `A` that
  makes `p, q` unit exactly when they were, the ordered unit pairs of `f(A)` are exactly the
  images of those of `A` (a bijection), so `f(A)` has as many unit pairs as `A`.
* `exists_flex_image` (**step 2**, as sets): under the hypotheses of `exists_flex`, for every unit
  `w` close enough to `u` the set `f(A)` has as many points as `A`, its distinct points are at
  least 1 apart, its ordered unit pairs are the images of those of `A` (so as many), every pair of
  `A` below the diameter stays below it, and every pair inside `H` or inside `A \ H` keeps its
  distance.
* `IsLexMinimalOptimum.hinge_core`: in a lex-minimal optimum, under the cut hypotheses, there is no
  nonzero `σ` with `σ ⟨t - t', rot90 u⟩ < 0` for every diametral pair `t ∈ H`, `t' ∈ A \ H`.
* `IsLexMinimalOptimum.hinge` (**step 3**, the hinge lemma): in a lex-minimal optimum `A`, under
  the cut hypotheses, some diametral pair `(t, t')` with `t ∈ H`, `t' ∈ A`, `t' ∉ H` has
  `⟨t - t', rot90 u⟩ ≥ 0`, and some (possibly the same) has `⟨t - t', rot90 u⟩ ≤ 0`: the crossing
  diametral vectors are not all strictly on one side of the line `ℝ·u`.

## The proof of the hinge, and how it differs from the sketch

The sketch rotates the rung vector (`w = cos θ·u + sin θ·Ju`), so that the moved set keeps every
unit pair and has fewer diametral pairs. Here the Factory's strong perturbation lemma does that
work at first order: the field `v = σ·Ju` on `H`, `0` elsewhere, is `0` to first order on every
unit pair (the rungs are `u ⊥ Ju`; the others do not cross) and strictly shortens every crossing
diametral pair if `σ ⟨t - t', Ju⟩ < 0` on all of them; the lemma then forces `v` equal at the two
ends of a rung, that is `σ·Ju = 0`, false. The boundary case `D = 1` (`n = 2`, the rungs are
diametral) needs no separate argument: a rung would be a crossing diametral pair with
`⟨u, Ju⟩ = 0`, so the assumption of the contradiction already fails on it.

Dialect: the site checker's (`context/checker-rules.md`), except for the import of `Bridge.lean`
(stage 3 is private). Names of the Factory are always written in full; nothing of theirs is opened.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### 1. The quarter turn, the cut velocity and the cut move -/

/-- `u` turned a quarter turn counterclockwise: `(x, y) ↦ (-y, x)`. -/
noncomputable def rot90 (u : ℝ²) : ℝ² := WithLp.toLp 2 ![-u 1, u 0]

theorem rot90_apply_zero (u : ℝ²) : rot90 u 0 = -u 1 := by simp [rot90]

theorem rot90_apply_one (u : ℝ²) : rot90 u 1 = u 0 := by simp [rot90]

theorem inner_rot90_self (u : ℝ²) : inner ℝ u (rot90 u) = 0 := by
  rw [E99.Skeleton.inner_eq_coord, rot90_apply_zero, rot90_apply_one]
  ring

theorem rot90_ne_zero {u : ℝ²} (hu : u ≠ 0) : rot90 u ≠ 0 := by
  intro h
  apply hu
  have h0 : rot90 u 0 = 0 := by rw [h]; simp
  have h1 : rot90 u 1 = 0 := by rw [h]; simp
  rw [rot90_apply_zero, neg_eq_zero] at h0
  rw [rot90_apply_one] at h1
  ext i
  fin_cases i
  · simpa using h1
  · simpa using h0

/-- The velocity field equal to `c` on `H` and to `0` elsewhere. -/
noncomputable def cutVel (H : Finset ℝ²) (c : ℝ²) (x : ℝ²) : ℝ² := if x ∈ H then c else 0

theorem cutVel_of_mem {H : Finset ℝ²} {c x : ℝ²} (h : x ∈ H) : cutVel H c x = c := if_pos h

theorem cutVel_of_not_mem {H : Finset ℝ²} {c x : ℝ²} (h : x ∉ H) : cutVel H c x = 0 := if_neg h

/-- The map that moves every point of `H` by `e` and fixes every other point. -/
noncomputable def cutMove (H : Finset ℝ²) (e : ℝ²) (x : ℝ²) : ℝ² := if x ∈ H then x + e else x

theorem cutMove_of_mem {H : Finset ℝ²} {e x : ℝ²} (h : x ∈ H) : cutMove H e x = x + e := if_pos h

theorem cutMove_of_not_mem {H : Finset ℝ²} {e x : ℝ²} (h : x ∉ H) : cutMove H e x = x :=
  if_neg h

/-- Under `hcut`, a cut velocity with `⟨u, c⟩ = 0` is zero to first order on every unit pair. -/
theorem cutVel_inner_unit {A H : Finset ℝ²} {u c : ℝ²}
    (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u) (hc : inner ℝ u c = 0) :
    ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → inner ℝ (p - q) (cutVel H c p - cutVel H c q) = 0 := by
  intro p hp q hq hpq
  by_cases hpH : p ∈ H <;> by_cases hqH : q ∈ H
  · rw [cutVel_of_mem hpH, cutVel_of_mem hqH, sub_self, inner_zero_right]
  · rw [cutVel_of_mem hpH, cutVel_of_not_mem hqH, sub_zero, hcut p hpH q hq hqH hpq, hc]
  · have h := hcut q hqH p hp hpH (by rw [dist_comm]; exact hpq)
    have h' : p - q = -u := by rw [← h, neg_sub]
    rw [cutVel_of_not_mem hpH, cutVel_of_mem hqH, zero_sub, h', inner_neg_neg, hc]
  · rw [cutVel_of_not_mem hpH, cutVel_of_not_mem hqH, sub_self, inner_zero_right]

/-- Under `hcut` and `hrung`, the vector `u` is not zero and a rung realizes it. -/
theorem exists_rung_ne {A H : Finset ℝ²} {u : ℝ²}
    (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) :
    u ≠ 0 ∧ ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1 ∧ p - q = u := by
  obtain ⟨p, hp, q, hq, hqH, hpq⟩ := hrung
  have hu : p - q = u := hcut p hp q hq hqH hpq
  refine ⟨?_, p, hp, q, hq, hqH, hpq, hu⟩
  intro h0
  rw [h0, sub_eq_zero] at hu
  rw [hu, dist_self] at hpq
  exact zero_ne_one hpq

/- ### 2. Step 1: in normal form, some diametral pair crosses the cut -/

/-- **Step 1** (`G2:Lemma 4` (iv) for one cut). In a set in normal form, if every unit pair leaving
`H` is the same vector `u` and one exists, some diametral pair has one end in `H` and the other in
`A \ H`. -/
theorem IsNormalForm.exists_diam_cross {A H : Finset ℝ²} (hA : IsNormalForm A) (hHA : H ⊆ A)
    {u : ℝ²} (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) :
    ∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set ℝ²) := by
  by_contra hno
  push Not at hno
  obtain ⟨hu0, p, hp, q, hq, hqH, hpq, -⟩ := exists_rung_ne hcut hrung
  have hunit : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 →
      0 ≤ inner ℝ (x - y) (cutVel H (rot90 u) x - cutVel H (rot90 u) y) :=
    fun x hx y hy hxy => (cutVel_inner_unit hcut (inner_rot90_self u) x hx y hy hxy).ge
  have hdiam : ∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set ℝ²) →
      cutVel H (rot90 u) x = cutVel H (rot90 u) y := by
    intro x hx y hy hxy
    by_cases hxH : x ∈ H <;> by_cases hyH : y ∈ H
    · rw [cutVel_of_mem hxH, cutVel_of_mem hyH]
    · exact (hno x hxH y hy hyH hxy).elim
    · exact (hno y hyH x hx hxH (by rw [dist_comm]; exact hxy)).elim
    · rw [cutVel_of_not_mem hxH, cutVel_of_not_mem hyH]
  have key := hA (cutVel H (rot90 u)) hunit hdiam p (hHA hp) q hq hpq
  rw [cutVel_of_mem hp, cutVel_of_not_mem hqH] at key
  exact rot90_ne_zero hu0 key

/- ### 3. Step 2: the flex of one cut -/

/-- The three kinds of pairs under the cut move. -/
theorem dist_cutMove_cases (H : Finset ℝ²) (e p q : ℝ²) :
    (p ∈ H ∧ q ∉ H ∧ dist (cutMove H e p) (cutMove H e q) = ‖p - q + e‖) ∨
    (p ∉ H ∧ q ∈ H ∧ dist (cutMove H e p) (cutMove H e q) = ‖q - p + e‖) ∨
    ((p ∈ H ↔ q ∈ H) ∧ dist (cutMove H e p) (cutMove H e q) = dist p q) := by
  by_cases hp : p ∈ H <;> by_cases hq : q ∈ H
  · right; right
    refine ⟨iff_of_true hp hq, ?_⟩
    rw [cutMove_of_mem hp, cutMove_of_mem hq, dist_add_right]
  · left
    refine ⟨hp, hq, ?_⟩
    rw [cutMove_of_mem hp, cutMove_of_not_mem hq, dist_eq_norm]
    congr 1
    abel
  · right; left
    refine ⟨hp, hq, ?_⟩
    rw [cutMove_of_not_mem hp, cutMove_of_mem hq, dist_comm, dist_eq_norm]
    congr 1
    abel
  · right; right
    refine ⟨iff_of_false hp hq, ?_⟩
    rw [cutMove_of_not_mem hp, cutMove_of_not_mem hq]

/-- The slack of a crossing pair `p, q` against a diameter `D`: the smaller of `1` (unit pair) or
`dist p q - 1` (other pair) and of `D - dist p q` (pair below `D`) or `1` (other pair). -/
noncomputable def flexSlack (D : ℝ) (p q : ℝ²) : ℝ :=
  min (if dist p q = 1 then 1 else dist p q - 1) (if dist p q < D then D - dist p q else 1)

/-- The slack of a pair at distance at least 1 is positive. -/
theorem flexSlack_pos (D : ℝ) {p q : ℝ²} (h1 : 1 ≤ dist p q) : 0 < flexSlack D p q := by
  unfold flexSlack
  apply lt_min
  · by_cases h : dist p q = 1
    · rw [if_pos h]
      norm_num
    · rw [if_neg h]
      have : 1 < dist p q := lt_of_le_of_ne h1 (Ne.symm h)
      linarith
  · by_cases h : dist p q < D
    · rw [if_pos h]
      linarith
    · rw [if_neg h]
      norm_num

/-- One crossing pair under a small turn of the rung vector. -/
theorem flex_cross {u w p q : ℝ²} {D : ℝ} (hw : ‖w‖ = 1) (hunit : dist p q = 1 → p - q = u)
    (hsmall : dist w u < flexSlack D p q) :
    1 ≤ ‖p - q + (w - u)‖ ∧ (‖p - q + (w - u)‖ = 1 ↔ dist p q = 1) ∧
      (dist p q < D → ‖p - q + (w - u)‖ < D) := by
  have he : ‖w - u‖ = dist w u := (dist_eq_norm w u).symm
  have hup : ‖p - q + (w - u)‖ ≤ dist p q + dist w u := by
    rw [dist_eq_norm p q, ← he]
    exact norm_add_le _ _
  have hlo : dist p q - dist w u ≤ ‖p - q + (w - u)‖ := by
    have h := norm_sub_le (p - q + (w - u)) (w - u)
    rw [add_sub_cancel_right, he, ← dist_eq_norm p q] at h
    linarith
  unfold flexSlack at hsmall
  obtain ⟨hs1, hs2⟩ := lt_min_iff.1 hsmall
  by_cases h1 : dist p q = 1
  · have hw' : p - q + (w - u) = w := by rw [hunit h1]; abel
    rw [hw', hw]
    refine ⟨le_refl _, iff_of_true rfl h1, fun hD => ?_⟩
    rw [h1] at hD
    exact hD
  · rw [if_neg h1] at hs1
    have hgt : 1 < ‖p - q + (w - u)‖ := by linarith
    refine ⟨hgt.le, iff_of_false (ne_of_gt hgt) h1, fun hD => ?_⟩
    rw [if_pos hD] at hs2
    linarith

/-- **Step 2** (`G2:Lemma 2` for one cut). If the distinct points of `A` are at least 1 apart and
every unit pair leaving `H ⊆ A` is the vector `u`, then for every unit vector `w` close enough to
`u`, moving `H` by `w - u` is injective on `A`, keeps distinct points at least 1 apart, keeps the
unit pairs exactly, keeps every pair below the diameter below it, and keeps the distance of every
pair inside `H` or inside `A \ H`. -/
theorem exists_flex {A H : Finset ℝ²} (hHA : H ⊆ A) {u : ℝ²}
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u) :
    ∃ δ > 0, ∀ w : ℝ², ‖w‖ = 1 → dist w u < δ →
      Set.InjOn (cutMove H (w - u)) (A : Set ℝ²) ∧
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist (cutMove H (w - u) p) (cutMove H (w - u) q)) ∧
      (∀ p ∈ A, ∀ q ∈ A,
        dist (cutMove H (w - u) p) (cutMove H (w - u) q) = 1 ↔ dist p q = 1) ∧
      (∀ p ∈ A, ∀ q ∈ A, dist p q < Metric.diam (A : Set ℝ²) →
        dist (cutMove H (w - u) p) (cutMove H (w - u) q) < Metric.diam (A : Set ℝ²)) ∧
      (∀ p ∈ A, ∀ q ∈ A, (p ∈ H ↔ q ∈ H) →
        dist (cutMove H (w - u) p) (cutMove H (w - u) q) = dist p q) := by
  set D := Metric.diam (A : Set ℝ²)
  have hne : ∀ p ∈ H, ∀ q, q ∉ H → p ≠ q := fun p hp q hqH h => hqH (h ▸ hp)
  have hgpos : ∀ z ∈ H ×ˢ (A \ H), 0 < flexSlack D z.1 z.2 := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_product.1 hz
    obtain ⟨hz2A, hz2H⟩ := Finset.mem_sdiff.1 hz2
    exact flexSlack_pos D (hsep z.1 (hHA hz1) z.2 hz2A (hne z.1 hz1 z.2 hz2H))
  set S : Finset ℝ := insert (1 : ℝ) ((H ×ˢ (A \ H)).image (fun z => flexSlack D z.1 z.2))
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hSne, ?_, ?_⟩
  · show 0 < S.min' hSne
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with h | h
    · rw [h]
      norm_num
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact hgpos z hz
  intro w hw hwu
  have hcross : ∀ p ∈ H, ∀ q ∈ A, q ∉ H →
      1 ≤ ‖p - q + (w - u)‖ ∧ (‖p - q + (w - u)‖ = 1 ↔ dist p q = 1) ∧
        (dist p q < D → ‖p - q + (w - u)‖ < D) := by
    intro p hp q hq hqH
    have hmem : (p, q) ∈ H ×ˢ (A \ H) := Finset.mem_product.2 ⟨hp, Finset.mem_sdiff.2 ⟨hq, hqH⟩⟩
    have hle : S.min' hSne ≤ flexSlack D p q :=
      Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem (fun z : ℝ² × ℝ² => flexSlack D z.1 z.2) hmem))
    exact flex_cross hw (hcut p hp q hq hqH) (lt_of_lt_of_le hwu hle)
  have hsep' : ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
      1 ≤ dist (cutMove H (w - u) p) (cutMove H (w - u) q) := by
    intro p hp q hq hne
    rcases dist_cutMove_cases H (w - u) p q with ⟨hpH, hqH, h⟩ | ⟨hpH, hqH, h⟩ | ⟨_, h⟩
    · rw [h]
      exact (hcross p hpH q hq hqH).1
    · rw [h]
      exact (hcross q hqH p hp hpH).1
    · rw [h]
      exact hsep p hp q hq hne
  refine ⟨?_, hsep', ?_, ?_, ?_⟩
  · intro p hp q hq hfpq
    by_contra hne
    have h := hsep' p hp q hq hne
    rw [hfpq, dist_self] at h
    linarith
  · intro p hp q hq
    rcases dist_cutMove_cases H (w - u) p q with ⟨hpH, hqH, h⟩ | ⟨hpH, hqH, h⟩ | ⟨_, h⟩
    · rw [h]
      exact (hcross p hpH q hq hqH).2.1
    · rw [h, dist_comm p q]
      exact (hcross q hqH p hp hpH).2.1
    · rw [h]
  · intro p hp q hq hpq
    rcases dist_cutMove_cases H (w - u) p q with ⟨hpH, hqH, h⟩ | ⟨hpH, hqH, h⟩ | ⟨_, h⟩
    · rw [h]
      exact (hcross p hpH q hq hqH).2.2 hpq
    · rw [h]
      exact (hcross q hqH p hp hpH).2.2 (by rw [dist_comm]; exact hpq)
    · rw [h]
      exact hpq
  · intro p hp q hq hside
    rcases dist_cutMove_cases H (w - u) p q with ⟨hpH, hqH, _⟩ | ⟨hpH, hqH, _⟩ | ⟨_, h⟩
    · exact (hqH (hside.1 hpH)).elim
    · exact (hpH (hside.2 hqH)).elim
    · exact h

/-- For a map that makes two points of `A` unit exactly when they were, the ordered unit pairs of
`f(A)` are the images of those of `A`. -/
theorem unitPairs_image_of_iff {A : Finset ℝ²} {f : ℝ² → ℝ²}
    (hiff : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = 1 ↔ dist p q = 1) :
    unitPairs (A.image f) = (unitPairs A).image (Prod.map f f) := by
  ext ⟨x, y⟩
  rw [mem_unitPairs]
  constructor
  · rintro ⟨hx, hy, h⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_image.2 ⟨(p, q), (mem_unitPairs A p q).2 ⟨hp, hq, (hiff p hp q hq).1 h⟩, rfl⟩
  · intro hm
    obtain ⟨⟨p, q⟩, hpq, he⟩ := Finset.mem_image.1 hm
    obtain ⟨hp, hq, h⟩ := (mem_unitPairs A p q).1 hpq
    simp only [Prod.map_apply, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨Finset.mem_image_of_mem f hp, Finset.mem_image_of_mem f hq, (hiff p hp q hq).2 h⟩

/-- Such a map keeps the number of ordered unit pairs. -/
theorem numUnitPairs_image_of_iff {A : Finset ℝ²} {f : ℝ² → ℝ²}
    (hinj : Set.InjOn f (A : Set ℝ²))
    (hiff : ∀ p ∈ A, ∀ q ∈ A, dist (f p) (f q) = 1 ↔ dist p q = 1) :
    numUnitPairs (A.image f) = numUnitPairs A := by
  unfold numUnitPairs
  rw [unitPairs_image_of_iff hiff]
  apply Finset.card_image_of_injOn
  rintro ⟨p, q⟩ hpq ⟨p', q'⟩ hpq' he
  obtain ⟨hp, hq, -⟩ := (mem_unitPairs A p q).1 (Finset.mem_coe.1 hpq)
  obtain ⟨hp', hq', -⟩ := (mem_unitPairs A p' q').1 (Finset.mem_coe.1 hpq')
  simp only [Prod.map_apply, Prod.mk.injEq] at he
  rw [hinj (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hp') he.1,
    hinj (Finset.mem_coe.2 hq) (Finset.mem_coe.2 hq') he.2]

/-- **Step 2, as sets.** For every unit vector `w` close enough to `u`, the moved set `f(A)` has as
many points as `A`, its distinct points are at least 1 apart, its ordered unit pairs are the images
of those of `A` (so as many), every pair below the diameter stays below it, and every pair inside
`H` or inside `A \ H` keeps its distance. -/
theorem exists_flex_image {A H : Finset ℝ²} (hHA : H ⊆ A) {u : ℝ²}
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u) :
    ∃ δ > 0, ∀ w : ℝ², ‖w‖ = 1 → dist w u < δ →
      (A.image (cutMove H (w - u))).card = A.card ∧
      (∀ x ∈ A.image (cutMove H (w - u)), ∀ y ∈ A.image (cutMove H (w - u)), x ≠ y →
        1 ≤ dist x y) ∧
      unitPairs (A.image (cutMove H (w - u))) =
        (unitPairs A).image (Prod.map (cutMove H (w - u)) (cutMove H (w - u))) ∧
      numUnitPairs (A.image (cutMove H (w - u))) = numUnitPairs A ∧
      (∀ p ∈ A, ∀ q ∈ A, dist p q < Metric.diam (A : Set ℝ²) →
        dist (cutMove H (w - u) p) (cutMove H (w - u) q) < Metric.diam (A : Set ℝ²)) ∧
      (∀ p ∈ A, ∀ q ∈ A, (p ∈ H ↔ q ∈ H) →
        dist (cutMove H (w - u) p) (cutMove H (w - u) q) = dist p q) := by
  obtain ⟨δ, hδ, h⟩ := exists_flex hHA hsep hcut
  refine ⟨δ, hδ, fun w hw hwu => ?_⟩
  obtain ⟨hinj, hsep', hiff, hlt, hside⟩ := h w hw hwu
  refine ⟨Finset.card_image_of_injOn hinj, ?_, unitPairs_image_of_iff hiff,
    numUnitPairs_image_of_iff hinj hiff, hlt, hside⟩
  intro x hx y hy hxy
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
  exact hsep' p hp q hq (fun h => hxy (by rw [h]))

/- ### 4. Step 3: the hinge lemma -/

/-- The engine of the hinge: in a lex-minimal optimum, under the cut hypotheses, no nonzero `σ`
has `σ ⟨t - t', rot90 u⟩ < 0` on every diametral pair `t ∈ H`, `t' ∈ A \ H`. -/
theorem IsLexMinimalOptimum.hinge_core {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A)
    {H : Finset ℝ²} (hHA : H ⊆ A) {u : ℝ²}
    (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) (σ : ℝ) (hσ : σ ≠ 0) :
    ¬ ∀ t ∈ H, ∀ t' ∈ A, t' ∉ H → dist t t' = Metric.diam (A : Set ℝ²) →
        σ * inner ℝ (t - t') (rot90 u) < 0 := by
  intro hall
  have hc := (isLexMinimalOptimum_iff_isContactMinimal n A).1 hA
  obtain ⟨hu0, p, hp, q, hq, hqH, hpq, -⟩ := exists_rung_ne hcut hrung
  have hcu : inner ℝ u (σ • rot90 u) = 0 := by
    rw [inner_smul_right, inner_rot90_self, mul_zero]
  have hunit : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 →
      0 ≤ inner ℝ (x - y) (cutVel H (σ • rot90 u) x - cutVel H (σ • rot90 u) y) :=
    fun x hx y hy hxy => (cutVel_inner_unit hcut hcu x hx y hy hxy).ge
  have hdiam : ∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set ℝ²) →
      cutVel H (σ • rot90 u) x = cutVel H (σ • rot90 u) y ∨
        inner ℝ (x - y) (cutVel H (σ • rot90 u) x - cutVel H (σ • rot90 u) y) < 0 := by
    intro x hx y hy hxy
    by_cases hxH : x ∈ H <;> by_cases hyH : y ∈ H
    · left
      rw [cutVel_of_mem hxH, cutVel_of_mem hyH]
    · right
      have h := hall x hxH y hy hyH hxy
      rw [cutVel_of_mem hxH, cutVel_of_not_mem hyH, sub_zero, inner_smul_right]
      exact h
    · right
      have h := hall y hyH x hx hxH (by rw [dist_comm]; exact hxy)
      rw [cutVel_of_not_mem hxH, cutVel_of_mem hyH, zero_sub, inner_neg_right, inner_smul_right,
        ← neg_sub y x, inner_neg_left, mul_neg, neg_neg]
      exact h
    · left
      rw [cutVel_of_not_mem hxH, cutVel_of_not_mem hyH]
  have key := (E99.ContactMinimal.perturbation_strong hc (cutVel H (σ • rot90 u)) hunit
    hdiam).1 p (hHA hp) q hq hpq
  rw [cutVel_of_mem hp, cutVel_of_not_mem hqH] at key
  exact smul_ne_zero hσ (rot90_ne_zero hu0) key

/-- **Step 3, the hinge lemma** (ribbon-free core of referee sk50's hinge remark). In a lex-minimal
optimum `A`, if every unit pair leaving `H ⊆ A` is the same vector `u` and one exists, then some
diametral pair `(t, t')` with `t ∈ H` and `t' ∈ A \ H` has `⟨t - t', rot90 u⟩ ≥ 0`, and some
(possibly the same) has `⟨t - t', rot90 u⟩ ≤ 0`: the crossing diametral vectors are not all strictly
on one side of the line `ℝ·u`. The ribbon setting (the rungs of a through ribbon are one vector and
the ribbon is a cut) is prose, not part of this statement. -/
theorem IsLexMinimalOptimum.hinge {n : ℕ} {A : Finset ℝ²} (hA : IsLexMinimalOptimum n A)
    {H : Finset ℝ²} (hHA : H ⊆ A) {u : ℝ²}
    (hcut : ∀ p ∈ H, ∀ q ∈ A, q ∉ H → dist p q = 1 → p - q = u)
    (hrung : ∃ p ∈ H, ∃ q ∈ A, q ∉ H ∧ dist p q = 1) :
    (∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set ℝ²) ∧
        0 ≤ inner ℝ (t - t') (rot90 u)) ∧
    (∃ t ∈ H, ∃ t' ∈ A, t' ∉ H ∧ dist t t' = Metric.diam (A : Set ℝ²) ∧
        inner ℝ (t - t') (rot90 u) ≤ 0) := by
  constructor
  · by_contra hno
    push Not at hno
    apply hA.hinge_core hHA hcut hrung 1 one_ne_zero
    intro t ht t' ht' ht'H hd
    rw [one_mul]
    exact hno t ht t' ht' ht'H hd
  · by_contra hno
    push Not at hno
    apply hA.hinge_core hHA hcut hrung (-1) (by norm_num)
    intro t ht t' ht' ht'H hd
    have h := hno t ht t' ht' ht'H hd
    linarith

end Erdos99Lean
