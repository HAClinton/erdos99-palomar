module

public import Erdos99Lean.PocketApex

@[expose] public section

/-!
# Erdős 99 in Lean, Lean catch-up push LC3 (item 4b): `BAYS:B3(a)`'s triangle `Δ_i = conv{t_i, t_{i+1}, z_i}`

Workspace file `data/erdos-99/lean/Erdos99Lean/PocketDelta.lean` (Lean push LC3, 2026-12-11).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

The statement is the write-up's (`g3/BAYS.md`, Theorem B3 (a): `Q_i ⊆ Δ_i := (closed inner side of ℓ_i) ∩ H⁻ ∩ H⁺, a
triangle with base e_i, base angles θ_i^± < π/2 and apex angle ψ_i := π − θ_i⁻ − θ_i⁺ > 0`); the proof is ours. It uses
LC2's `IsLexMinimalOptimum.b3a` (`PocketTriangle.lean`: the pocket lies in the three closed half-planes, and the
angles) and `IsLexMinimalOptimum.b3d` (`PocketApex.lean`: the apex `z`), `det2_eq_zero_of_mem_segment`, `det2_eq`
and `det2_cramer` (our earlier files, never edited), and the Factory chain's `Erdos99.det2` (vendored, Apache-2.0).
Asked for by the main session after referee sk153's M6 (`scratch/g3/review/lean-lc2b/sk153/sk153_notes.md`), whose
exact-point check `sk153_delta.py` is evidence for the same clause, not a proof.

## Rows proposed (the registry holds the reviewed verdict)

* `BAYS:B3(a)`, its triangle clause (LC2's note: not stated): with LC2's `b3a`, COVERS the row
  (`IsLexMinimalOptimum.b3a_triangle`): in `b3a`'s setting, the intersection `Δ` of the closed inner side of the edge
  `[t_i, t_{i+1}]` of `conv T` with `H⁻` and `H⁺` is exactly `conv{t_i, t_{i+1}, z_i}`, `z_i` the apex of `b3d`; its
  base angles are `θ⁻` at `t_i` and `θ⁺` at `t_{i+1}`, its apex angle `π − θ⁻ − θ⁺`; and the pocket lies in it.

## Words

`b3a`'s setting: `v = t_i`, `w = t_{i+1}`, `wm = w⁻`, `wp = w⁺`, `θm = θ⁻`, `θp = θ⁺`. The closed inner side of the
edge is `{y : det2(w − v, y − v) ≥ 0}` (the side of `conv T`, `IsEdgeT`), `H⁻ = {y : det2(w⁻ − v, y − v) ≤ 0}` (the
closed half-plane bounded by `L⁻` holding `w`, `b3a`), `H⁺ = {y : det2(w⁺ − w, y − w) ≥ 0}` (bounded by `L⁺`, holding
`v`). Angles are Mathlib's unoriented angles; every point named lies on the closed inner side (referee sk153's M2: the
predicates agree with `BAYS` §B1's turning angles there).

Exists: the apex `z`: LC2's `b3d` (Hopf and Pannwitz), its first two clauses.

Named hypotheses (`lean/WORKING_RULES.md` rule 14): none.

## Theorems, in plain words

* `det2_affine`: `det2(u, a·y₁ + b·y₂ − p) = a·det2(u, y₁ − p) + b·det2(u, y₂ − p)` when `a + b = 1`.
* `halfplanes_eq_convexHull`: if `z − v = t(w⁻ − v)` with `t > 0`, `z − w = s(w⁺ − w)` with `s ≥ 0`,
  `det2(w − v, w⁻ − v) > 0` and `det2(w⁺ − w, v − w) > 0`, the three closed half-planes cut out exactly
  `conv{v, w, z}`.
* `IsLexMinimalOptimum.b3a_triangle`: **`BAYS:B3(a)`'s triangle.** In `b3a`'s setting there is a point `z` on both
  segments `[t_i, w⁻]` and `[t_{i+1}, w⁺]` (the apex) with `Δ = conv{t_i, t_{i+1}, z}`, `∠ t_{i+1} t_i z = θ⁻`,
  `∠ t_i t_{i+1} z = θ⁺`, `∠ t_i z t_{i+1} = π − θ⁻ − θ⁺`, and every point of the pocket in `Δ`.

Dialect: the site checker's (`context/checker-rules.md`); the Lean catch-up is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

theorem det2_affine (u p y1 y2 : ℝ²) {a b : ℝ} (hab : a + b = 1) :
    Erdos99.det2 u (a • y1 + b • y2 - p) = a * Erdos99.det2 u (y1 - p) + b * Erdos99.det2 u (y2 - p) := by
  simp only [det2_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (u 0 * p 1 - u 1 * p 0) * hab

/-- Three closed half-planes cut out the triangle `conv{v, w, z}`. -/
theorem halfplanes_eq_convexHull {v w z wm wp : ℝ²} {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s)
    (hzv : z - v = t • (wm - v)) (hzw : z - w = s • (wp - w))
    (hm : 0 < Erdos99.det2 (w - v) (wm - v)) (hp : 0 < Erdos99.det2 (wp - w) (v - w)) :
    {y : ℝ² | 0 ≤ Erdos99.det2 (w - v) (y - v) ∧ Erdos99.det2 (wm - v) (y - v) ≤ 0 ∧
      0 ≤ Erdos99.det2 (wp - w) (y - w)} = convexHull ℝ ({v, w, z} : Set ℝ²) := by
  have hz0 : z 0 - v 0 = t * (wm 0 - v 0) := by
    have := congrArg (fun p : ℝ² => p 0) hzv
    simpa only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using this
  have hz1 : z 1 - v 1 = t * (wm 1 - v 1) := by
    have := congrArg (fun p : ℝ² => p 1) hzv
    simpa only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using this
  have hw0 : z 0 - w 0 = s * (wp 0 - w 0) := by
    have := congrArg (fun p : ℝ² => p 0) hzw
    simpa only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using this
  have hw1 : z 1 - w 1 = s * (wp 1 - w 1) := by
    have := congrArg (fun p : ℝ² => p 1) hzw
    simpa only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using this
  rw [det2_eq] at hm hp
  simp only [PiLp.sub_apply] at hm hp
  ext y
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨d, hd⟩ : ∃ d, d = Erdos99.det2 (w - v) (z - v) := ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P, P = Erdos99.det2 (y - v) (z - v) := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = Erdos99.det2 (w - v) (y - v) := ⟨_, rfl⟩
    rw [det2_eq] at h1 h2 h3
    simp only [PiLp.sub_apply] at h1 h2 h3
    have hdv : d = t * ((w 0 - v 0) * (wm 1 - v 1) - (w 1 - v 1) * (wm 0 - v 0)) := by
      rw [hd, det2_eq]
      simp only [PiLp.sub_apply]
      rw [hz0, hz1]
      ring
    have hdpos : 0 < d := by
      rw [hdv]
      exact mul_pos ht hm
    have hP0 : 0 ≤ P := by
      have e : P = t * (-((wm 0 - v 0) * (y 1 - v 1) - (wm 1 - v 1) * (y 0 - v 0))) := by
        rw [hP, det2_eq]
        simp only [PiLp.sub_apply]
        rw [hz0, hz1]
        ring
      rw [e]
      exact mul_nonneg ht.le (by linarith)
    have hQ0 : 0 ≤ Q := by
      rw [hQ, det2_eq]
      simp only [PiLp.sub_apply]
      exact h1
    have hR0 : 0 ≤ d - P - Q := by
      have e : d - P - Q = s * ((wp 0 - w 0) * (y 1 - w 1) - (wp 1 - w 1) * (y 0 - w 0)) := by
        have e1 : d - P - Q = (z 0 - w 0) * (y 1 - w 1) - (z 1 - w 1) * (y 0 - w 0) := by
          rw [hd, hP, hQ]
          simp only [det2_eq, PiLp.sub_apply]
          ring
        rw [e1, hw0, hw1]
        ring
      rw [e]
      exact mul_nonneg hs h3
    -- the barycentric coordinates
    have hcr := det2_cramer (w - v) (z - v) (y - v)
    rw [← hd, ← hP, ← hQ] at hcr
    have hy : y - v = (P / d) • (w - v) + (Q / d) • (z - v) := by
      have k := congrArg (fun u : ℝ² => d⁻¹ • u) hcr
      simp only [smul_smul, inv_mul_cancel₀ hdpos.ne', one_smul, smul_add] at k
      rw [k, div_eq_inv_mul, div_eq_inv_mul]
    have hν : 0 ≤ 1 - P / d - Q / d := by
      have e : 1 - P / d - Q / d = (d - P - Q) / d := by
        rw [sub_div, sub_div, div_self hdpos.ne']
      rw [e]
      exact div_nonneg hR0 hdpos.le
    have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), ![1 - P / d - Q / d, P / d, Q / d] i = 1 := by
      rw [Fin.sum_univ_three]
      exact (by ring : 1 - P / d - Q / d + P / d + Q / d = 1)
    have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ ![1 - P / d - Q / d, P / d, Q / d] i := by
      intro i _
      fin_cases i
      · exact hν
      · exact div_nonneg hP0 hdpos.le
      · exact div_nonneg hQ0 hdpos.le
    have hpts : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ![v, w, z] i ∈ convexHull ℝ ({v, w, z} : Set ℝ²) := by
      intro i _
      apply subset_convexHull
      fin_cases i <;> simp
    have key := (convex_convexHull ℝ ({v, w, z} : Set ℝ²)).sum_mem hw hsum hpts
    have e : (1 - P / d - Q / d) • v + (P / d) • w + (Q / d) • z = y := by
      have hy' : y = v + ((P / d) • (w - v) + (Q / d) • (z - v)) := by
        rw [← hy]
        abel
      rw [hy']
      module
    have e' : y = ∑ i ∈ (Finset.univ : Finset (Fin 3)),
        ![1 - P / d - Q / d, P / d, Q / d] i • ![v, w, z] i := by
      rw [Fin.sum_univ_three]
      exact e.symm
    rw [e']
    exact key
  · intro hy
    refine convexHull_min ?_ ?_ hy
    · intro p hpS
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpS
      simp only [Set.mem_ofPred_eq, det2_eq, PiLp.sub_apply]
      rcases hpS with rfl | rfl | rfl
      · refine ⟨le_of_eq (by ring), le_of_eq (by ring), ?_⟩
        linarith
      · refine ⟨le_of_eq (by ring), ?_, le_of_eq (by ring)⟩
        linarith
      · refine ⟨?_, ?_, ?_⟩
        · rw [hz0, hz1]
          nlinarith [mul_pos ht hm]
        · rw [hz0, hz1]
          exact le_of_eq (by ring)
        · rw [hw0, hw1]
          exact le_of_eq (by ring)
    · intro y1 hy1 y2 hy2 a b ha hb hab
      simp only [Set.mem_ofPred_eq] at hy1 hy2 ⊢
      obtain ⟨h11, h12, h13⟩ := hy1
      obtain ⟨h21, h22, h23⟩ := hy2
      refine ⟨?_, ?_, ?_⟩
      · rw [det2_affine _ _ _ _ hab]
        exact add_nonneg (mul_nonneg ha h11) (mul_nonneg hb h21)
      · rw [det2_affine _ _ _ _ hab]
        nlinarith [mul_nonneg ha (neg_nonneg.2 h12), mul_nonneg hb (neg_nonneg.2 h22)]
      · rw [det2_affine _ _ _ _ hab]
        exact add_nonneg (mul_nonneg ha h13) (mul_nonneg hb h23)

/-- **`BAYS:B3(a)`'s triangle.** In `b3a`'s setting there is a point `z` on both segments `[t_i, w⁻]` and
`[t_{i+1}, w⁺]` (the apex) such that `Δ = (closed inner side) ∩ H⁻ ∩ H⁺` is `conv{t_i, t_{i+1}, z}`, with base angles
`θ⁻`, `θ⁺` and apex angle `π − θ⁻ − θ⁺`, and the pocket lies in `Δ`. -/
theorem IsLexMinimalOptimum.b3a_triangle {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) {v w : ℝ²}
    (hs : IsEdgeT A v w) (hlong : 1 < dist v w) {θm θp : ℝ} (hθm : IsLargestPartnerAngle A v w θm)
    (hθp : IsLargestPartnerAngle A w v θp) {wm wp : ℝ²} (hwm : wm ∈ A)
    (hvwm : dist v wm = Metric.diam (A : Set ℝ²)) (hθwm : ∠ w v wm = θm) (hwp : wp ∈ A)
    (hwwp : dist w wp = Metric.diam (A : Set ℝ²)) (hθwp : ∠ v w wp = θp) :
    ∃ z, z ∈ segment ℝ v wm ∧ z ∈ segment ℝ w wp ∧
      {y : ℝ² | 0 ≤ Erdos99.det2 (w - v) (y - v) ∧ Erdos99.det2 (wm - v) (y - v) ≤ 0 ∧
        0 ≤ Erdos99.det2 (wp - w) (y - w)} = convexHull ℝ ({v, w, z} : Set ℝ²) ∧
      ∠ w v z = θm ∧ ∠ v w z = θp ∧ ∠ v z w = Real.pi - θm - θp ∧
      ∀ y ∈ pocket A v w, Erdos99.toC.symm y ∈ convexHull ℝ ({v, w, z} : Set ℝ²) := by
  obtain ⟨-, -, -, hHm, hHp, hQ⟩ := h.b3a hs hlong hθm hθp hwm hvwm hθwm hwp hwwp hθwp
  obtain ⟨z, hz1, hz2, -, -, -, -⟩ := h.b3d hs hlong hθm hθp hwm hvwm hθwm hwp hwwp hθwp
  have hzm := det2_eq_zero_of_mem_segment hz1
  have hzp := det2_eq_zero_of_mem_segment hz2
  have hzv : z ≠ v := by
    intro e
    rw [e] at hzp
    linarith
  have hzw : z ≠ w := by
    intro e
    rw [e] at hzm
    linarith
  obtain ⟨a1, t, -, ht, hat, hza⟩ := id hz1
  obtain ⟨b1, s, -, hs', hbs, hzb⟩ := id hz2
  have hzv' : z - v = t • (wm - v) := by
    rw [← hza, show a1 = 1 - t by linarith]
    module
  have hzw' : z - w = s • (wp - w) := by
    rw [← hzb, show b1 = 1 - s by linarith]
    module
  have ht0 : 0 < t := by
    rcases ht.lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      apply hzv
      rw [← sub_eq_zero, hzv', ← h0, zero_smul]
  have hs0 : 0 < s := by
    rcases hs'.lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      apply hzw
      rw [← sub_eq_zero, hzw', ← h0, zero_smul]
  have hm : 0 < Erdos99.det2 (w - v) (wm - v) := by
    have e : Erdos99.det2 (w - v) (wm - v) = -Erdos99.det2 (wm - v) (w - v) := by
      simp only [det2_eq]
      ring
    rw [e]
    linarith
  have hT := halfplanes_eq_convexHull ht0 hs' hzv' hzw' hm hHp
  have hang : ∀ a b x : ℝ², ∠ b a x = InnerProductGeometry.angle (b - a) (x - a) := by
    intro a b x
    unfold EuclideanGeometry.angle
    rw [vsub_eq_sub, vsub_eq_sub]
  have hA1 : ∠ w v z = θm := by
    rw [hang, hzv', InnerProductGeometry.angle_smul_right_of_pos _ _ ht0, ← hang, hθwm]
  have hA2 : ∠ v w z = θp := by
    rw [hang, hzw', InnerProductGeometry.angle_smul_right_of_pos _ _ hs0, ← hang, hθwp]
  have hA3 : ∠ v z w = Real.pi - θm - θp := by
    have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi z hs.2.2.1
    rw [EuclideanGeometry.angle_comm z w v, hA1, hA2] at hsum
    linarith
  refine ⟨z, hz1, hz2, hT, hA1, hA2, hA3, ?_⟩
  intro y hy
  rw [← hT]
  exact hQ y hy

end Erdos99Lean
