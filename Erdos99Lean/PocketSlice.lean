module

public import Erdos99Lean.PocketSides
public import Erdos99Lean.MouthAngle
public import Erdos99Lean.Lemma13

@[expose] public section

/-!
# Erdős 99 in Lean, Lean catch-up push LC2: `BAYS:B2′` (the mouth angle is at most the largest partner angle)

Workspace file `data/erdos-99/lean/Erdos99Lean/PocketSlice.lean` (Lean push LC2, 2026-12-11).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

This file uses the Factory Droid chain (`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`, Apache-2.0, vendored
unchanged in `data/erdos-99/lean/vendor/factory/`) through the earlier files it imports: push 9's `IsMinimalOptimum.b2`
(`MouthAngle.lean`, on `E99.ContactMinimal.perturbation_of_unit_min`), push 9's `IsEdgeT` and
`IsLexMinimalOptimum.isCcwHullSide_core_iff_edgeT` (`PocketEdges.lean`), the pilot's `diamPoints_subset_core`
(`LexMin.lean`, `SCOPE_G3o:L1`), the definition `Erdos99.det2` and `E99.Skeleton.inner_eq_coord`; this push's
`lemma13b_angle` (`Lemma13.lean`) and Mathlib's unoriented angle. What is ours: the two angle predicates, the separation
lemma `exists_sep_of_angle_lt` and the statements below. The route is the write-up's (`g3/BAYS.md` §B2, the proof of
Corollary B2′): if the least unit-neighbour angle exceeded the largest partner angle, the unit vector at the angle
`s − π/2`, `s` between them, would separate the partners from the unit neighbours, against Lemma B2. The inequality
`μ ≤ θ⁻` is also the Factory's E-30 Lemma 9(b) (OUTSIDE; their proof assumes their strict-stress hypothesis A6, which
is not used here); we checked their proof as a reading only (`BAYS.md` §B2, Credit).

## Rows proposed (the registry holds the reviewed verdict)

* `BAYS:B2′` (Corollary B2′), for every lex-minimal optimum: `IsLexMinimalOptimum.b2_prime`, at both ends of every
  edge `v → w` of `conv T`. The row's hypothesis `ℓ_i > 1` is not needed for the statement as written with `μ_i` the
  least unit-neighbour angle (for `ℓ_i = 1` the other end is a unit neighbour at angle 0); the row needs it only to read
  `μ_i` as the pocket's mouth angle (`BAYS.md` §B1, At `t_i`), which this file does not state.
* The first inequality holds for every minimal optimum at any point `a ∈ A` with a partner and a unit neighbour, given a
  line through `a` with every partner and every unit neighbour of `a` on one closed side of it:
  `IsMinimalOptimum.mouth_le_partner`.

## Words

* `D = diam A`. A **partner** of `a ∈ A` is a `p ∈ A` with `dist a p = D`; a **unit neighbour** a `u ∈ A` with
  `dist a u = 1`.
* Angles at `t_i = v` are measured from `t_{i+1} − t_i = w − v`, turning into `conv T` (`BAYS.md` §B1, At `t_i`). Every
  partner and every unit neighbour of `v` lies on the closed left of the line from `v` to `w` (they are core points, and
  `v → w` is a hull side of the core). For a point `x` on that closed side the turning angle is Mathlib's unoriented
  angle `∠ w v x ∈ [0, π]`; this file uses `∠ w v x`. At `t_{i+1} = w` the angle is `∠ v w x`, the same reading.
* `IsLargestPartnerAngle A a b θ`: `θ = ∠ b a p` for some partner `p` of `a`, and `∠ b a p ≤ θ` for every partner:
  `θ` is the largest angle at `a`, measured from `b − a`, of a partner of `a` (the row's `θ_i⁻` for `a = t_i`,
  `b = t_{i+1}`; `θ_i⁺` for `a = t_{i+1}`, `b = t_i`).
* `IsLeastUnitAngle A a b μ`: `μ = ∠ b a u` for some unit neighbour `u` of `a`, and `μ ≤ ∠ b a u` for every unit
  neighbour (the row's `μ_i`, `μ_i′`).

Exists: the largest partner angle: a partner of `a` exists when `a` is diametral (`mem_diamPoints`; for the ends of an
edge of `conv T`, `IsEdgeT` makes both diametral), and the partners are finitely many, so `exists_largestPartnerAngle`
gives `θ`.
Exists: the least unit-neighbour angle: a unit neighbour exists when `a` is a core point (for a lex-minimal optimum,
`T ⊆ C`, `SCOPE_G3o:L1`), so `exists_leastUnitAngle` gives `μ`; `IsLexMinimalOptimum.exists_angles` gives all four at an
edge of `conv T`.

Named hypotheses (`lean/WORKING_RULES.md` rule 14): none; every input is in Lean (`BAYS:B2` is push 9's
`IsMinimalOptimum.b2`, `SCOPE_G3o:L1` the pilot's `diamPoints_subset_core`).

## Theorems, in plain words

* `exists_largestPartnerAngle`, `exists_leastUnitAngle`: the two angles exist (a partner, a unit neighbour given).
* `IsLexMinimalOptimum.exists_angles`: at both ends of an edge of `conv T` of a lex-minimal optimum all four angles exist.
* `inner_rot90_eq_det2`: `⟨x, rot90 e⟩ = det2 e x`.
* `inner_sq_add_det2_sq`: `⟨e, x⟩² + det2(e, x)² = |e|²|x|²` (Lagrange's identity in the plane).
* `cos_sin_of_det2`: for `x` on the closed `σ`-side of `e` (`σ = ±1`, `σ det2(e, x) ≥ 0`), `⟨x, e⟩ = |x||e| cos φ` and
  `σ det2(e, x) = |x||e| sin φ`, `φ` the unoriented angle between `e` and `x`.
* `exists_sep_of_angle_lt`: **the separation step.** If the vectors of a family `P` and of a family `U` are non-zero and
  lie on one closed side of `e`, every angle (from `e`) in `P` is at most `θ ≥ 0`, every angle in `U` at least `μ ≤ π`,
  and `θ < μ`, some `v` has `⟨x, v⟩ > 0` on `P` and `⟨x, v⟩ < 0` on `U`.
* `IsMinimalOptimum.mouth_le_partner`: **the first inequality, for every minimal optimum:** at `a ∈ A`, with all
  partners and unit neighbours of `a` on one closed side of the line from `a` to `b ≠ a`, the least unit-neighbour angle
  is at most the largest partner angle (Lemma B2).
* `IsLexMinimalOptimum.b2_prime`: **`BAYS:B2′`.** In a lex-minimal optimum, for an edge `v → w` of `conv T` (`ℓ = |vw|`):
  `μ⁻ ≤ θ⁻ ≤ π/2 − arcsin(ℓ/(2D))` at `v` and `μ⁺ ≤ θ⁺ ≤ π/2 − arcsin(ℓ/(2D))` at `w`.

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### The two angles -/

/-- `θ` is the largest angle at `a`, measured from `b − a`, of a partner of `a`. -/
def IsLargestPartnerAngle (A : Finset ℝ²) (a b : ℝ²) (θ : ℝ) : Prop :=
  (∃ p ∈ A, dist a p = Metric.diam (A : Set ℝ²) ∧ ∠ b a p = θ) ∧
    ∀ p ∈ A, dist a p = Metric.diam (A : Set ℝ²) → ∠ b a p ≤ θ

/-- `μ` is the least angle at `a`, measured from `b − a`, of a unit neighbour of `a`. -/
def IsLeastUnitAngle (A : Finset ℝ²) (a b : ℝ²) (μ : ℝ) : Prop :=
  (∃ u ∈ A, dist a u = 1 ∧ ∠ b a u = μ) ∧ ∀ u ∈ A, dist a u = 1 → μ ≤ ∠ b a u

/-- A diametral point has a largest partner angle (from any `b`). -/
theorem exists_largestPartnerAngle {A : Finset ℝ²} {a : ℝ²} (ha : a ∈ diamPoints A) (b : ℝ²) :
    ∃ θ, IsLargestPartnerAngle A a b θ := by
  obtain ⟨-, p₀, hp₀, hap₀⟩ := (mem_diamPoints A a).1 ha
  have hP : (A.filter (fun p => dist a p = Metric.diam (A : Set ℝ²))).Nonempty :=
    ⟨p₀, Finset.mem_filter.2 ⟨hp₀, hap₀⟩⟩
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image _ (fun p => ∠ b a p) hP
  obtain ⟨hpA, hap⟩ := Finset.mem_filter.1 hp
  exact ⟨∠ b a p, ⟨p, hpA, hap, rfl⟩, fun q hq haq => hmax q (Finset.mem_filter.2 ⟨hq, haq⟩)⟩

/-- A core point has a least unit-neighbour angle (from any `b`). -/
theorem exists_leastUnitAngle {A : Finset ℝ²} {a : ℝ²} (ha : a ∈ core A) (b : ℝ²) :
    ∃ μ, IsLeastUnitAngle A a b μ := by
  obtain ⟨-, u₀, hu₀, hau₀⟩ := (mem_core A a).1 ha
  have hU : (A.filter (fun u => dist a u = 1)).Nonempty := ⟨u₀, Finset.mem_filter.2 ⟨hu₀, hau₀⟩⟩
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image _ (fun u => ∠ b a u) hU
  obtain ⟨huA, hau⟩ := Finset.mem_filter.1 hu
  exact ⟨∠ b a u, ⟨u, huA, hau, rfl⟩, fun q hq haq => hmin q (Finset.mem_filter.2 ⟨hq, haq⟩)⟩

/-- At both ends of an edge `v → w` of `conv T` of a lex-minimal optimum, the largest partner angle and the least
unit-neighbour angle exist. -/
theorem IsLexMinimalOptimum.exists_angles {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) {v w : ℝ²}
    (hs : IsEdgeT A v w) :
    (∃ θ, IsLargestPartnerAngle A v w θ) ∧ (∃ μ, IsLeastUnitAngle A v w μ) ∧
    (∃ θ, IsLargestPartnerAngle A w v θ) ∧ (∃ μ, IsLeastUnitAngle A w v μ) :=
  ⟨exists_largestPartnerAngle hs.1 w, exists_leastUnitAngle (diamPoints_subset_core n A h hs.1) w,
    exists_largestPartnerAngle hs.2.1 v, exists_leastUnitAngle (diamPoints_subset_core n A h hs.2.1) v⟩

/- ### Plane algebra and the separation step -/

/-- `⟨x, rot90 e⟩ = det2 e x`. -/
theorem inner_rot90_eq_det2 (e x : ℝ²) : inner ℝ x (rot90 e) = Erdos99.det2 e x := by
  rw [E99.Skeleton.inner_eq_coord, rot90_apply_zero, rot90_apply_one, det2_eq]
  ring

/-- Lagrange's identity in the plane: `⟨e, x⟩² + det2(e, x)² = |e|²|x|²`. -/
theorem inner_sq_add_det2_sq (e x : ℝ²) :
    inner ℝ e x ^ 2 + Erdos99.det2 e x ^ 2 = ‖e‖ ^ 2 * ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [E99.Skeleton.inner_eq_coord, det2_eq]
  ring

/-- For `x` on the closed `σ`-side of `e` (`σ = ±1`): `⟨x, e⟩ = |x||e| cos φ` and `σ det2(e, x) = |x||e| sin φ`,
with `φ` the unoriented angle between `e` and `x`. -/
theorem cos_sin_of_det2 {e x : ℝ²} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : 0 ≤ σ * Erdos99.det2 e x) :
    inner ℝ x e = ‖x‖ * ‖e‖ * Real.cos (InnerProductGeometry.angle e x) ∧
    σ * Erdos99.det2 e x = ‖x‖ * ‖e‖ * Real.sin (InnerProductGeometry.angle e x) := by
  constructor
  · rw [real_inner_comm, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm]
    ring
  · have hsin := InnerProductGeometry.sin_angle_mul_norm_mul_norm e x
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hrad : inner ℝ e e * inner ℝ x x - inner ℝ e x * inner ℝ e x = (σ * Erdos99.det2 e x) ^ 2 := by
      rw [mul_pow, hσ2, one_mul]
      simp only [E99.Skeleton.inner_eq_coord, det2_eq]
      ring
    rw [hrad, Real.sqrt_sq h] at hsin
    rw [← hsin]
    ring

/-- **The separation step** (`BAYS.md` §B2, proof of B2′). Let `e ≠ 0` and `σ = ±1`; let the vectors of two families
`P` and `U` be non-zero and on the closed `σ`-side of `e`. If every angle from `e` in `P` is at most `θ ≥ 0`, every
angle in `U` is at least `μ ≤ π`, and `θ < μ`, then some `v` has `⟨x, v⟩ > 0` on `P` and `⟨x, v⟩ < 0` on `U`. -/
theorem exists_sep_of_angle_lt {e : ℝ²} (he : e ≠ 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {P U : ℝ² → Prop}
    (hP : ∀ x, P x → x ≠ 0 ∧ 0 ≤ σ * Erdos99.det2 e x) (hU : ∀ x, U x → x ≠ 0 ∧ 0 ≤ σ * Erdos99.det2 e x)
    {θ μ : ℝ} (hθ0 : 0 ≤ θ) (hμπ : μ ≤ Real.pi) (hθ : ∀ x, P x → InnerProductGeometry.angle e x ≤ θ)
    (hμ : ∀ x, U x → μ ≤ InnerProductGeometry.angle e x) (hlt : θ < μ) :
    ∃ v : ℝ², (∀ x, P x → 0 < inner ℝ x v) ∧ (∀ x, U x → inner ℝ x v < 0) := by
  have he' : 0 < ‖e‖ := norm_pos_iff.2 he
  have hform : ∀ x, 0 ≤ σ * Erdos99.det2 e x →
      inner ℝ x (Real.sin ((θ + μ) / 2) • e - Real.cos ((θ + μ) / 2) • (σ • rot90 e)) =
        ‖x‖ * ‖e‖ * Real.sin ((θ + μ) / 2 - InnerProductGeometry.angle e x) := by
    intro x hx
    obtain ⟨h1, h2⟩ := cos_sin_of_det2 hσ hx
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      inner_rot90_eq_det2, h1, h2, Real.sin_sub]
    ring
  refine ⟨Real.sin ((θ + μ) / 2) • e - Real.cos ((θ + μ) / 2) • (σ • rot90 e), ?_, ?_⟩
  · intro x hx
    obtain ⟨hx0, hxs⟩ := hP x hx
    rw [hform x hxs]
    have hφ := hθ x hx
    have hφ0 := InnerProductGeometry.angle_nonneg e x
    apply mul_pos (mul_pos (norm_pos_iff.2 hx0) he')
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith
  · intro x hx
    obtain ⟨hx0, hxs⟩ := hU x hx
    rw [hform x hxs]
    have hφ := hμ x hx
    have hφπ := InnerProductGeometry.angle_le_pi e x
    apply mul_neg_of_pos_of_neg (mul_pos (norm_pos_iff.2 hx0) he')
    apply Real.sin_neg_of_neg_of_neg_pi_lt <;> linarith

/- ### `BAYS:B2′` -/

/-- **`BAYS:B2′`, first inequality, for every minimal optimum.** Let `a ∈ A` have a partner and a unit neighbour, and
let every partner and every unit neighbour of `a` lie on one closed side of the line from `a` to `b ≠ a`. Then the
least unit-neighbour angle at `a` (from `b − a`) is at most the largest partner angle. -/
theorem IsMinimalOptimum.mouth_le_partner {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A) {a b : ℝ²}
    (haA : a ∈ A) (hab : a ≠ b) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hside : ∀ x ∈ A, (dist a x = Metric.diam (A : Set ℝ²) ∨ dist a x = 1) →
      0 ≤ σ * Erdos99.det2 (b - a) (x - a))
    {θ μ : ℝ} (hθ : IsLargestPartnerAngle A a b θ) (hμ : IsLeastUnitAngle A a b μ) : μ ≤ θ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨⟨p₀, hp₀, hap₀, hθp₀⟩, hθall⟩ := hθ
  obtain ⟨⟨u₀, hu₀, hau₀, hμu₀⟩, hμall⟩ := hμ
  have hD : 0 < Metric.diam (A : Set ℝ²) := lt_of_lt_of_le zero_lt_one (one_le_diam A h.1.2.1)
  have he : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have hθ0 : 0 ≤ θ := by rw [← hθp₀]; exact EuclideanGeometry.angle_nonneg _ _ _
  have hμπ : μ ≤ Real.pi := by rw [← hμu₀]; exact EuclideanGeometry.angle_le_pi _ _ _
  have hang : ∀ x : ℝ², ∠ b a x = InnerProductGeometry.angle (b - a) (x - a) := by
    intro x
    unfold EuclideanGeometry.angle
    rw [vsub_eq_sub, vsub_eq_sub]
  obtain ⟨v, hv1, hv2⟩ := exists_sep_of_angle_lt he hσ
    (P := fun x => ∃ p ∈ A, dist a p = Metric.diam (A : Set ℝ²) ∧ x = p - a)
    (U := fun x => ∃ u ∈ A, dist a u = 1 ∧ x = u - a)
    (fun x ⟨p, hp, hap, hx⟩ => by
      refine ⟨?_, ?_⟩
      · rw [hx, sub_ne_zero]
        intro e
        rw [e, dist_self] at hap
        linarith
      · rw [hx]
        exact hside p hp (Or.inl hap))
    (fun x ⟨u, hu, hau, hx⟩ => by
      refine ⟨?_, ?_⟩
      · rw [hx, sub_ne_zero]
        intro e
        rw [e, dist_self] at hau
        exact zero_ne_one hau
      · rw [hx]
        exact hside u hu (Or.inr hau))
    hθ0 hμπ
    (fun x ⟨p, hp, hap, hx⟩ => by rw [hx, ← hang]; exact hθall p hp hap)
    (fun x ⟨u, hu, hau, hx⟩ => by rw [hx, ← hang]; exact hμall u hu hau)
    hlt
  have ha : a ∈ diamPoints A := (mem_diamPoints A a).2 ⟨haA, p₀, hp₀, hap₀⟩
  exact h.b2 ha ⟨u₀, hu₀, hau₀⟩ v
    ⟨fun p hp hap => hv1 (p - a) ⟨p, hp, hap, rfl⟩, fun u hu hau => hv2 (u - a) ⟨u, hu, hau, rfl⟩⟩

/-- **`BAYS:B2′` (Corollary B2′).** In a lex-minimal optimum, let `v → w` be an edge of `conv T` and `ℓ = |vw|`. With
`θ⁻`, `μ⁻` the largest partner angle and the least unit-neighbour angle at `v` (from `w − v`), and `θ⁺`, `μ⁺` the same at
`w` (from `v − w`): `μ⁻ ≤ θ⁻ ≤ π/2 − arcsin(ℓ/(2D))` and `μ⁺ ≤ θ⁺ ≤ π/2 − arcsin(ℓ/(2D))`. -/
theorem IsLexMinimalOptimum.b2_prime {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) {v w : ℝ²}
    (hs : IsEdgeT A v w) {θm μm θp μp : ℝ} (hθm : IsLargestPartnerAngle A v w θm)
    (hμm : IsLeastUnitAngle A v w μm) (hθp : IsLargestPartnerAngle A w v θp) (hμp : IsLeastUnitAngle A w v μp) :
    μm ≤ θm ∧ θm ≤ Real.pi / 2 - Real.arcsin (dist v w / (2 * Metric.diam (A : Set ℝ²))) ∧
    μp ≤ θp ∧ θp ≤ Real.pi / 2 - Real.arcsin (dist v w / (2 * Metric.diam (A : Set ℝ²))) := by
  have hmin : IsMinimalOptimum n A := h.1
  have hD : 0 < Metric.diam (A : Set ℝ²) := lt_of_lt_of_le zero_lt_one (one_le_diam A hmin.1.2.1)
  have hvA : v ∈ A := diamPoints_subset A hs.1
  have hwA : w ∈ A := diamPoints_subset A hs.2.1
  have hsC := (h.isCcwHullSide_core_iff_edgeT v w).2 hs
  -- every partner and every unit neighbour of an end is a core point
  have hcore : ∀ a ∈ A, ∀ x ∈ A, (dist a x = Metric.diam (A : Set ℝ²) ∨ dist a x = 1) → x ∈ core A := by
    intro a ha x hx hax
    rcases hax with hax | hax
    · exact diamPoints_subset_core n A h ((mem_diamPoints A x).2 ⟨hx, a, ha, by rw [dist_comm]; exact hax⟩)
    · exact (mem_core A x).2 ⟨hx, a, ha, by rw [dist_comm]; exact hax⟩
  have hleft : ∀ x ∈ core A, 0 ≤ Erdos99.det2 (w - v) (x - v) := hsC.2.2.2
  have hsidev : ∀ x ∈ A, (dist v x = Metric.diam (A : Set ℝ²) ∨ dist v x = 1) →
      0 ≤ 1 * Erdos99.det2 (w - v) (x - v) := by
    intro x hx hvx
    rw [one_mul]
    exact hleft x (hcore v hvA x hx hvx)
  have hsidew : ∀ x ∈ A, (dist w x = Metric.diam (A : Set ℝ²) ∨ dist w x = 1) →
      0 ≤ -1 * Erdos99.det2 (v - w) (x - w) := by
    intro x hx hwx
    have e : -1 * Erdos99.det2 (v - w) (x - w) = Erdos99.det2 (w - v) (x - v) := by
      simp only [det2_eq, PiLp.sub_apply]
      ring
    rw [e]
    exact hleft x (hcore w hwA x hx hwx)
  have hvw : v ≠ w := hs.2.2.1
  refine ⟨hmin.mouth_le_partner hvA hvw (Or.inl rfl) hsidev hθm hμm, ?_,
    hmin.mouth_le_partner hwA (Ne.symm hvw) (Or.inr rfl) hsidew hθp hμp, ?_⟩
  · obtain ⟨⟨p, hp, hvp, hθ⟩, -⟩ := hθm
    rw [← hθ, dist_comm v w]
    exact lemma13b_angle hwA hp hvp hD
  · obtain ⟨⟨p, hp, hwp, hθ⟩, -⟩ := hθp
    rw [← hθ]
    exact lemma13b_angle hvA hp hwp hD

end Erdos99Lean
