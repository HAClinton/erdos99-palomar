module

public import Erdos99Lean.Centre

@[expose] public section

/-!
# Erdős 99 in Lean, Lean catch-up push LC4: a perimeter for convex bodies, Barbier's theorem, and the incircle of a body of constant width

Workspace file `data/erdos-99/lean/Erdos99Lean/ConvexPerimeter.lean` (Lean push LC4, 2026-12-11).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

The facts are classical: Cauchy's perimeter formula (Cauchy 1841; e.g. Santaló, Integral Geometry and Geometric
Probability, 1976, and Schneider, Convex Bodies: the Brunn-Minkowski Theory, 2nd ed. 2014; section numbers not checked
here), Barbier's theorem (Barbier 1860: a body of constant width `D` has perimeter `πD`), and the concentric in- and
circumcircles of a body of constant width with `r + R = D` (Eggleston, Convexity, 1958, ch. 7; Bonnesen and Fenchel,
Theorie der konvexen Körper, 1934). `FAMILIES:S0`'s write-up (`g3/FAMILIES.md` §F6) cites them; 1337isnot1337's FS.1 is
an outside copy of S0. rathmango's S0 (a) lemmas (Lean v4.36.0, not held here) are prior art for S0 (a); the owner's
answer of 2026-12-11 for them is to write our own, so nothing of theirs is used or was read. The proofs here are ours.
The angle vector `Erdos99.unitVec θ = (cos θ, sin θ)` and its lemmas `Erdos99.norm_unitVec`, `Erdos99.inner_unitVec`
are the Factory chain's (`vendor/factory/Reduction/Core01.lean`, section `HullPerimeter`, commit `6ac62e9`, Apache-2.0,
vendored unchanged; not trap declarations, T53). That section proves a Cauchy-Crofton projection bound for the number
of hull vertices (`Erdos99.hullVertices_card_le_pi_mul_diam`) and the integral `Erdos99.integral_abs_lin`; it has no
support function, perimeter of a convex body or Barbier, and neither is used here beyond `unitVec`. This file uses our
earlier files only through LC2's `dirWidth`, `inner_le_dirWidth`, `dist_le_of_dirWidth_le` (`MinWidth.lean`) and LC3's
`encRadius`, `encCentre`, `encRadius_le`, `encCentre_spec` (`Centre.lean`), never edited.

## Rows proposed (the registry holds the reviewed verdict)

* None by itself: the classical inputs of `FAMILIES:S0` (a) that are proved here (Barbier's theorem; the concentric
  incircle with `r + R = D`) are used by `S0a.lean`, which proposes the row.

## Setting and words

* `supportFn K u = sup {⟨x, u⟩ : x ∈ K}`: **the support function** of `K` at `u` (Mathlib's `sSup`; for a bounded
  non-empty `K` this is the classical support function).
* `convexPerimeter K = ∫₀^{2π} supportFn K (cos θ, sin θ) dθ`: **the perimeter** of `K`, by Cauchy's formula. Why this
  is the classical perimeter: for a convex body (compact, convex, with interior points) Cauchy's formula equals the
  length of its boundary curve; for a segment of length `L` it gives `2L` (the boundary traversed both ways), for a point
  `0`. The formula is the one standard for a convex body when no rectifiable-curve length is at hand, and it is checked
  here on discs by direct integration (`convexPerimeter_closedBall`: `2πr`).
* `inRadius K = sup {r : B̄(c, r) ⊆ K for some c}`: **the inradius** (radii `r < 0` give the empty disc and are in the
  set; for a bounded non-empty `K` the supremum is the classical inradius, `inRadius_le_sub`, `le_inRadius`).
* `planeArea K`: **the area** of `K`, its Lebesgue measure (Mathlib's `volume` on `ℝ²`, as a real number).
* LC3's `encRadius K`, `encCentre K`: the radius and a centre of a smallest closed disc holding `K` (the circumradius
  and circumcentre).
* A body of constant width `D`: `dirWidth K u = D` for every unit vector `u` (LC2's `dirWidth`, the width
  `sup {⟨x − y, u⟩ : x, y ∈ K}`).

Exists: the support function's value: a bounded non-empty `K` has `⟨x, u⟩` bounded above (`bddAbove_inner_image`).
Exists: the nearest point `p` of a compact convex `K` to `x` (in `closedBall_subset_of_constWidth`): Mathlib's
`exists_norm_eq_iInf_of_complete_convex`.
Exists: the centre and radius of the smallest enclosing disc: LC3's `exists_encDisc`, `encCentre_spec`.

Named hypotheses (`lean/WORKING_RULES.md` rule 14): none.

## Theorems, in plain words

* `exists_closedBall_zero`: a bounded set lies in a closed disc about `0` of a non-negative radius.
* `bddAbove_inner_image`: for a bounded `K`, the values `⟨x, u⟩` (`x ∈ K`) are bounded above.
* `inner_le_supportFn`: for a bounded `K` and `x ∈ K`, `⟨x, u⟩ ≤ h_K(u)`.
* `supportFn_le`: for a non-empty `K`, a bound on every `⟨x, u⟩` bounds `h_K(u)`.
* `dirWidth_eq_supportFn_add`: for a bounded non-empty `K`, `width_u(K) = h_K(u) + h_K(−u)`.
* `supportFn_le_add`: if `K ⊆ B̄(0, R)`, then `h_K(u) ≤ h_K(v) + R‖u − v‖`.
* `continuous_supportFn`: for a bounded non-empty `K`, `h_K` is continuous (Lipschitz).
* `continuous_unitVec`, `unitVec_add_pi`: `θ ↦ (cos θ, sin θ)` is continuous, and `u(θ + π) = −u(θ)`.
* `barbier`: **Barbier's theorem.** A bounded non-empty `K` of constant width `D` has `per(K) = πD`.
* `dirWidth_le_diam`: for a bounded non-empty `K`, every width is at most `diam K`.
* `convexPerimeter_eq_integral_dirWidth`: **Cauchy's formula as widths:** for a bounded non-empty `K`,
  `per(K) = ∫₀^π width_{u(θ)}(K) dθ`.
* `convexPerimeter_le_pi_mul_diam`: **Barbier's inequality:** a bounded non-empty `K` has `0 ≤ per(K) ≤ π·diam K`.
* `convexPerimeter_mono`: **monotonicity:** for non-empty `K ⊆ K'` with `K'` bounded, `per(K) ≤ per(K')`.
* `supportFn_closedBall`: the support function of `B̄(c, r)` (`r ≥ 0`) is `⟨c, u⟩ + r‖u‖`.
* `convexPerimeter_closedBall`: **the check of the definition on discs**, by direct integration: `per(B̄(c, r)) = 2πr`.
* `dirWidth_closedBall`: a disc of radius `r ≥ 0` has width `2r` in every direction (constant width `2r`).
* `le_of_closedBall_subset`: `B̄(c, r) ⊆ B̄(c', R)` with `r ≥ 0` gives `r ≤ R`.
* `bddAbove_inRadii`, `le_inRadius`: for a bounded `K`, the inscribed radii are bounded above, and each is at most
  `inRadius K`.
* `half_dist_le_encRadius`: two points of a bounded `K` at distance `d` give `encRadius K ≥ d/2`.
* `dist_le_of_constWidth`: a bounded non-empty `K` of constant width `D` has `D ≥ 0` and every two of its points at most
  `D` apart.
* `subset_closedBall_of_closedBall_subset`: if every two points of `K` are at most `D` apart and `B̄(c, r) ⊆ K`
  (`r ≥ 0`), then `K ⊆ B̄(c, D − r)`.
* `inRadius_le_sub`: for a non-empty `K` with every two points at most `D` apart, `inRadius K ≤ D − encRadius K`.
* `closedBall_subset_of_constWidth`: **the incircle.** A compact convex non-empty `K` of constant width `D` inside
  `B̄(o, R)` holds `B̄(o, D − R)`.
* `constWidth_incircle`: **concentric circles, `r + R = D`** (Eggleston ch. 7): for a compact convex non-empty `K` of
  constant width `D`, the disc of radius `D − encRadius K` about `encCentre K` lies in `K`, and
  `inRadius K = D − encRadius K`.
* `interior_nonempty_of_closedBall_subset`: a set holding a closed disc of positive radius has interior points.

Dialect: the site checker's (`context/checker-rules.md`); the Lean catch-up is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### Words -/

/-- **The support function** of `K` at `u`: `sup {⟨x, u⟩ : x ∈ K}`. -/
noncomputable def supportFn (K : Set ℝ²) (u : ℝ²) : ℝ :=
  sSup ((fun x : ℝ² => inner ℝ x u) '' K)

/-- **The perimeter** of `K`, by Cauchy's formula: `∫₀^{2π} h_K(cos θ, sin θ) dθ`. -/
noncomputable def convexPerimeter (K : Set ℝ²) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), supportFn K (Erdos99.unitVec θ)

/-- **The inradius** of `K`: the supremum of the radii of the closed discs inside `K`. -/
noncomputable def inRadius (K : Set ℝ²) : ℝ :=
  sSup {r : ℝ | ∃ c : ℝ², Metric.closedBall c r ⊆ K}

/-- **The area** of a set of the plane: its Lebesgue measure, as a real number. -/
noncomputable def planeArea (K : Set ℝ²) : ℝ :=
  (MeasureTheory.volume K).toReal

/- ### The support function -/

theorem exists_closedBall_zero {K : Set ℝ²} (hK : Bornology.IsBounded K) :
    ∃ R : ℝ, 0 ≤ R ∧ K ⊆ Metric.closedBall 0 R := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ²)).1 hK
  exact ⟨max R 0, le_max_right _ _, hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩

theorem bddAbove_inner_image {K : Set ℝ²} (hK : Bornology.IsBounded K) (u : ℝ²) :
    BddAbove ((fun x : ℝ² => inner ℝ x u) '' K) := by
  obtain ⟨R, -, hR⟩ := exists_closedBall_zero hK
  refine ⟨R * ‖u‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx' : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 (hR hx)
  show inner ℝ x u ≤ R * ‖u‖
  calc inner ℝ x u ≤ ‖x‖ * ‖u‖ := real_inner_le_norm x u
    _ ≤ R * ‖u‖ := mul_le_mul_of_nonneg_right hx' (norm_nonneg u)

theorem inner_le_supportFn {K : Set ℝ²} (hK : Bornology.IsBounded K) {x : ℝ²} (hx : x ∈ K) (u : ℝ²) :
    inner ℝ x u ≤ supportFn K u :=
  le_csSup (bddAbove_inner_image hK u) ⟨x, hx, rfl⟩

theorem supportFn_le {K : Set ℝ²} (hne : K.Nonempty) {u : ℝ²} {a : ℝ} (h : ∀ x ∈ K, inner ℝ x u ≤ a) :
    supportFn K u ≤ a := by
  unfold supportFn
  apply csSup_le (hne.image _)
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

/-- `width_u(K) = h_K(u) + h_K(−u)` for a bounded non-empty `K`. -/
theorem dirWidth_eq_supportFn_add {K : Set ℝ²} (hne : K.Nonempty) (hK : Bornology.IsBounded K) (u : ℝ²) :
    dirWidth K u = supportFn K u + supportFn K (-u) := by
  apply le_antisymm
  · unfold dirWidth
    apply csSup_le ((hne.prod hne).image _)
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    have hx' : x ∈ K := hx
    have hy' : y ∈ K := hy
    show inner ℝ (x - y) u ≤ supportFn K u + supportFn K (-u)
    have h1 := inner_le_supportFn hK hx' u
    have h2 := inner_le_supportFn hK hy' (-u)
    rw [inner_sub_left]
    rw [inner_neg_right] at h2
    linarith
  · have key : ∀ y ∈ K, inner ℝ y (-u) ≤ dirWidth K u - supportFn K u := by
      intro y hy
      have h : supportFn K u ≤ dirWidth K u - inner ℝ y (-u) := by
        apply supportFn_le hne
        intro x hx
        have h3 := inner_le_dirWidth hK hx hy u
        rw [inner_sub_left] at h3
        rw [inner_neg_right]
        linarith
      linarith
    have h4 := supportFn_le hne key
    linarith

theorem supportFn_le_add {K : Set ℝ²} (hne : K.Nonempty) {R : ℝ} (hR : K ⊆ Metric.closedBall 0 R) (u v : ℝ²) :
    supportFn K u ≤ supportFn K v + R * ‖u - v‖ := by
  have hK : Bornology.IsBounded K := Metric.isBounded_closedBall.subset hR
  apply supportFn_le hne
  intro x hx
  have h1 := inner_le_supportFn hK hx v
  have h2 : inner ℝ x (u - v) ≤ R * ‖u - v‖ :=
    (real_inner_le_norm x (u - v)).trans
      (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.1 (hR hx)) (norm_nonneg _))
  rw [inner_sub_right] at h2
  linarith

theorem continuous_supportFn {K : Set ℝ²} (hne : K.Nonempty) (hK : Bornology.IsBounded K) :
    Continuous (supportFn K) := by
  obtain ⟨R, hR0, hR⟩ := exists_closedBall_zero hK
  have hL : LipschitzWith (Real.toNNReal R) (supportFn K) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [Real.coe_toNNReal R hR0, Real.dist_eq, dist_eq_norm]
    have h1 := supportFn_le_add hne hR u v
    have h2 := supportFn_le_add hne hR v u
    rw [norm_sub_rev v u] at h2
    rw [abs_le]
    constructor <;> linarith
  exact hL.continuous

theorem continuous_unitVec : Continuous Erdos99.unitVec := by
  unfold Erdos99.unitVec
  fun_prop

theorem unitVec_add_pi (θ : ℝ) : Erdos99.unitVec (θ + Real.pi) = -Erdos99.unitVec θ := by
  ext i
  fin_cases i <;> simp [Erdos99.unitVec, Real.cos_add_pi, Real.sin_add_pi]

/- ### Barbier's theorem -/

/-- **Barbier's theorem.** A bounded non-empty `K` of constant width `D` has perimeter `πD`. -/
theorem barbier {K : Set ℝ²} (hne : K.Nonempty) (hK : Bornology.IsBounded K) {D : ℝ}
    (hw : ∀ u : ℝ², ‖u‖ = 1 → dirWidth K u = D) : convexPerimeter K = Real.pi * D := by
  have hf : Continuous (fun θ : ℝ => supportFn K (Erdos99.unitVec θ)) :=
    (continuous_supportFn hne hK).comp continuous_unitVec
  have hg : Continuous (fun θ : ℝ => supportFn K (Erdos99.unitVec (θ + Real.pi))) :=
    hf.comp (continuous_add_const Real.pi)
  have hsum : ∀ θ : ℝ,
      supportFn K (Erdos99.unitVec θ) + supportFn K (Erdos99.unitVec (θ + Real.pi)) = D := by
    intro θ
    rw [unitVec_add_pi, ← dirWidth_eq_supportFn_add hne hK]
    exact hw _ (Erdos99.norm_unitVec θ)
  have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), supportFn K (Erdos99.unitVec θ) =
      (∫ θ in (0 : ℝ)..Real.pi, supportFn K (Erdos99.unitVec θ)) +
        ∫ θ in Real.pi..(2 * Real.pi), supportFn K (Erdos99.unitVec θ) :=
    (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)).symm
  have h2 : ∫ θ in Real.pi..(2 * Real.pi), supportFn K (Erdos99.unitVec θ) =
      ∫ θ in (0 : ℝ)..Real.pi, supportFn K (Erdos99.unitVec (θ + Real.pi)) := by
    have e := intervalIntegral.integral_comp_add_right (fun θ => supportFn K (Erdos99.unitVec θ))
      (a := 0) (b := Real.pi) Real.pi
    simp only [zero_add] at e
    rw [e, show Real.pi + Real.pi = 2 * Real.pi by ring]
  have h3 : (∫ θ in (0 : ℝ)..Real.pi, supportFn K (Erdos99.unitVec θ)) +
      ∫ θ in (0 : ℝ)..Real.pi, supportFn K (Erdos99.unitVec (θ + Real.pi)) =
      ∫ θ in (0 : ℝ)..Real.pi,
        (supportFn K (Erdos99.unitVec θ) + supportFn K (Erdos99.unitVec (θ + Real.pi))) :=
    (intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm
  unfold convexPerimeter
  rw [h1, h2, h3]
  simp only [hsum]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]

/-- `width_u(K) ≤ diam K` for a bounded non-empty `K` and a unit vector `u`. -/
theorem dirWidth_le_diam {K : Set ℝ²} (hne : K.Nonempty) (hK : Bornology.IsBounded K) {u : ℝ²} (hu : ‖u‖ = 1) :
    dirWidth K u ≤ Metric.diam K := by
  unfold dirWidth
  apply csSup_le ((hne.prod hne).image _)
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  have hx' : x ∈ K := hx
  have hy' : y ∈ K := hy
  show inner ℝ (x - y) u ≤ Metric.diam K
  calc inner ℝ (x - y) u ≤ ‖x - y‖ * ‖u‖ := real_inner_le_norm _ _
    _ = dist x y := by rw [hu, mul_one, dist_eq_norm]
    _ ≤ Metric.diam K := Metric.dist_le_diam_of_mem hK hx' hy'

/-- **Cauchy's formula as an integral of widths:** `per(K) = ∫₀^π width_{u(θ)}(K) dθ` for a bounded non-empty `K`. -/
theorem convexPerimeter_eq_integral_dirWidth {K : Set ℝ²} (hne : K.Nonempty) (hK : Bornology.IsBounded K) :
    convexPerimeter K = ∫ θ in (0 : ℝ)..Real.pi, dirWidth K (Erdos99.unitVec θ) := by
  have hf : Continuous (fun θ : ℝ => supportFn K (Erdos99.unitVec θ)) :=
    (continuous_supportFn hne hK).comp continuous_unitVec
  have hg : Continuous (fun θ : ℝ => supportFn K (Erdos99.unitVec (θ + Real.pi))) :=
    hf.comp (continuous_add_const Real.pi)
  have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), supportFn K (Erdos99.unitVec θ) =
      (∫ θ in (0 : ℝ)..Real.pi, supportFn K (Erdos99.unitVec θ)) +
        ∫ θ in Real.pi..(2 * Real.pi), supportFn K (Erdos99.unitVec θ) :=
    (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)).symm
  have h2 : ∫ θ in Real.pi..(2 * Real.pi), supportFn K (Erdos99.unitVec θ) =
      ∫ θ in (0 : ℝ)..Real.pi, supportFn K (Erdos99.unitVec (θ + Real.pi)) := by
    have e := intervalIntegral.integral_comp_add_right (fun θ => supportFn K (Erdos99.unitVec θ))
      (a := 0) (b := Real.pi) Real.pi
    simp only [zero_add] at e
    rw [e, show Real.pi + Real.pi = 2 * Real.pi by ring]
  have h3 : (∫ θ in (0 : ℝ)..Real.pi, supportFn K (Erdos99.unitVec θ)) +
      ∫ θ in (0 : ℝ)..Real.pi, supportFn K (Erdos99.unitVec (θ + Real.pi)) =
      ∫ θ in (0 : ℝ)..Real.pi,
        (supportFn K (Erdos99.unitVec θ) + supportFn K (Erdos99.unitVec (θ + Real.pi))) :=
    (intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm
  unfold convexPerimeter
  rw [h1, h2, h3]
  apply intervalIntegral.integral_congr
  intro θ _
  show supportFn K (Erdos99.unitVec θ) + supportFn K (Erdos99.unitVec (θ + Real.pi)) =
    dirWidth K (Erdos99.unitVec θ)
  rw [unitVec_add_pi, dirWidth_eq_supportFn_add hne hK]

/-- **Barbier's inequality:** a bounded non-empty `K` has `0 ≤ per(K) ≤ π·diam K`. -/
theorem convexPerimeter_le_pi_mul_diam {K : Set ℝ²} (hne : K.Nonempty) (hK : Bornology.IsBounded K) :
    0 ≤ convexPerimeter K ∧ convexPerimeter K ≤ Real.pi * Metric.diam K := by
  rw [convexPerimeter_eq_integral_dirWidth hne hK]
  have hc : Continuous (fun θ : ℝ => dirWidth K (Erdos99.unitVec θ)) :=
    (((continuous_supportFn hne hK).comp continuous_unitVec).add
      ((continuous_supportFn hne hK).comp continuous_unitVec.neg)).congr
      (fun θ => (dirWidth_eq_supportFn_add hne hK (Erdos99.unitVec θ)).symm)
  constructor
  · apply intervalIntegral.integral_nonneg Real.pi_pos.le
    intro θ _
    obtain ⟨k, hk⟩ := hne
    have h0 := inner_le_dirWidth hK hk hk (Erdos99.unitVec θ)
    rwa [sub_self, inner_zero_left] at h0
  · have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) Real.pi_pos.le
      (hc.intervalIntegrable 0 Real.pi)
      ((continuous_const (y := Metric.diam K)).intervalIntegrable 0 Real.pi)
      (fun θ _ => dirWidth_le_diam hne hK (Erdos99.norm_unitVec θ))
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h

/-- **Monotonicity of the perimeter:** `K ⊆ K'`, both non-empty, `K'` bounded ⇒ `per(K) ≤ per(K')`. -/
theorem convexPerimeter_mono {K K' : Set ℝ²} (hne : K.Nonempty) (hK' : Bornology.IsBounded K') (hKK' : K ⊆ K') :
    convexPerimeter K ≤ convexPerimeter K' := by
  have hK : Bornology.IsBounded K := hK'.subset hKK'
  have hne' : K'.Nonempty := hne.mono hKK'
  unfold convexPerimeter
  apply intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by linarith [Real.pi_pos])
    (((continuous_supportFn hne hK).comp continuous_unitVec).intervalIntegrable 0 (2 * Real.pi))
    (((continuous_supportFn hne' hK').comp continuous_unitVec).intervalIntegrable 0 (2 * Real.pi))
  intro θ _
  exact supportFn_le hne (fun x hx => inner_le_supportFn hK' (hKK' hx) _)

/- ### Discs -/

theorem supportFn_closedBall (c : ℝ²) {r : ℝ} (hr : 0 ≤ r) (u : ℝ²) :
    supportFn (Metric.closedBall c r) u = inner ℝ c u + r * ‖u‖ := by
  apply le_antisymm
  · apply supportFn_le ⟨c, Metric.mem_closedBall_self hr⟩
    intro x hx
    have hxc : ‖x - c‖ ≤ r := by
      rw [← dist_eq_norm]
      exact Metric.mem_closedBall.1 hx
    have h1 : inner ℝ (x - c) u ≤ r * ‖u‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hxc (norm_nonneg u))
    rw [inner_sub_left] at h1
    linarith
  · rcases eq_or_ne u 0 with hu | hu
    · rw [hu, inner_zero_right, norm_zero, mul_zero, add_zero]
      have h0 := inner_le_supportFn (K := Metric.closedBall c r) Metric.isBounded_closedBall
        (Metric.mem_closedBall_self hr) (0 : ℝ²)
      rwa [inner_zero_right] at h0
    · have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
      have hn' : ‖u‖ ≠ 0 := hn.ne'
      have hxm : c + (r / ‖u‖) • u ∈ Metric.closedBall c r := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hr hn.le), div_mul_cancel₀ r hn']
      have hval : inner ℝ (c + (r / ‖u‖) • u) u = inner ℝ c u + r * ‖u‖ := by
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          div_mul_cancel₀ r hn']
      rw [← hval]
      exact inner_le_supportFn Metric.isBounded_closedBall hxm u

/-- **The check of the definition on discs** (direct integration): `per(B̄(c, r)) = 2πr`. -/
theorem convexPerimeter_closedBall (c : ℝ²) {r : ℝ} (hr : 0 ≤ r) :
    convexPerimeter (Metric.closedBall c r) = 2 * Real.pi * r := by
  unfold convexPerimeter
  have e : ∀ θ : ℝ, supportFn (Metric.closedBall c r) (Erdos99.unitVec θ) =
      c 0 * Real.cos θ + c 1 * Real.sin θ + r := by
    intro θ
    rw [supportFn_closedBall c hr, Erdos99.norm_unitVec, mul_one, Erdos99.inner_unitVec]
  simp only [e]
  have hi1 : IntervalIntegrable (fun θ : ℝ => c 0 * Real.cos θ) MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ => c 1 * Real.sin θ) MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun θ : ℝ => c 0 * Real.cos θ + c 1 * Real.sin θ) MeasureTheory.volume 0
      (2 * Real.pi) := hi1.add hi2
  have hi4 : IntervalIntegrable (fun _ : ℝ => r) MeasureTheory.volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi3 hi4, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos, integral_sin,
    intervalIntegral.integral_const]
  simp only [Real.sin_two_pi, Real.sin_zero, Real.cos_zero, Real.cos_two_pi, smul_eq_mul]
  ring

/-- A disc of radius `r ≥ 0` has width `2r` in every direction. -/
theorem dirWidth_closedBall (c : ℝ²) {r : ℝ} (hr : 0 ≤ r) {u : ℝ²} (hu : ‖u‖ = 1) :
    dirWidth (Metric.closedBall c r) u = 2 * r := by
  rw [dirWidth_eq_supportFn_add ⟨c, Metric.mem_closedBall_self hr⟩ Metric.isBounded_closedBall,
    supportFn_closedBall c hr, supportFn_closedBall c hr, inner_neg_right, norm_neg, hu]
  ring

/- ### Inscribed and enclosing discs -/

/-- `B̄(c, r) ⊆ B̄(c', R)` with `r ≥ 0` gives `r ≤ R`. -/
theorem le_of_closedBall_subset {c c' : ℝ²} {r R : ℝ} (hr : 0 ≤ r)
    (h : Metric.closedBall c r ⊆ Metric.closedBall c' R) : r ≤ R := by
  have he : ‖Erdos99.unitVec 0‖ = 1 := Erdos99.norm_unitVec 0
  have h1 : c + r • Erdos99.unitVec 0 ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs,
      abs_of_nonneg hr]
  have h2 : c - r • Erdos99.unitVec 0 ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, he, mul_one,
      Real.norm_eq_abs, abs_of_nonneg hr]
  have h3 := Metric.mem_closedBall.1 (h h1)
  have h4 := Metric.mem_closedBall.1 (h h2)
  have h5 : dist (c + r • Erdos99.unitVec 0) (c - r • Erdos99.unitVec 0) = 2 * r := by
    have e : c + r • Erdos99.unitVec 0 - (c - r • Erdos99.unitVec 0) = (2 * r) • Erdos99.unitVec 0 := by
      rw [two_mul, add_smul]
      abel
    rw [dist_eq_norm, e, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have h6 := dist_triangle_right (c + r • Erdos99.unitVec 0) (c - r • Erdos99.unitVec 0) c'
  linarith

theorem bddAbove_inRadii {K : Set ℝ²} (hK : Bornology.IsBounded K) :
    BddAbove {r : ℝ | ∃ c : ℝ², Metric.closedBall c r ⊆ K} := by
  obtain ⟨R, hR0, hR⟩ := exists_closedBall_zero hK
  refine ⟨R, ?_⟩
  rintro r ⟨c, hc⟩
  rcases lt_or_ge r 0 with h | h
  · linarith
  · exact le_of_closedBall_subset h (hc.trans hR)

theorem le_inRadius {K : Set ℝ²} (hK : Bornology.IsBounded K) {c : ℝ²} {r : ℝ}
    (h : Metric.closedBall c r ⊆ K) : r ≤ inRadius K :=
  le_csSup (bddAbove_inRadii hK) ⟨c, h⟩

theorem half_dist_le_encRadius {K : Set ℝ²} (hK : Bornology.IsBounded K) {x y : ℝ²} (hx : x ∈ K)
    (hy : y ∈ K) : dist x y / 2 ≤ encRadius K := by
  apply le_csInf
  · obtain ⟨R, -, hR⟩ := exists_closedBall_zero hK
    exact ⟨R, 0, hR⟩
  · rintro r ⟨c, hc⟩
    have h1 := Metric.mem_closedBall.1 (hc hx)
    have h2 := Metric.mem_closedBall.1 (hc hy)
    have h3 := dist_triangle_right x y c
    linarith

theorem dist_le_of_constWidth {K : Set ℝ²} (hne : K.Nonempty) (hK : Bornology.IsBounded K) {D : ℝ}
    (hw : ∀ u : ℝ², ‖u‖ = 1 → dirWidth K u = D) : 0 ≤ D ∧ ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D := by
  obtain ⟨k, hk⟩ := hne
  have hD : 0 ≤ D := by
    have h0 := inner_le_dirWidth hK hk hk (Erdos99.unitVec 0)
    rw [sub_self, inner_zero_left, hw _ (Erdos99.norm_unitVec 0)] at h0
    exact h0
  exact ⟨hD, fun x hx y hy => dist_le_of_dirWidth_le hK hD (fun v hv => (hw v hv).le) hx hy⟩

/-- If every two points of `K` are at most `D` apart and `B̄(c, r) ⊆ K` (`r ≥ 0`), then `K ⊆ B̄(c, D − r)`. -/
theorem subset_closedBall_of_closedBall_subset {K : Set ℝ²} {D : ℝ} (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    {c : ℝ²} {r : ℝ} (hr : 0 ≤ r) (h : Metric.closedBall c r ⊆ K) : K ⊆ Metric.closedBall c (D - r) := by
  intro y hy
  rw [Metric.mem_closedBall]
  rcases eq_or_ne y c with hyc | hyc
  · rw [hyc, dist_self]
    have he : ‖Erdos99.unitVec 0‖ = 1 := Erdos99.norm_unitVec 0
    have h1 : c + r • Erdos99.unitVec 0 ∈ Metric.closedBall c r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs,
        abs_of_nonneg hr]
    have h2 : c - r • Erdos99.unitVec 0 ∈ Metric.closedBall c r := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, he, mul_one,
        Real.norm_eq_abs, abs_of_nonneg hr]
    have h3 := hD _ (h h1) _ (h h2)
    have h5 : dist (c + r • Erdos99.unitVec 0) (c - r • Erdos99.unitVec 0) = 2 * r := by
      have e : c + r • Erdos99.unitVec 0 - (c - r • Erdos99.unitVec 0) = (2 * r) • Erdos99.unitVec 0 := by
        rw [two_mul, add_smul]
        abel
      rw [dist_eq_norm, e, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  · have hn : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hyc)
    set u : ℝ² := (1 / ‖y - c‖) • (y - c) with hu
    have hu1 : ‖u‖ = 1 := by
      rw [hu, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hn)]
      exact one_div_mul_cancel hn.ne'
    have hyu : inner ℝ (y - c) u = ‖y - c‖ := by
      rw [hu, real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc, one_div_mul_cancel hn.ne',
        one_mul]
    have hz : c - r • u ∈ Metric.closedBall c r := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu1, mul_one,
        Real.norm_eq_abs, abs_of_nonneg hr]
    have hyz := hD y hy _ (h hz)
    have h1 : inner ℝ (y - (c - r • u)) u ≤ dist y (c - r • u) := by
      rw [dist_eq_norm]
      have h0 := real_inner_le_norm (y - (c - r • u)) u
      rwa [hu1, mul_one] at h0
    have h2 : inner ℝ (y - (c - r • u)) u = ‖y - c‖ + r := by
      have e1 : y - (c - r • u) = (y - c) + r • u := by abel
      rw [e1, inner_add_left, real_inner_smul_left, hyu, real_inner_self_eq_norm_sq, hu1]
      ring
    rw [dist_eq_norm]
    linarith

/-- For a non-empty `K` with every two points at most `D` apart: `inRadius K ≤ D − encRadius K`. -/
theorem inRadius_le_sub {K : Set ℝ²} (hne : K.Nonempty) {D : ℝ} (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) :
    inRadius K ≤ D - encRadius K := by
  obtain ⟨k, hk⟩ := hne
  have hRD : encRadius K ≤ D := encRadius_le ⟨k, hk⟩ (fun y hy => Metric.mem_closedBall.2 (hD y hy k hk))
  unfold inRadius
  apply csSup_le
  · refine ⟨0, k, ?_⟩
    rw [Metric.closedBall_zero]
    exact Set.singleton_subset_iff.2 hk
  · rintro r ⟨c, hc⟩
    rcases lt_or_ge r 0 with h | h
    · linarith
    · have h2 := encRadius_le ⟨k, hk⟩ (subset_closedBall_of_closedBall_subset hD h hc)
      linarith

/-- **The incircle of a body of constant width.** A compact convex non-empty `K` of constant width `D` inside
`B̄(o, R)` holds `B̄(o, D − R)`. -/
theorem closedBall_subset_of_constWidth {K : Set ℝ²} (hne : K.Nonempty) (hK : IsCompact K) (hconv : Convex ℝ K)
    {D : ℝ} (hw : ∀ u : ℝ², ‖u‖ = 1 → dirWidth K u = D) {o : ℝ²} {R : ℝ}
    (hKR : K ⊆ Metric.closedBall o R) : Metric.closedBall o (D - R) ⊆ K := by
  intro x hx
  by_contra hxK
  obtain ⟨p, hpK, hp⟩ := exists_norm_eq_iInf_of_complete_convex hne hK.isComplete hconv x
  have hsep := (norm_eq_iInf_iff_real_inner_le_zero hconv hpK).1 hp
  have hxp : x - p ≠ 0 := by
    intro h0
    apply hxK
    rw [sub_eq_zero.1 h0]
    exact hpK
  have he : 0 < ‖x - p‖ := norm_pos_iff.2 hxp
  set u : ℝ² := (1 / ‖x - p‖) • (x - p) with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 he)]
    exact one_div_mul_cancel he.ne'
  have hxpu : inner ℝ (x - p) u = ‖x - p‖ := by
    rw [hu, real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc, one_div_mul_cancel he.ne',
      one_mul]
  -- every point of `K` lies on the near side of the line through `p` normal to `u`
  have hside : ∀ a ∈ K, inner ℝ (a - p) u ≤ 0 := by
    intro a ha
    rw [hu, real_inner_smul_right, real_inner_comm (x - p) (a - p)]
    exact mul_nonpos_of_nonneg_of_nonpos (one_div_pos.2 he).le (hsep a ha)
  -- a chord of `K` in the direction `u` longer than `D − ‖x − p‖`
  have hbd : Bornology.IsBounded K := hK.isBounded
  have hSne : ((fun q : ℝ² × ℝ² => inner ℝ (q.1 - q.2) u) '' (K ×ˢ K)).Nonempty := (hne.prod hne).image _
  have hlt : D - ‖x - p‖ < dirWidth K u := by
    rw [hw u hu1]
    linarith
  obtain ⟨_, ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩, hab⟩ := exists_lt_of_lt_csSup hSne hlt
  have ha' : a ∈ K := ha
  have hb' : b ∈ K := hb
  have hab' : D - ‖x - p‖ < inner ℝ (a - b) u := hab
  have h1 := hside a ha'
  have h2 : inner ℝ (x - b) u = inner ℝ (x - p) u + inner ℝ (a - b) u - inner ℝ (a - p) u := by
    simp only [inner_sub_left]
    ring
  have h3 : inner ℝ (x - b) u ≤ ‖x - b‖ := by
    have h0 := real_inner_le_norm (x - b) u
    rwa [hu1, mul_one] at h0
  have h4 : ‖x - b‖ ≤ D := by
    rw [← dist_eq_norm]
    have hxo : dist x o ≤ D - R := Metric.mem_closedBall.1 hx
    have hbo : dist b o ≤ R := Metric.mem_closedBall.1 (hKR hb')
    have h5 := dist_triangle x o b
    rw [dist_comm o b] at h5
    linarith
  linarith

/-- **Concentric circles, `r + R = D`** (Eggleston ch. 7): for a compact convex non-empty `K` of constant width `D`,
the disc of radius `D − encRadius K` about `encCentre K` lies in `K`, and `inRadius K = D − encRadius K`. -/
theorem constWidth_incircle {K : Set ℝ²} (hne : K.Nonempty) (hK : IsCompact K) (hconv : Convex ℝ K) {D : ℝ}
    (hw : ∀ u : ℝ², ‖u‖ = 1 → dirWidth K u = D) :
    Metric.closedBall (encCentre K) (D - encRadius K) ⊆ K ∧ inRadius K = D - encRadius K := by
  have hsub := closedBall_subset_of_constWidth hne hK hconv hw (encCentre_spec hK hne)
  obtain ⟨-, hD⟩ := dist_le_of_constWidth hne hK.isBounded hw
  exact ⟨hsub, le_antisymm (inRadius_le_sub hne hD) (le_inRadius hK.isBounded hsub)⟩

theorem interior_nonempty_of_closedBall_subset {K : Set ℝ²} {c : ℝ²} {r : ℝ} (hr : 0 < r)
    (h : Metric.closedBall c r ⊆ K) : (interior K).Nonempty :=
  ⟨c, interior_mono h (Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr))⟩

end Erdos99Lean
