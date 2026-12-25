module

public import Erdos99Lean.Caps

@[expose] public section

/-!
# Erdős 99 in Lean, Lean twin push LC14: `CAPS:C5` (a), the count of cap rattlers

Workspace file `data/erdos-99/lean/Erdos99Lean/CapsCount.lean` (Lean push LC14, 2026-12-16).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Rows proposed (the registry holds the reviewed verdict)

* `CAPS:C5` (a) (`data/erdos-99/g3/CAPS.md`, Theorem C5 (a) and its proof): if every edge of `conv T` has length at
  most `L` and `σ̄(L) < π`, the caps hold at most `(2/√3)·(πD·L/4)·tan(σ̄(L)/2) + 8D` rattlers; with `L = εD` and
  `n ≥ (π/(2√3))D²(1 − o(1))`, at most `ε·τ·(1 + θ)·n + 8D` with `τ = tan(σ̄(εD)/2)`.
  - The per-cap packing and Steiner step, for a cap that is the hull of a finite set in convex position:
    `card_mul_le_cap`, `card_le_cap`.
  - The summation over caps: `c5a_sum`, `c5a_caps`, and the fraction form `c5a_frac`.
  - The step from C2 (b) and C4 to the cap areas: `tan_half_le_tan_half`, `sigmaBar_mono`, `cap_area_le`.
  - Taken as hypotheses (the write-up's prose glue): the caps' total perimeter `≤ 2πD` (hull arcs disjoint, Barbier),
    their number `≤ πD`, their chords' total `≤ πD`, and each cap's area at most its triangle's.
  - Left: the limit `σ̄(εD) → 2 arcsin ε`, so `τ → tan(arcsin ε)`.

## Credit

The proof is the write-up's (`CAPS.md`, C5 (a)). Uses our modules: `TruncCells.lean`'s `card_mul_le_volume` (the
packing count of P-Theorem 11's truncated cells, on the Factory's `E99.DensityBound.voronoiCell` and
`volume_voronoiCell_ge`, Apache-2.0), `Collars.lean`'s Steiner bound `volume_minkBall_le` (LC8), `PolyPerimeter.lean`'s
`cornerPerimeter`, `ConvexPerimeter.lean`'s `planeArea`. From Mathlib: `Real.pi_lt_d4`, `Real.arcsin_le_arcsin`,
`Real.strictMonoOn_tan`.

## Theorems, in plain words

* **`card_mul_le_cap`**: `A` 1-separated, `Y ⊆ A` with every point in `conv X`, `X` in convex position with at least
  3 points: `|Y|·√3/2 ≤ area(conv X) + (1/√3)·per(X) + π/3`.
* **`card_le_cap`**: the same as `|Y| ≤ (2/√3)·(area(conv X) + per(X)/√3 + π/3)` (the write-up's per-cap bound).
* **`c5a_sum`**: over a finite family of caps `i` with `r_i ≤ (2/√3)(area_i + per_i/√3 + π/3)`,
  `area_i ≤ (ℓ_i²/4)·τ`, `0 ≤ ℓ_i ≤ L`, `Σ per_i ≤ 2πD`, `Σ ℓ_i ≤ πD` and at most `πD` caps (`D, L, τ ≥ 0`):
  `Σ r_i ≤ (2/√3)·(πD·L/4)·τ + 8D`. The constant: `4π/3 + 2π²/(3√3) < 7.988 < 8`.
* **`c5a_caps`**: `c5a_sum` with the caps as hulls `conv X_i` and their rattlers `Y_i ⊆ A`: `Σ |Y_i|` has the same
  bound, given `area(conv X_i) ≤ (ℓ_i²/4)·τ`, `Σ per(X_i) ≤ 2πD` and the rest.
* **`c5a_frac`**: with `L = εD` (`ε ≥ 0`) and `(π/(2√3))·D² ≤ (1 + θ)·n` (`θ ≥ 0`): `Σ r_i ≤ ε·τ·(1 + θ)·n + 8D`.
* `tan_half_le_tan_half`: `0 ≤ a ≤ b < π` gives `tan(a/2) ≤ tan(b/2)`.
* `sigmaBar_mono`: `σ̄(ℓ) = 2κ + 2 arcsin(min(1, ℓ/(2m)))` (C4's form, `m > 0`) is monotone in `ℓ`.
* `cap_area_le`: an area at most `(ℓ²/4)·tan((α + β)/2)` (C2 (b)), with `0 ≤ α + β ≤ s < π` (C4), is at most
  `(ℓ²/4)·tan(s/2)`.

Dialect: the site checker's (`context/checker-rules.md`); the Lean catch-up is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### One cap: packing and Steiner -/

/-- **Per-cap count:** the rattlers `Y ⊆ A` inside a cap `conv X` have `|Y|·√3/2 ≤ area + per/√3 + π/3`. -/
theorem card_mul_le_cap {A Y X : Finset ℝ²} (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y) (hYA : Y ⊆ A)
    (hX : InConvexPosition X) (h3 : 3 ≤ X.card) (hY : ∀ y ∈ Y, y ∈ convexHull ℝ (X : Set ℝ²)) :
    (Y.card : ℝ) * (Real.sqrt 3 / 2) ≤ planeArea (convexHull ℝ (X : Set ℝ²)) +
      (Real.sqrt 3)⁻¹ * cornerPerimeter X + Real.pi / 3 := by
  set ρ : ℝ := (Real.sqrt 3)⁻¹ with hρdef
  have hρ : 0 ≤ ρ := by positivity
  have hρ2 : ρ * ρ = 1 / 3 := by
    rw [hρdef, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hcell : ∀ y ∈ Y, E99.DensityBound.voronoiCell A y ⊆ minkBall (convexHull ℝ (X : Set ℝ²)) ρ := by
    intro y hy z hz
    refine ⟨y, hY y hy, ?_⟩
    have h1 : dist z y ^ 2 < 1 / 3 := hz.1
    by_contra hc
    push Not at hc
    have h2 := mul_self_lt_mul_self hρ hc
    nlinarith
  have hV := card_mul_le_volume hsep hYA hcell
  have hM := volume_minkBall_le hX h3 hρ
  have hfin : MeasureTheory.volume (convexHull ℝ (X : Set ℝ²)) ≠ ⊤ :=
    ((X.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).measure_lt_top).ne
  have hper0 : 0 ≤ cornerPerimeter X := Finset.sum_nonneg fun a _ => norm_nonneg _
  have hs : 0 ≤ ρ * cornerPerimeter X + Real.pi * ρ ^ 2 := by positivity
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hs] at hM
  have hle := hV.trans hM
  rw [ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg hs)] at hle
  have harea : (MeasureTheory.volume (convexHull ℝ (X : Set ℝ²))).toReal =
      planeArea (convexHull ℝ (X : Set ℝ²)) := rfl
  have hpi : Real.pi * ρ ^ 2 = Real.pi / 3 := by
    rw [sq, hρ2]
    ring
  rw [harea, hpi] at hle
  linarith

/-- **`CAPS:C5` (a), per cap:** `|Y| ≤ (2/√3)·(area(conv X) + per(X)/√3 + π/3)`. -/
theorem card_le_cap {A Y X : Finset ℝ²} (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y) (hYA : Y ⊆ A)
    (hX : InConvexPosition X) (h3 : 3 ≤ X.card) (hY : ∀ y ∈ Y, y ∈ convexHull ℝ (X : Set ℝ²)) :
    (Y.card : ℝ) ≤ 2 / Real.sqrt 3 *
      (planeArea (convexHull ℝ (X : Set ℝ²)) + cornerPerimeter X / Real.sqrt 3 + Real.pi / 3) := by
  have h := card_mul_le_cap hsep hYA hX h3 hY
  have hinv : (Real.sqrt 3)⁻¹ * cornerPerimeter X = cornerPerimeter X / Real.sqrt 3 := by
    rw [div_eq_inv_mul]
  rw [hinv] at h
  have key : (Y.card : ℝ) = (Y.card : ℝ) * (Real.sqrt 3 / 2) * (2 / Real.sqrt 3) := by
    rw [mul_assoc, div_mul_div_comm, mul_comm (Real.sqrt 3) 2,
      div_self (show (2 : ℝ) * Real.sqrt 3 ≠ 0 by positivity), mul_one]
  rw [key, mul_comm (2 / Real.sqrt 3)]
  exact mul_le_mul_of_nonneg_right h (by positivity)

/- ### The summation over caps -/

/-- **`CAPS:C5` (a), the sum:** `Σ r_i ≤ (2/√3)·(πD·L/4)·τ + 8D`. -/
theorem c5a_sum {ι : Type*} (I : Finset ι) (r area per ℓ : ι → ℝ) {D L τ : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hτ : 0 ≤ τ)
    (hr : ∀ i ∈ I, r i ≤ 2 / Real.sqrt 3 * (area i + per i / Real.sqrt 3 + Real.pi / 3))
    (harea : ∀ i ∈ I, area i ≤ ℓ i ^ 2 / 4 * τ) (hℓ : ∀ i ∈ I, 0 ≤ ℓ i ∧ ℓ i ≤ L)
    (hper : ∑ i ∈ I, per i ≤ 2 * Real.pi * D) (hℓsum : ∑ i ∈ I, ℓ i ≤ Real.pi * D)
    (hcard : (I.card : ℝ) ≤ Real.pi * D) :
    ∑ i ∈ I, r i ≤ 2 / Real.sqrt 3 * (Real.pi * D * L / 4 * τ) + 8 * D := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hw : 0 < (Real.sqrt 3)⁻¹ := inv_pos.2 hs
  have hw2 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by
    rw [← mul_inv, hs2]
    norm_num
  have hws : (Real.sqrt 3)⁻¹ * Real.sqrt 3 = 1 := inv_mul_cancel₀ hs.ne'
  have hslo : 1.732 < Real.sqrt 3 := by nlinarith
  have hwlt : (Real.sqrt 3)⁻¹ < 0.5774 := by nlinarith
  have hr' : ∀ i ∈ I, r i ≤ 2 * (Real.sqrt 3)⁻¹ * area i + 2 / 3 * per i +
      2 * Real.pi / 3 * (Real.sqrt 3)⁻¹ := by
    intro i hi
    have h := hr i hi
    have e : 2 / Real.sqrt 3 * (area i + per i / Real.sqrt 3 + Real.pi / 3) =
        2 * (Real.sqrt 3)⁻¹ * area i + 2 / 3 * per i + 2 * Real.pi / 3 * (Real.sqrt 3)⁻¹ := by
      rw [div_eq_mul_inv 2 (Real.sqrt 3), div_eq_mul_inv (per i) (Real.sqrt 3)]
      linear_combination (2 * per i) * hw2
    linarith
  have h1 : ∑ i ∈ I, r i ≤ ∑ i ∈ I, (2 * (Real.sqrt 3)⁻¹ * area i + 2 / 3 * per i +
      2 * Real.pi / 3 * (Real.sqrt 3)⁻¹) := Finset.sum_le_sum hr'
  have hsum : ∑ i ∈ I, (2 * (Real.sqrt 3)⁻¹ * area i + 2 / 3 * per i + 2 * Real.pi / 3 * (Real.sqrt 3)⁻¹) =
      2 * (Real.sqrt 3)⁻¹ * ∑ i ∈ I, area i + 2 / 3 * ∑ i ∈ I, per i +
        (I.card : ℝ) * (2 * Real.pi / 3 * (Real.sqrt 3)⁻¹) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
  rw [hsum] at h1
  have h2 : ∑ i ∈ I, area i ≤ L * τ / 4 * ∑ i ∈ I, ℓ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨h0, hL'⟩ := hℓ i hi
    have ha := harea i hi
    have hsq : ℓ i ^ 2 ≤ L * ℓ i := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hsq hτ]
  have hLτ : 0 ≤ L * τ / 4 := div_nonneg (mul_nonneg hL hτ) (by norm_num)
  have h3 : L * τ / 4 * ∑ i ∈ I, ℓ i ≤ L * τ / 4 * (Real.pi * D) := mul_le_mul_of_nonneg_left hℓsum hLτ
  have hA : 2 * (Real.sqrt 3)⁻¹ * ∑ i ∈ I, area i ≤ 2 * (Real.sqrt 3)⁻¹ * (L * τ / 4 * (Real.pi * D)) :=
    mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
  have hC : (I.card : ℝ) * (2 * Real.pi / 3 * (Real.sqrt 3)⁻¹) ≤
      Real.pi * D * (2 * Real.pi / 3 * (Real.sqrt 3)⁻¹) :=
    mul_le_mul_of_nonneg_right hcard (by positivity)
  have hπ := Real.pi_lt_d4
  have hpp : Real.pi * Real.pi < 3.1416 * 3.1416 := mul_self_lt_mul_self Real.pi_pos.le hπ
  have hppw : Real.pi * Real.pi * (Real.sqrt 3)⁻¹ ≤ 3.1416 * 3.1416 * 0.5774 :=
    mul_le_mul hpp.le hwlt.le hw.le (by norm_num)
  have hconst : 4 * Real.pi / 3 + 2 * (Real.pi * Real.pi * (Real.sqrt 3)⁻¹) / 3 ≤ 8 := by linarith
  have hK : (4 * Real.pi / 3 + 2 * (Real.pi * Real.pi * (Real.sqrt 3)⁻¹) / 3) * D ≤ 8 * D :=
    mul_le_mul_of_nonneg_right hconst hD
  have e : 2 / Real.sqrt 3 * (Real.pi * D * L / 4 * τ) =
      2 * (Real.sqrt 3)⁻¹ * (L * τ / 4 * (Real.pi * D)) := by ring
  rw [e]
  linarith

/-- **`CAPS:C5` (a) for caps given as hulls:** the rattlers `Y_i ⊆ A` in caps `conv X_i` number at most
`(2/√3)·(πD·L/4)·τ + 8D` in all. -/
theorem c5a_caps {ι : Type*} (I : Finset ι) {A : Finset ℝ²} (X Y : ι → Finset ℝ²) (ℓ : ι → ℝ) {D L τ : ℝ}
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y) (hYA : ∀ i ∈ I, Y i ⊆ A)
    (hX : ∀ i ∈ I, InConvexPosition (X i)) (h3 : ∀ i ∈ I, 3 ≤ (X i).card)
    (hY : ∀ i ∈ I, ∀ y ∈ Y i, y ∈ convexHull ℝ (X i : Set ℝ²)) (hD : 0 ≤ D) (hL : 0 ≤ L) (hτ : 0 ≤ τ)
    (harea : ∀ i ∈ I, planeArea (convexHull ℝ (X i : Set ℝ²)) ≤ ℓ i ^ 2 / 4 * τ)
    (hℓ : ∀ i ∈ I, 0 ≤ ℓ i ∧ ℓ i ≤ L) (hper : ∑ i ∈ I, cornerPerimeter (X i) ≤ 2 * Real.pi * D)
    (hℓsum : ∑ i ∈ I, ℓ i ≤ Real.pi * D) (hcard : (I.card : ℝ) ≤ Real.pi * D) :
    ∑ i ∈ I, ((Y i).card : ℝ) ≤ 2 / Real.sqrt 3 * (Real.pi * D * L / 4 * τ) + 8 * D :=
  c5a_sum I (fun i => ((Y i).card : ℝ)) (fun i => planeArea (convexHull ℝ (X i : Set ℝ²)))
    (fun i => cornerPerimeter (X i)) ℓ hD hL hτ
    (fun i hi => card_le_cap hsep (hYA i hi) (hX i hi) (h3 i hi) (hY i hi)) harea hℓ hper hℓsum hcard

/-- **`CAPS:C5` (a), the fraction form:** with `L = εD` and `(π/(2√3))·D² ≤ (1 + θ)·n`,
`Σ r_i ≤ ε·τ·(1 + θ)·n + 8D`. -/
theorem c5a_frac {ι : Type*} (I : Finset ι) (r area per ℓ : ι → ℝ) {D ε τ θ n : ℝ} (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hτ : 0 ≤ τ)
    (hr : ∀ i ∈ I, r i ≤ 2 / Real.sqrt 3 * (area i + per i / Real.sqrt 3 + Real.pi / 3))
    (harea : ∀ i ∈ I, area i ≤ ℓ i ^ 2 / 4 * τ) (hℓ : ∀ i ∈ I, 0 ≤ ℓ i ∧ ℓ i ≤ ε * D)
    (hper : ∑ i ∈ I, per i ≤ 2 * Real.pi * D) (hℓsum : ∑ i ∈ I, ℓ i ≤ Real.pi * D)
    (hcard : (I.card : ℝ) ≤ Real.pi * D) (hn : Real.pi / (2 * Real.sqrt 3) * D ^ 2 ≤ (1 + θ) * n) :
    ∑ i ∈ I, r i ≤ ε * τ * (1 + θ) * n + 8 * D := by
  have h := c5a_sum I r area per ℓ hD (mul_nonneg hε hD) hτ hr harea hℓ hper hℓsum hcard
  have e : 2 / Real.sqrt 3 * (Real.pi * D * (ε * D) / 4 * τ) =
      ε * τ * (Real.pi / (2 * Real.sqrt 3) * D ^ 2) := by ring
  have hm : ε * τ * (Real.pi / (2 * Real.sqrt 3) * D ^ 2) ≤ ε * τ * ((1 + θ) * n) :=
    mul_le_mul_of_nonneg_left hn (mul_nonneg hε hτ)
  rw [e] at h
  have e2 : ε * τ * ((1 + θ) * n) = ε * τ * (1 + θ) * n := by ring
  linarith

/- ### From C2 (b) and C4 to the cap areas -/

/-- `tan(a/2) ≤ tan(b/2)` for `0 ≤ a ≤ b < π`. -/
theorem tan_half_le_tan_half {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < Real.pi) :
    Real.tan (a / 2) ≤ Real.tan (b / 2) :=
  Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos], by linarith⟩
    ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)

/-- C4's `σ̄(ℓ) = 2κ + 2 arcsin(min(1, ℓ/(2m)))` is monotone in `ℓ` (`m > 0`). -/
theorem sigmaBar_mono {κ m ℓ ℓ' : ℝ} (hm : 0 < m) (h : ℓ ≤ ℓ') :
    2 * κ + 2 * Real.arcsin (min 1 (ℓ / (2 * m))) ≤ 2 * κ + 2 * Real.arcsin (min 1 (ℓ' / (2 * m))) := by
  have h1 : ℓ / (2 * m) ≤ ℓ' / (2 * m) := div_le_div_of_nonneg_right h (by linarith)
  have h2 : min 1 (ℓ / (2 * m)) ≤ min 1 (ℓ' / (2 * m)) :=
    le_min (min_le_left _ _) ((min_le_right _ _).trans h1)
  have h3 := Real.arcsin_le_arcsin h2
  linarith

/-- **Cap area from C2 (b) and C4:** an area at most `(ℓ²/4)·tan((α + β)/2)`, with `0 ≤ α + β ≤ s < π`, is at most
`(ℓ²/4)·tan(s/2)`. -/
theorem cap_area_le {area ℓ a b s : ℝ} (hA : area ≤ ℓ ^ 2 / 4 * Real.tan ((a + b) / 2)) (hab : 0 ≤ a + b)
    (hs : a + b ≤ s) (hsπ : s < Real.pi) :
    area ≤ ℓ ^ 2 / 4 * Real.tan (s / 2) := by
  have ht := tan_half_le_tan_half hab hs hsπ
  have hℓ : 0 ≤ ℓ ^ 2 / 4 := by positivity
  have := mul_le_mul_of_nonneg_left ht hℓ
  linarith

end Erdos99Lean
