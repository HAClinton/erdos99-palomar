module

public import E99Hoop.Interfaces.HoopLimit
public import E99Hoop.Interfaces.OneLattice
public import E99Hoop.Interfaces.Wave

@[expose] public section

/-!
# Interface: the prices on finite windows (Sections 3.3, 6.2, 6.4 of the text, Proposition B of GAIN30)

All statements speak of one finite set `Y` with a Delaunay triangulation `𝒯`; no limit, no sequence. Every excess is counted by centroids (`exIn`).

* `WindowPrice b` ((3.8), Proposition 3.10): a boundary between two lattices costs at least `b` per unit of length;
* `RimWindowPrice b` (Proposition 3.11): so does a rim over a lattice whose rows aren't parallel to the sides;
* `FlatRunWall` (Lemma 6.2): a flat run of the rim over its lattice costs at least `w`;
* `ZigzagWall` (Lemma 6.4): windows with normals that add up to the vertical make a wall that carries the unit row;
* `BoxPrice` (Proposition B, with fix B1 of referee sk293): good boxes near 30° cost at least `c_* - ε` per unit of length.
-/

open scoped EuclideanGeometry Topology
open Real

namespace E99Hoop

noncomputable section

open Classical in
/-- The excess of the triangles with centroid in `U`. -/
def exIn (𝒯 : Finset (Finset ℝ²)) (U : Set ℝ²) : ℝ := ∑ T ∈ 𝒯 with centroid T ∈ U, exF T

/-- The rectangle `{|⟨z - z₀, e φ⟩| ≤ l, a ≤ ⟨z - z₀, e(φ + 90°)⟩ ≤ c}`: `e φ` points along it, `e(φ + 90°)` across. -/
def slab (z₀ : ℝ²) (φ l a c : ℝ) : Set ℝ² :=
  {z | |(inner ℝ (z - z₀) (e φ) : ℝ)| ≤ l ∧ a ≤ (inner ℝ (z - z₀) (e (φ + π / 2)) : ℝ) ∧ (inner ℝ (z - z₀) (e (φ + π / 2)) : ℝ) ≤ c}

/-- **(3.8), the finite form of Proposition 3.10.** In a window of length `ℓ` and half height `5hℓ` two unit lattices, turned against each other, fit `Y` on the two
collars at the distances `hℓ` to `5hℓ` from the middle line. The excess of the window is at least `bℓ`, up to the errors named. -/
def WindowPrice (b : ℝ) : Prop :=
  ∃ σ₀ > 0, ∃ C : ℝ, ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)), Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 →
    ∀ (z₀ : ℝ²) (φ ℓ h σ m θ θ' : ℝ) (o o' : ℝ²), 1 ≤ ℓ → 0 < h → h ≤ 1 / 8 → 100 ≤ h * ℓ → 0 ≤ σ → σ ≤ σ₀ → 0 ≤ m → 0 < tiltDist θ θ' →
      CleanOn 𝒯 (slab z₀ φ (ℓ / 2 + 10) (-(5 * h * ℓ) - 10) (5 * h * ℓ + 10)) →
      Fits (unitLattice θ o) Y (slab z₀ φ (ℓ / 2 + 10) (h * ℓ) (5 * h * ℓ)) σ m →
      Fits (unitLattice θ' o') Y (slab z₀ φ (ℓ / 2 + 10) (-(5 * h * ℓ)) (-(h * ℓ))) σ m →
      b * ℓ - C * (1 / tiltDist θ θ' + σ * ℓ + m / (h * ℓ) + h * ℓ + 1) ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(5 * h * ℓ)) (5 * h * ℓ))

/-- **The finite form of Proposition 3.11.** `e φ` is the outer normal turned by -90°, the rim runs within `hℓ/8` of the line through `z₀`, a unit lattice fits on the
collar at depths `hℓ/2` to `3hℓ`, and every side of the hull there keeps the distance `ζ` from the rows of the lattice. -/
def RimWindowPrice (b : ℝ) : Prop :=
  ∃ σ₀ > 0, ∃ C : ℝ, ∀ (A : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)), Erdos99Lean.IsBareHoop A → IsDelaunay A 𝒯 → (∀ T ∈ 𝒯, AdmissibleF T) →
    ∀ (z₀ : ℝ²) (φ ℓ h σ m ζ θ : ℝ) (o : ℝ²), 1 ≤ ℓ → 0 < h → h ≤ 1 / 8 → 100 ≤ h * ℓ → 0 ≤ σ → σ ≤ σ₀ → 0 ≤ m → 0 < ζ →
      slab z₀ φ (ℓ / 2 + 10) (-(3 * h * ℓ) - 10) (-(h * ℓ / 8)) ⊆ hull A →
      (∀ z ∈ hull A, |(inner ℝ (z - z₀) (e φ) : ℝ)| ≤ ℓ / 2 + 10 → (inner ℝ (z - z₀) (e (φ + π / 2)) : ℝ) ≤ h * ℓ / 8) →
      Fits (unitLattice θ o) A (slab z₀ φ (ℓ / 2 + 10) (-(3 * h * ℓ)) (-(h * ℓ / 2))) σ m →
      (∀ p ∈ A, ∀ β : ℝ, p + e β ∈ A → segment ℝ p (p + e β) ⊆ frontier (hull A) →
        p ∈ slab z₀ φ (ℓ / 2 + 10) (-(h * ℓ / 8)) (h * ℓ / 8) → ζ ≤ tiltDist β θ) →
      b * ℓ - C * (1 / ζ + σ * ℓ + m / (h * ℓ) + h * ℓ + 1) ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(3 * h * ℓ)) (h * ℓ / 8))

/-- `v 0, …, v N` are consecutive vertices of the hull of `A`, counterclockwise, joined by unit sides. -/
def IsRun (A : Finset ℝ²) (v : ℕ → ℝ²) (N : ℕ) : Prop :=
  (∀ j ≤ N, v j ∈ A) ∧ ∀ j < N, dist (v j) (v (j + 1)) = 1 ∧ ∀ p ∈ A, 0 ≤ cross (v (j + 1) - v j) (p - v j)

/-- `col(Q)`: the part of the hull between the radii from `c` to the two ends of the run (a sector of less than 180°). -/
def col (A : Finset ℝ²) (c : ℝ²) (v : ℕ → ℝ²) (N : ℕ) : Set ℝ² :=
  {z ∈ hull A | 0 ≤ cross (v 0 - c) (z - c) ∧ 0 ≤ cross (z - c) (v N - c)}

/-- The depth of a point: its distance from the frontier of the hull. -/
def depth (A : Finset ℝ²) (z : ℝ²) : ℝ := Metric.infDist z (frontier (hull A))

/-- The part of a set at distance at least 10 from the two end radii of a column. -/
def awayFromEnds (c : ℝ²) (v : ℕ → ℝ²) (N : ℕ) : Set ℝ² :=
  {z | 10 ≤ Metric.infDist z (segment ℝ c (v 0)) ∧ 10 ≤ Metric.infDist z (segment ℝ c (v N))}

/-- **Lemma 6.2.** `c` is the centre of the hoop (C5). The chord of the run has the direction `β`, the lattice the direction `β - τ` up to `10η/N`. -/
def FlatRunWall : Prop :=
  ∃ η₁ > 0, ∃ C : ℝ, ∀ τ₀ : ℝ, GoodTilt τ₀ → ∀ η : ℝ, 0 < η → η ≤ η₁ → ∃ r > 0, ∃ R₁ : ℝ, 40 ≤ R₁ ∧
    ∀ (A : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (c : ℝ²) (v : ℕ → ℝ²) (N : ℕ) (h β d τ θ : ℝ) (o : ℝ²),
      Erdos99Lean.IsMinimalOptimum A.card A → Erdos99Lean.IsBareHoop A → IsDelaunay A 𝒯 →
      (∀ a ∈ A, a ∈ frontier (hull A) → |dist a c - Metric.diam (A : Set ℝ²) / 2| ≤ 1.1 * √(Metric.diam (A : Set ℝ²))) →
      IsRun A v N → (N : ℝ) ≤ Metric.diam (A : Set ℝ²) / 4 → R₁ / η ≤ N → 0 < h → h ≤ 1 / 8 → 110 ≤ h * N →
      0 < d → v N - v 0 = d • e β → (∀ j ≤ N, |cross (e β) (v j - v 0)| ≤ η) →
      Fits (unitLattice θ o) A ({z ∈ col A c v N | h * N ≤ depth A z ∧ depth A z ≤ 2 * h * N} ∩ awayFromEnds c v N) η (η * h * (N : ℝ) ^ 2) →
      GoodTilt τ → |τ - τ₀| ≤ 2 * r → tiltDist θ (β - τ) ≤ 10 * η / N →
      w τ ≤ exIn 𝒯 {z ∈ col A c v N | depth A z ≤ 3 * h * N} / N + C * (h + √η)

/-- `τ` is no coincidence angle: the lattices with rows at 0 and at `τ` have no dual vector in common but 0. -/
def NoCoincidence (τ : ℝ) : Prop := ∀ q ∈ dualLat 0, q ∈ dualLat τ → q = 0

/-- **A window in the sense of 6.4** of length `ℓ` and with `h = h_c`, for the unit normal `e(φ + 90°)`: above the line a lattice of direction 0 fits, below it one of
direction `τ`, both up to `η/ℓ`. -/
structure IsWindow (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (φ ℓ h η τ : ℝ) : Prop where
  sep : Sep (Y : Set ℝ²)
  del : IsDelaunay Y 𝒯
  clean : CleanOn 𝒯 (slab 0 φ (ℓ / 2 + 10) (-(4 * h * ℓ) - 10) (4 * h * ℓ + 10))
  up : ∃ (θ : ℝ) (o : ℝ²), tiltDist θ 0 ≤ η / ℓ ∧ Fits (unitLattice θ o) Y (slab 0 φ (ℓ / 2 + 10) (h * ℓ) (4 * h * ℓ)) η (η * h * ℓ ^ 2)
  low : ∃ (θ : ℝ) (o : ℝ²), tiltDist θ τ ≤ η / ℓ ∧ Fits (unitLattice θ o) Y (slab 0 φ (ℓ / 2 + 10) (-(4 * h * ℓ)) (-(h * ℓ))) η (η * h * ℓ ^ 2)

/-- The excess of a window. -/
def windowEx (𝒯 : Finset (Finset ℝ²)) (φ ℓ h : ℝ) : ℝ := exIn 𝒯 (slab 0 φ (ℓ / 2) (-(4 * h * ℓ)) (4 * h * ℓ))

/-- **Lemma 6.4, the wall built in it**: two windows with normals `ν₁`, `ν₂` and weights with `lam₁ν₁ + lam₂ν₂ = e_y`, laid in turn along a zigzag under the unit row, make a
wall at tilt `τ` that carries the row. (In the text `w` stands here; the wall it builds carries the row, as h4 and GAIN30, Lemma A, use.) `C` may depend on a
bound `M` of the weights. -/
def ZigzagWall : Prop :=
  ∀ M : ℝ, ∃ η₁ > 0, ∃ C : ℝ, ∀ τ₀ : ℝ, NoCoincidence τ₀ → ∀ η : ℝ, 0 < η → η ≤ η₁ → ∃ L₀ : ℝ, ∃ r > 0,
    ∀ (τ h : ℝ) (Y Y' : Finset ℝ²) (𝒯 𝒯' : Finset (Finset ℝ²)) (φ φ' ℓ ℓ' lam lam' : ℝ), |τ - τ₀| ≤ r → 0 < h → h ≤ η → η ≤ 2 * h →
      1 ≤ ℓ → 1 ≤ ℓ' → L₀ ≤ h * ℓ → L₀ ≤ h * ℓ' → IsWindow Y 𝒯 φ ℓ h η τ → IsWindow Y' 𝒯' φ' ℓ' h η τ →
      0 ≤ lam → 0 ≤ lam' → lam + lam' ≤ M → lam • e (φ + π / 2) + lam' • e (φ' + π / 2) = e (π / 2) →
      eRim τ ≤ lam * (windowEx 𝒯 φ ℓ h / ℓ) + lam' * (windowEx 𝒯' φ' ℓ' h / ℓ') + C * √η

/-- A box of length `ℓ` and height `H`, with corner `a` and with its long side in the direction `β`; the part at heights in `[y₁, y₂)`. -/
def boxPart (a : ℝ²) (β ℓ y₁ y₂ : ℝ) : Set ℝ² :=
  {z | 0 ≤ (inner ℝ (z - a) (e β) : ℝ) ∧ (inner ℝ (z - a) (e β) : ℝ) < ℓ ∧ y₁ ≤ (inner ℝ (z - a) (e (β + π / 2)) : ℝ) ∧ (inner ℝ (z - a) (e (β + π / 2)) : ℝ) < y₂}

/-- **`B` is good for `(η, x)`** (section 1 of GAIN30), with `κ`, `ϑ`, `η₂` as parameters. -/
structure GoodBox (κ ϑ η₂ η x : ℝ) (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (a : ℝ²) (β ℓ H : ℝ) : Prop where
  low : 4 * κ * ℓ ≤ H
  high : H ≤ 200 * ℓ
  /-- (G1) -/
  clean : CleanOn 𝒯 (Metric.cthickening 10 (boxPart a β ℓ 0 H))
  /-- (G2) -/
  exTop : exIn 𝒯 (boxPart a β ℓ (H - κ * ℓ) H) ≤ ϑ * ℓ
  exBot : exIn 𝒯 (boxPart a β ℓ 0 (κ * ℓ)) ≤ ϑ * ℓ
  /-- (G3) -/
  top : ∃ (θ : ℝ) (o : ℝ²), tiltDist θ β ≤ 4 * η / ℓ ∧ Fits (unitLattice θ o) Y (boxPart a β ℓ (H - κ * ℓ) H) η₂ (η₂ * κ ^ 2 * ℓ ^ 2)
  bot : ∃ (θ : ℝ) (o : ℝ²), tiltDist θ (β + π / 6 + x) ≤ 4 * η / ℓ ∧ Fits (unitLattice θ o) Y (boxPart a β ℓ 0 (κ * ℓ)) η₂ (η₂ * κ ^ 2 * ℓ ^ 2)

/-- **Proposition B of GAIN30** (`GAINR:BOX`), with `κ = ι`, `ϑ = κb/16`, `η₂ = c₁κη`. -/
def BoxPrice (b : ℝ) : Prop :=
  ∃ c₁ > 0, ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 100 → ∀ ε : ℝ, 0 < ε → ε < 1 / 100 → ∃ η₀ > 0, ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ N₀ : ℝ, ∃ xB > 0,
    ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (a : ℝ²) (β ℓ H x : ℝ), Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 → 1 ≤ ℓ → N₀ ≤ ℓ → |x| ≤ xB →
      GoodBox κ (κ * b / 16) (c₁ * κ * η) η x Y 𝒯 a β ℓ H → (cStar - ε) * ℓ < exIn 𝒯 (boxPart a β ℓ 0 H)

/-- Excess counted by centroids is monotone where the triangles are admissible. -/
theorem exIn_mono {𝒯 : Finset (Finset ℝ²)} {U V : Set ℝ²} (hUV : U ⊆ V) (h : ∀ T ∈ 𝒯, centroid T ∈ V → 0 ≤ exF T) : exIn 𝒯 U ≤ exIn 𝒯 V := by
  classical
  unfold exIn
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) (fun T hT _ => ?_)
  · rw [Finset.mem_filter] at hT ⊢
    exact ⟨hT.1, hUV hT.2⟩
  · rw [Finset.mem_filter] at hT
    exact h T hT.1 hT.2

end

end E99Hoop
