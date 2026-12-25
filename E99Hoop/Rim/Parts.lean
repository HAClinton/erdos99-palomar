module

public import E99Hoop.Rim.Statement
public import E99Hoop.Cut.Statement
public import E99Hoop.Exchange.Setup

@[expose] public section

/-!
# Lemma 6.2 in parts (Lean push HFLAT)

The proof differs from the text's in the count. One piece `V` (the points above a cut under a flat run) is laid again and again under the line `y = 0` over one lattice
`unitLattice τ o`, by slides; every site above the line or at distance < 1 from a laid point goes. So the new set is 1-separated by its definition, and what counts is the area of the
tiles of the sites that went (`pieceBad`), as in push HEXCH's exchange. No end radii, no periods of the lattice, no equidistribution.

* `WallOfPieces`: pieces whose bad area is at most `β` in some slide of length `≤ S` after any place give a wall: `(w τ - √3/4) N ≤ β - (√3/2)|V| + C (S + 1)`.
* `FlatSlab`: Lemma 6.2 for any finite set under a line, with a rectangle in place of the column.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Rim

noncomputable section

/-- The bad area of one piece, slid by `s`: what lies below `y = 0`, over the piece or within 3 of it, in the tiles of the sites above the line or near a point of the piece. -/
def pieceBad (τ : ℝ) (o : ℝ²) (P : Set ℝ²) (V : Finset ℝ²) (N T s : ℝ) : Set ℝ² :=
  {z | (s - 3 ≤ z 0 ∧ z 0 ≤ s + N + 3) ∧ (-(T + 3) ≤ z 1 ∧ z 1 ≤ 0) ∧
    ∃ x ∈ unitLattice τ o, z - x ∈ P ∧ (0 < x 1 ∨ ∃ p ∈ V, dist x (p + !₂[s, 0]) < 1)}

/-- **A wall from one piece, laid again and again.** -/
def WallOfPieces : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ) (P : Set ℝ²) (V : Finset ℝ²) (N T S β : ℝ), GoodTilt τ → Exchange.Tile τ P → Sep (V : Set ℝ²) → 1 ≤ N → 0 ≤ T → 0 ≤ S →
    (∀ p ∈ V, (0 ≤ p 0 ∧ p 0 ≤ N) ∧ -T ≤ p 1 ∧ p 1 ≤ 0) →
    (∀ (o : ℝ²) (t₀ : ℝ), ∃ s, t₀ ≤ s ∧ s ≤ t₀ + S ∧ volume.real (pieceBad τ o P V N T s) ≤ β) →
    (w τ - √3 / 4) * N ≤ β - √3 / 2 * V.card + C * (S + 1)

open Classical in
/-- **Lemma 6.2 in a rectangle.** Levels and positions are measured from `z₀` along `e φ` and `e (φ + 90°)`. Over the window the hull of `Y` stays below level `η` and fills everything
between the levels `ca` and `-η`; a lattice fits between the levels `ca` and `cb`; at least `n` points of `Y` in the window are on the boundary of the hull, near level 0. `θ - φ` is the tilt
of the lattice, up to `10η/ℓ`. -/
def FlatSlab : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ η₀ > 0, ∀ τ₀ : ℝ, GoodTilt τ₀ → ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ r > 0, ∃ R₁ : ℝ,
    ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (z₀ : ℝ²) (φ ℓ ca cb m θ τ : ℝ) (o : ℝ²) (n : ℕ), Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 → (∀ T ∈ 𝒯, AdmissibleF T) →
      R₁ ≤ ℓ → 1 ≤ ℓ → ca + 100 ≤ cb → cb ≤ -1 → -ca ≤ ℓ / 4 → 0 ≤ m →
      (∀ z ∈ hull Y, |pos z₀ φ z| ≤ ℓ / 2 + 10 → lvl z₀ φ z ≤ η) →
      slab z₀ φ (ℓ / 2 + 10) ca (-η) ⊆ hull Y →
      Fits (unitLattice θ o) (Y : Set ℝ²) (slab z₀ φ (ℓ / 2 + 10) ca cb) η m →
      n ≤ (Y.filter fun p => |pos z₀ φ p| ≤ ℓ / 2 ∧ p ∈ frontier (hull Y) ∧ -η ≤ lvl z₀ φ p).card →
      GoodTilt τ → |τ - τ₀| ≤ r → tiltDist (θ - φ) τ ≤ 10 * η / ℓ →
      w τ * ℓ ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) ca η) + C * (√η * ℓ + m / (cb - ca) + -ca + |ℓ - n| + 1)

end

end Rim

end E99Hoop
