module

public import E99Hoop.Interfaces.WallCosts
public import E99Hoop.Poly.Polar

@[expose] public section

/-!
# The exchange (Section 5): shared definitions and the statements of its parts (Lean push HEXCH)

The proof of Corollary 5.2 and Theorem 5.1 is arranged so that there are no angles and no paths. One unit lattice `L₀` fills the hull; near a flat run of the rim a
finite piece `V` of a good wall is laid in; every site of `L₀` at distance < 1 from the new points goes. So the new set is 1-separated by its definition, and
its points are counted by areas: `L₀` has centred tiles (`Tile`), and what has to be bounded is the area of the tiles of the sites that are missing (the *bad* area).

* `Tile θ P`: `P` is a centrally symmetric tile of the lattice of direction `θ`, of radius ≤ 1 and area `√3/2`.
* `FiniteWall`: a wall of nearly the least cost has, over some stretch of every length `N`, a level `t` at which its points pay for the area of the tiles above it.
* `blockBad`, `WallBlock`: such a piece laid over any lattice of nearly the same tilt (Lemma 5.3 with 5.5 (c)).
* `fr c δ`: the frame of a block of the rim, `v`, `γ`: corner and direction of its first side. `Block…`: the geometry of the blocks.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Exchange

noncomputable section

/-- A centred tile of the unit lattices of direction `θ`. -/
structure Tile (θ : ℝ) (P : Set ℝ²) : Prop where
  meas : MeasurableSet P
  symm : ∀ z ∈ P, -z ∈ P
  small : ∀ z ∈ P, ‖z‖ ≤ 1
  vol : volume P = ENNReal.ofReal (√3 / 2)
  cover : ∀ o z : ℝ², ∃ x ∈ unitLattice θ o, z - x ∈ P
  null : ∀ v ∈ latVec θ, v ≠ 0 → volume (P ∩ {z | z - v ∈ P}) = 0

/-- The area over the stretch `[s, s + N]` below the line `y = 0` in the tiles of the sites of depth at most `t`. -/
def tileArea (τ : ℝ) (o : ℝ²) (P : Set ℝ²) (s N t : ℝ) : Set ℝ² :=
  {z | s ≤ z 0 ∧ z 0 ≤ s + N ∧ z 1 ≤ 0 ∧ ∃ x ∈ unitLattice τ o, z - x ∈ P ∧ -t ≤ x 1}

/-- **A good finite stretch of every length** (5.2 (1) of the text, with the ramp averaged away). -/
def FiniteWall : Prop :=
  ∀ τ : ℝ, ∀ ε > 0, ∃ (T T₁ C : ℝ) (o : ℝ²) (X : Set ℝ²), 2 ≤ T ∧ T ≤ T₁ ∧ 0 ≤ C ∧ IsWallBelow (unitLattice τ o) X T ∧
    ∀ P : Set ℝ², Tile τ P → ∀ N : ℝ, 1 ≤ N → ∃ s t : ℝ, T ≤ t ∧ t ≤ T₁ ∧
      volume.real (tileArea τ o P s N t) ≤ √3 / 2 * ((strip X s N t).ncard : ℝ) + N * (w τ - √3 / 4 + ε) + C

/-- The bad area of a block `[0, N] × (-∞, 0]`: the tiles of the sites that are near a new point, or not safely inside the block below its line. -/
def blockBad (τ : ℝ) (o : ℝ²) (P : Set ℝ²) (N B η : ℝ) (V : Finset ℝ²) : Set ℝ² :=
  {z | (-3 ≤ z 0 ∧ z 0 ≤ N + 3) ∧ (-(B + 3) ≤ z 1 ∧ z 1 ≤ η) ∧
    ∃ x ∈ unitLattice τ o, z - x ∈ P ∧ ((∃ p ∈ V, dist x p < 1) ∨ 0 ≤ x 1 ∨ x 0 ≤ 1 ∨ N - 1 ≤ x 0)}

/-- **A block of wall over any lattice of nearly the right tilt** (Lemma 5.3 and 5.5 (c)): new points `V` in the block, whose bad area is paid for at the rate `w τ`. -/
def WallBlock : Prop :=
  ∀ τ : ℝ, GoodTilt τ → ∀ ε > 0, ∃ N₀ B : ℝ, 0 ≤ B ∧ ∀ N : ℝ, N₀ ≤ N → ∃ ρ > 0, ∀ (τ' : ℝ) (o' : ℝ²) (P : Set ℝ²), |τ' - τ| ≤ ρ → Tile τ' P →
    ∃ V : Finset ℝ², Sep (V : Set ℝ²) ∧ (∀ p ∈ V, (1 ≤ p 0 ∧ p 0 ≤ N - 1) ∧ -B ≤ p 1 ∧ p 1 ≤ 0) ∧
      volume.real (blockBad τ' o' P N B (ε / 2) V) ≤ √3 / 2 * (V.card : ℝ) + N * (w τ - √3 / 4 + ε)

/-- The motion that takes `c` to 0 and the direction `δ` to the first axis. -/
def fr (c : ℝ²) (δ : ℝ) (z : ℝ²) : ℝ² := rot (-δ) (z - c)

/-- The motion back. -/
def frInv (c : ℝ²) (δ : ℝ) (z : ℝ²) : ℝ² := c + rot δ z

variable {k : ℕ}

/-- The first corner of the block `j` of `N` sides. -/
def bv (v : ZMod k → ℝ²) (N j : ℕ) : ℝ² := v (((j * N : ℕ) : ℤ) : ZMod k)

/-- The direction of the first side of the block `j`. -/
def bd (α : ℤ → ℝ) (N j : ℕ) : ℝ := α ((j * N : ℕ) : ℤ)

/-- The frame of the block `j`: its first corner goes to `(N, η)`, its first side runs to the left, the hull lies in `{y ≤ η}`. -/
def bf (v : ZMod k → ℝ²) (α : ℤ → ℝ) (N : ℕ) (η : ℝ) (j : ℕ) (z : ℝ²) : ℝ² :=
  fr (bv v N j + (N : ℝ) • e (bd α N j) + η • e (bd α N j + π / 2)) (bd α N j + π) z

/-- The block `j` turns by at most `β`. -/
def Flat (α : ℤ → ℝ) (N : ℕ) (β : ℝ) (j : ℕ) : Prop := bd α N (j + 1) - bd α N j ≤ β

/-- **The blocks of the rim of a long hoop.** `N` sides to a block, `k / N` blocks and a rest; `η` how deep the line of the wall lies under the first side of the
block, `B` a bound for the depth of the walls. A block is flat if it turns by at most `β`. -/
def BlockGeometry : Prop :=
  ∀ (N : ℕ) (B η : ℝ), 4 ≤ N → 0 ≤ B → 0 < η → η ≤ 1 / 8 → ∃ β > 0, ∃ D₀ : ℝ, 400 ≤ D₀ ∧
    ∀ (A : Finset ℝ²) (k : ℕ) (v : ZMod k → ℝ²) (α : ℤ → ℝ) (o : ℝ²) (φ : ℤ → ℝ), Hoop A k v → IsAngles k v α → RoundAt A o → IsPolar A v α o φ →
      D₀ ≤ Metric.diam (A : Set ℝ²) →
      -- the hull is below the line `y = η` of every block
      (∀ j, ∀ z ∈ convexHull ℝ (A : Set ℝ²), bf v α N η j z 1 ≤ η) ∧
      -- below the line of a flat block one is inside
      (∀ j, Flat α N β j → ∀ z, 1 / 2 ≤ bf v α N η j z 0 → bf v α N η j z 0 ≤ N - 1 / 2 → -(B + 10) ≤ bf v α N η j z 1 → bf v α N η j z 1 ≤ 0 →
        z ∈ interior (convexHull ℝ (A : Set ℝ²))) ∧
      -- different blocks are apart
      (∀ i j, i < k / N → j < k / N → i ≠ j → Flat α N β i → Flat α N β j → ∀ p q, 1 ≤ bf v α N η i p 0 → bf v α N η i p 0 ≤ N - 1 →
        -B ≤ bf v α N η i p 1 → bf v α N η i p 1 ≤ 0 → 1 ≤ bf v α N η j q 0 → bf v α N η j q 0 ≤ N - 1 →
        -B ≤ bf v α N η j q 1 → bf v α N η j q 1 ≤ 0 → 1 ≤ dist p q) ∧
      -- the blocks cover the rim
      (∀ z ∈ convexHull ℝ (A : Set ℝ²), ∀ x ∉ interior (convexHull ℝ (A : Set ℝ²)), dist z x ≤ 1 →
        ∃ j ≤ k / N, (j < k / N ∧ Flat α N β j ∧ -3 ≤ bf v α N η j z 0 ∧ bf v α N η j z 0 ≤ N + 3 ∧ -3 ≤ bf v α N η j z 1) ∨
          ((j = k / N ∨ ¬ Flat α N β j) ∧ dist z (bv v N j) ≤ N + 2))

/- ### Small facts on the frames -/

theorem rot_rot_neg (δ : ℝ) (z : ℝ²) : rot δ (rot (-δ) z) = z := by
  have h := Real.sin_sq_add_cos_sq δ
  apply ext2
  · simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord, Real.cos_neg, Real.sin_neg]
    linear_combination z 0 * h
  · simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord, Real.cos_neg, Real.sin_neg]
    linear_combination z 1 * h

theorem frInv_fr (c : ℝ²) (δ : ℝ) (z : ℝ²) : frInv c δ (fr c δ z) = z := by
  rw [frInv, fr, rot_rot_neg, add_sub_cancel]

theorem fr_frInv (c : ℝ²) (δ : ℝ) (z : ℝ²) : fr c δ (frInv c δ z) = z := by
  have h := rot_rot_neg (-δ) z
  rw [neg_neg] at h
  rw [frInv, fr, add_sub_cancel_left, h]

theorem dist_fr (c : ℝ²) (δ : ℝ) (p q : ℝ²) : dist (fr c δ p) (fr c δ q) = dist p q := by
  rw [fr, fr, dist_rot, dist_sub_right]

theorem dist_frInv (c : ℝ²) (δ : ℝ) (p q : ℝ²) : dist (frInv c δ p) (frInv c δ q) = dist p q := by
  rw [frInv, frInv, dist_add_left, dist_rot]

end

end Exchange

end E99Hoop
