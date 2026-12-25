module

public import E99Hoop.Exchange.Setup
public import E99Hoop.Cut.Main
public import E99Hoop.Zigzag.Defs

@[expose] public section

/-!
# The sawtooth: the construction and the statements of its parts (Lemma 6.4 of the text; Lean push HZIG)

No path, no angle at a corner. `P = unitLattice 0 0` carries the row, `Θ = unitLattice τ 0` lies below. A function `g` with Lipschitz constant 1 is the signed height over the
sawtooth: sites of `P` are used where `g ≥ 1/2`, sites of `Θ` where `g ≤ -1/2`, so a site of one kind is at distance ≥ 1 from a site of the other. `W` is the union of the
copies of the two pieces; every site at distance < 1 from `W` goes. So the new set `sawX` is 1-separated by its definition, and it is counted by areas: `unc` is the part of
the lower half plane in no tile of a used site.

* `wallCount : WallCount`: a bound for the area of `unc` less `√3/2` for each point of `W`, over long stretches, bounds `eRim τ`.
* `CopyCount`: one window gives a piece `V` (its points between two cuts) that pays for its bad area up to the excess of the window.
* `Piece`, `SawGeom`: pieces that may be laid down near every place, along the two sides of a sawtooth, give a wall.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Zigzag

noncomputable section

/-- The used sites of the upper lattice. -/
def useP (g : ℝ² → ℝ) (W : Set ℝ²) : Set ℝ² := {p | p ∈ unitLattice 0 0 ∧ p 1 ≤ 0 ∧ 1 / 2 ≤ g p ∧ ∀ w ∈ W, 1 ≤ dist p w}

/-- The used sites of the lower lattice. -/
def useQ (τ : ℝ) (g : ℝ² → ℝ) (W : Set ℝ²) : Set ℝ² := {q | q ∈ unitLattice τ 0 ∧ g q ≤ -(1 / 2) ∧ ∀ w ∈ W, 1 ≤ dist q w}

/-- **The new wall.** -/
def sawX (τ : ℝ) (g : ℝ² → ℝ) (W : Set ℝ²) : Set ℝ² := W ∪ (useP g W ∪ useQ τ g W)

/-- What the construction needs of the height `g` and of the copies `W`. -/
structure SawData (g : ℝ² → ℝ) (W : Set ℝ²) (D : ℝ) : Prop where
  lip : ∀ p q, |g p - g q| ≤ dist p q
  top : ∀ p : ℝ², -2 ≤ p 1 → 1 / 2 ≤ g p
  bot : ∀ p : ℝ², p 1 ≤ -D → g p ≤ -(1 / 2)
  sep : Sep W
  deep : ∀ p ∈ W, p 1 ≤ -3
  high : ∀ p ∈ W, -(D - 2) ≤ p 1
  D_ge : 3 ≤ D

/-- The part of the open lower half plane in no tile of a used site. -/
def unc (τ : ℝ) (P₀ P₁ : Set ℝ²) (g : ℝ² → ℝ) (W : Set ℝ²) : Set ℝ² :=
  {z | z 1 < 0 ∧ (∀ p ∈ useP g W, z - p ∉ P₀) ∧ ∀ q ∈ useQ τ g W, z - q ∉ P₁}

/-- **The count of a wall by uncovered area.** `P₀` has height at most that of a unit triangle on each side, so the tiles of the sites over the row stay over it. -/
def WallCount : Prop :=
  ∀ (τ : ℝ) (P₀ P₁ : Set ℝ²) (g : ℝ² → ℝ) (W : Set ℝ²) (D c C : ℝ), Exchange.Tile 0 P₀ → (∀ z ∈ P₀, |z 1| ≤ √3 / 2) → Exchange.Tile τ P₁ → SawData g W D →
    (∀ N : ℝ, 1 ≤ N → volume.real (unc τ P₀ P₁ g W ∩ {z | 0 ≤ z 0 ∧ z 0 ≤ N}) - √3 / 2 * ({p ∈ W | 0 ≤ p 0 ∧ p 0 < N}.ncard : ℝ) ≤ c * N + C) →
    eRim τ ≤ c

/-- The bad area of a copy of `V`, moved by `v`, in the rectangle of the window moved like it: what no site covers that is at distance ≥ 1 from the copy, and that has level
at least `k` (sites of `P`) or at most `-k` (sites of `Θ`). -/
def badSet (τ : ℝ) (P₀ P₁ : Set ℝ²) (φ ℓ k : ℝ) (V : Finset ℝ²) (v : ℝ²) : Set ℝ² :=
  {z | z ∈ slab v φ (ℓ / 2) (-(4 * k)) (4 * k) ∧
    (∀ p ∈ unitLattice 0 0, k ≤ lvl v φ p → (∀ w ∈ V, 1 ≤ dist p (w + v)) → z - p ∉ P₀) ∧
    ∀ q ∈ unitLattice τ 0, lvl v φ q ≤ -k → (∀ w ∈ V, 1 ≤ dist q (w + v)) → z - q ∉ P₁}

/-- A piece `V` of a window of length `ℓ` and with collars from `k` to `4k`, that may be laid down within `R` of every place and then costs at most `A`. -/
structure Piece (τ : ℝ) (P₀ P₁ : Set ℝ²) (φ ℓ k R A : ℝ) (V : Finset ℝ²) (G : ℝ² → Prop) : Prop where
  sep : Sep (V : Set ℝ²)
  mem : ∀ p ∈ V, |pos 0 φ p| ≤ ℓ / 2 ∧ |lvl 0 φ p| ≤ 4 * k
  near : ∀ c : ℝ², ∃ v, dist v c ≤ R ∧ G v
  bad : ∀ v, G v → volume.real (badSet τ P₀ P₁ φ ℓ k V v) ≤ √3 / 2 * (V.card : ℝ) + A

/-- The geometry of the sawtooth, first form. **False as it stands** (`GeomFalse.lean`, helper E): points of `V` at the levels `±4k` take out sites just outside the rectangle, and
nothing pays for them. The true form, with a margin of 2 in the levels, is `SawGeom'` of `Geom.lean`, proved there. Kept only as the subject of that refutation. -/
def SawGeom : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ) (P₀ P₁ : Set ℝ²) (φ φ' ℓ ℓ' k k' R A A' lam lam' : ℝ) (V V' : Finset ℝ²) (G G' : ℝ² → Prop),
    Exchange.Tile 0 P₀ → (∀ z ∈ P₀, |z 1| ≤ √3 / 2) → Exchange.Tile τ P₁ → 1 ≤ ℓ → 1 ≤ ℓ' → 0 ≤ R → R + 10 ≤ k → R + 10 ≤ k' → 0 ≤ A → 0 ≤ A' →
    Piece τ P₀ P₁ φ ℓ k R A V G → Piece τ P₀ P₁ φ' ℓ' k' R A' V' G' →
    0 ≤ lam → 0 ≤ lam' → lam • e (φ + π / 2) + lam' • e (φ' + π / 2) = e (π / 2) →
      eRim τ ≤ lam * ((A + C * k) / ℓ) + lam' * ((A' + C * k') / ℓ')

/-- `d` is a unit vector at more than a little from the rows of the lattices of direction `θ`. -/
def Far (θ : ℝ) (d : ℝ²) : Prop := ‖d‖ = 1 ∧ ∀ k : ℕ, 1 / 8 ≤ |cross d (e (θ + k * (π / 3)))|

/-- The tile of the count: the two unit triangles at 0 that the line through 0 in the direction `d` enters. -/
def cellD (θ : ℝ) (d : ℝ²) : Set ℝ² := Cut.D ⟨θ, 0, 0, 0, 0, 0, 0⟩ d 0

/-- **One window gives a piece.** `x`, `y`: the places to which `v` must bring the two lattices, up to `η`. -/
def CopyCount : Prop :=
  ∃ η₁ > 0, ∃ L C : ℝ, 0 ≤ C ∧ ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (φ ℓ h η τ : ℝ), 0 < h → h ≤ η → η ≤ η₁ → 1 ≤ ℓ → L ≤ h * ℓ →
    IsWindow Y 𝒯 φ ℓ h η τ → ∃ (V : Finset ℝ²) (x y : ℝ²), V ⊆ Y ∧ (∀ p ∈ V, |pos 0 φ p| ≤ ℓ / 2 ∧ |lvl 0 φ p| ≤ 4 * (h * ℓ) - 2) ∧
      ∀ d : ℝ², Far 0 d → Far τ d → GenDir Y d → ∀ v : ℝ², (∃ p ∈ latVec 0, ‖v - x - p‖ ≤ η) → (∃ q ∈ latVec τ, ‖v - y - q‖ ≤ η) →
        volume.real (badSet τ (cellD 0 d) (cellD τ d) φ ℓ (h * ℓ) V v) ≤ √3 / 2 * (V.card : ℝ) + (windowEx 𝒯 φ ℓ h + C * (√η * ℓ + 1))

end

end Zigzag

end E99Hoop
