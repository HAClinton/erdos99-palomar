module

public import E99Hoop.Delaunay.Main
public import E99Hoop.Interfaces.Prices

@[expose] public section

/-!
# The cut between a lattice and the rest: the statement (Lemma 3.9 of the text; Lean push HCUT)

Rows proposed (the registry holds the reviewed verdict): `FIXR:CUT`, in the form named below; `LCALC:MIDDLE` follows from it.

`Cut` bundles the numbers of a cut: the lattice `unitLattice θ o`, the direction `e φ` of the line, its normal `e (φ + 90°)`, the
centre `z₀`, the length `ℓ` of the column, the accuracy `σ` and the level `c`. Levels and positions are measured from `z₀`, as in `slab`.

* `Q.Above p`: the text's sorting. A point is above the cut if its level is more than `c + 3` or if it has a partner of level more than `c`.
* `Q.up 𝒯`: the text's `𝒯⁺`, the admissible triangles with a corner above the cut and with centroid in the column.
* `Q.lowEdges 𝒯`: the edges of the boundary of `Q.up 𝒯` with no end above the cut. The set lies on their left.
* `Q.TopPath z m`: `z 0, …, z m` is the part in the column of the text's path `Π(L, c)`.
* `Q.lowTri`: the union of the unit triangles of the lattice with three corners of level at most `c`: the part of the plane below `Π`.

`IsCut Y 𝒯 Q E` is what Lemma 3.9 gives, with `E` for `C · err`:
* `edges`: (a), as a one to one matching; (b) follows for every bounded Lipschitz edge function (`Cut/Use.lean`);
* `entries`: (c), without angles: a count by middle vertices of the triangles that belong to points not above the cut;
* `cover`, `below`: (d).
`CutLemma` is the lemma itself. It speaks only of what is near the line: nothing is asked of the set or of the triangles far above it.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

noncomputable section

/-- The level of `z`: its height over the line through `z₀` in the direction `e φ`. -/
def lvl (z₀ : ℝ²) (φ : ℝ) (z : ℝ²) : ℝ := inner ℝ (z - z₀) (e (φ + π / 2))

/-- The position of `z` along that line. -/
def pos (z₀ : ℝ²) (φ : ℝ) (z : ℝ²) : ℝ := inner ℝ (z - z₀) (e φ)

theorem mem_slab {z₀ z : ℝ²} {φ l a c : ℝ} : z ∈ slab z₀ φ l a c ↔ |pos z₀ φ z| ≤ l ∧ a ≤ lvl z₀ φ z ∧ lvl z₀ φ z ≤ c := Iff.rfl

/-- The data of a cut. -/
structure Cut where
  /-- direction of a row of the lattice -/
  θ : ℝ
  /-- a site of the lattice -/
  o : ℝ²
  /-- origin of levels and positions -/
  z₀ : ℝ²
  /-- direction of the line; `e (φ + π / 2)` points up -/
  φ : ℝ
  /-- length of the column -/
  ℓ : ℝ
  /-- accuracy of the partners -/
  σ : ℝ
  /-- level of the cut -/
  c : ℝ

namespace Cut

variable (Q : Cut)

/-- The lattice of the cut. -/
abbrev lat : Set ℝ² := unitLattice Q.θ Q.o

/-- The level of a point. -/
abbrev lv (z : ℝ²) : ℝ := lvl Q.z₀ Q.φ z

/-- The position of a point. -/
abbrev ps (z : ℝ²) : ℝ := pos Q.z₀ Q.φ z

/-- The column. -/
def column : Set ℝ² := {z | |Q.ps z| ≤ Q.ℓ / 2}

/-- **The sorting.** `p` is above the cut: more than 3 above the line, or with a partner above the line. -/
def Above (p : ℝ²) : Prop := Q.c + 3 < Q.lv p ∨ ∃ x ∈ Q.lat, dist p x ≤ Q.σ ∧ Q.c < Q.lv x

open Classical in
/-- `𝒯⁺`: the admissible triangles with a corner above the cut and with centroid in the column. -/
def up (𝒯 : Finset (Finset ℝ²)) : Finset (Finset ℝ²) := 𝒯.filter fun T => AdmissibleF T ∧ centroid T ∈ Q.column ∧ ∃ p ∈ T, Q.Above p

open Classical in
/-- The lower boundary of `𝒯⁺`: its boundary edges with no end above the cut. -/
def lowEdges (𝒯 : Finset (Finset ℝ²)) : Finset (ℝ² × ℝ²) := (bdry (Q.up 𝒯)).filter fun e => ¬ Q.Above e.1 ∧ ¬ Q.Above e.2

/-- The part of the plane covered by `𝒯⁺`. -/
def upSet (𝒯 : Finset (Finset ℝ²)) : Set ℝ² := ⋃ T ∈ Q.up 𝒯, hull T

/-- The union of the unit triangles of the lattice whose three corners have level at most `c`. -/
def lowTri : Set ℝ² :=
  {z | ∃ a ∈ Q.lat, ∃ k : ℕ, Q.lv a ≤ Q.c ∧ Q.lv (nbr Q.θ a k) ≤ Q.c ∧ Q.lv (nbr Q.θ a (k + 1)) ≤ Q.c ∧
    z ∈ convexHull ℝ {a, nbr Q.θ a k, nbr Q.θ a (k + 1)}}

/-- `D(a)`: the two unit triangles of the lattice whose middle vertex across `d` is `a`, those that the line through `a` in the direction
`d` enters. -/
def D (d a : ℝ²) : Set ℝ² :=
  {z | ∃ k : ℕ, 0 < cross (e (Q.θ + k * (π / 3))) d * cross d (e (Q.θ + (k + 1 : ℕ) * (π / 3))) ∧
    z ∈ convexHull ℝ {a, nbr Q.θ a k, nbr Q.θ a (k + 1)}}

/-- The union of `D(a)` over the sites `a` of level at most `c`. -/
def lowD (d : ℝ²) : Set ℝ² := ⋃ a ∈ {a ∈ Q.lat | Q.lv a ≤ Q.c}, Q.D d a

/-- `d` is a direction across which the middle vertices of the lattice triangles don't change under small errors (fix N2 of referee sk294). -/
def Skew (d : ℝ²) : Prop := ‖d‖ = 1 ∧ ∀ k : ℕ, 1 / 10 ≤ |cross d (e (Q.θ + k * (π / 3)))|

/-- **The path `Π(L, c)` in the column.** Unit steps between sites of level in `(c - 1, c]`; each step goes on by at least 1/2 in the direction of the line; the
third corner of the triangle on its left is above the line; the path starts and ends within 1 of the ends of the column. -/
structure TopPath (z : ℕ → ℝ²) (m : ℕ) : Prop where
  site : ∀ j ≤ m, z j ∈ Q.lat
  step : ∀ j < m, dist (z j) (z (j + 1)) = 1
  level : ∀ j ≤ m, Q.c - 1 < Q.lv (z j) ∧ Q.lv (z j) ≤ Q.c
  forth : ∀ j < m, 1 / 2 ≤ Q.ps (z (j + 1)) - Q.ps (z j)
  apex : ∀ j < m, Q.c < Q.lv (z j + rot (π / 3) (z (j + 1) - z j))
  first : -(Q.ℓ / 2) ≤ Q.ps (z 0) ∧ Q.ps (z 0) < -(Q.ℓ / 2) + 1
  last : Q.ℓ / 2 - 1 < Q.ps (z m) ∧ Q.ps (z m) ≤ Q.ℓ / 2

end Cut

open Classical in
/-- **What Lemma 3.9 gives at a good level**, with the error `E`. -/
structure IsCut (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (Q : Cut) (E : ℝ) : Prop where
  /-- (a): all but `E` of the lower edges of `𝒯⁺`, and all but `E` of the steps of the path, are matched one to one, up to `σ` at each end, with their directions -/
  edges : ∃ (z : ℕ → ℝ²) (m : ℕ), Q.TopPath z m ∧ ∃ (I : Finset ℕ) (g : ℕ → ℝ² × ℝ²), I ⊆ Finset.range m ∧ Set.InjOn g I ∧
    (∀ j ∈ I, g j ∈ Q.lowEdges 𝒯 ∧ dist (g j).1 (z j) ≤ Q.σ ∧ dist (g j).2 (z (j + 1)) ≤ Q.σ) ∧
    (m : ℝ) - I.card ≤ E ∧ ((Q.lowEdges 𝒯).card : ℝ) - I.card ≤ E
  /-- (c), counted by middle vertices across `d`: the triangles of `𝒯⁺` whose middle vertex isn't above the cut take their area from `⋃ D(a)`, `a` low -/
  entries : ∀ d : ℝ², Q.Skew d → GenDir Y d →
    √3 / 4 * (((IsDelaunay.ent Y (Q.up 𝒯) d).filter fun v => ¬ Q.Above v).card +
        ((IsDelaunay.ent Y (Q.up 𝒯) (-d)).filter fun v => ¬ Q.Above v).card : ℝ) ≤
      (volume (Q.upSet 𝒯 ∩ Q.lowD d)).toReal + E
  /-- (d), first half: near the line the column is covered by `𝒯⁺` and the lattice triangles below the path -/
  cover : (volume ({z ∈ Q.column | Q.c - 10 ≤ Q.lv z ∧ Q.lv z ≤ Q.c + 5} \ (Q.upSet 𝒯 ∪ Q.lowTri))).toReal ≤ E
  /-- (d), second half: `𝒯⁺` hardly reaches below the path -/
  below : (volume (Q.upSet 𝒯 ∩ Q.lowTri)).toReal ≤ E

/-- **Lemma 3.9 (a good level).** `σ_* = 1/100`. -/
def CutLemma : Prop :=
  ∃ C : ℝ, ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)), Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 →
    ∀ (z₀ : ℝ²) (φ ℓ ca cb σ m θ : ℝ) (o : ℝ²), 1 ≤ ℓ → ca + 100 ≤ cb → 0 ≤ σ → σ ≤ 1 / 100 → 0 ≤ m →
      CleanOn 𝒯 (slab z₀ φ (ℓ / 2 + 10) ca cb) → Fits (unitLattice θ o) Y (slab z₀ φ (ℓ / 2 + 10) ca cb) σ m →
      ∃ c : ℝ, ca + 20 ≤ c ∧ c ≤ cb - 20 ∧ IsCut Y 𝒯 ⟨θ, o, z₀, φ, ℓ, σ, c⟩ (C * (σ * ℓ + m / (cb - ca) + 1))

end

end E99Hoop
