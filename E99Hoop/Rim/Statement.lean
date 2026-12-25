module

public import E99Hoop.Interfaces.Prices
public import E99Hoop.Poly.Polar

@[expose] public section

/-!
# The rim of a hoop (Section 6): runs, their columns and costs, and the statements the parts of Section 6 share (Lean push HFLAT)

`RimData A`: a bare hoop with everything Section 6 uses about it: corners `v`, directions `α` of the sides, centre `o`, polar angles `φ` of the corners, a Delaunay
triangulation `tri` whose triangles are all admissible. No optimality is asked: C3 is the field `adm`.

A **run** is a pair `a : ℤ`, `N : ℕ`: the sides `a, …, a + N - 1`, from the corner `a` to the corner `a + N`. Its column is a sector seen from `o`, open at its first ray and
closed at its last one, so the columns of disjoint runs are disjoint.
* `H.band a N lo hi`: the points of the column with depth in `[lo, hi]`;
* `H.cost ι a N`: the text's `cost(Q)`; `H.Clean ι ϑ a N`: `Q` is clean;
* `H.FitsStrip ι σ a N θ p`: the lattice `unitLattice θ p` fits the strip of `Q`, up to `σ` with misfit `σ ι² N²` (the text: `σ = η₂ = c₁ ι η`);
* `H.turn a N`: the turning of the run, from its first to its last side.

The statements, in the order of the constants `ε; K; ι; η; r, ϑ, N₀; s₀; Λ, B; D₀` of 6.7:
* `StripLattice`: one lattice for a strip of depths `[lo N, hi N]`; `RunLattice`: (6.1);
* `FlatRun`: Lemma 6.2; `ShortRun`: the same as 6.7 (F) uses it, for runs that are short against `√D`;
* `BlockPrice b`: Proposition 6.3, for all hoops of large diameter in place of sequences.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

namespace Rim

noncomputable section

/-- The sector seen from `o` between the angles `x` (excluded) and `y` (included), without `o`. -/
def sector (o : ℝ²) (x y : ℝ) : Set ℝ² := {z | ∃ ρ : ℝ, 0 < ρ ∧ ∃ ψ : ℝ, x < ψ ∧ ψ ≤ y ∧ z = o + ρ • e ψ}

/-- A bare hoop of diameter at least 400 with its polygon, its centre and a triangulation into admissible triangles. -/
structure RimData (A : Finset ℝ²) where
  /-- the number of sides -/
  k : ℕ
  /-- the corners, counterclockwise -/
  v : ZMod k → ℝ²
  /-- the directions of the sides, side `i` from corner `i` to corner `i + 1` -/
  α : ℤ → ℝ
  /-- the centre -/
  o : ℝ²
  /-- the polar angles of the corners -/
  φ : ℤ → ℝ
  /-- the triangulation -/
  tri : Finset (Finset ℝ²)
  hoop : Hoop A k v
  angles : IsAngles k v α
  round : RoundAt A o
  polar : IsPolar A v α o φ
  big : 400 ≤ Metric.diam (A : Set ℝ²)
  del : IsDelaunay A tri
  adm : ∀ T ∈ tri, AdmissibleF T

namespace RimData

variable {A : Finset ℝ²} (H : RimData A)

/-- The diameter. -/
def D (_ : RimData A) : ℝ := Metric.diam (A : Set ℝ²)

/-- The corner `i`, for an integer `i`. -/
def c (i : ℤ) : ℝ² := H.v (i : ZMod H.k)

/-- The points of the column of the run with depth in `[lo, hi]`. -/
def band (a : ℤ) (N : ℕ) (lo hi : ℝ) : Set ℝ² :=
  {z | z ∈ hull A ∧ z ∈ sector H.o (H.φ a) (H.φ (a + N)) ∧ lo ≤ depth A z ∧ depth A z ≤ hi}

/-- The points at distance at least 10 from the two end radii of the run. -/
def ends (a : ℤ) (N : ℕ) : Set ℝ² :=
  {z | 10 ≤ Metric.infDist z (segment ℝ H.o (H.c a)) ∧ 10 ≤ Metric.infDist z (segment ℝ H.o (H.c (a + N)))}

/-- **`cost(Q)`**: the excess of the triangles with centroid in the column at depth at most `3ιN`. -/
def cost (ι : ℝ) (a : ℤ) (N : ℕ) : ℝ := exIn H.tri (H.band a N 0 (3 * ι * N))

/-- **`Q` is clean**: the triangles with centroid in the column at depths in `[ιN/2, 3ιN]` have excess at most `ϑN`. -/
def Clean (ι ϑ : ℝ) (a : ℤ) (N : ℕ) : Prop := exIn H.tri (H.band a N (ι * N / 2) (3 * ι * N)) ≤ ϑ * N

/-- **The lattice fits the strip of `Q`**, up to `σ` and with misfit `σ ι² N²`: depths in `[ιN, 2ιN]`, at distance at least 10 from the end radii. -/
def FitsStrip (ι σ : ℝ) (a : ℤ) (N : ℕ) (θ : ℝ) (p : ℝ²) : Prop :=
  Fits (unitLattice θ p) (A : Set ℝ²) (H.band a N (ι * N) (2 * ι * N) ∩ H.ends a N) σ (σ * ι ^ 2 * (N : ℝ) ^ 2)

/-- The turning of the run. -/
def turn (a : ℤ) (N : ℕ) : ℝ := H.α (a + N - 1) - H.α a

end RimData

/-- **One lattice for a strip**, the first claim of (6.1) for any two depths. (6.7, case 3 needs it from `ιN/4` to `2ιN`, for a run and its two halves at once.) -/
def StripLattice : Prop :=
  ∀ lo hi : ℝ, 0 < lo → lo < hi → hi ≤ 1 / 50 → ∀ σ > 0, ∀ ε > 0, ∃ ϑ > 0, ∃ N₀ : ℝ,
    ∀ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ), N₀ ≤ N → (N : ℝ) ≤ H.D / 1000 →
      exIn H.tri (H.band a N (lo * N / 2) (3 / 2 * hi * N)) ≤ ϑ * N →
      ∃ (θ : ℝ) (p : ℝ²), Fits (unitLattice θ p) (A : Set ℝ²) (H.band a N (lo * N) (hi * N) ∩ H.ends a N) σ (ε * (N : ℝ) ^ 2)

/-- **(6.1).** Every clean run has a lattice that fits its strip, and the directions of any two such lattices differ by at most `η/(2N)`. `c₁` is absolute. -/
def RunLattice : Prop :=
  ∃ c₁ > 0, c₁ ≤ 1 ∧ ∀ ι : ℝ, 0 < ι → ι ≤ 1 / 100 → ∀ η : ℝ, 0 < η → η < 1 / 100 → ∃ ϑ > 0, ∃ N₀ : ℝ,
    ∀ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ), N₀ ≤ N → (N : ℝ) ≤ H.D / 1000 →
      (H.Clean ι ϑ a N → ∃ (θ : ℝ) (p : ℝ²), H.FitsStrip ι (c₁ * ι * η) a N θ p) ∧
      ∀ (θ θ' : ℝ) (p p' : ℝ²), H.FitsStrip ι (c₁ * ι * η) a N θ p → H.FitsStrip ι (c₁ * ι * η) a N θ' p' → tiltDist θ θ' ≤ η / (2 * N)

/-- **Lemma 6.2.** The rim over the run stays within `η` of its chord, which has the direction `β`; a lattice of direction `β - τ`, up to `10η/N`, fits at the depths
from `hN` to `2hN`. Then the run costs at least `w(τ)` a side, up to `C(h + √η)`. -/
def FlatRun : Prop :=
  ∃ C : ℝ, ∃ η₀ > 0, ∀ τ₀ : ℝ, GoodTilt τ₀ → ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ r > 0, ∃ R₁ : ℝ,
    ∀ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ) (h β d τ θ : ℝ) (p : ℝ²), R₁ ≤ N → (N : ℝ) ≤ H.D / 4 → 0 < h → h ≤ 1 / 8 → 110 ≤ h * N →
      0 < d → H.c (a + N) - H.c a = d • e β → (∀ i, a ≤ i → i ≤ a + N → |cross (e β) (H.c i - H.c a)| ≤ η) →
      Fits (unitLattice θ p) (A : Set ℝ²) (H.band a N (h * N) (2 * h * N) ∩ H.ends a N) η (η * h * (N : ℝ) ^ 2) →
      GoodTilt τ → tiltDist τ τ₀ ≤ 2 * r → tiltDist θ (β - τ) ≤ 10 * η / N →
      (w τ - C * (h + √η)) * N ≤ H.cost h a N

/-- **Lemma 6.2 as case (F) of 6.7 uses it**, for runs of at most `s₀ √D` sides that turn by at most `K/D` a side. `i` is any side of the run, `θ` the direction of a
lattice that fits its strip. (`K` stands for C7: see `RIM_READY.md`.) -/
def ShortRun : Prop :=
  ∃ C : ℝ, ∃ η₀ > 0, ∀ ι : ℝ, 0 < ι → ι ≤ 1 / 100 → ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ τ₀ : ℝ, GoodTilt τ₀ → ∃ r > 0, ∃ N₀ : ℝ, ∀ K : ℝ, ∃ s₀ > 0,
    ∀ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ) (i : ℤ) (θ τ : ℝ) (p : ℝ²), N₀ ≤ N → (N : ℝ) ≤ s₀ * √H.D → H.turn a N ≤ K * N / H.D →
      H.FitsStrip ι (ι * η) a N θ p → a ≤ i → i < a + N → tiltDist (H.α i - θ) τ₀ ≤ r → GoodTilt τ → tiltDist τ (H.α i - θ) ≤ 5 * η / N →
      (w τ - C * (ι + √η)) * N ≤ H.cost ι a N

/-- **Proposition 6.3**, for one hoop of large diameter in place of a sequence. The run has between `√D/Λ` and `Λ√D` sides and turns by at most `K/D` a side; `θ` is the
direction of a lattice that fits its strip, `i` any side of the run, `τ` any good tilt within `B/√D` of `α i - θ`. `D₀` may depend on everything before it, but `r` and `ϑ`
don't depend on `K`, `Λ`, `B`. -/
def BlockPrice (b : ℝ) : Prop :=
  ∃ C : ℝ, ∀ ι : ℝ, 0 < ι → ι ≤ 1 / 100 → ∃ η₀ > 0, ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ τ₀ : ℝ, GoodTilt τ₀ → NoCoincidence τ₀ → ∃ r > 0, ∃ ϑ > 0,
    ∀ K Λ B : ℝ, ∃ D₀ : ℝ, ∀ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ) (i : ℤ) (θ τ : ℝ) (p : ℝ²), D₀ ≤ H.D →
      √H.D ≤ Λ * N → (N : ℝ) ≤ Λ * √H.D → H.turn a N ≤ K * N / H.D → H.Clean ι ϑ a N → H.FitsStrip ι (ι * η) a N θ p →
      a ≤ i → i < a + N → tiltDist (H.α i - θ) τ₀ ≤ r → GoodTilt τ → √H.D * tiltDist τ (H.α i - θ) ≤ B →
      (min (w τ) (√3 * b) - C * (ι + √η)) * N ≤ H.cost ι a N

end

end Rim

end E99Hoop
