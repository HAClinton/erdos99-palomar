module

public import E99Hoop.Sound.Main
public import E99Hoop.Slim.S01.Spline

@[expose] public section

/-!
# The level design: definitions

A level is a value of `α`; `R = circR α`, the circumcentre `O` is fixed. A shape on the level is `(t; x, y)`: the apex (between the two shorter
sides) at the angle `t` on the circle, `P = t + 2α + y`, `Q = t - 2α - x`, so `x = 2 b₁`, `y = 2 b₂`. The three sides are functions of two corners
each (`Gs`), shared by all shapes of the level. The excess is split over the sides (S02): `area = Σ (R²/2) sin(arc)`.

* `fL`: `F - ex` of a shape; `fI`: its values on the grid (turn step `h = 2π/n`, step `c·h` in `x` and in `y`);
* `Row`: a linear test of one direction, `Σ (numerator)·f(node) / D`: the control values of the cubic B-spline (`Row.ctl`), the value itself (`Row.raw`),
  the control value at `1/3` of the first cell (`Row.clamp`), any other;
* `testVal`: the test of a pair of rows at the turn `t`, the control value in the turn on top;
* `LevelTests`: what the kernel delivers for a level: all tests of a list of pairs of rows are at most `-m`, at all centres of the position grid.

The analysis (from the tests to all shapes of the level): `LevelStmt.lean`.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound

set_option autoImplicit false

namespace E99Hoop.Slim.S04

noncomputable section

/- ### The function -/

/-- `B` with `cos B = R·sin A`, smooth in `A` on the whole line: for `R = 1` the branch `90° - A`. -/
def Bs (R A : ℝ) : ℝ := if R < 1 then Real.arccos (R * Real.sin A) else π / 2 - A

/-- **One side with its share of `-ex`:** from the angle `u` to the angle `v` on the circle `(O, R)`. -/
def Gs (ws : List WaveCoef) (O : ℝ²) (R u v : ℝ) : ℝ :=
  sideVal ws (O + (R * Real.cos ((v - u) / 2)) • e ((u + v) / 2)) ((u + v) / 2 + π / 2) (Bs R ((v - u) / 2)) - R ^ 2 / 2 * Real.sin (v - u) + √3 / 12

/-- **`F - ex` of the shape** with the apex at `t` and the arcs `2α + x`, `2α + y` beside it. -/
def fL (ws : List WaveCoef) (O : ℝ²) (α t x y : ℝ) : ℝ :=
  Gs ws O (circR α) t (t + 2 * α + y) + Gs ws O (circR α) (t + 2 * α + y) (t - 2 * α - x + 2 * π) + Gs ws O (circR α) (t - 2 * α - x) t

/-- The values on the grid: turn `ω₀ + 2πt/n`, `x = 2·ang g·j`, `y = 2·ang g·k` (so `b₁`, `b₂` go in steps of `g` units). -/
def fI (ws : List WaveCoef) (O : ℝ²) (α ω₀ : ℝ) (n g : ℕ) (t j k : ℤ) : ℝ :=
  fL ws O α (ω₀ + 2 * π / (n : ℝ) * (t : ℝ)) (2 * ang g * (j : ℝ)) (2 * ang g * (k : ℝ))

/- ### The tests -/

/-- A linear test in one direction: a common denominator and the pairs (node, numerator). -/
structure Row where
  D : ℕ
  l : List (ℤ × ℤ)

/-- The test applied to the values at the nodes. -/
def Row.app (r : Row) (f : ℤ → ℝ) : ℝ := (r.l.map fun p : ℤ × ℤ => (p.2 : ℝ) * f p.1).sum / (r.D : ℝ)

/-- The value at the node `i`. -/
def Row.raw (i : ℤ) : Row := ⟨1, [(i, 1)]⟩
/-- The control value of the cubic B-spline at the node `i`: the value less a sixth of the second difference. -/
def Row.ctl (i : ℤ) : Row := ⟨6, [(i - 1, -1), (i, 8), (i + 1, -1)]⟩
/-- The control value at `1/3` of the first cell: `f(0) + f'(0)/3` of the cubic through the nodes `0, 1, 2, 3`. -/
def Row.clamp : Row := ⟨18, [(0, 7), (1, 18), (2, -9), (3, 2)]⟩

/-- One test at the turn `t`: `ρ` in `x`, `σ` in `y`, the control value in the turn. -/
def testVal (ws : List WaveCoef) (O : ℝ²) (α ω₀ : ℝ) (n g : ℕ) (ρ σ : Row) (t : ℤ) : ℝ :=
  (Row.ctl t).app fun t' : ℤ => ρ.app fun j : ℤ => σ.app fun k : ℤ => fI ws O α ω₀ n g t' j k

/-- All tests of a list of pairs of rows are at most `-m`, at one centre. -/
def TestsAt (ws : List WaveCoef) (O : ℝ²) (α ω₀ : ℝ) (n g : ℕ) (L : List (Row × Row)) (m : ℝ) : Prop :=
  ∀ q ∈ L, ∀ t : ℤ, testVal ws O α ω₀ n g q.1 q.2 t ≤ -m

/-- The position `(x/N)·e 0 + (y/N)·e 60°`. -/
def gridN (N x y : ℕ) : ℝ² := ((x : ℝ) / (N : ℝ)) • e 0 + ((y : ℝ) / (N : ℝ)) • e (π / 3)

/-- **The kernel's statement about a level** `α = 30° + ang a`: for some offset `ω₀` of the turns, all `N × N` centres, all pairs of rows of the list.
`ws` is the CHANGED table that belongs to the position grid. -/
def LevelTests (ws : List WaveCoef) (N a n g : ℕ) (L : List (Row × Row)) (m : ℝ) : Prop :=
  ∃ ω₀ : ℝ, ∀ x y : ℕ, x < N → y < N → TestsAt ws (gridN N x y) (π / 6 + ang a) ω₀ n g L m

/- ### Panels -/

/-- The rows of the cells `[j₀, j₁ + 1]`: the control values of all their nodes; at the lower end `0` of the range the value itself and the control value
at `1/3`. -/
def rowsR (j₀ j₁ : ℕ) : List Row :=
  (if j₀ = 0 then [.raw 0, .clamp] else if j₀ = 1 then [.clamp] else []) ++
    (List.range (j₁ + 3 - max 1 (j₀ - 1))).map fun i : ℕ => .ctl ((max 1 (j₀ - 1) + i : ℕ) : ℤ)

/-- The control values of the cubic through `0, 1, 2, 3` on `[0, 2]`. -/
def rowsT2 : List Row := [.raw 0, ⟨9, [(0, -2), (1, 18), (2, -9), (3, 2)]⟩, ⟨9, [(0, -1), (1, 6), (2, 6), (3, -2)]⟩, .raw 2]
/-- The control values of the cubic through `0, 1, 2, 3` on `[0, 3]`. -/
def rowsT3 : List Row := [.raw 0, ⟨6, [(0, -5), (1, 18), (2, -9), (3, 2)]⟩, ⟨6, [(0, 2), (1, -9), (2, 18), (3, -5)]⟩, .raw 3]

/-- **A panel:** level `a`, `n` turns, step `g` of `b₁` and `b₂`, margin `m/2^60` of all its tests. `kind` 0: the cells `[j₀, j₁ + 1] × [k₀, k₁ + 1]`;
`kind` 1: `[0, 2] × [0, 3]` with the rows of one cubic (the unit triangle: `a = 2^20 - 2g`); `kind` 2: the single shape `(j₀, k₀)`. -/
structure Pan where
  a : ℕ
  n : ℕ
  g : ℕ
  kind : ℕ
  j₀ : ℕ
  j₁ : ℕ
  k₀ : ℕ
  k₁ : ℕ
  m : ℕ

/-- The rows of a panel in `x` (`b₁`). -/
def Pan.rx (p : Pan) : List Row := if p.kind = 0 then rowsR p.j₀ p.j₁ else if p.kind = 1 then rowsT2 else [.raw (p.j₀ : ℤ)]
/-- The rows of a panel in `y` (`b₂`). -/
def Pan.ry (p : Pan) : List Row := if p.kind = 0 then rowsR p.k₀ p.k₁ else if p.kind = 1 then rowsT3 else [.raw (p.k₀ : ℤ)]
/-- All pairs of rows of a panel. -/
def Pan.L (p : Pan) : List (Row × Row) := p.rx.flatMap fun ρ : Row => p.ry.map fun σ : Row => (ρ, σ)

/-- **What one kernel theorem says**: the tests of a panel, for the changed table `ws`. -/
def Pan.Holds (p : Pan) (ws : List WaveCoef) (N : ℕ) : Prop := LevelTests ws N p.a p.n p.g p.L ((p.m : ℝ) / 2 ^ 60)

end

end E99Hoop.Slim.S04
