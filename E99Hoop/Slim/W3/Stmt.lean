module

public import E99Hoop.Slim.S18.Lev2Stmt

@[expose] public section

/-!
# The two tips by rays: statements

At the unit triangle and at the shape `(1, 1, √3)` the sum `F - ex` is 0 for every centre and every turn. On a straight ray of shapes from such a tip (`α`, `A₁`, `A₂`
linear in `s ∈ [0, 1]`; midpoint and direction of the far side held fixed, as in `E99Hoop/Sound/TipLine.lean`) it is a function `F` with `F 0 = 0` and `|F'''| ≤ P`. The
error of the quadratic through `0, l, 1` then carries the margins of two shapes of the ray to everything between them, with steps a hundred times those of the second order.

Named statements only, so that the pieces can be proved side by side:

* `Interp3Stmt`: the interpolation;
* `SideCubStmt`: a side along a path, in third order; the two steps of one direction are taken together (`pr`), by the parallelogram law for their midpoints;
* `SideBd`: what is known about one half length `f` and its angle `arccos f` along the ray: exact speeds at the tip, one crude bound of the third derivative;
  `ShortZStmt`, `FarZStmt` (the shape `(1, 1, √3)`), `SideUStmt` (the unit triangle).

The numbers of `pr`, `e3F`, `shortZ`, `farZ`, `sideU` are over any field, so that the kernel can compute them in `ℚ`.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04

set_option autoImplicit false

namespace E99Hoop.Slim.W3

noncomputable section

/- ### The constants of a table -/

/-- Nine constants of order at most three, `c_ji` for the order `j` in the direction and the weight `(π‖K‖)^i`. -/
structure K3 (F : Type) where
  c30 : F
  c21 : F
  c12 : F
  c03 : F
  c20 : F
  c11 : F
  c02 : F
  c10 : F
  c01 : F

/-- They bound the sums of the table itself (not those of the changed one). -/
structure Three (ws : List WaveCoef) (K : K3 ℝ) : Prop where
  k30 : ∀ t : ℝ, derivSum ws 3 0 t ≤ K.c30
  k21 : ∀ t : ℝ, derivSum ws 2 1 t ≤ K.c21
  k12 : ∀ t : ℝ, derivSum ws 1 2 t ≤ K.c12
  k03 : ∀ t : ℝ, derivSum ws 0 3 t ≤ K.c03
  k20 : ∀ t : ℝ, derivSum ws 2 0 t ≤ K.c20
  k11 : ∀ t : ℝ, derivSum ws 1 1 t ≤ K.c11
  k02 : ∀ t : ℝ, derivSum ws 0 2 t ≤ K.c02
  k10 : ∀ t : ℝ, derivSum ws 1 0 t ≤ K.c10
  k01 : ∀ t : ℝ, derivSum ws 0 1 t ≤ K.c01

/- ### The interpolation -/

/-- `F` with `F 0 = 0` and `|F'''| ≤ M` on `[0, 1]` lies below the quadratic through `0, l, 1`, up to `M·s(s - l)(1 - s)/6` between `l` and `1`. -/
def Interp3Stmt : Prop := ∀ (F F1 F2 F3 F4 : ℝ → ℝ) (M l : ℝ), TurnH.Chain4 F F1 F2 F3 F4 → F 0 = 0 → 0 < l → l < 1 →
  (∀ s : ℝ, 0 ≤ s → s ≤ 1 → |F3 s| ≤ M) → ∀ s : ℝ, l ≤ s → s ≤ 1 →
    F s ≤ s * (((1 - s) * (F l / l) + (s - l) * F 1) / (1 - l)) + M * (s * (s - l) * (1 - s)) / 6

/- ### One side in third order -/

/-- **The two steps of one direction together.** `T` bounds the speed of their direction, `b` that of the other direction (the one that carries their midpoints), `a` twice the
speed of the side's midpoint; `r² ≥ a² + b²`; `e2`, `e3` bound the second and the third derivative of the half opening `B`, `C2`, `C3` those of the side's midpoint. With
`Z₊`, `Z₋` twice the speeds of the two midpoints: `Z₊² + Z₋² ≤ 2r²`, so `Z₊ + Z₋ ≤ 2r`, and `Z₊³ + Z₋³ ≤ 2(a + b)r²`. -/
def pr {F : Type} [Field F] (K : K3 F) (T b a r e2 e3 C2 C3 : F) : F :=
  2 * K.c30 * T ^ 3 + 6 * K.c21 * T ^ 2 * r + 6 * K.c12 * T * r ^ 2 + 2 * K.c03 * (a + b) * r ^ 2 + 6 * K.c20 * T * e2 +
    6 * K.c11 * (e2 * r + T * (2 * C2 + e2 + b ^ 2)) + 6 * K.c02 * r * (2 * C2 + e2 + b ^ 2) + 2 * K.c10 * e3 +
    2 * K.c01 * (2 * C3 + e3 + 3 * b * e2 + b ^ 3)

/-- **A side along a path, in third order.** Its midpoint is `m - h(s)·e(φ₀ + p s)`, its direction `θ₀ + τ s`, its half opening `B(s)`. -/
def SideCubStmt : Prop := ∀ (ws : List WaveCoef) (K : K3 ℝ), Three ws K → ∀ (m : ℝ²) (φ₀ p θ₀ τ : ℝ) (h h1 h2 h3 h4 B B1 B2 B3 B4 : ℝ → ℝ),
  TurnH.Chain4 h h1 h2 h3 h4 → TurnH.Chain4 B B1 B2 B3 B4 →
    ∃ S1 S2 S3 S4 : ℝ → ℝ, TurnH.Chain4 (fun s : ℝ => sideVal ws (m - h s • e (φ₀ + p * s)) (θ₀ + τ * s) (B s)) S1 S2 S3 S4 ∧
      ∀ s Tp Tm e2 e3 a C2 C3 rp rm : ℝ, |τ + B1 s| ≤ Tp → |τ - B1 s| ≤ Tm → |B2 s| ≤ e2 → |B3 s| ≤ e3 → 0 ≤ a →
        4 * (h1 s ^ 2 + (h s * p) ^ 2) ≤ a ^ 2 → |h2 s| + 2 * |h1 s| * |p| + |h s| * p ^ 2 ≤ C2 →
        |h3 s| + 3 * |h2 s| * |p| + 3 * |h1 s| * p ^ 2 + |h s| * |p| ^ 3 ≤ C3 → 0 ≤ rp → a ^ 2 + Tm ^ 2 ≤ rp ^ 2 → 0 ≤ rm → a ^ 2 + Tp ^ 2 ≤ rm ^ 2 →
          |S3 s| ≤ (pr K Tp Tm a rp e2 e3 C2 C3 + pr K Tm Tp a rm e2 e3 C2 C3) / 2

/- ### The half lengths along a ray -/

/-- The numbers of a half length `f` along a ray: `|f| ≤ U`, its derivatives `H1`, `H2`, `H3`, those of its angle `e2`, `e3`. -/
structure SB (F : Type) where
  U : F
  H1 : F
  H2 : F
  H3 : F
  e2 : F
  e3 : F

/-- **What is known about a half length `f` on `[0, 1]`**: chains on the whole line that agree there with `f` and `arccos f`, the bounds of `n`, and the speed `b1` of the angle
at the tip, from which the angle's speed differs by at most `e2`. -/
def SideBd (f : ℝ → ℝ) (n : SB ℝ) (b1 : ℝ) : Prop := ∃ h h1 h2 h3 h4 B B1 B2 B3 B4 : ℝ → ℝ, TurnH.Chain4 h h1 h2 h3 h4 ∧ TurnH.Chain4 B B1 B2 B3 B4 ∧
  ∀ s : ℝ, 0 ≤ s → s ≤ 1 → h s = f s ∧ B s = Real.arccos (f s) ∧ |f s| < 1 ∧ |f s| ≤ n.U ∧ |h1 s| ≤ n.H1 ∧ |h2 s| ≤ n.H2 ∧ |h3 s| ≤ n.H3 ∧
    |B1 s - b1| ≤ n.e2 ∧ |B2 s| ≤ n.e2 ∧ |B3 s| ≤ n.e3

/-- The bound of the third derivative of `arccos f`, `S ≤ √(1 - U²)`. -/
def e3F {F : Type} [Field F] (S U H1 H2 H3 : F) : F := H3 / S + 3 * U * H1 * H2 / S ^ 3 + H1 ^ 3 * (1 + 2 * U ^ 2) / S ^ 5

/-- The numbers of a side from: the value `u0` at the tip, bounds `y1`, `y2` of `|f'(0)|`, `|f''(0)|`, the bound `H3` of `|f'''|` on `[0, 1]`, the bound `z2` of the angle's
second derivative at the tip, and `S`. -/
def mkSB {F : Type} [Field F] (S u0 y1 y2 H3 z2 : F) : SB F :=
  let H2 : F := y2 + H3
  let H1 : F := y1 + H2
  let U : F := u0 + H1
  let e3 : F := e3F S U H1 H2 H3
  ⟨U, H1, H2, H3, z2 + e3, e3⟩

/-- A short side near `(1, 1, √3)`: `a ≤ D`, `b_i ≤ b`. -/
def shortZ {F : Type} [Field F] (S D b : F) : SB F :=
  mkSB S (1 / 2) (8661 / 10000 * b) ((b ^ 2 + 8 * D * b) / 2)
    ((4157 / 100 * D ^ 2 * b + 17321 / 10000 * b ^ 3 + (b ^ 3 + 80 * D ^ 3 + 12 * D * b ^ 2) * b) / 2) (4619 / 1000 * D * b)

/-- The far side near `(1, 1, √3)`: `a ≤ D`, `b₁ + b₂ ≤ t`, `|b₁ + b₂ - a| ≤ l`. -/
def farZ {F : Type} [Field F] (S D t l : F) : SB F :=
  mkSB S (8661 / 10000) (l / 2) (8661 / 10000 * (D ^ 2 + 6 * D * t + t ^ 2))
    (11 / 20 * D ^ 3 + 2265 / 100 * D ^ 2 * t + 33 / 20 * D * t ^ 2 + t ^ 3 / 2 +
      (40 * D ^ 3 * t + 13 / 5 * D ^ 2 * t ^ 2 + 39 / 5 * D * t ^ 3 + 867 / 1000 * t ^ 4)) (13857 / 1000 * D * t)

/-- A side near the unit triangle: `60° - α ≤ W`, `b_i ≤ b`, the sum of the other two `≤ g`. -/
def sideU {F : Type} [Field F] (S W b g : F) : SB F :=
  mkSB S (1 / 2) (28868 / 100000 * b) (b * (4 * g / 9 + b / 18))
    ((5334 / 1000 * W ^ 2 * b + 634 / 1000 * b ^ 3 + (b ^ 3 + 619 / 100 * W ^ 3 + 4206 / 1000 * W * b ^ 2) * b) / 2) (5133 / 10000 * b * g)

/-- **The short sides near `(1, 1, √3)`.** -/
def ShortZStmt : Prop := ∀ S D b Δ β : ℝ, 0 ≤ Δ → Δ ≤ D → 0 ≤ β → β ≤ b → D ≤ 1 / 20 → b ≤ 1 / 20 → 0 < S → S ^ 2 ≤ 1 - (shortZ S D b).U ^ 2 →
  SideBd (fun s : ℝ => circR (π / 6 + Δ * s) * Real.sin (π / 6 + (Δ + β) * s)) (shortZ S D b) (-β)

/-- **The far side near `(1, 1, √3)`.** -/
def FarZStmt : Prop := ∀ S D t l Δ σ : ℝ, 0 ≤ Δ → Δ ≤ D → 0 ≤ σ → σ ≤ t → |σ - Δ| ≤ l → D ≤ 1 / 20 → t ≤ 1 / 10 → 0 < S → S ^ 2 ≤ 1 - (farZ S D t l).U ^ 2 →
  SideBd (fun s : ℝ => circR (π / 6 + Δ * s) * Real.sin (π / 3 + (2 * Δ + σ) * s)) (farZ S D t l) (Δ - σ)

/-- **A side near the unit triangle**; `β` its own `b`, `γ` the sum of the other two, `w = 60° - α`. -/
def SideUStmt : Prop := ∀ S W b g w β γ : ℝ, 0 ≤ w → w ≤ W → 0 ≤ β → β ≤ b → 0 ≤ γ → γ ≤ g → 3 * w = β + γ → W ≤ 1 / 25 → 0 < S →
  S ^ 2 ≤ 1 - (sideU S W b g).U ^ 2 →
    SideBd (fun s : ℝ => circR (π / 3 - w * s) * Real.sin (π / 3 + (β - w) * s)) (sideU S W b g) (-(β / 3))

end

end E99Hoop.Slim.W3
