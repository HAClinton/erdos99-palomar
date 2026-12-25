module

public import E99Hoop.Slim.S04.LevelDef

@[expose] public section

/-!
# The level design: the statements of the analysis

Named statements only (`def … : Prop`); the proofs stand in files of their own: `Cell.lean` (rules, tensor step), `SideFour.lean` (fourth derivative of a
side in one of its ends), `SideNum.lean` (its numbers), `Pos.lean` (position grids), `LevelRec.lean` (from the tests of a level to a record), `Cover.lean`
(records cover all sorted shapes).
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound

set_option autoImplicit false

namespace E99Hoop.Slim.S04

noncomputable section

/- ### Rules -/

/-- **Rows that govern an interval** `[p, q]` (in steps), `lo`, `hi`: the least and the greatest node they use. If all rows are at most `s` for a function with
`|f''''| ≤ M` between `lo` and `hi`, then `f ≤ s + K·M` on the interval; no row has a sum of absolute coefficients over `ν`. -/
structure Rule (rows : List Row) (p q K ν : ℝ) (lo hi : ℤ) : Prop where
  pos : ∀ r ∈ rows, 0 < r.D
  nodes : ∀ r ∈ rows, ∀ z ∈ r.l, lo ≤ z.1 ∧ z.1 ≤ hi
  inside : (lo : ℝ) ≤ p ∧ q ≤ (hi : ℝ)
  norm : ∀ r ∈ rows, (r.l.map fun z : ℤ × ℤ => |(z.2 : ℝ)|).sum ≤ ν * (r.D : ℝ)
  le : ∀ (f F1 F2 F3 F4 : ℝ → ℝ) (M s : ℝ), TurnH.Chain4 f F1 F2 F3 F4 → 0 ≤ M → (∀ z : ℝ, (lo : ℝ) ≤ z → z ≤ (hi : ℝ) → |F4 z| ≤ M) →
    (∀ r ∈ rows, (r.app fun i : ℤ => f (i : ℝ)) ≤ s) → ∀ z : ℝ, p ≤ z → z ≤ q → f z ≤ s + K * M

/-- The rows of the cell `[j, j + 1]`: the control values of its four nodes; at the lower end of the range the value and the control value at `1/3`. -/
def rowsOf (j : ℕ) : List Row :=
  if j = 0 then [.raw 0, .clamp, .ctl 1, .ctl 2] else if j = 1 then [.clamp, .ctl 1, .ctl 2, .ctl 3]
  else [.ctl ((j : ℤ) - 1), .ctl (j : ℤ), .ctl ((j : ℤ) + 1), .ctl ((j : ℤ) + 2)]

/- ### Fourth derivatives of a side -/

/-- `f` has four derivatives everywhere, the fourth at most `M` in absolute value between `p` and `q`. -/
def LocalFour (f : ℝ → ℝ) (p q M : ℝ) : Prop :=
  ∃ F1 F2 F3 F4 : ℝ → ℝ, TurnH.Chain4 f F1 F2 F3 F4 ∧ ∀ s : ℝ, p ≤ s → s ≤ q → |F4 s| ≤ M

/-- The fourth derivative of a side in each of its ends is at most `M` as long as its arc lies between `lo` and `hi`. -/
def SideFour (ws : List WaveCoef) (O : ℝ²) (R lo hi M : ℝ) : Prop :=
  (∀ u : ℝ, LocalFour (fun v : ℝ => Gs ws O R u v) (u + lo) (u + hi) M) ∧ ∀ v : ℝ, LocalFour (fun u : ℝ => Gs ws O R u v) (v - hi) (v - lo) M

/-- `√3/(2π)`: every wave of the tables has `π‖k‖ ≥ 2π/√3`. -/
def iw : ℝ := √3 / (2 * π)

/-- The chain rule's bound of the fourth derivative of `Σ_k W_k(e(β(s)))·E_k(y(s))` with `|β^(j)| ≤ T_j`, `|y^(j)| ≤ Y_j`; `Z_j = 2 Y_j`; the constants
`c30, c20, c10` from `c31, c21, c11`. -/
def quart (C : StepConst) (T1 T2 T3 T4 Z1 Z2 Z3 Z4 : ℝ) : ℝ :=
  C.c40 * T1 ^ 4 + 6 * (iw * C.c31) * T1 ^ 2 * T2 + iw * C.c21 * (3 * T2 ^ 2 + 4 * T1 * T3) + iw * C.c11 * T4 +
    4 * Z1 * (C.c31 * T1 ^ 3 + 3 * C.c21 * T1 * T2 + C.c11 * T3) +
    6 * (T1 ^ 2 * (C.c22 * Z1 ^ 2 + C.c21 * Z2) + T2 * (C.c12 * Z1 ^ 2 + C.c11 * Z2)) +
    4 * T1 * (C.c13 * Z1 ^ 3 + 3 * C.c12 * Z1 * Z2 + C.c11 * Z3) +
    (C.c04 * Z1 ^ 4 + 6 * C.c03 * Z1 ^ 2 * Z2 + C.c02 * (3 * Z2 ^ 2 + 4 * Z1 * Z3) + C.c01 * Z4)

/-- Bounds of the derivatives of `e(β)` when `|β'| ≤ v`, `|β''| ≤ b2`, `|β'''| ≤ b3`, `|β''''| ≤ b4`. -/
def ej1 (v : ℝ) : ℝ := v
def ej2 (v b2 : ℝ) : ℝ := v ^ 2 + b2
def ej3 (v b2 b3 : ℝ) : ℝ := v ^ 3 + 3 * v * b2 + b3
def ej4 (v b2 b3 b4 : ℝ) : ℝ := v ^ 4 + 6 * v ^ 2 * b2 + 3 * b2 ^ 2 + 4 * v * b3 + b4

/-- A side with one end fixed, the other end moving, in the parameter `A` (half the arc): the directions of its two unit steps move with speeds at most `v`, `w`,
the higher derivatives of both are at most `b2, b3, b4`. Four steps, half their sum; the steps start at the fixed end. -/
def sideQ (C : StepConst) (v w b2 b3 b4 : ℝ) : ℝ :=
  (quart C v b2 b3 b4 (ej1 v) (ej2 v b2) (ej3 v b2 b3) (ej4 v b2 b3 b4) +
    quart C w b2 b3 b4 (ej1 w) (ej2 w b2) (ej3 w b2 b3) (ej4 w b2 b3 b4) +
    quart C v b2 b3 b4 (2 * ej1 w + ej1 v) (2 * ej2 w b2 + ej2 v b2) (2 * ej3 w b2 b3 + ej3 v b2 b3) (2 * ej4 w b2 b3 b4 + ej4 v b2 b3 b4) +
    quart C w b2 b3 b4 (2 * ej1 v + ej1 w) (2 * ej2 v b2 + ej2 w b2) (2 * ej3 v b2 b3 + ej3 w b2 b3) (2 * ej4 v b2 b3 b4 + ej4 w b2 b3 b4)) / 2

/-- The bound at the half arc `A` for `R < 1`: `co = cos B = R sin A`, `s = sin B`, `ρ = R cos A/s`, `k = 1 - R²`; `B' = -ρ`. -/
def sideD4 (C : StepConst) (R A : ℝ) : ℝ :=
  let co : ℝ := R * Real.sin A
  let s : ℝ := √(1 - co ^ 2)
  let ρ : ℝ := R * Real.cos A / s
  let k : ℝ := 1 - R ^ 2
  sideQ C |1 - ρ| |1 + ρ| (k * |co| / s ^ 3) (k * |ρ| * (1 + 2 * co ^ 2) / s ^ 4)
    |k * (4 * co * ρ ^ 2 * (2 + co ^ 2) / s ^ 5 - k * co * (1 + 2 * co ^ 2) / s ^ 7)|

/-- `M` bounds the fourth derivative of a side in one end (parameter: the angle of the end on the circle) for all half arcs in `[A₀, A₁]`. -/
def SideLe (C : StepConst) (R A₀ A₁ M : ℝ) : Prop :=
  if R < 1 then ∀ A : ℝ, A₀ ≤ A → A ≤ A₁ → sideD4 C R A / 16 + R ^ 2 / 2 ≤ M else sideQ C 0 2 0 0 0 / 16 + 1 / 2 ≤ M

/-- **SideFour** from the numbers. -/
def SideFourStmt : Prop := ∀ (ws : List WaveCoef) (C : StepConst), FourBounds ws C → (∀ w ∈ ws, 2 / √3 ≤ ‖w.k‖) → ∀ (O : ℝ²) (R A₀ A₁ M : ℝ), 0 < R → R ≤ 1 →
  SideLe C R A₀ A₁ M → SideFour ws O R (2 * A₀) (2 * A₁) M

/- ### The tensor step -/

/-- The error of the tests: turn step `2π/n`, step `d` of `x` and `y`, `Mc` a bound of the fourth derivative of `F` in one corner (two sides). -/
def errL (C : StepConst) (Mc α : ℝ) (n : ℕ) (d Kx νx Ky : ℝ) : ℝ :=
  35 / 1152 * (2 * π / (n : ℝ)) ^ 4 * C.d4tot (circR α) + 5 / 3 * (Kx + νx * Ky) * d ^ 4 * Mc

/-- **The analysis of one rectangle** `[p, q] × [p', q']` (in steps `d`): from the tests of the two rules to every real point of it that is a triangle with sides at
least 1. `M₁` for the two sides at the apex, `M₃` for the far side; the arcs they may have lie between those of the nodes. -/
def CellLe : Prop :=
  ∀ (ws : List WaveCoef) (C : StepConst), FourBounds ws C → ∀ (α : ℝ) (O : ℝ²) (ω₀ m M₁ M₃ : ℝ) (n g : ℕ) (rx ry : List Row) (p q Kx νx p' q' Ky νy : ℝ)
    (lx hx ly hy : ℤ), 0 < n → Rule rx p q Kx νx lx hx → Rule ry p' q' Ky νy ly hy → 0 ≤ Kx → 0 ≤ νx → 0 ≤ Ky → 0 ≤ M₁ → 0 ≤ M₃ →
    let d : ℝ := 2 * ang g
    SideFour ws O (circR α) (2 * α + d * min (lx : ℝ) (ly : ℝ)) (2 * α + d * max (hx : ℝ) (hy : ℝ)) M₁ →
    SideFour ws O (circR α) (2 * π - 4 * α - d * ((hx : ℝ) + (hy : ℝ))) (2 * π - 4 * α - d * ((lx : ℝ) + (ly : ℝ))) M₃ →
    (∀ ρ ∈ rx, ∀ σ ∈ ry, ∀ t : ℤ, testVal ws O α ω₀ n g ρ σ t ≤ -m) → ∀ t x y : ℝ, p ≤ x → x ≤ q → p' ≤ y → y ≤ q' →
    AngleShape α (α + d * x / 2) (α + d * y / 2) (π - (α + d * x / 2) - (α + d * y / 2)) →
    fL ws O α t (d * x) (d * y) ≤ -m + errL C (M₁ + M₃) α n d Kx νx Ky

/-- **`fL` is `F - ex`:** the sum round the triangle less the excess. -/
def FLStmt : Prop := ∀ (ws : List WaveCoef) (O : ℝ²) (α b₁ b₂ t : ℝ), AngleShape α (α + b₁) (α + b₂) (π - (α + b₁) - (α + b₂)) →
  fL ws O α t (2 * b₁) (2 * b₂) = circSum (tablePhi ws) O (t + 2 * α + 2 * b₂) α (α + b₁) (π - (α + b₁) - (α + b₂)) - excess α (α + b₁) (α + b₂)

/- ### Position grids -/

/-- `b_n = Σ_j s_j·s_(j+n) / Σ_j s_j²` for a list of integers `s`. -/
def kb (s : List ℤ) (n : ℕ) : ℝ :=
  ((((List.range s.length).map fun j : ℕ => s.getD j 0 * s.getD (j + n) 0).sum : ℤ) : ℝ) /
    ((((List.range s.length).map fun j : ℕ => s.getD j 0 * s.getD j 0).sum : ℤ) : ℝ)

/-- The wave with its coefficients divided by `b_|p|·b_|q|`. -/
def chg (s : List ℤ) (w : WaveCoef) : WaveCoef where
  p := w.p
  q := w.q
  c := w.c / ((kb s w.p.natAbs * kb s w.q.natAbs : ℝ) : ℂ)
  deg := w.deg
  α := fun j : ℕ => w.α j / ((kb s w.p.natAbs * kb s w.q.natAbs : ℝ) : ℂ)
  β := fun j : ℕ => w.β j / ((kb s w.p.natAbs * kb s w.q.natAbs : ℝ) : ℂ)

/-- Between the positions: the changed table on `N × N` positions bounds the table itself everywhere, at a fixed turn. `D`: the greatest degree of a wave. -/
def PosStmt : Prop := ∀ (s : List ℤ) (N D : ℕ), s.length + D ≤ N → (∀ i ≤ D, 0 < kb s i) → ∀ ws : List WaveCoef, (∀ w ∈ ws, w.p.natAbs ≤ D ∧ w.q.natAbs ≤ D) →
  ∀ α A₁ A₂ ω c : ℝ, (∀ x y : ℕ, x < N → y < N → circSum (tablePhi (ws.map (chg s))) (gridN N x y) ω α A₁ (π - A₁ - A₂) ≤ c) →
    ∀ O : ℝ², circSum (tablePhi ws) O ω α A₁ (π - A₁ - A₂) ≤ c

/- ### Records -/

/-- A record: on the level `a` all shapes with `b₁ ∈ [u₀, u₁]`, `b₂ ∈ [v₀, v₁]` have the margin `m/2^60` (angles in units of `30°/2^20`). -/
structure Rec where
  a : ℕ
  u₀ : ℕ
  u₁ : ℕ
  v₀ : ℕ
  v₁ : ℕ
  m : ℕ

/-- What a record says. -/
def Rec.Claim (Φ : ℝ² → ℝ² → ℝ) (r : Rec) : Prop := ∀ y z : ℝ, ang r.u₀ ≤ y → y ≤ ang r.u₁ → ang r.v₀ ≤ z → z ≤ ang r.v₁ → 3 * ang r.a + y + z ≤ π / 2 →
  Tree_.RClaim Φ (ang r.a) y z ((r.m : ℝ) / 2 ^ 60)

namespace Pan

variable (p : Pan)

/-- The record of a panel, with the margin `m'` that is left. -/
def toRec (m' : ℕ) : Rec :=
  if p.kind = 0 then ⟨p.a, p.g * p.j₀, p.g * (p.j₁ + 1), p.g * p.k₀, p.g * (p.k₁ + 1), m'⟩
  else if p.kind = 1 then ⟨p.a, 0, p.g * 2, 0, p.g * 3, m'⟩ else ⟨p.a, p.g * p.j₀, p.g * p.j₀, p.g * p.k₀, p.g * p.k₀, m'⟩

/-- The least and the greatest node of a panel in `x` and in `y`. -/
def lx : ℕ := if p.kind = 0 then p.j₀ - 2 else if p.kind = 1 then 0 else p.j₀
def hx : ℕ := if p.kind = 0 then p.j₁ + 3 else if p.kind = 1 then 3 else p.j₀
def ly : ℕ := if p.kind = 0 then p.k₀ - 2 else if p.kind = 1 then 0 else p.k₀
def hy : ℕ := if p.kind = 0 then p.k₁ + 3 else if p.kind = 1 then 3 else p.k₀

/-- The constants of the rules, as fractions over 1152 (`K`) and over 9 (`ν`). -/
def Kx : ℕ := if p.kind = 0 then (if p.j₀ = 0 then 48 else 35) else if p.kind = 1 then 48 else 0
def Ky : ℕ := if p.kind = 0 then (if p.k₀ = 0 then 48 else 35) else if p.kind = 1 then 48 else 0
def νx : ℕ := if p.kind = 0 then (if p.j₀ ≤ 1 then 18 else 15) else if p.kind = 1 then 31 else 9

/-- **The numbers of a panel are right:** the margin `m'` is left when the errors are paid. The half arcs in units: `α + ang (g·node)` and
`180° - 2α - ang (g·(node + node))`. -/
def Err (C : StepConst) (m' : ℕ) : Prop :=
  0 < p.n ∧ 0 < p.g ∧ p.a ≤ 2 ^ 20 ∧ p.j₀ ≤ p.j₁ ∧ p.k₀ ≤ p.k₁ ∧ 2 * p.a + p.g * (p.hx + p.hy) ≤ 4 * 2 ^ 20 ∧ ∃ M₁ M₃ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₃ ∧
    SideLe C (circR (π / 6 + ang p.a)) (ang (2 ^ 20 + p.a + p.g * min p.lx p.ly)) (ang (2 ^ 20 + p.a + p.g * max p.hx p.hy)) M₁ ∧
    SideLe C (circR (π / 6 + ang p.a)) (ang (4 * 2 ^ 20 - (2 * p.a + p.g * (p.hx + p.hy)))) (ang (4 * 2 ^ 20 - (2 * p.a + p.g * (p.lx + p.ly)))) M₃ ∧
    (m' : ℝ) / 2 ^ 60 + errL C (M₁ + M₃) (π / 6 + ang p.a) p.n (2 * ang p.g) ((p.Kx : ℝ) / 1152) ((p.νx : ℝ) / 9) ((p.Ky : ℝ) / 1152) ≤ (p.m : ℝ) / 2 ^ 60

end Pan

/-- **From the kernel's tests of a panel to its record**, for a table `ws` whose changed table (kernel `s`, `N × N` positions) has the constants `C`. -/
def PanStmt : Prop := ∀ (ws : List WaveCoef) (C : StepConst) (s : List ℤ) (N D : ℕ), s.length + D ≤ N → (∀ i ≤ D, 0 < kb s i) →
  (∀ w ∈ ws, w.p.natAbs ≤ D ∧ w.q.natAbs ≤ D) → (∀ w ∈ ws, 2 / √3 ≤ ‖w.k‖) → FourBounds (ws.map (chg s)) C →
  ∀ (p : Pan) (m' : ℕ), p.Holds (ws.map (chg s)) N → p.Err C m' → (p.toRec m').Claim (tablePhi ws)

end

end E99Hoop.Slim.S04
