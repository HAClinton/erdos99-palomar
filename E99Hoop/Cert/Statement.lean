module

public import E99Hoop.Wave.Cert

@[expose] public section

/-!
# Certificate A.1: what one leaf says, and how the leaves give `SortedCert` (push PAIRCERT)

The interface between the soundness push (analysis) and the kernel push (data and arithmetic); who does what: `cert/CERT_READY.md`.
Every angle is in radians, `N = 2^20` units are 30°. A shape is `(a, b₁, b₂)`: `α = 30° + a`, `A₁ = α + b₁`, `A₂ = α + b₂`, `A₃ = 180° - A₁ - A₂`.

1. `stepU`, `twoPath`: `Φ` is the mean over the two paths of two unit steps between the ends (proved here).
2. `StepConst`, `StepBounds`: five constants for the table, eleven for the table with changed coefficients (`changed`, for the positions).
3. `Claim Φ α A₁ A₂ m`: `F - ex ≤ -m` for the shape, for EVERY turn and EVERY centre.
4. `GridClaim`, `GridMargin`: what the kernel delivers for a shape: `n` turns, 48 × 48 positions, six linear tests on four neighbouring turns.
5. `boundA`, `boundB`, `boundTip`: closed bounds for the second derivative of `F - ex` along the three kinds of lines.
6. `Box`, `Tree`, `Tree.OK`, `TipOK`: how leaves cover all sorted shapes, the unit triangle and the triangle (1, 1, √3) included.
7. `Soundness`: `SortedCert (tablePhi ws)` from 2, 4, 6. `TurnLemma` … `TipLineLemma`: its parts, one statement each.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.PairCert

noncomputable section

/- ### 1. `Φ` in unit steps -/

/-- One unit step in the direction `t` with the midpoint `y`: `Re Σ_k w_k(t)·E_k(y)`. -/
def stepU (ws : List WaveCoef) (t : ℝ) (y : ℝ²) : ℝ := (ws.map fun w : WaveCoef => (w.W (e t) * w.E y).re).sum

theorem twoPath_wave (w : WaveCoef) (m : ℝ²) (t : ℝ) {B : ℝ} (h0 : 0 ≤ B) (h1 : B < π / 2) :
    w.phi (m - Real.cos B • e t) (m + Real.cos B • e t) =
      ((w.W (e (t + B)) * w.E (m - (1 / 2 : ℝ) • e (t - B))).re + (w.W (e (t + B)) * w.E (m + (1 / 2 : ℝ) • e (t - B))).re +
        (w.W (e (t - B)) * w.E (m - (1 / 2 : ℝ) • e (t + B))).re + (w.W (e (t - B)) * w.E (m + (1 / 2 : ℝ) • e (t + B))).re) / 2 := by
  rw [w.phi_two_cos m t h0 h1, sub_eq_add_neg m, sub_eq_add_neg m, w.E_add, w.E_add, w.E_add, w.E_add, w.E_half, w.E_half, w.E_neg_half,
    w.E_neg_half]
  simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- **The two-path form:** on the segment with midpoint `m`, direction `t` and length `2cos B` the function `Φ` is the mean over the two paths
`x → x + e(t ± B) → y`; each step enters by its direction and its midpoint only. -/
theorem twoPath (ws : List WaveCoef) (m : ℝ²) (t : ℝ) {B : ℝ} (h0 : 0 ≤ B) (h1 : B < π / 2) :
    tablePhi ws (m - Real.cos B • e t) (m + Real.cos B • e t) =
      (stepU ws (t + B) (m - (1 / 2 : ℝ) • e (t - B)) + stepU ws (t + B) (m + (1 / 2 : ℝ) • e (t - B)) +
        stepU ws (t - B) (m - (1 / 2 : ℝ) • e (t + B)) + stepU ws (t - B) (m + (1 / 2 : ℝ) • e (t + B))) / 2 := by
  induction ws with
  | nil => simp [tablePhi, stepU]
  | cons w ws ih =>
    simp only [tablePhi, stepU, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, twoPath_wave w m t h0 h1]
    ring

/- ### 2. The constants -/

/-- `s_j = round(1000·sin 4°j)`, `j = 1, …, 44`: the square root of the position kernel. -/
def kerS : List ℤ := [70, 139, 208, 276, 342, 407, 469, 530, 588, 643, 695, 743, 788, 829, 866, 899, 927, 951, 970, 985, 995, 999, 999, 995, 985,
  970, 951, 927, 899, 866, 829, 788, 743, 695, 643, 588, 530, 469, 407, 342, 276, 208, 139, 70]

/-- `b_n = Σ_j s_j·s_(j+n) / Σ_j s_j²`: `b_0 = 1`, …, `b_4 = 0.96341…`. -/
def kerB (n : ℕ) : ℝ :=
  ((((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD (j + n) 0).sum : ℤ) : ℝ) /
    ((((List.range 44).map fun j : ℕ => kerS.getD j 0 * kerS.getD j 0).sum : ℤ) : ℝ)

/-- The wave with its coefficients divided by `b_|p|·b_|q|`: if the changed function is `≤ c` on the 48 × 48 positions, the function itself is
`≤ c` everywhere (`PositionLemma`). -/
def changed (w : WaveCoef) : WaveCoef where
  p := w.p
  q := w.q
  c := w.c / ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ)
  deg := w.deg
  α := fun j : ℕ => w.α j / ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ)
  β := fun j : ℕ => w.β j / ((kerB w.p.natAbs * kerB w.q.natAbs : ℝ) : ℂ)

/-- `Σ_k (π|k|)^i·|w_k^(j)(t)|`, the derivatives with respect to the direction `t`. -/
def derivSum (ws : List WaveCoef) (j i : ℕ) (t : ℝ) : ℝ :=
  (ws.map fun w : WaveCoef => (π * ‖w.k‖) ^ i * ‖iteratedDeriv j (fun s : ℝ => w.W (e s)) t‖).sum

/-- The constants of a table: `aji` bounds `derivSum ws j i`, `cji` bounds `derivSum (ws.map changed) j i`. -/
structure StepConst where
  a20 : ℝ
  a10 : ℝ
  a11 : ℝ
  a02 : ℝ
  a01 : ℝ
  c40 : ℝ
  c31 : ℝ
  c22 : ℝ
  c21 : ℝ
  c13 : ℝ
  c12 : ℝ
  c11 : ℝ
  c04 : ℝ
  c03 : ℝ
  c02 : ℝ
  c01 : ℝ

/-- The constants are bounds, at every direction. -/
structure StepBounds (ws : List WaveCoef) (C : StepConst) : Prop where
  h20 : ∀ t : ℝ, derivSum ws 2 0 t ≤ C.a20
  h10 : ∀ t : ℝ, derivSum ws 1 0 t ≤ C.a10
  h11 : ∀ t : ℝ, derivSum ws 1 1 t ≤ C.a11
  h02 : ∀ t : ℝ, derivSum ws 0 2 t ≤ C.a02
  h01 : ∀ t : ℝ, derivSum ws 0 1 t ≤ C.a01
  k40 : ∀ t : ℝ, derivSum (ws.map changed) 4 0 t ≤ C.c40
  k31 : ∀ t : ℝ, derivSum (ws.map changed) 3 1 t ≤ C.c31
  k22 : ∀ t : ℝ, derivSum (ws.map changed) 2 2 t ≤ C.c22
  k21 : ∀ t : ℝ, derivSum (ws.map changed) 2 1 t ≤ C.c21
  k13 : ∀ t : ℝ, derivSum (ws.map changed) 1 3 t ≤ C.c13
  k12 : ∀ t : ℝ, derivSum (ws.map changed) 1 2 t ≤ C.c12
  k11 : ∀ t : ℝ, derivSum (ws.map changed) 1 1 t ≤ C.c11
  k04 : ∀ t : ℝ, derivSum (ws.map changed) 0 4 t ≤ C.c04
  k03 : ∀ t : ℝ, derivSum (ws.map changed) 0 3 t ≤ C.c03
  k02 : ∀ t : ℝ, derivSum (ws.map changed) 0 2 t ≤ C.c02
  k01 : ∀ t : ℝ, derivSum (ws.map changed) 0 1 t ≤ C.c01

namespace StepConst

variable (C : StepConst)

/-- Fourth derivative of one step turned rigidly about a point at the distance `r` from its midpoint (changed table). -/
def d4 (r : ℝ) : ℝ :=
  C.c40 + 4 * (2 * r) * C.c31 + 6 * ((2 * r) ^ 2 * C.c22 + (2 * r) * C.c21) +
    4 * ((2 * r) ^ 3 * C.c13 + 3 * (2 * r) ^ 2 * C.c12 + (2 * r) * C.c11) +
    ((2 * r) ^ 4 * C.c04 + 6 * (2 * r) ^ 3 * C.c03 + 7 * (2 * r) ^ 2 * C.c02 + (2 * r) * C.c01)

/-- Fourth derivative in the turn of the whole sum round a triangle with circumradius `R ≤ 1` and sides `≥ 1`: the midpoints of the steps of a side
lie at distances `≤ 1/2` and `≤ √(R² + (√3/2)√(R² - 1/4))` from the centre. -/
def d4tot (R : ℝ) : ℝ := 3 * (C.d4 (1 / 2) + C.d4 (√(R ^ 2 + √3 / 2 * √(R ^ 2 - 1 / 4))))

/-- `A20 + A02 + A01`. -/
def s0 : ℝ := C.a20 + C.a02 + C.a01
/-- `2(A10 + A01)`, the factor of a second derivative of `B`. -/
def l0 : ℝ := 2 * (C.a10 + C.a01)
/-- Second derivative of `Φ` in `B`, midpoint and direction fixed. -/
def g2 : ℝ := 2 * C.s0 + 4 * C.a11
/-- Fourth derivative of `Φ` in `B`, midpoint and direction fixed. -/
def g4 : ℝ := 2 * C.d4 (1 / 2)

end StepConst

/- ### 3. The claim about a shape -/

/-- `ex(T)`: the area less `√3/4`. -/
def excess (α A₁ A₂ : ℝ) : ℝ := 2 * circR α ^ 2 * (Real.sin A₁ * Real.sin A₂ * Real.sin (π - A₁ - A₂)) - √3 / 4

/-- **The claim about a shape:** `F(T) ≤ ex(T) - m` for every centre and every turn. -/
def Claim (Φ : ℝ² → ℝ² → ℝ) (α A₁ A₂ m : ℝ) : Prop :=
  ∀ (O : ℝ²) (ω : ℝ), circSum Φ O ω α A₁ (π - A₁ - A₂) ≤ excess α A₁ A₂ - m

/-- `n` units; `2^20` units are 30°. -/
def ang (n : ℕ) : ℝ := π / 6 * ((n : ℝ) / 2 ^ 20)

/-- The claim about the shape `(a, b₁, b₂)`, given in units. -/
def NClaim (Φ : ℝ² → ℝ² → ℝ) (a b₁ b₂ : ℕ) (m : ℝ) : Prop :=
  Claim Φ (π / 6 + ang a) (π / 6 + ang a + ang b₁) (π / 6 + ang a + ang b₂) m

/- ### 4. What the kernel delivers for a shape -/

/-- The six tests: the cubic through `f (j-1), …, f (j+2)` is `≤ c` on `[j, j+1]`, because its control values are (the interval cut once in the
middle). -/
def CubicLE (f : ℤ → ℝ) (c : ℝ) : Prop :=
  ∀ j : ℤ, f j ≤ c ∧
    -2 * f (j - 1) + 33 * f j + 6 * f (j + 1) - f (j + 2) ≤ 36 * c ∧
    -5 * f (j - 1) + 54 * f j + 27 * f (j + 1) - 4 * f (j + 2) ≤ 72 * c ∧
    -f (j - 1) + 9 * f j + 9 * f (j + 1) - f (j + 2) ≤ 16 * c ∧
    -4 * f (j - 1) + 27 * f j + 54 * f (j + 1) - 5 * f (j + 2) ≤ 72 * c ∧
    -f (j - 1) + 6 * f j + 33 * f (j + 1) - 2 * f (j + 2) ≤ 36 * c

/-- The position `(x/48)·e 0 + (y/48)·e 60°`. -/
def gridPt (x y : ℕ) : ℝ² := ((x : ℝ) / 48) • e 0 + ((y : ℝ) / 48) • e (π / 3)

/-- `F - ex` of the CHANGED table at the turn `ω₀ + 2πj/n` and a position of the grid. -/
def gridVal (ws : List WaveCoef) (α A₁ A₂ ω₀ : ℝ) (n x y : ℕ) (j : ℤ) : ℝ :=
  circSum (tablePhi (ws.map changed)) (gridPt x y) (ω₀ + 2 * π * (j : ℝ) / (n : ℝ)) α A₁ (π - A₁ - A₂) - excess α A₁ A₂

/-- **What one kernel leaf proves about a shape**, all rounding and interpolation in its tables included. -/
def GridClaim (ws : List WaveCoef) (α A₁ A₂ : ℝ) (n : ℕ) (c : ℝ) : Prop :=
  ∃ ω₀ : ℝ, ∀ x y : ℕ, x < 48 → y < 48 → CubicLE (gridVal ws α A₁ A₂ ω₀ n x y) c

/-- The error of the cubic between `n` turns. -/
def turnErr (C : StepConst) (R : ℝ) (n : ℕ) : ℝ := 3 / 128 * (2 * π / (n : ℝ)) ^ 4 * C.d4tot R

/-- The shape `(a, b₁, b₂)` has the margin `m` by a grid of some number of turns. The kernel push delivers this for every shape of the tree. -/
def GridMargin (ws : List WaveCoef) (C : StepConst) (a b₁ b₂ : ℕ) (m : ℝ) : Prop :=
  ∃ (n : ℕ) (c : ℝ), 0 < n ∧ GridClaim ws (π / 6 + ang a) (π / 6 + ang a + ang b₁) (π / 6 + ang a + ang b₂) n c ∧
    c + turnErr C (circR (π / 6 + ang a)) n ≤ -m

/- ### 5. The second derivative along the lines -/

/-- **b-lines** (`α` and one angle fixed, another angle varies): bound at the circumradius `R`. -/
def boundB (C : StepConst) (R : ℝ) : ℝ :=
  8 * C.s0 + (if R < 1 then 2 * max 0 (C.l0 / √(1 - R ^ 2) - (2 * C.s0 - 4 * C.a11)) else 0) + 8 * C.a02 * R ^ 2 + 8 * C.a01 * R

/-- A side with half length `≤ c < 1`, `|c'| ≤ H`, `|c''| ≤ K`, that turns with speed 1, while its midpoint moves like half of the other short side
(`c'`, `H'`, `K'`). -/
def sideCost (C : StepConst) (c H K c' H' K' : ℝ) : ℝ :=
  let ε : ℝ := H ^ 2 / (1 - c ^ 2)
  let P : ℝ := 2 * (1 + ε)
  let V : ℝ := c' ^ 2 + H' ^ 2
  C.s0 * P + 8 * C.a02 * V + 4 * C.a11 * √(P * (2 * V + P / 4)) + C.l0 * ((K + c * ε) / √(1 - c ^ 2)) +
    4 * C.a01 * √(max c' K' ^ 2 + 4 * H' ^ 2)

/-- The longest side, direction and midpoint fixed: half length `≤ c`, `|c'| ≤ P`, `|c''| ≤ Q`. The first bound uses that `Φ` is even in `B`, so it
holds up to length 2. -/
def longCost (C : StepConst) (c P Q : ℝ) : ℝ :=
  let near : ℝ := 0.36 * (C.g4 + C.g2) * P ^ 2 + 1.03 * C.g2 * Q
  if c < 1 then min near (C.g2 * P ^ 2 / (1 - c ^ 2) + C.l0 * ((Q + c * P ^ 2 / (1 - c ^ 2)) / √(1 - c ^ 2))) else near

/-- **a-lines** (`b₁`, `b₂` fixed, `α` varies): bound for all `α ∈ [α₀, α₁]`, `0 ≤ b₁ ≤ u`, `0 ≤ b₂ ≤ v`, `s₀ ≤ b₁ + b₂ ≤ s₁`. -/
def boundA (C : StepConst) (α₀ α₁ u v s₀ s₁ : ℝ) : ℝ :=
  let R : ℝ := circR α₀
  let c₁ : ℝ := R * Real.sin (α₀ + u)
  let c₂ : ℝ := R * Real.sin (α₀ + v)
  let H₁ : ℝ := 2 * R ^ 2 * Real.sin u
  let H₂ : ℝ := 2 * R ^ 2 * Real.sin v
  let K₁ : ℝ := 8 * R ^ 3 * Real.cos α₀ * Real.sin u
  let K₂ : ℝ := 8 * R ^ 3 * Real.cos α₀ * Real.sin v
  let c₃ : ℝ := R * (if 2 * α₀ + s₀ ≤ π / 2 ∧ π / 2 ≤ 2 * α₀ + s₁ then 1 else max (Real.sin (2 * α₀ + s₀)) (Real.sin (2 * α₀ + s₁)))
  let P : ℝ := (if α₁ + s₁ ≤ π / 2 then Real.sin (α₁ + s₁) else 1) + 2 * R ^ 2 * Real.cos α₀ * Real.sin (min s₁ (π / 2))
  let Q : ℝ := max (Real.cos (α₀ + s₀)) (4 * R ^ 3 * (1 + Real.cos α₀ ^ 2) * Real.sin (min s₁ (π / 2)) - Real.cos (α₁ + s₁))
  longCost C c₃ P Q + sideCost C c₁ H₁ K₁ c₂ H₂ K₂ + sideCost C c₂ H₂ K₂ c₁ H₁ K₁ +
    (2 * (K₁ * c₂ + 2 * H₁ * H₂ + c₁ * K₂) + 8 * (H₁ * c₂ + c₁ * H₂) * max 0 (-Real.cos (2 * α₁ + s₁)))

/-- **Lines from the unit triangle** (`σ = 90° - 3a` varies, `b_i = σ·t_i` with `t₁ ≤ t₂ ≤ t₃`, `t₁ + t₂ + t₃ = 1`): bound in the parameter `σ`,
for `σ ≤ 1/1000`. -/
def boundTip (C : StepConst) : ℝ := 0.57 * C.s0 + 0.82 * C.a02 + 1.8 * C.a11 + 0.5 * C.l0 + 1.7 * C.a01 + 0.115 * C.g2 + 0.5

/- ### 6. The boxes and the tree -/

/-- A box of shapes in units: `a ∈ [a₀, a₁]`, `b₁ ∈ [u₀, u₁]`, `b₂ ∈ [v₀, v₁]`. -/
structure Box where
  a₀ : ℕ
  a₁ : ℕ
  u₀ : ℕ
  u₁ : ℕ
  v₀ : ℕ
  v₁ : ℕ

namespace Box

variable (C : StepConst) (B : Box)

/-- Not empty, all eight corners admissible (`b₃ ≥ 0`), `A₁, A₂ < 90°`. -/
def Inside : Prop :=
  B.a₀ < B.a₁ ∧ B.u₀ < B.u₁ ∧ B.v₀ < B.v₁ ∧ 3 * B.a₁ + B.u₁ + B.v₁ ≤ 3 * 2 ^ 20 ∧ B.a₀ + B.u₁ < 2 * 2 ^ 20 ∧ B.a₀ + B.v₁ < 2 * 2 ^ 20

/-- No sorted shape with `a > a₀`, `b₁ > u₀`, `b₂ > v₀` (`≥` where the lower end is 0) lies in the box: `b₁ > b₂` or `b₂ > b₃` throughout. -/
def Outside : Prop := (0 < B.u₀ ∧ B.v₁ ≤ B.u₀) ∨ (0 < B.v₀ ∧ 3 * 2 ^ 20 ≤ 3 * B.a₀ + B.u₀ + 2 * B.v₀)

/-- What is lost in the direction `a`: `(width)²·bound/8`. -/
def lossA : ℝ := ang (B.a₁ - B.a₀) ^ 2 / 8 *
  boundA C (π / 6 + ang B.a₀) (π / 6 + ang B.a₁) (ang B.u₁) (ang B.v₁) (ang B.u₀ + ang B.v₀) (ang B.u₁ + ang B.v₁)

/-- The bound of the b-lines on the two faces `a = a₀`, `a = a₁`. -/
def faceB : ℝ := max (boundB C (circR (π / 6 + ang B.a₀))) (boundB C (circR (π / 6 + ang B.a₁)))

/-- What is lost in the direction `b₁`. -/
def lossU : ℝ := ang (B.u₁ - B.u₀) ^ 2 / 8 * B.faceB C

/-- What is lost in the direction `b₂`. -/
def lossV : ℝ := ang (B.v₁ - B.v₀) ^ 2 / 8 * B.faceB C

end Box

/-- The tree of cuts. -/
inductive Tree where
  /-- no sorted shape in the box -/
  | out : Tree
  /-- the box lies within the last level round the unit triangle -/
  | tip : Tree
  /-- claims at the eight corners -/
  | leaf : Tree
  /-- the box at the zero shape (1, 1, √3): claims at the seven other corners -/
  | zero : Tree
  /-- cut at `a = x` -/
  | cutA (x : ℕ) (l r : Tree) : Tree
  /-- cut at `b₁ = x` -/
  | cutU (x : ℕ) (l r : Tree) : Tree
  /-- cut at `b₂ = x` -/
  | cutV (x : ℕ) (l r : Tree) : Tree

/-- **The tree is right for the box.** `cl a b₁ b₂ m`: the shape has the margin `m` (`GridMargin` as the kernel push delivers it, `NClaim` in the
proof of soundness); `w`: the last level round the unit triangle is `σ ≤ 3w` units. -/
def Tree.OK (cl : ℕ → ℕ → ℕ → ℝ → Prop) (C : StepConst) (w : ℕ) : Tree → Box → Prop
  | .out, B => B.Outside
  | .tip, B => 2 ^ 20 ≤ B.a₀ + w
  | .leaf, B => B.Inside ∧ ∀ a ∈ ([B.a₀, B.a₁] : List ℕ), ∀ u ∈ ([B.u₀, B.u₁] : List ℕ), ∀ v ∈ ([B.v₀, B.v₁] : List ℕ),
      cl a u v (B.lossA C + B.lossU C + B.lossV C)
  | .zero, B => B.Inside ∧ B.a₀ = 0 ∧ B.u₀ = 0 ∧ B.v₀ = 0 ∧
      cl B.a₁ 0 0 (4 * B.lossA C) ∧ cl 0 B.u₁ 0 (4 * B.lossU C) ∧ cl 0 0 B.v₁ (4 * B.lossV C) ∧
      cl B.a₁ B.u₁ 0 (4 * (B.lossA C + B.lossU C)) ∧ cl B.a₁ 0 B.v₁ (4 * (B.lossA C + B.lossV C)) ∧
      cl 0 B.u₁ B.v₁ (4 * (B.lossU C + B.lossV C)) ∧ cl B.a₁ B.u₁ B.v₁ (4 * (B.lossA C + B.lossU C + B.lossV C))
  | .cutA x l r, B => l.OK cl C w { B with a₁ := x } ∧ r.OK cl C w { B with a₀ := x }
  | .cutU x l r, B => l.OK cl C w { B with u₁ := x } ∧ r.OK cl C w { B with u₀ := x }
  | .cutV x l r, B => l.OK cl C w { B with v₁ := x } ∧ r.OK cl C w { B with v₀ := x }

/-- All sorted shapes: `a ≤ 30°`, `b₁, b₂ ≤ 45°`. -/
def root : Box := ⟨0, 2 ^ 20, 0, 3 * 2 ^ 19, 0, 3 * 2 ^ 19⟩

/-- What is asked of the three shapes on the last level `σ = 3w` units round the unit triangle: the cone and the squares with side `w` on the level. -/
def tipNeed (C : StepConst) (w : ℕ) : ℝ :=
  (3 * ang w) ^ 2 * (boundTip C / 2 + boundB C (circR (π / 6 + ang (2 ^ 20 - w))) / 36)

/-- **The unit triangle:** claims at `b = (0, 0, 3w)`, `(0, w, 2w)`, `(w, w, w)` on the level `a = 30° - w`. -/
def TipOK (cl : ℕ → ℕ → ℕ → ℝ → Prop) (C : StepConst) (w : ℕ) : Prop :=
  0 < w ∧ w ≤ 2 ^ 8 ∧ cl (2 ^ 20 - w) 0 0 (tipNeed C w) ∧ cl (2 ^ 20 - w) 0 w (tipNeed C w) ∧ cl (2 ^ 20 - w) w w (tipNeed C w)

/-- **What the kernel push delivers for a table.** -/
def Certificate (ws : List WaveCoef) (C : StepConst) : Prop :=
  ∃ (w : ℕ) (T : Tree), TipOK (GridMargin ws C) C w ∧ T.OK (GridMargin ws C) C w root

/- ### 7. What the soundness push proves -/

/-- The claim doesn't depend on the order of the first two angles (for tables with a mirror: `phiR_mirror`, `phiA_mirror`). -/
def ClaimSymm (Φ : ℝ² → ℝ² → ℝ) : Prop := ∀ α A₁ A₂ m : ℝ, Claim Φ α A₁ A₂ m → Claim Φ α A₂ A₁ m

/-- **The soundness theorem.** The first hypothesis is `PositionLemma`'s: the grid of positions doesn't see waves of high degree. -/
def Soundness : Prop :=
  ∀ (ws : List WaveCoef) (C : StepConst), (∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) → StepBounds ws C → ClaimSymm (tablePhi ws) →
    Certificate ws C → SortedCert (tablePhi ws)

/-- Between the turns: from the six tests at `n` turns to every turn, at a fixed centre (changed table). -/
def TurnLemma (ws : List WaveCoef) (C : StepConst) : Prop :=
  ∀ (α A₁ A₂ ω₀ c : ℝ) (O : ℝ²) (n : ℕ), 0 < n → AngleShape α A₁ A₂ (π - A₁ - A₂) →
    CubicLE (fun j : ℤ => circSum (tablePhi (ws.map changed)) O (ω₀ + 2 * π * (j : ℝ) / (n : ℝ)) α A₁ (π - A₁ - A₂)) c →
    ∀ ω : ℝ, circSum (tablePhi (ws.map changed)) O ω α A₁ (π - A₁ - A₂) ≤ c + turnErr C (circR α) n

/-- Between the positions: the changed table on 48 × 48 positions bounds the table itself everywhere, at a fixed turn. -/
def PositionLemma (ws : List WaveCoef) : Prop :=
  (∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) → ∀ α A₁ A₂ ω c : ℝ,
    (∀ x y : ℕ, x < 48 → y < 48 → circSum (tablePhi (ws.map changed)) (gridPt x y) ω α A₁ (π - A₁ - A₂) ≤ c) →
    ∀ O : ℝ², circSum (tablePhi ws) O ω α A₁ (π - A₁ - A₂) ≤ c

/-- **b-lines:** `A₁` runs over `[p, q]`, `α` and `A₂` are fixed. (For the lines on which `A₂` runs, turn the names of the angles round once.) -/
def LineBLemma (ws : List WaveCoef) (C : StepConst) : Prop :=
  ∀ α A₂ p q m₀ m₁ : ℝ, π / 6 ≤ α → α ≤ p → p < q → α ≤ A₂ → q + A₂ + α ≤ π →
    Claim (tablePhi ws) α p A₂ m₀ → Claim (tablePhi ws) α q A₂ m₁ → ∀ x : ℝ, p ≤ x → x ≤ q →
    Claim (tablePhi ws) α x A₂ (((q - x) * m₀ + (x - p) * m₁) / (q - p) - boundB C (circR α) * ((x - p) * (q - x)) / 2)

/-- **a-lines:** `α` runs over `[α₀, α₁]`, `b₁` and `b₂` are fixed. -/
def LineALemma (ws : List WaveCoef) (C : StepConst) : Prop :=
  ∀ α₀ α₁ b₁ b₂ u v s₀ s₁ m₀ m₁ : ℝ, π / 6 ≤ α₀ → α₀ < α₁ → 0 ≤ b₁ → b₁ ≤ u → 0 ≤ b₂ → b₂ ≤ v → 0 ≤ s₀ → s₀ ≤ b₁ + b₂ → b₁ + b₂ ≤ s₁ →
    α₀ + u < π / 2 → α₀ + v < π / 2 → 3 * α₁ + s₁ ≤ π →
    Claim (tablePhi ws) α₀ (α₀ + b₁) (α₀ + b₂) m₀ → Claim (tablePhi ws) α₁ (α₁ + b₁) (α₁ + b₂) m₁ → ∀ α : ℝ, α₀ ≤ α → α ≤ α₁ →
    Claim (tablePhi ws) α (α + b₁) (α + b₂)
      (((α₁ - α) * m₀ + (α - α₀) * m₁) / (α₁ - α₀) - boundA C α₀ α₁ u v s₀ s₁ * ((α - α₀) * (α₁ - α)) / 2)

/-- **Lines from the unit triangle:** `σ` runs over `[0, σ₁]`, the shape at `σ` is `α = 60° - σ/3`, `b_i = σ·t_i`. -/
def TipLineLemma (ws : List WaveCoef) (C : StepConst) : Prop :=
  ∀ σ₁ t₁ t₂ m : ℝ, 0 < σ₁ → σ₁ ≤ 1 / 1000 → 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 1 - t₁ - t₂ →
    Claim (tablePhi ws) (π / 3 - σ₁ / 3) (π / 3 - σ₁ / 3 + σ₁ * t₁) (π / 3 - σ₁ / 3 + σ₁ * t₂) m → ∀ σ : ℝ, 0 ≤ σ → σ ≤ σ₁ →
    Claim (tablePhi ws) (π / 3 - σ / 3) (π / 3 - σ / 3 + σ * t₁) (π / 3 - σ / 3 + σ * t₂) (σ / σ₁ * m - boundTip C * (σ * (σ₁ - σ)) / 2)

/- ### 8. The two tables -/

/-- The constants of Table R (each about 0.5% above the value found in floats). -/
def constR : StepConst where
  a20 := 12.5
  a10 := 0.859
  a11 := 5.88
  a02 := 8.89
  a01 := 1.407
  c40 := 3468
  c31 := 1403
  c22 := 794
  c21 := 92.8
  c13 := 454
  c12 := 49.1
  c11 := 5.98
  c04 := 609
  c03 := 69
  c02 := 9.02
  c01 := 1.421

/-- The constants of Table A (each about 0.5% above the value found in floats). -/
def constA : StepConst where
  a20 := 10.75
  a10 := 0.772
  a11 := 5.445
  a02 := 10.66
  a01 := 1.54
  c40 := 3353
  c31 := 1255
  c22 := 664
  c21 := 78.2
  c13 := 442
  c12 := 46.9
  c11 := 5.57
  c04 := 841
  c03 := 90.4
  c02 := 10.9
  c01 := 1.563

/-- Table R has only waves of degree at most 4 in each direction. -/
theorem small_R : ∀ w ∈ tableR.map IntWave.toCoef, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4 := by
  have h : ∀ r ∈ tableR, r.p.natAbs ≤ 4 ∧ r.q.natAbs ≤ 4 := by decide
  intro w hw
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
  exact h r hr

/-- Table A has only waves of degree at most 4 in each direction. -/
theorem small_A : ∀ w ∈ tableA.map IntWave.toCoef, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4 := by
  have h : ∀ r ∈ tableA, r.p.natAbs ≤ 4 ∧ r.q.natAbs ≤ 4 := by decide
  intro w hw
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
  exact h r hr

/-- **How the pieces fit:** soundness (`hs`), the constants (`bR`, `bA`) and the mirrors (`sR`, `sA`) from the soundness push, the two certificates
(`cR`, `cA`) from the kernel push. -/
theorem existsWave_of_certificates (hs : Soundness) (bR : StepBounds (tableR.map IntWave.toCoef) constR)
    (bA : StepBounds (tableA.map IntWave.toCoef) constA) (sR : ClaimSymm phiR) (sA : ClaimSymm phiA)
    (cR : Certificate (tableR.map IntWave.toCoef) constR) (cA : Certificate (tableA.map IntWave.toCoef) constA) : ExistsWave 0.2044 :=
  existsWave_of_sortedCert (hs _ _ small_R bR sR cR) (hs _ _ small_A bA sA cA)

end

end E99Hoop.PairCert
