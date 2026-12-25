module

public import E99Hoop.Slim.S18.DStmt

@[expose] public section

/-!
# Version two of the level design: statements

Version one goes from level to level by a second-order bound (`boundA`). Version two takes control values in the LEVEL too, so it needs the fourth
derivative of `fL` in `α` at a fixed turn, fixed `x = 2b₁`, `y = 2b₂` and a fixed centre. Named statements only; the closed formulas were tested in floats
against automatic derivatives.

With `κ = cot α` and `R = circR α`: a short side has the half length `R·sin(α + b) = (cos b + κ·sin b)/2`, its direction turns with speed 1, one end
moves on a fixed ray with `R`. The far side has the half length `R·sin(2α + s) = (cos(α + s) + κ·sin(α + s))/2`, `s = b₁ + b₂`; its direction is FIXED and
its midpoint moves on a fixed ray with `R·cos(2α + s)`.

`R` is not smooth on the whole line, so the statements speak of an interval: `ChainOn`, `OnFour`.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04

set_option autoImplicit false

namespace E99Hoop.Slim.S18

noncomputable section

/- ### Paths on an interval -/

/-- Four derivatives (from both sides) at every point of `[p, q]`. -/
structure ChainOn (p q : ℝ) (F F1 F2 F3 F4 : ℝ → ℝ) : Prop where
  d1 : ∀ s : ℝ, p ≤ s → s ≤ q → HasDerivAt F (F1 s) s
  d2 : ∀ s : ℝ, p ≤ s → s ≤ q → HasDerivAt F1 (F2 s) s
  d3 : ∀ s : ℝ, p ≤ s → s ≤ q → HasDerivAt F2 (F3 s) s
  d4 : ∀ s : ℝ, p ≤ s → s ≤ q → HasDerivAt F3 (F4 s) s

/-- `f` agrees between `p` and `q` with a function that has four derivatives on the whole line, the fourth at most `M` between `p` and `q`. -/
def OnFour (f : ℝ → ℝ) (p q M : ℝ) : Prop := ∃ F : ℝ → ℝ, (∀ s : ℝ, p ≤ s → s ≤ q → F s = f s) ∧ LocalFour F p q M

/-- **K1a.** A chain on an interval goes on over the whole line. -/
def ExtendStmt : Prop := ∀ (p q : ℝ) (F F1 F2 F3 F4 : ℝ → ℝ), p ≤ q → ChainOn p q F F1 F2 F3 F4 →
  ∃ G G1 G2 G3 G4 : ℝ → ℝ, TurnH.Chain4 G G1 G2 G3 G4 ∧
    ∀ s : ℝ, p ≤ s → s ≤ q → G s = F s ∧ G1 s = F1 s ∧ G2 s = F2 s ∧ G3 s = F3 s ∧ G4 s = F4 s

/- ### `B = arccos c` along a path -/

/-- `sin B`. -/
def sB (c : ℕ → ℝ) : ℝ := √(1 - c 0 ^ 2)
/-- `B'` (with its sign) and bounds of `|B''|`, `|B'''|`, `|B''''|`, from the derivatives `c 0 … c 4` of `c = cos B`. -/
def aB (c : ℕ → ℝ) : ℕ → ℝ
  | 1 => -(c 1 / sB c)
  | 2 => |c 2| / sB c + |c 0| * c 1 ^ 2 / sB c ^ 3
  | 3 => |c 3| / sB c + 3 * |c 0 * c 1 * c 2| / sB c ^ 3 + |c 1| ^ 3 * (1 + 2 * c 0 ^ 2) / sB c ^ 5
  | 4 => |c 4| / sB c + |c 0| * (4 * |c 1 * c 3| + 3 * c 2 ^ 2) / sB c ^ 3 + 6 * c 1 ^ 2 * |c 2| * (1 + 2 * c 0 ^ 2) / sB c ^ 5 +
      |c 0| * c 1 ^ 4 * (9 + 6 * c 0 ^ 2) / sB c ^ 7
  | _ => 0

/-- **K1b.** The four derivatives of `arccos c` where `|c| < 1`. -/
def ArcPathStmt : Prop := ∀ (p q : ℝ) (c : ℝ → ℕ → ℝ),
  ChainOn p q (fun a : ℝ => c a 0) (fun a : ℝ => c a 1) (fun a : ℝ => c a 2) (fun a : ℝ => c a 3) (fun a : ℝ => c a 4) →
  (∀ a : ℝ, p ≤ a → a ≤ q → |c a 0| < 1) →
  ∃ B2 B3 B4 : ℝ → ℝ, ChainOn p q (fun a : ℝ => Real.arccos (c a 0)) (fun a : ℝ => aB (c a) 1) B2 B3 B4 ∧
    ∀ a : ℝ, p ≤ a → a ≤ q → |B2 a| ≤ aB (c a) 2 ∧ |B3 a| ≤ aB (c a) 3 ∧ |B4 a| ≤ aB (c a) 4

/- ### The functions of the level and their derivatives in closed form -/

/-- `cot a`. -/
def kt (a : ℝ) : ℝ := Real.cos a / Real.sin a
/-- `cot a` and its derivatives. -/
def kD (a : ℝ) : ℕ → ℝ
  | 0 => kt a
  | 1 => -(1 + kt a ^ 2)
  | 2 => 2 * kt a * (1 + kt a ^ 2)
  | 3 => -(2 * (1 + kt a ^ 2) * (1 + 3 * kt a ^ 2))
  | 4 => 8 * kt a * (1 + kt a ^ 2) * (2 + 3 * kt a ^ 2)
  | _ => 0
/-- `R = circR a` and its derivatives. -/
def rD (a : ℝ) : ℕ → ℝ
  | 0 => circR a
  | 1 => -(circR a * kt a)
  | 2 => circR a * (1 + 2 * kt a ^ 2)
  | 3 => -(circR a * kt a * (5 + 6 * kt a ^ 2))
  | 4 => circR a * (5 + 28 * kt a ^ 2 + 24 * kt a ^ 4)
  | _ => 0
/-- A short side's half length `R·sin(a + b)` and its derivatives. -/
def cS (b a : ℝ) : ℕ → ℝ
  | 0 => (Real.cos b + kD a 0 * Real.sin b) / 2
  | j + 1 => kD a (j + 1) * Real.sin b / 2
/-- `R·cos(a + b)` and its derivatives. -/
def mS (b a : ℝ) : ℕ → ℝ
  | 0 => (kD a 0 * Real.cos b - Real.sin b) / 2
  | j + 1 => kD a (j + 1) * Real.cos b / 2
/-- The far side's half length `R·sin(2a + s)` and its derivatives. -/
def cF (s a : ℝ) : ℕ → ℝ
  | 0 => (Real.cos (a + s) + kD a 0 * Real.sin (a + s)) / 2
  | 1 => (-Real.sin (a + s) + kD a 1 * Real.sin (a + s) + kD a 0 * Real.cos (a + s)) / 2
  | 2 => (-Real.cos (a + s) + kD a 2 * Real.sin (a + s) + 2 * kD a 1 * Real.cos (a + s) - kD a 0 * Real.sin (a + s)) / 2
  | 3 => (Real.sin (a + s) + kD a 3 * Real.sin (a + s) + 3 * kD a 2 * Real.cos (a + s) - 3 * kD a 1 * Real.sin (a + s) - kD a 0 * Real.cos (a + s)) / 2
  | 4 => (Real.cos (a + s) + kD a 4 * Real.sin (a + s) + 4 * kD a 3 * Real.cos (a + s) - 6 * kD a 2 * Real.sin (a + s) - 4 * kD a 1 * Real.cos (a + s) +
      kD a 0 * Real.sin (a + s)) / 2
  | _ => 0
/-- `R·cos(2a + s)` and its derivatives. -/
def mF (s a : ℝ) : ℕ → ℝ
  | 0 => (kD a 0 * Real.cos (a + s) - Real.sin (a + s)) / 2
  | 1 => (-Real.cos (a + s) + kD a 1 * Real.cos (a + s) - kD a 0 * Real.sin (a + s)) / 2
  | 2 => (Real.sin (a + s) + kD a 2 * Real.cos (a + s) - 2 * kD a 1 * Real.sin (a + s) - kD a 0 * Real.cos (a + s)) / 2
  | 3 => (Real.cos (a + s) + kD a 3 * Real.cos (a + s) - 3 * kD a 2 * Real.sin (a + s) - 3 * kD a 1 * Real.cos (a + s) + kD a 0 * Real.sin (a + s)) / 2
  | 4 => (-Real.sin (a + s) + kD a 4 * Real.cos (a + s) - 4 * kD a 3 * Real.sin (a + s) - 6 * kD a 2 * Real.cos (a + s) + 4 * kD a 1 * Real.sin (a + s) +
      kD a 0 * Real.cos (a + s)) / 2
  | _ => 0

/-- A family of five functions is a chain. -/
def IsCh (p q : ℝ) (f : ℝ → ℕ → ℝ) : Prop :=
  ChainOn p q (fun a : ℝ => f a 0) (fun a : ℝ => f a 1) (fun a : ℝ => f a 2) (fun a : ℝ => f a 3) (fun a : ℝ => f a 4)

/-- **K1c.** The closed forms are the derivatives, and the first entries are what they are said to be. -/
def LevelChainsStmt : Prop :=
  (∀ p q : ℝ, (∀ a : ℝ, p ≤ a → a ≤ q → 0 < Real.sin a) →
    IsCh p q rD ∧ (∀ b : ℝ, IsCh p q (cS b) ∧ IsCh p q (mS b)) ∧ ∀ s : ℝ, IsCh p q (cF s) ∧ IsCh p q (mF s)) ∧
  ∀ a : ℝ, 0 < Real.sin a → (∀ b : ℝ, circR a * Real.sin (a + b) = cS b a 0 ∧ circR a * Real.cos (a + b) = mS b a 0) ∧
    ∀ s : ℝ, circR a * Real.sin (2 * a + s) = cF s a 0 ∧ circR a * Real.cos (2 * a + s) = mF s a 0

/- ### The bounds -/

/-- Bound of the fourth derivative of a product, the share of the excess. -/
def prod4 (c m : ℕ → ℝ) : ℝ := |c 4 * m 0| + 4 * |c 3 * m 1| + 6 * |c 2 * m 2| + 4 * |c 1 * m 3| + |c 0 * m 4|

/-- Twice the speed of the midpoint of the step beside the moving end: `|2R'·e(t) + P·J e(β)|`, `x = sin(β - t)`. -/
def sp1 (r P x : ℝ) : ℝ := √(4 * r ^ 2 + P ^ 2 - 4 * r * P * x)
/-- Twice the speed of the midpoint of the other step of that path: `|2R'·e(t) + 2P·J e(β) + Q·J e(β')|`. -/
def sp2 (r P Q x y z : ℝ) : ℝ := √(4 * r ^ 2 + 4 * P ^ 2 + Q ^ 2 - 8 * r * P * x - 4 * r * Q * y + 4 * P * Q * z)

/-- **A short side in the level:** the bound of its fourth derivative. The directions of its steps have the speeds `P = 1 + B'` and `Q = 1 - B'`. -/
def levS (C : StepConst) (a b : ℝ) : ℝ :=
  let r : ℕ → ℝ := rD a
  let x : ℕ → ℝ := aB (cS b a)
  let P : ℝ := 1 + x 1
  let Q : ℝ := 1 - x 1
  let B : ℝ := Real.arccos (cS b a 0)
  (quart C |P| (x 2) (x 3) (x 4) (sp1 (r 1) P (Real.cos (a + b + B))) (2 * |r 2| + ej2 |P| (x 2)) (2 * |r 3| + ej3 |P| (x 2) (x 3))
        (2 * |r 4| + ej4 |P| (x 2) (x 3) (x 4)) +
      quart C |Q| (x 2) (x 3) (x 4) (sp1 (r 1) Q (Real.cos (a + b - B))) (2 * |r 2| + ej2 |Q| (x 2)) (2 * |r 3| + ej3 |Q| (x 2) (x 3))
        (2 * |r 4| + ej4 |Q| (x 2) (x 3) (x 4)) +
      quart C |Q| (x 2) (x 3) (x 4) (sp2 (r 1) P Q (Real.cos (a + b + B)) (Real.cos (a + b - B)) (Real.cos (2 * B)))
        (2 * |r 2| + 2 * ej2 |P| (x 2) + ej2 |Q| (x 2)) (2 * |r 3| + 2 * ej3 |P| (x 2) (x 3) + ej3 |Q| (x 2) (x 3))
        (2 * |r 4| + 2 * ej4 |P| (x 2) (x 3) (x 4) + ej4 |Q| (x 2) (x 3) (x 4)) +
      quart C |P| (x 2) (x 3) (x 4) (sp2 (r 1) Q P (Real.cos (a + b - B)) (Real.cos (a + b + B)) (Real.cos (2 * B)))
        (2 * |r 2| + 2 * ej2 |Q| (x 2) + ej2 |P| (x 2)) (2 * |r 3| + 2 * ej3 |Q| (x 2) (x 3) + ej3 |P| (x 2) (x 3))
        (2 * |r 4| + 2 * ej4 |Q| (x 2) (x 3) (x 4) + ej4 |P| (x 2) (x 3) (x 4))) / 2 +
    prod4 (cS b a) (mS b a)

/-- **The far side in the level:** its direction is fixed, the steps turn with `± B'`. -/
def levF (C : StepConst) (a s : ℝ) : ℝ :=
  let m : ℕ → ℝ := mF s a
  let x : ℕ → ℝ := aB (cF s a)
  quart C |x 1| (x 2) (x 3) (x 4) (√(4 * m 1 ^ 2 + x 1 ^ 2 + 4 * m 1 * x 1 * cF s a 0)) (2 * |m 2| + ej2 |x 1| (x 2)) (2 * |m 3| + ej3 |x 1| (x 2) (x 3))
      (2 * |m 4| + ej4 |x 1| (x 2) (x 3) (x 4)) +
    quart C |x 1| (x 2) (x 3) (x 4) (√(4 * m 1 ^ 2 + x 1 ^ 2 - 4 * m 1 * x 1 * cF s a 0)) (2 * |m 2| + ej2 |x 1| (x 2)) (2 * |m 3| + ej3 |x 1| (x 2) (x 3))
      (2 * |m 4| + ej4 |x 1| (x 2) (x 3) (x 4)) +
    prod4 (cF s a) (mF s a)

/-- **K2.** The two short sides. -/
def LevShortStmt : Prop := ∀ (ws : List WaveCoef) (C : StepConst), FourBounds ws C → (∀ w ∈ ws, 2 / √3 ≤ ‖w.k‖) → ∀ (O : ℝ²) (t b p q M : ℝ),
  π / 6 < p → p ≤ q → q ≤ π / 2 → (∀ a : ℝ, p ≤ a → a ≤ q → levS C a b ≤ M) →
    OnFour (fun a : ℝ => Gs ws O (circR a) t (t + 2 * a + 2 * b)) p q M ∧ OnFour (fun a : ℝ => Gs ws O (circR a) (t - 2 * a - 2 * b) t) p q M

/-- **K3.** The far side. -/
def LevFarStmt : Prop := ∀ (ws : List WaveCoef) (C : StepConst), FourBounds ws C → (∀ w ∈ ws, 2 / √3 ≤ ‖w.k‖) → ∀ (O : ℝ²) (t b₁ b₂ p q M : ℝ),
  π / 6 < p → p ≤ q → q ≤ π / 2 → (∀ a : ℝ, p ≤ a → a ≤ q → levF C a (b₁ + b₂) ≤ M) →
    OnFour (fun a : ℝ => Gs ws O (circR a) (t + 2 * a + 2 * b₂) (t - 2 * a - 2 * b₁ + 2 * π)) p q M

/-- **`fL` in the level:** the three sides together. -/
def LevelFourStmt : Prop := ∀ (ws : List WaveCoef) (C : StepConst), FourBounds ws C → (∀ w ∈ ws, 2 / √3 ≤ ‖w.k‖) → ∀ (O : ℝ²) (t b₁ b₂ p q M₁ M₂ M₃ : ℝ),
  π / 6 < p → p ≤ q → q ≤ π / 2 → (∀ a : ℝ, p ≤ a → a ≤ q → levS C a b₂ ≤ M₁ ∧ levF C a (b₁ + b₂) ≤ M₂ ∧ levS C a b₁ ≤ M₃) →
    OnFour (fun a : ℝ => fL ws O a t (2 * b₁) (2 * b₂)) p q (M₁ + M₂ + M₃)

/- ### The tensor step with levels -/

/-- **K4. The analysis of one box** `[p, q] × [p', q']` in the shapes, `[p'', q'']` in the level (steps `d` and `w`): `CellLe` with a third rule. The turn first, at the
real point, then the level, then `x` and `y`: `Ma` is needed at real `x`, `y` only, `M₁`, `M₃` at all levels of the nodes. -/
def Cell3Stmt : Prop :=
  ∀ (ws : List WaveCoef) (C : StepConst), FourBounds ws C → ∀ (α₀ w : ℝ) (O : ℝ²) (ω₀ m M₁ M₃ Ma : ℝ) (n g : ℕ) (ra rx ry : List Row)
    (p'' q'' Ka νa p q Kx νx p' q' Ky νy : ℝ) (la ha lx hx ly hy : ℤ), 0 < n → Rule ra p'' q'' Ka νa la ha → Rule rx p q Kx νx lx hx → Rule ry p' q' Ky νy ly hy →
    0 ≤ Ka → 0 ≤ νa → 0 ≤ Kx → 0 ≤ νx → 0 ≤ Ky → 0 ≤ M₁ → 0 ≤ M₃ → 0 ≤ Ma →
    let d : ℝ := 2 * ang g
    (∀ i : ℤ, la ≤ i → i ≤ ha →
      SideFour ws O (circR (α₀ + w * (i : ℝ))) (2 * (α₀ + w * (i : ℝ)) + d * min (lx : ℝ) (ly : ℝ)) (2 * (α₀ + w * (i : ℝ)) + d * max (hx : ℝ) (hy : ℝ)) M₁ ∧
      SideFour ws O (circR (α₀ + w * (i : ℝ))) (2 * π - 4 * (α₀ + w * (i : ℝ)) - d * ((hx : ℝ) + (hy : ℝ)))
        (2 * π - 4 * (α₀ + w * (i : ℝ)) - d * ((lx : ℝ) + (ly : ℝ))) M₃) →
    (∀ t x y : ℝ, p ≤ x → x ≤ q → p' ≤ y → y ≤ q' → OnFour (fun z : ℝ => fL ws O (α₀ + w * z) t (d * x) (d * y)) (la : ℝ) (ha : ℝ) (w ^ 4 * Ma)) →
    (∀ τ ∈ ra, ∀ ρ ∈ rx, ∀ σ ∈ ry, ∀ t : ℤ, (τ.app fun i : ℤ => testVal ws O (α₀ + w * (i : ℝ)) ω₀ n g ρ σ t) ≤ -m) →
    ∀ t z x y : ℝ, p'' ≤ z → z ≤ q'' → p ≤ x → x ≤ q → p' ≤ y → y ≤ q' →
      AngleShape (α₀ + w * z) (α₀ + w * z + d * x / 2) (α₀ + w * z + d * y / 2) (π - (α₀ + w * z + d * x / 2) - (α₀ + w * z + d * y / 2)) →
      fL ws O (α₀ + w * z) t (d * x) (d * y) ≤
        -m + (35 / 1152 * (2 * π / (n : ℝ)) ^ 4 * C.d4tot (circR (α₀ + w * z)) + 5 / 3 * (Ka * (w ^ 4 * Ma) + νa * ((Kx + νx * Ky) * d ^ 4 * (M₁ + M₃))))

end

end E99Hoop.Slim.S18
