module

public import E99Hoop.Wave.Tables

@[expose] public section

/-!
# The kernel function behind `StepBounds` (push HSOUND, helper BOUNDS)

Integers in units of `2^-80`. At a node `t = T/2^20` the function `waveJ` computes upper bounds (units `2^-40`) for the moduli of the derivatives
of order 0 to 4 of `w_k` (table coefficients as integers over `2^20`), by the product and quotient rules at one point; `nodeOK` compares the
weighted sums over a table with the constants less `e²M/8`, `e` the distance to the next nodes. No proof here; the meaning: `BoundsSound.lean`.
-/

set_option autoImplicit false

namespace E99Hoop.Sound.Bounds

/-- Product of two numbers in units of `2^-80`. -/
def mu (x y : ℤ) : ℤ := Int.shiftRight (Int.mul x y) 80
/-- Quotient of two numbers in units of `2^-80`. -/
def dv (x y : ℤ) : ℤ := Int.ediv (Int.mul x 1208925819614629174706176) y

/-- A complex number in units of `2^-80`. -/
structure CI where
  re : ℤ
  im : ℤ

def CI.mul (a b : CI) : CI := ⟨mu a.re b.re - mu a.im b.im, mu a.re b.im + mu a.im b.re⟩
def CI.conj (a : CI) : CI := ⟨a.re, -a.im⟩
def CI.one : CI := ⟨1208925819614629174706176, 0⟩

/-- The term `(iy)^n/n!` and the sum of the terms before it. -/
noncomputable def expN (Y : ℤ) (n : ℕ) : CI × CI :=
  Nat.rec (motive := fun _ => CI × CI) (CI.one, ⟨0, 0⟩)
    (fun k p => (⟨-(Int.ediv (mu Y p.1.im) (Int.ofNat (Nat.succ k))), Int.ediv (mu Y p.1.re) (Int.ofNat (Nat.succ k))⟩, ⟨p.2.re + p.1.re, p.2.im + p.1.im⟩)) n

/-- `exp(iy)` for `|y| ≤ 4`. -/
noncomputable def expI (Y : ℤ) : CI := (expN Y 40).2

/-- What depends on the node only. -/
structure Node where
  /-- `π cos t` -/
  A : ℤ
  /-- `(π/√3) sin t` -/
  B : ℤ
  /-- `π sin t` -/
  A' : ℤ
  /-- `(π/√3) cos t` -/
  B' : ℤ
  /-- the powers of `exp(iπ(cos t - sin t/√3))` -/
  U : List CI
  /-- the powers of `exp(2iπ sin t/√3)` -/
  V : List CI
  z3 : CI
  z6 : CI
  z12 : CI
  z18 : CI

/-- `π·2^80` -/
def PI : ℤ := 3797952473636338580790842
/-- `2^80/√3` -/
def IS : ℤ := 697973647384795113131132

def powL (u : CI) : List CI :=
  let u2 := CI.mul u u
  [CI.one, u, u2, CI.mul u u2, CI.mul u2 u2]

noncomputable def mkNode (T : ℤ) : Node :=
  let z := expI (T * 1152921504606846976)
  let z2 := CI.mul z z
  let z3 := CI.mul z z2
  let z6 := CI.mul z3 z3
  let z12 := CI.mul z6 z6
  let PS := mu PI IS
  let A := mu PI z.re
  let B := mu PS z.im
  ⟨A, B, mu PI z.im, mu PS z.re, powL (expI (A - B)), powL (expI (2 * B)), z3, z6, z12, CI.mul z6 z12⟩

/-- The power with an integer exponent `|p| ≤ 4`. -/
def pick (l : List CI) (p : ℤ) : CI :=
  match p with
  | Int.ofNat n => l.getD n CI.one
  | Int.negSucc n => CI.conj (l.getD (n + 1) CI.one)

/-- Five upper bounds, one for each order. -/
structure B5 where
  n0 : ℕ
  n1 : ℕ
  n2 : ℕ
  n3 : ℕ
  n4 : ℕ

/-- An upper bound of `√X`: four steps of Newton's method from a power of 2. -/
def nsq (X : ℕ) : ℕ :=
  let a := Nat.pow 2 (Nat.div (Nat.log2 X) 2 + 1)
  let b := Nat.succ (Nat.div (Nat.add a (Nat.div X a)) 2)
  let c := Nat.succ (Nat.div (Nat.add b (Nat.div X b)) 2)
  let d := Nat.succ (Nat.div (Nat.add c (Nat.div X c)) 2)
  Nat.succ (Nat.div (Nat.add d (Nat.div X d)) 2)

/-- From units of `2^-100`, with the error `δ·2^60`, to an upper bound in units of `2^-40`. -/
def up (δ : ℕ) (x : ℤ) : ℕ := Nat.add (Nat.div (Int.natAbs x) 1152921504606846976) δ
def modB (δ : ℕ) (x y : ℤ) : ℕ :=
  let a := up δ x
  let b := up δ y
  nsq (Nat.add (Nat.mul a a) (Nat.mul b b))

/-- `sin φ` and its derivatives, `φ = π⟨k, e t⟩`. -/
structure SJ where
  s0 : ℤ
  s1 : ℤ
  s2 : ℤ
  s3 : ℤ
  s4 : ℤ

def sinJ (f a c s : ℤ) : SJ :=
  let a2 := mu a a
  ⟨s, mu a c, -(mu a2 s + mu f c), 3 * mu (mu a f) s - mu (mu a2 a + a) c,
    mu (mu a2 a2 + 4 * a2 - 3 * mu f f) s + mu (6 * mu a2 f + f) c⟩

/-- `3cot 3t · sin φ` and its derivatives, by the quotient rule. -/
def polJ (c3 s3 : ℤ) (S : SJ) : SJ :=
  let C0 := mu c3 S.s0
  let C1 := mu c3 S.s1
  let C2 := mu c3 S.s2
  let D0 := mu s3 S.s0
  let D1 := mu s3 S.s1
  let N0 := 3 * C0
  let P0 := dv N0 s3
  let G0 := mu c3 P0
  let N1 := 3 * (C1 - 3 * D0) - 3 * G0
  let P1 := dv N1 s3
  let G1 := mu c3 P1
  let N2 := 3 * (C2 - 6 * D1 - 9 * C0) - (6 * G1 - 9 * N0)
  let P2 := dv N2 s3
  let N3 := 3 * (mu c3 S.s3 - 9 * mu s3 S.s2 - 27 * C1 + 27 * D0) - (9 * mu c3 P2 - 27 * N1 - 27 * G0)
  let P3 := dv N3 s3
  let N4 := 3 * (mu c3 S.s4 - 12 * mu s3 S.s3 - 54 * C2 + 108 * D1 + 81 * C0) - (12 * mu c3 P3 - 54 * N2 - 108 * G1 + 81 * N0)
  ⟨P0, P1, P2, P3, dv N4 s3⟩

/-- The real or the imaginary part of `w_k` and its derivatives, times `2^20`. -/
def partJ (nd : Node) (S P : SJ) (c a1 a2 a3 b1 b2 b3 : ℤ) : SJ :=
  let X1 := a1 * nd.z6.re + b1 * nd.z6.im
  let Y1 := b1 * nd.z6.re - a1 * nd.z6.im
  let X2 := a2 * nd.z12.re + b2 * nd.z12.im
  let Y2 := b2 * nd.z12.re - a2 * nd.z12.im
  let X3 := a3 * nd.z18.re + b3 * nd.z18.im
  let Y3 := b3 * nd.z18.re - a3 * nd.z18.im
  let T0 := X1 + X2 + X3
  let T1 := 6 * Y1 + 12 * Y2 + 18 * Y3
  let T2 := -(36 * X1 + 144 * X2 + 324 * X3)
  let T3 := -(216 * Y1 + 1728 * Y2 + 5832 * Y3)
  let T4 := 1296 * X1 + 20736 * X2 + 104976 * X3
  ⟨c * P.s0 + mu T0 S.s0,
    c * P.s1 + mu T1 S.s0 + mu T0 S.s1,
    c * P.s2 + mu T2 S.s0 + 2 * mu T1 S.s1 + mu T0 S.s2,
    c * P.s3 + mu T3 S.s0 + 3 * mu T2 S.s1 + 3 * mu T1 S.s2 + mu T0 S.s3,
    c * P.s4 + mu T4 S.s0 + 4 * mu T3 S.s1 + 6 * mu T2 S.s2 + 4 * mu T1 S.s3 + mu T0 S.s4⟩

/-- Upper bounds of the moduli of `w_k^(j)`, `j = 0, …, 4`, in units of `2^-40`. -/
def waveJ (nd : Node) (r : IntWave) : B5 :=
  let e := CI.mul (pick nd.U r.p) (pick nd.V r.q)
  let h := 2 * r.q - r.p
  let S := sinJ (r.p * nd.A + h * nd.B) (h * nd.B' - r.p * nd.A') e.re e.im
  let P := polJ nd.z3.re nd.z3.im S
  let a1 := r.α.getD 0 (0, 0)
  let a2 := r.α.getD 1 (0, 0)
  let a3 := r.α.getD 2 (0, 0)
  let b1 := r.β.getD 0 (0, 0)
  let b2 := r.β.getD 1 (0, 0)
  let b3 := r.β.getD 2 (0, 0)
  let u := partJ nd S P r.c.1 a1.1 a2.1 a3.1 b1.1 b2.1 b3.1
  let v := partJ nd S P r.c.2 a1.2 a2.2 a3.2 b1.2 b2.2 b3.2
  ⟨modB 4 u.s0 v.s0, modB 4 u.s1 v.s1, modB 512 u.s2 v.s2, modB 2097152 u.s3 v.s3, modB 8589934592 u.s4 v.s4⟩

def B5.get (b : B5) (j : ℕ) : ℕ :=
  match j with
  | 0 => b.n0
  | 1 => b.n1
  | 2 => b.n2
  | 3 => b.n3
  | _ => b.n4

/-- `Σ W_k·n_(k,j)` -/
def dotJ (j : ℕ) : List ℕ → List B5 → ℕ
  | [], _ => 0
  | _ :: _, [] => 0
  | w :: ws, b :: bs => Nat.add (Nat.mul w (b.get j)) (dotJ j ws bs)

/-- One of the sixteen suprema: order `j`, weights `W` (units `2^-24`), `M` (units `2^-21`), `C` (units `2^-64`). -/
structure Key where
  j : ℕ
  W : List ℕ
  M : ℕ
  C : ℕ

/-- The node `T/2^20` with its distance `e/2^20` to the next ones. -/
noncomputable def nodeOK (tab : List IntWave) (keys : List Key) (nd : ℤ × ℕ) : Bool :=
  let N := mkNode nd.1
  let es := tab.map (waveJ N)
  Nat.ble 3022314549036572936766 (Int.natAbs N.z3.im) &&
    keys.all fun κ => Nat.ble (Nat.add (dotJ κ.j κ.W es) (Nat.mul (Nat.mul nd.2 nd.2) κ.M)) κ.C

end E99Hoop.Sound.Bounds
