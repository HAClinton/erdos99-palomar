module

public import Mathlib

@[expose] public section

/-!
# The checker for lists of windows, second form

Units: lengths `1 / K`. A point `(x, y)` of the frame of `L₀` is stored as `X = 2x·K + 64K`, `Y = (y / h)·K + 64K` (`h = √3/2`), a site `(i, j)` as `s = 2i + j + 64`,
`j + 64`; `4|p - q|² = dX² + 3 dY²`. The slope `tan τ / √3` lies in `[r0 / R, r1 / R]`; heights are `h cos τ·(slope·X + Y)`, linear in the slope: the two ends decide.
The ends `lo`, `hi` of a window are linear in the slope too: given at `r0` and at `r1`.

The points of a window are packed into numbers with digits of 64 bits (`Pk`), so that one comparison (`leq`) tests all points at once.
The sites taken out aren't in the data: `near` counts the sites below `hi` nearer than 1 to a new point.
Windows stand at the sites with `s + G·j ≡ 0` mod `M` only (`M = 2`, `G = 1`: at all sites).
-/

namespace E99Hoop.Slim.S08

open Nat (add sub mul div mod land beq ble succ)

noncomputable section

def K : ℕ := 1048576
def R : ℕ := 196608

/-- Sums over the points: `Σ Bⁱ`, `Σ Bⁱ Xᵢ`, `Σ Bⁱ Yᵢ`, `Σ Bⁱ (Xᵢ² + 3 Yᵢ²)`, `B = 2^64`. -/
structure Pk where
  o : ℕ
  x : ℕ
  y : ℕ
  q : ℕ

def pk (l : List (ℕ × ℕ)) : Pk :=
  @List.rec (ℕ × ℕ) (fun _ => Pk) ⟨0, 0, 0, 0⟩ (fun p _ a => ⟨succ (mul 18446744073709551616 a.o), add p.1 (mul 18446744073709551616 a.x),
    add p.2 (mul 18446744073709551616 a.y), add (add (mul p.1 p.1) (mul 3 (mul p.2 p.2))) (mul 18446744073709551616 a.q)⟩) l

/-- `vᵢ ≤ uᵢ` for all digits, if all are below `2^63`; `o = Σ Bⁱ` -/
def leq (o u v : ℕ) : Bool := beq (land (sub (add u (mul 9223372036854775808 o)) v) (mul 9223372036854775808 o)) (mul 9223372036854775808 o)

/-- All points are at distance at least 1 from `(x, y)`. -/
def far (a : Pk) (x y : ℕ) : Bool :=
  ble x 536870912 && (ble y 536870912 && leq a.o (add a.q (mul (add (mul x x) (mul 3 (mul y y))) a.o))
    (add (mul 4398046511104 a.o) (add (mul (mul 2 x) a.x) (mul (mul 6 y) a.y))))

/-- (T), and all coordinates at most `128 K` -/
def sep (l : List (ℕ × ℕ)) : Bool :=
  @List.rec (ℕ × ℕ) (fun _ => Bool) true (fun p t ih => ble p.1 134217728 && (ble p.2 134217728 && (far (pk t) p.1 p.2 && ih))) l

/-- A window: its ends at the slopes `r0`, `r1`, its gain, a box `xa K ≤ X ≤ xb K`, `ya K ≤ Y ≤ yb K` for its points, the points. -/
structure Win where
  lo0 : ℕ
  lo1 : ℕ
  hi0 : ℕ
  hi1 : ℕ
  g : ℕ
  xa : ℕ
  xb : ℕ
  ya : ℕ
  yb : ℕ
  P : List (ℕ × ℕ)

structure Cell where
  r0 : ℕ
  r1 : ℕ
  M : ℕ
  G : ℕ
  W : List Win

/-- The sites `s, s + M, …` (`n` of them) of a row until one is high (`a0`, `a1`): how many are neither low (`d0`, `d1`) nor pass `f`? `b = R j`. -/
def row (r0 r1 a0 a1 d0 d1 M b : ℕ) (f : ℕ → Bool) (n : ℕ) : ℕ → ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih s => bif ble a0 (add (mul r0 s) b) && ble a1 (add (mul r1 s) b) then 0 else
    add (bif (ble (add (mul r0 s) b) d0 && ble (add (mul r1 s) b) d1) || f s then 0 else 1) (ih (add s M))) n

/-- Row `j`: the sites `s` of the class with `l < s < r`. All sites up to `t` are low or left of `l`. -/
def rowAt (r0 r1 a0 a1 d0 d1 M G l r : ℕ) (f : ℕ → ℕ → Bool) (j : ℕ) : ℕ :=
  (fun b => (fun t => (fun s => row r0 r1 a0 a1 d0 d1 M b (fun s => f s j) (div (sub (add r (sub M 1)) s) M) s)
      (sub (add t M) (mod (add t (mul G j)) M)))
    ((fun u v => bif ble u v then (bif ble l u then u else l) else (bif ble l v then v else l)) (div (sub d0 b) r0) (div (sub d1 b) r1))) (mul R j)

/-- Rows `j, …, j + n - 1`. -/
def rows (r0 r1 a0 a1 d0 d1 M G l r : ℕ) (f : ℕ → ℕ → Bool) (j n : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ) 0 (fun k ih => add (rowAt r0 r1 a0 a1 d0 d1 M G l r f (add j k)) ih) n

/-- (W1): the number of sites below `hi` that are nearer than 1 to a point of the window -/
def near (r0 r1 : ℕ) (w : Win) (a : Pk) : ℕ :=
  rows r0 r1 (add (div (add (mul R w.hi0) 1048575) K) (mul 64 (add r0 R))) (add (div (add (mul R w.hi1) 1048575) K) (mul 64 (add r1 R))) 0 0 2 1
    (sub w.xa 2) (add w.xb 2) (fun s j => far a (mul s K) (mul j K)) (sub w.ya 1) (sub (add w.yb 3) w.ya)

/-- All tests for one window. -/
def winOK (r0 r1 : ℕ) (w : Win) (a : Pk) : Bool :=
  ble w.lo0 w.hi0 && (ble w.lo1 w.hi1 && (ble w.hi0 134217728 && (ble w.hi1 134217728 && (ble 2 w.xa && (ble w.xb 126 && (ble 2 w.ya && (ble w.yb 126 &&
    (sep w.P && (leq a.o a.x (mul (mul w.xa K) a.o) && (leq a.o (mul (mul w.xb K) a.o) a.x && (leq a.o a.y (mul (mul w.ya K) a.o) && (leq a.o (mul (mul w.yb K) a.o) a.y &&
      (leq a.o (mul (add (mul R w.lo0) (mul (mul 64 (add r0 R)) K)) a.o) (add (mul r0 a.x) (mul R a.y)) &&
        (leq a.o (mul (add (mul R w.lo1) (mul (mul 64 (add r1 R)) K)) a.o) (add (mul r1 a.x) (mul R a.y)) &&
          ble (add w.g (near r0 r1 w a)) w.P.length))))))))))))))

/-- (W2) for the windows `v`, `w` (`a` the pack of `w`) in the rows `j, …, j + n - 1`, right of the column `l`; a site `(s, j)` stands for the difference
`(s - 64 M, j - 64 M)`. The number of conflicts. -/
def pair (r0 r1 M G : ℕ) (v w : Win) (a : Pk) (l j n : ℕ) : ℕ :=
  (fun u0 u1 => rows r0 r1 (div (add (sub (add (mul R v.hi0) u0) (mul R w.lo0)) 1048575) K) (div (add (sub (add (mul R v.hi1) u1) (mul R w.lo1)) 1048575) K)
      (div (sub (add (mul R v.lo0) u0) (mul R w.hi0)) K) (div (sub (add (mul R v.lo1) u1) (mul R w.hi1)) K) M G l (sub (add (add (mul 64 M) v.xb) 2) w.xa)
      (fun s j => v.P.all fun p => ble (mul s K) (add p.1 (mul (mul 64 M) K)) && (ble (mul j K) (add p.2 (mul (mul 64 M) K)) &&
        far a (sub (add p.1 (mul (mul 64 M) K)) (mul s K)) (sub (add p.2 (mul (mul 64 M) K)) (mul j K)))) j n)
    (mul (mul (add r0 R) (mul 64 M)) K) (mul (mul (add r1 R) (mul 64 M)) K)

/-- (W2) for a window with itself: the row of the difference 0 to its right, and the rows above. -/
def selfOK (r0 r1 M G : ℕ) (w : Win) (a : Pk) : Bool :=
  beq (add (pair r0 r1 M G w w a (mul 64 M) (mul 64 M) 1)
    (pair r0 r1 M G w w a (sub (add (mul 64 M) w.xa) (add w.xb 2)) (succ (mul 64 M)) (sub (add w.yb 1) w.ya))) 0

/-- (W2) for two windows. -/
def twoOK (r0 r1 M G : ℕ) (v w : Win) (a : Pk) : Bool :=
  beq (pair r0 r1 M G v w a (sub (add (mul 64 M) v.xa) (add w.xb 2)) (sub (add (mul 64 M) v.ya) (succ w.yb))
    (sub (add (add v.yb w.yb) 3) (add v.ya w.ya))) 0

/-- Every window, and each with the later ones. -/
def winsOK (r0 r1 M G : ℕ) (W : List Win) : Bool :=
  @List.rec Win (fun _ => Bool) true (fun w t ih => (fun a => winOK r0 r1 w a && (selfOK r0 r1 M G w a && (t.all (fun v => twoOK r0 r1 M G v w a) && ih))) (pk w.P)) W

/-- **The checker** for a cell. -/
def cellOK (c : Cell) : Bool :=
  ble c.r0 c.r1 && (ble c.r1 R && (ble 2 c.M && (beq (mod c.M 2) 0 && (beq (mod c.G 2) 1 && winsOK c.r0 c.r1 c.M c.G c.W))))

/-- Its value `Σ g (hi - lo)` at the slopes `r0`, `r1`, in units `h cos τ / K` (to be divided by `M / 2`). -/
def val0 (W : List Win) : ℕ := @List.rec Win (fun _ => ℕ) 0 (fun w _ ih => add (mul w.g (sub w.hi0 w.lo0)) ih) W
def val1 (W : List Win) : ℕ := @List.rec Win (fun _ => ℕ) 0 (fun w _ ih => add (mul w.g (sub w.hi1 w.lo1)) ih) W

end

end E99Hoop.Slim.S08
