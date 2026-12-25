module


@[expose] public section

/-!
# The checker for lists of windows (Lean push HWALL, helper E)

Lemma 4.7 of the text needs lists of windows with the conditions (T), (W1), (W2); certificate A.4.1 gives them on integer data. Here is the function that checks
one list on one cell of slopes, for `decide +kernel`; `E99Hoop.Wall.CheckerSound` proves what `true` means. The format is that of Lean scoping 4
(`data/erdos-99/hoop/leanplan/h3/checker_head.lean.txt`), the order of the tests is new and made for the proof.

Coordinates: a point `(x, y)` of the frame of `L₀` is stored as `X = 2x`, `Y = y / h` (`h = √3/2`) in units `1 / K`, shifted by `32 K` and `8 K`, packed as
`X * 262144 + Y`. A site `(i, j)` is `(s, j)` with `s = 2 i + j`, shifted by the same numbers. `4 |p - q|² = dX² + 3 dY²`. The slope of the wall is
`r = tan τ / √3`, a cell is `r0 / R ≤ r ≤ r1 / R`, and a height is `h cos τ (r X + Y)`, linear in `r`: the two ends of the cell decide.

No imports, so that the data files compile fast.
-/

set_option maxRecDepth 100000

namespace E99Hoop.WallChk

/-- A window: depths `lo`, `hi` (units `h cos τ / K`), bounds `xf ≤ X ≤ xl` for its points, the sites taken out as rows `(j, first s, last s)`, the points. -/
structure Win where
  lo : Nat
  hi : Nat
  xf : Nat
  xl : Nat
  Z : List (Nat × Nat × Nat)
  P : List Nat

/-- A cell of slopes `[r0 / R, r1 / R]` with a list of windows and its value (units `1 / K`). -/
structure Cell where
  r0 : Nat
  r1 : Nat
  val : Nat
  W : List Win

def px (p : Nat) : Nat := Nat.div p 262144
def py (p : Nat) : Nat := Nat.mod p 262144

/-- the distance of two naturals -/
def ds (a b : Nat) : Nat := Nat.add (Nat.sub a b) (Nat.sub b a)

/-- the points `(x, y)`, `(u, v)` are at distance at least 1; `q = 4 K²` -/
def far (q x y u v : Nat) : Bool := Nat.ble q (Nat.add (Nat.pow (ds x u) 2) (Nat.mul 3 (Nat.pow (ds y v) 2)))

/-- (T) -/
def sepL (q : Nat) : List Nat → Bool
  | [] => true
  | p :: t => (t.all fun u => far q (px p) (py p) (px u) (py u)) && sepL q t

/-- the site `(s, j)` is at least as high as `d0`, `d1` at the two ends of the cell -/
def up (K R r0 r1 d0 d1 s j : Nat) : Bool :=
  Nat.ble d0 (Nat.mul (Nat.add (Nat.mul r0 s) (Nat.mul R j)) K) && Nat.ble d1 (Nat.mul (Nat.add (Nat.mul r1 s) (Nat.mul R j)) K)

/-- the site `(s, j)` is at most as high as `d0`, `d1` at the two ends of the cell -/
def dn (K R r0 r1 d0 d1 s j : Nat) : Bool :=
  Nat.ble (Nat.mul (Nat.add (Nat.mul r0 s) (Nat.mul R j)) K) d0 && Nat.ble (Nat.mul (Nat.add (Nat.mul r1 s) (Nat.mul R j)) K) d1

/-- the site `(s, j)` is taken out -/
def inZ (Z : List (Nat × Nat × Nat)) (s j : Nat) : Bool := Z.any fun z => Nat.beq z.1 j && (Nat.ble z.2.1 s && Nat.ble s z.2.2)

/-- (W1) for one point and one site: far, or taken out, or above the window -/
def site (K q R r0 r1 c0 c1 : Nat) (Z : List (Nat × Nat × Nat)) (x y s j : Nat) : Bool :=
  far q x y (Nat.mul s K) (Nat.mul j K) || (inZ Z s j || up K R r0 r1 c0 c1 s j)

/-- the first of the two sites of row `j` beside a point with `X / K = a` -/
def beside (a j : Nat) : Nat := Nat.sub a (Nat.mod (Nat.add a j) 2)

/-- the two sites of row `j` beside the point -/
def rowPt (K q R r0 r1 c0 c1 : Nat) (Z : List (Nat × Nat × Nat)) (x y j : Nat) : Bool :=
  Nat.ble q (Nat.mul 3 (Nat.pow (ds y (Nat.mul j K)) 2)) ||
    (site K q R r0 r1 c0 c1 Z x y (beside (Nat.div x K) j) j && site K q R r0 r1 c0 c1 Z x y (Nat.add (beside (Nat.div x K) j) 2) j)

/-- all tests for one point: its height at both ends, the bounds for `X`, the sites near it -/
def ptOK (K q R r0 r1 b0 b1 c0 c1 xf xl : Nat) (Z : List (Nat × Nat × Nat)) (x y : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.mul r0 x) (Nat.mul R y)) b0 && (Nat.ble (Nat.add (Nat.mul r1 x) (Nat.mul R y)) b1 && (Nat.ble xf x && (Nat.ble x xl &&
    (Nat.ble K x && (Nat.ble K y && (rowPt K q R r0 r1 c0 c1 Z x y (Nat.sub (Nat.div y K) 1) && (rowPt K q R r0 r1 c0 c1 Z x y (Nat.div y K) &&
      (rowPt K q R r0 r1 c0 c1 Z x y (Nat.add (Nat.div y K) 1) && rowPt K q R r0 r1 c0 c1 Z x y (Nat.add (Nat.div y K) 2)))))))))

/-- number of sites in the rows (an upper bound for the sites taken out) -/
def cnt : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | z :: t => Nat.add (Nat.add (Nat.div (Nat.sub z.2.2 z.2.1) 2) 1) (cnt t)

/-- a depth `d` in units `1 / (R K)`, shifted by the site `(a, b)`, at the end `r` of the cell -/
def lev (K R r d a b : Nat) : Nat := Nat.add (Nat.mul R d) (Nat.mul (Nat.add (Nat.mul a r) (Nat.mul b R)) K)

/-- (T) and (W1) for a window -/
def winOK (K R r0 r1 : Nat) (w : Win) : Bool :=
  Nat.ble w.lo w.hi && (Nat.ble (cnt w.Z) w.P.length && (sepL (Nat.mul 4 (Nat.mul K K)) w.P && w.P.all fun p =>
    ptOK K (Nat.mul 4 (Nat.mul K K)) R r0 r1 (lev K R r0 w.lo 32 8) (lev K R r1 w.lo 32 8) (lev K R r0 w.hi 32 8) (lev K R r1 w.hi 32 8) w.xf w.xl w.Z (px p) (py p)))

/-- (W2) at a site `(s, j)`, shifted by `(64, 32)`: the points of `P` are far from the points of `Q` moved by the site -/
def pairAll (K q : Nat) (P Q : List Nat) (s j : Nat) : Bool :=
  P.all fun p => Q.all fun u =>
    far q (Nat.add (px p) (Nat.mul 64 K)) (Nat.add (py p) (Nat.mul 32 K)) (Nat.add (px u) (Nat.mul s K)) (Nat.add (py u) (Nat.mul j K))

/-- the sites `(s, j)`, `(s, j + 1)`, … until one is high: each is low, or no site (parity), or far for all pairs -/
def scan (K q R r0 r1 n0 n1 m0 m1 : Nat) (P Q : List Nat) (s : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, j => up K R r0 r1 n0 n1 s j ||
      ((Nat.beq (Nat.mod (Nat.add s j) 2) 1 || (dn K R r0 r1 m0 m1 s j || pairAll K q P Q s j)) && scan K q R r0 r1 n0 n1 m0 m1 P Q s f (Nat.add j 1))

/-- a low site of column `s` (tested in `col`) -/
def lowJ (K R r0 r1 m0 m1 s : Nat) : Nat :=
  Nat.min (Nat.div (Nat.sub m0 (Nat.mul (Nat.mul r0 s) K)) (Nat.mul R K)) (Nat.div (Nat.sub m1 (Nat.mul (Nat.mul r1 s) K)) (Nat.mul R K))

/-- all sites of column `s` -/
def col (K q R r0 r1 n0 n1 m0 m1 : Nat) (P Q : List Nat) (s : Nat) : Bool :=
  dn K R r0 r1 m0 m1 s (lowJ K R r0 r1 m0 m1 s) && scan K q R r0 r1 n0 n1 m0 m1 P Q s 12 (Nat.add (lowJ K R r0 r1 m0 m1 s) 1)

/-- `f` holds at all numbers below `n` -/
def below (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && below f n

/-- the columns from here on are right of the box -/
def rightEnd (K : Nat) (v w : Win) : Nat := Nat.add (Nat.div (Nat.sub (Nat.add v.xl (Nat.mul 66 K)) w.xf) K) 1

/-- the columns before this one are left of the box -/
def leftEnd (K : Nat) (v w : Win) : Nat := Nat.div (Nat.sub (Nat.add v.xf (Nat.mul 62 K)) w.xl) K

/-- (W2) for a window with itself: the column `64` above `32`, and the columns to the right -/
def selfOK (K R r0 r1 : Nat) (w : Win) : Bool :=
  Nat.ble (Nat.mul R w.hi) (lev K R r0 w.lo 64 32) && (Nat.ble (Nat.mul R w.hi) (lev K R r1 w.lo 64 32) &&
    (Nat.ble (Nat.add w.xl (Nat.mul 66 K)) (Nat.add (Nat.mul (rightEnd K w w) K) w.xf) &&
      (fun q n0 n1 m0 m1 => scan K q R r0 r1 n0 n1 m0 m1 w.P w.P 64 12 33 &&
          below (fun t => col K q R r0 r1 n0 n1 m0 m1 w.P w.P (Nat.add 65 t)) (Nat.sub (rightEnd K w w) 65))
        (Nat.mul 4 (Nat.mul K K))
        (Nat.sub (lev K R r0 w.hi 64 32) (Nat.mul R w.lo)) (Nat.sub (lev K R r1 w.hi 64 32) (Nat.mul R w.lo))
        (Nat.sub (lev K R r0 w.lo 64 32) (Nat.mul R w.hi)) (Nat.sub (lev K R r1 w.lo 64 32) (Nat.mul R w.hi))))

/-- (W2) for two windows `v`, `w` -/
def twoOK (K R r0 r1 : Nat) (v w : Win) : Bool :=
  Nat.ble (Nat.mul R w.hi) (lev K R r0 v.lo 64 32) && (Nat.ble (Nat.mul R w.hi) (lev K R r1 v.lo 64 32) &&
    (Nat.ble (Nat.add v.xl (Nat.mul 66 K)) (Nat.add (Nat.mul (rightEnd K v w) K) w.xf) &&
      (Nat.ble (Nat.add (Nat.mul (leftEnd K v w) K) w.xl) (Nat.add v.xf (Nat.mul 62 K)) &&
        (fun q n0 n1 m0 m1 =>
            below (fun t => col K q R r0 r1 n0 n1 m0 m1 v.P w.P (Nat.add (leftEnd K v w) t)) (Nat.sub (rightEnd K v w) (leftEnd K v w)))
          (Nat.mul 4 (Nat.mul K K))
          (Nat.sub (lev K R r0 v.hi 64 32) (Nat.mul R w.lo)) (Nat.sub (lev K R r1 v.hi 64 32) (Nat.mul R w.lo))
          (Nat.sub (lev K R r0 v.lo 64 32) (Nat.mul R w.hi)) (Nat.sub (lev K R r1 v.lo 64 32) (Nat.mul R w.hi)))))

/-- all windows, and each with the later ones -/
def winsOK (K R r0 r1 : Nat) : List Win → Bool
  | [] => true
  | w :: t => winOK K R r0 r1 w && (selfOK K R r0 r1 w && ((t.all fun u => twoOK K R r0 r1 w u) && winsOK K R r0 r1 t))

/-- the value of a list: sum of gain times length of the window, units `1 / K` -/
def value : List Win → Nat
  | [] => 0
  | w :: t => Nat.add (Nat.mul (Nat.sub w.P.length (cnt w.Z)) (Nat.sub w.hi w.lo)) (value t)

/-- **The checker** for one cell. -/
def checkCell (K R : Nat) (c : Cell) : Bool :=
  Nat.ble 1 K && (Nat.ble 1 R && (Nat.ble c.val (value c.W) && winsOK K R c.r0 c.r1 c.W))

/-- The checker for a list of cells. -/
def checkAll (K R : Nat) : List Cell → Bool
  | [] => true
  | c :: t => checkCell K R c && checkAll K R t

theorem checkAll_append {K R : Nat} : ∀ {a b : List Cell}, checkAll K R a = true → checkAll K R b = true → checkAll K R (a ++ b) = true
  | [], _, _, hb => hb
  | c :: t, b, ha, hb => by
    have h := Bool.and_eq_true_iff.1 ha
    exact Bool.and_eq_true_iff.2 ⟨h.1, checkAll_append (a := t) h.2 hb⟩

end E99Hoop.WallChk
