module

public import E99Hoop.Slim.S08.Check

@[expose] public section

/-!
# The generator of the lists of windows

Nothing here needs a proof: the checker tests what comes out. A chain is one list of windows on the cells `x, …, y - 1`, `y, …` of width `d` (cell `k` holds the
slopes `d k / R` to `d (k+1) / R`). The points of a window are given at the knots `x, y, …` and are linear in the slope between them; a cell has the points of its
middle. The ends `lo`, `hi` of a window come from its points, from sites, from its own translates and from the windows before it.
-/

namespace E99Hoop.Slim.S08

open Nat (add sub mul div mod succ)

noncomputable section

/-- A window: gain, limits of `lo` and of `hi`, number of points, points at the first knot (34 bits each, in units `K / 4096`). A limit `b + 8 (s + 128 j)`: the
number `b` of the list of bases (for `lo`: `hi` of the windows before, last first; for `hi`: 0, own `lo`, `lo` of the windows before) plus the height of the lattice
vector `(s - 64, j - 64)`. -/
structure Wd where
  g : ℕ
  lo : List ℕ
  hi : List ℕ
  n : ℕ
  p : ℕ

/-- A chain: `M`, `G`, the width of its cells, the first knot, the windows, and for every further knot its cell and the steps of the points (22 bits each) window by
window. -/
structure Ch where
  M : ℕ
  G : ℕ
  d : ℕ
  x : ℕ
  W : List Wd
  k : List (ℕ × List ℕ)

def nth (l : List ℕ) : ℕ → ℕ := @List.rec ℕ (fun _ => ℕ → ℕ) (fun _ => 0) (fun a _ ih i => @Nat.rec (fun _ => ℕ) a (fun j _ => ih j) i) l

def pts (n : ℕ) : ℕ → List (ℕ × ℕ) :=
  @Nat.rec (fun _ => ℕ → List (ℕ × ℕ)) (fun _ => []) (fun _ ih p => (add 131072 (mod p 262144), add 229376 (mod (div p 262144) 65536)) :: ih (div p 17179869184)) n

def move (l : List (ℕ × ℕ)) : ℕ → List (ℕ × ℕ) :=
  @List.rec (ℕ × ℕ) (fun _ => ℕ → List (ℕ × ℕ)) (fun _ => [])
    (fun p _ ih d => (sub (add p.1 (mod d 2048)) 1024, sub (add p.2 (mod (div d 2048) 2048)) 1024) :: ih (div d 4194304)) l

/-- `(128 (u a + v b)) / n` for the points of two knots -/
def mix (u v n : ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) → List (ℕ × ℕ) :=
  @List.rec (ℕ × ℕ) (fun _ => List (ℕ × ℕ) → List (ℕ × ℕ)) (fun _ => []) (fun a _ ih m => @List.rec (ℕ × ℕ) (fun _ => List (ℕ × ℕ)) []
    (fun b t _ => (div (mul 128 (add (mul u a.1) (mul v b.1))) n, div (mul 128 (add (mul u a.2) (mul v b.2))) n) :: ih t) m) l

/-- the greatest of the values `f p`, `p ∈ P`, and `a` -/
def top (f : ℕ × ℕ → ℕ) (P : List (ℕ × ℕ)) (a : ℕ) : ℕ := @List.rec (ℕ × ℕ) (fun _ => ℕ) a (fun p _ ih => (fun y => add y (sub ih y)) (f p)) P

def bot (f : ℕ × ℕ → ℕ) (P : List (ℕ × ℕ)) : ℕ := @List.rec (ℕ × ℕ) (fun _ => ℕ) 134217728 (fun p _ ih => sub ih (sub ih (f p))) P

/-- base plus height of the vector of the limit `c`, in units `1 / R`, less the frame -/
def lim (r z : ℕ) (b : List ℕ) (c : ℕ) : ℕ :=
  div (sub (add (mul R (nth b (mod c 8))) (add (mul K (add (mul r (mod (div c 8) 128)) (mul R (div c 1024)))) z)) (mul 67108864 (add r R))) R

def low (r : ℕ) (P : List (ℕ × ℕ)) (h : List ℕ) (l : List ℕ) : ℕ :=
  @List.rec ℕ (fun _ => ℕ) (div (sub (add (top (fun p => add (mul r p.1) (mul R p.2)) P 0) 196607) (mul 67108864 (add r R))) R)
    (fun c _ ih => add ih (sub (lim r 196607 h c) ih)) l

def high (r : ℕ) (b : List ℕ) (l : List ℕ) : ℕ :=
  @List.rec ℕ (fun _ => ℕ) 1125899906842624 (fun c _ ih => sub ih (sub ih (lim r 0 b c))) l

/-- The windows of a cell: `r`, `s` its slopes, `f` the points of a window. -/
def wins (r s : ℕ) (f : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)) (W : List Wd) : List (List (ℕ × ℕ)) → List (List (ℕ × ℕ)) → List ℕ → List ℕ → List ℕ → List ℕ → List Win :=
  @List.rec Wd (fun _ => List (List (ℕ × ℕ)) → List (List (ℕ × ℕ)) → List ℕ → List ℕ → List ℕ → List ℕ → List Win) (fun _ _ _ _ _ _ => [])
    (fun w _ ih A B l l' h h' => (fun P => (fun a b => (fun c d => ⟨a, b, c, d, w.g, div (bot Prod.fst P) K, div (top Prod.fst P 0 + 1048575) K, div (bot Prod.snd P) K,
      div (top Prod.snd P 0 + 1048575) K, P⟩ :: ih A.tail B.tail (a :: l) (b :: l') (c :: h) (d :: h'))
      (high r (0 :: a :: l) w.hi) (high s (0 :: b :: l') w.hi)) (low r P h w.lo) (low s P h' w.lo)) (f (A.headD []) (B.headD []))) W

/-- The cells of the chains. -/
def cells (C : List Ch) : List Cell :=
  @List.rec Ch (fun _ => List Cell) [] (fun c _ rest => @List.rec (ℕ × List ℕ) (fun _ => ℕ → List (List (ℕ × ℕ)) → List Cell) (fun _ _ => rest)
    (fun e _ ih x A => (fun B => @Nat.rec (fun _ => List Cell) (ih e.1 B) (fun i t => (fun k => ⟨mul c.d k, mul c.d (succ k), c.M, c.G,
      wins (mul c.d k) (mul c.d (succ k)) (mix (add (mul 2 i) 1) (add (mul 2 (sub k x)) 1) (sub e.1 x)) c.W A B [] [] [] []⟩ :: t) (sub e.1 (succ i))) (sub e.1 x))
      (List.zipWith move A e.2)) c.k c.x (c.W.map fun w => pts w.n w.p)) C

end

end E99Hoop.Slim.S08
