module

public import Mathlib

@[expose] public section

/-!
# Families near a lattice direction, the checker (Lean push HWALL, helper F)

A function `checkFam` on integer data (certificate A.4.2 of the text in the frame of Lemma 4.7) and what it gives for all lengths `q` of a run. No reals here.

Frame: a point `(x, y)` is `(X, Y) = (2x, y/h)`, `h = √3/2`, times the integer `K`; the site `(i, j)` is `(2i + j, j)`; `4|p|² = X² + 3Y²`. `v = (a, b)`, `N = |v|²`.
`lev2 p = (2a + b)Y - bX` is twice the level (the height over the line along `v` in units of `h/|v|`), `pl4 p = (2a + b)X + 3bY` is `4|v|` times the place along `v`.
The run of length `q` of a window is `E ∪ (A + jP, j < q) ∪ (F + qP)`, `P = kv`; it takes out the sites `ZE ∪ (ZA + jP, j < q) ∪ (ZF + qP)`.
-/

namespace E99Hoop

namespace Fam

/-- A window of a family: points `E`, `A`, `F` (times `K`), sites `ZE`, `ZA`, `ZF`, the levels `lam < mu` (times `K`) and bounds for `pl4`. -/
structure FWin where
  k : ℕ
  E : List (ℤ × ℤ)
  A : List (ℤ × ℤ)
  F : List (ℤ × ℤ)
  ZE : List (ℤ × ℤ)
  ZA : List (ℤ × ℤ)
  ZF : List (ℤ × ℤ)
  lam : ℤ
  mu : ℤ
  lo : ℤ
  hi : ℤ

def nm (a b : ℤ) : ℤ := a * a + a * b + b * b
def lev2 (a b : ℤ) (p : ℤ × ℤ) : ℤ := (2 * a + b) * p.2 - b * p.1
def pl4 (a b : ℤ) (p : ℤ × ℤ) : ℤ := (2 * a + b) * p.1 + 3 * b * p.2

/-- `p + j u` -/
def sh (u : ℤ × ℤ) (j : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + j * u.1, p.2 + j * u.2)

/-- `|d| ≥ 1` -/
def far (K : ℤ) (d : ℤ × ℤ) : Bool := decide (4 * (K * K) ≤ d.1 * d.1 + 3 * (d.2 * d.2))

/-- the place of `d` along `v` is at least 1 -/
def tail (a b K : ℤ) (d : ℤ × ℤ) : Bool := decide (0 ≤ pl4 a b d) && decide (16 * nm a b * (K * K) ≤ pl4 a b d * pl4 a b d)

/-- `|d + ju| ≥ 1` for all `j` -/
def farAll (a b K : ℤ) (u : ℤ × ℤ) : ℕ → ℤ × ℤ → Bool
  | 0, _ => false
  | n + 1, d => tail a b K d || (far K d && farAll a b K u n (d.1 + u.1, d.2 + u.2))

def pw {α : Type} (r : α → α → Bool) : List α → Bool
  | [] => true
  | p :: l => l.all (r p) && pw r l

def all2 (r : ℤ × ℤ → ℤ × ℤ → Bool) (l l' : List (ℤ × ℤ)) : Bool := l.all fun p => l'.all (r p)

/-- the sites that can be nearer than 1 to `p` -/
def cand (K : ℤ) (p : ℤ × ℤ) : List (ℤ × ℤ) :=
  [-1, 0, 1, 2].flatMap fun t => [((p.1 - (p.2 / K + t) * K) / (2 * K), p.2 / K + t), ((p.1 - (p.2 / K + t) * K) / (2 * K) + 1, p.2 / K + t)]

/-- `c = z + mP`, and `z, …, z + mP` are in `Z` -/
def up (Z : List (ℤ × ℤ)) (P : ℤ × ℤ) : ℕ → ℤ × ℤ → ℤ × ℤ → Bool
  | 0, _, _ => false
  | n + 1, c, z => Z.contains z && (c == z || up Z P n c (z.1 + P.1, z.2 + P.2))

/-- `c = z - mP`, `m ≥ 1`, and `z - P, …, z - mP` are in `Z` -/
def dn (Z : List (ℤ × ℤ)) (P : ℤ × ℤ) : ℕ → ℤ × ℤ → ℤ × ℤ → Bool
  | 0, _, _ => false
  | n + 1, c, z => Z.contains (z.1 - P.1, z.2 - P.2) && (c == (z.1 - P.1, z.2 - P.2) || dn Z P n c (z.1 - P.1, z.2 - P.2))

def covE (w : FWin) (P c : ℤ × ℤ) : Bool := w.ZE.contains c || w.ZA.any (up w.ZF P 9 c)
def covF (w : FWin) (P c : ℤ × ℤ) : Bool := w.ZF.contains c || w.ZA.any (dn w.ZE P 9 c)
def covA (w : FWin) (P c : ℤ × ℤ) : Bool := w.ZA.any fun z => c == z || up w.ZF P 9 (c.1 - P.1, c.2 - P.2) z || dn w.ZE P 9 c z

/-- every site of level at most 0 nearer than 1 to `p` satisfies `cov` -/
def nearOK (a b K : ℤ) (cov : ℤ × ℤ → Bool) (p : ℤ × ℤ) : Bool :=
  (cand K p).all fun c => decide (0 < a * c.2 - b * c.1) || far K (p.1 - (2 * c.1 + c.2) * K, p.2 - c.2 * K) || cov c

/-- (A1), (A2), (A3), (A4) for one window -/
def checkWin (a b K : ℤ) (w : FWin) : Bool :=
  let P : ℤ × ℤ := (w.k * a, w.k * b)
  let u : ℤ × ℤ := (w.k * (2 * a + b) * K, w.k * b * K)
  let f := fun p q : ℤ × ℤ => far K (q.1 - p.1, q.2 - p.2)
  let g := fun p q : ℤ × ℤ => farAll a b K u 20 (q.1 - p.1, q.2 - p.2)
  let g' := fun p q : ℤ × ℤ => farAll a b K u 20 (q.1 - p.1 + u.1, q.2 - p.2 + u.2)
  let c := 4 * w.k * nm a b * K
  pw f w.E && pw f w.A && pw f w.F && all2 g w.E w.A && all2 g w.E w.F && all2 g' w.A w.A && all2 g' w.A w.F &&
  w.E.all (fun p => decide (lev2 a b p ≤ 2 * w.lam) && decide (w.lo ≤ pl4 a b p) && decide (pl4 a b p ≤ w.hi) && nearOK a b K (covE w P) p) &&
  w.F.all (fun p => decide (lev2 a b p ≤ 2 * w.lam) && decide (w.lo ≤ pl4 a b p) && decide (pl4 a b p ≤ w.hi) && nearOK a b K (covF w P) p) &&
  w.A.all (fun p => decide (lev2 a b p ≤ 2 * w.lam) && decide (w.lo ≤ pl4 a b p) && decide (pl4 a b p ≤ w.hi + c) && nearOK a b K (covA w P) p)

/-- (A5) for one window and the reach `Xn/Xd`; `L/1000 ≥ |v|` -/
def numWin (a b K L Xn Xd : ℤ) (w : FWin) : Bool :=
  decide (1 ≤ w.k) && decide (w.ZA.length ≤ w.A.length) && decide (0 ≤ w.lam) && decide (w.lam ≤ w.mu) &&
  decide (w.lo * Xn ≤ 3 * w.lam * Xd) && decide (-w.hi * Xn ≤ 3 * w.lam * Xd) &&
  decide (((w.hi - w.lo) * 1000 + 4 * K * (1000 * nm a b + L)) * Xn ≤ 3464 * (w.mu - w.lam) * Xd) &&
  decide (2 * w.mu * (Xd * Xd) ≤ K * (2 * (Xd * Xd) - Xn * Xn))

/-- the whole family with the reach `Xn/Xd` -/
def checkFam (a b K L Xn Xd : ℤ) (W : List FWin) : Bool :=
  decide (0 < K) && decide (0 < nm a b) && decide (0 ≤ L) && decide (1000000 * nm a b ≤ L * L) && decide (0 < Xn) && decide (2 * Xn ≤ Xd) &&
  pw (fun w w' => decide (w.mu ≤ w'.lam)) W && W.all (fun w => numWin a b K L Xn Xd w && checkWin a b K w)

end Fam

end E99Hoop
