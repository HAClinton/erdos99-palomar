module

public import E99Hoop.Slim.S03.KernelW
public import E99Hoop.Cert.XStage
public import E99Hoop.Cert.TestStage

@[expose] public section

/-!
# What the wide kernel function computes: the pieces of its correctness proof

Definitions and named statements only (`def … : Prop`); the proofs stand in files of their own. The integers are `E99Hoop/Cert`'s (`Gint`, `Xint`, `Yint`, `Vint` of
`E99Hoop/Cert/Spec.lean`); only the packs are new.

A **double pack** has `2 kw` slots of `n` digits of `F` bits: the slot `σ < kw` holds the real parts of the wave `σ` over the turns, the slot `kw + σ` its imaginary parts; the waves
are numbered through the groups (`slot0`, `waveAt2`). `wd` is its digit function. A **row** has `n + 3` digits (the turns, and the first three again); 48 rows, one for each
position `y`, make the number that the tests read: the digit `(n + 3) y + j` belongs to the position `y` and the turn `j mod n`.

The chain: `WideTStmt` (the circle table in wide form), `RotWStmt` (the turn of all slots), `MulWStmt` (the product digit by digit through the bits), `CornerWStmt` (`G` of a
corner), `DenseEStmt` (`E99Hoop/Cert`'s table of `E` in wide form), `XWStmt` (`X` of a shape), `YWStmt` (the rows `Y_p`), `TestWStmt` (the six tests).
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.Slim.S03

open E99Hoop.PairCert

noncomputable section

/-- The number of waves. -/
def kwOf (groups : List (List PairCert.Wave)) : ℕ := (groups.map List.length).sum

/-- Where the group `p` begins among the slots. -/
def slot0 (groups : List (List PairCert.Wave)) (p : ℕ) : ℕ := ((groups.take p).map List.length).sum

/-- The group of the wave at the slot `σ`, and its number in the group. -/
def waveAt2 (groups : List (List PairCert.Wave)) (σ : ℕ) : ℕ × ℕ :=
  ((List.range groups.length).flatMap fun p : ℕ => (List.range (groups.getD p []).length).map fun i : ℕ => (p, i)).getD σ (0, 0)

/-- One part of a pair: the second for `im = true`. -/
def part (im : Bool) (z : ℤ × ℤ) : ℤ := if im then z.2 else z.1

/-- The digits of a double pack with slots of `n` digits: the slot `σ < kw` holds `v false` of the wave `σ`, the slot `kw + σ` holds `v true`. -/
def wd (groups : List (List PairCert.Wave)) (n : ℕ) (v : Bool → ℕ → ℕ → ℕ → ℤ) (D : ℕ) : ℤ :=
  v (decide (kwOf groups ≤ D / n)) (waveAt2 groups (D / n % kwOf groups)).1 (waveAt2 groups (D / n % kwOf groups)).2 (D % n)

/-- The circle table as `groupOKW` makes it. -/
def tvOf (P : Par) (groups : List (List PairCert.Wave)) (T : Circ) : List Var :=
  mapL (fun cls : List (List Pr) => varOf (conW P (kwOf groups)) (wideT (conW P (kwOf groups)) cls)) T

/-- The tables of `E` as `groupOKW` makes them from `E99Hoop/Cert`'s. -/
def ewsOf (P : Par) (groups : List (List PairCert.Wave)) (Es : List (List (List (List Pr)))) : List EW :=
  mapL (fun e : List (List (List Pr)) => ewOf (conW P (kwOf groups)) (denseE (conW P (kwOf groups)) P.con e)) Es

/-- **The slots:** the numbering of the waves and its inverse. -/
def SlotStmt : Prop := ∀ groups : List (List PairCert.Wave),
  (∀ p < groups.length, ∀ i < (groups.getD p []).length, slot0 groups p + i < kwOf groups ∧ waveAt2 groups (slot0 groups p + i) = (p, i)) ∧
  (∀ σ < kwOf groups, (waveAt2 groups σ).1 < groups.length ∧ (waveAt2 groups σ).2 < (groups.getD (waveAt2 groups σ).1 []).length ∧
    slot0 groups (waveAt2 groups σ).1 + (waveAt2 groups σ).2 = σ) ∧
  lenL (flatL groups) = kwOf groups

/-- **The circle table, wide:** the number of a class of nodes holds the digits of the table, bias `2^sm`. -/
def WideTStmt : Prop := ∀ (P : Par) (groups : List (List PairCert.Wave)) (T : Circ) (td : Dig), P.Good → groups.length = 5 → CircHolds P groups T td → ∀ r < P.mm,
  IsPack P.F (2 * kwOf groups * P.n) (wideT (conW P (kwOf groups)) (T.getD r [])) (wd groups P.n fun im p i j => part im (td r p i j) + 2 ^ P.sm)

/-- **The turn:** every slot of a double pack turned by `s ≤ n` digits. -/
def RotWStmt : Prop := ∀ (P : Par) (kw x s : ℕ) (f : ℕ → ℤ), P.Good → IsPack P.F (2 * kw * P.n) x f → (∀ D < 2 * kw * P.n, 0 ≤ f D ∧ f D < 2 ^ P.F) → s ≤ P.n →
  IsPack P.F (2 * kw * P.n) (rotW (conW P kw) x s) (fun D => f (D / P.n * P.n + (D % P.n + s) % P.n))

/-- **The product through the bits:** `mulW` with the masks of the bits `m - 1, …, 0` of `y` and `y'` holds `u v + u' v'` digit by digit. -/
def MulWStmt : Prop := ∀ (P : Par) (kw m x x' y y' : ℕ) (u u' v v' : ℕ → ℤ), P.Good → m ≤ P.F →
  IsPack P.F (2 * kw * P.n) x u → IsPack P.F (2 * kw * P.n) x' u' → IsPack P.F (2 * kw * P.n) y v → IsPack P.F (2 * kw * P.n) y' v' →
  (∀ D < 2 * kw * P.n, 0 ≤ u D ∧ u D < 2 ^ P.F ∧ 0 ≤ u' D ∧ u' D < 2 ^ P.F ∧ 0 ≤ v D ∧ v D < 2 ^ m ∧ 0 ≤ v' D ∧ v' D < 2 ^ m ∧ u D * v D + u' D * v' D < 2 ^ P.F) →
  IsPack P.F (2 * kw * P.n) (mulW x x' (mapL (fun b : ℕ => Pr.mk (maskOf (conW P kw) y b) (maskOf (conW P kw) y' b)) (downL m))) (fun D => u D * v D + u' D * v' D)

/-- **`G` of a corner:** in the frame of the corner's table of `E`, the digit `j` holds `Gint` at the turn `j - rot`, bias `3·2^sm`. -/
def CornerWStmt : Prop := ∀ (P : Par) (groups : List (List PairCert.Wave)) (T : Circ) (td : Dig) (c : CornerA), P.Good → groups.length = 5 → (∀ g ∈ groups, g.length ≤ 9) →
  CircHolds P groups T td → CircBd P groups td → c.pos < 12582912 →
  IsPack P.F (2 * kwOf groups * P.n) (cornerW (conW P (kwOf groups)) P.con (tvOf P groups T) c)
    (wd groups P.n fun im p i j => part im (Gint P td (cornerOf P.con c.pos c.Al c.Bl c.Ac c.Bc c.e) p i ((j + P.n - c.pos / P.st) % P.n)) + 3 * 2 ^ P.sm)

/-- **`E99Hoop/Cert`'s table of `E`, wide:** two single packs (`kw` slots of `n` digits), bias `2^(se+1)`. -/
def DenseEStmt : Prop := ∀ (P : Par) (groups : List (List PairCert.Wave)) (e : List (List (List Pr))) (ed : ℕ → ℕ → ℕ → ℤ × ℤ), P.Good → groups.length = 5 →
  ETabHolds P groups e ed → EBd P groups ed →
  IsPack P.F (kwOf groups * P.n) (denseE (conW P (kwOf groups)) P.con e).re
      (fun D => (ed (waveAt2 groups (D / P.n)).1 (waveAt2 groups (D / P.n)).2 (D % P.n)).1 + 2 ^ (P.se + 1)) ∧
    IsPack P.F (kwOf groups * P.n) (denseE (conW P (kwOf groups)) P.con e).im
      (fun D => (ed (waveAt2 groups (D / P.n)).1 (waveAt2 groups (D / P.n)).2 (D % P.n)).2 + 2 ^ (P.se + 1))

/-- **`X` of a shape:** the double pack holds the digits `Xint`, bias `6·2^sx`. The hypotheses are those of `XStage`. -/
def XWStmt : Prop := ∀ (P : Par) (groups : List (List PairCert.Wave)) (T : Circ) (td : Dig) (Es : List (List (List (List Pr)))) (ed : Dig) (a : ℕ) (offs : List Off) (s : Shape),
  P.Good → groups.length = 5 → (∀ g ∈ groups, g.length ≤ 9) → CircHolds P groups T td → CircBd P groups td → Es.length = offs.length →
  (∀ e < Es.length, ETabHolds P groups (Es.getD e []) (ed e) ∧ EBd P groups (ed e)) → ShapeFits P a offs s →
  IsPack P.F (2 * kwOf groups * P.n) (xW (conW P (kwOf groups)) P.con (tvOf P groups T) (ewsOf P groups Es) (cornersA a s))
    (wd groups P.n fun im p i j => part im (Xint P td ed (corners P.con a s) p i j) + 6 * 2 ^ P.sx)

/-- **The rows `Y_p`:** from a double pack that holds small digits `Xv` (bias `6·2^sx`) to the 48 rows of each group: the digit `(n + 3) y + j` is `Yint … p y (j mod n) + kY`. -/
def YWStmt : Prop := ∀ (P : Par) (groups : List (List PairCert.Wave)) (tr : Trig) (ct sn : ℕ → ℤ) (X : ℕ) (Xv : ℕ → ℕ → ℕ → ℤ × ℤ), P.Good → (conW P (kwOf groups)).ok = true →
  groups.length = 5 → (∀ g ∈ groups, ∀ w ∈ g, w.q < 5) → (∀ g ∈ groups, g.length ≤ 9) → TrigHolds P tr ct sn → TrigBd P ct sn →
  IsPack P.F (2 * kwOf groups * P.n) X (wd groups P.n fun im p i j => part im (Xv p i j) + 6 * 2 ^ P.sx) → XBd P groups Xv → ∀ p < 5,
  IsPack P.F (48 * (P.n + 3)) (groupYW (conW P (kwOf groups)) X ((gosOf (conW P (kwOf groups)) tr groups).getD p ⟨[], 0, []⟩)).re
      (fun D => (Yint groups ct sn Xv p (D / (P.n + 3)) (D % (P.n + 3) % P.n)).1 + P.kY) ∧
    IsPack P.F (48 * (P.n + 3)) (groupYW (conW P (kwOf groups)) X ((gosOf (conW P (kwOf groups)) tr groups).getD p ⟨[], 0, []⟩)).im
      (fun D => (Yint groups ct sn Xv p (D / (P.n + 3)) (D % (P.n + 3) % P.n)).2 + P.kY)

/-- **The six tests, rows `y`-major:** `E99Hoop/Cert`'s `testX` with the constants `conB`, on five rows that hold `Yint + kY`. The conclusion is that of `TestStage`. -/
def TestWStmt : Prop := ∀ (P : Par) (groups : List (List PairCert.Wave)) (ct sn : ℕ → ℤ) (xs : List XRow) (Y : List Pr) (Xv : ℕ → ℕ → ℕ → ℤ × ℤ) (t : ℕ),
  P.Good → groups.length = 5 → TrigBd P ct sn → TrigSq P ct sn → t ≤ 2 * P.k0 → XBd P groups Xv → Y.length = 5 →
  (∀ p < 5, IsPack P.F (48 * (P.n + 3)) (Y.getD p ⟨0, 0⟩).re (fun D => (Yint groups ct sn Xv p (D / (P.n + 3)) (D % (P.n + 3) % P.n)).1 + P.kY) ∧
    IsPack P.F (48 * (P.n + 3)) (Y.getD p ⟨0, 0⟩).im (fun D => (Yint groups ct sn Xv p (D / (P.n + 3)) (D % (P.n + 3) % P.n)).2 + P.kY)) →
  (∀ xr ∈ xs, ∃ x : ℕ, XHolds P xr ct sn x) →
  allL (testX (conB P) t (Nat.add (conB P).topA (Nat.mul t (conB P).rA)) (Nat.add (conB P).topA (Nat.mul (Nat.mul 6 t) (conB P).rA))
    (Nat.mul (conB P).tt (sumL (mapL Pr.re Y))) (Nat.mul (conB P).tt (sumL (mapL Pr.im Y))) Y) xs = true →
  ∀ xr ∈ xs, ∀ x : ℕ, XHolds P xr ct sn x → ∀ y < 48, ∀ j < P.n, ∀ σ : ℤ, σ = 1 ∨ σ = -1 →
    Six ((t : ℤ) - P.k0) (Vint groups ct sn Xv σ x y j) (Vint groups ct sn Xv σ x y ((j + 1) % P.n)) (Vint groups ct sn Xv σ x y ((j + 2) % P.n))
      (Vint groups ct sn Xv σ x y ((j + 3) % P.n))

end

end E99Hoop.Slim.S03
