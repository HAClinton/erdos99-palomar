module

public import E99Hoop.Slim.S02.LevF
public import E99Hoop.Slim.S03.SpecW
public import E99Hoop.Slim.S04.LevelStmt

@[expose] public section

/-!
# The kernel function for a level: the pieces of its correctness proof

Definitions and named statements only (`def … : Prop`); the proofs stand in files of their own. Packs, digits and the integer model are `E99Hoop/Cert`'s (`IsPack`, `Gint`, `Xint`,
`Vint` of `E99Hoop/Cert/Spec.lean`), the double packs S03's (`wd`, `part`, `kwOf` of `SpecW.lean`), the rows and the panels S04's (`Row`, `testVal`, `Pan`).

The chain: `SideStmt` (a side holds `Xint` of its two half corners), `CtlStmt`, `RecStmt`, `CutStmt` (linear combinations and the cut), `XStmt` (the transform: all positions),
from it `PosStmt` (a test with its own transform) and `TabStmt`, `TripStmt` (tables of the recipes, three of them together); all these joined: `IntStmt` (the integers of every test).
`RealSideStmt` (the integers of a side against the real function), `KapStmt`, `EStmt`; with them `RealStmt` (from the integers of a test to its real value), so `CoreStmt` (what `levOK`
proves); `LinkStmt` (the recipes are those of the rows): together `PanStmt2`: `panOK … = true` gives `Pan.Holds` for all panels of the list.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.Slim.S02.Lev

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 E99Hoop.Sound

noncomputable section

/- ### The two half corners of a side -/

/-- The half corner where a side starts: the directions `p1 + A + 90° ± B`. -/
def cP (P : Par) (s : Sd) : Corner :=
  ⟨(interp P.con ((s.p1 + s.A + 3145728) * 2 ^ P.ff + s.B)).1 ++ (interp P.con ((s.p1 + s.A + 3145728) * 2 ^ P.ff - s.B)).1,
    (interp P.con ((s.p1 + s.A + 3145728) * 2 ^ P.ff + s.B)).2 ++ (interp P.con ((s.p1 + s.A + 3145728) * 2 ^ P.ff - s.B)).2, s.e1, s.p1 / P.st⟩
/-- The half corner where it arrives: minus the directions `p2 + 270° - A ± B`. -/
def cM (P : Par) (s : Sd) : Corner :=
  ⟨(interp P.con ((s.p2 + 9437184 - s.A) * 2 ^ P.ff + s.B)).2 ++ (interp P.con ((s.p2 + 9437184 - s.A) * 2 ^ P.ff - s.B)).2,
    (interp P.con ((s.p2 + 9437184 - s.A) * 2 ^ P.ff + s.B)).1 ++ (interp P.con ((s.p2 + 9437184 - s.A) * 2 ^ P.ff - s.B)).1, s.e2, s.p2 / P.st⟩

/-- The numbers of a side are in their ranges; `ne` tables of `E`. -/
structure SdFits (P : Par) (ne : ℕ) (s : Sd) : Prop where
  p1 : s.p1 < 12582912
  p2 : s.p2 < 12582912
  A : s.A ≤ 6291456
  B : s.B ≤ 3 * 2 ^ (20 + P.ff)
  e1 : s.e1 < ne
  e2 : s.e2 < ne

/-- **A side:** the double pack holds the digits `Xint` of the two half corners, bias `4·2^sx`; and these are small. -/
def SideStmt : Prop := ∀ (P : Par) (groups : List (List PairCert.Wave)) (T : Circ) (td : Dig) (Es : List (List (List (List Pr)))) (ed : Dig) (s : Sd),
  P.Good → groups.length = 5 → (∀ g ∈ groups, g.length ≤ 9) → CircHolds P groups T td → CircBd P groups td →
  (∀ e < Es.length, ETabHolds P groups (Es.getD e []) (ed e) ∧ EBd P groups (ed e)) → SdFits P Es.length s →
  IsPack P.F (2 * kwOf groups * P.n) (sideW (conW P (kwOf groups)) P.con (tvOf P groups T) (ewsOf P groups Es) s)
      (wd groups P.n fun im p i j => part im (Xint P td ed [cP P s, cM P s] p i j) + 4 * 2 ^ P.sx) ∧
    ∀ p < 5, ∀ i < waveNum groups p, ∀ j < P.n, ∀ im : Bool, |part im (Xint P td ed [cP P s, cM P s] p i j)| ≤ 3 * 2 ^ P.sx

/- ### Linear combinations of double packs -/

/-- The digits of a double pack with every slot turned by `s`. -/
def trn (n s : ℕ) (f : ℕ → ℤ) (D : ℕ) : ℤ := f (D / n * n + (D % n + s) % n)

/-- `8 g(t) - g(t+1) - g(t-1)` -/
def ctD (n : ℕ) (g : ℕ → ℤ) (D : ℕ) : ℤ := 8 * g D - trn n 1 g D - trn n (n - 1) g D

/-- The signed weight of a term. -/
def Tm.z (t : Tm) : ℤ := if t.ng then -(t.w : ℤ) else t.w

/-- The digits of a recipe, without its bias. -/
def recD (n : ℕ) (h : ℕ → ℕ → ℤ) (r : List Tm) (D : ℕ) : ℤ := (r.map fun t : Tm => t.z * trn n t.r (h t.i) D).sum

/-- Room for the recipes and the cut in digits of `F` bits. -/
structure PackRoom (P : Par) (l : LP) (Dc : ℕ) : Prop where
  sx : P.sx + 9 ≤ P.F
  kR_lo : 96 * 2 ^ P.sx * l.Wm ≤ l.kR
  kR_hi : 64 * l.kR ≤ 2 ^ P.F
  Dc_le : Dc ≤ l.Wm
  m1_lo : 1 ≤ l.m1
  m1_hi : l.m1 ≤ P.sx
  dvd : 2 ^ l.m1 ∣ bR P l Dc
  bw : l.bw + 3 ≤ P.F

/-- The control value in the turn. -/
def CtlStmt : Prop := ∀ (P : Par) (kw x : ℕ) (l : LP) (Dc : ℕ) (g : ℕ → ℤ), P.Good → PackRoom P l Dc →
  IsPack P.F (2 * kw * P.n) x (fun D => g D + 4 * 2 ^ P.sx) → (∀ D < 2 * kw * P.n, |g D| ≤ 3 * 2 ^ P.sx) →
  IsPack P.F (2 * kw * P.n) (ctlT (conW P kw) (conN (conW P kw) P l Dc) x) (fun D => ctD P.n g D + 56 * 2 ^ P.sx) ∧ ∀ D < 2 * kw * P.n, |ctD P.n g D| ≤ 40 * 2 ^ P.sx

/-- A recipe. -/
def RecStmt : Prop := ∀ (P : Par) (kw : ℕ) (l : LP) (Dc : ℕ) (xs : List ℕ) (h : ℕ → ℕ → ℤ) (r : List Tm), P.Good → PackRoom P l Dc →
  (∀ i < xs.length, IsPack P.F (2 * kw * P.n) (xs.getD i 0) (fun D => h i D + 56 * 2 ^ P.sx) ∧ ∀ D < 2 * kw * P.n, |h i D| ≤ 40 * 2 ^ P.sx) →
  recOK l P.n xs.length Dc r = true →
  IsPack P.F (2 * kw * P.n) (recW (conW P kw) (conN (conW P kw) P l Dc) xs r) (fun D => recD P.n h r D + ((l.kR : ℤ) + 56 * 2 ^ P.sx * Dc)) ∧
    ∀ D < 2 * kw * P.n, |recD P.n h r D| ≤ 40 * 2 ^ P.sx * l.Wm

/-- The cut of a pack with the digits `X + c·b`, `b` the bias of a recipe: `c = 1` for one recipe, `c = 3` for three. -/
def CutStmt : Prop := ∀ (P : Par) (kw : ℕ) (l : LP) (Dc c up x : ℕ) (X : ℕ → ℤ), P.Good → PackRoom P l Dc →
  (c = 1 ∧ up = (conN (conW P kw) P l Dc).up1 ∨ c = 3 ∧ up = (conN (conW P kw) P l Dc).up3) →
  IsPack P.F (2 * kw * P.n) x (fun D => X D + ((c * bR P l Dc : ℕ) : ℤ)) → (∀ D < 2 * kw * P.n, |X D| ≤ ((c * bR P l Dc : ℕ) : ℤ)) →
  nodeC (conN (conW P kw) P l Dc) (cutQ (conN (conW P kw) P l Dc) l up x) = true →
  ∃ z : ℕ → ℤ, IsPack P.F (2 * kw * P.n) (nodeZ (conN (conW P kw) P l Dc) (cutQ (conN (conW P kw) P l Dc) l up x)) (fun D => z D + 2 ^ l.bw) ∧
    ∀ D < 2 * kw * P.n, -2 ^ l.bw ≤ z D ∧ z D < 2 ^ l.bw ∧ 2 * |2 ^ l.m1 * z D - X D| ≤ 2 ^ l.m1

/- ### All positions -/

/-- The number of a signed number. -/
def SI.z (s : SI) : ℤ := if s.ng then -(s.v : ℤ) else s.v

/-- The integer cosines and sines of the positions, for all multiples of the angle. -/
def ctN (tt N k : ℕ) : ℤ := (csL tt N (k % N)).1.z
def snN (tt N k : ℕ) : ℤ := (csL tt N (k % N)).2.z

/-- Room for the transform. -/
structure TransRoom (P : Par) (l : LP) : Prop where
  H_pos : 0 < l.H
  H_even : 2 ∣ l.H
  H_dvd : 2 * l.H ∣ 12582912
  ld : 2 * l.H ≤ 2 ^ l.ld
  tt_pos : 0 < l.tt
  tt_hi : l.tt ≤ 2 ^ 140
  room : 2 ^ (l.bw + 12) * l.tt ^ 2 ≤ 2 ^ P.F
  F_lo : 16 ≤ P.F
  ext : l.ext ≤ P.n

/-- The waves of a group: at most four with an even `q` and at most four with an odd one; the group `p = 0` is not empty. -/
structure GrpOK (groups : List (List PairCert.Wave)) : Prop where
  len : groups.length = 5
  even : ∀ g ∈ groups, (g.filter fun w : PairCert.Wave => decide (w.q % 2 = 0)).length ≤ 4
  odd : ∀ g ∈ groups, (g.filter fun w : PairCert.Wave => decide (w.q % 2 = 1)).length ≤ 4
  first : 1 ≤ (groups.getD 0 []).length

/-- The numbers of the transform for a layout with `kw` waves, `ext` more turns in a row. -/
def cT (P : Par) (l : LP) (kw ext : ℕ) : ConT := conT P.F (Nat.mul P.c P.nc) ext kw l.H l.bw l.tt l.ld
/-- Its data, for the start constant `e0`. -/
def dT (P : Par) (l : LP) (groups : List (List PairCert.Wave)) (ext e0 : ℕ) : TD :=
  tdOf (cT P l (kwOf groups) ext) (Nat.mul P.c P.nc) P.F l.H (cosL l.tt (Nat.mul 2 l.H)) (sinL l.tt (Nat.mul 2 l.H)) e0 groups (Nat.mul (Nat.pow 2 l.bw) (conW P (kwOf groups)).d2)
/-- `Z` holds the digits `z`, `|z| ≤ 2^bw`. -/
def ZHolds (P : Par) (l : LP) (groups : List (List PairCert.Wave)) (Z : ℕ) (z : ℕ → ℕ → ℕ → ℤ × ℤ) : Prop :=
  IsPack P.F (2 * kwOf groups * P.n) Z (wd groups P.n fun im p i j => part im (z p i j) + 2 ^ l.bw) ∧
    ∀ p < 5, ∀ i < waveNum groups p, ∀ j < P.n, ∀ im : Bool, -2 ^ l.bw ≤ part im (z p i j) ∧ part im (z p i j) < 2 ^ l.bw
/-- The value at the position `(x, y)` and the turn `j`. -/
def Vz (l : LP) (groups : List (List PairCert.Wave)) (z : ℕ → ℕ → ℕ → ℤ × ℤ) (x y j : ℕ) : ℤ := Vint groups (ctN l.tt (2 * l.H)) (snN l.tt (2 * l.H)) z 1 x y j

/-- **The transform:** for `x < H` two numbers, the positions `(x, y)` and `(x + H, y)`, `y < 2H`, with the lanes `y·R + r`, `r < R = n + ext`. -/
def XStmt : Prop := ∀ (P : Par) (groups : List (List PairCert.Wave)) (l : LP) (Z a ext e0 : ℕ) (z : ℕ → ℕ → ℕ → ℤ × ℤ), P.Good → GrpOK groups → TransRoom P l → ext ≤ P.n →
  3 * 2 ^ (P.F - 3) ≤ e0 → e0 ≤ 6 * 2 ^ (P.F - 3) → l.tt * a ≤ 2 ^ (P.F - 3) → ZHolds P l groups Z z →
  (∀ x < 2 * l.H, ∀ y < 2 * l.H, ∀ j < P.n, |Vz l groups z x y j| ≤ 2 ^ (P.F - 4)) ∧
  (posL (cT P l (kwOf groups) ext) (dT P l groups ext e0) Z a).length = l.H ∧
  ∀ x < l.H, IsPack P.F (2 * l.H * (P.n + ext)) ((posL (cT P l (kwOf groups) ext) (dT P l groups ext e0) Z a).getD x (0, 0)).1
      (fun D => Vz l groups z x (D / (P.n + ext)) (D % (P.n + ext) % P.n) + l.tt * a + e0 - 2 ^ (P.F - 3)) ∧
    IsPack P.F (2 * l.H * (P.n + ext)) ((posL (cT P l (kwOf groups) ext) (dT P l groups ext e0) Z a).getD x (0, 0)).2
      (fun D => Vz l groups z (x + l.H) (D / (P.n + ext)) (D % (P.n + ext) % P.n) + l.tt * a + e0 - 2 ^ (P.F - 3))

/-- **A test with its own transform.** -/
def PosStmt : Prop := ∀ (P : Par) (groups : List (List PairCert.Wave)) (l : LP) (Z a θ : ℕ) (z : ℕ → ℕ → ℕ → ℤ × ℤ), P.Good → GrpOK groups → TransRoom P l → 4 * (θ + 1) ≤ 2 ^ P.F →
  ZHolds P l groups Z z → posOK (cT P l (kwOf groups) 0) (dT P l groups 0 (Nat.sub (Nat.mul 5 (Nat.pow 2 (Nat.sub P.F 3))) (Nat.succ θ))) Z a = true →
  ∀ x y j : ℕ, x < 2 * l.H → y < 2 * l.H → j < P.n → Vz l groups z x y j + l.tt * a ≤ θ

/-- Room for the tables. -/
structure TabRoom (P : Par) (l : LP) : Prop where
  F_even : 2 ∣ P.F
  F_lo : 16 ≤ P.F
  m2 : l.m2 + P.F / 2 ≤ P.F + 2

/-- `τ` is the table of the recipe with the digits `z` and the constant `a`: two halves in a lane, for `x` and `x + H`, right to one unit downwards; `K = 2^(m2 + F/2 - 5)`. -/
def TabHolds (P : Par) (l : LP) (groups : List (List PairCert.Wave)) (z : ℕ → ℕ → ℕ → ℤ × ℤ) (a τ : ℕ) : Prop :=
  ∃ f g : ℕ → ℕ → ℕ → ℤ, IsPack P.F (l.H * (2 * l.H * (P.n + l.ext))) τ (fun D => f (D / (2 * l.H * (P.n + l.ext))) (D / (P.n + l.ext) % (2 * l.H)) (D % (P.n + l.ext)) +
      2 ^ (P.F / 2) * g (D / (2 * l.H * (P.n + l.ext))) (D / (P.n + l.ext) % (2 * l.H)) (D % (P.n + l.ext))) ∧
    ∀ x < l.H, ∀ y < 2 * l.H, ∀ r < P.n + l.ext, (0 ≤ f x y r ∧ f x y r < 2 ^ (P.F / 2 - 3) ∧ 0 ≤ g x y r ∧ g x y r < 2 ^ (P.F / 2 - 3)) ∧
      Vz l groups z x y (r % P.n) + l.tt * a + 2 ^ (l.m2 + P.F / 2 - 5) < 2 ^ l.m2 * (f x y r + 1) ∧
      Vz l groups z (x + l.H) y (r % P.n) + l.tt * a + 2 ^ (l.m2 + P.F / 2 - 5) < 2 ^ l.m2 * (g x y r + 1)

/-- The numbers of the tables. -/
def cB (P : Par) (l : LP) (θ ac : ℕ) : ConB := conB P.F (Nat.mul P.c P.nc) l.ext l.H l.m2 l.tt θ ac

/-- **The table of a recipe** from its digits. -/
def TabStmt : Prop := ∀ (P : Par) (groups : List (List PairCert.Wave)) (l : LP) (Z a θ ac : ℕ) (z : ℕ → ℕ → ℕ → ℤ × ℤ), P.Good → GrpOK groups → TransRoom P l → TabRoom P l →
  ZHolds P l groups Z z → a ≤ (cT P l (kwOf groups) l.ext).am →
  (fun ts : List (Prod Nat Nat) => allL (blkC (cT P l (kwOf groups) l.ext) (cB P l θ ac)) ts = true →
      TabHolds P l groups z a (catP (cT P l (kwOf groups) l.ext).ld (cB P l θ ac).bl (mapL (blkN (cB P l θ ac)) ts)))
    (posL (cT P l (kwOf groups) l.ext) (dT P l groups l.ext (Nat.add (Nat.mul 5 (Nat.pow 2 (Nat.sub P.F 3))) (Nat.pow 2 (Nat.sub (Nat.add l.m2 (cB P l θ ac).h) 5)))) Z a)

/-- **Three tables make a test**, the third one turned by `s`; the first one also carries the constant `cst`. -/
def TripStmt : Prop := ∀ (P : Par) (groups : List (List PairCert.Wave)) (l : LP) (z₁ z₂ z₃ : ℕ → ℕ → ℕ → ℤ × ℤ) (a₁ a₂ a₃ τ₁ τ₂ τ₃ s θ ac : ℕ), P.Good → TransRoom P l → TabRoom P l →
  TabHolds P l groups z₁ a₁ τ₁ → TabHolds P l groups z₂ a₂ τ₂ → TabHolds P l groups z₃ a₃ τ₃ → s ≤ l.ext →
  Nat.beq (Nat.land (Nat.add (Nat.add (Nat.add τ₁ (cB P l θ ac).cst) τ₂) (shZ (cB P l θ ac) τ₃ s)) (cB P l θ ac).tp2) 0 = true →
  ∀ x y j : ℕ, x < 2 * l.H → y < 2 * l.H → j < P.n → Vz l groups z₁ x y j + Vz l groups z₂ x y j + Vz l groups z₃ x y ((j + s) % P.n) + l.tt * (a₁ + a₂ + a₃ + ac) ≤ θ

/- ### The real functions -/

/-- The rounded cosines and sines over `2πk/N`. -/
def TrigN (tt N : ℕ) (ct sn : ℕ → ℤ) (eT : ℝ) : Prop :=
  ∀ k : ℕ, |(ct k : ℝ) - tt * Real.cos (2 * π * k / N)| ≤ eT ∧ |(sn k : ℝ) - tt * Real.sin (2 * π * k / N)| ≤ eT

/-- All errors of one side, for the scale 1. -/
def ESide (P : Par) (C : StepConst) (D1 eT gs : ℝ) (tt K : ℕ) : ℝ :=
  40 * K / 2 ^ P.sm + 40 * gs / 2 ^ P.sw + 4 * gs * (1 / 2 ^ P.se + 2560 / 2 ^ P.su) + 3 / 4 * K / 2 ^ P.sx + 8 * gs * eT / tt +
    2 * (3 / 128 * (2 * π / P.nn) ^ 4 * C.d4 (1 / 2)) + 2 * D1 * fine P 1

/-- The side `s` at the turn `t`: S04's `Gs`, a side with its share of the excess. -/
def sdG (ws : List WaveCoef) (O : ℝ²) (R : ℝ) (n : ℕ) (s : Sd) (t : ℤ) : ℝ :=
  S04.Gs ws O R (2 * π / n * t + ang s.p1) (2 * π / n * t + ang s.p1 + 2 * ang s.A)

/-- The share of the excess: a side is `sideVal` less `shr`. -/
def shr (R : ℝ) (A : ℕ) : ℝ := R ^ 2 / 2 * Real.sin (2 * ang A) - √3 / 12

/-- **A side, integers against real numbers.** -/
def RealSideStmt : Prop := ∀ (P : Par) (Ws : List (List WaveCoef)) (C : StepConst) (D1 : ℝ) (td ed : Dig) (ct sn : ℕ → ℤ) (tt N : ℕ) (eT gs : ℝ) (a : ℕ) (offs : List Off) (s : Sd),
  P.Good → WavesOK Ws → ChBounds Ws.flatten C D1 → CircOK P Ws td → CircBd P (wavesOf Ws) td → TrigN tt N ct sn eT → 0 < N → 0 ≤ eT → eT ≤ 1 → 1024 ≤ tt → 0 ≤ gs → gs ≤ 1 →
  (∀ i : ℕ, (Ws.flatten.map fun w : WaveCoef => ‖gw w (2 * π * i / P.nn)‖).sum ≤ gs) → (2560 : ℝ) ≤ 2 ^ P.su / 1000 →
  SdFits P offs.length s → (offs.getD s.e1 ⟨0, 0, 0⟩).f = s.p1 % P.st → (offs.getD s.e2 ⟨0, 0, 0⟩).f = s.p2 % P.st → (s.p1 + 2 * s.A) % 12582912 = s.p2 → a ≤ 1048576 →
  |fine P s.B - Real.arccos (circR (π / 6 + ang a) * Real.sin (ang s.A))| ≤ fine P 1 →
  (∀ e < offs.length, ∀ p < 5, ∀ i < waveNum (wavesOf Ws) p, ∀ j < P.n,
      |((ed e p i j).1 : ℝ) - 2 ^ P.se * Real.cos (phase (circR (π / 6 + ang a)) (2 * π * j / P.n + ang (offs.getD e ⟨0, 0, 0⟩).f) p (((wavesOf Ws).getD p []).getD i ⟨0, true⟩))| ≤
        1 + 2 ^ P.se * (2560 / 2 ^ P.su) ∧
      |((ed e p i j).2 : ℝ) - 2 ^ P.se * Real.sin (phase (circR (π / 6 + ang a)) (2 * π * j / P.n + ang (offs.getD e ⟨0, 0, 0⟩).f) p (((wavesOf Ws).getD p []).getD i ⟨0, true⟩))| ≤
        1 + 2 ^ P.se * (2560 / 2 ^ P.su)) →
  ∀ x y j : ℕ, j < P.n →
    |(Vint (wavesOf Ws) ct sn (Xint P td ed [cP P s, cM P s]) 1 x y j : ℝ) / (2 ^ P.sx * (tt : ℝ) ^ 2) -
        (sdG Ws.flatten (S04.gridN N x y) (circR (π / 6 + ang a)) P.n s j + shr (circR (π / 6 + ang a)) s.A)| ≤ ESide P C D1 eT gs tt Ws.flatten.length

/-- The constants of the sides, right to 3 units of `2^-60`. -/
def KapStmt : Prop := ∀ a A : ℕ, a ≤ 1048576 → A ≤ 6291456 →
  |(kapU (csU (1048576 + a)).s A : ℝ) - 2 ^ 60 * (1 - shr (circR (π / 6 + ang a)) A)| ≤ 3

/- ### What the kernel function proves -/

/-- The tables of a layout, for the groups of waves `Ws` (changed as the grid of positions asks). -/
structure TabL (Ws : List (List WaveCoef)) (P : Par) (G : Glob) (circ : Circ) (gs : ℝ) : Prop where
  good : P.Good
  waves : WavesOK Ws
  groups : G.groups = wavesOf Ws
  grp : GrpOK (wavesOf Ws)
  pow : ∃ M : ℕ, PowOK P G M
  tab : ∃ td : Dig, CircHolds P G.groups circ td ∧ CircBd P G.groups td ∧ CircOK P Ws td
  gsum : ∀ i : ℕ, (Ws.flatten.map fun w : WaveCoef => ‖gw w (2 * π * i / P.nn)‖).sum ≤ gs
  gs_mem : 0 ≤ gs ∧ gs ≤ 1
  EE_le : (2560 : ℝ) ≤ 2 ^ P.su / 1000

/-- The control value in the turn: `(8 f(t) - f(t-1) - f(t+1))/6`. -/
def ctR (f : ℤ → ℝ) (t : ℤ) : ℝ := (8 * f t - f (t - 1) - f (t + 1)) / 6

/-- A recipe of real functions. -/
def recR (f : ℕ → ℤ → ℝ) (r : List Tm) (t : ℤ) : ℝ := (r.map fun τ : Tm => (τ.z : ℝ) * f τ.i (t + τ.r)).sum

/-- The value of a test of a level: its three recipes. -/
def nodeR (ws : List WaveCoef) (O : ℝ²) (R : ℝ) (n : ℕ) (L : Lvl) (d : Nd) (t : ℤ) : ℝ :=
  (fun f : ℕ → ℤ → ℝ => recR f (L.rP.getD d.x []) t + recR f (L.rM.getD d.y []) t + recR f (L.rV.getD d.v []) (t + d.s))
    fun i => ctR (sdG ws O R n (L.sd.getD i ⟨0, 0, 0, 0, 0, 0⟩))

/-- The parameters of a level fit the layout, and the errors are paid. -/
structure LevRoom (Ws : List (List WaveCoef)) (P : Par) (C : StepConst) (D1 gs : ℝ) (l : LP) (Dc : ℕ) : Prop where
  pack : PackRoom P l Dc
  trans : TransRoom P l
  tab : TabRoom P l
  θ_le : 4 * (thMax P l Dc + 1) ≤ 2 ^ P.F
  ch : ChBounds Ws.flatten C D1
  ff_hi : P.ff ≤ 42
  tt_lo : 1024 ≤ l.tt
  err : ∃ eT : ℝ, 0 ≤ eT ∧ eT < 1 ∧ TrigN l.tt (2 * l.H) (ctN l.tt (2 * l.H)) (snN l.tt (2 * l.H)) eT ∧
    2 ^ 60 * (5 / 3 * ESide P C D1 eT gs l.tt Ws.flatten.length) + 3 ≤ l.e1
  cut : 2 ^ 60 * ((Ws.flatten.length : ℝ) / 2 ^ (P.sx - l.m1)) ≤ l.er

/- The numbers of a level that `levOK` makes. -/

def saOf (L : Lvl) : ℕ := (csU (Nat.add 1048576 L.a)).s
def offsOf (P : Par) (L : Lvl) : List Off := mapL (offA P.su (saOf L)) L.fs
/-- The sides with their angles `B`. -/
def sdsOf (P : Par) (L : Lvl) : List Sd := mapL (fillB (tabAt (Nat.add 21 P.ff)) (saOf L)) L.sd
def kapsOf (P : Par) (L : Lvl) : List ℕ := mapL (fun d : Sd => kapU (saOf L) d.A) (sdsOf P L)
def levS (P : Par) (l : LP) (L : Lvl) : Bool := levC P l (tabAt (Nat.add 20 P.ff)) (saOf L) (offsOf P L) (sdsOf P L) L
/-- `E99Hoop/Cert`'s tables of `E` for the offsets. -/
def esL (P : Par) (G : Glob) (offs : List Off) : List (List (List (List Pr))) :=
  mapL (fun o : Off => eTable P.con G.groups (mapL (powers P.con G.cs G.sn G.cl G.sl G.one G.zero) (wChunks P.con G.sinT G.cosT o.x1 o.x2))) offs

/-- One part of `X` of the side number `s`, for the wave `(p, i)`. -/
def sdV (P : Par) (td : Dig) (ed : Dig) (L : Lvl) (im : Bool) (p i s j : ℕ) : ℤ :=
  part im (Xint P td ed [cP P ((sdsOf P L).getD s ⟨0, 0, 0, 0, 0, 0⟩), cM P ((sdsOf P L).getD s ⟨0, 0, 0, 0, 0, 0⟩)] p i j)
/-- `8 v(j) - v(j+1) - v(j-1)` on `n` turns. -/
def ct6 (n : ℕ) (v : ℕ → ℤ) (j : ℕ) : ℤ := 8 * v j - v ((j + 1) % n) - v ((j + (n - 1)) % n)
/-- A recipe of integer functions `v i` of the turn. -/
def rcV (n : ℕ) (v : ℕ → ℕ → ℤ) (r : List Tm) (j : ℕ) : ℤ := (r.map fun t : Tm => t.z * ct6 n (v t.i) ((j + t.r) % n)).sum
/-- The three recipes of a test. -/
def tsV (n : ℕ) (v : ℕ → ℕ → ℤ) (L : Lvl) (d : Nd) (j : ℕ) : ℤ :=
  rcV n v (L.rP.getD d.x []) j + rcV n v (L.rM.getD d.y []) j + rcV n v (L.rV.getD d.v []) ((j + d.s) % n)
/-- The constant of a recipe. -/
def kR (P : Par) (l : LP) (L : Lvl) (r : List Tm) : ℕ := kapR l.e1 (kapsOf P L) r

/-- **The integers of a test:** the digits `z` are those of its three recipes, cut (one cut or three), and at all positions and turns `V(z) + tt·A ≤ θ`. -/
def TestInt (P : Par) (l : LP) (L : Lvl) (groups : List (List PairCert.Wave)) (td : Dig) (ed : Dig) (d : Nd) : Prop :=
  d.x < L.rP.length ∧ d.y < L.rM.length ∧ d.v < L.rV.length ∧ d.s ≤ P.n ∧ 1 ≤ kR P l L (L.rP.getD d.x []) ∧ 1 ≤ kR P l L (L.rM.getD d.y []) ∧ 1 ≤ kR P l L (L.rV.getD d.v []) ∧
  ∃ (A : ℕ) (z : ℕ → ℕ → ℕ → ℤ × ℤ),
    6 * 2 ^ (P.sx - l.m1) * l.tt * (kR P l L (L.rP.getD d.x []) + kR P l L (L.rM.getD d.y []) + kR P l L (L.rV.getD d.v []) + (L.Dc * L.m + l.er)) ≤ 2 ^ 60 * A ∧
    (∀ p < 5, ∀ i < waveNum groups p, ∀ j < P.n, ∀ im : Bool, 2 * |2 ^ l.m1 * part im (z p i j) - tsV P.n (sdV P td ed L im p i) L d j| ≤ 3 * 2 ^ l.m1) ∧
    ∀ x y j : ℕ, x < 2 * l.H → y < 2 * l.H → j < P.n → Vz l groups z x y j + l.tt * A ≤ thMax P l L.Dc

/-- **The integers of a level.** -/
def IntStmt : Prop := ∀ (P : Par) (G : Glob) (circ : Circ) (l : LP) (L : Lvl) (td : Dig) (ed : Dig), P.Good → GrpOK G.groups → PackRoom P l L.Dc → TransRoom P l → TabRoom P l →
  4 * (thMax P l L.Dc + 1) ≤ 2 ^ P.F → CircHolds P G.groups circ td → CircBd P G.groups td →
  (∀ e < L.fs.length, ETabHolds P G.groups ((esL P G (offsOf P L)).getD e []) (ed e) ∧ EBd P G.groups (ed e)) → levOK P l G circ L = true →
  levS P l L = true ∧ ∀ e ∈ L.pe, ∀ d ∈ e.nds, TestInt P l L G.groups td ed d

/-- The digits of the tables of `E` are right. -/
def EdOK (P : Par) (groups : List (List PairCert.Wave)) (L : Lvl) (ed : Dig) : Prop :=
  ∀ e < (offsOf P L).length, ∀ p < 5, ∀ i < waveNum groups p, ∀ j < P.n,
    |((ed e p i j).1 : ℝ) - 2 ^ P.se * Real.cos (phase (circR (π / 6 + ang L.a)) (2 * π * j / P.n + ang ((offsOf P L).getD e ⟨0, 0, 0⟩).f) p ((groups.getD p []).getD i ⟨0, true⟩))| ≤
      1 + 2 ^ P.se * (2560 / 2 ^ P.su) ∧
    |((ed e p i j).2 : ℝ) - 2 ^ P.se * Real.sin (phase (circR (π / 6 + ang L.a)) (2 * π * j / P.n + ang ((offsOf P L).getD e ⟨0, 0, 0⟩).f) p ((groups.getD p []).getD i ⟨0, true⟩))| ≤
      1 + 2 ^ P.se * (2560 / 2 ^ P.su)

/-- **The tables of `E`** (`E99Hoop/Cert`'s stage 0 for the offsets of a level). -/
def EStmt : Prop := ∀ (Ws : List (List WaveCoef)) (P : Par) (G : Glob) (circ : Circ) (gs : ℝ) (l : LP) (L : Lvl), TabL Ws P G circ gs → levS P l L = true →
  ∃ ed : Dig, (∀ e < L.fs.length, ETabHolds P G.groups ((esL P G (offsOf P L)).getD e []) (ed e) ∧ EBd P G.groups (ed e)) ∧ EdOK P G.groups L ed

/-- **From the integers of a test to its real value.** -/
def RealStmt : Prop := ∀ (Ws : List (List WaveCoef)) (P : Par) (C : StepConst) (D1 gs : ℝ) (l : LP) (L : Lvl) (td : Dig) (ed : Dig), P.Good → WavesOK Ws →
  CircOK P Ws td → CircBd P (wavesOf Ws) td → (∀ i : ℕ, (Ws.flatten.map fun w : WaveCoef => ‖gw w (2 * π * i / P.nn)‖).sum ≤ gs) → 0 ≤ gs → gs ≤ 1 → (2560 : ℝ) ≤ 2 ^ P.su / 1000 →
  LevRoom Ws P C D1 gs l L.Dc → levS P l L = true → EdOK P (wavesOf Ws) L ed → ∀ d : Nd, TestInt P l L (wavesOf Ws) td ed d →
  ∀ x y : ℕ, x < 2 * l.H → y < 2 * l.H → ∀ t : ℤ, nodeR Ws.flatten (S04.gridN (2 * l.H) x y) (circR (π / 6 + ang L.a)) P.n L d t ≤ -((L.Dc : ℝ) * L.m / 2 ^ 60)

/-- **A level:** all tests are at most `-Dc·m/2^60`, at all positions and turns. -/
def CoreStmt : Prop := ∀ (Ws : List (List WaveCoef)) (P : Par) (G : Glob) (circ : Circ) (C : StepConst) (D1 gs : ℝ) (l : LP) (L : Lvl),
  TabL Ws P G circ gs → LevRoom Ws P C D1 gs l L.Dc → levOK P l G circ L = true →
  ∀ e ∈ L.pe, ∀ d ∈ e.nds, ∀ x y : ℕ, x < 2 * l.H → y < 2 * l.H → ∀ t : ℤ,
    nodeR Ws.flatten (S04.gridN (2 * l.H) x y) (circR (π / 6 + ang L.a)) P.n L d t ≤ -((L.Dc : ℝ) * L.m / 2 ^ 60)

/-- **The links:** if the recipes are those of the rows of the panels, the tests of the level are the tests of the panels. -/
def LinkStmt : Prop := ∀ (ws : List WaveCoef) (N n st : ℕ) (ps : List S04.Pan) (L : Lvl), 0 < n → n * st = 12582912 → lnkOK st ps L = true →
  (∀ e ∈ L.pe, ∀ d ∈ e.nds, ∀ x y : ℕ, x < N → y < N → ∀ t : ℤ, nodeR ws (S04.gridN N x y) (circR (π / 6 + ang L.a)) n L d t ≤ -((L.Dc : ℝ) * L.m / 2 ^ 60)) →
  ∀ p ∈ ps, p.n = n → p.Holds ws N

/-- **Some panels.** -/
def PanStmt2 : Prop := ∀ (Ws : List (List WaveCoef)) (P : Par) (G : Glob) (circ : Circ) (C : StepConst) (D1 gs : ℝ) (l : LP) (ps : List S04.Pan),
  TabL Ws P G circ gs → LevRoom Ws P C D1 gs l 324 → panOK P l G circ ps = true → ∀ p ∈ ps, p.n = P.n → p.Holds Ws.flatten (2 * l.H)

end

end E99Hoop.Slim.S02.Lev
