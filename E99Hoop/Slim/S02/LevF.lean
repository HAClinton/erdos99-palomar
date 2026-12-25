module

public import E99Hoop.Slim.S03.KernelW
public import E99Hoop.Cert.RealsKernel
public import E99Hoop.Slim.S04.LevelDef
public import E99Hoop.Cert.SmallKernel

@[expose] public section

/-!
# The kernel function for a level

A level is a value of `α` with a fixed circumcentre; its shapes `(t; x, y)` have their corners on one circle. `F - ex` of a shape is the sum of three functions of one side
each, so a test (a linear combination of values of `F - ex` at shapes of the level) is a linear combination of sides, each turned by whole turns.

1. `sideW`: one side for all turns, all waves in one number (S03's wide packs): two directions at each end, the products with `E`, the cut to the scale `2^sx`: the digits
   `Xint` of `Cert/Spec.lean` for the two half corners `cP`, `cM`, bias `4·2^sx`.
2. `ctlT`: six times the control value in the turn, `8 X(t) - X(t-1) - X(t+1)`, bias `56·2^sx`.
3. `recW`: a recipe: `Σ ± w·(side i turned by r)`.
4. `nodeZ`: the three recipes of a test together, cut to about 21 bits and checked to be small: a pack of digits `z + 2^bw`.
5. `posOK`: at all `N × N` positions of the centre (`N = 2H`) and all turns `Σ_σ Re(E_σ(O) z_σ) + tt·cθ ≤ θmax`.
6. `kapU`, `acosU`: the constants `1 + √3/12 - (R²/2) sin(arc)` and the angles `B` of the sides, from the certified sines of `Cert/RealsKernel.lean`.

Only `Nat` with the operations the kernel runs on big numbers, and recursors; no soundness here.
-/

set_option autoImplicit false

namespace E99Hoop.Slim.S02.Lev

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03

/- ### 1. A side -/

/-- A side in the frame of the turns: at the turn `t` it goes from the angle `p1 + t` to the angle `p2 + t` of the circle (units of `30°/2^20`, below `360°`), with the tables
`e1`, `e2` of `E`; `A` is half its arc, `B` (fine units) the angle with `cos B = R sin A`. -/
structure Sd where
  p1 : Nat
  e1 : Nat
  p2 : Nat
  e2 : Nat
  A : Nat
  B : Nat

variable (W : ConW) (K : Con)

/-- `G` at the end where a side starts: the directions `l ± B`; bias `3·2^sm`. -/
def halfP (TV : List Var) (rot l B : Nat) : Nat :=
  (fun da db : Dir => Nat.land (Nat.shiftRight (Nat.add (Nat.add da.d db.d) (Nat.mul (Nat.sub W.kg (Nat.mul W.bm (Nat.add da.w db.w))) W.d2)) K.sw) W.mG)
    (dirOf W K TV rot (Nat.add l B)) (dirOf W K TV rot (Nat.sub l B))

/-- `G` at the end where a side arrives: minus the directions `r ± B`; bias `3·2^sm`. -/
def halfM (TV : List Var) (rot r B : Nat) : Nat :=
  (fun dc dd : Dir => Nat.land (Nat.shiftRight (Nat.sub (Nat.mul (Nat.add W.kg (Nat.mul W.bm (Nat.add dc.w dd.w))) W.d2) (Nat.add dc.d dd.d)) K.sw) W.mG)
    (dirOf W K TV rot (Nat.add r B)) (dirOf W K TV rot (Nat.sub r B))

/-- **One side**: slot `σ` the real parts of the wave `σ`, slot `kw + σ` the imaginary parts; digits `Xint + 4·2^sx`. -/
def sideW (TV : List Var) (Es : List EW) (s : Sd) : Nat :=
  Nat.land (Nat.shiftRight (Nat.add (Nat.add
      (rotW W (prodW W (halfP W K TV (Nat.div s.p1 K.st) (Nat.shiftLeft (Nat.add (Nat.add s.p1 s.A) 3145728) K.ff) s.B) (nthL (EW.mk List.nil 0) Es s.e1)) (Nat.div s.p1 K.st))
      (rotW W (prodW W (halfM W K TV (Nat.div s.p2 K.st) (Nat.shiftLeft (Nat.sub (Nat.add s.p2 9437184) s.A) K.ff) s.B) (nthL (EW.mk List.nil 0) Es s.e2)) (Nat.div s.p2 K.st)))
    W.rnd) W.sX) W.mX

/- ### 2. to 4. The packs of the tests -/

/-- Parameters of a level besides those of the layout: `H` half the number of positions in one direction (`2H ≤ 2^ld`), the cut of the recipes `m1`, `2^bw` bounds the digits after
it, `Wm` bounds `Σ |w|` of a recipe, `kR` a bias of the recipes, `tt` the scale of the cosines of the positions; errors in units of `2^-60`: `e1` for each unit of the weights of a
recipe (all errors of a side), `er` for a test (the cuts); `ext` more turns in a row of a table, `m2` the cut of the tables. -/
structure LP where
  H : Nat
  ld : Nat
  m1 : Nat
  bw : Nat
  kR : Nat
  Wm : Nat
  tt : Nat
  e1 : Nat
  er : Nat
  ext : Nat
  m2 : Nat

/-- The bias of a recipe: `kR` and `56·2^sx` for each unit of `Dc`, the sum of its weights. -/
def bR (P : Par) (l : LP) (Dc : Nat) : Nat := Nat.add l.kR (Nat.mul (Nat.mul 56 (Nat.pow 2 P.sx)) Dc)

/-- The numbers of the packs. -/
structure ConN where
  c5 : Nat      -- 2^(sx+5) in every digit
  c0 : Nat      -- kR in every digit
  rn : Nat      -- 2^(m1-1) in every digit
  ms : Nat      -- 2^(F-m1) - 1 in every digit
  up1 : Nat     -- 2^(F-2) + 2^bw - b/2^m1 in every digit, b the bias of one recipe
  up3 : Nat     -- the same for three recipes
  hi : Nat      -- 2^F - 2^(bw+1) in every digit
  tp : Nat      -- 2^(F-2) in every digit

def conN (P : Par) (l : LP) (Dc : Nat) : ConN :=
  { c5 := Nat.mul (Nat.pow 2 (Nat.add P.sx 5)) W.d2
    c0 := Nat.mul l.kR W.d2
    rn := Nat.mul (Nat.pow 2 (Nat.sub l.m1 1)) W.d2
    ms := Nat.mul (Nat.sub (Nat.pow 2 (Nat.sub P.F l.m1)) 1) W.d2
    up1 := Nat.mul (Nat.sub (Nat.add (Nat.pow 2 (Nat.sub P.F 2)) (Nat.pow 2 l.bw)) (Nat.shiftRight (bR P l Dc) l.m1)) W.d2
    up3 := Nat.mul (Nat.sub (Nat.add (Nat.pow 2 (Nat.sub P.F 2)) (Nat.pow 2 l.bw)) (Nat.shiftRight (Nat.mul 3 (bR P l Dc)) l.m1)) W.d2
    hi := Nat.mul (Nat.sub (Nat.pow 2 P.F) (Nat.pow 2 (Nat.add l.bw 1))) W.d2
    tp := Nat.mul (Nat.pow 2 (Nat.sub P.F 2)) W.d2 }

variable (Q : ConN)

/-- `8 x(t) - x(t-1) - x(t+1) + 2^(sx+5)`. -/
def ctlT (x : Nat) : Nat := Nat.sub (Nat.add (Nat.mul 8 x) Q.c5) (Nat.add (rotW W x 1) (rotW W x (Nat.sub W.n 1)))

/-- One term of a recipe: `± w` times the side number `i` at the turn `t + r`. -/
structure Tm where
  i : Nat
  r : Nat
  ng : Bool
  w : Nat

/-- `rotW`, nothing for `r = 0`. -/
def rotZ (x r : Nat) : Nat := @Nat.rec (fun _ => Nat) x (fun _ _ => rotW W x r) r

/-- **A recipe**: `kR + Σ ± w·x_i(t + r)`. -/
def recW (xs : List Nat) (l : List Tm) : Nat :=
  @List.rec Tm (fun _ => Nat → Nat) (fun acc => acc)
    (fun t _ ih acc => ih (@Bool.rec (fun _ => Nat) (Nat.add acc (Nat.mul t.w (rotZ W (nthL 0 xs t.i) t.r))) (Nat.sub acc (Nat.mul t.w (rotZ W (nthL 0 xs t.i) t.r))) t.ng)) l Q.c0

/-- The sum of the terms with the sign `b`. -/
def sumS (b : Bool) (f : Tm → Nat) (l : List Tm) : Nat :=
  @List.rec Tm (fun _ => Nat) 0 (fun t _ ih => @Bool.rec (fun _ => Nat) ih (Nat.add (f t) ih) (@Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) true false t.ng) t.ng b)) l

/-- The recipe is in order: the sides exist (`ns` of them), the turns are at most `n`, the weights add up to `Dc`, their sizes to at most `Wm`. -/
def recOK (l : LP) (n ns Dc : Nat) (r : List Tm) : Bool :=
  andB (allL (fun t : Tm => andB (Nat.ble (Nat.succ t.i) ns) (Nat.ble t.r n)) r)
    (andB (Nat.beq (sumS false Tm.w r) (Nat.add Dc (sumS true Tm.w r))) (Nat.ble (Nat.add (sumS false Tm.w r) (sumS true Tm.w r)) l.Wm))

/-- A pack cut by `2^m1` to the nearest integer, moved so that the digits are `2^(F-2) + (z + 2^bw)`; `up` is `Q.up1` or `Q.up3`. -/
def cutQ (l : LP) (up x : Nat) : Nat := Nat.add (Nat.land (Nat.shiftRight (Nat.add x Q.rn) l.m1) Q.ms) up

/-- The digits are small. -/
def nodeC (q : Nat) : Bool := Nat.beq (Nat.land q Q.hi) Q.tp
/-- The pack of the digits `z + 2^bw`. -/
def nodeZ (q : Nat) : Nat := Nat.sub q Q.tp

/- ### 5. All positions -/

/-- A signed number. -/
structure SI where
  ng : Bool
  v : Nat

/-- `acc + s·x`; nothing is done for `s = 0`. -/
def sadd (acc : Nat) (s : SI) (x : Nat) : Nat :=
  @Nat.rec (fun _ => Nat) acc (fun _ _ => @Bool.rec (fun _ => Nat) (Nat.add acc (Nat.mul s.v x)) (Nat.sub acc (Nat.mul s.v x)) s.ng) s.v

/-- The two scalars of a pair of rows. -/
structure SP where
  c : SI
  s : SI

/-- `acc + Σ (c·r.re + s·r.im)` -/
def dotS (rows : List Pr) (sc : List SP) (acc : Nat) : Nat :=
  @List.rec Pr (fun _ => List SP → Nat → Nat) (fun _ acc => acc)
    (fun r _ ih l acc => @List.rec SP (fun _ => Nat) acc (fun s t _ => ih t (sadd (sadd acc s.c r.re) s.s r.im)) l) rows sc acc

/-- The numbers of the transform: `w` bits a lane, `n` lanes a row of a pack, `R = n + ext` lanes a row of a table (the first `ext` turns once more), `kw` waves. -/
structure ConT where
  ext : Nat
  fn : Nat      -- w n
  fR : Nat      -- w R: bits of a row
  hk : Nat      -- w n kw: bits of half a pack
  lown : Nat    -- 2^(w n) - 1
  lowE : Nat    -- 2^(w ext) - 1
  lowR : Nat    -- 2^(w R) - 1
  cC : Nat      -- 2^(bw+1) in every lane of a row
  y1 : Nat      -- kY in every lane of a double row
  y2 : Nat      -- 2 kY in every lane of a double row
  x2 : Nat      -- 2 kX in every lane of 2H rows
  top : Nat     -- 2^(w-1) in every lane of 2H rows
  one : Nat     -- 1 in every lane of 2H rows
  ld : Nat      -- 2^ld ≥ 2H
  am : Nat      -- 2^(w-3)/tt

/-- `kY = 2^(bw+4) tt` (at most 4 waves of a group have the same parity of `q`), `kX = 2^(w-3)`. -/
def conT (w n ext kw H bw tt ld : Nat) : ConT :=
  (fun R : Nat => (fun fR n2 : Nat => (fun kY : Nat =>
    { ext := ext
      fn := Nat.mul w n
      fR := fR
      hk := Nat.mul (Nat.mul w n) kw
      lown := Nat.sub (Nat.shiftLeft 1 (Nat.mul w n)) 1
      lowE := Nat.sub (Nat.shiftLeft 1 (Nat.mul w ext)) 1
      lowR := Nat.sub (Nat.shiftLeft 1 fR) 1
      cC := Nat.mul (Nat.pow 2 (Nat.add bw 1)) (repS w R)
      y1 := Nat.mul kY (repS w (Nat.mul 2 R))
      y2 := Nat.mul (Nat.mul 2 kY) (repS w (Nat.mul 2 R))
      x2 := Nat.mul (Nat.pow 2 (Nat.sub w 2)) (repS w n2)
      top := Nat.mul (Nat.pow 2 (Nat.sub w 1)) (repS w n2)
      one := repS w n2
      ld := ld
      am := Nat.div (Nat.pow 2 (Nat.sub w 3)) tt }) (Nat.mul (Nat.pow 2 (Nat.add bw 4)) tt)) (Nat.mul w R) (Nat.mul (Nat.mul 2 H) R)) (Nat.add n ext)

variable (C : ConT)

/-- A row of `n` turns made longer by its first `ext` turns. -/
def exT (x : Nat) : Nat := @Nat.rec (fun _ => Nat) x (fun _ _ => Nat.add x (Nat.shiftLeft (Nat.land x C.lowE) C.fn)) C.ext

/-- The rows of the wave that stands at the bit `off`: `[x_re | x_im]` and `[2^(bw+1) - x_im | x_re]`. -/
def rowsZ (Z off : Nat) : Pr :=
  (fun xr xi : Nat => Pr.mk (Nat.add xr (Nat.shiftLeft xi C.fR)) (Nat.add (Nat.sub C.cC xi) (Nat.shiftLeft xr C.fR)))
    (exT C (Nat.land (Nat.shiftRight Z off) C.lown)) (exT C (Nat.land (Nat.shiftRight Z (Nat.add off C.hk)) C.lown))

/-- Neighbours joined: `[a, b, c, …]` to `[a + 2^w b, …]`. -/
def pairsL (w : Nat) (l : List Nat) : List Nat :=
  @List.rec Nat (fun _ => Bool → Nat → List Nat) (fun b a => @Bool.rec (fun _ => List Nat) List.nil [a] b)
    (fun x _ ih b a => @Bool.rec (fun _ => List Nat) (ih true x) (List.cons (Nat.add a (Nat.shiftLeft x w)) (ih false 0)) b) l false 0
/-- `catL w l` for at most `2^k` numbers, by halves. -/
def catP (k w : Nat) (l : List Nat) : Nat :=
  @Nat.rec (fun _ => Nat → List Nat → Nat) (fun _ l => nthL 0 l 0) (fun _ ih w l => ih (Nat.mul 2 w) (pairsL w l)) k w l

/-- The scalars of a group of waves: where the waves with even `q` stand (bits), those with odd `q`, and for each `y₀ < H` the scalars of both. -/
structure GD where
  ev : List Nat
  od : List Nat
  sc : List (Prod (List SP) (List SP))

/-- The rows `Y_p` of one group at the positions `y₀` and `y₀ + H`, both parts, bias `2 kY`; and joined over the positions. -/
def groupZ (Z : Nat) (g : GD) : Pr :=
  (fun rE rO : List Pr => (fun vs : List (Prod Nat Nat) =>
      Pr.mk (catP C.ld C.fR (appL (mapL (fun v : Prod Nat Nat => Nat.land (Nat.add v.1 v.2) C.lowR) vs) (mapL (fun v : Prod Nat Nat => Nat.land (Nat.sub (Nat.add v.1 C.y2) v.2) C.lowR) vs)))
        (catP C.ld C.fR (appL (mapL (fun v : Prod Nat Nat => Nat.shiftRight (Nat.add v.1 v.2) C.fR) vs)
          (mapL (fun v : Prod Nat Nat => Nat.shiftRight (Nat.sub (Nat.add v.1 C.y2) v.2) C.fR) vs))))
      (mapL (fun s : Prod (List SP) (List SP) => Prod.mk (dotS rE s.1 C.y1) (dotS rO s.2 C.y1)) g.sc))
    (mapL (rowsZ C Z) g.ev) (mapL (rowsZ C Z) g.od)

/-- The scalars of one position `x₀ < H`: for the groups with even `p` and those with odd `p`, and the start constants of the two sums. -/
structure XD where
  sE : List SP
  sO : List SP
  kE : Nat
  kO : Nat

/-- All data of the transform. -/
structure TD where
  gE : List GD
  gO : List GD
  xs : List XD

/-- The two sums over the groups at `x₀`. -/
def sumX (yE yO : List Pr) (x : XD) : Prod Nat Nat := Prod.mk (dotS yE x.sE x.kE) (dotS yO x.sO x.kO)

/-- `a` in every lane added to the first number. -/
def addH (a : Nat) (l : List Pr) : List Pr := @List.rec Pr (fun _ => List Pr) List.nil (fun x t _ => List.cons (Pr.mk (Nat.add x.re (Nat.mul a C.one)) x.im) t) l

/-- **The transform**: for every `x₀ < H` the two numbers (positions `x₀` and `x₀ + H`) with the lanes `(y, t)`: `e0 - 2^(w-3) + Σ_σ Re(E_σ(O) z_σ(t)) + tt·a`. -/
def posL (D : TD) (Z a : Nat) : List (Prod Nat Nat) :=
  (fun yE yO : List Pr => mapL (fun x : XD => (fun v : Prod Nat Nat => Prod.mk (Nat.add v.1 v.2) (Nat.sub (Nat.add v.1 C.x2) v.2)) (sumX yE yO x)) D.xs)
    (addH C a (mapL (groupZ C Z) D.gE)) (mapL (groupZ C Z) D.gO)

/-- **All positions, all turns**: `Σ_σ Re(E_σ(O) z_σ(t)) + tt·a ≤ θ`, with the data for `e0 = 5·2^(w-3) - (θ + 1)`: no lane has its top bit. -/
def posOK (D : TD) (Z a : Nat) : Bool :=
  andB (Nat.ble a C.am) (allL (fun t : Prod Nat Nat => andB (Nat.beq (Nat.land t.1 C.top) 0) (Nat.beq (Nat.land t.2 C.top) 0)) (posL C D Z a))

/- The data of the transform. -/

/-- `s·x` for a sign. -/
def flipS (b : Bool) (s : SI) : SI := SI.mk (@Bool.rec (fun _ => Bool) s.ng (@Bool.rec (fun _ => Bool) true false s.ng) b) s.v

/-- The waves of a group with `q` even (`od = false`) or odd: slot, and the wave. -/
def splitQ (od : Bool) (g : List PairCert.Wave) (st : Nat) : List (Prod Nat PairCert.Wave) :=
  @List.rec PairCert.Wave (fun _ => Nat → List (Prod Nat PairCert.Wave)) (fun _ => List.nil)
    (fun w _ ih k => @Bool.rec (fun _ => List (Prod Nat PairCert.Wave)) (ih (Nat.succ k)) (List.cons (Prod.mk k w) (ih (Nat.succ k)))
      (@Bool.rec (fun _ => Bool) (Nat.beq (Nat.mod w.q 2) 0) (Nat.beq (Nat.mod w.q 2) 1) od)) g st

/-- The scalars `cos(2π q y/N)`, `± sin(2π q y/N)` (times `tt`) of the waves of a list; `c`, `s` the rows of cosines and sines over `2πk/N`, `k < N`. -/
def scY (c s : List SI) (N y : Nat) (l : List (Prod Nat PairCert.Wave)) : List SP :=
  mapL (fun w : Prod Nat PairCert.Wave => (fun k : Nat => SP.mk (nthL (SI.mk false 0) c k) (flipS (@Bool.rec (fun _ => Bool) true false w.2.up) (nthL (SI.mk false 0) s k)))
    (Nat.mod (Nat.mul w.2.q y) N)) l

def gdOf (fR H : Nat) (c s : List SI) (g : List PairCert.Wave) (st : Nat) : GD :=
  (fun ev od : List (Prod Nat PairCert.Wave) =>
      GD.mk (mapL (fun w : Prod Nat PairCert.Wave => Nat.mul fR w.1) ev) (mapL (fun w : Prod Nat PairCert.Wave => Nat.mul fR w.1) od)
        (mapL (fun y : Nat => Prod.mk (scY c s (Nat.mul 2 H) y ev) (scY c s (Nat.mul 2 H) y od)) (iota 0 H)))
    (splitQ false g st) (splitQ true g st)

/-- The groups that are not empty, with `p` even (`od = false`) or odd: `p`, the first slot, the waves. -/
def splitP (od : Bool) (gs : List (List PairCert.Wave)) : List (Prod Nat (Prod Nat (List PairCert.Wave))) :=
  @List.rec (List PairCert.Wave) (fun _ => Nat → Nat → List (Prod Nat (Prod Nat (List PairCert.Wave)))) (fun _ _ => List.nil)
    (fun g _ ih p st => @Bool.rec (fun _ => List (Prod Nat (Prod Nat (List PairCert.Wave)))) (ih (Nat.succ p) (Nat.add st (lenL g)))
      (List.cons (Prod.mk p (Prod.mk st g)) (ih (Nat.succ p) (Nat.add st (lenL g))))
      (andB (@Bool.rec (fun _ => Bool) (Nat.beq (Nat.mod p 2) 0) (Nat.beq (Nat.mod p 2) 1) od) (Nat.ble 1 (lenL g)))) gs 0 0

/-- The scalars of the groups at the position `x`: `cos(2π p x/N)` for the real rows, `-sin(2π p x/N)` for the imaginary ones. -/
def scX (c s : List SI) (N x : Nat) (l : List (Prod Nat (Prod Nat (List PairCert.Wave)))) : List SP :=
  mapL (fun g : Prod Nat (Prod Nat (List PairCert.Wave)) => (fun k : Nat => SP.mk (nthL (SI.mk false 0) c k) (flipS true (nthL (SI.mk false 0) s k))) (Nat.mod (Nat.mul g.1 x) N)) l

/-- The data without the start constants (`k` in their place), then with them: `kE + kO` in a lane is `e0 - 2^(w-3)`, and what the bias of the digits (`2^bw` everywhere: the pack `Z0`)
brings is taken off. -/
def tdOf (n w H : Nat) (c s : List SI) (e0 : Nat) (gs : List (List PairCert.Wave)) (Z0 : Nat) : TD :=
  (fun (pE pO : List (Prod Nat (Prod Nat (List PairCert.Wave)))) (N : Nat) =>
    (fun gE gO : List GD => (fun yE yO : List Pr =>
      TD.mk gE gO (mapL (fun x : Nat => (fun sE sO : List SP =>
          XD.mk sE sO (Nat.sub (Nat.mul e0 C.one) (dotS yE sE (Nat.mul (Nat.pow 2 (Nat.sub w 2)) C.one)))
            (Nat.sub (Nat.mul (Nat.mul 3 (Nat.pow 2 (Nat.sub w 3))) C.one) (dotS yO sO (Nat.mul (Nat.pow 2 (Nat.sub w 2)) C.one))))
        (scX c s N x pE) (scX c s N x pO)) (iota 0 H)))
      (mapL (groupZ C Z0) gE) (mapL (groupZ C Z0) gO))
     (mapL (fun g : Prod Nat (Prod Nat (List PairCert.Wave)) => gdOf (Nat.mul w n) H c s g.2.2 g.2.1) pE)
     (mapL (fun g : Prod Nat (Prod Nat (List PairCert.Wave)) => gdOf (Nat.mul w n) H c s g.2.2 g.2.1) pO))
    (splitP false gs) (splitP true gs) (Nat.mul 2 H)

/-- `tt·v/2^160` to the nearest integer. -/
def rdT (tt v : Nat) : Nat := Nat.shiftRight (Nat.add (Nat.mul tt v) (Nat.pow 2 159)) 160
/-- Cosine and sine of `2πk/N`, times `tt`, for `N` a multiple of 4 (from the certified ones up to 90 degrees). -/
def csL (tt N k : Nat) : Prod SI SI :=
  (fun w : Cs => (fun c s : Nat => @Nat.rec (fun _ => Prod SI SI) (Prod.mk (SI.mk false c) (SI.mk false s))
      (fun q _ => @Nat.rec (fun _ => Prod SI SI) (Prod.mk (SI.mk true s) (SI.mk false c))
        (fun q _ => @Nat.rec (fun _ => Prod SI SI) (Prod.mk (SI.mk true c) (SI.mk true s)) (fun _ _ => Prod.mk (SI.mk false s) (SI.mk true c)) q) q) (Nat.div k (Nat.div N 4)))
    (rdT tt w.c) (rdT tt w.s)) (csU (Nat.mul (Nat.mod k (Nat.div N 4)) (Nat.div 12582912 N)))
def cosL (tt N : Nat) : List SI := mapL (fun k : Nat => (csL tt N k).1) (iota 0 N)
def sinL (tt N : Nat) : List SI := mapL (fun k : Nat => (csL tt N k).2) (iota 0 N)

/- ### 6. The real numbers of the sides -/

/-- The largest `B` (units of the table) with `cos B ≥ c`, by bisection from the top bit. -/
def acosGo (c : Nat) (tab : List Cs) : Prod Cs Nat :=
  @List.rec Cs (fun _ => Prod Cs Nat) (Prod.mk (Cs.mk (Nat.pow 2 160) 0) 0)
    (fun t _ ih => (fun (w u : Cs) (B : Nat) => @Bool.rec (fun _ => Prod Cs Nat) (Prod.mk w (Nat.mul 2 B)) (Prod.mk u (Nat.succ (Nat.mul 2 B))) (Nat.ble c u.c)) ih.1 (rotC t ih.1) ih.2) tab

/-- The angle `B` of a side with half arc `A`: `cos B = sin A/(2 sin α)`, to the nearest unit; `tab` the table for half units. -/
def fillB (tab : List Cs) (sa : Nat) (s : Sd) : Sd :=
  Sd.mk s.p1 s.e1 s.p2 s.e2 s.A (Nat.div (Nat.succ (acosGo (Nat.div (Nat.mul (sinU s.A) (Nat.pow 2 160)) (Nat.mul 2 sa)) tab).2) 2)

/-- `2^60·(1 + √3/12 - sin(2A)/(8 sin² α))`, right to 3 units. -/
def kapU (sa A : Nat) : Nat :=
  (fun f : Nat → Nat => @Bool.rec (fun _ => Nat) (Nat.add 1319331389866664842 (f (Nat.sub (Nat.mul 2 A) 6291456))) (Nat.sub 1319331389866664842 (f (Nat.mul 2 A)))
      (Nat.ble (Nat.mul 2 A) 6291456))
    (fun x : Nat => Nat.div (Nat.mul (sinU x) (Nat.pow 2 217)) (Nat.mul sa sa))

/-- An offset: `x₁`, `x₂` for the circle of the level. The long numeral is `2^160 π√3`. -/
def offA (su sa f : Nat) : Off :=
  (fun w : Cs => (fun g : Nat → Nat => Off.mk f (g w.c) (g w.s))
    (fun v : Nat => (fun d : Nat => Nat.div (Nat.add (Nat.mul (Nat.mul (Nat.pow 2 (Nat.add su 1)) 7952612221854180428156873215033002147388781540663) v) (Nat.div d 2)) d)
      (Nat.mul (Nat.mul 12 sa) (Nat.pow 2 160)))) (csU f)

/-- The data of a side are in order. -/
def sdOK (tab : List Cs) (J st sa : Nat) (offs : List Off) (s : Sd) : Bool :=
  andB (andB (Nat.ble (Nat.succ s.p1) 12582912) (andB (Nat.ble (Nat.succ s.p2) 12582912) (andB (Nat.ble s.A 6291456) (Nat.beq (Nat.mod (Nat.add s.p1 (Nat.mul 2 s.A)) 12582912) s.p2))))
    (andB (andB (Nat.ble (Nat.succ s.e1) (lenL offs)) (Nat.ble (Nat.succ s.e2) (lenL offs)))
      (andB (andB (Nat.beq (Nat.mod s.p1 st) (Off.f (nthL (Off.mk 1 0 0) offs s.e1))) (Nat.beq (Nat.mod s.p2 st) (Off.f (nthL (Off.mk 1 0 0) offs s.e2))))
        (arcOK tab J sa (sinU s.A) s.B)))

/- ### 7. The tables of the recipes: three of them make a test -/

/-- The numbers of the tables: lanes of `w` bits in two halves of `h = w/2` bits (positions `x₀` and `x₀ + H`), `2H` rows for `y` in a block, a block for each `x₀ < H`. -/
structure ConB where
  h : Nat
  m2 : Nat
  bl : Nat      -- bits of a block
  sw : Nat      -- w: bits of a turn
  hi : Nat      -- 2^w - 2^(m2+h-3) in every lane of a block
  lo : Nat      -- 2^(h-3) - 1 in every lane of a block
  tp2 : Nat     -- 2^(h-1) in both halves of every lane `t < n` of all blocks
  cst : Nat     -- 2^(h-1) + 2 - (θ + 3K - tt·ac)/2^m2 in both halves of every lane, K = 2^(m2+h-5)

def conB (w n ext H m2 tt θ ac : Nat) : ConB :=
  (fun (h R M : Nat) =>
    { h := h
      m2 := m2
      bl := Nat.mul (Nat.mul w R) (Nat.mul 2 H)
      sw := w
      hi := Nat.mul (Nat.sub (Nat.pow 2 w) (Nat.pow 2 (Nat.sub (Nat.add m2 h) 3))) (repS w (Nat.mul (Nat.mul 2 H) R))
      lo := Nat.mul (Nat.sub (Nat.pow 2 (Nat.sub h 3)) 1) (repS w (Nat.mul (Nat.mul 2 H) R))
      tp2 := (fun r1 : Nat => Nat.land (Nat.sub (Nat.shiftLeft r1 (Nat.mul w n)) r1) (Nat.mul (Nat.mul (Nat.pow 2 (Nat.sub h 1)) (Nat.succ (Nat.pow 2 h))) (repS w (Nat.mul M R)))) (repS (Nat.mul w R) M)
      cst := Nat.mul (Nat.mul (Nat.sub (Nat.add (Nat.pow 2 (Nat.sub h 1)) 2) (Nat.div (Nat.sub (Nat.add θ (Nat.mul 3 (Nat.pow 2 (Nat.sub (Nat.add m2 h) 5)))) (Nat.mul tt ac)) (Nat.pow 2 m2)))
        (Nat.succ (Nat.pow 2 h))) (repS w (Nat.mul M R)) })
    (Nat.div w 2) (Nat.add n ext) (Nat.mul (Nat.mul 2 H) H)

/-- The table of a recipe, and whether all is in order. -/
structure TabR where
  ok : Bool
  T : Nat

variable (B : ConB)

/-- The lanes of a block are `2^(w-1)` and a number below `2^(m2+h-3)`. -/
def blkC (t : Prod Nat Nat) : Bool := andB (Nat.beq (Nat.land t.1 B.hi) C.top) (Nat.beq (Nat.land t.2 B.hi) C.top)
/-- The two halves, cut by `2^m2` (downwards). -/
def blkN (t : Prod Nat Nat) : Nat := Nat.add (Nat.land (Nat.shiftRight t.1 B.m2) B.lo) (Nat.shiftLeft (Nat.land (Nat.shiftRight t.2 B.m2) B.lo) B.h)

/-- **The table of a recipe** with the pack `x` and the constant `a`; the data `D` for `e0 = 5·2^(w-3) + K`. -/
def recT (l : LP) (D : TD) (x a : Nat) : TabR :=
  (fun q : Nat => (fun ts : List (Prod Nat Nat) => TabR.mk (andB (nodeC Q q) (andB (Nat.ble a C.am) (allL (blkC C B) ts))) (catP C.ld B.bl (mapL (blkN B) ts))) (posL C D (nodeZ Q q) a))
    (cutQ Q l Q.up1 x)

/-- The first tables also carry the constant of the test. -/
def addC (r : TabR) : TabR := TabR.mk r.ok (Nat.add r.T B.cst)

/-- A table turned by `s` turns (right for `t < R - s`). -/
def shZ (x s : Nat) : Nat := @Nat.rec (fun _ => Nat) x (fun _ _ => Nat.shiftRight x (Nat.mul B.sw s)) s

/-- Three tables: no half of a lane `t < n` of the sum has its top bit. -/
def tripOK (x y v : TabR) (s : Nat) : Bool :=
  andB (andB (Nat.ble s C.ext) (andB x.ok (andB y.ok v.ok))) (Nat.beq (Nat.land (Nat.add (Nat.add x.T y.T) (shZ B v.T s)) B.tp2) 0)

/- ### 8. The rows of the tests -/

/-- A row: the denominator and the terms (node, sign, numerator). -/
structure RowN where
  D : Nat
  l : List (Prod Nat (Prod Bool Nat))

def rawN (i : Nat) : RowN := RowN.mk 1 [Prod.mk i (Prod.mk false 1)]
/-- `(-1, 8, -1)/6` at the nodes `i-1, i, i+1`. -/
def ctlN (i : Nat) : RowN := RowN.mk 6 [Prod.mk (Nat.sub i 1) (Prod.mk true 1), Prod.mk i (Prod.mk false 8), Prod.mk (Nat.succ i) (Prod.mk true 1)]
def clampN : RowN := RowN.mk 18 [Prod.mk 0 (Prod.mk false 7), Prod.mk 1 (Prod.mk false 18), Prod.mk 2 (Prod.mk true 9), Prod.mk 3 (Prod.mk false 2)]
def rowsT2N : List RowN := [rawN 0, RowN.mk 9 [Prod.mk 0 (Prod.mk true 2), Prod.mk 1 (Prod.mk false 18), Prod.mk 2 (Prod.mk true 9), Prod.mk 3 (Prod.mk false 2)],
  RowN.mk 9 [Prod.mk 0 (Prod.mk true 1), Prod.mk 1 (Prod.mk false 6), Prod.mk 2 (Prod.mk false 6), Prod.mk 3 (Prod.mk true 2)], rawN 2]
def rowsT3N : List RowN := [rawN 0, RowN.mk 6 [Prod.mk 0 (Prod.mk true 5), Prod.mk 1 (Prod.mk false 18), Prod.mk 2 (Prod.mk true 9), Prod.mk 3 (Prod.mk false 2)],
  RowN.mk 6 [Prod.mk 0 (Prod.mk false 2), Prod.mk 1 (Prod.mk true 9), Prod.mk 2 (Prod.mk false 18), Prod.mk 3 (Prod.mk true 5)], rawN 3]
/-- `x` for `n = 0`, `y` for `n = 1`, else `z`. -/
def cas3 {β : Type} (n : Nat) (x y z : β) : β := @Nat.rec (fun _ => β) x (fun m _ => @Nat.rec (fun _ => β) y (fun _ _ => z) m) n
/-- The special rows at the lower end, and the first node of the rows `ctlN` (S04's `rowsR`). -/
def spN (j₀ : Nat) : List RowN := cas3 j₀ [rawN 0, clampN] [clampN] List.nil
def firN (j₀ : Nat) : Nat := cas3 j₀ 1 1 (Nat.sub j₀ 1)

/-- The rows of a panel in one direction: the special ones, the first node and the number of the rows `ctlN`, the first node, the number of nodes. -/
structure Dn where
  sp : List RowN
  ja : Nat
  ma : Nat
  j0 : Nat
  nj : Nat
/-- For the kinds 0, 1, 2 of `Pan`; `T` the rows of the kind 1. -/
def dnOf (kind j₀ j₁ : Nat) (T : List RowN) : Dn :=
  cas3 kind (Dn.mk (spN j₀) (firN j₀) (Nat.sub (Nat.add j₁ 3) (firN j₀)) (Nat.sub (firN j₀) 1) (Nat.sub (Nat.add j₁ 4) (Nat.sub (firN j₀) 1))) (Dn.mk T 0 0 0 4) (Dn.mk [rawN j₀] 0 0 j₀ 1)
/-- A row with its number; `ct` is `i` for the row `ctlN i`, else 0. -/
structure RowE where
  i : Nat
  ct : Nat
  r : RowN
/-- The special rows with their numbers, from `k` on. -/
def spE (l : List RowN) (k : Nat) : List RowE := @List.rec RowN (fun _ => Nat → List RowE) (fun _ => List.nil) (fun r _ ih k => List.cons (RowE.mk k 0 r) (ih (Nat.succ k))) l k
/-- All rows of a panel in one direction. -/
def Dn.rows (d : Dn) : List RowE := appL (spE d.sp 0) (mapL (fun i : Nat => RowE.mk (Nat.add (lenL d.sp) i) (Nat.add d.ja i) (ctlN (Nat.add d.ja i))) (iota 0 d.ma))
/-- All pairs of rows, the second one running first. -/
def pairsE (X Y : List RowE) : List (Prod RowE RowE) := flatL (mapL (fun ρ : RowE => mapL (fun σ : RowE => Prod.mk ρ σ) Y) X)

/- ### 9. From a panel to its sides, recipes and tests -/

/-- The recipe of a row: node `i` is the side `f i`, the weights brought to the sum `Dc`. -/
def rec1 (Dc : Nat) (f : Nat → Nat) (r : RowN) : List Tm :=
  mapL (fun t : Prod Nat (Prod Bool Nat) => Tm.mk (f t.1) 0 t.2.1 (Nat.mul (Nat.div Dc r.D) t.2.2)) r.l
/-- The recipe of a pair of rows for the third side: the nodes `j`, `k` give the side `f j k` turned by `g k`. -/
def rec2 (Dc : Nat) (f : Nat → Nat → Nat) (g : Nat → Nat) (r s : RowN) : List Tm :=
  flatL (mapL (fun t : Prod Nat (Prod Bool Nat) => mapL (fun u : Prod Nat (Prod Bool Nat) =>
      Tm.mk (f t.1 u.1) (g u.1) (@Bool.rec (fun _ => Bool) u.2.1 (@Bool.rec (fun _ => Bool) true false u.2.1) t.2.1) (Nat.mul (Nat.div Dc (Nat.mul r.D s.D)) (Nat.mul t.2.2 u.2.2))) s.l) r.l)

/-- The half arcs and places of the sides at the nodes: `al = 30° + a`, `g` the step of `b₁` and `b₂`. -/
def arcP (al g k : Nat) : Nat := Nat.add al (Nat.mul k g)
def arcV (al g m : Nat) : Nat := Nat.sub 6291456 (Nat.add (Nat.mul 2 al) (Nat.mul m g))
def posP (al g k : Nat) : Nat := Nat.mul 2 (arcP al g k)
def posM (al g j : Nat) : Nat := Nat.sub 12582912 (Nat.mul 2 (arcP al g j))

/-- One test: the numbers of its three recipes, and the turn of the third one. -/
structure Nd where
  x : Nat
  y : Nat
  v : Nat
  s : Nat

/-- A panel in a level: where its first and its second recipes begin, its tests in the order of `pairsE`. -/
structure PanE where
  oP : Nat
  oM : Nat
  nds : List Nd

/-- What one theorem evaluates: `α = 30° + a`, the step `g`, the offsets, the sides (`B` is not read), the recipes, for each third recipe 0 or the node `j` (shared by the pairs
`ctlN j', ctlN k'` with `j' + k' = j + ks`), the panels, the sum `Dc` of the weights of a recipe, the margin `m/2^60`; `md = 0`: a transform for each test, else for each recipe. -/
structure Lvl where
  a : Nat
  g : Nat
  fs : List Nat
  sd : List Sd
  rP : List (List Tm)
  rM : List (List Tm)
  rV : List (List Tm)
  cV : List Nat
  ks : Nat
  pe : List PanE
  Dc : Nat
  m : Nat
  md : Nat

/-- The recipes and tests of one panel. -/
structure Pc where
  rP : List (List Tm)
  rM : List (List Tm)
  rV : List (List Tm)
  cV : List Nat
  pe : List PanE

def minL (f : Prod Dn Dn → Nat) (l : List (Prod Dn Dn)) : Nat :=
  @List.rec (Prod Dn Dn) (fun _ => Nat) (Nat.pow 2 30) (fun a _ ih => @Bool.rec (fun _ => Nat) ih (f a) (Nat.ble (f a) ih)) l
def maxL (f : Prod Dn Dn → Nat) (l : List (Prod Dn Dn)) : Nat :=
  @List.rec (Prod Dn Dn) (fun _ => Nat) 0 (fun a _ ih => @Bool.rec (fun _ => Nat) (f a) ih (Nat.ble (f a) ih)) l

/-- **Panels with steps of `c` whole turns** (`2g = c·st`) at one `α`: the sides `P_k`, `M_j`, `V_m` of all of them; in each panel the tests of two rows `ctlN` with the same `j + k`
share the recipe of the third side. -/
def pcA (Dc c kl : Nat) (iP iM iV : Nat → Nat) (X Y : Dn) (oP oM oV : Nat) : Pc :=
  (fun (nv nr nx ny : Nat) (gV : Nat → Nat) =>
      { rP := mapL (fun r : RowE => rec1 Dc iP r.r) Y.rows
        rM := mapL (fun r : RowE => rec1 Dc iM r.r) X.rows
        rV := appL (mapL (fun i : Nat => rec2 Dc (fun j k : Nat => iV (Nat.sub (Nat.add (Nat.add j k) Y.ja) 1)) (fun k : Nat => Nat.mul k c) (ctlN (Nat.add X.ja i))
                (RowN.mk 6 [Prod.mk 0 (Prod.mk true 1), Prod.mk 1 (Prod.mk false 8), Prod.mk 2 (Prod.mk true 1)])) (iota 0 nv))
            (appL (flatL (mapL (fun r : RowN => mapL (fun s : RowE => rec2 Dc (fun j k : Nat => iV (Nat.add j k)) gV r s.r) Y.rows) X.sp))
              (flatL (mapL (fun r : Nat => mapL (fun s : RowN => rec2 Dc (fun j k : Nat => iV (Nat.add j k)) gV (ctlN r) s) Y.sp) (iota X.ja X.ma))))
        cV := appL (mapL (fun i : Nat => Nat.sub (Nat.add (Nat.add X.ja i) Y.ja) (Nat.succ kl)) (iota 0 nv)) (mapL (fun _ : Nat => 0) (iota 0 (Nat.add (Nat.mul nx nr) (Nat.mul X.ma ny))))
        pe := [PanE.mk oP oM (appL (flatL (mapL (fun r : Nat => mapL (fun k : Nat => Nd.mk (Nat.add oP k) (Nat.add oM r) (Nat.add oV (Nat.add nv (Nat.add (Nat.mul r nr) k))) 0) (iota 0 nr)) (iota 0 nx)))
          (flatL (mapL (fun j : Nat => appL (mapL (fun k : Nat => Nd.mk (Nat.add oP k) (Nat.add oM (Nat.add nx j)) (Nat.add oV (Nat.add (Nat.add nv (Nat.mul nx nr)) (Nat.add (Nat.mul j ny) k))) 0) (iota 0 ny))
              (mapL (fun k : Nat => Nd.mk (Nat.add oP (Nat.add ny k)) (Nat.add oM (Nat.add nx j)) (Nat.add oV (Nat.add j k)) (Nat.mul (Nat.sub (Nat.add Y.ja k) (Nat.succ kl)) c)) (iota 0 Y.ma))) (iota 0 X.ma))))] })
    (Nat.sub (Nat.add X.ma Y.ma) 1) (Nat.add (lenL Y.sp) Y.ma) (lenL X.sp) (lenL Y.sp) (fun k : Nat => Nat.mul (Nat.sub k kl) c)

/-- All panels, one after the other. -/
def pcs (Dc c kl : Nat) (iP iM iV : Nat → Nat) (l : List (Prod Dn Dn)) : Nat → Nat → Nat → Pc :=
  @List.rec (Prod Dn Dn) (fun _ => Nat → Nat → Nat → Pc) (fun _ _ _ => Pc.mk List.nil List.nil List.nil List.nil List.nil)
    (fun q _ ih oP oM oV => (fun a b : Pc => Pc.mk (appL a.rP b.rP) (appL a.rM b.rM) (appL a.rV b.rV) (appL a.cV b.cV) (appL a.pe b.pe)) (pcA Dc c kl iP iM iV q.1 q.2 oP oM oV)
      (ih (Nat.add oP (lenL q.2.rows)) (Nat.add oM (lenL q.1.rows)) (Nat.add oV (lenL (pcA Dc c kl iP iM iV q.1 q.2 oP oM oV).cV)))) l

/-- The number of all tests. -/
def ntL (l : List PanE) : Nat := @List.rec PanE (fun _ => Nat) 0 (fun e _ ih => Nat.add (lenL e.nds) ih) l

def lvlA (st Dc a g m al c f : Nat) (l : List (Prod Dn Dn)) : Lvl :=
  (fun (kl kh jl jh ml mh eP eQ : Nat) => (fun nP nM : Nat =>
      (fun z : Pc => { a := a
                       g := g
                       fs := @Nat.rec (fun _ => List Nat) [0] (fun _ _ => [0, f, Nat.sub st f]) f
                       sd := appL (mapL (fun k : Nat => Sd.mk 0 0 (posP al g k) eP (arcP al g k) 0) (iota kl nP))
                         (appL (mapL (fun j : Nat => Sd.mk (posM al g j) eQ 0 0 (arcP al g j) 0) (iota jl nM))
                           (mapL (fun m : Nat => Sd.mk (posP al g kl) eP (posM al g (Nat.sub m kl)) eQ (arcV al g m) 0) (iota ml (Nat.sub mh ml))))
                       rP := z.rP
                       rM := z.rM
                       rV := z.rV
                       cV := z.cV
                       ks := Nat.succ kl
                       pe := z.pe
                       Dc := Dc
                       m := m
                       md := @Bool.rec (fun _ => Nat) 0 1 (Nat.ble (Nat.mul 5 (Nat.add (Nat.add (lenL z.rP) (lenL z.rM)) (lenL z.rV))) (Nat.mul 4 (ntL z.pe))) })
        (pcs Dc c kl (fun k : Nat => Nat.sub k kl) (fun j : Nat => Nat.add nP (Nat.sub j jl)) (fun m : Nat => Nat.add (Nat.add nP nM) (Nat.sub m ml)) l 0 0 0))
      (Nat.sub kh kl) (Nat.sub jh jl))
    (minL (fun q : Prod Dn Dn => q.2.j0) l) (maxL (fun q : Prod Dn Dn => Nat.add q.2.j0 q.2.nj) l) (minL (fun q : Prod Dn Dn => q.1.j0) l) (maxL (fun q : Prod Dn Dn => Nat.add q.1.j0 q.1.nj) l)
    (minL (fun q : Prod Dn Dn => Nat.add q.1.j0 q.2.j0) l) (maxL (fun q : Prod Dn Dn => Nat.sub (Nat.add (Nat.add q.1.j0 q.1.nj) (Nat.add q.2.j0 q.2.nj)) 1) l) (cas3 f 0 1 1) (cas3 f 0 2 2)

/-- **One panel with any steps**: every node has its own offset, every pair of nodes its own third side. -/
def lvlG (st Dc a g m al : Nat) (X Y : Dn) : Lvl :=
  (fun (nr : Nat) =>
      { a := a
        g := g
        fs := List.cons 0 (appL (mapL (fun k : Nat => Nat.mod (posP al g k) st) (iota Y.j0 Y.nj)) (mapL (fun j : Nat => Nat.mod (posM al g j) st) (iota X.j0 X.nj)))
        sd := appL (mapL (fun k : Nat => Sd.mk 0 0 (posP al g (Nat.add Y.j0 k)) (Nat.succ k) (arcP al g (Nat.add Y.j0 k)) 0) (iota 0 Y.nj))
          (appL (mapL (fun j : Nat => Sd.mk (posM al g (Nat.add X.j0 j)) (Nat.succ (Nat.add Y.nj j)) 0 0 (arcP al g (Nat.add X.j0 j)) 0) (iota 0 X.nj))
            (flatL (mapL (fun j : Nat => mapL (fun k : Nat => Sd.mk (posP al g (Nat.add Y.j0 k)) (Nat.succ k) (posM al g (Nat.add X.j0 j)) (Nat.succ (Nat.add Y.nj j))
                (arcV al g (Nat.add (Nat.add X.j0 j) (Nat.add Y.j0 k))) 0) (iota 0 Y.nj)) (iota 0 X.nj))))
        rP := mapL (fun r : RowE => rec1 Dc (fun k : Nat => Nat.sub k Y.j0) r.r) Y.rows
        rM := mapL (fun r : RowE => rec1 Dc (fun j : Nat => Nat.add Y.nj (Nat.sub j X.j0)) r.r) X.rows
        rV := flatL (mapL (fun r : RowE => mapL (fun s : RowE => rec2 Dc (fun j k : Nat => Nat.add (Nat.add Y.nj X.nj) (Nat.add (Nat.mul (Nat.sub j X.j0) Y.nj) (Nat.sub k Y.j0)))
            (fun _ : Nat => 0) r.r s.r) Y.rows) X.rows)
        cV := mapL (fun _ : Nat => 0) (iota 0 (Nat.mul (lenL X.rows) nr))
        ks := 0
        pe := [PanE.mk 0 0 (flatL (mapL (fun r : Nat => mapL (fun k : Nat => Nd.mk k r (Nat.add (Nat.mul r nr) k) 0) (iota 0 nr)) (iota 0 (lenL X.rows))))]
        Dc := Dc
        m := m
        md := 0 }) (lenL Y.rows)

/-- The level of some panels with the same `a`, `g`, `n`, `m`; if `2g` is no whole number of turns, of the first one. -/
def lvlOf (st Dc : Nat) (ps : List S04.Pan) : Lvl :=
  (fun (p : S04.Pan) (l : List (Prod Dn Dn)) => (fun al : Nat =>
      @Nat.rec (fun _ => Lvl) (lvlA st Dc p.a p.g p.m al (Nat.div (Nat.mul 2 p.g) st) (Nat.mod (Nat.mul 2 al) st) l)
        (fun _ _ => (fun q : Prod Dn Dn => lvlG st Dc p.a p.g p.m al q.1 q.2) (nthL (Prod.mk (Dn.mk List.nil 0 0 0 0) (Dn.mk List.nil 0 0 0 0)) l 0)) (Nat.mod (Nat.mul 2 p.g) st)) (Nat.add 1048576 p.a))
    (nthL (S04.Pan.mk 0 0 0 0 0 0 0 0 0) ps 0) (mapL (fun p : S04.Pan => Prod.mk (dnOf p.kind p.j₀ p.j₁ rowsT2N) (dnOf p.kind p.k₀ p.k₁ rowsT3N)) ps)

/- ### 10. The links: the recipes are those of the rows. Nothing about `lvlOf` has to be proved. -/

/-- `f` holds for the lists term by term, and they have the same length. -/
def all2 {α β : Type} (f : α → β → Bool) (l : List α) (r : List β) : Bool :=
  @List.rec α (fun _ => List β → Bool) (fun r => @List.rec β (fun _ => Bool) true (fun _ _ _ => false) r)
    (fun a _ ih r => @List.rec β (fun _ => Bool) false (fun b t _ => andB (f a b) (ih t)) r) l r

/-- The side number `i`, turned by `r` turns, starts at the angle `u` and has the half arc `A`. -/
def isSd (st : Nat) (sds : List Sd) (i r u A : Nat) : Bool :=
  (fun d : Sd => andB (Nat.beq d.A A) (Nat.beq (Nat.mod (Nat.add d.p1 (Nat.mul r st)) 12582912) (Nat.mod u 12582912))) (nthL (Sd.mk 0 0 0 0 0 0) sds i)

def eqB (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) true false b) b a

/-- A recipe against a row: the node `k` is the side that starts at `u k` with the half arc `A k`; the weights are `w` times the numerators. -/
def lnk1 (st : Nat) (sds : List Sd) (w : Nat) (u A : Nat → Nat) (r : List Tm) (l : List (Prod Nat (Prod Bool Nat))) : Bool :=
  all2 (fun (t : Tm) (e : Prod Nat (Prod Bool Nat)) => andB (andB (eqB t.ng e.2.1) (Nat.beq t.w (Nat.mul w e.2.2))) (isSd st sds t.i t.r (u e.1) (A e.1))) r l

/-- The products of the terms of two rows: nodes, sign, numerator. -/
def prodN (r s : RowN) : List (Prod (Prod Nat Nat) (Prod Bool Nat)) :=
  flatL (mapL (fun t : Prod Nat (Prod Bool Nat) => mapL (fun u : Prod Nat (Prod Bool Nat) =>
      Prod.mk (Prod.mk t.1 u.1) (Prod.mk (@Bool.rec (fun _ => Bool) u.2.1 (@Bool.rec (fun _ => Bool) true false u.2.1) t.2.1) (Nat.mul t.2.2 u.2.2))) s.l) r.l)

/-- The third recipe against a pair of rows; the whole recipe is turned by `s`. -/
def lnk2 (st al g : Nat) (sds : List Sd) (w s : Nat) (r : List Tm) (l : List (Prod (Prod Nat Nat) (Prod Bool Nat))) : Bool :=
  all2 (fun (t : Tm) (e : Prod (Prod Nat Nat) (Prod Bool Nat)) => andB (andB (eqB t.ng e.2.1) (Nat.beq t.w (Nat.mul w e.2.2)))
      (andB (Nat.ble (Nat.add (Nat.mul 2 al) (Nat.mul (Nat.add e.1.1 e.1.2) g)) 6291456) (isSd st sds t.i (Nat.add t.r s) (posP al g e.1.2) (arcV al g (Nat.add e.1.1 e.1.2))))) r l

/-- The numerators of a row add up to its denominator, which is not 0. -/
def rowOK (r : RowN) : Bool :=
  andB (Nat.ble 1 r.D) (@List.rec (Prod Nat (Prod Bool Nat)) (fun _ => Nat → Nat → Bool) (fun a b => Nat.beq a b)
    (fun t _ ih a b => @Bool.rec (fun _ => Bool) (ih (Nat.add a t.2.2) b) (ih a (Nat.add b t.2.2)) t.2.1) r.l 0 r.D)

/-- A row is in order, `Dc` is a multiple of its denominator, and the recipe `r` belongs to it: the node `k` starts at `u k` and has the half arc `arcP al g k`. -/
def lnkR (st al g Dc : Nat) (sds : List Sd) (u : Nat → Nat) (r : List Tm) (ρ : RowN) : Bool :=
  andB (andB (rowOK ρ) (Nat.beq (Nat.mul (Nat.div Dc ρ.D) ρ.D) Dc)) (lnk1 st sds (Nat.div Dc ρ.D) u (arcP al g) r ρ.l)

/-- The third recipe `r`, turned by `s`, belongs to the pair of rows. -/
def lnkV (st al g Dc : Nat) (sds : List Sd) (s : Nat) (r : List Tm) (ρ σ : RowN) : Bool :=
  andB (Nat.beq (Nat.mul (Nat.div Dc (Nat.mul ρ.D σ.D)) (Nat.mul ρ.D σ.D)) Dc) (lnk2 st al g sds (Nat.div Dc (Nat.mul ρ.D σ.D)) s r (prodN ρ σ))

/-- One test against its pair of rows: directly, or by the shared recipe. -/
def lnkT (st al : Nat) (L : Lvl) (oP oM : Nat) (d : Nd) (q : Prod RowE RowE) : Bool :=
  andB (andB (Nat.beq d.x (Nat.add oP q.2.i)) (Nat.beq d.y (Nat.add oM q.1.i)))
    (@Nat.rec (fun _ => Bool) (lnkV st al L.g L.Dc L.sd d.s (nthL List.nil L.rV d.v) q.1.r q.2.r)
      (fun c _ => andB (andB (Nat.ble 1 q.1.ct) (andB (Nat.ble 1 q.2.ct) (Nat.ble L.ks q.2.ct)))
        (andB (Nat.beq (Nat.add q.1.ct q.2.ct) (Nat.add (Nat.succ c) L.ks)) (Nat.beq (Nat.mul d.s st) (Nat.mul (Nat.mul 2 L.g) (Nat.sub q.2.ct L.ks))))) (nthL 0 L.cV d.v))

/-- The shared recipes belong to the pairs `ctlN c, ctlN ks`. -/
def lnkS (st al : Nat) (L : Lvl) : Bool :=
  all2 (fun (r : List Tm) (c : Nat) => @Nat.rec (fun _ => Bool) true (fun c _ => andB (Nat.ble 1 L.ks) (lnkV st al L.g L.Dc L.sd 0 r (ctlN (Nat.succ c)) (ctlN L.ks))) c) L.rV L.cV

/-- One panel. -/
def lnkP (st al : Nat) (L : Lvl) (p : S04.Pan) (e : PanE) : Bool :=
  andB (andB (Nat.beq L.a p.a) (andB (Nat.beq L.g p.g) (Nat.beq L.m p.m)))
    ((fun X Y : List RowE => andB (allL (fun σ : RowE => lnkR st al L.g L.Dc L.sd (fun _ : Nat => 0) (nthL List.nil L.rP (Nat.add e.oP σ.i)) σ.r) Y)
        (andB (allL (fun ρ : RowE => lnkR st al L.g L.Dc L.sd (posM al L.g) (nthL List.nil L.rM (Nat.add e.oM ρ.i)) ρ.r) X)
          (all2 (lnkT st al L e.oP e.oM) e.nds (pairsE X Y))))
      (dnOf p.kind p.j₀ p.j₁ rowsT2N).rows (dnOf p.kind p.k₀ p.k₁ rowsT3N).rows)

/-- **All panels.** -/
def lnkOK (st : Nat) (ps : List S04.Pan) (L : Lvl) : Bool :=
  andB (Nat.ble 1 L.Dc) (andB (lnkS st (Nat.add 1048576 L.a) L) (all2 (lnkP st (Nat.add 1048576 L.a) L) ps L.pe))

/- ### 11. What the kernel evaluates -/

/-- `Σ ± w·k_i` of a recipe (`k` the constants of the sides), and `e1·Σ w`, and one more; `0` if the negative part is larger. -/
def kapR (e1 : Nat) (ks : List Nat) (r : List Tm) : Nat :=
  Nat.sub (Nat.succ (Nat.add (sumS false (fun t : Tm => Nat.mul t.w (nthL 0 ks t.i)) r) (Nat.mul e1 (Nat.add (sumS false Tm.w r) (sumS true Tm.w r)))))
    (sumS true (fun t : Tm => Nat.mul t.w (nthL 0 ks t.i)) r)

/-- `a > μ·z/2^60` -/
def aOf (μ z : Nat) : Nat := Nat.succ (Nat.shiftRight (Nat.mul μ z) 60)

/-- The small numbers of a level are in order. -/
def levC (P : Par) (l : LP) (tab : List Cs) (sa : Nat) (offs : List Off) (sds : List Sd) (L : Lvl) : Bool :=
  andB (andB (Nat.ble L.a 1048576) (allL (offOK (Nat.pow 2 (Nat.add P.su 1)) P.con.st sa) offs))
    (andB (allL (sdOK tab (Nat.add 20 P.ff) P.con.st sa offs) sds)
      (andB (allL (recOK l (Nat.mul P.c P.nc) (lenL L.sd) L.Dc) L.rP) (andB (allL (recOK l (Nat.mul P.c P.nc) (lenL L.sd) L.Dc) L.rM) (allL (recOK l (Nat.mul P.c P.nc) (lenL L.sd) L.Dc) L.rV))))

/-- One test with its own transform. `kP`, `kM`, `kV` the constants of the recipes, `gP`, `gM`, `gV` their packs; `z = Dc·m + er`. -/
def ndA (D : TD) (l : LP) (μ n z : Nat) (kP kM kV gP gM gV : List Nat) (d : Nd) : Bool :=
  andB (andB (Nat.ble d.s n) (andB (Nat.ble 1 (nthL 0 kP d.x)) (andB (Nat.ble 1 (nthL 0 kM d.y)) (Nat.ble 1 (nthL 0 kV d.v)))))
    ((fun q : Nat => andB (nodeC Q q) (posOK C D (nodeZ Q q) (aOf μ (Nat.add (Nat.add (Nat.add (nthL 0 kP d.x) (nthL 0 kM d.y)) (nthL 0 kV d.v)) z))))
      (cutQ Q l Q.up3 (Nat.add (Nat.add (nthL 0 gP d.x) (nthL 0 gM d.y)) (rotZ W (nthL 0 gV d.v) d.s))))

/-- The table of a recipe from its constant and its pack. -/
def tabO (B : ConB) (l : LP) (D : TD) (μ : Nat) (xs ks : List Nat) (r : List Tm) : TabR :=
  (fun k : Nat => (fun t : TabR => TabR.mk (andB (Nat.ble 1 k) t.ok) t.T) (recT Q C B l D (recW W Q xs r) (aOf μ k))) (kapR l.e1 ks r)

/-- One test with the tables of its recipes. -/
def ndB (B : ConB) (tP tM tV : List TabR) (d : Nd) : Bool := tripOK C B (nthL (TabR.mk false 0) tP d.x) (nthL (TabR.mk false 0) tM d.y) (nthL (TabR.mk false 0) tV d.v) d.s

/-- `θ = 3 Dc·6·2^(sx-m1) tt²`. -/
def thMax (P : Par) (l : LP) (Dc : Nat) : Nat := Nat.mul (Nat.mul (Nat.mul 18 Dc) (Nat.pow 2 (Nat.sub P.sx l.m1))) (Nat.mul l.tt l.tt)

/-- `xs` the packs of the sides, `ks` their constants. -/
def runA (P : Par) (l : LP) (gs : List (List PairCert.Wave)) (μ n : Nat) (xs ks : List Nat) (L : Lvl) : Bool :=
  (fun (C : ConT) => (fun D : TD => (fun f : PanE → Bool => allL f L.pe)
      (fun e : PanE => allL (ndA W Q C D l μ n (Nat.add (Nat.mul L.Dc L.m) l.er) (mapL (kapR l.e1 ks) L.rP) (mapL (kapR l.e1 ks) L.rM) (mapL (kapR l.e1 ks) L.rV)
        (mapL (recW W Q xs) L.rP) (mapL (recW W Q xs) L.rM) (mapL (recW W Q xs) L.rV)) e.nds))
    (tdOf C n P.F l.H (cosL l.tt (Nat.mul 2 l.H)) (sinL l.tt (Nat.mul 2 l.H)) (Nat.sub (Nat.mul 5 (Nat.pow 2 (Nat.sub P.F 3))) (Nat.succ (thMax P l L.Dc))) gs (Nat.mul (Nat.pow 2 l.bw) W.d2)))
    (conT P.F n 0 W.kw l.H l.bw l.tt l.ld)

def runB (P : Par) (l : LP) (gs : List (List PairCert.Wave)) (μ n : Nat) (xs ks : List Nat) (L : Lvl) : Bool :=
  (fun (C : ConT) (B : ConB) => (fun D : TD => (fun tP tM tV : List TabR => allL (fun e : PanE => allL (ndB C B tP tM tV) e.nds) L.pe)
      (mapL (fun r : List Tm => addC B (tabO W Q C B l D μ xs ks r)) L.rP) (mapL (tabO W Q C B l D μ xs ks) L.rM) (mapL (tabO W Q C B l D μ xs ks) L.rV))
    (tdOf C n P.F l.H (cosL l.tt (Nat.mul 2 l.H)) (sinL l.tt (Nat.mul 2 l.H)) (Nat.add (Nat.mul 5 (Nat.pow 2 (Nat.sub P.F 3))) (Nat.pow 2 (Nat.sub (Nat.add l.m2 B.h) 5))) gs
      (Nat.mul (Nat.pow 2 l.bw) W.d2)))
    (conT P.F n l.ext W.kw l.H l.bw l.tt l.ld) (conB P.F n l.ext l.H l.m2 l.tt (thMax P l L.Dc) (aOf μ (Nat.add (Nat.mul L.Dc L.m) l.er)))

/-- **A level**: all its tests are at most `-m/2^60` at all positions and turns. -/
def levOK (P : Par) (l : LP) (G : Glob) (T : Circ) (L : Lvl) : Bool :=
  (fun (K : Con) (W : ConW) (tab : List Cs) (sa n : Nat) => (fun Q : ConN =>
    (fun (offs : List Off) (sds : List Sd) => andB (levC P l tab sa offs sds L)
        ((fun (TV : List Var) (Es : List EW) (ks : List Nat) =>
            (fun xs : List Nat => @Nat.rec (fun _ => Bool) (runA W Q P l G.groups (Nat.mul (Nat.mul 6 (Nat.pow 2 (Nat.sub P.sx l.m1))) l.tt) n xs ks L)
                (fun _ _ => runB W Q P l G.groups (Nat.mul (Nat.mul 6 (Nat.pow 2 (Nat.sub P.sx l.m1))) l.tt) n xs ks L) L.md)
              (mapL (fun d : Sd => ctlT W Q (sideW W K TV Es d)) sds))
          (mapL (fun cls : List (List Pr) => varOf W (wideT W cls)) T) (esW W K G offs) (mapL (fun d : Sd => kapU sa d.A) sds)))
      (mapL (offA P.su sa) L.fs) (mapL (fillB (tabAt (Nat.add 21 P.ff)) sa) L.sd)) (conN W P l L.Dc))
    P.con (conW P (lenL (flatL G.groups))) (tabAt (Nat.add 20 P.ff)) (Cs.s (csU (Nat.add 1048576 L.a))) (Nat.mul P.c P.nc)

/-- **What a theorem evaluates: some panels with the same `a`, `g`, `n`, `m`.** -/
def panOK (P : Par) (l : LP) (G : Glob) (T : Circ) (ps : List S04.Pan) : Bool :=
  (fun L : Lvl => andB (lnkOK P.con.st ps L) (levOK P l G T L)) (lvlOf P.con.st 324 ps)

end E99Hoop.Slim.S02.Lev
