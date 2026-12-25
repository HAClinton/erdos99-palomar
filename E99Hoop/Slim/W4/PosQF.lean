module

public import E99Hoop.Slim.W4.PosEF

@[expose] public section

/-!
# The test with short products for 32 positions a side: the kernel functions

Written by a script. `posGQ n gs Z a θ` tests `V + 32421 a ≤ θ` at all `32 × 32` positions and all turns, as `posGE` does for 24 (proof: `PosQS.lean`). The waves with even and with odd `q` of a
group are summed apart (`par`); the row at `y + 16` is the even sum less the odd one. Lane `l ≤ 8` for `y = l`, lane `8 + y` for `-y` (`1 ≤ y ≤ 8`), the lanes 17 … 23 empty.
-/

set_option autoImplicit false

namespace E99Hoop.Slim.W4.Q

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 (lenL)
open E99Hoop.Slim.S02.Lev
open E99Hoop.Slim.W4.H E99Hoop.Slim.W4.E

/-- Entry `2 q + up`: 17 lanes of 42 bits, lane `l ≤ 8` the cosine at `q l`, lane `8 + y` (`1 ≤ y ≤ 8`) the sine at `q y` with the sense of the wave. -/
def cQ8 : List SI := [
  SI.mk false 4538422767885193812270626564109724026517487691114131698220230237295910456967710912230657029013537638350501,
  SI.mk false 4538422767885193812270626564109724026517487691114131698220230237295910456967710912230657029013537638350501,
  SI.mk true 635306783259428472849745794771944752596075948794368062192494290499430270638721912962191210119108914935142660425284625422086037598708317913633979626154210063921900215185946068406328085955700273931105406517595,
  SI.mk false 635306783259428472849745794771944752596075948794368062192494290499430270638721912962191210119108914935142660425285028054978235141552863307084111526009963049554653789463107921074948940398910083267991554784933,
  SI.mk true 55279492912951521473423019890537617797592384717843688409718346489660093060659322088515838206733218337357486238683039522980911266833222016710077193745179282310574233814762576633480163973589336411,
  SI.mk false 55279492912951521473423019890537617797592384717843688409718346489660093060659322088515829129887682567126968097104845988146236865766637278354476293498885385984042740375960817303837462585409568421,
  SI.mk false 635306783259406903733505631442937443205383447608903931432935896947472060397653674267302035736967701959420284890219199151014459839651348569158037269835250532582041106901306340353098286500998980361356700581541,
  SI.mk true 635306783259406903733505631442937443205383447608903931432935896947472060397653674267302035736967701959420284890220345747639639547047213036296048396672783197486244568309017449822967947001949930954159592276315]

/-- The scalars of a wave. -/
def cQ (w : PairCert.Wave) : SI := nthL (SI.mk false 0) cQ8 (Nat.add (Nat.mul 2 w.q) (@Bool.rec (fun _ => Nat) 0 1 w.up))
/-- The terms of the waves whose `q` has the parity `par`; `f i w` the digit of the wave `w` in the slot `i`, `h w` its scalars. -/
def txQ (par : Nat) (f : Nat → Nat) (h : PairCert.Wave → SI) (g : List PairCert.Wave) (st : Nat) : List Tx :=
  @List.rec PairCert.Wave (fun _ => Nat → List Tx) (fun _ => List.nil)
    (fun w _ ih i => @Bool.rec (fun _ => List Tx) (ih (Nat.succ i)) (List.cons (Tx.mk (f i) (h w)) (ih (Nat.succ i))) (Nat.beq (Nat.mod w.q 2) par)) g st

structure Cq where
  lo : Nat     -- the lanes 0 … 8
  mi : Nat     -- the lanes 1 … 8
  hi : Nat     -- the lanes 9 … 16
  kp : Nat     -- 2^41 in the lanes 1 … 8 and 17 … 23
  kn : Nat     -- 2^41 in the lanes 9 … 16
  jp : Nat     -- 2^41 in the lanes 9 … 23
  jn : Nat     -- 2^41 in the lanes 1 … 8
  rd : Nat     -- 2^16 in every lane
def cqOf (n : Nat) : Cq :=
  (fun r s e : Nat =>
    { lo := Nat.mul (Nat.sub (Nat.shiftLeft 1 378) 1) r
      mi := Nat.mul (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 336) 1) 42) r
      hi := Nat.mul (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 336) 1) 378) r
      kp := Nat.mul (Nat.add (Nat.shiftLeft s 42) e) r
      kn := Nat.mul (Nat.shiftLeft s 378) r
      jp := Nat.mul (Nat.add (Nat.shiftLeft s 378) e) r
      jn := Nat.mul (Nat.shiftLeft s 42) r
      rd := Nat.mul (Nat.mul 65536 (repS 42 24)) r }) (repR n n) (Nat.mul 2199023255552 (repS 42 8)) (Nat.shiftLeft (Nat.mul 2199023255552 (repS 42 7)) 714)

section

variable (E : Ce) (Q : Cq) (C : Cm)

def rowQ (Z par e : Nat) (g : List PairCert.Wave) (st : Nat) : Nat :=
  accX (txQ par (fun i : Nat => digE E.m0 Z (Nat.add (Nat.mul 2 i) e)) cQ g st) (accX (txQ par (fun _ : Nat => E.bz) (fun w : PairCert.Wave => negS (cQ w)) g 0) E.a0)

/-- The rows at `y` and `-y` from the halves, lanes with the bias `2^41`. -/
def reQ (U W : Nat) : Nat :=
  (fun h : Nat => Nat.sub (Nat.add (Nat.add (Nat.add (Nat.land U Q.lo) (Nat.shiftLeft (Nat.land U Q.mi) 336)) h) Q.kp) (Nat.add (Nat.shiftRight h 336) Q.kn)) (Nat.land W Q.hi)
def imQ (U W : Nat) : Nat :=
  (fun h : Nat => Nat.sub (Nat.add (Nat.add (Nat.add (Nat.land W Q.lo) (Nat.shiftLeft (Nat.land W Q.mi) 336)) (Nat.shiftRight h 336)) Q.jp) (Nat.add h Q.jn)) (Nat.land U Q.hi)
/-- The rows at `y` (`b` false: even and odd sums added) and at `y + 16` (`b` true: the odd one taken away), with the half for the cut. -/
def halfQ (b : Bool) (A B : Nat) : Nat := @Bool.rec (fun _ => Nat) (Nat.sub (Nat.add (Nat.add A B) Q.rd) C.tp) (Nat.sub (Nat.add (Nat.add A C.tp) Q.rd) B) b

/-- All 32 positions `x`; `R` the row `p = 0` times `tt` with the constant of the test. -/
def xOKQ (R R1 R2 R3 I1 I2 I3 : Nat) : Bool :=
  andB (ok2N C (Nat.add R (Nat.mul 32421 R2)) (Nat.add (Nat.mul 32421 R1) (Nat.mul 32421 R3)))
  (andB (ok2N C (Nat.sub R (Nat.mul 32421 R2)) (Nat.sub (Nat.mul 32421 I1) (Nat.mul 32421 I3)))
  (andB (ok4N C (Nat.add R (Nat.mul 29953 R2)) (Nat.add (Nat.mul 31798 R1) (Nat.mul 26957 R3)) (Nat.mul 12407 I2) (Nat.add (Nat.mul 6325 I1) (Nat.mul 18012 I3)))
  (andB (ok4N C (Nat.add R (Nat.mul 22925 R2)) (Nat.add (Nat.mul 29953 R1) (Nat.mul 12407 R3)) (Nat.mul 22925 I2) (Nat.add (Nat.mul 12407 I1) (Nat.mul 29953 I3)))
  (andB (ok4N C (Nat.add R (Nat.mul 12407 R2)) (Nat.sub (Nat.mul 26957 R1) (Nat.mul 6325 R3)) (Nat.mul 29953 I2) (Nat.add (Nat.mul 18012 I1) (Nat.mul 31798 I3)))
  (andB (ok4N C R (Nat.sub (Nat.mul 22925 R1) (Nat.mul 22925 R3)) (Nat.mul 32421 I2) (Nat.add (Nat.mul 22925 I1) (Nat.mul 22925 I3)))
  (andB (ok4N C (Nat.sub R (Nat.mul 12407 R2)) (Nat.sub (Nat.mul 18012 R1) (Nat.mul 31798 R3)) (Nat.mul 29953 I2) (Nat.add (Nat.mul 26957 I1) (Nat.mul 6325 I3)))
  (andB (ok4N C (Nat.sub R (Nat.mul 22925 R2)) (Nat.sub (Nat.mul 12407 R1) (Nat.mul 29953 R3)) (Nat.mul 22925 I2) (Nat.sub (Nat.mul 29953 I1) (Nat.mul 12407 I3)))
  (ok4N C (Nat.sub R (Nat.mul 29953 R2)) (Nat.sub (Nat.mul 6325 R1) (Nat.mul 18012 R3)) (Nat.mul 12407 I2) (Nat.sub (Nat.mul 31798 I1) (Nat.mul 26957 I3))))))))))

end

/-- The constant of the test in the lanes: `2^58 + 2^16 S`, `S` the greatest sum of the scalars of one position `x`. -/
def c0Q (a θ : Nat) : Nat := Nat.shiftRight (Nat.sub (Nat.add 288230386833489920 (Nat.mul 32421 a)) θ) 17

/-- One check for each table of waves, as `rowsN`: at most 8 waves in a group, 15 in all, none for `p = 4`, every `q ≤ 3`, and no sum over `q` of the scalars at one `y` reaches `2^18`. -/
def rowsQ (gs : List (List PairCert.Wave)) : Bool :=
  andB (andB (Nat.beq (lenL gs) 5) (andB (Nat.beq (lenL (nthL List.nil gs 4)) 0)
      (Nat.ble (Nat.add (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))) (Nat.add (lenL (nthL List.nil gs 2)) (lenL (nthL List.nil gs 3)))) 15)))
    (allL (fun p : Nat => andB (andB (Nat.ble (lenL (nthL List.nil gs p)) 8) (allL (fun w : PairCert.Wave => Nat.ble w.q 3) (nthL List.nil gs p)))
      (allL (fun y : Nat => Nat.ble (sumL (mapL (fun w : PairCert.Wave => nthL 0 [32421, 38123, 42360, 44969, 45850, 44969, 42360, 38123] (Nat.mod (Nat.mul w.q y) 8)) (nthL List.nil gs p))) 262143) (iota 0 32))) (iota 0 4))

/-- The test on a pack with the turn slow. -/
def posQ (n : Nat) (gs : List (List PairCert.Wave)) (Z a θ : Nat) : Bool :=
  (fun (E : Ce) (Q : Cq) (D : Cm) (c0 s1 s2 s3 : Nat) =>
    (fun (re im : Nat → Nat → Nat → Nat) =>
      (fun (r i : Bool → Nat → Nat → Nat → Nat) =>
        andB (andB (Nat.ble 1374389534720 c0) (Nat.ble c0 3023656976384))
          (allL (fun b : Bool => xOKQ D (Nat.add (Nat.mul 32421 (r b 64 0 0)) (Nat.mul c0 D.on)) (r b 4 1 s1) (r b 16 2 s2) (r b 1 3 s3) (i b 4 1 s1) (i b 16 2 s2) (i b 1 3 s3))
            (List.cons false (List.cons true List.nil))))
        (fun b g p st => cutE E D g (halfQ Q D b (re 0 p st) (re 1 p st))) (fun b g p st => cutE E D g (halfQ Q D b (im 0 p st) (im 1 p st))))
      (fun par p st => reQ Q (rowQ E Z par 0 (nthL List.nil gs p) st) (rowQ E Z par 1 (nthL List.nil gs p) st))
      (fun par p st => imQ Q (rowQ E Z par 0 (nthL List.nil gs p) st) (rowQ E Z par 1 (nthL List.nil gs p) st)))
    (ceOf n) (cqOf n) (cmD n) (c0Q a θ) (lenL (nthL List.nil gs 0)) (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1)))
    (Nat.add (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))) (lenL (nthL List.nil gs 2)))

/-- The test on S02's packs, 15 waves, `16 ∣ n`, 32 positions a side. -/
def posGQ (n : Nat) (gs : List (List PairCert.Wave)) (Z a θ : Nat) : Bool := posQ n gs (convD n Z) a θ

end E99Hoop.Slim.W4.Q
