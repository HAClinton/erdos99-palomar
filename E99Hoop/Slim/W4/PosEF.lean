module

public import E99Hoop.Slim.W4.LitE
public import E99Hoop.Slim.W4.PosHF

@[expose] public section

/-!
# The test with 30 short products: the kernel functions

`posGE n gs Z a θ` tests what `posGD` tests. Every digit meets ONE number of 16 limbs, its cosines at `y = 0 … 12` and its sines at `y = 1 … 11` side by side (`cE8`). The real parts of a
group give the row `U = [A | B']`, the imaginary parts `W = [A' | B]`; the rows of `posD` at `y` and `-y` are `A - B`, `A + B` and `A' + B'`, `A' - B'` (`reE`, `imE`), lane `l ≤ 12` for
`y = l`, lane `12 + y` for `-y`. Then the cut by `2^17` and the 24 positions `x` as before.
-/

set_option autoImplicit false

namespace E99Hoop.Slim.W4.E

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 (lenL)
open E99Hoop.Slim.S02.Lev
open E99Hoop.Slim.W4.H

/-- A term of a row: the pack of one digit, a turn to 1024 bits, and its scalars. -/
structure Tx where
  x : Nat
  c : SI
def stepX (a : Nat) (t : Tx) : Nat := @Bool.rec (fun _ => Nat) (Nat.add a (Nat.mul t.x t.c.v)) (Nat.sub a (Nat.mul t.x t.c.v)) t.c.ng
def accX (T : List Tx) (a : Nat) : Nat := @List.rec Tx (fun _ => Nat → Nat) (fun a => a) (fun t _ ih a => ih (stepX a t)) T a

/-- The scalars of a wave. -/
def cE (w : PairCert.Wave) : SI := nthL (SI.mk false 0) cE8 (Nat.add (Nat.mul 2 w.q) (@Bool.rec (fun _ => Nat) 0 1 w.up))
/-- The digit `k` of every turn. -/
def digE (m0 Z k : Nat) : Nat := Nat.land (Nat.shiftRight Z (Nat.mul 32 k)) m0
/-- The terms of a group: the parts `e` (0 real, 1 imaginary) of its waves, from the slot `st` on. -/
def txG (m0 Z e : Nat) (g : List PairCert.Wave) (st : Nat) : List Tx :=
  @List.rec PairCert.Wave (fun _ => Nat → List Tx) (fun _ => List.nil) (fun w _ ih i => List.cons (Tx.mk (digE m0 Z (Nat.add (Nat.mul 2 i) e)) (cE w)) (ih (Nat.succ i))) g st

structure Ce where
  m0 : Nat     -- 2^32 - 1 at the bottom of every turn
  bz : Nat     -- 2^22 there
  a0 : Nat     -- 64 above everything, 2^41 in every lane
  lo : Nat     -- the lanes 0 … 12
  mi : Nat     -- the lanes 1 … 11
  hi : Nat     -- the lanes 13 … 23
  kp : Nat     -- 2^16 in every lane, 2^41 more in the lanes 1 … 11
  kn : Nat     -- 2^41 in the lanes 13 … 23
  jp : Nat     -- 2^16 in every lane, 2^41 more in the lanes 13 … 23
  jn : Nat     -- 2^41 in the lanes 1 … 11
  ml : Nat     -- 2^25 - 1 in every lane
def ceOf (n : Nat) : Ce :=
  (fun r o s : Nat =>
    { m0 := Nat.mul 4294967295 r
      bz := Nat.mul 4194304 r
      a0 := Nat.add (Nat.mul 64 (Nat.shiftLeft 1 (Nat.mul 1024 n))) (Nat.mul (Nat.mul 2199023255552 o) r)
      lo := Nat.mul (Nat.sub (Nat.shiftLeft 1 546) 1) r
      mi := Nat.mul (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 462) 1) 42) r
      hi := Nat.mul (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 462) 1) 546) r
      kp := Nat.mul (Nat.add (Nat.mul 65536 o) (Nat.shiftLeft s 42)) r
      kn := Nat.mul (Nat.shiftLeft s 546) r
      jp := Nat.mul (Nat.add (Nat.mul 65536 o) (Nat.shiftLeft s 546)) r
      jn := Nat.mul (Nat.shiftLeft s 42) r
      ml := Nat.mul (Nat.mul 33554431 o) r }) (repR n n) (repS 42 24) (Nat.mul 2199023255552 (repS 42 11))

section

variable (C : Ce)

/-- The start of a row: the bias of the digits taken away beforehand. -/
def stE (g : List PairCert.Wave) : Nat := accX (mapL (fun w : PairCert.Wave => Tx.mk C.bz (negS (cE w))) g) C.a0
def rowE (Z e : Nat) (g : List PairCert.Wave) (st : Nat) : Nat := accX (txG C.m0 Z e g st) (stE C g)

def reE (U W : Nat) : Nat :=
  (fun h : Nat => Nat.sub (Nat.add (Nat.add (Nat.add (Nat.land U C.lo) (Nat.shiftLeft (Nat.land U C.mi) 504)) h) C.kp) (Nat.add (Nat.shiftRight h 504) C.kn)) (Nat.land W C.hi)
def imE (U W : Nat) : Nat :=
  (fun h : Nat => Nat.sub (Nat.add (Nat.add (Nat.add (Nat.land W C.lo) (Nat.shiftLeft (Nat.land W C.mi) 504)) (Nat.shiftRight h 504)) C.jp) (Nat.add h C.jn)) (Nat.land U C.hi)

/-- The cut by `2^17`; `D` holds the numbers of `posD`. -/
def cutE (D : Cm) (g x : Nat) : Nat := Nat.add (Nat.land (Nat.shiftRight x 17) C.ml) (D.kf g)

end

/-- The test on a pack with the turn slow. -/
def posE (n : Nat) (gs : List (List PairCert.Wave)) (Z a θ : Nat) : Bool :=
  (fun (C : Ce) (D : Cm) (c0 s1 s2 s3 : Nat) =>
    (fun (U W : Nat → Nat → Nat) =>
      andB (andB (Nat.ble 1374389534720 c0) (Nat.ble c0 3023656976384))
        (xOKN D (Nat.add (Nat.mul 32312 (cutE C D 64 (reE C (U 0 0) (W 0 0)))) (Nat.mul c0 D.on)) (cutE C D 4 (reE C (U 1 s1) (W 1 s1))) (cutE C D 16 (reE C (U 2 s2) (W 2 s2)))
          (cutE C D 1 (reE C (U 3 s3) (W 3 s3))) (cutE C D 4 (imE C (U 1 s1) (W 1 s1))) (cutE C D 16 (imE C (U 2 s2) (W 2 s2))) (cutE C D 1 (imE C (U 3 s3) (W 3 s3)))))
      (fun p st => rowE C Z 0 (nthL List.nil gs p) st) (fun p st => rowE C Z 1 (nthL List.nil gs p) st))
    (ceOf n) (cmD n) (c0D a θ) (lenL (nthL List.nil gs 0)) (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1)))
    (Nat.add (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))) (lenL (nthL List.nil gs 2)))

/-- **The test on S02's packs**, 15 waves, `16 ∣ n`. -/
def posGE (n : Nat) (gs : List (List PairCert.Wave)) (Z a θ : Nat) : Bool := posE n gs (convD n Z) a θ

end E99Hoop.Slim.W4.E
