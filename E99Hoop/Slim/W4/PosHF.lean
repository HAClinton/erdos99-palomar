module

public import E99Hoop.Slim.W4.PosGF

@[expose] public section

/-!
# The faster test, finer and without long divisions: the kernel functions

`posGD n gs Z a θ` is `posGL` with two changes:

* the rows are cut by `2^17` in place of `2^19` (the lanes have the room), so the test loses a quarter: at most `2^17 · 161721` in the units of `V`, about `1.3e-6` in the value of the test;
* the constants come from doublings and one product with a short factor; no division by a long number.
-/

set_option autoImplicit false

namespace E99Hoop.Slim.W4.H

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 (lenL)
open E99Hoop.Slim.S02.Lev

/-- `x` repeated `2^k` times at the distance `s`. -/
def dblN (k s x : Nat) : Nat :=
  @Nat.rec (fun _ => Nat → Nat → Nat) (fun _ x => x) (fun _ ih s x => ih (Nat.mul 2 s) (Nat.add x (Nat.shiftLeft x s))) k s x
/-- `n` ones at the distance of 1024 bits, by halving `n`; the first argument is fuel. -/
def repR (f n : Nat) : Nat :=
  @Nat.rec (fun _ => Nat → Nat) (fun _ => 0) (fun _ ih n => @Bool.rec (fun _ => Nat)
    ((fun h r : Nat => Nat.add (Nat.add r (Nat.shiftLeft r (Nat.mul 1024 h))) (Nat.mul (Nat.mod n 2) (Nat.shiftLeft 1 (Nat.mul 2048 h)))) (Nat.div n 2) (ih (Nat.div n 2)))
    0 (Nat.beq n 0)) f n

/-- The numbers of the test for `n` turns. -/
def cmD (n : Nat) : Cm :=
  (fun r o u : Nat =>
    { m0 := Nat.mul 4294967295 r
      a0 := Nat.shiftLeft (Nat.add (Nat.mul 64 u) (Nat.mul 2199023321088 (Nat.mul o r))) 1024
      ml := Nat.mul 33554431 (Nat.mul o (Nat.add r u))
      on := Nat.mul o r
      tp := Nat.mul 2199023255552 (Nat.mul o r)
      zb := Nat.mul 4194304 (Nat.mul (repS 32 30) r)
      kf := fun g => Nat.sub (Nat.mul g u) (Nat.mul 16777216 (Nat.mul o r)) }) (repR n n) (repS 42 24) (Nat.shiftLeft 1 (Nat.mul 1024 n))

/-- The row cut by `2^17` to the nearest integer. -/
def cutD (C : Cm) (g x : Nat) : Nat := Nat.add (Nat.land (Nat.shiftRight x 1041) C.ml) (C.kf g)
def rD (C : Cm) (gs : List (List PairCert.Wave)) (Z : Nat) (im : Bool) (p st g : Nat) : Nat := cutD C g (rowN C Z (tNG im (nthL List.nil gs p) st))
/-- The constant of the test in the lanes. -/
def c0D (a θ : Nat) : Nat := Nat.shiftRight (Nat.sub (Nat.add 288230386750259200 (Nat.mul 32312 a)) θ) 17

/-- The test on a pack with the turn slow. -/
def posD (n : Nat) (gs : List (List PairCert.Wave)) (Z a θ : Nat) : Bool :=
  (fun (C : Cm) (c0 s1 s2 s3 : Nat) =>
      andB (andB (Nat.ble 1374389534720 c0) (Nat.ble c0 3023656976384))
        (xOKN C (Nat.add (Nat.mul 32312 (rD C gs Z false 0 0 64)) (Nat.mul c0 C.on)) (rD C gs Z false 1 s1 4) (rD C gs Z false 2 s2 16) (rD C gs Z false 3 s3 1)
          (rD C gs Z true 1 s1 4) (rD C gs Z true 2 s2 16) (rD C gs Z true 3 s3 1)))
    (cmD n) (c0D a θ) (lenL (nthL List.nil gs 0)) (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1)))
    (Nat.add (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))) (lenL (nthL List.nil gs 2)))

/-- The lanes `q … 2 q - 1` of every `2 q`, for `2 q 2^k` lanes. -/
def blkN (k q : Nat) : Nat := dblN k (Nat.mul 128 q) (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 q)) 1) (Nat.mul 64 q))
/-- The numbers of one swap, `p · 2^k = 8`. -/
def swD (n p k : Nat) : Sw :=
  (fun full W B : Nat => (fun up dn : Nat => Sw.mk (Nat.sub (Nat.sub full up) dn) up dn (Nat.mul 64 (Nat.mul p (Nat.sub n 1))))
      (Nat.land (Nat.sub full W) B) (Nat.land W (Nat.sub full B)))
    (Nat.sub (Nat.shiftLeft 1 (Nat.mul 1024 n)) 1) (blkN k (Nat.mul n p)) (Nat.mul (blkN k p) (repR n n))
def convD (n Z : Nat) : Nat := swap1 (swD n 8 0) (swap1 (swD n 4 1) (swap1 (swD n 2 2) (swap1 (swD n 1 3) (foldG n Z))))

/-- **The test on S02's packs**, 15 waves, `16 ∣ n`. -/
def posGD (n : Nat) (gs : List (List PairCert.Wave)) (Z a θ : Nat) : Bool := posD n gs (convD n Z) a θ

end E99Hoop.Slim.W4.H
