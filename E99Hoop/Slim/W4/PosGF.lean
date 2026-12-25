module

public import E99Hoop.Slim.W4.LitG

@[expose] public section

/-!
# The faster test in the form the levels need: the kernel functions

`posGL n gs Z a θ` tests what `Lev.posOK` (S02) tests, on the SAME input: `Z` with a lane of 64 bits for each digit, the slot slow, the turn fast, 15 real parts and 15 imaginary
parts, bias `2^22`. Two steps:

* `convG n Z`: the imaginary half is folded under the real one, then the lanes `w n + 16 a + b` go to the places `b n + 16 a + w` by four masked swaps (the bits of `w` against
  those of `b`). Then a turn holds its 30 digits side by side in 1024 bits; the turns come in another order, which a test at all turns doesn't see;
* `posG n gs Z a θ`: `posT` (`PosF.lean`) with the turn stride 1024, 24 lanes of 42 bits for the positions `y`, digits up to `2^22`, a cut by `2^19`, the scalars as literals.

Only `Nat` with the operations the kernel runs on big numbers, and recursors; no division but in the constants.
-/

set_option autoImplicit false

namespace E99Hoop.Slim.W4

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 (lenL)
open E99Hoop.Slim.S02.Lev

/- ### 1. The terms of a row -/

/-- A term of a sum over `q`: the slot of its digit, cosine or sine, sign turned or not, the wave number. -/
structure Tn where
  k : Nat
  cs : Bool
  b : Bool
  q : Nat
/-- Its scalar at the position `y`. -/
def fN (t : Tn) (y : Nat) : SI := (fun s : SI => @Bool.rec (fun _ => SI) s (negS s) t.b) (@Bool.rec (fun _ => SI) (sinF false t.q y) (cosF t.q y) t.cs)
/-- Its scalars at all positions `y` in one number, a literal. -/
def cN (t : Tn) : SI := (fun s : SI => @Bool.rec (fun _ => SI) s (negS s) t.b) (@Bool.rec (fun _ => SI) (nthL (SI.mk false 0) sinC t.q) (nthL (SI.mk false 0) cosC t.q) t.cs)

/-- The two terms of the wave number `i`, for the real row (`im = false`) or the imaginary one. -/
def tNW (im : Bool) (w : PairCert.Wave) (i : Nat) (t : List Tn) : List Tn :=
  @Bool.rec (fun _ => List Tn)
    (List.cons (Tn.mk (Nat.mul 2 i) true false w.q) (List.cons (Tn.mk (Nat.succ (Nat.mul 2 i)) false w.up w.q) t))
    (List.cons (Tn.mk (Nat.succ (Nat.mul 2 i)) true false w.q) (List.cons (Tn.mk (Nat.mul 2 i) false (notB w.up) w.q) t)) im
def tNG (im : Bool) (g : List PairCert.Wave) (st : Nat) : List Tn :=
  @List.rec PairCert.Wave (fun _ => Nat → List Tn) (fun _ => List.nil) (fun w _ ih i => tNW im w i (ih (Nat.succ i))) g st
def flipT (t : Tn) : Tn := Tn.mk t.k t.cs (notB t.b) t.q
/-- The mask of the slot and the multiplier; both together shift by one turn. -/
def teN (m0 : Nat) (t : Tn) : Te :=
  Te.mk (Nat.shiftLeft m0 (Nat.mul 32 t.k)) ((fun s : SI => SI.mk s.ng (Nat.shiftLeft s.v (Nat.sub 1024 (Nat.mul 32 t.k)))) (cN t))

/- ### 2. The numbers for `n` turns -/

structure Cm where
  m0 : Nat      -- 2^32 - 1 at the bottom of every turn
  a0 : Nat      -- 64 above everything, 2^41 + 2^18 in every lane, all one turn higher
  ml : Nat      -- 2^23 - 1 in the lanes of n + 1 turns
  on : Nat      -- 1 in the lanes
  tp : Nat      -- 2^41 in the lanes
  zb : Nat      -- the pack of the bias
  kf : Nat → Nat -- g above everything, less 2^22 in every lane
def cmOf (n : Nat) : Cm :=
  (fun r o u : Nat =>
    { m0 := Nat.mul 4294967295 r
      a0 := Nat.shiftLeft (Nat.add (Nat.mul 64 u) (Nat.mul 2199023517696 (Nat.mul o r))) 1024
      ml := Nat.mul 8388607 (Nat.mul o (Nat.add r u))
      on := Nat.mul o r
      tp := Nat.mul 2199023255552 (Nat.mul o r)
      zb := Nat.mul 4194304 (Nat.mul (repS 32 30) r)
      kf := fun g => Nat.sub (Nat.mul g u) (Nat.mul 4194304 (Nat.mul o r)) }) (repS 1024 n) (repS 42 24) (Nat.shiftLeft 1 (Nat.mul 1024 n))

/- ### 3. The test, a turn slow and its digits fast -/

section

variable (C : Cm)

def rowN (Z : Nat) (T : List Tn) : Nat := accT Z (mapL (teN C.m0) T) (accT C.zb (mapL (teN C.m0) (mapL flipT T)) C.a0)
/-- The row cut by `2^19` to the nearest integer, signed, `g` above everything. -/
def cutN (g x : Nat) : Nat := Nat.add (Nat.land (Nat.shiftRight x 1043) C.ml) (C.kf g)
def okN (x : Nat) : Bool := Nat.beq (Nat.land x C.tp) 0
def ok2N (A B : Nat) : Bool := andB (okN C (Nat.add A B)) (okN C (Nat.sub A B))
def ok4N (S2 S1 T2 T1 : Nat) : Bool := andB (ok2N C (Nat.add S2 S1) (Nat.add T2 T1)) (ok2N C (Nat.sub S2 S1) (Nat.sub T2 T1))

/-- All 24 positions `x`; `R` the row `p = 0` times `tt` with the constant of the test. -/
def xOKN (R R1 R2 R3 I1 I2 I3 : Nat) : Bool :=
  andB (ok2N C (Nat.add R (Nat.mul 32312 R2)) (Nat.add (Nat.mul 32312 R1) (Nat.mul 32312 R3)))
  (andB (ok2N C (Nat.sub R (Nat.mul 32312 R2)) (Nat.sub (Nat.mul 32312 I1) (Nat.mul 32312 I3)))
  (andB (ok4N C (Nat.add R (Nat.mul 27983 R2)) (Nat.add (Nat.mul 31211 R1) (Nat.mul 22848 R3)) (Nat.mul 16156 I2) (Nat.add (Nat.mul 8363 I1) (Nat.mul 22848 I3)))
  (andB (ok4N C (Nat.add R (Nat.mul 16156 R2)) (Nat.mul 27983 R1) (Nat.mul 27983 I2) (Nat.add (Nat.mul 16156 I1) (Nat.mul 32312 I3)))
  (andB (ok4N C R (Nat.sub (Nat.mul 22848 R1) (Nat.mul 22848 R3)) (Nat.mul 32312 I2) (Nat.add (Nat.mul 22848 I1) (Nat.mul 22848 I3)))
  (andB (ok4N C (Nat.sub R (Nat.mul 16156 R2)) (Nat.sub (Nat.mul 16156 R1) (Nat.mul 32312 R3)) (Nat.mul 27983 I2) (Nat.mul 27983 I1))
    (ok4N C (Nat.sub R (Nat.mul 27983 R2)) (Nat.sub (Nat.mul 8363 R1) (Nat.mul 22848 R3)) (Nat.mul 16156 I2) (Nat.sub (Nat.mul 31211 I1) (Nat.mul 22848 I3))))))))

def rN (gs : List (List PairCert.Wave)) (Z : Nat) (im : Bool) (p st g : Nat) : Nat := cutN C g (rowN C Z (tNG im (nthL List.nil gs p) st))

end

/-- The constant of the test in the lanes: `2^41 - (θ - tt·a)/2^19` and the rounding. -/
def c0N (a θ : Nat) : Nat := Nat.shiftRight (Nat.sub (Nat.add 1152921547001036800 (Nat.mul 32312 a)) θ) 19

/-- **The test** on a pack with the turn slow: `Σ_σ Re(E_σ(O) z_σ(t)) + tt·a ≤ θ` at all positions and turns. -/
def posG (n : Nat) (gs : List (List PairCert.Wave)) (Z a θ : Nat) : Bool :=
  (fun (C : Cm) (c0 s1 s2 s3 : Nat) =>
      andB (andB (Nat.ble 1099511627776 c0) (Nat.ble c0 3298534883328))
        (xOKN C (Nat.add (Nat.mul 32312 (rN C gs Z false 0 0 64)) (Nat.mul c0 C.on)) (rN C gs Z false 1 s1 4) (rN C gs Z false 2 s2 16) (rN C gs Z false 3 s3 1)
          (rN C gs Z true 1 s1 4) (rN C gs Z true 2 s2 16) (rN C gs Z true 3 s3 1)))
    (cmOf n) (c0N a θ) (lenL (nthL List.nil gs 0)) (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1)))
    (Nat.add (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))) (lenL (nthL List.nil gs 2)))

/-- One check for each table of waves: at most 8 waves in a group, 15 in all, none for `p = 4`, every `|q| ≤ 3`, and no sum over `q` of the scalars reaches `2^18`. -/
def rowsN (gs : List (List PairCert.Wave)) : Bool :=
  andB (andB (Nat.beq (lenL gs) 5) (andB (Nat.beq (lenL (nthL List.nil gs 4)) 0)
      (Nat.ble (Nat.add (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))) (Nat.add (lenL (nthL List.nil gs 2)) (lenL (nthL List.nil gs 3)))) 15)))
    (allL (fun p : Nat => andB (andB (Nat.ble (lenL (nthL List.nil gs p)) 8) (allL (fun w : PairCert.Wave => Nat.ble w.q 3) (nthL List.nil gs p)))
      (allL (fun y : Nat => Nat.ble (sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q y).v (sinF false w.q y).v) (nthL List.nil gs p))) 262143) (iota 0 24))) (iota 0 4))

/- ### 4. The change of order -/

/-- Of `16 n` lanes of 64 bits those whose number is at least `q` modulo `2 q`. -/
def bitM (n q : Nat) : Nat :=
  Nat.mul (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 q)) 1) (Nat.mul 64 q)) (repS (Nat.mul 128 q) (Nat.div (Nat.mul 8 n) q))

/-- One swap: the bit `i` of `w` against the bit `i` of `b`, lanes `w n + 16 a + b`. `m0` the lanes that stay, `up` and `dn` those that move, `d` how far. -/
structure Sw where
  m0 : Nat
  up : Nat
  dn : Nat
  d : Nat
def swOf (n p : Nat) : Sw :=
  (fun full W B : Nat => (fun up dn : Nat => Sw.mk (Nat.sub (Nat.sub full up) dn) up dn (Nat.mul 64 (Nat.mul p (Nat.sub n 1))))
      (Nat.land (Nat.sub full W) B) (Nat.land W (Nat.sub full B)))
    (Nat.sub (Nat.shiftLeft 1 (Nat.mul 1024 n)) 1) (bitM n (Nat.mul n p)) (bitM n p)
def swap1 (S : Sw) (x : Nat) : Nat := Nat.add (Nat.add (Nat.land x S.m0) (Nat.shiftLeft (Nat.land x S.up) S.d)) (Nat.shiftRight (Nat.land x S.dn) S.d)

/-- The imaginary half (15 slots above 15) under the real one: every lane then holds both parts of a digit, 32 bits each. -/
def foldG (n Z : Nat) : Nat :=
  Nat.add (Nat.land Z (Nat.sub (Nat.shiftLeft 1 (Nat.mul 960 n)) 1)) (Nat.shiftLeft (Nat.shiftRight Z (Nat.mul 960 n)) 32)
def convG (n Z : Nat) : Nat := swap1 (swOf n 8) (swap1 (swOf n 4) (swap1 (swOf n 2) (swap1 (swOf n 1) (foldG n Z))))

/-- **The test on S02's packs**, 15 waves, `16 ∣ n`. -/
def posGL (n : Nat) (gs : List (List PairCert.Wave)) (Z a θ : Nat) : Bool := posG n gs (convG n Z) a θ

end E99Hoop.Slim.W4
