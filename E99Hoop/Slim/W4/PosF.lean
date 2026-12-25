module

public import E99Hoop.Slim.S02.LevS

@[expose] public section

/-!
# A faster test of one recipe at all positions and turns: the kernel function

What `Lev.posOK` (S02) tests, `Σ_σ Re(E_σ(O) z_σ(t)) + tt·a ≤ θ` at `24 x 24` positions and `n` turns, with fewer and smaller numbers. After S18's test
(the pack turned round, one product with a many-limb number for many positions, signed lanes with a guard on top), in a simpler form:

* the input `Z` holds the 30 digits of a turn side by side: digit `k` (wave `w`: real part `k = 2w`, imaginary part `2w + 1`) of the turn `j` at the bit `960 j + 32 k`, bias `2^21`;
* a land picks one digit at all turns; ONE product with the number `Σ_(y<24) c_y 2^(40 y)` (signed scalars, 15 limbs) gives its share at all 24 positions `y`, lanes of 40 bits;
* the seven sums over `q` (real and imaginary parts for `p = 1, 2, 3`, the real one for `p = 0`) are cut by `2^18`; the scalars are S02's (`tt = 32312`), so nothing else is rounded;
* four positions `x` from eight additions, by the mirror and the parity in `x`.

Only `Nat` with the operations the kernel runs on big numbers, and recursors.
-/

set_option autoImplicit false

namespace E99Hoop.Slim.W4

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 (lenL)
open E99Hoop.Slim.S02.Lev

/-- `32312 cos(15° k)`, rounded. -/
def cT : List SI := [⟨false, 32312⟩, ⟨false, 31211⟩, ⟨false, 27983⟩, ⟨false, 22848⟩, ⟨false, 16156⟩, ⟨false, 8363⟩, ⟨false, 0⟩, ⟨true, 8363⟩, ⟨true, 16156⟩, ⟨true, 22848⟩,
  ⟨true, 27983⟩, ⟨true, 31211⟩, ⟨true, 32312⟩, ⟨true, 31211⟩, ⟨true, 27983⟩, ⟨true, 22848⟩, ⟨true, 16156⟩, ⟨true, 8363⟩, ⟨false, 0⟩, ⟨false, 8363⟩, ⟨false, 16156⟩, ⟨false, 22848⟩,
  ⟨false, 27983⟩, ⟨false, 31211⟩]
/-- `32312 sin(15° k)`, rounded. -/
def sT : List SI := [⟨false, 0⟩, ⟨false, 8363⟩, ⟨false, 16156⟩, ⟨false, 22848⟩, ⟨false, 27983⟩, ⟨false, 31211⟩, ⟨false, 32312⟩, ⟨false, 31211⟩, ⟨false, 27983⟩, ⟨false, 22848⟩,
  ⟨false, 16156⟩, ⟨false, 8363⟩, ⟨false, 0⟩, ⟨true, 8363⟩, ⟨true, 16156⟩, ⟨true, 22848⟩, ⟨true, 27983⟩, ⟨true, 31211⟩, ⟨true, 32312⟩, ⟨true, 31211⟩, ⟨true, 27983⟩, ⟨true, 22848⟩,
  ⟨true, 16156⟩, ⟨true, 8363⟩]

def notB (b : Bool) : Bool := @Bool.rec (fun _ => Bool) true false b
def negS (s : SI) : SI := SI.mk (notB s.ng) s.v
/-- The scalars of a wave at the position `y`; the sine with the sign turned for `b = true`. -/
def cosF (q y : Nat) : SI := nthL (SI.mk false 0) cT (Nat.mod (Nat.mul q y) 24)
def sinF (b : Bool) (q y : Nat) : SI :=
  (fun s : SI => @Bool.rec (fun _ => SI) s (negS s) b) (nthL (SI.mk false 0) sT (Nat.mod (Nat.mul q y) 24))

/-- A term of a sum over `q`: the slot of its digit, its scalars at the positions `y`. -/
structure Tb where
  k : Nat
  f : Nat → SI

/-- The two terms of the wave number `i`, for the real row (`im = false`) or the imaginary one. -/
def tW (im : Bool) (w : PairCert.Wave) (i : Nat) (t : List Tb) : List Tb :=
  @Bool.rec (fun _ => List Tb)
    (List.cons (Tb.mk (Nat.mul 2 i) (cosF w.q)) (List.cons (Tb.mk (Nat.succ (Nat.mul 2 i)) (sinF w.up w.q)) t))
    (List.cons (Tb.mk (Nat.succ (Nat.mul 2 i)) (cosF w.q)) (List.cons (Tb.mk (Nat.mul 2 i) (sinF (notB w.up) w.q)) t)) im
/-- The terms of a group of waves, `st` the number of its first wave. -/
def tG (im : Bool) (g : List PairCert.Wave) (st : Nat) : List Tb :=
  @List.rec PairCert.Wave (fun _ => Nat → List Tb) (fun _ => List.nil) (fun w _ ih i => tW im w i (ih (Nat.succ i))) g st

/-- The scalars of a term as one number, times `2^k`. -/
def posN (f : Nat → SI) : Nat := catL 40 (mapL (fun y : Nat => @Bool.rec (fun _ => Nat) (f y).v 0 (f y).ng) (iota 0 24))
def negN (f : Nat → SI) : Nat := catL 40 (mapL (fun y : Nat => @Bool.rec (fun _ => Nat) 0 (f y).v (f y).ng) (iota 0 24))
def numC (f : Nat → SI) (k : Nat) : SI :=
  (fun a b : Nat => @Bool.rec (fun _ => SI) (SI.mk true (Nat.shiftLeft (Nat.sub b a) k)) (SI.mk false (Nat.shiftLeft (Nat.sub a b) k)) (Nat.ble b a)) (posN f) (negN f)

/-- A term for the kernel: the mask of its slot, its multiplier; both together shift by one turn. -/
structure Te where
  m : Nat
  c : SI
def teOf (m0 : Nat) (t : Tb) : Te := Te.mk (Nat.shiftLeft m0 (Nat.mul 32 t.k)) (numC t.f (Nat.sub 960 (Nat.mul 32 t.k)))

/-- `acc + c·(Z land m)`; nothing is done for `c = 0`. -/
def stepT (Z : Nat) (t : Te) (acc : Nat) : Nat :=
  @Nat.rec (fun _ => Nat) acc (fun _ _ => @Bool.rec (fun _ => Nat) (Nat.add acc (Nat.mul (Nat.land Z t.m) t.c.v)) (Nat.sub acc (Nat.mul (Nat.land Z t.m) t.c.v)) t.c.ng) t.c.v
def accT (Z : Nat) (T : List Te) (acc : Nat) : Nat := @List.rec Te (fun _ => Nat → Nat) (fun acc => acc) (fun t _ ih acc => ih (stepT Z t acc)) T acc

/-- The numbers for `n` turns. -/
structure Cn where
  m0 : Nat      -- 2^32 - 1 at the bottom of every turn
  a0 : Nat      -- 64 above everything, 2^39 + 2^17 in every lane, all one turn higher
  ml : Nat      -- 2^22 - 1 in the 24 n lanes and one more
  on : Nat      -- 1 in the 24 n lanes
  tp : Nat      -- 2^39 in the 24 n lanes
  zb : Nat      -- the pack of the bias
  kf : Nat → Nat -- g above everything, less 2^21 in every lane
def cnOf (n : Nat) : Cn :=
  (fun r on u : Nat =>
    { m0 := Nat.mul 4294967295 r
      a0 := Nat.shiftLeft (Nat.add (Nat.mul 64 u) (Nat.mul 549755944960 on)) 960
      ml := Nat.mul 4194303 (repS 40 (Nat.succ (Nat.mul 24 n)))
      on := on
      tp := Nat.mul 549755813888 on
      zb := Nat.mul 2097152 (repS 32 (Nat.mul 30 n))
      kf := fun g => Nat.sub (Nat.mul g u) (Nat.mul 2097152 on) }) (repS 960 n) (repS 40 (Nat.mul 24 n)) (Nat.shiftLeft 1 (Nat.mul 960 n))

variable (C : Cn)

def negT (t : Tb) : Tb := Tb.mk t.k (fun y : Nat => negS (t.f y))
/-- A sum over `q` at all positions `y` and turns, with its bias `2^39 + 2^17`. -/
def rowT (Z : Nat) (T : List Tb) : Nat := accT Z (mapL (teOf C.m0) T) (accT C.zb (mapL (teOf C.m0) (mapL negT T)) C.a0)
/-- The row cut by `2^18` to the nearest integer, signed, `g` above everything. -/
def cutT (g x : Nat) : Nat := Nat.add (Nat.land (Nat.shiftRight x 978) C.ml) (C.kf g)

def okT (x : Nat) : Bool := Nat.beq (Nat.land x C.tp) 0
def ok2 (A B : Nat) : Bool := andB (okT C (Nat.add A B)) (okT C (Nat.sub A B))
/-- The positions `x`, `24 - x`, `x + 12`, `12 - x` from the four sums (`p` even or odd, cosine or sine). -/
def ok4 (S2 S1 T2 T1 : Nat) : Bool := andB (ok2 C (Nat.add S2 S1) (Nat.add T2 T1)) (ok2 C (Nat.sub S2 S1) (Nat.sub T2 T1))

/-- All 24 positions `x`; `R` the row `p = 0` times `tt` with the constant of the test. -/
def xOK (R R1 R2 R3 I1 I2 I3 : Nat) : Bool :=
  andB (ok2 C (Nat.add R (Nat.mul 32312 R2)) (Nat.add (Nat.mul 32312 R1) (Nat.mul 32312 R3)))
  (andB (ok2 C (Nat.sub R (Nat.mul 32312 R2)) (Nat.sub (Nat.mul 32312 I1) (Nat.mul 32312 I3)))
  (andB (ok4 C (Nat.add R (Nat.mul 27983 R2)) (Nat.add (Nat.mul 31211 R1) (Nat.mul 22848 R3)) (Nat.mul 16156 I2) (Nat.add (Nat.mul 8363 I1) (Nat.mul 22848 I3)))
  (andB (ok4 C (Nat.add R (Nat.mul 16156 R2)) (Nat.mul 27983 R1) (Nat.mul 27983 I2) (Nat.add (Nat.mul 16156 I1) (Nat.mul 32312 I3)))
  (andB (ok4 C R (Nat.sub (Nat.mul 22848 R1) (Nat.mul 22848 R3)) (Nat.mul 32312 I2) (Nat.add (Nat.mul 22848 I1) (Nat.mul 22848 I3)))
  (andB (ok4 C (Nat.sub R (Nat.mul 16156 R2)) (Nat.sub (Nat.mul 16156 R1) (Nat.mul 32312 R3)) (Nat.mul 27983 I2) (Nat.mul 27983 I1))
    (ok4 C (Nat.sub R (Nat.mul 27983 R2)) (Nat.sub (Nat.mul 8363 R1) (Nat.mul 22848 R3)) (Nat.mul 16156 I2) (Nat.sub (Nat.mul 31211 I1) (Nat.mul 22848 I3))))))))

/-- The constant of the test in the lanes: `2^39 - (θ - tt·a)/2^18` and the rounding. -/
def c0Of (a θ : Nat) : Nat := Nat.shiftRight (Nat.sub (Nat.add 144115209272950784 (Nat.mul 32312 a)) θ) 18

/-- The row of a group of waves. -/
def rG (gs : List (List PairCert.Wave)) (Z : Nat) (im : Bool) (p st g : Nat) : Nat := cutT C g (rowT C Z (tG im (nthL List.nil gs p) st))

/-- **The test**: `Σ_σ Re(E_σ(O) z_σ(t)) + tt·a ≤ θ` at all positions and turns. -/
def posT (n : Nat) (gs : List (List PairCert.Wave)) (Z a θ : Nat) : Bool :=
  (fun (C : Cn) (c0 s1 s2 s3 : Nat) =>
      andB (andB (Nat.ble 412316860416 c0) (Nat.ble c0 687194767360))
        (xOK C (Nat.add (Nat.mul 32312 (rG C gs Z false 0 0 64)) (Nat.mul c0 C.on)) (rG C gs Z false 1 s1 4) (rG C gs Z false 2 s2 16) (rG C gs Z false 3 s3 1)
          (rG C gs Z true 1 s1 4) (rG C gs Z true 2 s2 16) (rG C gs Z true 3 s3 1)))
    (cnOf n) (c0Of a θ) (lenL (nthL List.nil gs 0)) (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1)))
    (Nat.add (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))) (lenL (nthL List.nil gs 2)))

/-- One check for each table of waves: at most 8 waves in a group, 15 in all, none for `p = 4`, and no sum over `q` reaches `2^39 - 2^17`. -/
def rowsOK (gs : List (List PairCert.Wave)) : Bool :=
  andB (andB (Nat.beq (lenL gs) 5) (andB (Nat.beq (lenL (nthL List.nil gs 4)) 0)
      (Nat.ble (Nat.add (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))) (Nat.add (lenL (nthL List.nil gs 2)) (lenL (nthL List.nil gs 3)))) 15)))
    (allL (fun p : Nat => andB (Nat.ble (lenL (nthL List.nil gs p)) 8)
      (allL (fun y : Nat => Nat.ble (sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q y).v (sinF false w.q y).v) (nthL List.nil gs p))) 262143) (iota 0 24))) (iota 0 4))

end E99Hoop.Slim.W4
