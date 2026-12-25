module

public import E99Hoop.Cert.RealsKernel

@[expose] public section

/-!
# The third kernel function: the tree of a slab (push PAIRCERT, task J)

Definitions only; a slab file imports no more than this. What it proves: `TreeCheck.lean`.

`slabOK K w gl t a₀ a₁ u₀ u₁ v₀ v₁`: the tree `t` covers the box with leaves whose corners are shapes of the groups `gl` with margins at least the loss of the leaf.
Losses are upper bounds in units of `2^-60`, computed at the scale `D = 2^100` from the cosines and sines of `RealsKernel.lean`; the same integers in Python: `cert/hj/losses.py`.
-/

set_option autoImplicit false

namespace E99Hoop.PairCert

/- ### Upper bounds at the scale `2^100` -/

/-- Constants of a table in thousandths: `s0`, `l0`, `g2`, `g4` of `StepConst`, `d0 = 2 s0 - 4 a11`; `tip`: `boundTip` in millionths. -/
structure LConst where
  s0 : Nat
  l0 : Nat
  g2 : Nat
  g4 : Nat
  d0 : Nat
  a11 : Nat
  a02 : Nat
  a01 : Nat
  tip : Nat

def lR : LConst := ⟨22797, 4532, 69114, 35834962, 22074, 5880, 8890, 1407, 43974100⟩
def lA : LConst := ⟨22950, 4624, 67680, 33281086, 24120, 5445, 10660, 1540, 44836900⟩

/-- `f x`, but `x` is evaluated first: the kernel then puts a numeral into `f`, not a term. (`f` stands once: two copies would double at every nested use.) -/
def letN {β : Type} (x : Nat) (f : Nat → β) : β := @Nat.rec (fun _ => (Nat → β) → β) (fun g => g 0) (fun k _ g => g (Nat.succ k)) x f

/-- `2^100` -/
def DD : Nat := Nat.pow 2 100
/-- A number of the scale `2^160` with an error of at most 1024 units, from above and from below. -/
def upN (v : Nat) : Nat := Nat.succ (Nat.shiftRight (Nat.add v 1024) 60)
def loN (v : Nat) : Nat := Nat.shiftRight (Nat.sub v 1024) 60
/-- Product, multiple by `c/d`, quotient, rounded up. -/
def mulN (x y : Nat) : Nat := Nat.succ (Nat.shiftRight (Nat.mul x y) 100)
def cmN (c d x : Nat) : Nat := Nat.succ (Nat.div (Nat.mul c x) d)
def divN (x y : Nat) : Nat := Nat.succ (Nat.div (Nat.shiftLeft x 100) y)
/-- One step of Heron's rule, never below the root. -/
def heron (Z y : Nat) : Nat := Nat.succ (Nat.div (Nat.add y (Nat.div Z y)) 2)
def ifN (b : Bool) (x y : Nat) : Nat := @Bool.rec (fun _ => Nat) y x b
/-- A first guess of the root, right to a factor 2 for `2^-20 ≤ X/2^100 ≤ 2^8` (`Nat.log2` is slow in the kernel). -/
def guess (X : Nat) : Nat :=
  ifN (Nat.ble (Nat.pow 2 96) X) (ifN (Nat.ble (Nat.pow 2 100) X) (ifN (Nat.ble (Nat.pow 2 104) X) (Nat.pow 2 103) (Nat.pow 2 101)) (Nat.pow 2 99))
    (ifN (Nat.ble (Nat.pow 2 92) X) (Nat.pow 2 97) (ifN (Nat.ble (Nat.pow 2 88) X) (Nat.pow 2 95) (ifN (Nat.ble (Nat.pow 2 84) X) (Nat.pow 2 93) (Nat.pow 2 91))))
/-- At least `√(X·2^100)`. -/
def rtN (X : Nat) : Nat :=
  letN X (fun X : Nat => letN (Nat.shiftLeft X 100) (fun Z : Nat => letN (heron Z (guess X)) (fun y : Nat => letN (heron Z y) (fun y : Nat =>
    letN (heron Z y) (fun y : Nat => letN (heron Z y) (fun y : Nat => letN (heron Z y) (fun y : Nat => heron Z y)))))))
/-- `1/√X` from above. -/
def isqN (X : Nat) : Nat := divN (rtN X) X
/-- `1 - c²` from below. -/
def cosq (c : Nat) : Nat := Nat.sub DD (mulN c c)
def maxN (x y : Nat) : Nat := ifN (Nat.ble x y) y x
def minN (x y : Nat) : Nat := ifN (Nat.ble x y) x y

/-- `sin α` from below, `α = 30° + a`. -/
def saN (a : Nat) : Nat := loN (Cs.s (csU (Nat.add 1048576 a)))
/-- `R·x = x/(2 sin α)` from above. -/
def ovN (sL x : Nat) : Nat := Nat.succ (Nat.div (Nat.shiftLeft x 99) sL)
/-- `R` from above. -/
def RN (a : Nat) : Nat := ovN (saN a) DD

variable (K : LConst)

/-- `boundB` for `α = 30° + a`; asks for `a = 0` or `cosq (RN a) ≥ 1`. -/
def bB (a : Nat) : Nat :=
  letN (RN a) (fun R : Nat => letN (mulN R R) (fun R2 : Nat =>
    Nat.add (Nat.add (Nat.add (cmN (Nat.mul 8 K.s0) 1000 DD)
        (Nat.mul 2 (ifN (Nat.beq a 0) 0 (Nat.sub (cmN K.l0 1000 (isqN (cosq R))) (Nat.div (Nat.mul K.d0 DD) 1000)))))
      (cmN (Nat.mul 8 K.a02) 1000 R2)) (cmN (Nat.mul 8 K.a01) 1000 R)))

/-- `sideCost` -/
def sC (c H k c' H' k' : Nat) : Nat :=
  letN (cosq c) (fun X : Nat => letN (mulN H' H') (fun h2 : Nat => letN (divN (mulN H H) X) (fun e : Nat => letN (Nat.add (mulN c' c') h2) (fun V : Nat =>
    letN (maxN c' k') (fun M : Nat => letN (Nat.mul 2 (Nat.add DD e)) (fun P : Nat =>
    Nat.add (Nat.add (Nat.add (Nat.add (cmN K.s0 1000 P) (cmN (Nat.mul 8 K.a02) 1000 V))
        (cmN (Nat.mul 4 K.a11) 1000 (rtN (mulN P (Nat.succ (Nat.add (Nat.mul 2 V) (Nat.div P 4)))))))
      (cmN K.l0 1000 (mulN (Nat.add k (mulN c e)) (isqN X)))) (cmN (Nat.mul 4 K.a01) 1000 (rtN (Nat.add (mulN M M) (Nat.mul 4 h2))))))))))

/-- `longCost` -/
def lC (c P Q : Nat) : Nat :=
  letN (cosq c) (fun X : Nat => letN (mulN P P) (fun p2 : Nat =>
    letN (Nat.add (cmN (Nat.mul 36 (Nat.add K.g4 K.g2)) 100000 p2) (cmN (Nat.mul 103 K.g2) 100000 Q)) (fun near : Nat =>
      @Bool.rec (fun _ => Nat) near
        (letN (divN p2 X) (fun e : Nat => letN (Nat.add (cmN K.g2 1000 e) (cmN K.l0 1000 (mulN (Nat.add Q (mulN c e)) (isqN X)))) (fun far : Nat => minN near far))) (Nat.ble 1 X))))

/-- `sin x` from above, `x ≤ 180°`; `max 0 (cos x)` and `max 0 (-cos x)` from above. -/
def sU (x : Nat) : Nat := upN (sinU x)
def cU (x : Nat) : Nat := ifN (Nat.ble x 3145728) (upN (Cs.c (csU x))) 0
def cM (x : Nat) : Nat := ifN (Nat.ble x 3145728) 0 (upN (Cs.c (csU (Nat.sub 6291456 x))))

/-- The parts of `boundA`: the cost of the longest side, then the rest. -/
def bA1 (sL C0 R R2 R3 ss a₀ x s0 f0 f1 : Nat) : Nat :=
  letN (ifN (andB (Nat.ble f0 3145728) (Nat.ble 3145728 f1)) R (ovN sL (maxN (sU f0) (sU f1)))) (fun c3 : Nat =>
    letN (Nat.add (ifN (Nat.ble x 3145728) (sU x) DD) (mulN (mulN (Nat.mul 2 R2) C0) ss)) (fun P : Nat =>
      letN (mulN (mulN (Nat.mul 4 R3) (Nat.add DD (mulN C0 C0))) ss) (fun q : Nat =>
        letN (maxN (cU (Nat.add (Nat.add 1048576 a₀) s0)) (ifN (Nat.ble x 3145728) (Nat.sub q (loN (Cs.c (csU x)))) (Nat.add q (cM x)))) (fun Q : Nat => lC K c3 P Q))))

def bA2 (C0 R2 R3 c1 c2 su sv nc : Nat) : Nat :=
  letN (mulN (Nat.mul 2 R2) su) (fun H1 : Nat => letN (mulN (Nat.mul 2 R2) sv) (fun H2 : Nat =>
    letN (mulN (mulN (Nat.mul 8 R3) C0) su) (fun k1 : Nat => letN (mulN (mulN (Nat.mul 8 R3) C0) sv) (fun k2 : Nat =>
      Nat.add (Nat.add (sC K c1 H1 k1 c2 H2 k2) (sC K c2 H2 k2 c1 H1 k1))
        (Nat.add (Nat.mul 2 (Nat.add (Nat.add (mulN k1 c2) (Nat.mul 2 (mulN H1 H2))) (mulN c1 k2)))
          (mulN (Nat.mul 8 (Nat.add (mulN H1 c2) (mulN c1 H2))) nc))))))

/-- `boundA` on the box; asks for `cosq` of the two `ovN sL (sU …) ≥ 1`. -/
def bA (a₀ a₁ u₀ u₁ v₀ v₁ : Nat) : Nat :=
  letN (saN a₀) (fun sL : Nat => letN (cU (Nat.add 1048576 a₀)) (fun C0 : Nat => letN (Nat.add u₁ v₁) (fun s1 : Nat => letN (RN a₀) (fun R : Nat =>
    letN (mulN R R) (fun R2 : Nat => letN (mulN R2 R) (fun R3 : Nat =>
      Nat.add
        (letN (sU s1) (fun ss : Nat => letN (Nat.add (Nat.add 1048576 a₁) s1) (fun x : Nat => letN (Nat.add u₀ v₀) (fun s0 : Nat =>
          letN (Nat.add (Nat.add 2097152 (Nat.mul 2 a₀)) s0) (fun f0 : Nat => letN (Nat.add (Nat.add 2097152 (Nat.mul 2 a₀)) s1) (fun f1 : Nat =>
            bA1 K sL C0 R R2 R3 ss a₀ x s0 f0 f1))))))
        (letN (ovN sL (sU (Nat.add (Nat.add 1048576 a₀) u₁))) (fun c1 : Nat => letN (ovN sL (sU (Nat.add (Nat.add 1048576 a₀) v₁))) (fun c2 : Nat =>
          letN (sU u₁) (fun su : Nat => letN (sU v₁) (fun sv : Nat => letN (cM (Nat.add (Nat.add 2097152 (Nat.mul 2 a₁)) s1)) (fun nc : Nat =>
            bA2 K C0 R2 R3 c1 c2 su sv nc))))))))))))

/-- `2^60·(ang x)²/8·M`; the long numeral is `2^100 π²`, with 3.14159265358979323847 for `π`, rounded up. -/
def sqN (x M : Nat) : Nat := Nat.succ (Nat.div (Nat.mul (Nat.mul (Nat.mul x x) 12511209943056100012309160619613) M) (Nat.mul 288 (Nat.pow 2 180)))

def faceN (a₀ a₁ : Nat) : Nat := maxN (bB K a₀) (bB K a₁)

/-- What the bounds ask for: no division by zero, no root of zero. -/
def guardN (a₀ a₁ u₁ v₁ : Nat) : Bool :=
  andB (andB (orB (Nat.beq a₀ 0) (Nat.ble 1 (cosq (RN a₀)))) (Nat.ble 1 (cosq (RN a₁))))
    (andB (Nat.ble 1 (cosq (ovN (saN a₀) (sU (Nat.add (Nat.add 1048576 a₀) u₁))))) (Nat.ble 1 (cosq (ovN (saN a₀) (sU (Nat.add (Nat.add 1048576 a₀) v₁))))))

/- ### The shapes in a search tree -/

noncomputable section

/-- `h`: a hash of `(a, u, v)`; `m`: the margin. -/
inductive Bst where
  | nil : Bst
  | node (h a u v m : Nat) (l r : Bst) : Bst

def hashN (a u v : Nat) : Nat := Nat.mod (Nat.mul (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 21) u) 21) v) 1583458089876325171) 2305843009213693951

def insB (h a u v m : Nat) (t : Bst) : Bst :=
  @Bst.rec (fun _ => Bst) (Bst.node h a u v m Bst.nil Bst.nil)
    (fun h' a' u' v' m' l r il ir => @Bool.rec (fun _ => Bst) (Bst.node h' a' u' v' m' l ir) (Bst.node h' a' u' v' m' il r) (Nat.ble h h')) t

/-- There is a shape `(a, u, v)` with a margin of at least `m`. -/
def findB (t : Bst) (h a u v m : Nat) : Bool :=
  @Bst.rec (fun _ => Bool) false
    (fun h' a' u' v' m' _ _ il ir => @Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) ir il (Nat.ble h h'))
      (orB (andB (andB (Nat.beq a a') (Nat.beq u u')) (andB (Nat.beq v v') (Nat.ble m m'))) il) (Nat.beq h h')) t

def hasB (t : Bst) (a u v m : Nat) : Bool := letN (hashN a u v) (fun h : Nat => findB t h a u v m)

/-- A group with its margins. -/
structure GM where
  g : Group
  ms : List Nat

def insShapes (a : Nat) (l : List Shape) (ms : List Nat) (t : Bst) : Bst :=
  @List.rec Shape (fun _ => List Nat → Bst) (fun _ => t)
    (fun s _ ih ms => @List.rec Nat (fun _ => Bst) t (fun m r _ => letN (hashN a s.b1 s.b2) (fun h : Nat => insB h a s.b1 s.b2 m (ih r))) ms) l ms

def insGroups (l : List GM) : Bst := @List.rec GM (fun _ => Bst) Bst.nil (fun p _ ih => insShapes p.g.a p.g.shapes p.ms ih) l

/- ### The tree of cuts -/

/-- `out`, `tip`, `leaf`, `zero` as in `Tree`; cuts in the middle and at a number. -/
inductive CT where
  | o : CT
  | t : CT
  | l : CT
  | z : CT
  | a (l r : CT) : CT
  | u (l r : CT) : CT
  | v (l r : CT) : CT
  | xa (x : Nat) (l r : CT) : CT
  | xu (x : Nat) (l r : CT) : CT
  | xv (x : Nat) (l r : CT) : CT

def outB (a₀ u₀ v₀ v₁ : Nat) : Bool :=
  orB (andB (Nat.ble 1 u₀) (Nat.ble v₁ u₀)) (andB (Nat.ble 1 v₀) (Nat.ble 3145728 (Nat.add (Nat.add (Nat.mul 3 a₀) u₀) (Nat.mul 2 v₀))))

def insideB (a₀ a₁ u₀ u₁ v₀ v₁ : Nat) : Bool :=
  andB (andB (Nat.ble (Nat.succ a₀) a₁) (andB (Nat.ble (Nat.succ u₀) u₁) (Nat.ble (Nat.succ v₀) v₁)))
    (andB (Nat.ble (Nat.add (Nat.add (Nat.mul 3 a₁) u₁) v₁) 3145728) (andB (Nat.ble (Nat.succ (Nat.add a₀ u₁)) 2097152) (Nat.ble (Nat.succ (Nat.add a₀ v₁)) 2097152)))

/-- `f`: the three losses. -/
def withLoss (a₀ a₁ u₀ u₁ v₀ v₁ : Nat) (f : Nat → Nat → Nat → Bool) : Bool :=
  andB (andB (insideB a₀ a₁ u₀ u₁ v₀ v₁) (guardN a₀ a₁ u₁ v₁))
    (letN (faceN K a₀ a₁) (fun F : Nat => letN (sqN (Nat.sub a₁ a₀) (bA K a₀ a₁ u₀ u₁ v₀ v₁)) (fun A : Nat =>
      letN (sqN (Nat.sub u₁ u₀) F) (fun U : Nat => letN (sqN (Nat.sub v₁ v₀) F) (fun V : Nat => f A U V)))))

def leafB (S : Bst) (a₀ a₁ u₀ u₁ v₀ v₁ : Nat) : Bool :=
  withLoss K a₀ a₁ u₀ u₁ v₀ v₁ (fun A U V : Nat => letN (Nat.add (Nat.add A U) V) (fun m : Nat =>
    andB (andB (andB (hasB S a₀ u₀ v₀ m) (hasB S a₀ u₀ v₁ m)) (andB (hasB S a₀ u₁ v₀ m) (hasB S a₀ u₁ v₁ m)))
      (andB (andB (hasB S a₁ u₀ v₀ m) (hasB S a₁ u₀ v₁ m)) (andB (hasB S a₁ u₁ v₀ m) (hasB S a₁ u₁ v₁ m)))))

def zeroB (S : Bst) (a₀ a₁ u₀ u₁ v₀ v₁ : Nat) : Bool :=
  andB (andB (Nat.beq a₀ 0) (andB (Nat.beq u₀ 0) (Nat.beq v₀ 0)))
    (withLoss K a₀ a₁ u₀ u₁ v₀ v₁ (fun A U V : Nat =>
      andB (andB (hasB S a₁ 0 0 (Nat.mul 4 A)) (andB (hasB S 0 u₁ 0 (Nat.mul 4 U)) (hasB S 0 0 v₁ (Nat.mul 4 V))))
        (andB (andB (hasB S a₁ u₁ 0 (Nat.mul 4 (Nat.add A U))) (hasB S a₁ 0 v₁ (Nat.mul 4 (Nat.add A V))))
          (andB (hasB S 0 u₁ v₁ (Nat.mul 4 (Nat.add U V))) (hasB S a₁ u₁ v₁ (Nat.mul 4 (Nat.add (Nat.add A U) V)))))))

def treeB (w : Nat) (S : Bst) (T : CT) : Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  @CT.rec (fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (fun a₀ _ u₀ _ v₀ v₁ => outB a₀ u₀ v₀ v₁) (fun a₀ _ _ _ _ _ => Nat.ble 1048576 (Nat.add a₀ w)) (leafB K S) (zeroB K S)
    (fun _ _ il ir a₀ a₁ u₀ u₁ v₀ v₁ => letN (Nat.div (Nat.add a₀ a₁) 2) (fun x : Nat => andB (il a₀ x u₀ u₁ v₀ v₁) (ir x a₁ u₀ u₁ v₀ v₁)))
    (fun _ _ il ir a₀ a₁ u₀ u₁ v₀ v₁ => letN (Nat.div (Nat.add u₀ u₁) 2) (fun x : Nat => andB (il a₀ a₁ u₀ x v₀ v₁) (ir a₀ a₁ x u₁ v₀ v₁)))
    (fun _ _ il ir a₀ a₁ u₀ u₁ v₀ v₁ => letN (Nat.div (Nat.add v₀ v₁) 2) (fun x : Nat => andB (il a₀ a₁ u₀ u₁ v₀ x) (ir a₀ a₁ u₀ u₁ x v₁)))
    (fun x _ _ il ir a₀ a₁ u₀ u₁ v₀ v₁ => andB (il a₀ x u₀ u₁ v₀ v₁) (ir x a₁ u₀ u₁ v₀ v₁))
    (fun x _ _ il ir a₀ a₁ u₀ u₁ v₀ v₁ => andB (il a₀ a₁ u₀ x v₀ v₁) (ir a₀ a₁ x u₁ v₀ v₁))
    (fun x _ _ il ir a₀ a₁ u₀ u₁ v₀ v₁ => andB (il a₀ a₁ u₀ u₁ v₀ x) (ir a₀ a₁ u₀ u₁ x v₁)) T

/-- **The check of one slab** (or of any box). -/
def slabOK (w : Nat) (gl : List GM) (T : CT) (a₀ a₁ u₀ u₁ v₀ v₁ : Nat) : Bool := treeB K w (insGroups gl) T a₀ a₁ u₀ u₁ v₀ v₁

/-- `2^60·tipNeed` for the last level `3w`. -/
def tipN (w : Nat) : Nat :=
  Nat.succ (Nat.div (Nat.mul (Nat.mul (Nat.mul w w) 12511209943056100012309160619613) (Nat.add (Nat.mul 18 (cmN K.tip 1000000 DD)) (bB K (Nat.sub 1048576 w)))) (Nat.mul 144 (Nat.pow 2 180)))

/-- **The check of the unit triangle.** -/
def tipOK (w : Nat) (gl : List GM) : Bool :=
  andB (andB (Nat.ble 1 w) (andB (Nat.ble w 256) (Nat.ble 1 (cosq (RN (Nat.sub 1048576 w))))))
    (letN (Nat.sub 1048576 w) (fun a : Nat => letN (tipN K w) (fun m : Nat =>
      (fun S : Bst => andB (hasB S a 0 0 m) (andB (hasB S a 0 w m) (hasB S a w w m))) (insGroups gl))))

end

end E99Hoop.PairCert
