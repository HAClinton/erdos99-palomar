module

public import E99Hoop.Cert.TreeKernel
public import E99Hoop.Slim.S04.LevelStmt

@[expose] public section

/-!
# The numbers of a panel: the kernel function

Definitions only; what `panErrB` proves (`Pan.Err`): `PanNum.lean`.

Scale `2^100` (`Up`, `Lw` of `TreeLoss.lean`). A range of half arcs is cut into equal pieces (their number is the only hint); on a piece `co = R sin A` is bounded by its values at the
ends (by `R` when 90 degrees lie inside), `1 - ρ` by its value at the upper end, `1 + ρ` by its value at the lower end (`ρ` falls), and the fourth bound is
`k·co/s^7·|N|` with `N = 8 - 4q - 4q² - 9k - 6kq`, `q = co²`, `k = 1 - R²`.
-/

open E99Hoop.PairCert

set_option autoImplicit false

namespace E99Hoop.Slim.S04

noncomputable section

namespace Num_

/-- Product and quotient rounded down; `x/(2 sin)` rounded down, `sU` the sine from above. -/
def mulL (x y : Nat) : Nat := Nat.shiftRight (Nat.mul x y) 100
def divL (x y : Nat) : Nat := Nat.div (Nat.shiftLeft x 100) y
def unN (sU x : Nat) : Nat := Nat.div (Nat.shiftLeft x 99) sU
/-- The greater one of two numbers that are evaluated first. -/
def mxN (x y : Nat) : Nat := letN x (fun x : Nat => letN y (fun y : Nat => maxN x y))

/-- `1000·quart` from above; `275665/10^6 ≥ √3/(2π)`. -/
def quartN (cn : KConst) (T b2 b3 b4 Z1 Z2 Z3 Z4 : Nat) : Nat :=
  letN Z1 (fun Z1 : Nat => letN Z2 (fun Z2 : Nat => letN Z3 (fun Z3 : Nat => letN Z4 (fun Z4 : Nat =>
    letN (mulN T T) (fun t2 : Nat => letN (mulN Z1 Z1) (fun z2 : Nat =>
      Nat.add (Nat.add (Nat.add (Nat.add (Nat.add
        (Nat.mul cn.k40 (mulN t2 t2))
        (cmN 275665 1000000 (Nat.add (Nat.add (Nat.mul 6 (Nat.mul cn.k31 (mulN t2 b2)))
          (Nat.mul cn.k21 (Nat.add (Nat.mul 3 (mulN b2 b2)) (Nat.mul 4 (mulN T b3))))) (Nat.mul cn.k11 b4))))
        (Nat.mul 4 (mulN Z1 (Nat.add (Nat.add (Nat.mul cn.k31 (mulN t2 T)) (Nat.mul 3 (Nat.mul cn.k21 (mulN T b2)))) (Nat.mul cn.k11 b3)))))
        (Nat.mul 6 (Nat.add (mulN t2 (Nat.add (Nat.mul cn.k22 z2) (Nat.mul cn.k21 Z2))) (mulN b2 (Nat.add (Nat.mul cn.k12 z2) (Nat.mul cn.k11 Z2))))))
        (Nat.mul 4 (mulN T (Nat.add (Nat.add (Nat.mul cn.k13 (mulN z2 Z1)) (Nat.mul 3 (Nat.mul cn.k12 (mulN Z1 Z2)))) (Nat.mul cn.k11 Z3)))))
        (Nat.add (Nat.add (Nat.add (Nat.mul cn.k04 (mulN z2 z2)) (Nat.mul 6 (Nat.mul cn.k03 (mulN z2 Z2))))
          (Nat.mul cn.k02 (Nat.add (Nat.mul 3 (mulN Z2 Z2)) (Nat.mul 4 (mulN Z1 Z3))))) (Nat.mul cn.k01 Z4))))))))

/-- `ej2, ej3, ej4` from above, handed on. -/
def ejN (v b2 b3 b4 : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  letN (mulN v v) (fun v2 : Nat => letN (Nat.add v2 b2) (fun e2 : Nat => letN (Nat.add (mulN v (Nat.add v2 (Nat.mul 3 b2))) b3) (fun e3 : Nat =>
    letN (Nat.add (Nat.add (Nat.add (mulN v2 (Nat.add v2 (Nat.mul 6 b2))) (Nat.mul 3 (mulN b2 b2))) (Nat.mul 4 (mulN v b3))) b4) (fun e4 : Nat => f e2 e3 e4))))

/-- `2000·sideQ` from above. -/
def sideN (cn : KConst) (v w b2 b3 b4 : Nat) : Nat :=
  ejN v b2 b3 b4 (fun e2 e3 e4 : Nat => ejN w b2 b3 b4 (fun f2 f3 f4 : Nat =>
    Nat.add (Nat.add (Nat.add (quartN cn v b2 b3 b4 v e2 e3 e4) (quartN cn w b2 b3 b4 w f2 f3 f4))
      (quartN cn v b2 b3 b4 (Nat.add (Nat.mul 2 w) v) (Nat.add (Nat.mul 2 f2) e2) (Nat.add (Nat.mul 2 f3) e3) (Nat.add (Nat.mul 2 f4) e4)))
      (quartN cn w b2 b3 b4 (Nat.add (Nat.mul 2 v) w) (Nat.add (Nat.mul 2 e2) f2) (Nat.add (Nat.mul 2 e3) f3) (Nat.add (Nat.mul 2 e4) f4))))

/-- `4q + 4q² + 9k + 6kq`, from below and from above. -/
def polL (k q : Nat) : Nat := Nat.add (Nat.add (Nat.add (Nat.mul 4 q) (Nat.mul 4 (mulL q q))) (Nat.mul 9 k)) (Nat.mul 6 (mulL k q))
def polU (k q : Nat) : Nat := Nat.add (Nat.add (Nat.add (Nat.mul 4 q) (Nat.mul 4 (mulN q q))) (Nat.mul 9 k)) (Nat.mul 6 (mulN k q))

/-- `2000·sideD4` on a piece: `co` in `[cL, co]`, `|1 - ρ| ≤ v`, `|1 + ρ| ≤ w`, `1 - R²` in `[kL, kU]`. -/
def pieceN (cn : KConst) (kU kL co cL v w : Nat) : Nat :=
  letN (letN (cosq co) isqN) (fun i : Nat => letN (mulN co co) (fun qU : Nat => letN (mulL cL cL) (fun qL : Nat =>
    letN (mulN i i) (fun i2 : Nat => letN (mulN i2 i2) (fun i4 : Nat => letN (mulN (mulN kU co) (mulN i2 i)) (fun b2 : Nat =>
      letN (mulN (mulN (mulN kU (mxN (Nat.sub v DD) (Nat.sub w DD))) (Nat.add DD (Nat.mul 2 qU))) i4) (fun b3 : Nat =>
        letN (mulN (mulN b2 i4) (mxN (Nat.sub (Nat.mul 8 DD) (polL kL qL)) (Nat.sub (polU kU qU) (Nat.mul 8 DD)))) (fun b4 : Nat =>
          sideN cn v w b2 b3 b4))))))))

/-- The numbers at the half arc `x`: `co` from above and below, `1 - ρ` and `1 + ρ` from above, handed on. -/
def ptN (sL sU RU x : Nat) (f : Nat → Nat → Nat → Nat → Bool) : Bool :=
  @Cs.rec (fun _ => Bool) (fun c s : Nat => letN c (fun c : Nat => letN s (fun s : Nat =>
      letN (ovN sL (upN s)) (fun cU : Nat => letN (unN sU (loN s)) (fun cL : Nat => letN (cosq cU) (fun X : Nat =>
        andB (andB (Nat.ble x 6291456) (Nat.ble 1 X))
          (letN (Nat.add DD (mulN (mulN RU (upN c)) (isqN X))) (fun p : Nat => letN (Nat.sub DD (divL (unN sU (loN c)) (rtN (Nat.sub DD (mulL cL cL))))) (fun m : Nat =>
            @Bool.rec (fun _ => Bool) (f cU cL p m) (f cU cL m p) (Nat.ble x 3145728))))))))))
    (letN (ifN (Nat.ble x 3145728) x (Nat.sub 6291456 x)) csU)

/-- One piece `[y, min (y + st) x1]`, then the rest `ih`. `cU, cL, p`: the numbers at `y`; `acc`: the greatest value so far. -/
def goS (cn : KConst) (sL sU RU kU kL st x1 : Nat) (ih : Nat → Nat → Nat → Nat → Nat → Bool) (y cU cL p acc : Nat) : Bool :=
  letN (letN (Nat.add y st) (fun z : Nat => minN z x1)) (fun y1 : Nat => ptN sL sU RU y1 (fun cU' cL' m' p' : Nat =>
    letN (ifN (andB (Nat.ble y 3145728) (Nat.ble 3145728 y1)) RU (maxN cU cU')) (fun co : Nat =>
      letN (mxN acc (pieceN cn kU kL co (minN cL cL') m' p)) (fun acc : Nat => ih y1 cU' cL' p' acc))))

/-- `n` pieces from `y` on; at the end `x1` must be reached. -/
def goN (cn : KConst) (sL sU RU kU kL st x1 : Nat) (k : Nat → Bool) (n : Nat) : Nat → Nat → Nat → Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Nat → Bool) (fun y _ _ _ acc => andB (Nat.ble x1 y) (k acc)) (fun _ ih => goS cn sL sU RU kU kL st x1 ih) n

/-- `2^100·(x/16 + R²/2)` from `2000·x`. -/
def finN (RU acc : Nat) : Nat := Nat.add (cmN 1 32000 acc) (cmN 1 2 (mulN RU RU))

/-- `2^100` times a bound of `sideD4/16 + R²/2` on `[x0, x1]`, handed on. -/
def sideB (cn : KConst) (a sL sU RU kU kL x0 x1 n : Nat) (k : Nat → Bool) : Bool :=
  @Bool.rec (fun _ => Bool)
    (andB (andB (Nat.ble 1 kL) (Nat.ble 1 n)) (ptN sL sU RU x0 (fun cU cL _ p : Nat => letN (Nat.succ (Nat.div (Nat.sub x1 x0) n)) (fun st : Nat =>
      goN cn sL sU RU kU kL st x1 (fun acc : Nat => letN (finN RU acc) k) n x0 cU cL p 0))))
    (letN (finN RU (sideN cn 0 (Nat.mul 2 DD) 0 0 0)) k) (Nat.beq a 0)

/-- The `rho` for `rhoOK`; nothing about it is proved, `rhoOK` checks it. -/
def rhoN (sL : Nat) : Nat :=
  letN (divN DD (mulL sL sL)) (fun t : Nat => Nat.succ (Nat.succ (Nat.shiftRight (rtN (Nat.add t (rtN (Nat.mul 3 (Nat.sub t DD))))) 80)))

/-- `2^160` times the error in the turn: `35/27` of `turnErr`. -/
def e1N (cn : KConst) (n rho : Nat) : Nat := Nat.succ (Nat.div (Nat.mul 35 (turnN cn n rho)) 27)
/-- `2^160` times the error in `x` and `y`; `kk = 9 Kx + νx Ky`, `Mc = 2^100 (M₁ + M₃)`; `779272730 = 5·155854546`, `4031078400000 = 3·10368·1296·10^5`. -/
def e2N (kk g Mc : Nat) : Nat := Nat.succ (Nat.div (Nat.mul (Nat.mul (Nat.mul 779272730 kk) (Nat.pow g 4)) Mc) (Nat.mul 4031078400000 (Nat.pow 2 20)))

end Num_

open Num_

/-- **The test of the numbers of a panel**: `n1`, `n3` pieces for the sides at the apex and for the far side; the margin `m'/2^60` is left. -/
def panErrB (cn : KConst) (p : Pan) (n1 n3 m' : Nat) : Bool :=
  letN p.a (fun a : Nat => letN p.n (fun n : Nat => letN p.g (fun g : Nat => letN p.lx (fun lx : Nat => letN p.hx (fun hx : Nat => letN p.ly (fun ly : Nat =>
    letN p.hy (fun hy : Nat => letN (Nat.add (Nat.mul 2 a) (Nat.mul g (Nat.add hx hy))) (fun z1 : Nat =>
      andB (andB (andB (Nat.ble 1 n) (Nat.ble 1 g)) (andB (Nat.ble a 1048576) (Nat.ble p.j₀ p.j₁))) (andB (andB (Nat.ble p.k₀ p.k₁) (Nat.ble z1 4194304))
        (letN (Cs.s (csU (Nat.add 1048576 a))) (fun sa : Nat => letN (loN sa) (fun sL : Nat => letN (upN sa) (fun sU : Nat => letN (ovN sL DD) (fun RU : Nat =>
          letN (letN (unN sU DD) (fun r : Nat => Nat.sub DD (mulL r r))) (fun kU : Nat => letN (cosq RU) (fun kL : Nat => letN (rhoN sL) (fun rho : Nat =>
            andB (rhoOK sa rho)
              (sideB cn a sL sU RU kU kL (Nat.add (Nat.add 1048576 a) (Nat.mul g (minN lx ly))) (Nat.add (Nat.add 1048576 a) (Nat.mul g (maxN hx hy))) n1 (fun M1 : Nat =>
                sideB cn a sL sU RU kU kL (Nat.sub 4194304 z1) (Nat.sub 4194304 (Nat.add (Nat.mul 2 a) (Nat.mul g (Nat.add lx ly)))) n3 (fun M3 : Nat =>
                  Nat.ble (Nat.add (Nat.add (Nat.mul m' (Nat.pow 2 100)) (e1N cn n rho)) (e2N (Nat.add (Nat.mul 9 p.Kx) (Nat.mul p.νx p.Ky)) g (Nat.add M1 M3)))
                    (Nat.mul p.m (Nat.pow 2 100))))))))))))))))))))))

end

end E99Hoop.Slim.S04
