module

public import E99Hoop.Slim.S04.PanNumDef
public import E99Hoop.Slim.S04.Tip5Def

@[expose] public section

/-!
# The numbers of a panel near a tip: the kernel function

Definitions only; what `panErrTB` proves (`Pan.ErrT`): `Tip5Num.lean`.
A copy of `panErrB` (`PanNumDef.lean`); the turn term is `35/1152·(2π/n)^4·(ka·da + kb·s)` with `da` the distance of the level from the tip and `s` the panel's greatest
`b₁ + b₂`, both whole numbers of units; the region where this bound holds is tested.
-/

open E99Hoop.PairCert

set_option autoImplicit false

namespace E99Hoop.Slim.S04.Tip5

noncomputable section

namespace TNum_

/-- `sTop` in the kernel's form. -/
def sTopN (p : Pan) : Nat :=
  ifN (Nat.beq p.kind 0) (Nat.mul p.g (Nat.add (Nat.add p.j₁ p.k₁) 2)) (ifN (Nat.beq p.kind 1) (Nat.mul p.g 5) (Nat.mul p.g (Nat.add p.j₀ p.k₀)))

/-- The region of the tip, `a` the level and `S` the greatest `b₁ + b₂` in units. -/
def regB (K : TipK) (a S : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) (Nat.ble 4194304 (Nat.mul 5 a)) (andB (Nat.ble (Nat.mul 30 a) 1048576) (Nat.ble (Nat.mul 30 S) 1048576)) K.zero

/-- `ka·da + kb·s` in units. -/
def numT (K : TipK) (a S : Nat) : Nat := Nat.add (Nat.mul K.ka (ifN K.zero a (Nat.sub 1048576 a))) (Nat.mul K.kb S)

/-- `2^160` times the error in the turn, `V = ka·da + kb·s` in units; `714047602499/28800000000 = 35·155854546·31416/(1152·10^5·60000)`. -/
def e1T (V n : Nat) : Nat := Nat.succ (Nat.div (Nat.mul (Nat.mul 714047602499 V) (Nat.pow 2 140)) (Nat.mul 28800000000 (Nat.pow n 4)))

end TNum_

open Num_ TNum_

/-- **The test of the numbers of a panel near a tip**: `n1`, `n3` pieces for the sides at the apex and for the far side; the margin `m'/2^60` is left. -/
def panErrTB (cn : KConst) (K : TipK) (p : Pan) (n1 n3 m' : Nat) : Bool :=
  letN p.a (fun a : Nat => letN p.n (fun n : Nat => letN p.g (fun g : Nat => letN p.lx (fun lx : Nat => letN p.hx (fun hx : Nat => letN p.ly (fun ly : Nat =>
    letN p.hy (fun hy : Nat => letN (Nat.add (Nat.mul 2 a) (Nat.mul g (Nat.add hx hy))) (fun z1 : Nat =>
      andB (andB (andB (Nat.ble 1 n) (Nat.ble 1 g)) (andB (Nat.ble a 1048576) (Nat.ble p.j₀ p.j₁))) (andB (andB (Nat.ble p.k₀ p.k₁) (Nat.ble z1 4194304))
        (letN (sTopN p) (fun S : Nat => andB (regB K a S)
          (letN (Cs.s (csU (Nat.add 1048576 a))) (fun sa : Nat => letN (loN sa) (fun sL : Nat => letN (upN sa) (fun sU : Nat => letN (ovN sL DD) (fun RU : Nat =>
            letN (letN (unN sU DD) (fun r : Nat => Nat.sub DD (mulL r r))) (fun kU : Nat => letN (cosq RU) (fun kL : Nat =>
              sideB cn a sL sU RU kU kL (Nat.add (Nat.add 1048576 a) (Nat.mul g (minN lx ly))) (Nat.add (Nat.add 1048576 a) (Nat.mul g (maxN hx hy))) n1 (fun M1 : Nat =>
                sideB cn a sL sU RU kU kL (Nat.sub 4194304 z1) (Nat.sub 4194304 (Nat.add (Nat.mul 2 a) (Nat.mul g (Nat.add lx ly)))) n3 (fun M3 : Nat =>
                  Nat.ble (Nat.add (Nat.add (Nat.mul m' (Nat.pow 2 100)) (e1T (numT K a S) n)) (e2N (Nat.add (Nat.mul 9 p.Kx) (Nat.mul p.νx p.Ky)) g (Nat.add M1 M3)))
                    (Nat.mul p.m (Nat.pow 2 100))))))))))))))))))))))

end

end E99Hoop.Slim.S04.Tip5
