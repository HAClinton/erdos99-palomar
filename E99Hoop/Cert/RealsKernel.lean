module

public import E99Hoop.Cert.Kernel

@[expose] public section

/-!
# The second kernel function: the real numbers of a group of shapes (push PAIRCERT, task F)

Written by `cert/hf/gen_tab.py` from `spec_head.txt` and `spec_tail.txt`. Definitions only; a leaf needs no more than this file. What it proves: `RealsSpec.lean`, the proof: `Reals.lean`.

`realOK P cn rest rho g ms = true` says of every shape `s` of the group `g`, with the entry `m` of `ms` at the same place: `RealGood`. All numbers have the scale `2^160`;
a cosine or sine of an angle in `[0°, 90°]` is computed with an error of at most `1024/2^160` by one rotation for each binary digit of the angle.

**What the generator must supply**, per group:
* `cn`: `kR` or `kA`, the constants in thousandths;
* `rest`: `2^60` times a bound of `1.25·(rounding + interpolation + arcs)`; not checked here, it only enters the margin;
* `rho = ⌈2^20·√(T + √(3(T - 1)))⌉ + 1`, `T = 1/sin² α`: twice the greatest distance of a midpoint from the centre;
* `ms`: `2^60·m`, rounded down, one for each shape, with `(t - k0)/(2^sx tt²) - ex + turnErr + rest/2^60 ≤ -m`.
-/

set_option autoImplicit false

namespace E99Hoop.PairCert

/- ### Small numbers in the kernel -/

/-- `2^160` times a cosine and a sine. -/
structure Cs where
  c : Nat
  s : Nat

/-- The eleven constants of a table in thousandths. -/
structure KConst where
  k40 : Nat
  k31 : Nat
  k22 : Nat
  k21 : Nat
  k13 : Nat
  k12 : Nat
  k11 : Nat
  k04 : Nat
  k03 : Nat
  k02 : Nat
  k01 : Nat

/-- The cosines and sines of `30°/2^k`, `k = 62, …, 0`, and of `60°`. -/
def csTab : List Cs := [
  ⟨0xfffffffffffffffffffffffffffffffdce8777ce, 0x2182a4705ae6cb08cb7665c1f⟩,
  ⟨0xfffffffffffffffffffffffffffffff73a1ddf3a, 0x430548e0b5cd961196eccb83d⟩,
  ⟨0xffffffffffffffffffffffffffffffdce8777ce7, 0x860a91c16b9b2c232dd99707b⟩,
  ⟨0xffffffffffffffffffffffffffffff73a1ddf39b, 0x10c152382d73658465bb32e0f5⟩,
  ⟨0xfffffffffffffffffffffffffffffdce8777ce6a, 0x2182a4705ae6cb08cb7665c1eb⟩,
  ⟨0xfffffffffffffffffffffffffffff73a1ddf39a8, 0x430548e0b5cd961196eccb83d6⟩,
  ⟨0xffffffffffffffffffffffffffffdce8777ce6a0, 0x860a91c16b9b2c232dd99707ab⟩,
  ⟨0xffffffffffffffffffffffffffff73a1ddf39a81, 0x10c152382d73658465bb32e0f56⟩,
  ⟨0xfffffffffffffffffffffffffffdce8777ce6a04, 0x2182a4705ae6cb08cb7665c1ead⟩,
  ⟨0xfffffffffffffffffffffffffff73a1ddf39a80f, 0x430548e0b5cd961196eccb83d5a⟩,
  ⟨0xffffffffffffffffffffffffffdce8777ce6a03c, 0x860a91c16b9b2c232dd99707ab3⟩,
  ⟨0xffffffffffffffffffffffffff73a1ddf39a80ef, 0x10c152382d73658465bb32e0f565⟩,
  ⟨0xfffffffffffffffffffffffffdce8777ce6a03bd, 0x2182a4705ae6cb08cb7665c1eab7⟩,
  ⟨0xfffffffffffffffffffffffff73a1ddf39a80ef4, 0x430548e0b5cd961196eccb83d4db⟩,
  ⟨0xffffffffffffffffffffffffdce8777ce6a03bd1, 0x860a91c16b9b2c232dd99707a51d⟩,
  ⟨0xffffffffffffffffffffffff73a1ddf39a80ef45, 0x10c152382d73658465bb32e0f257b⟩,
  ⟨0xfffffffffffffffffffffffdce8777ce6a03bd14, 0x2182a4705ae6cb08cb7665c1d24fb⟩,
  ⟨0xfffffffffffffffffffffff73a1ddf39a80ef451, 0x430548e0b5cd961196eccb8311a13⟩,
  ⟨0xffffffffffffffffffffffdce8777ce6a03bd142, 0x860a91c16b9b2c232dd997018b515⟩,
  ⟨0xffffffffffffffffffffff73a1ddf39a80ef4508, 0x10c152382d73658465bb32dde5719e⟩,
  ⟨0xfffffffffffffffffffffdce8777ce6a03bd1420, 0x2182a4705ae6cb08cb7665a96b1ee1⟩,
  ⟨0xfffffffffffffffffffff73a1ddf39a80ef45082, 0x430548e0b5cd961196eccabfd81aec⟩,
  ⟨0xffffffffffffffffffffdce8777ce6a03bd14207, 0x860a91c16b9b2c232dd990e7bf1f24⟩,
  ⟨0xffffffffffffffffffff73a1ddf39a80ef45081a, 0x10c152382d73658465bb2fd0ff588b1⟩,
  ⟨0xfffffffffffffffffffdce8777ce6a03bd14206a, 0x2182a4705ae6cb08cb764d423a5649e⟩,
  ⟨0xfffffffffffffffffff73a1ddf39a80ef45081b1, 0x430548e0b5cd961196ec078651d631f⟩,
  ⟨0xffffffffffffffffffdce8777ce6a03bd1420760, 0x860a91c16b9b2c232dd3771b8cf9561⟩,
  ⟨0xffffffffffffffffff73a1ddf39a80ef4508271e, 0x10c152382d73658465b822eae645a3d6⟩,
  ⟨0xfffffffffffffffffdce8777ce6a03bd14213665, 0x2182a4705ae6cb08cb5de61171bf1046⟩,
  ⟨0xfffffffffffffffff73a1ddf39a80ef4508e7878, 0x430548e0b5cd96119628ce000d1c655b⟩,
  ⟨0xffffffffffffffffdce8777ce6a03bd142d3d00f, 0x860a91c16b9b2c2327b9aae9672af137⟩,
  ⟨0xffffffffffffffff73a1ddf39a80ef4514ee2338, 0x10c152382d73658462ab3cd1d35e7166f⟩,
  ⟨0xfffffffffffffffdce8777ce6a03bd14eda6bc97, 0x2182a4705ae6cb08b2f6b548da857ccf2⟩,
  ⟨0xfffffffffffffff73a1ddf39a80ef45d557dedae, 0x430548e0b5cd9610d2ef47bb534fc9a85⟩,
  ⟨0xffffffffffffffdce8777ce6a03bd20f44276be2, 0x860a91c16b9b2c1d0ded78c398c613b07⟩,
  ⟨0xffffffffffffff73a1ddf39a80ef51dbf399021b, 0x10c152382d73658155c523beec2c02c429⟩,
  ⟨0xfffffffffffffdce8777ce6a03bde15dfe1931b6, 0x2182a4705ae6caf04bc5ecb1a0f20bc05b⟩,
  ⟨0xfffffffffffff73a1ddf39a80f01245af3b75b70, 0x430548e0b5cd954d9969030186b4c22686⟩,
  ⟨0xffffffffffffdce8777ce6a03c9e7f9b8406b75d, 0x860a91c16b9b260341bb52f533fdf62d0c⟩,
  ⟨0xffffffffffff73a1ddf39a80fc18e16962af76e8, 0x10c152382d7362746fac10d7b9e8311899e⟩,
  ⟨0xfffffffffffdce8777ce6a048a51b55ab4075dd7, 0x2182a4705ae6b2891afd557812db2127f96⟩,
  ⟨0xfffffffffff73a1ddf39a81bc829d0bd64b0544f, 0x430548e0b5ccd2141324493596f1c5e67a2⟩,
  ⟨0xffffffffffdce8777ce6a1090ed6f81eda9d8510, 0x860a91c16b950c370f9584a5d471248c7e2⟩,
  ⟨0xffffffffff73a1ddf39a8dc31e57330f93d27584, 0x10c152382d70558e569929d04737e907f1fe⟩,
  ⟨0xfffffffffdce8777ce6ad0faa911f56bcb58e8ea, 0x2182a4705ace4b5852662144201cf8963c39⟩,
  ⟨0xfffffffff73a1ddf39b4e2cd9f9a634080947673, 0x430548e0b509988dce6b288a59837f96507a⟩,
  ⟨0xffffffffdce8777ce76d79663391147bc548522a, 0x860a91c1657b4004e9dc9dd6f95ea08266d8⟩,
  ⟨0xffffffff73a1ddf3a754c894206862af3edd58c0, 0x10c152382a636f7543dcf37efa6d39eb447aa⟩,
  ⟨0xfffffffdce8777cf374152058ec8dfbe2df9760d, 0x2182a47042671a8fc08c117dd134d9b59105a⟩,
  ⟨0xfffffff73a1ddf467be84361c72b0eb3316cfe76, 0x430548dff1d01249c08f02da9d6c45a789434⟩,
  ⟨0xffffffdce8777db3ddd0c0ee41b521e93137995b, 0x860a91bb4baf0df4998680973d1ab3316555f⟩,
  ⟨0xffffff73a1de006e5a3de5c47b5f7721d53f3b58, 0x10c152351d7d568d58c804915f29052bfbaca8⟩,
  ⟨0xfffffdce87789ba798909e1236ecc3822894a46b, 0x2182a457db3657580aa82b564bd04f14725f6a⟩,
  ⟨0xfffff73a1dec0d81568c7a8f431edb9c2f48da6a, 0x4305481cb84a798069af78c5987811971a2fad⟩,
  ⟨0xffffdce8784a24334d36a0b82421f0a74b7b771b, 0x860a8ba17f926634d13e53335d1189d569bfb5⟩,
  ⟨0xffff73a1eac77357fe4c103bd27b6e4e9ac5029e, 0x10c14f28378f3fc288062a6b721e3656164304b⟩,
  ⟨0xfffdce88450be0f2db73028e34d3ed4b83edbb7d, 0x21828bf0afcd433eede1fc2f35b258cca7f1d71⟩,
  ⟨0xfff73a2ab30b768dfcf446e142ede6d8e3c4f6e1, 0x430484e3ddf5ede339381ec109858c07ebb23ee⟩,
  ⟨0xffdce944b89b6d1c254214326245f288748fe80e, 0x860471eacb576e2092db78d5e2974a09b26578c⟩,
  ⟨0xff73aeb154e231fe3dd15795dcc791d71d7e9e82, 0x10be426d197a8b5ec1114afa47b4f7b38e1d7a88⟩,
  ⟨0xfdcf54976344da16c4ed19ace87d38e80b3473fc, 0x216a2a1edb45a14ec5147a3b8ddc8329e7922afc⟩,
  ⟨0xf746ea3a45f8a62a45cb4ef2c7d011897c38c498, 0x4241f7064c1a41a5ec4dc53f528552ea5ec963dd⟩,
  ⟨0xddb3d742c265539d92ba16b83c5c1dc492ec1a66, 0x8000000000000000000000000000000000000000⟩,
  ⟨0x8000000000000000000000000000000000000000, 0xddb3d742c265539d92ba16b83c5c1dc492ec1a66⟩]

def andB (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) false b a
def orB (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) b true a
def lenL {α : Type} (l : List α) : Nat := @List.rec α (fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) l

/-- `w` turned by the angle of `t`. -/
def rotC (t w : Cs) : Cs :=
  Cs.mk (Nat.shiftRight (Nat.sub (Nat.mul w.c t.c) (Nat.mul w.s t.s)) 160) (Nat.shiftRight (Nat.add (Nat.mul w.s t.c) (Nat.mul w.c t.s)) 160)

/-- Cosine and sine of `x` units, one unit is the angle of the first entry of the table, the next entries double it. -/
def csGo (tab : List Cs) (x : Nat) : Cs :=
  @List.rec Cs (fun _ => Nat → Cs) (fun _ => Cs.mk (Nat.pow 2 160) 0)
    (fun t _ ih x => (fun w : Cs => @Bool.rec (fun _ => Cs) w (rotC t w) (Nat.beq (Nat.mod x 2) 1)) (ih (Nat.div x 2))) tab x

/-- The table for the unit `30°/2^J`. -/
def tabAt (J : Nat) : List Cs := dropL csTab (Nat.sub 62 J)

/-- `cos`, `sin` of `x` units of `30°/2^20`. -/
def csU (x : Nat) : Cs := csGo (tabAt 20) x

/-- `sin` of `x ≤ 180°` in units of `30°/2^20`. -/
def sinU (x : Nat) : Nat := Cs.s (csU (@Bool.rec (fun _ => Nat) (Nat.sub 6291456 x) x (Nat.ble x 3145728)))

/-- `|B - arccos(sin A/(2 sin α))| ≤ 1 unit` for `B` units of `30°/2^J`: `sa = sin α`, `s = sin A`, `tab` the table for `J`. -/
def arcOK (tab : List Cs) (J sa s B : Nat) : Bool :=
  (fun t w : Cs => andB (Nat.ble (Nat.succ B) (Nat.mul 3 (Nat.pow 2 J)))
    (andB (Nat.ble (Nat.mul (Nat.mul 2 (Nat.add sa 1024)) (Nat.add (Nat.shiftRight (Nat.sub (Nat.mul w.c t.c) (Nat.mul w.s t.s)) 160) 1024))
        (Nat.mul (Nat.sub s 1024) (Nat.pow 2 160)))
      (orB (Nat.beq B 0) (Nat.ble (Nat.mul (Nat.add s 1024) (Nat.pow 2 160))
        (Nat.mul (Nat.mul 2 (Nat.sub sa 1024)) (Nat.sub (Nat.shiftRight (Nat.add (Nat.mul w.c t.c) (Nat.mul w.s t.s)) 160) 1024))))))
    (nthL (Cs.mk 0 0) tab 0) (csGo tab B)

/-- `|x - 2^(su+1)·π√3·v/(12 sin α)| ≤ 1`, `v` a cosine or a sine (`q = 2^(su+1)`); the long numerals are `2^160 π√3`, rounded down and up. -/
def offNum (q sa x v : Nat) : Bool :=
  andB (Nat.ble (Nat.mul (Nat.mul q 7952612221854180428175495718487124770627693971165) (Nat.add v 1024))
      (Nat.mul (Nat.mul (Nat.mul 12 (Nat.succ x)) (Nat.sub sa 1024)) (Nat.pow 2 160)))
    (Nat.ble (Nat.mul (Nat.mul (Nat.mul 12 (Nat.sub x 1)) (Nat.add sa 1024)) (Nat.pow 2 160))
      (Nat.mul (Nat.mul q 7952612221854180428150181767575102502413253143225) (Nat.sub v 1024)))

/-- An offset: `f ≤ st`, `f ≤ 90°`, and `x₁`, `x₂` are right to one unit. -/
def offOK (q st sa : Nat) (o : Off) : Bool :=
  andB (Nat.ble o.f st) (andB (Nat.ble o.f 3145728) ((fun w : Cs => andB (offNum q sa o.x1 w.c) (offNum q sa o.x2 w.s)) (csU o.f)))

/-- `1000·2^(20·4)·C.d4(ρ/2)` with `ρ = r/2^20`. -/
def d4N (cn : KConst) (r : Nat) : Nat :=
  Nat.add (Nat.mul cn.k40 (Nat.pow 2 80))
    (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.mul 4 cn.k31) (Nat.mul 6 cn.k21)) (Nat.add (Nat.mul 4 cn.k11) cn.k01)) (Nat.mul r (Nat.pow 2 60)))
      (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.mul 6 cn.k22) (Nat.mul 12 cn.k12)) (Nat.mul 7 cn.k02)) (Nat.mul (Nat.pow r 2) (Nat.pow 2 40)))
        (Nat.add (Nat.mul (Nat.add (Nat.mul 4 cn.k13) (Nat.mul 6 cn.k03)) (Nat.mul (Nat.pow r 3) (Nat.pow 2 20))) (Nat.mul cn.k04 (Nat.pow r 4)))))

/-- `rho/2^20` is at least `2√(R² + (√3/2)√(R² - 1/4))`, `R = 1/(2 sin α)`. -/
def rhoOK (sa rho : Nat) : Bool :=
  (fun T Q : Nat => andB (Nat.ble 1025 sa) (andB (Nat.ble T Q) (Nat.ble (Nat.mul (Nat.mul 3 (Nat.sub T (Nat.pow 2 160))) (Nat.pow 2 160)) (Nat.pow (Nat.sub Q T) 2))))
    (Nat.succ (Nat.div (Nat.pow 2 480) (Nat.pow (Nat.sub sa 1024) 2))) (Nat.mul (Nat.pow rho 2) (Nat.pow 2 120))

/-- `2^160·turnErr`, rounded up; `155854546/10^5 > 16 π⁴`. -/
def turnN (cn : KConst) (n rho : Nat) : Nat :=
  Nat.succ (Nat.div (Nat.mul (Nat.mul 1402690914 (Nat.pow 2 80)) (Nat.add (d4N cn 1048576) (d4N cn rho))) (Nat.mul 12800000000 (Nat.pow n 4)))

/-- One shape: `e = 2^160·(turnErr + rest + √3/4)`, `S = 2^sx·tt²`, `N = 2^20` units are 30°. -/
def shapeR (tab : List Cs) (J S k02 a sa e lo : Nat) (s : Shape) (m : Nat) : Bool :=
  andB (andB (Nat.ble (Nat.add (Nat.add (Nat.mul 3 a) s.b1) s.b2) 3145728) (andB (andB (Nat.ble (Nat.succ s.e2) lo) (Nat.ble (Nat.succ s.e3) lo)) (Nat.ble s.t k02)))
    ((fun s1 s2 s3 : Nat =>
        andB (andB (arcOK tab J sa s1 s.B1) (andB (arcOK tab J sa s2 s.B2) (arcOK tab J sa s3 s.B3)))
          (Nat.ble (Nat.add (Nat.add (Nat.succ (Nat.div (Nat.mul s.t (Nat.pow 2 160)) S)) e) (Nat.mul m (Nat.pow 2 100)))
            (Nat.add (Nat.mul 16 (Nat.pow 2 160))
              (Nat.div (Nat.mul (Nat.mul (Nat.sub s1 1024) (Nat.sub s2 1024)) (Nat.sub s3 1024)) (Nat.mul 2 (Nat.pow (Nat.add sa 1024) 2))))))
      (sinU (Nat.add (Nat.add 1048576 a) s.b1)) (sinU (Nat.add (Nat.add 1048576 a) s.b2)) (sinU (Nat.sub 4194304 (Nat.add (Nat.add (Nat.mul 2 a) s.b1) s.b2))))

/-- Shapes and margins in step. -/
def shapesR (f : Shape → Nat → Bool) (l : List Shape) (ms : List Nat) : Bool :=
  @List.rec Shape (fun _ => List Nat → Bool) (fun ms => @List.rec Nat (fun _ => Bool) true (fun _ _ _ => false) ms)
    (fun s _ ih ms => @List.rec Nat (fun _ => Bool) false (fun m t _ => andB (f s m) (ih t)) ms) l ms

/-- **The second kernel function.** -/
def realOK (P : Par) (cn : KConst) (rest rho : Nat) (g : Group) (ms : List Nat) : Bool :=
  (fun sa : Nat =>
    andB (andB (andB (Nat.ble P.ff 42) (Nat.ble g.a 1048576)) (andB (Nat.ble 1 (lenL g.offs)) (rhoOK sa rho)))
      (andB (allL (offOK (Nat.pow 2 (Nat.add P.su 1)) (Nat.div 12582912 (Nat.mul P.c P.nc)) sa) g.offs)
        (shapesR (shapeR (tabAt (Nat.add 20 P.ff)) (Nat.add 20 P.ff) (Nat.mul (Nat.pow 2 P.sx) (Nat.pow P.tt 2)) (Nat.mul (Nat.pow 2 (Nat.add P.sx 5)) (Nat.pow P.tt 2)) g.a sa
          (Nat.add (Nat.add (turnN cn (Nat.mul P.c P.nc) rho) (Nat.mul rest (Nat.pow 2 100))) 632848772800556705361020698487109424874094202164) (lenL g.offs)) g.shapes ms)))
    (Cs.s (csU (Nat.add 1048576 g.a)))

/-- The constants of Table R, in thousandths. -/
def kR : KConst := ⟨3468000, 1403000, 794000, 92800, 454000, 49100, 5980, 609000, 69000, 9020, 1421⟩
/-- The constants of Table A, in thousandths. -/
def kA : KConst := ⟨3353000, 1255000, 664000, 78200, 442000, 46900, 5570, 841000, 90400, 10900, 1563⟩

end E99Hoop.PairCert
