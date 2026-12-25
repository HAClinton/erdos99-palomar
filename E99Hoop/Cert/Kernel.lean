module

public import Mathlib.Util.CompileInductive

@[expose] public section

/-!
# The kernel function for one shape of Certificate A.1 (push PAIRCERT)

Only `Nat` with the operations the kernel runs on big numbers (`add sub mul div mod land shiftLeft shiftRight pow beq`) and recursors; no soundness here.

**Packs.** `B = 2^F`. A row `v_0 … v_(c-1)` of integers is stored as `Σ v_i B^(s i)`: *dense* for `s = 1`, or with step `s = 46, 47, 48`.
A product of a dense row `u` and a row `v` with step `s ≥ c + 1` has `u_i·v_j` at the place `i + s·j`, no two pairs at the same place; so `u_i·v_i` stands at
the place `(s + 1)·i` and is cut out by a mask. Signed rows are stored with a bias (`v_i + b`), or *signed with a last digit 1*: `B^(s c) + Σ v_i B^(s i)`.

**What is computed** for a shape at `n = c·nc` turns `ω_j = ω₀ + 2πj/n` and `48 × 48` positions `O`:
`V(j, O) = Re Σ_k X_k(j) E_k(O)`, `X_k(j) = 1/2 Σ_(3 corners) G_k(j)·E_k(R e(θ_j))`, `G_k(j) = g_k(β₁) + g_k(β₂) - g_k(β₃) - g_k(β₄)`, `g_k(β) = w_k(β) exp(iπ⟨k, e β⟩)`,
`θ_j = ω_j + (offset of the corner)`; `β₁, β₂` the directions of the two unit steps on the side that leaves the corner, `β₃, β₄` the same (turned by 180°) on the
side that comes in. `g_k` is read from a table on a circle by 4-point interpolation; `E_(p,q)(R e θ) = U(θ + 120°)^p U(θ)^q`, `U(θ) = exp(i z sin θ)`, `z = 4πR/√3`.
-/

set_option autoImplicit false

namespace E99Hoop.PairCert

/- ### Lists, by recursors -/

def mapL {α β : Type} (f : α → β) (l : List α) : List β := @List.rec α (fun _ => List β) List.nil (fun a _ ih => List.cons (f a) ih) l
def zipL {α β γ : Type} (f : α → β → γ) (l : List α) (m : List β) : List γ :=
  @List.rec α (fun _ => List β → List γ) (fun _ => List.nil) (fun a _ ih m => @List.rec β (fun _ => List γ) List.nil (fun b t _ => List.cons (f a b) (ih t)) m) l m
def sumL (l : List Nat) : Nat := @List.rec Nat (fun _ => Nat) 0 (fun a _ ih => Nat.add a ih) l
/-- `Σ a_i·2^(w i)` -/
def catL (w : Nat) (l : List Nat) : Nat := @List.rec Nat (fun _ => Nat) 0 (fun a _ ih => Nat.add a (Nat.shiftLeft ih w)) l
def allL {α : Type} (f : α → Bool) (l : List α) : Bool := @List.rec α (fun _ => Bool) true (fun a _ ih => @Bool.rec (fun _ => Bool) false ih (f a)) l
def nthL {α : Type} (d : α) (l : List α) (i : Nat) : α :=
  @List.rec α (fun _ => Nat → α) (fun _ => d) (fun a _ ih i => @Nat.rec (fun _ => α) a (fun j _ => ih j) i) l i
def dropL {α : Type} (l : List α) (i : Nat) : List α :=
  @Nat.rec (fun _ => List α → List α) (fun l => l) (fun _ ih l => ih (@List.rec α (fun _ => List α) List.nil (fun _ t _ => t) l)) i l
def takeL {α : Type} (l : List α) (i : Nat) : List α :=
  @Nat.rec (fun _ => List α → List α) (fun _ => List.nil) (fun _ ih l => @List.rec α (fun _ => List α) List.nil (fun a t _ => List.cons a (ih t)) l) i l
def appL {α : Type} (l m : List α) : List α := @List.rec α (fun _ => List α) m (fun a _ ih => List.cons a ih) l
/-- `l_i, l_(i+1), …, l_(i-1)` -/
def rotL {α : Type} (l : List α) (i : Nat) : List α := appL (dropL l i) (takeL l i)
/-- `k, k+1, …, k+n-1` -/
def iota (k n : Nat) : List Nat := @Nat.rec (fun _ => Nat → List Nat) (fun _ => List.nil) (fun _ ih k => List.cons k (ih (Nat.succ k))) n k
/-- `n` copies of `a` -/
def copies {α : Type} (a : α) (n : Nat) : List α := @Nat.rec (fun _ => List α) List.nil (fun _ ih => List.cons a ih) n

/-- `Σ_(i<k) 2^(w i)` -/
def rep (w k : Nat) : Nat := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul w k)) 1) (Nat.sub (Nat.pow 2 w) 1)

/- ### Data -/

structure Pr where
  re : Nat
  im : Nat

/-- `F` bits a digit, `c ≤ 45` digits a chunk, `nc` chunks (a multiple of 3), bits of the circle table `sm`, of the weights `sw`, of `E` `se`, of the coefficients `sx`,
the scale `tt` of the cosines of the positions (any integer), bits of `U` `su`; the circle table has `12·2^L` nodes; directions are counted in units of `30°/2^(20 + ff)`. -/
structure Par where
  F : Nat
  c : Nat
  nc : Nat
  sm : Nat
  sw : Nat
  se : Nat
  sx : Nat
  tt : Nat
  su : Nat
  L : Nat
  ff : Nat

/-- Numbers that depend on the parameters only. -/
structure Con where
  -- nodes: `nn = 12·2^L` on the circle, `mm = nn/n` classes, `2^tau` fine units from node to node, `st = 12·2^20/n` units from turn to turn
  nn : Nat
  mm : Nat
  tau : Nat
  st : Nat
  ff : Nat
  FF : Nat
  w6 : Nat       -- 6 * 2^(3 tau - sw)
  w2 : Nat       -- 2 * 2^(3 tau - sw)
  c : Nat
  nc : Nat
  nc3 : Nat      -- nc / 3
  fc : Nat       -- F c
  mc : Nat       -- 2^(F c) - 1
  r1 : Nat       -- rep F c
  rn : Nat       -- rep F n
  -- U: scale 2^su, bias b0 = 2^(su+1)
  su : Nat
  b1 : Nat       -- b0 * r1
  topD : Nat     -- 2^(F c) - b1
  r46 : Nat
  m47 : Nat
  topS : Nat
  kpD : Nat
  m48D : Nat
  q47 : Nat      -- 2^(47 F) - 1
  mU : Nat       -- (2^(su+2) - 1) * rn
  kU : Nat       -- (2^(su+1) * b0 + 2^su) * rn
  -- E: scale 2^se, bias bE = 2^(se+1)
  r45 : Nat
  m46 : Nat
  topQ : Nat
  kpE : Nat
  shE : Nat
  m47E : Nat
  topE : Nat
  s47 : Nat      -- 47 F
  -- G: scale 2^sm, bias 2^(sm+2)
  fn : Nat       -- F n
  gk : Nat
  sw : Nat
  mG : Nat
  topG : Nat
  -- X: scale 2^sx, bias bX
  kpX : Nat
  shX : Nat
  m48X : Nat
  bX : Nat
  -- positions: Y has scale 2^sx tt and bias kY, V has scale 2^sx tt^2 and bias k0
  tt : Nat
  t48 : Nat      -- tt * rep F 48
  r48 : Nat      -- rep F 48
  rc : Nat       -- rep (48 F) c
  kY : Nat
  k0 : Nat
  w48 : Nat      -- 48 F c
  s48 : Nat      -- 48 F
  m3 : Nat       -- 2^(3 * 48 F) - 1
  -- tests, on n + 3 turns
  rA : Nat       -- rep F (48 (n + 3))
  topA : Nat     -- 2^(F-1) * rA
  top : Nat      -- 2^(F-1) * rep F (48 n)

def Par.con (P : Par) : Con :=
  let B : Nat → Nat := fun k => Nat.pow 2 (Nat.mul P.F k)
  let n : Nat := Nat.mul P.c P.nc
  let b0 : Nat := Nat.pow 2 (Nat.add P.su 1)
  let bE : Nat := Nat.pow 2 (Nat.add P.se 1)
  let gb : Nat := Nat.pow 2 (Nat.add P.sm 2)
  let sX : Nat := Nat.sub (Nat.add P.sm (Nat.add P.se 1)) P.sx
  let tau : Nat := Nat.sub (Nat.add 20 P.ff) P.L
  { nn := Nat.mul 12 (Nat.pow 2 P.L)
    mm := Nat.div (Nat.mul 12 (Nat.pow 2 P.L)) n
    tau := tau
    st := Nat.div (Nat.mul 12 (Nat.pow 2 20)) n
    ff := P.ff
    FF := P.F
    w6 := Nat.mul 6 (Nat.pow 2 (Nat.sub (Nat.mul 3 tau) P.sw))
    w2 := Nat.mul 2 (Nat.pow 2 (Nat.sub (Nat.mul 3 tau) P.sw))
    c := P.c
    nc := P.nc
    nc3 := Nat.div P.nc 3
    fc := Nat.mul P.F P.c
    mc := Nat.sub (B P.c) 1
    r1 := rep P.F P.c
    rn := rep P.F n
    su := P.su
    b1 := Nat.mul b0 (rep P.F P.c)
    topD := Nat.sub (B P.c) (Nat.mul b0 (rep P.F P.c))
    r46 := rep (Nat.mul 46 P.F) P.c
    m47 := Nat.mul (Nat.sub (B 1) 1) (rep (Nat.mul 47 P.F) P.c)
    topS := Nat.sub (B (Nat.mul 47 P.c)) (Nat.mul b0 (rep (Nat.mul 47 P.F) P.c))
    kpD := Nat.mul (Nat.add (Nat.mul b0 (Nat.pow 2 P.su)) (Nat.pow 2 (Nat.sub P.su 1))) (rep P.F (Nat.add (Nat.mul 48 P.c) 1))
    m48D := Nat.mul (Nat.sub (Nat.pow 2 (Nat.add P.su 2)) 1) (rep (Nat.mul 48 P.F) P.c)
    q47 := Nat.sub (B 47) 1
    mU := Nat.mul (Nat.sub (Nat.pow 2 (Nat.add P.su 2)) 1) (rep P.F n)
    kU := Nat.mul (Nat.add (Nat.mul (Nat.pow 2 (Nat.add P.su 1)) b0) (Nat.pow 2 P.su)) (rep P.F n)
    r45 := rep (Nat.mul 45 P.F) P.c
    m46 := Nat.mul (Nat.sub (B 1) 1) (rep (Nat.mul 46 P.F) P.c)
    topQ := Nat.sub (B (Nat.mul 46 P.c)) (Nat.mul b0 (rep (Nat.mul 46 P.F) P.c))
    kpE := Nat.mul (Nat.add (Nat.pow 2 (Nat.add (Nat.mul 2 P.su) 1)) (Nat.pow 2 (Nat.sub (Nat.sub (Nat.mul 2 P.su) P.se) 1))) (rep P.F (Nat.add (Nat.mul 47 P.c) 1))
    shE := Nat.sub (Nat.mul 2 P.su) P.se
    m47E := Nat.mul (Nat.sub (Nat.pow 2 (Nat.add P.se 2)) 1) (rep (Nat.mul 47 P.F) P.c)
    topE := Nat.sub (B (Nat.mul 47 P.c)) (Nat.mul bE (rep (Nat.mul 47 P.F) P.c))
    s47 := Nat.mul 47 P.F
    fn := Nat.mul P.F n
    gk := Nat.mul (Nat.add (Nat.mul gb (Nat.pow 2 P.sw)) (Nat.pow 2 (Nat.sub P.sw 1))) (rep P.F (Nat.mul 2 n))
    sw := P.sw
    mG := Nat.mul (Nat.sub (Nat.pow 2 (Nat.add P.sm 3)) 1) (rep P.F n)
    topG := Nat.sub (B P.c) (Nat.mul gb (rep P.F P.c))
    kpX := Nat.mul (Nat.add (Nat.pow 2 (Nat.sub P.F 2)) (Nat.pow 2 (Nat.sub sX 1))) (rep P.F (Nat.add (Nat.mul 48 P.c) 1))
    shX := sX
    m48X := Nat.mul (Nat.sub (Nat.pow 2 (Nat.sub P.F sX)) 1) (rep (Nat.mul 48 P.F) P.c)
    bX := Nat.pow 2 (Nat.sub (Nat.sub P.F 2) sX)
    tt := P.tt
    t48 := Nat.mul P.tt (rep P.F 48)
    r48 := rep P.F 48
    rc := rep (Nat.mul 48 P.F) P.c
    kY := Nat.mul (Nat.pow 2 (Nat.add P.sx 4)) P.tt
    k0 := Nat.mul (Nat.pow 2 (Nat.add P.sx 4)) (Nat.mul P.tt P.tt)
    w48 := Nat.mul (Nat.mul 48 P.F) P.c
    s48 := Nat.mul 48 P.F
    m3 := Nat.sub (B 144) 1
    rA := rep P.F (Nat.mul 48 (Nat.add n 3))
    topA := Nat.mul (Nat.pow 2 (Nat.sub P.F 1)) (rep P.F (Nat.mul 48 (Nat.add n 3)))
    top := Nat.mul (Nat.pow 2 (Nat.sub P.F 1)) (rep P.F (Nat.mul 48 n)) }

variable (K : Con)

/- ### `U` and `E` -/

/-- Pointwise product of two dense rows (bias `2^(su+1)`, scale `2^su`), rounded: digits `⌊(x y + 2^(su-1))/2^su⌋`. -/
def mulD (x y : Nat) : Nat :=
  Nat.mod (Nat.land (Nat.shiftRight (Nat.add K.kpD (Nat.mul (Nat.add x K.topD) (Nat.add (Nat.land (Nat.mul y K.r46) K.m47) K.topS))) K.su) K.m48D) K.q47

/-- The powers `U^0, …, U^4` on one chunk of turns, dense. -/
structure Pw where
  re : List Nat
  im : List Nat

/-- `C - x y` for a constant `C` in units of `2^-su`. -/
def subMul (C x y : Nat) : Nat := Nat.sub (Nat.mul (Nat.add C (Nat.pow 2 (Nat.add K.su 2))) K.r1) (mulD K x y)
/-- `1 - 2 x²` -/
def dblC (x : Nat) : Nat := Nat.sub (Nat.mul (Nat.mul 7 (Nat.pow 2 K.su)) K.r1) (Nat.mul 2 (mulD K x x))
/-- `2 x y` -/
def dblS (x y : Nat) : Nat := Nat.sub (Nat.mul 2 (mulD K x y)) K.b1

/-- `C₀ - t (C₁ - t (C₂ - … ))`, the last coefficient as a row. -/
def horner (t : Nat) (l : List Nat) (last : Nat) : Nat := @List.rec Nat (fun _ => Nat) last (fun C _ ih => subMul K C t ih) l

/-- `U^2, U^3, U^4` from `U = c3 + i s3`; `d + i s = U^2`. -/
def powersU (one zero c3 s3 : Nat) : Pw :=
  (fun d s : Nat => Pw.mk [one, c3, d, Nat.sub (Nat.add (mulD K d c3) K.b1) (mulD K s s3), dblC K s]
      [zero, s3, s, Nat.sub (Nat.add (mulD K d s3) (mulD K s c3)) K.b1, dblS K s d]) (dblC K s3) (dblS K s3 c3)

/-- `cos 8w`, `sin 8w` from `cos w`, `sin w`, then the powers. -/
def dbl3 (one zero c0 s0 : Nat) : Pw :=
  (fun c1 s1 : Nat => (fun c2 s2 : Nat => powersU K one zero (dblC K s2) (dblS K s2 c2)) (dblC K s1) (dblS K s1 c1)) (dblC K s0) (dblS K s0 c0)

/-- `cos`, `sin` of `8w` for a row `w`, `|w| < 0.91`, by the series and three doublings; then the powers. `cs`, `sn`: the coefficients `1/(2m)!`, `1/(2m+1)!`; `cl`, `sl`:
the last ones as rows. -/
def powers (cs sn : List Nat) (cl sl one zero : Nat) (w : Nat) : Pw :=
  (fun t : Nat => dbl3 K one zero (horner K t cs cl) (mulD K w (horner K t sn sl))) (mulD K w w)

structure Wave where
  q : Nat
  up : Bool

/-- A dense row spread to step 46, signed with a last digit 1. -/
def spreadQ (y : Nat) : Nat := Nat.add (Nat.land (Nat.mul y K.r45) K.m46) K.topQ
/-- Scale `2^(2su)` to `2^se`, step 47, bias `2^(se+1)`. -/
def cutE (P : Nat) : Nat := Nat.land (Nat.shiftRight P K.shE) K.m47E

/-- `(xr + i xi)(yr ± i yi)`, `xr xi` dense, `yr yi` with step 46, all signed with a last digit 1. -/
def eChunk (up : Bool) (xr xi yr yi : Nat) : Pr :=
  @Bool.rec (fun _ => Pr)
    (Pr.mk (cutE K (Nat.add (Nat.add K.kpE (Nat.mul xr yr)) (Nat.mul xi yi))) (cutE K (Nat.sub (Nat.add K.kpE (Nat.mul xi yr)) (Nat.mul xr yi))))
    (Pr.mk (cutE K (Nat.sub (Nat.add K.kpE (Nat.mul xr yr)) (Nat.mul xi yi))) (cutE K (Nat.add (Nat.add K.kpE (Nat.mul xi yr)) (Nat.mul xr yi)))) up

/-- The tables of `E` for one offset: groups `p = 0, …, 4` of waves, each wave a list of chunks (step 47, bias `2^(se+1)`). -/
def eTable (groups : List (List Wave)) (pw : List Pw) : List (List (List Pr)) :=
  (fun xs ys : List Pw => zipL (fun (p : Nat) (g : List Wave) => (fun x : List Pr => mapL (fun w : Wave =>
      zipL (fun (a : Pr) (y : Pw) => eChunk K w.up a.re a.im (nthL 0 y.re w.q) (nthL 0 y.im w.q)) x ys) g)
    (mapL (fun y : Pw => Pr.mk (Nat.add (nthL 0 y.re p) K.topD) (Nat.add (nthL 0 y.im p) K.topD)) xs)) (iota 0 5) groups)
    (rotL pw K.nc3) (mapL (fun y : Pw => Pw.mk (mapL (spreadQ K) y.re) (mapL (spreadQ K) y.im)) pw)

/-- The chunks of `w = (z/8)·sin(θ_j + f) = (x₁ sin θ_j + x₂ cos θ_j)/2^(su+1)`; the rows `sinT`, `cosT` of `sin θ_j`, `cos θ_j` have bias `2^su`. -/
def wChunks (sinT cosT x1 x2 : Nat) : List Nat :=
  (fun v : Nat => mapL (fun z : Nat => Nat.land (Nat.shiftRight v (Nat.mul K.fc z)) K.mc) (iota 0 K.nc))
    (Nat.land (Nat.shiftRight (Nat.sub (Nat.add K.kU (Nat.add (Nat.mul x1 sinT) (Nat.mul x2 cosT))) (Nat.mul (Nat.mul (Nat.add x1 x2) (Nat.pow 2 K.su)) K.rn)) (Nat.succ K.su)) K.mU)

/-- A row of chunks of `E` turned by `rot` steps: chunk `z` has the turns `rot + c z, …, rot + c z + c - 1` (mod `n`); signed with a last digit 1. -/
def turnE (rot : Nat) (es : List Pr) : List Pr :=
  (fun q lo hi m : Nat => (fun f : Nat → Nat → Nat => zipL (fun a b : Pr => Pr.mk (f a.re b.re) (f a.im b.im)) (rotL es q) (rotL es (Nat.succ q)))
      (fun a b : Nat => Nat.add (Nat.add (Nat.shiftRight a lo) (Nat.shiftLeft (Nat.land b m) hi)) K.topE))
    (Nat.div rot K.c) (Nat.mul K.s47 (Nat.mod rot K.c)) (Nat.mul K.s47 (Nat.sub K.c (Nat.mod rot K.c))) (Nat.sub (Nat.pow 2 (Nat.mul K.s47 (Nat.mod rot K.c))) 1)

/- ### Corners -/

/-- One node: the row `r` of the circle table, read from bit `s` on, times `w`. -/
structure Node where
  r : Nat
  s : Nat
  w : Nat

structure Corner where
  pos : List Node
  neg : List Node
  /-- which table of `E` -/
  e : Nat
  /-- the offset of the corner in whole turn steps -/
  rot : Nat

/-- The node number `i` (mod `nn`): class `i mod mm`, turn `i / mm`. -/
def nodeAt (i w : Nat) : Node :=
  (fun i : Nat => Node.mk (Nat.mod i K.mm) (Nat.mul K.FF (Nat.div i K.mm)) w) (Nat.mod i K.nn)

/-- The 4-point interpolation at the direction `β` (fine units), `x = (β mod 2^tau)/2^tau`: weights `-x(1-x)(2-x)/6, …, -(1+x)x(1-x)/6` times `2^sw` at the nodes
`i₀ - 1, …, i₀ + 2`, `i₀ = ⌊β/2^tau⌋`; the four add up to `2^sw` exactly. First the two inner nodes, then the two outer ones (their weights are negative). The outer weights
are rounded up, the third one down, so the second one is not negative. -/
def interp (β : Nat) : List Node × List Node :=
  (fun i t D : Nat => (fun u0 u3 u2 : Nat =>
      Prod.mk [nodeAt K (Nat.add i K.nn) (Nat.sub (Nat.add (Nat.add (Nat.pow 2 K.sw) u0) u3) u2), nodeAt K (Nat.succ (Nat.add i K.nn)) u2]
        [nodeAt K (Nat.sub (Nat.add i K.nn) 1) u0, nodeAt K (Nat.add (Nat.add i K.nn) 2) u3])
    (Nat.succ (Nat.div (Nat.mul (Nat.mul t (Nat.sub D t)) (Nat.sub (Nat.mul 2 D) t)) K.w6)) (Nat.succ (Nat.div (Nat.mul (Nat.mul (Nat.add D t) t) (Nat.sub D t)) K.w6))
    (Nat.div (Nat.mul (Nat.mul (Nat.add D t) t) (Nat.sub (Nat.mul 2 D) t)) K.w2))
    (Nat.shiftRight β K.tau) (Nat.mod β (Nat.pow 2 K.tau)) (Nat.pow 2 K.tau)

/-- The corner at the angle `pos` (units of `30°/2^20`) from the first one: it is left along a side with opposite angle `Al` (`cos B_l = R sin A_l`, `Bl` in fine units)
and reached along a side with opposite angle `Ac`. The unit steps have the directions `pos + Al + 90° ± Bl` and `pos + 270° - Ac ± Bc`. -/
def cornerOf (pos Al Bl Ac Bc e : Nat) : Corner :=
  (fun l r : Nat => (fun p1 p2 p3 p4 : List Node × List Node =>
      Corner.mk (appL p1.1 (appL p2.1 (appL p3.2 p4.2))) (appL p1.2 (appL p2.2 (appL p3.1 p4.1))) e (Nat.div pos K.st))
    (interp K (Nat.add l Bl)) (interp K (Nat.sub l Bl)) (interp K (Nat.add r Bc)) (interp K (Nat.sub r Bc)))
    (Nat.shiftLeft (Nat.add (Nat.add pos Al) 3145728) K.ff) (Nat.shiftLeft (Nat.sub (Nat.add pos 9437184) Ac) K.ff)

/-- The circle table: for every residue class of nodes, groups, waves: dense rows on the `n` turns, scale and bias `2^sm`. -/
abbrev Circ := List (List (List Pr))

/-- Every row twice, one after the other. -/
def twice (T : Circ) : Circ :=
  mapL (fun a : List (List Pr) => mapL (fun b : List Pr => mapL (fun x : Pr => Pr.mk (Nat.add x.re (Nat.shiftLeft x.re K.fn)) (Nat.add x.im (Nat.shiftLeft x.im K.fn))) b) a) T

/-- `Σ w·(row)` over nodes, wave by wave. -/
def nodeSum (T : Circ) (groups : List (List Wave)) (l : List Node) : List (List Pr) :=
  @List.rec Node (fun _ => List (List Pr)) (mapL (fun g : List Wave => mapL (fun _ : Wave => Pr.mk 0 0) g) groups)
    (fun nd _ ih => zipL (fun (a b : List Pr) => zipL (fun (x y : Pr) => Pr.mk (Nat.add (Nat.mul nd.w (Nat.shiftRight x.re nd.s)) y.re)
      (Nat.add (Nat.mul nd.w (Nat.shiftRight x.im nd.s)) y.im)) a b) (nthL List.nil T nd.r) ih) l

/-- `G`: scale `2^sm`, bias `2^(sm+2)`, dense on the `n` turns. -/
def cutG (p q : Nat) : Nat := Nat.land (Nat.shiftRight (Nat.sub (Nat.add p K.gk) q) K.sw) K.mG
def cornerG (T : Circ) (groups : List (List Wave)) (C : Corner) : List (List Pr) :=
  zipL (fun (a b : List Pr) => zipL (fun (x y : Pr) => Pr.mk (cutG K x.re y.re) (cutG K x.im y.im)) a b) (nodeSum T groups C.pos) (nodeSum T groups C.neg)

/-- Three numbers: a real part, what is to be taken off from it, an imaginary part. -/
structure Tr where
  re : Nat
  ng : Nat
  im : Nat

def addT (a b : Tr) : Tr := Tr.mk (Nat.add a.re b.re) (Nat.add a.ng b.ng) (Nat.add a.im b.im)

/-- Chunk `z` of a dense row of `G`, signed with a last digit 1. -/
def chunkG (x z : Nat) : Nat := Nat.add (Nat.land (Nat.shiftRight x (Nat.mul K.fc z)) K.mc) K.topG

/-- The products `G·E` of one wave at one corner, chunk by chunk (step 48, not cut yet). -/
def prodC (g : Pr) (es : List Pr) : List Tr :=
  zipL (fun (z : Nat) (E : Pr) => (fun a b : Nat => Tr.mk (Nat.mul a E.re) (Nat.mul b E.im) (Nat.add (Nat.mul a E.im) (Nat.mul b E.re))) (chunkG K g.re z) (chunkG K g.im z))
    (iota 0 K.nc) es

def cornerT (T : Circ) (groups : List (List Wave)) (Es : List (List (List (List Pr)))) (C : Corner) : List (List (List Tr)) :=
  zipL (fun (e : List (List Pr)) (g : List Pr) => zipL (fun (es : List Pr) (x : Pr) => prodC K x (turnE K C.rot es)) e g) (nthL List.nil Es C.e) (cornerG K T groups C)

def addC (a b : List (List (List Tr))) : List (List (List Tr)) :=
  zipL (fun (x y : List (List Tr)) => zipL (fun (u v : List Tr) => zipL addT u v) x y) a b

/-- `X`, one chunk: scale `2^sx`, bias `bX`, step 48. -/
def cutX (t : Tr) : Pr :=
  Pr.mk (Nat.land (Nat.shiftRight (Nat.sub (Nat.add K.kpX t.re) t.ng) K.shX) K.m48X) (Nat.land (Nat.shiftRight (Nat.add K.kpX t.im) K.shX) K.m48X)

/- ### Positions -/

/-- Rows over the 48 positions `y`: `tt + tt cos`, `tt + tt sin`, `tt - tt sin` of `2πqy/48`, `q = 0, …, 4`. -/
structure Trig where
  c : List Nat
  s : List Nat
  s' : List Nat

def rowS (tr : Trig) (w : Wave) : Nat := nthL 0 (@Bool.rec (fun _ => List Nat) tr.s tr.s' w.up) w.q
def rowS' (tr : Trig) (w : Wave) : Nat := nthL 0 (@Bool.rec (fun _ => List Nat) tr.s' tr.s w.up) w.q

/-- One wave of a group, chunk by chunk: `X·exp(2πiqy/48)` with the biases. -/
def waveY (tr : Trig) (w : Wave) (xs : List Tr) : List Tr :=
  mapL (fun t : Tr => (fun x : Pr => Tr.mk (Nat.add (Nat.mul x.re (nthL 0 tr.c w.q)) (Nat.mul x.im (rowS tr w))) (Nat.add x.re x.im)
    (Nat.add (Nat.mul x.im (nthL 0 tr.c w.q)) (Nat.mul x.re (rowS' tr w)))) (cutX K t)) xs

/-- One group `p`: `Y_p = Σ_q X_(p,q) exp(2πiqy/48)` on all turns and the first three again, `48` places a turn; scale `2^sx tt`, bias `kY`. -/
def groupY (tr : Trig) (g : List Wave) (x : List (List Tr)) : Pr :=
  (fun l : List Pr => Pr.mk (catL K.w48 (appL (mapL Pr.re l) [Nat.land (nthL 0 (mapL Pr.re l) 0) K.m3])) (catL K.w48 (appL (mapL Pr.im l) [Nat.land (nthL 0 (mapL Pr.im l) 0) K.m3])))
    ((fun a b b' : Nat => mapL (fun t : Tr => (fun q : Nat => Pr.mk (Nat.sub (Nat.add t.re a) (Nat.add q b)) (Nat.sub (Nat.add t.im a) (Nat.add q b'))) (Nat.mul t.ng K.t48))
        (@List.rec (List Tr) (fun _ => List Tr) (copies (Tr.mk 0 0 0) K.nc) (fun u _ ih => zipL addT u ih) (zipL (waveY K tr) g x)))
      (Nat.mul K.rc (Nat.mul (Nat.add K.kY (Nat.mul (Nat.mul 2 (Nat.mul K.bX K.tt)) (sumL (mapL (fun _ : Wave => 1) g)))) K.r48))
      (Nat.mul K.rc (Nat.mul K.bX (sumL (mapL (fun w : Wave => Nat.add (nthL 0 tr.c w.q) (rowS tr w)) g))))
      (Nat.mul K.rc (Nat.mul K.bX (sumL (mapL (fun w : Wave => Nat.add (nthL 0 tr.c w.q) (rowS' tr w)) g)))))

/-- A pair of positions `x`, `-x`: `a_p = tt + tt cos(2πpx/48)`, `b_p = tt + tt sin(2πpx/48)`, `p = 0, …, 4`. -/
structure XRow where
  a : List Nat
  b : List Nat

/- ### The tests

`w` has the digits `w_(j, y)`, `j < n + 3`. The six control values of the cubic through `w_0, …, w_3` are `≤ t`: tested as they stand (`full`), or by
`w_j ≤ t`, `8 w_(j+1) - w_j - w_(j+2) ≤ 6 t` (`quick`), which implies them. -/

def quick (t1 t6 w : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.land (Nat.sub t1 w) (Nat.sub (Nat.add (Nat.add t6 w) (Nat.shiftRight w (Nat.mul 2 K.s48))) (Nat.mul 8 (Nat.shiftRight w K.s48)))) K.top) K.top

def full (t w : Nat) : Bool :=
  (fun w1 w2 w3 : Nat => (fun A S : Nat => (fun P1 P2 u v : Nat =>
    Nat.beq (Nat.land (Nat.land (Nat.land (Nat.sub (Nat.add K.topA (Nat.mul t K.rA)) w) (Nat.sub (Nat.add P1 w) (Nat.add (Nat.mul 6 A) u)))
        (Nat.land (Nat.sub (Nat.add P2 w) (Nat.add (Nat.mul 27 A) u)) (Nat.sub (Nat.add (Nat.add K.topA (Nat.mul (Nat.mul 16 t) K.rA)) S) (Nat.mul 9 A))))
      (Nat.land (Nat.land (Nat.sub (Nat.add P2 w3) (Nat.add (Nat.mul 27 A) v)) (Nat.sub (Nat.add P1 w3) (Nat.add (Nat.mul 6 A) v))) K.top)) K.top)
    (Nat.add (Nat.add K.topA (Nat.mul (Nat.mul 36 t) K.rA)) S) (Nat.add (Nat.add K.topA (Nat.mul (Nat.mul 72 t) K.rA)) (Nat.mul 4 S)) (Nat.mul 27 w1) (Nat.mul 27 w2))
    (Nat.add w1 w2) (Nat.add w w3)) (Nat.shiftRight w K.s48) (Nat.shiftRight w (Nat.mul 2 K.s48)) (Nat.shiftRight w (Nat.mul 3 K.s48))

def test (t t1 t6 w : Nat) : Bool := @Bool.rec (fun _ => Bool) (full K t w) true (quick K t1 t6 w)

/-- The values at `x` and at `-x` from `C = Σ a_p Re Y_p`, `S = Σ b_p Im Y_p`; `Wr = tt Σ Re Y_p`, `Wi = tt Σ Im Y_p`; bias `k0`. -/
def testX (t t1 t6 Wr Wi : Nat) (Y : List Pr) (x : XRow) : Bool :=
  (fun C S ka kb : Nat =>
    @Bool.rec (fun _ => Bool) false
      (test K t t1 t6 (Nat.sub (Nat.add (Nat.add C S) (Nat.mul (Nat.sub (Nat.add K.k0 (Nat.mul 10 (Nat.mul K.kY K.tt))) (Nat.add ka kb)) K.rA))
        (Nat.add (Nat.add Wr Wi) (Nat.mul (Nat.sub (Nat.add ka kb) (Nat.add K.k0 (Nat.mul 10 (Nat.mul K.kY K.tt)))) K.rA))))
      (test K t t1 t6 (Nat.sub (Nat.add (Nat.add C Wi) (Nat.mul (Nat.sub (Nat.add K.k0 kb) ka) K.rA)) (Nat.add (Nat.add S Wr) (Nat.mul (Nat.sub ka (Nat.add K.k0 kb)) K.rA)))))
    (sumL (zipL (fun (a : Nat) (y : Pr) => Nat.mul a y.re) x.a Y)) (sumL (zipL (fun (b : Nat) (y : Pr) => Nat.mul b y.im) x.b Y))
    (Nat.mul K.kY (sumL x.a)) (Nat.mul K.kY (sumL x.b))

/- ### Shapes and groups of shapes -/

/-- One offset `f` (units of `30°/2^20`) of the turns: `x₁ = 2^(su+1)·(z/8)·cos f`, `x₂ = 2^(su+1)·(z/8)·sin f`. -/
structure Off where
  f : Nat
  x1 : Nat
  x2 : Nat

/-- The shape with `A₁ = α + b₁`, `A₂ = α + b₂`, `A₃ = 180° - A₁ - A₂` (units of `30°/2^20`), `B_i = arccos(R sin A_i)` in fine units, the numbers of the tables of `E` for the
offsets of the second and the third corner (the first corner uses number 0), and the threshold `t` with the bias `k0`, in units of `1/(2^sx tt^2)`. -/
structure Shape where
  b1 : Nat
  b2 : Nat
  B1 : Nat
  B2 : Nat
  B3 : Nat
  e2 : Nat
  e3 : Nat
  t : Nat

/-- The three corners, in the order of `circSum`: at `ω`, `ω + 2A₃`, `ω + 2A₃ + 2A₁`; `30° = 1048576`, `360° = 12582912` units. -/
def corners (a : Nat) (s : Shape) : List Corner :=
  (fun A1 A2 : Nat => (fun A3 : Nat =>
      [cornerOf K 0 A3 s.B3 A2 s.B2 0, cornerOf K (Nat.mod (Nat.mul 2 A3) 12582912) A1 s.B1 A3 s.B3 s.e2,
        cornerOf K (Nat.mod (Nat.mul 2 (Nat.add A3 A1)) 12582912) A2 s.B2 A1 s.B1 s.e3]) (Nat.sub 6291456 (Nat.add A1 A2)))
    (Nat.add (Nat.add 1048576 a) s.b1) (Nat.add (Nat.add 1048576 a) s.b2)

/-- The offsets of the tables of `E` are the right ones: `0`, `2A₃ mod st`, `2A₃ + 2A₁ mod st`. -/
def offsOK (a : Nat) (offs : List Off) (s : Shape) : Bool :=
  (fun f : Nat → Nat => @Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (Nat.beq (f s.e3) (Nat.mod (Nat.sub 12582912 (Nat.mul 2 (Nat.add (Nat.add 1048576 a) s.b2))) K.st))
      (Nat.beq (f s.e2) (Nat.mod (Nat.mul 2 (Nat.sub 6291456 (Nat.add (Nat.add (Nat.add 1048576 a) s.b1) (Nat.add (Nat.add 1048576 a) s.b2)))) K.st))) (Nat.beq (f 0) 0))
    (fun e : Nat => Off.f (nthL (Off.mk 1 0 0) offs e))

/-- Shapes with the same `α = 30° + a` and the same number of turns. -/
structure Group where
  a : Nat
  offs : List Off
  shapes : List Shape

def shapeOK (T : Circ) (groups : List (List Wave)) (tr : Trig) (xs : List XRow) (a : Nat) (offs : List Off) (Es : List (List (List (List Pr)))) (s : Shape) : Bool :=
  @Bool.rec (fun _ => Bool) false
    ((fun Y : List Pr => allL (testX K s.t (Nat.add K.topA (Nat.mul s.t K.rA)) (Nat.add K.topA (Nat.mul (Nat.mul 6 s.t) K.rA))
        (Nat.mul K.tt (sumL (mapL Pr.re Y))) (Nat.mul K.tt (sumL (mapL Pr.im Y))) Y) xs)
      (zipL (groupY K tr) groups ((fun c : List (List (List (List Tr))) => addC (nthL List.nil c 0) (addC (nthL List.nil c 1) (nthL List.nil c 2)))
        (mapL (cornerT K T groups Es) (corners K a s)))))
    (offsOK K a offs s)

/-- Tables that depend on the parameters and `n` only. -/
structure Glob where
  sinT : Nat
  cosT : Nat
  cs : List Nat
  sn : List Nat
  cl : Nat
  sl : Nat
  one : Nat
  zero : Nat
  tr : Trig
  groups : List (List Wave)

def groupOK (G : Glob) (T : Circ) (xs : List XRow) (g : Group) : Bool :=
  (fun (T2 : Circ) (Es : List (List (List (List Pr)))) => allL (shapeOK K T2 G.groups G.tr xs g.a g.offs Es) g.shapes) (twice K T)
    (mapL (fun o : Off => eTable K G.groups (mapL (powers K G.cs G.sn G.cl G.sl G.one G.zero) (wChunks K G.sinT G.cosT o.x1 o.x2))) g.offs)

end E99Hoop.PairCert
