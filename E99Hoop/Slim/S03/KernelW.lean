module

public import E99Hoop.Cert.KernelS

@[expose] public section

/-!
# A faster kernel function for one group of shapes

The same integers as `groupOK` of `E99Hoop/Cert/Kernel.lean` (the model `Gint`, `Xint`, `Yint`, `Vint` of `Spec.lean`), computed with fewer steps and fewer bytes:

* **wide packs:** all waves of a class of nodes stand in ONE number, `2 kw` slots of `n` digits (slot `σ` the real part of the wave `σ`, slot `kw + σ` its imaginary part), so a
  step on a pack serves every wave at once;
* **`G` of a corner** from four sums over the nodes of one direction (four scalar products each), each turned once by two masks (`rotW`, exact);
* **the products `G·E`** digit by digit through the bits of `E` (`mulW`): for each bit a mask that is made once a table of `E`; the turn of the corner is applied to the
  product, not to `E`, so the masks serve every corner and every shape of the group;
* **the positions** `y`-major: rows of `n + 3` turns, 48 of them in a number; the tests are those of `Kernel.lean` (`testX`, `test`) with other constants (`conB`).

Only `Nat` with the operations the kernel runs on big numbers, and recursors; no soundness here. The table of `E` is still `E99Hoop/Cert`'s (`eTable`), brought to the wide form by
`Nat.mod` (`denseE`).

Biases (digits are natural numbers): the circle table `2^sm`; `G`: `3·2^sm`; `E`: `2^(se+1)`; the product of a corner: `2^(sm+se+2)`; `X`: `6·2^sx`; `Y`: `kY`; `V`: `k0`.
-/

set_option autoImplicit false

namespace E99Hoop.Slim.S03

open E99Hoop.PairCert

/- ### Lists -/

/-- one list of the lists -/
def flatL {α : Type} (l : List (List α)) : List α := @List.rec (List α) (fun _ => List α) List.nil (fun a _ ih => appL a ih) l
/-- the number of elements -/
def lenL {α : Type} (l : List α) : Nat := @List.rec α (fun _ => Nat) 0 (fun _ _ ih => Nat.add ih 1) l
/-- `m - 1, m - 2, …, 0`, as literals -/
def downL (m : Nat) : List Nat := @Nat.rec (fun _ => List Nat) List.nil (fun b ih => List.cons b ih) m

/- ### The numbers of the wide packs -/

structure ConW where
  F : Nat        -- bits a digit
  n : Nat        -- turns
  kw : Nat       -- waves
  fn : Nat       -- F n: bits a slot
  hk : Nat       -- F n kw: bits of half a double pack
  r2 : Nat       -- one in the lowest digit of each of the 2 kw slots
  d2 : Nat       -- one in every digit of a double pack
  ones : Nat     -- 2^F - 1
  lowK : Nat     -- 2^hk - 1
  cc : Nat       -- 2^(sm+1) in every digit of a double pack
  bm : Nat       -- 2^sm
  kg : Nat       -- 3·2^sm·2^sw + 2^(sw-1)
  mG : Nat       -- 2^(sm+3) - 1 in every digit of a double pack
  cg : Nat       -- 6·2^sm in every digit of a single pack
  g3 : Nat       -- 3·2^sm
  se1 : Nat      -- se + 1
  nb : Nat       -- se + 2: bits of a digit of E
  kP : Nat       -- 2^(sm+se+4) in every digit of a double pack
  sX : Nat       -- sm + se + 1 - sx
  rnd : Nat      -- 2^(sX-1) in every digit of a double pack
  mX : Nat       -- 2^(sx+4) - 1 in every digit of a double pack
  q46 : Nat      -- 2^(46 F) - 1
  -- rows of n + 3 turns
  fL : Nat       -- F (n + 3)
  fL8 : Nat      -- 8 F (n + 3)
  repL : Nat     -- one in every digit of a row
  lown : Nat     -- 2^(F n) - 1
  low3 : Nat     -- 2^(3 F) - 1
  lowL : Nat     -- 2^(F (n + 3)) - 1
  cXL : Nat      -- 2^(sx+4) in every digit of a row
  bX : Nat       -- 6·2^sx
  cXb : Nat      -- 10·2^sx
  tt : Nat
  kY : Nat
  kYL : Nat      -- kY in every digit of a row
  tb2 : Nat      -- 2 tt bX
  ok : Bool      -- the parameters leave room: 2^(sx+10) tt ≤ 2^F

def conW (P : Par) (kw : Nat) : ConW :=
  let n : Nat := Nat.mul P.c P.nc
  let fn : Nat := Nat.mul P.F n
  let hk : Nat := Nat.mul fn kw
  let d2 : Nat := repS P.F (Nat.mul (Nat.mul 2 kw) n)
  let d1 : Nat := repS P.F (Nat.mul kw n)
  let sX : Nat := Nat.sub (Nat.add P.sm (Nat.add P.se 1)) P.sx
  let fL : Nat := Nat.mul P.F (Nat.add n 3)
  let repL : Nat := repS P.F (Nat.add n 3)
  let kY : Nat := Nat.mul (Nat.pow 2 (Nat.add P.sx 4)) P.tt
  { F := P.F
    n := n
    kw := kw
    fn := fn
    hk := hk
    r2 := repS fn (Nat.mul 2 kw)
    d2 := d2
    ones := Nat.sub (Nat.pow 2 P.F) 1
    lowK := Nat.sub (Nat.shiftLeft 1 hk) 1
    cc := Nat.mul (Nat.pow 2 (Nat.add P.sm 1)) d2
    bm := Nat.pow 2 P.sm
    kg := Nat.add (Nat.mul (Nat.mul 3 (Nat.pow 2 P.sm)) (Nat.pow 2 P.sw)) (Nat.pow 2 (Nat.sub P.sw 1))
    mG := Nat.mul (Nat.sub (Nat.pow 2 (Nat.add P.sm 3)) 1) d2
    cg := Nat.mul (Nat.mul 6 (Nat.pow 2 P.sm)) d1
    g3 := Nat.mul 3 (Nat.pow 2 P.sm)
    se1 := Nat.add P.se 1
    nb := Nat.add P.se 2
    kP := Nat.mul (Nat.pow 2 (Nat.add (Nat.add P.sm P.se) 4)) d2
    sX := sX
    rnd := Nat.mul (Nat.pow 2 (Nat.sub sX 1)) d2
    mX := Nat.mul (Nat.sub (Nat.pow 2 (Nat.add P.sx 4)) 1) d2
    q46 := Nat.sub (Nat.pow 2 (Nat.mul 46 P.F)) 1
    fL := fL
    fL8 := Nat.mul 8 fL
    repL := repL
    lown := Nat.sub (Nat.shiftLeft 1 fn) 1
    low3 := Nat.sub (Nat.pow 2 (Nat.mul 3 P.F)) 1
    lowL := Nat.sub (Nat.shiftLeft 1 fL) 1
    cXL := Nat.mul (Nat.pow 2 (Nat.add P.sx 4)) repL
    bX := Nat.mul 6 (Nat.pow 2 P.sx)
    cXb := Nat.mul 10 (Nat.pow 2 P.sx)
    tt := P.tt
    kY := kY
    kYL := Nat.mul kY repL
    tb2 := Nat.mul (Nat.mul 2 P.tt) (Nat.mul 6 (Nat.pow 2 P.sx))
    ok := Nat.ble (Nat.mul (Nat.pow 2 (Nat.add P.sx 10)) P.tt) (Nat.pow 2 P.F) }

/-- The constants of the tests for rows with the positions `y`-major: 48 slots of `n + 3` digits, a turn is one digit; the digits `j < n` of every slot are tested. -/
def conB (P : Par) : Con :=
  let n : Nat := Nat.mul P.c P.nc
  let L : Nat := Nat.add n 3
  let ra : Nat := repS P.F (Nat.mul 48 L)
  { P.con with
    s48 := P.F
    rA := ra
    topA := Nat.mul (Nat.pow 2 (Nat.sub P.F 1)) ra
    top := Nat.mul (Nat.pow 2 (Nat.sub P.F 1)) (Nat.mul (repS (Nat.mul P.F L) 48) (repS P.F n)) }

variable (W : ConW)

/- ### The circle table, wide -/

/-- All rows of one class of nodes in one number: slot `σ` the real part of the wave `σ` (the groups one after the other), slot `kw + σ` its imaginary part. -/
def wideT (cls : List (List Pr)) : Nat := (fun fl : List Pr => catL W.fn (appL (mapL Pr.re fl) (mapL Pr.im fl))) (flatL cls)

/-- The digits `< m` of every slot. -/
def lowm (m : Nat) : Nat := Nat.sub (Nat.shiftLeft W.r2 (Nat.mul W.F m)) W.r2

/-- Every slot turned by `s ≤ n` digits: the digit `j` of a slot becomes its digit `(j + s) mod n`. -/
def rotW (x s : Nat) : Nat :=
  Nat.add (Nat.land (Nat.shiftRight x (Nat.mul W.F s)) (lowm W (Nat.sub W.n s))) (Nat.shiftLeft (Nat.land x (lowm W s)) (Nat.mul W.F (Nat.sub W.n s)))

/-- The table of a class of nodes, turned by 0 to 3 digits, and the complements `2^(sm+1) - digit` of these. -/
structure Var where
  x : Nat
  rt : List Nat
  cp : List Nat

def varOf (x : Nat) : Var := (fun l : List Nat => Var.mk x l (mapL (fun y : Nat => Nat.sub W.cc y) l)) [x, rotW W x 1, rotW W x 2, rotW W x 3]

/-- The table turned by `δ` digits (from the list for `δ < 4`). -/
def rowOf (v : Var) (δ : Nat) : Nat := nthL (rotW W v.x δ) v.rt δ
/-- Its complement. -/
def cmpOf (v : Var) (δ : Nat) : Nat := nthL (Nat.sub W.cc (rotW W v.x δ)) v.cp δ

/- ### `G` of a corner -/

/-- The sum over the four nodes of one direction, turned into the frame of the corner's table of `E`, and the sum of the four weights. The two outer nodes enter with the
complement of the table, so the digits are `Σ_inner w·td - Σ_outer w·td + 2^sm·(sum of the weights)`. -/
structure Dir where
  d : Nat
  w : Nat

def dirOf (K : Con) (TV : List Var) (rot β : Nat) : Dir :=
  (fun p : List Node × List Node => (fun i0 i1 o0 o1 : Node => (fun t0 : Nat => (fun dl : Node → Nat =>
      Dir.mk (rotW W (Nat.add (Nat.add (Nat.mul i0.w (rowOf W (nthL (Var.mk 0 List.nil List.nil) TV i0.r) (dl i0)))
                (Nat.mul i1.w (rowOf W (nthL (Var.mk 0 List.nil List.nil) TV i1.r) (dl i1))))
              (Nat.add (Nat.mul o0.w (cmpOf W (nthL (Var.mk 0 List.nil List.nil) TV o0.r) (dl o0)))
                (Nat.mul o1.w (cmpOf W (nthL (Var.mk 0 List.nil List.nil) TV o1.r) (dl o1)))))
            (Nat.mod (Nat.sub (Nat.add t0 W.n) rot) W.n))
        (Nat.add (Nat.add i0.w i1.w) (Nat.add o0.w o1.w)))
      (fun nd : Node => Nat.mod (Nat.sub (Nat.add (Nat.div nd.s W.F) W.n) t0) W.n))
    (Nat.div o0.s W.F))
    (nthL (Node.mk 0 0 0) p.1 0) (nthL (Node.mk 0 0 0) p.1 1) (nthL (Node.mk 0 0 0) p.2 0) (nthL (Node.mk 0 0 0) p.2 1))
  (interp K β)

/-- The data of a corner, as `cornerOf` takes them. -/
structure CornerA where
  pos : Nat
  Al : Nat
  Bl : Nat
  Ac : Nat
  Bc : Nat
  e : Nat

/-- `G` of a corner in the frame of its table of `E`: the digit `j'` of the slot of a wave is `Gint` at the turn `j' - rot`, plus `3·2^sm`. -/
def cornerW (K : Con) (TV : List Var) (c : CornerA) : Nat :=
  (fun l r rot : Nat => (fun da db dc dd : Dir =>
      Nat.land (Nat.shiftRight (Nat.sub (Nat.add (Nat.add da.d db.d) (Nat.mul (Nat.add W.kg (Nat.mul W.bm (Nat.add dc.w dd.w))) W.d2))
          (Nat.add (Nat.add dc.d dd.d) (Nat.mul (Nat.mul W.bm (Nat.add da.w db.w)) W.d2))) K.sw) W.mG)
    (dirOf W K TV rot (Nat.add l c.Bl)) (dirOf W K TV rot (Nat.sub l c.Bl)) (dirOf W K TV rot (Nat.add r c.Bc)) (dirOf W K TV rot (Nat.sub r c.Bc)))
  (Nat.shiftLeft (Nat.add (Nat.add c.pos c.Al) 3145728) K.ff) (Nat.shiftLeft (Nat.sub (Nat.add c.pos 9437184) c.Ac) K.ff) (Nat.div c.pos K.st)

/-- The three corners of a shape, in the order of `corners`. -/
def cornersA (a : Nat) (s : Shape) : List CornerA :=
  (fun A1 A2 : Nat => (fun A3 : Nat =>
      [CornerA.mk 0 A3 s.B3 A2 s.B2 0, CornerA.mk (Nat.mod (Nat.mul 2 A3) 12582912) A1 s.B1 A3 s.B3 s.e2,
        CornerA.mk (Nat.mod (Nat.mul 2 (Nat.add A3 A1)) 12582912) A2 s.B2 A1 s.B1 s.e3]) (Nat.sub 6291456 (Nat.add A1 A2)))
    (Nat.add (Nat.add 1048576 a) s.b1) (Nat.add (Nat.add 1048576 a) s.b2)

/- ### The table of `E`, wide -/

/-- A table of `E` for the products: the masks of its bits `se + 1, …, 0` (`re` from the real parts, `im` from the imaginary parts, both halves of a double pack alike), and
`3·2^sm·(E_re + E_im)` in both halves. -/
structure EW where
  ms : List Pr
  ec : Nat

/-- `E99Hoop/Cert`'s table (chunks of `c` digits at step 47) as two single packs: `kw` slots of `n` digits, bias `2^(se+1)`. -/
def denseE (K : Con) (e : List (List (List Pr))) : Pr :=
  (fun fl : List Pr => Pr.mk (catL K.fc (mapL (fun x : Pr => Nat.mod x.re W.q46) fl)) (catL K.fc (mapL (fun x : Pr => Nat.mod x.im W.q46) fl))) (flatL (flatL e))

/-- A single pack in both halves of a double pack. -/
def dbl (x : Nat) : Nat := Nat.add x (Nat.shiftLeft x W.hk)

/-- A digit full of ones where the bit `b` of the digit of `x` is one. -/
def maskOf (x b : Nat) : Nat := Nat.mul W.ones (Nat.land (Nat.shiftRight x b) W.d2)

def ewOf (d : Pr) : EW :=
  (fun er ei : Nat => EW.mk (mapL (fun b : Nat => Pr.mk (maskOf W er b) (maskOf W ei b)) (downL W.nb)) (Nat.mul W.g3 (Nat.add er ei))) (dbl W d.re) (dbl W d.im)

/- ### The products -/

/-- `Σ_b 2^b·((x land m_b.re) + (x' land m_b.im))` over the masks, the top bit first: digit by digit `x·y + x'·y'` for the numbers `y`, `y'` behind the masks. -/
def mulW (x x' : Nat) (ms : List Pr) : Nat :=
  @List.rec Pr (fun _ => Nat → Nat) (fun acc => acc) (fun m _ ih acc => ih (Nat.add (Nat.add (Nat.add acc acc) (Nat.land x m.re)) (Nat.land x' m.im))) ms 0

/-- The products of a corner with its table of `E`, in the frame of the table. `g` holds `G_re` below and `G_im` above; the digits of the result are
`G_re E_re - G_im E_im` below and `G_im E_re + G_re E_im` above (signed digits), plus `2^(sm+se+2)`. -/
def prodW (g : Nat) (E : EW) : Nat :=
  (fun gi gr : Nat => (fun g' : Nat => Nat.sub (Nat.add (mulW g g' E.ms) W.kP) (Nat.add (Nat.shiftLeft (Nat.add g g') W.se1) E.ec))
    (Nat.add (Nat.sub W.cg gi) (Nat.shiftLeft gr W.hk)))
  (Nat.shiftRight g W.hk) (Nat.land g W.lowK)

/-- One corner: its products, turned back by the corner's own turn. -/
def cornerP (K : Con) (TV : List Var) (Es : List EW) (c : CornerA) : Nat :=
  rotW W (prodW W (cornerW W K TV c) (nthL (EW.mk List.nil 0) Es c.e)) (Nat.div c.pos K.st)

/-- `X` of a shape: slot `σ` the real parts of the wave `σ`, slot `kw + σ` the imaginary parts; digits `Xint + 6·2^sx`. -/
def xW (K : Con) (TV : List Var) (Es : List EW) (cs : List CornerA) : Nat :=
  (fun c0 c1 c2 : CornerA =>
      Nat.land (Nat.shiftRight (Nat.add (Nat.add (Nat.add (cornerP W K TV Es c0) (cornerP W K TV Es c1)) (cornerP W K TV Es c2)) W.rnd) W.sX) W.mX)
    (nthL (CornerA.mk 0 0 0 0 0 0) cs 0) (nthL (CornerA.mk 0 0 0 0 0 0) cs 1) (nthL (CornerA.mk 0 0 0 0 0 0) cs 2)

/- ### The positions `y` -/

/-- The scalars of one position `y` for the waves of one group (`re`: `tt + ct(q y)`, `im`: `tt - sg sn(q y)`), and the constant of the bias as a double row:
`bX Σ(c + s)` below, `bX Σ c + (2^(sx+4) - bX) Σ s` above. -/
structure GY where
  sc : List Pr
  kn : Nat

/-- The digit `y` of a row. -/
def digW (r y : Nat) : Nat := Nat.land (Nat.shiftRight r (Nat.mul W.F y)) W.ones

def gyOf (tr : Trig) (g : List Wave) (y : Nat) : GY :=
  (fun sc : List Pr => (fun c s : Nat =>
      GY.mk sc (Nat.add (Nat.mul (Nat.mul W.bX (Nat.add c s)) W.repL) (Nat.shiftLeft (Nat.mul (Nat.add (Nat.mul W.bX c) (Nat.mul W.cXb s)) W.repL) W.fL)))
    (sumL (mapL Pr.re sc)) (sumL (mapL Pr.im sc)))
  (mapL (fun w : Wave => Pr.mk (digW W (nthL 0 tr.c w.q) y) (digW W (rowS tr w) y)) g)

/-- What depends on a group of waves only: where its waves stand in the packs (bits), the constant `[(kY + 2 tt bX k)·1 | kY·1]` for its `k` waves, and the scalars of the 48
positions, in 6 blocks of 8. -/
structure GO where
  offs : List Nat
  ca : Nat
  ys : List (List GY)

def goOf (tr : Trig) (g : List Wave) (st : Nat) : GO :=
  GO.mk (@List.rec Wave (fun _ => Nat → List Nat) (fun _ => List.nil) (fun _ _ ih k => List.cons (Nat.mul W.fn k) (ih (Nat.add k 1))) g st)
    (Nat.add (Nat.mul (Nat.add W.kY (Nat.mul W.tb2 (lenL g))) W.repL) (Nat.shiftLeft W.kYL W.fL))
    (mapL (fun yb : Nat => mapL (fun yo : Nat => gyOf W tr g (Nat.add (Nat.mul 8 yb) yo)) [0, 1, 2, 3, 4, 5, 6, 7]) [0, 1, 2, 3, 4, 5])

def gosOf (tr : Trig) (groups : List (List Wave)) : List GO :=
  @List.rec (List Wave) (fun _ => Nat → List GO) (fun _ => List.nil) (fun g _ ih st => List.cons (goOf W tr g st) (ih (Nat.add st (lenL g)))) groups 0

/-- The two double rows of the wave that stands at the bit `off`: `[xr | xi]` and `[xi | 2^(sx+4) - xr]`, rows of `n + 3` turns (the first three again). -/
def waveRows (X off : Nat) : Pr :=
  (fun xr xi : Nat => (fun xr' xi' : Nat => Pr.mk (Nat.add xr' (Nat.shiftLeft xi' W.fL)) (Nat.add xi' (Nat.shiftLeft (Nat.sub W.cXL xr') W.fL)))
      (Nat.add xr (Nat.shiftLeft (Nat.land xr W.low3) W.fn)) (Nat.add xi (Nat.shiftLeft (Nat.land xi W.low3) W.fn)))
    (Nat.land (Nat.shiftRight X off) W.lown) (Nat.land (Nat.shiftRight X (Nat.add off W.hk)) W.lown)

/-- `A + Σ (c·r.re + s·r.im)` over the waves. -/
def foldW (A : Nat) (rows sc : List Pr) : Nat :=
  @List.rec Pr (fun _ => List Pr → Nat) (fun _ => A)
    (fun r _ ih l => @List.rec Pr (fun _ => Nat) A (fun s t _ => Nat.add (Nat.add (Nat.mul s.re r.re) (Nat.mul s.im r.im)) (ih t)) l) rows sc

/-- One position `y` of one group: the rows of `Re Y` and `Im Y` over the turns, bias `kY`. -/
def rowsY (A N : Nat) (rows : List Pr) (gy : GY) : Pr :=
  (fun v : Nat => Pr.mk (Nat.land v W.lowL) (Nat.shiftRight v W.fL)) (Nat.sub (foldW A rows gy.sc) (Nat.add N gy.kn))

/-- `Y_p` of one group: the digit `(n + 3) y + j` is `Yint … p y (j mod n) + kY`. -/
def groupYW (X : Nat) (o : GO) : Pr :=
  (fun rows : List Pr => (fun S2 : Nat => (fun A N : Nat => (fun ys : List (List Pr) =>
      Pr.mk (catL W.fL8 (mapL (fun b : List Pr => catL W.fL (mapL Pr.re b)) ys)) (catL W.fL8 (mapL (fun b : List Pr => catL W.fL (mapL Pr.im b)) ys)))
     (mapL (fun blk : List GY => mapL (rowsY W A N rows) blk) o.ys))
    (Nat.add (Nat.mul W.tt (Nat.shiftLeft (Nat.land S2 W.lowL) W.fL)) o.ca) (Nat.mul W.tt (Nat.add S2 (Nat.shiftRight S2 W.fL))))
   (sumL (mapL Pr.re rows)))
  (mapL (waveRows W X) o.offs)

/- ### Shapes and groups of shapes -/

def shapeOKW (K KB : Con) (TV : List Var) (gos : List GO) (xs : List XRow) (a : Nat) (offs : List Off) (Es : List EW) (s : Shape) : Bool :=
  @Bool.rec (fun _ => Bool) false
    ((fun Y : List Pr => allL (testX KB s.t (Nat.add KB.topA (Nat.mul s.t KB.rA)) (Nat.add KB.topA (Nat.mul (Nat.mul 6 s.t) KB.rA))
        (Nat.mul KB.tt (sumL (mapL Pr.re Y))) (Nat.mul KB.tt (sumL (mapL Pr.im Y))) Y) xs)
      ((fun X : Nat => mapL (groupYW W X) gos) (xW W K TV Es (cornersA a s))))
    (offsOK K a offs s)

/-- The tables of `E` of a group, wide: `E99Hoop/Cert`'s `eTable` for each offset, then `denseE` and the masks. -/
def esW (K : Con) (G : Glob) (offs : List Off) : List EW :=
  mapL (fun o : Off => ewOf W (denseE W K (eTable K G.groups (mapL (powers K G.cs G.sn G.cl G.sl G.one G.zero) (wChunks K G.sinT G.cosT o.x1 o.x2))))) offs

/-- **One group of shapes.** The arguments are those of `groupOK`, with the parameters in the place of their constants. -/
def groupOKW (P : Par) (G : Glob) (T : Circ) (xs : List XRow) (g : Group) : Bool :=
  (fun (K KB : Con) (W : ConW) => @Bool.rec (fun _ => Bool) false
      ((fun (TV : List Var) (gos : List GO) (Es : List EW) => allL (shapeOKW W K KB TV gos xs g.a g.offs Es) g.shapes)
        (mapL (fun cls : List (List Pr) => varOf W (wideT W cls)) T) (gosOf W G.tr G.groups) (esW W K G g.offs))
      W.ok)
    P.conS (conB P) (conW P (lenL (flatL G.groups)))

end E99Hoop.Slim.S03
