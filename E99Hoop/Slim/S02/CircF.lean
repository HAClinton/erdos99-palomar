module

public import E99Hoop.Cert.Spec2
public import E99Hoop.Cert.SmallKernel
public import E99Hoop.Sound.BoundsBase

@[expose] public section

/-!
# The circle table as a function of the table of waves: definitions

`g_k(β) = G·(V - 1)`, `V = exp(2πi⟨k, e β⟩) = E_k(e β)`, `G = -(i/2)κ`, `κ = λ Σ_m C_m b_m(β)/2^20`, `λ = K₀²/(K_|p| K_|q|)`, `b = (cot 3β, cos 6β, sin 6β, …, sin 18β)`,
`C = (3c, α₁, β₁, …, β₃)`; where `sin 3β = 0` the value is `λ c π⟨k, J e β⟩/2^20`.

* `V`: the kernel's own table of `E` (`eTable`) for the circle of radius 1;
* `b`: digits of one row of cosines and one of sines over all nodes (`quarter`, `rowC`, `rowSn`);
* `G`: a combination of rows, period `60°`;
* the product and its cut: the kernel's `prodC`, `cutX`.

`Q` are the parameters of the computation (wide digits), `F` bits a digit and the scale `2^sm` belong to the table that comes out.
-/

set_option autoImplicit false

namespace E99Hoop.Slim.S02

open E99Hoop.PairCert

noncomputable section

/-- Parameters of the computation besides `Q : Par`: the rows of cosines at the nodes have `F0` bits a digit, scale `2^s`, `m0` blocks of `b0` points in a quarter; bias `2^bc`
of the cotangents; `a`: scale of `λ`; `t`: the cut of `G`; `F`, `sm`: the table that comes out. -/
structure CP where
  F0 : Nat
  b0 : Nat
  m0 : Nat
  s : Nat
  bc : Nat
  a : Nat
  t : Nat
  F : Nat
  sm : Nat

variable (Q : Par) (k : CP)

/- ### The base values -/

/-- `cot` at the node `y`, scale `2^s`, bias `2^bc` (`0` where the sine is `0`), from the rows `co`, `si`. -/
def cotD (co si y : Nat) : Nat :=
  (fun A B S : Nat => Nat.sub (Nat.add (Nat.pow 2 k.bc) (Nat.div (Nat.shiftLeft (Nat.sub A S) k.s) (Nat.sub B S))) (Nat.div (Nat.shiftLeft (Nat.sub S A) k.s) (Nat.sub B S)))
    (digN k.F0 co y) (digN k.F0 si y) (Nat.pow 2 k.s)

/-- The base value number `m` at the node `x`: `cot 3β`, `cos 6β`, `sin 6β`, …; bias `2^bc` for `m = 0`, else `2^s`. -/
def baseD (co si N x : Nat) : List Nat :=
  [cotD k co si (Nat.mod (Nat.mul 3 x) N), digN k.F0 co (Nat.mod (Nat.mul 6 x) N), digN k.F0 si (Nat.mod (Nat.mul 6 x) N), digN k.F0 co (Nat.mod (Nat.mul 12 x) N),
    digN k.F0 si (Nat.mod (Nat.mul 12 x) N), digN k.F0 co (Nat.mod (Nat.mul 18 x) N), digN k.F0 si (Nat.mod (Nat.mul 18 x) N)]

/-- The biases. -/
def biases : List Nat := [Nat.pow 2 k.bc, Nat.pow 2 k.s, Nat.pow 2 k.s, Nat.pow 2 k.s, Nat.pow 2 k.s, Nat.pow 2 k.s, Nat.pow 2 k.s]

/-- The rows of the base values at the nodes `r, r + mm, …` (`h` of them), and the rows of `bias - value`. -/
def baseR (co si N mm h r : Nat) : List Pr :=
  (fun l : List (List Nat) => zipL (fun (i β : Nat) => (fun x : Nat => Pr.mk x (Nat.sub (Nat.mul (Nat.mul 2 β) (rep Q.F h)) x)) (catL Q.F (mapL (fun b : List Nat => nthL 0 b i) l)))
      (iota 0 7) (biases k)) (mapL (fun i : Nat => baseD k co si N (Nat.add r (Nat.mul mm i))) (iota 0 h))

/- ### `G` -/

/-- The seven coefficients of a wave, one part. -/
def coefs (f : ℤ × ℤ → ℤ) (w : IntWave) : List ℤ :=
  [Int.mul 3 (f w.c), f (w.α.getD 0 (0, 0)), f (w.β.getD 0 (0, 0)), f (w.α.getD 1 (0, 0)), f (w.β.getD 1 (0, 0)), f (w.α.getD 2 (0, 0)), f (w.β.getD 2 (0, 0))]

/-- `Σ C_m b_m + Σ |C_m| bias_m`. -/
def comb (C : List ℤ) (R : List Pr) : Nat := sumL (zipL (fun (z : ℤ) (x : Pr) => Nat.add (Nat.mul (Int.toNat z) x.re) (Nat.mul (Int.toNat (Int.neg z)) x.im)) C R)
def biasS (C : List ℤ) (B : List Nat) : Nat := sumL (zipL (fun (z : ℤ) (β : Nat) => Nat.mul (Int.natAbs z) β) C B)

/-- `K_|p| K_|q|` -/
def kk (w : IntWave) : Nat := Nat.mul (Sound.Bounds.KI (Int.natAbs w.p)) (Sound.Bounds.KI (Int.natAbs w.q))
/-- `2^a λ`, rounded down. -/
def mu (w : IntWave) : Nat := Nat.div (Nat.mul (Nat.pow 2 k.a) 506306251562500) (kk w)

/-- One part of `G` on all turns, bias `2^(Q.sm + 2)`; `h = n/6`. -/
def rowG (h : Nat) (R : List Pr) (C : List ℤ) (μ : Nat) : Nat :=
  Nat.mul (rep (Nat.mul h Q.F) 6) (Nat.land (Nat.shiftRight (Nat.sub (Nat.add (Nat.mul μ (comb C R)) (Nat.mul (Nat.add (Nat.pow 2 (Nat.add (Nat.add Q.sm 2) k.t)) (Nat.pow 2 (Nat.sub k.t 1))) (rep Q.F h)))
    (Nat.mul (Nat.mul μ (biasS C (biases k))) (rep Q.F h))) k.t) (Nat.mul (Nat.sub (Nat.pow 2 (Nat.add Q.sm 3)) 1) (rep Q.F h)))

/- ### The product -/

/-- `V - 1`, signed with a last digit 1, from a chunk of the table of `E`. -/
def sgE (e : Pr) : Pr :=
  Pr.mk (Nat.add e.re (Nat.sub (Nat.pow 2 (Nat.mul (Nat.mul 47 Q.F) Q.c)) (Nat.mul (Nat.mul 3 (Nat.pow 2 Q.se)) (rep (Nat.mul 47 Q.F) Q.c))))
    (Nat.add e.im (Nat.sub (Nat.pow 2 (Nat.mul (Nat.mul 47 Q.F) Q.c)) (Nat.mul (Nat.pow 2 (Nat.add Q.se 1)) (rep (Nat.mul 47 Q.F) Q.c))))

/-- The products of one wave, chunk by chunk, cut (step 48). -/
def cuts (G : Pr) (e : List Pr) : List Pr := mapL (cutX Q.con) (prodC Q.con G (mapL (sgE Q) e))

/-- The chunks of a row joined, `F` bits a digit; bias `bX`. -/
def join (l : List Nat) : Nat := catL (Nat.mul k.F Q.c) (mapL (fun y : Nat => Nat.mod y (Nat.sub (Nat.pow 2 (Nat.sub (Nat.mul 48 Q.F) k.F)) 1)) l)

/- ### The nodes with `sin 3β = 0` -/

/-- `2^sm z λ π/(√3·2^20)` to the nearest integer for `z ≥ 0`; the long numeral is `2^160 π√3`. -/
def poleN (w : IntWave) (z : Nat) : Nat :=
  (fun D : Nat => Nat.div (Nat.add (Nat.mul (Nat.mul (Nat.mul 2 z) 506306251562500) (Nat.mul 7952612221854180428156873215033002147388781540663 (Nat.pow 2 k.sm))) D) (Nat.mul 2 D))
    (Nat.mul (Nat.mul 3 (kk w)) (Nat.pow 2 180))
/-- The numbers `j` at the directions `60° a`. -/
def jas (w : IntWave) : List ℤ :=
  [Int.sub (Int.mul 2 w.q) w.p, Int.sub w.q (Int.mul 2 w.p), Int.sub (Int.neg w.p) w.q, Int.sub w.p (Int.mul 2 w.q), Int.sub (Int.mul 2 w.p) w.q, Int.add w.p w.q]
/-- The six values with bias `2^sm`, `h` places apart; `x` a part of `c`. -/
def poleR (h : Nat) (w : IntWave) (x : ℤ) : Nat :=
  catL (Nat.mul k.F h) (mapL (fun j : ℤ => (fun z : ℤ => Nat.sub (Nat.add (Nat.pow 2 k.sm) (poleN k w (Int.toNat z))) (poleN k w (Int.toNat (Int.neg z)))) (Int.mul x j)) (jas w))

/- ### The table -/

/-- One row: the joined chunks with the bias `2^sm`, and at the class 0 the six values. -/
def rowO (h r : Nat) (w : IntWave) (x : ℤ) (l : List Nat) : Nat :=
  @Nat.rec (fun _ => Nat)
    (Nat.sub (Nat.add (join Q k l) (poleR k h w x)) (Nat.add (Nat.mul (Nat.sub (Nat.pow 2 (Nat.sub (Nat.sub Q.F 2) (Nat.sub (Nat.add Q.sm (Nat.add Q.se 1)) Q.sx))) (Nat.pow 2 k.sm)) (rep k.F (Nat.mul h 6)))
      (Nat.mul (Nat.pow 2 k.sm) (rep (Nat.mul k.F h) 6))))
    (fun _ _ => Nat.sub (join Q k l) (Nat.mul (Nat.sub (Nat.pow 2 (Nat.sub (Nat.sub Q.F 2) (Nat.sub (Nat.add Q.sm (Nat.add Q.se 1)) Q.sx))) (Nat.pow 2 k.sm)) (rep k.F (Nat.mul h 6)))) r

/-- One wave at one class of nodes. -/
def waveF (h r : Nat) (R : List Pr) (w : IntWave) (e : List Pr) : Pr :=
  (fun l : List Pr => Pr.mk (rowO Q k h r w w.c.1 (mapL Pr.re l)) (rowO Q k h r w w.c.2 (mapL Pr.im l)))
    (cuts Q (Pr.mk (rowG Q k h R (coefs (fun z : ℤ × ℤ => z.2) w) (mu k w)) (rowG Q k h R (coefs (fun z : ℤ × ℤ => Int.neg z.1) w) (mu k w))) e)

/-- The kernel's description of the waves. -/
def wavesI (gs : List (List IntWave)) : List (List PairCert.Wave) := mapL (mapL (fun w : IntWave => PairCert.Wave.mk (Int.natAbs w.q) (decide (0 ≤ w.q)))) gs

/-- The offsets `x₁, x₂` for the circle of radius 1: `(12·2^160·cos + …)`, rounded; the numeral is `2^160 π√3`. -/
def offF (f : Nat) : Off :=
  (fun w : Cs => (fun g : Nat → Nat => Off.mk f (g w.c) (g w.s))
    (fun v : Nat => Nat.div (Nat.add (Nat.mul (Nat.mul (Nat.pow 2 (Nat.add Q.su 1)) 7952612221854180428156873215033002147388781540663) v) (Nat.mul 3 (Nat.pow 2 320))) (Nat.mul 6 (Nat.pow 2 320)))) (csU f)

/-- One class of nodes: `G` holds the small tables of `Q`, `co`, `si` the rows of cosines and sines at the nodes. -/
def classF (G : Glob) (gs : List (List IntWave)) (co si N mm h r : Nat) : List (List Pr) :=
  (fun (R : List Pr) (o : Off) =>
    zipL (fun (g : List IntWave) (e : List (List Pr)) => zipL (waveF Q k h r R) g e) gs
      (eTable Q.con G.groups (mapL (powers Q.con G.cs G.sn G.cl G.sl G.one G.zero) (wChunks Q.con G.sinT G.cosT o.x1 o.x2))))
    (baseR Q k co si N mm h r) (offF Q (Nat.mul r (Nat.pow 2 (Nat.sub 20 Q.L))))

/-- **The circle table.** -/
def circF (G : Glob) (gs : List (List IntWave)) : Circ :=
  (fun (q : Pr) (N n : Nat) => (fun co si : Nat => mapL (classF Q k G gs co si N (Nat.div N n) (Nat.div n 6)) (iota 0 (Nat.div N n)))
      (rowC k.F0 (Nat.pow 2 k.s) (Nat.mul k.b0 k.m0) q.re q.im) (rowSn k.F0 (Nat.pow 2 k.s) (Nat.mul k.b0 k.m0) q.re q.im))
    (quarter k.F0 (Nat.pow 2 k.s) Q.L k.b0 k.m0) (Nat.mul 12 (Nat.pow 2 Q.L)) (Nat.mul Q.c Q.nc)

/- ### The small tables of `Q` -/

/-- `2^su/f`, rounded. -/
def coefF (su f : Nat) : Nat := Nat.div (Nat.add (Nat.pow 2 su) (Nat.div f 2)) f
/-- `j!, (j+2)!, …` (`M` numbers) from `x = j!`. -/
def facsF (j M x : Nat) : List Nat :=
  @Nat.rec (fun _ => Nat → Nat → List Nat) (fun _ _ => List.nil) (fun _ ih j x => List.cons x (ih (Nat.add j 2) (Nat.mul (Nat.mul x (Nat.succ j)) (Nat.add j 2)))) M j x

/-- `n = 12·2^J` turns, blocks of `b` points, `m` blocks in a quarter, `M` terms of the series before the last one. -/
def globF (P : Par) (J b m M : Nat) (tr : Trig) (groups : List (List PairCert.Wave)) : Glob :=
  (fun (q : Pr) (r : Nat) (c s : List Nat) =>
      Glob.mk (rowSn P.F (Nat.pow 2 P.su) (Nat.mul b m) q.re q.im) (rowC P.F (Nat.pow 2 P.su) (Nat.mul b m) q.re q.im) (takeL c M) (takeL s M)
        (Nat.mul (Nat.add (nthL 0 c M) (Nat.pow 2 (Nat.add P.su 1))) r) (Nat.mul (Nat.add (nthL 0 s M) (Nat.pow 2 (Nat.add P.su 1))) r)
        (Nat.mul (Nat.mul 3 (Nat.pow 2 P.su)) r) (Nat.mul (Nat.pow 2 (Nat.add P.su 1)) r) tr groups)
    (quarter P.F (Nat.pow 2 P.su) J b m) (rep P.F P.c) (mapL (coefF P.su) (facsF 0 (Nat.succ M) 1)) (mapL (coefF P.su) (facsF 1 (Nat.succ M) 1))

end

end E99Hoop.Slim.S02
