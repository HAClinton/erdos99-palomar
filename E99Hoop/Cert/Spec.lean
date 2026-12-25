module

public import E99Hoop.Cert.Statement
public import E99Hoop.Cert.Kernel

@[expose] public section

/-!
# What the kernel function computes: the pieces of its correctness proof (push PAIRCERT)

Definitions and named statements only (`def … : Prop`); the proofs stand in files of their own. The chain:

1. **packs** (`IsPack`): a big number as a row of integer digits.
2. **the integer model** (`Gint`, `Xint`, `Yint`, `Vint`): what the digits are, rounding included; `XStage` and `TestStage` say that `shapeOK` computes it.
3. **the tables**: `EStage` (the powers of `U` and the table of `E` in the kernel), `CircOK`, `GlobOK` (literal tables).
4. **from the integers to the real function**: `RoundStage` (rounding errors), `CornerForm`, `InterpStage` (4-point interpolation), then `GridClaim`.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.PairCert

noncomputable section

/- ### 1. Packs -/

/-- `x = Σ_(i<n) f i·2^(w i)`, an identity between integers; nothing is said about the size of the digits. -/
def IsPack (w n x : ℕ) (f : ℕ → ℤ) : Prop := (x : ℤ) = ∑ i ∈ Finset.range n, f i * 2 ^ (w * i)

/- ### The parameters -/

namespace Par

variable (P : Par)

/-- turns -/
def n : ℕ := P.c * P.nc
/-- nodes of the circle table -/
def nn : ℕ := 12 * 2 ^ P.L
/-- classes of nodes -/
def mm : ℕ := 12 * 2 ^ P.L / (P.c * P.nc)
def sX : ℕ := P.sm + (P.se + 1) - P.sx
def tau : ℕ := 20 + P.ff - P.L
/-- units from turn to turn -/
def st : ℕ := 12 * 2 ^ 20 / (P.c * P.nc)
def bX : ℕ := 2 ^ (P.F - 2 - P.sX)
def kY : ℕ := 2 ^ (P.sx + 4) * P.tt
def k0 : ℕ := 2 ^ (P.sx + 4) * (P.tt * P.tt)

/-- The conditions on the parameters; for given numbers `by constructor <;> decide` or `norm_num`. -/
structure Good : Prop where
  c_lo : 3 ≤ P.c
  c_hi : P.c ≤ 45
  nc_pos : 0 < P.nc
  nc_three : 3 ∣ P.nc
  su_lo : 24 ≤ P.su
  su_hi : 2 * P.su + 3 ≤ P.F
  se_lo : 8 ≤ P.se
  se_hi : P.se < P.su
  sw_lo : 10 ≤ P.sw
  smsw : P.sm + P.sw + 4 ≤ P.F
  smse : P.sm + P.se + 6 ≤ P.F
  sm_lo : 20 ≤ P.sm
  sx_lo : 16 ≤ P.sx
  sx_hi : P.sx + 2 ≤ P.sm + P.se
  bx_sx : P.sx ≤ P.F - 2 - P.sX
  bx_hi : P.F - 2 - P.sX ≤ P.sx + 4
  tt_lo : 1024 ≤ P.tt
  tests : 81 * (2 * P.k0) < 2 ^ (P.F - 1)
  y_fits : 2 ^ (P.sx + 8) * P.tt < 2 ^ P.F
  nodes : P.c * P.nc ∣ 12 * 2 ^ P.L
  turns : P.c * P.nc ∣ 12 * 2 ^ 20
  L_hi : P.L ≤ 20 + P.ff
  tau_sw : P.sw ≤ 3 * P.tau

end Par

/- ### 2. The integer model -/

/-- Digits of the circle table: class, group, wave, turn; real and imaginary part. -/
abbrev Dig := ℕ → ℕ → ℕ → ℕ → ℤ × ℤ

/-- The number of waves in the groups. -/
def waveNum (groups : List (List Wave)) (p : ℕ) : ℕ := (groups.getD p []).length

/-- The circle table `T` holds the digits `td` (bias `2^sm`). -/
def CircHolds (P : Par) (groups : List (List Wave)) (T : Circ) (td : Dig) : Prop :=
  T.length = P.mm ∧ ∀ r < P.mm, (T.getD r []).length = 5 ∧ ∀ p < 5, ((T.getD r []).getD p []).length = waveNum groups p ∧
    ∀ i < waveNum groups p, IsPack P.F P.n (((T.getD r []).getD p []).getD i ⟨0, 0⟩).re (fun j => (td r p i j).1 + 2 ^ P.sm) ∧
      IsPack P.F P.n (((T.getD r []).getD p []).getD i ⟨0, 0⟩).im (fun j => (td r p i j).2 + 2 ^ P.sm)

/-- At every node the parts of all waves together are at most `2^sm/2`. -/
def CircBd (P : Par) (groups : List (List Wave)) (td : Dig) : Prop :=
  ∀ r < P.mm, ∀ j < P.n, 2 * ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p), (|(td r p i j).1| + |(td r p i j).2|) ≤ 2 ^ P.sm

/-- One table of `E` holds the digits `ed p i j` (chunks of `c` turns, step 47, bias `2^(se+1)`). -/
def ETabHolds (P : Par) (groups : List (List Wave)) (E : List (List (List Pr))) (ed : ℕ → ℕ → ℕ → ℤ × ℤ) : Prop :=
  E.length = 5 ∧ ∀ p < 5, (E.getD p []).length = waveNum groups p ∧ ∀ i < waveNum groups p, ((E.getD p []).getD i []).length = P.nc ∧
    ∀ z < P.nc, IsPack (47 * P.F) P.c (((E.getD p []).getD i []).getD z ⟨0, 0⟩).re (fun l => (ed p i (P.c * z + l)).1 + 2 ^ (P.se + 1)) ∧
      IsPack (47 * P.F) P.c (((E.getD p []).getD i []).getD z ⟨0, 0⟩).im (fun l => (ed p i (P.c * z + l)).2 + 2 ^ (P.se + 1))

/-- The digits of `E` are at most `(1 + 1/16)·2^se`. -/
def EBd (P : Par) (groups : List (List Wave)) (ed : ℕ → ℕ → ℕ → ℤ × ℤ) : Prop :=
  ∀ p < 5, ∀ i < waveNum groups p, ∀ j < P.n, 16 * |(ed p i j).1| ≤ 17 * 2 ^ P.se ∧ 16 * |(ed p i j).2| ≤ 17 * 2 ^ P.se

/-- What the nodes of a corner must satisfy; `cornerOf` gives it. -/
structure CornerGood (P : Par) (C : Corner) : Prop where
  pos : ∀ nd ∈ C.pos, nd.r < P.mm ∧ ∃ s < P.n, nd.s = P.F * s
  neg : ∀ nd ∈ C.neg, nd.r < P.mm ∧ ∃ s < P.n, nd.s = P.F * s
  bal : (C.pos.map Node.w).sum = (C.neg.map Node.w).sum
  wt : 4 * (C.pos.map Node.w).sum ≤ 11 * 2 ^ P.sw
  rot : C.rot < P.n

/-- `Σ w·(digit)` over nodes, one part. -/
def ndSum (P : Par) (f : ℕ → ℕ → ℤ) (l : List Node) (j : ℕ) : ℤ := (l.map fun nd : Node => (nd.w : ℤ) * f nd.r ((j + nd.s / P.F) % P.n)).sum

/-- The digits of `G` at a corner, scale `2^sm`. -/
def Gint (P : Par) (td : Dig) (C : Corner) (p i j : ℕ) : ℤ × ℤ :=
  ((ndSum P (fun r j => (td r p i j).1) C.pos j - ndSum P (fun r j => (td r p i j).1) C.neg j + 2 ^ (P.sw - 1)) / 2 ^ P.sw,
   (ndSum P (fun r j => (td r p i j).2) C.pos j - ndSum P (fun r j => (td r p i j).2) C.neg j + 2 ^ (P.sw - 1)) / 2 ^ P.sw)

/-- The digits of `X`, scale `2^sx`: the three corners `Cs`, the tables of `E` by their number. -/
def Xint (P : Par) (td ed : Dig) (Cs : List Corner) (p i j : ℕ) : ℤ × ℤ :=
  (((Cs.map fun C : Corner => (Gint P td C p i j).1 * (ed C.e p i ((j + C.rot) % P.n)).1 - (Gint P td C p i j).2 * (ed C.e p i ((j + C.rot) % P.n)).2).sum
      + 2 ^ (P.sX - 1)) / 2 ^ P.sX,
   ((Cs.map fun C : Corner => (Gint P td C p i j).1 * (ed C.e p i ((j + C.rot) % P.n)).2 + (Gint P td C p i j).2 * (ed C.e p i ((j + C.rot) % P.n)).1).sum
      + 2 ^ (P.sX - 1)) / 2 ^ P.sX)

/-- `+1` for `q ≥ 0`, `-1` for `q < 0`. -/
def Wave.sg (w : Wave) : ℤ := if w.up then 1 else -1

/-- `Y_p(y, j)`, scale `2^sx tt`, from any digits `X`; `ct j`, `sn j` are `tt cos(2πj/48)`, `tt sin(2πj/48)` rounded. -/
def Yint (groups : List (List Wave)) (ct sn : ℕ → ℤ) (X : ℕ → ℕ → ℕ → ℤ × ℤ) (p y j : ℕ) : ℤ × ℤ :=
  (∑ i ∈ Finset.range (waveNum groups p), ((X p i j).1 * ct (((groups.getD p []).getD i ⟨0, true⟩).q * y) -
      ((groups.getD p []).getD i ⟨0, true⟩).sg * (X p i j).2 * sn (((groups.getD p []).getD i ⟨0, true⟩).q * y)),
   ∑ i ∈ Finset.range (waveNum groups p), ((X p i j).2 * ct (((groups.getD p []).getD i ⟨0, true⟩).q * y) +
      ((groups.getD p []).getD i ⟨0, true⟩).sg * (X p i j).1 * sn (((groups.getD p []).getD i ⟨0, true⟩).q * y)))

/-- `V(x, y, j)`, scale `2^sx tt^2`; `σ = ±1` for the positions `x` and `-x`. -/
def Vint (groups : List (List Wave)) (ct sn : ℕ → ℤ) (X : ℕ → ℕ → ℕ → ℤ × ℤ) (σ : ℤ) (x y j : ℕ) : ℤ :=
  ∑ p ∈ Finset.range 5, ((Yint groups ct sn X p y j).1 * ct (p * x) - σ * (Yint groups ct sn X p y j).2 * sn (p * x))

/-- The six control values, for integers. -/
def Six (t f0 f1 f2 f3 : ℤ) : Prop :=
  f0 ≤ t ∧ -2 * f0 + 33 * f1 + 6 * f2 - f3 ≤ 36 * t ∧ -5 * f0 + 54 * f1 + 27 * f2 - 4 * f3 ≤ 72 * t ∧ -f0 + 9 * f1 + 9 * f2 - f3 ≤ 16 * t ∧
    -4 * f0 + 27 * f1 + 54 * f2 - 5 * f3 ≤ 72 * t ∧ -f0 + 6 * f1 + 33 * f2 - 2 * f3 ≤ 36 * t

/-- The rows of cosines and sines over the 48 positions hold `ct`, `sn`. -/
def TrigHolds (P : Par) (tr : Trig) (ct sn : ℕ → ℤ) : Prop :=
  ∀ q < 5, IsPack P.F 48 (tr.c.getD q 0) (fun y => ct (q * y) + P.tt) ∧ IsPack P.F 48 (tr.s.getD q 0) (fun y => sn (q * y) + P.tt) ∧
    IsPack P.F 48 (tr.s'.getD q 0) (fun y => P.tt - sn (q * y))

/-- `|ct|, |sn| ≤ tt`, and `ct² + sn²` is nearly `tt²`. -/
def TrigBd (P : Par) (ct sn : ℕ → ℤ) : Prop := ∀ j : ℕ, |ct j| ≤ P.tt ∧ |sn j| ≤ P.tt

/-- The pair of positions `x`, `-x`. -/
def XHolds (P : Par) (xr : XRow) (ct sn : ℕ → ℤ) (x : ℕ) : Prop :=
  xr.a.length = 5 ∧ xr.b.length = 5 ∧ ∀ p < 5, ((xr.a.getD p 0 : ℕ) : ℤ) = P.tt + ct (p * x) ∧ ((xr.b.getD p 0 : ℕ) : ℤ) = P.tt + sn (p * x)

/-- The shape fits: `A₁ + A₂ ≤ 180° - α`, and the angles `B` are at most `90°`. -/
def ShapeFits (P : Par) (a : ℕ) (offs : List Off) (s : Shape) : Prop :=
  3 * a + s.b1 + s.b2 ≤ 3 * 2 ^ 20 ∧ s.B1 ≤ 3 * 2 ^ (20 + P.ff) ∧ s.B2 ≤ 3 * 2 ^ (20 + P.ff) ∧ s.B3 ≤ 3 * 2 ^ (20 + P.ff) ∧ s.e2 < offs.length ∧ s.e3 < offs.length ∧ 0 < offs.length

/-- The products of the three corners, as `shapeOK` hands them to `groupY`. -/
def prods (P : Par) (T : Circ) (groups : List (List Wave)) (Es : List (List (List (List Pr)))) (a : ℕ) (s : Shape) : List (List (List Tr)) :=
  (fun c : List (List (List (List Tr))) => addC (nthL List.nil c 0) (addC (nthL List.nil c 1) (nthL List.nil c 2)))
    (mapL (cornerT P.con (twice P.con T) groups Es) (corners P.con a s))

/-- The chunks of products `c`, once cut, hold the digits `X` (step 48, bias `bX`). -/
def XTabHolds (P : Par) (groups : List (List Wave)) (c : List (List (List Tr))) (X : ℕ → ℕ → ℕ → ℤ × ℤ) : Prop :=
  c.length = 5 ∧ ∀ p < 5, (c.getD p []).length = waveNum groups p ∧ ∀ i < waveNum groups p, ((c.getD p []).getD i []).length = P.nc ∧
    ∀ z < P.nc, IsPack (48 * P.F) P.c (cutX P.con (((c.getD p []).getD i []).getD z ⟨0, 0, 0⟩)).re (fun l => (X p i (P.c * z + l)).1 + P.bX) ∧
      IsPack (48 * P.F) P.c (cutX P.con (((c.getD p []).getD i []).getD z ⟨0, 0, 0⟩)).im (fun l => (X p i (P.c * z + l)).2 + P.bX)

/-- All waves together: `Σ (|Re X| + |Im X|) ≤ 15·2^sx`, so `V` has room in its bias `k0 = 16·2^sx tt²` and `Y` in `kY = 16·2^sx tt`. (By `CircBd` and `EBd` the sum is
at most `(1/2)·3·(11/2)·(1/2)·(17/8) = 8.8` times `2^sx`, and roundings.) -/
def XBd (P : Par) (groups : List (List Wave)) (X : ℕ → ℕ → ℕ → ℤ × ℤ) : Prop :=
  ∀ j < P.n, ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p), (|(X p i j).1| + |(X p i j).2|) ≤ 15 * 2 ^ P.sx

/-- **Stage 1, packs:** the corners are good; the products of the three corners hold the digits `Xint`, and these are small. -/
def XStage : Prop :=
  ∀ (P : Par) (groups : List (List Wave)) (T : Circ) (td : Dig) (Es : List (List (List (List Pr)))) (ed : Dig) (a : ℕ) (offs : List Off) (s : Shape),
    P.Good → groups.length = 5 → CircHolds P groups T td → CircBd P groups td → Es.length = offs.length →
    (∀ e < Es.length, ETabHolds P groups (Es.getD e []) (ed e) ∧ EBd P groups (ed e)) → ShapeFits P a offs s →
    (∀ C ∈ corners P.con a s, CornerGood P C) ∧ XTabHolds P groups (prods P T groups Es a s) (Xint P td ed (corners P.con a s)) ∧
      XBd P groups (Xint P td ed (corners P.con a s))

/-- **Stage 2, packs:** from chunks that hold small digits `X` to the six tests at all turns `j` and positions `(±x, y)`. The left side is the second half of `shapeOK`. -/
def TestStage : Prop :=
  ∀ (P : Par) (groups : List (List Wave)) (tr : Trig) (ct sn : ℕ → ℤ) (xs : List XRow) (c : List (List (List Tr))) (X : ℕ → ℕ → ℕ → ℤ × ℤ) (t : ℕ),
    P.Good → groups.length = 5 → (∀ g ∈ groups, ∀ w ∈ g, w.q < 5) → (∀ g ∈ groups, g.length ≤ 9) → TrigHolds P tr ct sn → TrigBd P ct sn → t ≤ 2 * P.k0 →
    XTabHolds P groups c X → XBd P groups X → (∀ xr ∈ xs, ∃ x : ℕ, XHolds P xr ct sn x) →
    (fun Y : List Pr => allL (testX P.con t (Nat.add P.con.topA (Nat.mul t P.con.rA)) (Nat.add P.con.topA (Nat.mul (Nat.mul 6 t) P.con.rA))
        (Nat.mul P.con.tt (sumL (mapL Pr.re Y))) (Nat.mul P.con.tt (sumL (mapL Pr.im Y))) Y) xs) (zipL (groupY P.con tr) groups c) = true →
    ∀ xr ∈ xs, ∀ x : ℕ, XHolds P xr ct sn x → ∀ y < 48, ∀ j < P.n, ∀ σ : ℤ, σ = 1 ∨ σ = -1 →
      Six ((t : ℤ) - P.k0) (Vint groups ct sn X σ x y j) (Vint groups ct sn X σ x y ((j + 1) % P.n)) (Vint groups ct sn X σ x y ((j + 2) % P.n))
        (Vint groups ct sn X σ x y ((j + 3) % P.n))

/- ### 3. The tables -/

/-- The literal rows and coefficients behind the powers of `U`; `M` is the number of terms of the series before the last one. -/
structure PowOK (P : Par) (G : Glob) (M : ℕ) : Prop where
  sinT : ∃ f : ℕ → ℤ, IsPack P.F P.n G.sinT (fun j => f j + 2 ^ P.su) ∧ ∀ j < P.n, |(f j : ℝ) - 2 ^ P.su * Real.sin (2 * π * j / P.n)| ≤ 1
  cosT : ∃ f : ℕ → ℤ, IsPack P.F P.n G.cosT (fun j => f j + 2 ^ P.su) ∧ ∀ j < P.n, |(f j : ℝ) - 2 ^ P.su * Real.cos (2 * π * j / P.n)| ≤ 1
  cs_len : G.cs.length = M
  sn_len : G.sn.length = M
  cs : ∀ m < M, |((G.cs.getD m 0 : ℕ) : ℝ) - 2 ^ P.su / (2 * m).factorial| ≤ 1
  sn : ∀ m < M, |((G.sn.getD m 0 : ℕ) : ℝ) - 2 ^ P.su / (2 * m + 1).factorial| ≤ 1
  cl : ∃ v : ℤ, |(v : ℝ) - 2 ^ P.su / (2 * M).factorial| ≤ 1 ∧ IsPack P.F P.c G.cl (fun _ => v + 2 ^ (P.su + 1))
  sl : ∃ v : ℤ, |(v : ℝ) - 2 ^ P.su / (2 * M + 1).factorial| ≤ 1 ∧ IsPack P.F P.c G.sl (fun _ => v + 2 ^ (P.su + 1))
  one : IsPack P.F P.c G.one (fun _ => 2 ^ P.su + 2 ^ (P.su + 1))
  zero : IsPack P.F P.c G.zero (fun _ => 2 ^ (P.su + 1))
  M_lo : 4 ≤ M
  M_hi : M ≤ 12
  taylor : ((91 : ℝ) / 100) ^ (2 * M + 2) / (2 * M + 2).factorial ≤ 1 / 2 ^ P.su

/-- `x₁`, `x₂` of an offset `f` for the circle of radius `R`: `z = 4πR/√3`. -/
def OffOK (P : Par) (R : ℝ) (o : Off) : Prop :=
  |(o.x1 : ℝ) - 2 ^ (P.su + 1) * (4 * π * R / √3 / 8) * Real.cos (ang o.f)| ≤ 1 ∧ |(o.x2 : ℝ) - 2 ^ (P.su + 1) * (4 * π * R / √3 / 8) * Real.sin (ang o.f)| ≤ 1

/-- The phase of `E_(p, ±q)` at the point `R e(θ)`. -/
def phase (R θ : ℝ) (p : ℕ) (w : Wave) : ℝ := 4 * π * R / √3 * (p * Real.sin (θ + 2 * π / 3) + w.sg * w.q * Real.sin θ)

/-- **Stage 0:** the table of `E` that the kernel makes for one offset holds digits within `EE/2^su` (absolute, for the scale 1) of the truth. The number `EE` is to be found by the
proof (about 3000); it enters `ErrBound` below. -/
def EStage (EE : ℝ) : Prop :=
  ∀ (P : Par) (G : Glob) (M : ℕ) (R : ℝ) (o : Off), P.Good → PowOK P G M → 1 / 2 ≤ R → R ≤ 1 → OffOK P R o → o.f ≤ P.st → G.groups.length = 5 →
    (∀ g ∈ G.groups, ∀ w ∈ g, w.q < 5) →
    ∃ ed : ℕ → ℕ → ℕ → ℤ × ℤ,
      ETabHolds P G.groups (eTable P.con G.groups (mapL (powers P.con G.cs G.sn G.cl G.sl G.one G.zero) (wChunks P.con G.sinT G.cosT o.x1 o.x2))) ed ∧
      EBd P G.groups ed ∧
      ∀ p < 5, ∀ i < waveNum G.groups p, ∀ j < P.n,
        |((ed p i j).1 : ℝ) - 2 ^ P.se * Real.cos (phase R (2 * π * j / P.n + ang o.f) p ((G.groups.getD p []).getD i ⟨0, true⟩))| ≤ 1 + 2 ^ P.se * (EE / 2 ^ P.su) ∧
        |((ed p i j).2 : ℝ) - 2 ^ P.se * Real.sin (phase R (2 * π * j / P.n + ang o.f) p ((G.groups.getD p []).getD i ⟨0, true⟩))| ≤ 1 + 2 ^ P.se * (EE / 2 ^ P.su)

/-- `g_k(β) = W_k(e β) E_k(e(β)/2)`. -/
def gw (w : WaveCoef) (β : ℝ) : ℂ := w.W (e β) * w.E ((1 / 2 : ℝ) • e β)

/-- The kernel's description of the waves: `Ws` are five groups, `p` the number of the group. -/
def wavesOf (Ws : List (List WaveCoef)) : List (List Wave) := Ws.map fun g : List WaveCoef => g.map fun w : WaveCoef => ⟨w.q.natAbs, decide (0 ≤ w.q)⟩

/-- The groups are in order and small. -/
def WavesOK (Ws : List (List WaveCoef)) : Prop :=
  Ws.length = 5 ∧ ∀ p < 5, (Ws.getD p []).length ≤ 9 ∧ ∀ w ∈ Ws.getD p [], w.p = (p : ℤ) ∧ w.q.natAbs ≤ 4

/-- The wave number `i` of the group `p`. -/
def waveAt (Ws : List (List WaveCoef)) (p i : ℕ) : WaveCoef := (Ws.getD p []).getD i ⟨0, 0, 0, 0, fun _ => 0, fun _ => 0⟩

/-- The digits `td` of the circle table are right to one unit. -/
def CircOK (P : Par) (Ws : List (List WaveCoef)) (td : Dig) : Prop :=
  ∀ r < P.mm, ∀ p < 5, ∀ i < (Ws.getD p []).length, ∀ j < P.n,
    |((td r p i j).1 : ℝ) - 2 ^ P.sm * (gw (waveAt Ws p i) (2 * π * ((r + P.mm * j : ℕ) : ℝ) / P.nn)).re| ≤ 1 ∧
    |((td r p i j).2 : ℝ) - 2 ^ P.sm * (gw (waveAt Ws p i) (2 * π * ((r + P.mm * j : ℕ) : ℝ) / P.nn)).im| ≤ 1

/-- The rounded cosines of the positions are right to `eT`. -/
def TrigOK (P : Par) (ct sn : ℕ → ℤ) (eT : ℝ) : Prop :=
  ∀ j : ℕ, |(ct j : ℝ) - P.tt * Real.cos (2 * π * j / 48)| ≤ eT ∧ |(sn j : ℝ) - P.tt * Real.sin (2 * π * j / 48)| ≤ eT

/- ### 4. From the integers to the real function -/

/-- Fine units (`30°/2^(20 + ff)`) in radians. -/
def fine (P : Par) (x : ℕ) : ℝ := π / 6 * ((x : ℝ) / 2 ^ (20 + P.ff))

/-- The value at a corner in the direction `θ`, left along a side with the angles `Al, Bl`, reached along a side with `Ac, Bc`. -/
def cornerG' (g : ℝ → ℂ) (θ Al Bl Ac Bc : ℝ) : ℂ :=
  g (θ + Al + π / 2 + Bl) + g (θ + Al + π / 2 - Bl) - g (θ + 3 * π / 2 - Ac + Bc) - g (θ + 3 * π / 2 - Ac - Bc)

/-- `X_k`: the three corners at `ω`, `ω + 2A₃`, `ω + 2A₃ + 2A₁`. -/
def cornerX' (w : WaveCoef) (g : ℝ → ℂ) (ω R A₁ A₂ A₃ B₁ B₂ B₃ : ℝ) : ℂ :=
  (cornerG' g ω A₃ B₃ A₂ B₂ * w.E (R • e ω) + cornerG' g (ω + 2 * A₃) A₁ B₁ A₃ B₃ * w.E (R • e (ω + 2 * A₃)) +
    cornerG' g (ω + 2 * A₃ + 2 * A₁) A₂ B₂ A₁ B₁ * w.E (R • e (ω + 2 * A₃ + 2 * A₁))) / 2

/-- **The corner form** of the sum over three chords (exact): from `twoPath`. -/
def CornerForm : Prop :=
  ∀ (ws : List WaveCoef) (O : ℝ²) (ω α A₁ A₂ A₃ : ℝ), AngleShape α A₁ A₂ A₃ → circR α * Real.sin A₁ < 1 → circR α * Real.sin A₂ < 1 → circR α * Real.sin A₃ < 1 →
    circSum (tablePhi ws) O ω α A₁ A₃ = (ws.map fun w : WaveCoef => (w.E O * cornerX' w (gw w) ω (circR α) A₁ A₂ A₃ (Real.arccos (circR α * Real.sin A₁))
      (Real.arccos (circR α * Real.sin A₂)) (Real.arccos (circR α * Real.sin A₃))).re).sum

/-- The 4-point interpolation of `g` on the nodes `2πi/N`. -/
def lag4 (N : ℕ) (g : ℝ → ℂ) (β : ℝ) : ℂ :=
  let u : ℝ := β * N / (2 * π)
  let i : ℝ := (⌊u⌋ : ℝ)
  let x : ℝ := u - i
  ((-(x * (1 - x) * (2 - x) / 6) : ℝ) : ℂ) * g (2 * π * (i - 1) / N) + (((1 + x) * (1 - x) * (2 - x) / 2 : ℝ) : ℂ) * g (2 * π * i / N) +
    (((1 + x) * x * (2 - x) / 2 : ℝ) : ℂ) * g (2 * π * (i + 1) / N) + ((-((1 + x) * x * (1 - x) / 6) : ℝ) : ℂ) * g (2 * π * (i + 2) / N)

/-- The real number that the integers approximate: the corner form with interpolated `g_k`, at the turn `2πj/n` and the position `(x, y)`; `σ = ±1`. -/
def Vreal (P : Par) (Ws : List (List WaveCoef)) (a : ℕ) (s : Shape) (σ : ℤ) (x y j : ℕ) : ℝ :=
  ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (Ws.getD p []).length,
    ((waveAt Ws p i).E ((σ * (x : ℝ) / 48) • e 0 + ((y : ℝ) / 48) • e (π / 3)) *
      cornerX' (waveAt Ws p i) (lag4 P.nn (gw (waveAt Ws p i))) (2 * π * j / P.n) (circR (π / 6 + ang a)) (π / 6 + ang a + ang s.b1) (π / 6 + ang a + ang s.b2)
        (π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2)) (fine P s.B1) (fine P s.B2) (fine P s.B3)).re

/-- All rounding errors together, for the scale 1. `gs` bounds `Σ_k ‖g_k‖` at the nodes, `K` is the number of waves. By hand, before any slack:
`13 K/2^sm` (table and the cut of `G`), `37 gs/2^sw` (weights), `10.7 gs (1/2^se + EE/2^su)` (`E`), `0.71 K/2^sx` (the cut of `X`), `21.3 gs eT/tt` (cosines of the positions). -/
def ErrBound (P : Par) (EE eT gs : ℝ) (K : ℕ) : ℝ :=
  100 * K / 2 ^ P.sm + 100 * gs / 2 ^ P.sw + 12 * gs * (1 / 2 ^ P.se + EE / 2 ^ P.su) + 3 / 4 * K / 2 ^ P.sx + 24 * gs * eT / P.tt

/-- **Stage 3, rounding:** the integer model is within `ErrBound` of `Vreal`. -/
def RoundStage : Prop :=
  ∀ (P : Par) (Ws : List (List WaveCoef)) (td ed : Dig) (ct sn : ℕ → ℤ) (EE eT gs : ℝ) (a : ℕ) (offs : List Off) (s : Shape),
    P.Good → WavesOK Ws → CircOK P Ws td → CircBd P (wavesOf Ws) td → TrigOK P ct sn eT → 0 ≤ EE → EE ≤ 2 ^ P.su / 1000 → 0 ≤ eT → eT ≤ 1 → 0 ≤ gs → gs ≤ 1 →
    (∀ i : ℕ, (Ws.flatten.map fun w : WaveCoef => ‖gw w (2 * π * i / P.nn)‖).sum ≤ gs) → ShapeFits P a offs s → offsOK P.con a offs s = true →
    (∀ e < offs.length, ∀ p < 5, ∀ i < waveNum (wavesOf Ws) p, ∀ j < P.n,
        |((ed e p i j).1 : ℝ) - 2 ^ P.se * Real.cos (phase (circR (π / 6 + ang a)) (2 * π * j / P.n + ang (offs.getD e ⟨0, 0, 0⟩).f) p (((wavesOf Ws).getD p []).getD i ⟨0, true⟩))| ≤
          1 + 2 ^ P.se * (EE / 2 ^ P.su) ∧
        |((ed e p i j).2 : ℝ) - 2 ^ P.se * Real.sin (phase (circR (π / 6 + ang a)) (2 * π * j / P.n + ang (offs.getD e ⟨0, 0, 0⟩).f) p (((wavesOf Ws).getD p []).getD i ⟨0, true⟩))| ≤
          1 + 2 ^ P.se * (EE / 2 ^ P.su)) →
    ∀ (σ : ℤ) (x y j : ℕ), (σ = 1 ∨ σ = -1) → j < P.n →
      |(Vint (wavesOf Ws) ct sn (Xint P td ed (corners P.con a s)) σ x y j : ℝ) / (2 ^ P.sx * (P.tt : ℝ) ^ 2) - Vreal P Ws a s σ x y j| ≤ ErrBound P EE eT gs Ws.flatten.length

/-- The eleven constants `cji` bound the derivatives of the table `ws` as it stands (here the changed one), and `D1` its first derivatives. -/
structure ChBounds (ws : List WaveCoef) (C : StepConst) (D1 : ℝ) : Prop where
  k40 : ∀ t : ℝ, derivSum ws 4 0 t ≤ C.c40
  k31 : ∀ t : ℝ, derivSum ws 3 1 t ≤ C.c31
  k22 : ∀ t : ℝ, derivSum ws 2 2 t ≤ C.c22
  k21 : ∀ t : ℝ, derivSum ws 2 1 t ≤ C.c21
  k13 : ∀ t : ℝ, derivSum ws 1 3 t ≤ C.c13
  k12 : ∀ t : ℝ, derivSum ws 1 2 t ≤ C.c12
  k11 : ∀ t : ℝ, derivSum ws 1 1 t ≤ C.c11
  k04 : ∀ t : ℝ, derivSum ws 0 4 t ≤ C.c04
  k03 : ∀ t : ℝ, derivSum ws 0 3 t ≤ C.c03
  k02 : ∀ t : ℝ, derivSum ws 0 2 t ≤ C.c02
  k01 : ∀ t : ℝ, derivSum ws 0 1 t ≤ C.c01
  first : ∀ t : ℝ, derivSum ws 1 0 t + derivSum ws 0 1 t ≤ D1

/-- **Stage 4, interpolation and the arcs:** `Vreal` is close to the sum over the three chords. `δ`: the error of the angles `B`; `D1`: a bound of the first derivative. -/
def InterpStage : Prop :=
  ∀ (P : Par) (Ws : List (List WaveCoef)) (C : StepConst) (D1 : ℝ) (a : ℕ) (offs : List Off) (s : Shape) (δ : ℝ), P.Good → WavesOK Ws → ChBounds Ws.flatten C D1 → 0 ≤ δ →
    ShapeFits P a offs s →
    AngleShape (π / 6 + ang a) (π / 6 + ang a + ang s.b1) (π / 6 + ang a + ang s.b2) (π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2)) →
    |fine P s.B1 - Real.arccos (circR (π / 6 + ang a) * Real.sin (π / 6 + ang a + ang s.b1))| ≤ δ →
    |fine P s.B2 - Real.arccos (circR (π / 6 + ang a) * Real.sin (π / 6 + ang a + ang s.b2))| ≤ δ →
    |fine P s.B3 - Real.arccos (circR (π / 6 + ang a) * Real.sin (π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2)))| ≤ δ →
    ∀ (σ : ℤ) (x y j : ℕ), (σ = 1 ∨ σ = -1) →
      |Vreal P Ws a s σ x y j - circSum (tablePhi Ws.flatten) ((σ * (x : ℝ) / 48) • e 0 + ((y : ℝ) / 48) • e (π / 3)) (2 * π * j / P.n) (π / 6 + ang a) (π / 6 + ang a + ang s.b1)
        (π - (π / 6 + ang a + ang s.b1) - (π / 6 + ang a + ang s.b2))| ≤ 6 * (3 / 128 * (2 * π / P.nn) ^ 4 * C.d4 (1 / 2)) + 6 * D1 * δ

/- ### 5. The two tables as groups of waves -/

/-- `p ≥ 0`, and `q ≥ 0` for `p = 0`: otherwise the wave `-k` with conjugate coefficients, which has the same `Φ` (`phi_cn`). -/
def normI (r : IntWave) : IntWave := if r.p < 0 ∨ (r.p = 0 ∧ r.q < 0) then r.cn else r

/-- The five groups `p = 0, …, 4`, each in the order of the table. -/
def groupsI (T : List IntWave) : List (List IntWave) := (List.range 5).map fun p : ℕ => (T.map normI).filter fun r : IntWave => decide (r.p = (p : ℤ))

/-- The groups of changed waves, the `Ws` of the statements above. -/
def groupsW (T : List IntWave) : List (List WaveCoef) := (groupsI T).map fun g : List IntWave => g.map fun r : IntWave => changed r.toCoef

/-- The groups give the same function. -/
def GroupPhi (T : List IntWave) : Prop := tablePhi (groupsW T).flatten = tablePhi ((T.map IntWave.toCoef).map changed)

end

end E99Hoop.PairCert
