module

public import E99Hoop.Cert.RealsKernel
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-!
# The kernel function for the small tables of a layout (push PAIRCERT, task I)

`smallOK … = true` gives every field of `TabOK` but the circle table and the groups; the proof: `SmallTab.lean`. The function is evaluated once a layout, by `decide +kernel`.

A row of cosines (or sines) at the `N = 12·2^J` multiples of `30°/2^J`, with scale and bias `S`, is put together from its first quarter: `c, -s, -c, s` (`s, c, -s, -c`).
The quarter: `m` blocks of `b` points; the first point of a block by `csGo`, the next ones by `rotC` with the table entry of `30°/2^J`; each value is rounded to the nearest integer.
What the generator must supply: `M` terms of the series, `J` with `n = 12·2^J`, `b`, `m` with `b m = 3·2^J`, `b ≤ 448`, `eT = en/ed`, `rest`.
-/

set_option autoImplicit false

namespace E99Hoop.PairCert

/-- `S·v/2^160` to the nearest integer. -/
def rnd (S v : Nat) : Nat := Nat.shiftRight (Nat.add (Nat.mul S v) (Nat.pow 2 159)) 160

/-- `w`, `w` turned once by `t`, … (`k` points). -/
def turnsL (t : Cs) (k : Nat) (w : Cs) : List Cs := @Nat.rec (fun _ => Cs → List Cs) (fun _ => List.nil) (fun _ ih w => List.cons w (ih (rotC t w))) k w

/-- The angle `30°/2^J`. -/
def stepC (J : Nat) : Cs := nthL (Cs.mk 0 0) (tabAt J) 0

/-- One block of a quarter, cosines and sines. -/
def blockQ (F S J b z : Nat) : Pr :=
  (fun l : List Cs => Pr.mk (catL F (mapL (fun w : Cs => rnd S w.c) l)) (catL F (mapL (fun w : Cs => rnd S w.s) l))) (turnsL (stepC J) b (csGo (tabAt J) (Nat.mul b z)))

/-- The first quarter. -/
def quarter (F S J b m : Nat) : Pr :=
  (fun l : List Pr => Pr.mk (catL (Nat.mul F b) (mapL Pr.re l)) (catL (Nat.mul F b) (mapL Pr.im l))) (mapL (blockQ F S J b) (iota 0 m))

/-- The whole rows from the quarters `u` (cosines) and `v` (sines), `q` places each. -/
def rowC (F S q u v : Nat) : Nat :=
  Nat.sub (Nat.add (Nat.add (Nat.mul S (rep F (Nat.mul 4 q))) u) (Nat.mul v (Nat.pow 2 (Nat.mul F (Nat.mul 3 q)))))
    (Nat.add (Nat.mul v (Nat.pow 2 (Nat.mul F q))) (Nat.mul u (Nat.pow 2 (Nat.mul F (Nat.mul 2 q)))))
def rowSn (F S q u v : Nat) : Nat :=
  Nat.sub (Nat.add (Nat.add (Nat.mul S (rep F (Nat.mul 4 q))) v) (Nat.mul u (Nat.pow 2 (Nat.mul F q))))
    (Nat.add (Nat.mul v (Nat.pow 2 (Nat.mul F (Nat.mul 2 q)))) (Nat.mul u (Nat.pow 2 (Nat.mul F (Nat.mul 3 q)))))

/-- The row `s` of sines and the row `c` of cosines are the ones above. -/
def circleOK (F S J b m s c : Nat) : Bool :=
  (fun Q : Pr => andB (Nat.beq s (rowSn F S (Nat.mul b m) Q.re Q.im)) (Nat.beq c (rowC F S (Nat.mul b m) Q.re Q.im))) (quarter F S J b m)

/-- The digit `i` of `x`. -/
def digN (F x i : Nat) : Nat := Nat.mod (Nat.shiftRight x (Nat.mul F i)) (Nat.pow 2 F)

/-- The conditions on the parameters. -/
def goodOK (P : Par) : Bool :=
  (fun sX k0 : Nat =>
    decide (3 ≤ P.c) && decide (P.c ≤ 45) && decide (0 < P.nc) && decide (P.nc % 3 = 0) && decide (24 ≤ P.su) && decide (2 * P.su + 3 ≤ P.F) && decide (8 ≤ P.se) && decide (P.se < P.su) &&
      decide (10 ≤ P.sw) && decide (P.sm + P.sw + 4 ≤ P.F) && decide (P.sm + P.se + 6 ≤ P.F) && decide (20 ≤ P.sm) && decide (16 ≤ P.sx) && decide (P.sx + 2 ≤ P.sm + P.se) &&
      decide (P.sx ≤ P.F - 2 - sX) && decide (P.F - 2 - sX ≤ P.sx + 4) && decide (1024 ≤ P.tt) && decide (81 * (2 * k0) < 2 ^ (P.F - 1)) && decide (2 ^ (P.sx + 8) * P.tt < 2 ^ P.F) &&
      decide (12 * 2 ^ P.L % (P.c * P.nc) = 0) && decide (12 * 2 ^ 20 % (P.c * P.nc) = 0) && decide (P.L ≤ 20 + P.ff) && decide (P.sw ≤ 3 * (20 + P.ff - P.L)))
    (P.sm + (P.se + 1) - P.sx) (2 ^ (P.sx + 4) * (P.tt * P.tt))

/-- `|x - 2^su/f| ≤ 1`. -/
def coefOK (su x f : Nat) : Bool := decide (x * f ≤ 2 ^ su + f) && decide (2 ^ su ≤ x * f + f)

/-- The series and the turns. -/
def powOK (P : Par) (G : Glob) (M J b m : Nat) : Bool :=
  decide (P.c * P.nc = 12 * 2 ^ J) && decide (J ≤ 20) && decide (b * m = 3 * 2 ^ J) && decide (0 < b) && decide (b ≤ 448) && decide (P.su ≤ 100) &&
    decide (G.cs.length = M) && decide (G.sn.length = M) && decide (4 ≤ M) && decide (M ≤ 12) &&
    decide (∀ i < M, coefOK P.su (G.cs.getD i 0) (2 * i).factorial = true ∧ coefOK P.su (G.sn.getD i 0) (2 * i + 1).factorial = true) &&
    (decide (2 ^ (P.su + 1) ≤ G.cl % 2 ^ P.F) && decide (G.cl = G.cl % 2 ^ P.F * rep P.F P.c) && coefOK P.su (G.cl % 2 ^ P.F - 2 ^ (P.su + 1)) (2 * M).factorial) &&
    (decide (2 ^ (P.su + 1) ≤ G.sl % 2 ^ P.F) && decide (G.sl = G.sl % 2 ^ P.F * rep P.F P.c) && coefOK P.su (G.sl % 2 ^ P.F - 2 ^ (P.su + 1)) (2 * M + 1).factorial) &&
    decide (G.one = 3 * 2 ^ P.su * rep P.F P.c) && decide (G.zero = 2 ^ (P.su + 1) * rep P.F P.c) &&
    decide (91 ^ (2 * M + 2) * 2 ^ P.su ≤ 100 ^ (2 * M + 2) * (2 * M + 2).factorial) &&
    circleOK P.F (2 ^ P.su) J b m G.sinT G.cosT

/-- `|S·v/2^160 rounded - S·(true value)| ≤ en/ed`, the value `v` right to `4096/2^160`. -/
def eOK (S en ed v : Nat) : Bool :=
  decide (ed * (rnd S v * 2 ^ 160 + S * 4096) ≤ ed * (S * v) + en * 2 ^ 160) && decide (ed * (S * v + S * 4096) ≤ ed * (rnd S v * 2 ^ 160) + en * 2 ^ 160)

/-- The cosines and sines of the 48 positions. -/
def posOK (P : Par) (tr : Trig) (xs : List XRow) (en ed : Nat) : Bool :=
  (fun A B : Nat =>
    decide (0 < ed) && decide (en ≤ ed) && decide (2 * P.tt < 2 ^ P.F) && decide (P.tt ≤ 2 ^ 100) && circleOK P.F P.tt 2 12 1 B A &&
      allL (fun w : Cs => eOK P.tt en ed w.c && eOK P.tt en ed w.s) (turnsL (stepC 2) 12 (csGo (tabAt 2) 0)) &&
      allL (fun q : Nat => decide (tr.c.getD q 0 = catL P.F (mapL (fun y : Nat => digN P.F A (q * y % 48)) (iota 0 48)) ∧
        tr.s.getD q 0 = catL P.F (mapL (fun y : Nat => digN P.F B (q * y % 48)) (iota 0 48)) ∧ tr.s'.getD q 0 + tr.s.getD q 0 = 2 * P.tt * rep P.F 48)) (iota 0 5) &&
      decide (xs.length = 25) && allL (fun x : Nat => decide ((xs.getD x ⟨[], []⟩).a = mapL (fun p : Nat => digN P.F A (p * x % 48)) (iota 0 5) ∧
        (xs.getD x ⟨[], []⟩).b = mapL (fun p : Nat => digN P.F B (p * x % 48)) (iota 0 5))) (iota 0 25))
    (tr.c.getD 1 0) (tr.s.getD 1 0)

/-- `1000·d4(1/2)` from the constants in thousandths. -/
def d4H (cn : KConst) : Nat :=
  cn.k40 + 4 * cn.k31 + 6 * (cn.k22 + cn.k21) + 4 * (cn.k13 + 3 * cn.k12 + cn.k11) + (cn.k04 + 6 * cn.k03 + 7 * cn.k02 + cn.k01)

/-- `a/b` in units of `2^-200`, rounded up. -/
def upS (a b : Nat) : Nat := a * 2 ^ 200 / b + 1

/-- Five quarters of all errors but that of the cubic between the turns: `K` waves, `gs = 3/10`, `eT = en/ed`, `a10` in thousandths, `π < 3.14159265358979323847`.
Every summand is rounded up in units of `2^-200`. -/
def restOK (P : Par) (cn : KConst) (a10 K en ed rest : Nat) : Bool :=
    decide (0 < P.tt) && decide (2560000 ≤ 2 ^ P.su) &&
      decide (5 * (upS (100 * K) (2 ^ P.sm) + upS 30 (2 ^ P.sw) + upS 36 (10 * 2 ^ P.se) + upS (36 * 2560) (10 * 2 ^ P.su) + upS (3 * K) (4 * 2 ^ P.sx) + upS (72 * en) (10 * ed * P.tt) +
        upS (18 * (2 * 314159265358979323847) ^ 4 * d4H cn) (128 * (12 * 2 ^ P.L * 10 ^ 20) ^ 4 * 1000) +
        upS ((11 * a10 + 10 * cn.k01) * 314159265358979323847) (10000 * 10 ^ 20 * 2 ^ (20 + P.ff))) ≤ 4 * (rest * 2 ^ 140))

/-- **All together.** -/
def smallOK (P : Par) (cn : KConst) (a10 : Nat) (G : Glob) (xs : List XRow) (M J b m en ed rest : Nat) : Bool :=
  goodOK P && powOK P G M J b m && posOK P G.tr xs en ed && restOK P cn a10 (G.groups.map List.length).sum en ed rest

end E99Hoop.PairCert
