module

public import E99Hoop.Slim.S02.CircS
public import E99Hoop.Slim.S04.Pos

@[expose] public section

/-!
# The circle table for any list of factors: the function

`circF` with `kn0²/(kn|p| kn|q|)` in the place of the factor for 48 positions, `K = [kn0, kn1, …]`; written by a script from `CircF`, `CircS`.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.Slim.S02.Kn

open E99Hoop.PairCert

noncomputable section

variable (K : List ℕ) (Q : Par) (k : CP)

/-- `kn_i`, `kn_0²`. -/
def kn (i : Nat) : Nat := nthL 1 K i
def kz : Nat := Nat.mul (kn K 0) (kn K 0)

/-- `kn_|p| kn_|q|` -/
def kk (w : IntWave) : Nat := Nat.mul (kn K (Int.natAbs w.p)) (kn K (Int.natAbs w.q))
/-- `2^a λ`, rounded down. -/
def mu (w : IntWave) : Nat := Nat.div (Nat.mul (Nat.pow 2 k.a) (kz K)) (kk K w)

/-- `2^sm z λ π/(√3·2^20)` to the nearest integer for `z ≥ 0`; the long numeral is `2^160 π√3`. -/
def poleN (w : IntWave) (z : Nat) : Nat :=
  (fun D : Nat => Nat.div (Nat.add (Nat.mul (Nat.mul (Nat.mul 2 z) (kz K)) (Nat.mul 7952612221854180428156873215033002147388781540663 (Nat.pow 2 k.sm))) D) (Nat.mul 2 D))
    (Nat.mul (Nat.mul 3 (kk K w)) (Nat.pow 2 180))
/-- The six values with bias `2^sm`, `h` places apart; `x` a part of `c`. -/
def poleR (h : Nat) (w : IntWave) (x : ℤ) : Nat :=
  catL (Nat.mul k.F h) (mapL (fun j : ℤ => (fun z : ℤ => Nat.sub (Nat.add (Nat.pow 2 k.sm) (poleN K k w (Int.toNat z))) (poleN K k w (Int.toNat (Int.neg z)))) (Int.mul x j)) (jas w))

/-- One row: the joined chunks with the bias `2^sm`, and at the class 0 the six values. -/
def rowO (h r : Nat) (w : IntWave) (x : ℤ) (l : List Nat) : Nat :=
  @Nat.rec (fun _ => Nat)
    (Nat.sub (Nat.add (join Q k l) (poleR K k h w x)) (Nat.add (Nat.mul (Nat.sub (Nat.pow 2 (Nat.sub (Nat.sub Q.F 2) (Nat.sub (Nat.add Q.sm (Nat.add Q.se 1)) Q.sx))) (Nat.pow 2 k.sm)) (rep k.F (Nat.mul h 6)))
      (Nat.mul (Nat.pow 2 k.sm) (rep (Nat.mul k.F h) 6))))
    (fun _ _ => Nat.sub (join Q k l) (Nat.mul (Nat.sub (Nat.pow 2 (Nat.sub (Nat.sub Q.F 2) (Nat.sub (Nat.add Q.sm (Nat.add Q.se 1)) Q.sx))) (Nat.pow 2 k.sm)) (rep k.F (Nat.mul h 6)))) r

/-- One wave at one class of nodes. -/
def waveF (h r : Nat) (R : List Pr) (w : IntWave) (e : List Pr) : Pr :=
  (fun l : List Pr => Pr.mk (rowO K Q k h r w w.c.1 (mapL Pr.re l)) (rowO K Q k h r w w.c.2 (mapL Pr.im l)))
    (cuts Q (Pr.mk (rowG Q k h R (coefs (fun z : ℤ × ℤ => z.2) w) (mu K k w)) (rowG Q k h R (coefs (fun z : ℤ × ℤ => Int.neg z.1) w) (mu K k w))) e)

/-- One class of nodes: `G` holds the small tables of `Q`, `co`, `si` the rows of cosines and sines at the nodes. -/
def classF (G : Glob) (gs : List (List IntWave)) (co si N mm h r : Nat) : List (List Pr) :=
  (fun (R : List Pr) (o : Off) =>
    zipL (fun (g : List IntWave) (e : List (List Pr)) => zipL (waveF K Q k h r R) g e) gs
      (eTable Q.con G.groups (mapL (powers Q.con G.cs G.sn G.cl G.sl G.one G.zero) (wChunks Q.con G.sinT G.cosT o.x1 o.x2))))
    (baseR Q k co si N mm h r) (offF Q (Nat.mul r (Nat.pow 2 (Nat.sub 20 Q.L))))

/-- **The circle table.** -/
def circK (G : Glob) (gs : List (List IntWave)) : Circ :=
  (fun (q : Pr) (N n : Nat) => (fun co si : Nat => mapL (classF K Q k G gs co si N (Nat.div N n) (Nat.div n 6)) (iota 0 (Nat.div N n)))
      (rowC k.F0 (Nat.pow 2 k.s) (Nat.mul k.b0 k.m0) q.re q.im) (rowSn k.F0 (Nat.pow 2 k.s) (Nat.mul k.b0 k.m0) q.re q.im))
    (quarter k.F0 (Nat.pow 2 k.s) Q.L k.b0 k.m0) (Nat.mul 12 (Nat.pow 2 Q.L)) (Nat.mul Q.c Q.nc)

/- ### The true values -/

/-- `λ = kn₀²/(kn_|p| kn_|q|)` -/
def lam (w : IntWave) : ℝ := (kz K : ℝ) / (kk K w : ℝ)

/-- One part of `G = -(i/2)κ`: `f` is the imaginary part for the real one, minus the real part for the imaginary one. -/
def gpart (f : ℤ × ℤ → ℤ) (w : IntWave) (β : ℝ) : ℝ := lam K w / 2 ^ 21 * ∑ m ∈ Finset.range 7, (((coefs f w).getD m 0 : ℤ) : ℝ) * bv β m

/-- The value at the direction `60° a`; `x` a part of `c`. -/
def poleV (w : IntWave) (x : ℤ) (a : ℕ) : ℝ := lam K w * x * (((jas w).getD a 0 : ℤ) : ℝ) * (π / √3) / 2 ^ 20

/-- `Σ_j s_j·s_(j+n)` -/
def nm (s : List ℤ) (n : ℕ) : ℤ := ((List.range s.length).map fun j : ℕ => s.getD j 0 * s.getD (j + n) 0).sum

/-- What is asked of a wave: `K` holds the sums of `s`, the factor is at most `6/5`. -/
structure WOK (s : List ℤ) (w : IntWave) : Prop where
  p0 : 0 ≤ w.p
  deg : w.α.length = 3
  sI : ((coefs fI w).map Int.natAbs).sum ≤ 147456
  sN : ((coefs fN w).map Int.natAbs).sum ≤ 147456
  n0 : nm s 0 = kn K 0
  np : nm s w.p.natAbs = kn K w.p.natAbs
  nq : nm s w.q.natAbs = kn K w.q.natAbs
  k0 : 0 < kn K 0
  kpos : 0 < kk K w
  lam6 : 5 * kz K ≤ 6 * kk K w

instance (s : List ℤ) (w : IntWave) : Decidable (WOK K s w) :=
  decidable_of_iff (0 ≤ w.p ∧ w.α.length = 3 ∧ ((coefs fI w).map Int.natAbs).sum ≤ 147456 ∧ ((coefs fN w).map Int.natAbs).sum ≤ 147456 ∧ nm s 0 = kn K 0 ∧
      nm s w.p.natAbs = kn K w.p.natAbs ∧ nm s w.q.natAbs = kn K w.q.natAbs ∧ 0 < kn K 0 ∧ 0 < kk K w ∧ 5 * kz K ≤ 6 * kk K w)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩, fun ⟨a, b, c, d, e, f, g, h, i, j⟩ => ⟨a, b, c, d, e, f, g, h, i, j⟩⟩

/-- The waves in groups, their coefficients changed by `s`. -/
def groupsC (s : List ℤ) (T : List IntWave) : List (List WaveCoef) := (groupsI T).map fun g : List IntWave => g.map fun r : IntWave => S04.chg s r.toCoef

theorem groupsC_getD (s : List ℤ) (T : List IntWave) (p : ℕ) : (groupsC s T).getD p [] = ((groupsI T).getD p []).map fun r : IntWave => S04.chg s r.toCoef :=
  List.getD_map (groupsI T) [] (fun g : List IntWave => g.map fun r : IntWave => S04.chg s r.toCoef)

theorem groupsC_flatten (s : List ℤ) (T : List IntWave) : (groupsC s T).flatten = (groupsI T).flatten.map fun r : IntWave => S04.chg s r.toCoef := by
  rw [groupsC, List.map_flatten]

end

end E99Hoop.Slim.S02.Kn
