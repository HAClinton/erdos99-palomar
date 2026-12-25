module

public import E99Hoop.Slim.S02.CircF

@[expose] public section

/-!
# The circle table as a function: what the pieces of the proof are about

`GoodF`: the conditions on the parameters of the computation; `WOK`: what is asked of a wave; `bv`, `gpart`: the true values of the base rows and of the two parts of `G`.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.Slim.S02

open E99Hoop.PairCert

noncomputable section

/-- The scale of the digits of `G` is `2^sg`. -/
def CP.sg (k : CP) : ℕ := k.a + k.s + 21 - k.t

/-- The conditions on the parameters. -/
structure GoodF (Q : Par) (k : CP) : Prop where
  good : Q.Good
  six : 6 ∣ Q.n
  L_hi : Q.L ≤ 20
  su_hi : Q.su ≤ 90
  b : k.b0 * k.m0 = 3 * 2 ^ Q.L
  b_lo : 0 < k.b0
  b_hi : k.b0 ≤ 448
  F0 : k.s + 2 ≤ k.F0
  s_hi : k.s ≤ 100
  bc : k.bc = k.s + Q.L + 1
  t_lo : 1 ≤ k.t
  t_hi : k.t ≤ k.a + k.s + 21
  sm_lo : 20 ≤ k.sm
  h1 : Q.L + k.sg ≤ Q.sm + 4
  h2 : Q.sm + 3 + k.t ≤ Q.F
  h3 : Q.sx + k.sg = k.sm + 1 + Q.sm
  h4 : k.sm + 5 ≤ k.sg
  h5 : k.sm + Q.L + 12 ≤ Q.se
  h6 : k.sm + 2 * Q.L + 4 ≤ k.s
  h7 : k.sm + Q.L + 3 ≤ k.a
  h8 : Q.sx + 13 ≤ Q.se
  h9 : Q.sx + 5 ≤ k.F
  h10 : k.F * (Q.c + 1) ≤ 48 * Q.F
  h11 : k.sm ≤ Q.sx

/-- The node `j` of the class `r`. -/
def nodeB (Q : Par) (r j : ℕ) : ℝ := 2 * π * ((r + Q.mm * j : ℕ) : ℝ) / Q.nn

/-- The base values at the direction `β` (`0` for `cot 3β` where the sine is `0`). -/
def bv (β : ℝ) (m : ℕ) : ℝ :=
  [Real.cos (3 * β) / Real.sin (3 * β), Real.cos (6 * β), Real.sin (6 * β), Real.cos (12 * β), Real.sin (12 * β), Real.cos (18 * β), Real.sin (18 * β)].getD m 0

/-- `λ = K₀²/(K_|p| K_|q|)` -/
def lam (w : IntWave) : ℝ := 506306251562500 / (kk w : ℝ)

/-- One part of `G = -(i/2)κ`: `f` is the imaginary part for the real one, minus the real part for the imaginary one. -/
def gpart (f : ℤ × ℤ → ℤ) (w : IntWave) (β : ℝ) : ℝ := lam w / 2 ^ 21 * ∑ m ∈ Finset.range 7, (((coefs f w).getD m 0 : ℤ) : ℝ) * bv β m

def fI (z : ℤ × ℤ) : ℤ := z.2
def fN (z : ℤ × ℤ) : ℤ := Int.neg z.1

/-- What is asked of a wave. -/
structure WOK (w : IntWave) : Prop where
  p0 : 0 ≤ w.p
  p4 : w.p.natAbs ≤ 4
  q4 : w.q.natAbs ≤ 4
  deg : w.α.length = 3
  sI : ((coefs fI w).map Int.natAbs).sum ≤ 2 ^ 17
  sN : ((coefs fN w).map Int.natAbs).sum ≤ 2 ^ 17

instance (w : IntWave) : Decidable (WOK w) :=
  decidable_of_iff (0 ≤ w.p ∧ w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4 ∧ w.α.length = 3 ∧ ((coefs fI w).map Int.natAbs).sum ≤ 2 ^ 17 ∧ ((coefs fN w).map Int.natAbs).sum ≤ 2 ^ 17)
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

/-- The value at the direction `60° a`; `x` a part of `c`. -/
def poleV (w : IntWave) (x : ℤ) (a : ℕ) : ℝ := lam w * x * (((jas w).getD a 0 : ℤ) : ℝ) * (π / √3) / 2 ^ 20

/-- The rows of cosines and sines at the nodes. -/
def coR (Q : Par) (k : CP) : ℕ :=
  rowC k.F0 (Nat.pow 2 k.s) (Nat.mul k.b0 k.m0) (quarter k.F0 (Nat.pow 2 k.s) Q.L k.b0 k.m0).re (quarter k.F0 (Nat.pow 2 k.s) Q.L k.b0 k.m0).im
def siR (Q : Par) (k : CP) : ℕ :=
  rowSn k.F0 (Nat.pow 2 k.s) (Nat.mul k.b0 k.m0) (quarter k.F0 (Nat.pow 2 k.s) Q.L k.b0 k.m0).re (quarter k.F0 (Nat.pow 2 k.s) Q.L k.b0 k.m0).im

/-- The base rows of the class `r`. -/
def baseQ (Q : Par) (k : CP) (r : ℕ) : List Pr := baseR Q k (coR Q k) (siR Q k) Q.nn Q.mm (Q.n / 6) r

/-- The kernel's name of a wave. -/
def wv (w : IntWave) : PairCert.Wave := ⟨w.q.natAbs, decide (0 ≤ w.q)⟩

end

end E99Hoop.Slim.S02
