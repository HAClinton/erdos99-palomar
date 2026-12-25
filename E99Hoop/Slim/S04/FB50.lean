module

public import E99Hoop.Slim.S04.FB50Jet

@[expose] public section

/-!
# The check behind `c50`

The derivative of order 5 of a wave, in closed form and in integers (units `2^-80`), on top of the orders 0 to 4 of `E99Hoop/Sound`.

* `sinP_form5`, `polP_form5`, `wave_form5`: the closed forms;
* `s5J`, `p5J`, `part5J`, `w5J` and their errors; `w5J_le`: `‖w_k^(5)(t)‖·2^40 ≤ w5J`;
* `node5F`: the check of one direction, fast in the kernel (as in `FB.lean`); `grid_of_nodes`: all directions from the nodes;
* **`k50_of_check`**: the bound of `Σ_k |w_k^(5)(t)|` for the changed table.
-/

set_option autoImplicit false

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Sound.Bounds

namespace E99Hoop.Slim.S04.FB_

noncomputable section

/- ### Closed forms -/

theorem sin_shift5 (x : ℝ) : Real.sin (x + ((5 : ℕ) : ℝ) * (π / 2)) = Real.cos x := by
  rw [show x + ((5 : ℕ) : ℝ) * (π / 2) = (x + π / 2) + 2 * π by push_cast; ring, Real.sin_add_two_pi, Real.sin_add_pi_div_two]

theorem cos_shift5 (x : ℝ) : Real.cos (x + ((5 : ℕ) : ℝ) * (π / 2)) = -Real.sin x := by
  rw [show x + ((5 : ℕ) : ℝ) * (π / 2) = (x + π / 2) + 2 * π by push_cast; ring, Real.cos_add_two_pi, Real.cos_add_pi_div_two]

variable (w : WaveCoef)

theorem cosN_form5 (n t : ℝ) : iteratedDeriv 5 (fun t : ℝ => Real.cos (n * t) * sinP w t) t =
    Real.cos (n * t) * Sd w 5 t - 5 * n * Real.sin (n * t) * Sd w 4 t - 10 * n ^ 2 * Real.cos (n * t) * Sd w 3 t +
      10 * n ^ 3 * Real.sin (n * t) * Sd w 2 t + 5 * n ^ 4 * Real.cos (n * t) * Sd w 1 t - n ^ 5 * Real.sin (n * t) * Sd w 0 t := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := cos_shift (n * t)
  have h5 := cos_shift5 (n * t)
  rw [iteratedDeriv_fun_mul (contDiff_cosN n).contDiffAt (contDiff_sinP w).contDiffAt]
  simp only [iter_cosN, ← Sd.eq_1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5, Nat.choose, Nat.sub_self, Nat.sub_zero, Nat.reduceSub, Nat.reduceAdd]
  push_cast
  ring

theorem sinN_form5 (n t : ℝ) : iteratedDeriv 5 (fun t : ℝ => Real.sin (n * t) * sinP w t) t =
    Real.sin (n * t) * Sd w 5 t + 5 * n * Real.cos (n * t) * Sd w 4 t - 10 * n ^ 2 * Real.sin (n * t) * Sd w 3 t -
      10 * n ^ 3 * Real.cos (n * t) * Sd w 2 t + 5 * n ^ 4 * Real.sin (n * t) * Sd w 1 t + n ^ 5 * Real.cos (n * t) * Sd w 0 t := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := sin_shift (n * t)
  have h5 := sin_shift5 (n * t)
  rw [iteratedDeriv_fun_mul (contDiff_sinN n).contDiffAt (contDiff_sinP w).contDiffAt]
  simp only [iter_sinN, ← Sd.eq_1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5, Nat.choose, Nat.sub_self, Nat.sub_zero, Nat.reduceSub, Nat.reduceAdd]
  push_cast
  ring

theorem sinP_form5 (t : ℝ) : Sd w 5 t =
    ph1 w t * (ph1 w t * ph1 w t * (ph1 w t * ph1 w t) + 10 * (ph1 w t * ph1 w t) - 15 * (ph w t * ph w t) + 1) * cosP w t -
      ph1 w t * ph w t * (10 * (ph1 w t * ph1 w t) + 15) * sinP w t := by
  have hf := hasDerivAt_ph w
  have ha := hasDerivAt_ph1 w
  have hs : ∀ t : ℝ, HasDerivAt (sinP w) (ph1 w t * cosP w t) t := fun t => ((hf t).sin).congr_deriv (by rw [cosP]; ring)
  have hc : ∀ t : ℝ, HasDerivAt (cosP w) (-(ph1 w t * sinP w t)) t := fun t => ((hf t).cos).congr_deriv (by rw [sinP]; ring)
  have e4 : iteratedDeriv 4 (sinP w) = fun t : ℝ =>
      (ph1 w t * ph1 w t * (ph1 w t * ph1 w t) + 4 * (ph1 w t * ph1 w t) - 3 * (ph w t * ph w t)) * sinP w t +
      (6 * (ph1 w t * ph1 w t * ph w t) + ph w t) * cosP w t := funext fun t => (sinP_forms w t).2.2.2.2
  rw [Sd, iteratedDeriv_succ, e4]
  have a2 := (ha t).mul (ha t)
  have f2 := (hf t).mul (hf t)
  exact (((((((a2.mul a2).add (a2.const_mul 4)).sub (f2.const_mul 3)).mul (hs t)).add ((((a2.mul (hf t)).const_mul 6).add (hf t)).mul (hc t)))).congr_deriv
    (by simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]; ring)).deriv

theorem polP_form5 (t c s : ℝ) (hc : c = Real.cos (3 * t)) (hs : s = Real.sin (3 * t)) :
    Pd w 5 t * s = 3 * (c * Sd w 5 t - 15 * (s * Sd w 4 t) - 90 * (c * Sd w 3 t) + 270 * (s * Sd w 2 t) + 405 * (c * Sd w 1 t) - 243 * (s * Sd w 0 t)) -
      (15 * (c * Pd w 4 t) - 90 * (s * Pd w 3 t) - 270 * (c * Pd w 2 t) + 405 * (s * Pd w 1 t) + 243 * (c * Pd w 0 t)) := by
  have k5 := cosN_form5 w 3 t
  obtain ⟨g0, g1, g2, g3, g4⟩ := sin_shift (3 * t)
  have g5 := sin_shift5 (3 * t)
  simp only [← hc, ← hs] at k5 g0 g1 g2 g3 g4 g5
  have key : ∑ i ∈ Finset.range (5 + 1), (Nat.choose 5 i : ℝ) * (3 ^ i * Real.sin (3 * t + i * (π / 2))) * Pd w (5 - i) t =
      3 * iteratedDeriv 5 (fun t : ℝ => Real.cos (3 * t) * sinP w t) t := by
    rw [← polP_leibniz]
    simp only [iter_sinN, Pd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, g0, g1, g2, g3, g4, g5, k5, Nat.choose, Nat.sub_self, Nat.sub_zero, Nat.reduceSub,
    Nat.reduceAdd] at key
  push_cast at key
  linarith

/-- The value that `part5J` approximates. -/
def Vr5 (c a1 a2 a3 b1 b2 b3 : ℤ) (t : ℝ) : ℝ :=
  c * Pd w 5 t + (7776 * Yr 6 a1 b1 t + 248832 * Yr 12 a2 b2 t + 1889568 * Yr 18 a3 b3 t) * Sd w 0 t +
    5 * ((1296 * Xr 6 a1 b1 t + 20736 * Xr 12 a2 b2 t + 104976 * Xr 18 a3 b3 t) * Sd w 1 t) +
    10 * (-(216 * Yr 6 a1 b1 t + 1728 * Yr 12 a2 b2 t + 5832 * Yr 18 a3 b3 t) * Sd w 2 t) +
    10 * (-(36 * Xr 6 a1 b1 t + 144 * Xr 12 a2 b2 t + 324 * Xr 18 a3 b3 t) * Sd w 3 t) +
    5 * ((6 * Yr 6 a1 b1 t + 12 * Yr 12 a2 b2 t + 18 * Yr 18 a3 b3 t) * Sd w 4 t) + (Xr 6 a1 b1 t + Xr 12 a2 b2 t + Xr 18 a3 b3 t) * Sd w 5 t

theorem Vr5_eq (c a1 a2 a3 b1 b2 b3 : ℤ) (t : ℝ) : Vr5 w c a1 a2 a3 b1 b2 b3 t = c * iteratedDeriv 5 (polP w) t +
      (a1 * iteratedDeriv 5 (fun t : ℝ => Real.cos (6 * t) * sinP w t) t + b1 * iteratedDeriv 5 (fun t : ℝ => Real.sin (6 * t) * sinP w t) t +
      (a2 * iteratedDeriv 5 (fun t : ℝ => Real.cos (12 * t) * sinP w t) t + b2 * iteratedDeriv 5 (fun t : ℝ => Real.sin (12 * t) * sinP w t) t) +
      (a3 * iteratedDeriv 5 (fun t : ℝ => Real.cos (18 * t) * sinP w t) t + b3 * iteratedDeriv 5 (fun t : ℝ => Real.sin (18 * t) * sinP w t) t)) := by
  rw [cosN_form5, cosN_form5, cosN_form5, sinN_form5, sinN_form5, sinN_form5]
  simp only [Vr5, Xr, Yr, Pd]
  ring

theorem wave_form5 (r : IntWave) (h3 : r.α.length = 3) (t : ℝ) :
    (iteratedDeriv 5 (wt r.toCoef) t).re * 1048576 = Vr5 r.toCoef r.c.1 (r.α.getD 0 (0, 0)).1 (r.α.getD 1 (0, 0)).1 (r.α.getD 2 (0, 0)).1
      (r.β.getD 0 (0, 0)).1 (r.β.getD 1 (0, 0)).1 (r.β.getD 2 (0, 0)).1 t ∧
    (iteratedDeriv 5 (wt r.toCoef) t).im * 1048576 = Vr5 r.toCoef r.c.2 (r.α.getD 0 (0, 0)).2 (r.α.getD 1 (0, 0)).2 (r.α.getD 2 (0, 0)).2
      (r.β.getD 0 (0, 0)).2 (r.β.getD 1 (0, 0)).2 (r.β.getD 2 (0, 0)).2 t := by
  have hd : r.toCoef.deg = 3 := h3
  rw [iter_W, hd, Vr5_eq, Vr5_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [show ((6 * 1 : ℕ) : ℝ) = 6 by norm_num, show ((6 * (1 + 1) : ℕ) : ℝ) = 12 by norm_num, show ((6 * (2 + 1) : ℕ) : ℝ) = 18 by norm_num]
  simp only [IntWave.toCoef, coef20, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, zero_add]
  constructor <;> ring

/- ### The integers and their errors -/

/-- `sinP`, order 5. -/
def s5J (f a c s : ℤ) : ℤ :=
  mu (mu a (mu (mu a a) (mu a a) + 10 * mu a a - 15 * mu f f + 1208925819614629174706176)) c -
    mu (mu (mu a f) (10 * mu a a + 18133887294219437620592640)) s

/-- `polP`, order 5. -/
def p5J (c3 s3 : ℤ) (S P : SJ) (s5 : ℤ) : ℤ :=
  dv (3 * (mu c3 s5 - 15 * mu s3 S.s4 - 90 * mu c3 S.s3 + 270 * mu s3 S.s2 + 405 * mu c3 S.s1 - 243 * mu s3 S.s0) -
    (15 * mu c3 P.s4 - 90 * mu s3 P.s3 - 270 * mu c3 P.s2 + 405 * mu s3 P.s1 + 243 * mu c3 P.s0)) s3

/-- One part of the wave, order 5, times `2^20`. -/
def part5J (nd : Node) (S : SJ) (s5 p5 c a1 a2 a3 b1 b2 b3 : ℤ) : ℤ :=
  let X1 := a1 * nd.z6.re + b1 * nd.z6.im
  let Y1 := b1 * nd.z6.re - a1 * nd.z6.im
  let X2 := a2 * nd.z12.re + b2 * nd.z12.im
  let Y2 := b2 * nd.z12.re - a2 * nd.z12.im
  let X3 := a3 * nd.z18.re + b3 * nd.z18.im
  let Y3 := b3 * nd.z18.re - a3 * nd.z18.im
  c * p5 + mu (7776 * Y1 + 248832 * Y2 + 1889568 * Y3) S.s0 + 5 * mu (1296 * X1 + 20736 * X2 + 104976 * X3) S.s1 +
    10 * mu (-(216 * Y1 + 1728 * Y2 + 5832 * Y3)) S.s2 + 10 * mu (-(36 * X1 + 144 * X2 + 324 * X3)) S.s3 +
    5 * mu (6 * Y1 + 12 * Y2 + 18 * Y3) S.s4 + mu (X1 + X2 + X3) s5

/-- An upper bound of `‖w_k^(5)‖` in units of `2^-40`. -/
def w5J (nd : Node) (r : IntWave) : ℕ :=
  let e := CI.mul (pick nd.U r.p) (pick nd.V r.q)
  let f := r.p * nd.A + (2 * r.q - r.p) * nd.B
  let a := (2 * r.q - r.p) * nd.B' - r.p * nd.A'
  let S := sinJ f a e.re e.im
  let s5 := s5J f a e.re e.im
  let p5 := p5J nd.z3.re nd.z3.im S (polJ nd.z3.re nd.z3.im S) s5
  modB 25640000000000
    (part5J nd S s5 p5 r.c.1 (r.α.getD 0 (0, 0)).1 (r.α.getD 1 (0, 0)).1 (r.α.getD 2 (0, 0)).1 (r.β.getD 0 (0, 0)).1 (r.β.getD 1 (0, 0)).1
      (r.β.getD 2 (0, 0)).1)
    (part5J nd S s5 p5 r.c.2 (r.α.getD 0 (0, 0)).2 (r.α.getD 1 (0, 0)).2 (r.α.getD 2 (0, 0)).2 (r.β.getD 0 (0, 0)).2 (r.β.getD 1 (0, 0)).2
      (r.β.getD 2 (0, 0)).2)

variable {w} {t : ℝ}

theorem s5J_ap {f a c s : ℤ} (hf : Ap (ph w t) f 105304 13) (ha : Ap (ph1 w t) a 105304 13) (hc : Ap (cosP w t) c (2 ^ 20) 1)
    (hs : Ap (sinP w t) s (2 ^ 20) 1) : Ap (Sd w 5 t) (s5J f a c s) (2 ^ 40) 714376 := by
  have a2 := (ha.mul ha).weaken' (2 ^ 22) 169 (by norm_num) (by norm_num)
  have f2 := (hf.mul hf).weaken' (2 ^ 22) 169 (by norm_num) (by norm_num)
  have af := (ha.mul hf).weaken' (2 ^ 22) 169 (by norm_num) (by norm_num)
  have h1 : Ap (1 : ℝ) 1208925819614629174706176 0 1 := Ap.exact _ _ _ (by norm_num) (by norm_num)
  have h15 : Ap (15 : ℝ) 18133887294219437620592640 0 15 := Ap.exact _ _ _ (by norm_num) (by norm_num)
  have B := (((a2.mul a2).add (a2.imul 10 10 (by norm_num))).sub (f2.imul 15 15 (by norm_num))).add h1
  have D := (a2.imul 10 10 (by norm_num)).add h15
  refine ((((ha.mul B).mul hc).sub ((af.mul D).mul hs)).weaken' (2 ^ 40) 714376 (by norm_num) (by norm_num)).congr ?_
  rw [sinP_form5]
  push_cast
  ring

theorem p5J_ap {c s s5 : ℤ} {S P : SJ} (hS : SinAp w t S) (hP : PolAp w t P) (h5 : Ap (Sd w 5 t) s5 (2 ^ 40) 714376)
    (hc : Ap (Real.cos (3 * t)) c 2118 1) (hs : Ap (Real.sin (3 * t)) s 2118 1) (hs0 : 3022314549036572936766 ≤ s.natAbs)
    (hP5 : |Pd w 5 t| ≤ ((35430000 : ℕ) : ℝ)) : Ap (Pd w 5 t) (p5J c s S P s5) (3281780240000200 * 2 ^ 38) 35430000 := by
  have A1 := ((((((hc.mul h5).sub ((hs.mul hS.h4).imul 15 15 (by norm_num))).sub ((hc.mul hS.h3).imul 90 90 (by norm_num))).add
    ((hs.mul hS.h2).imul 270 270 (by norm_num))).add ((hc.mul hS.h1).imul 405 405 (by norm_num))).sub ((hs.mul hS.h0).imul 243 243 (by norm_num))).imul 3 3
    (by norm_num)
  have A2 := (((((hc.mul hP.h4).imul 15 15 (by norm_num)).sub ((hs.mul hP.h3).imul 90 90 (by norm_num))).sub
    ((hc.mul hP.h2).imul 270 270 (by norm_num))).add ((hs.mul hP.h1).imul 405 405 (by norm_num))).add ((hc.mul hP.h0).imul 243 243 (by norm_num))
  have N := (A1.sub A2).weaken' (8204450600000 * 2 ^ 38) 31200000 (by norm_num) (by norm_num)
  refine (N.div hs ((polP_form5 w t _ _ rfl rfl).trans ?_) hs0 35430000 hP5).weaken' _ _ (by norm_num) le_rfl
  push_cast
  ring

theorem part5J_ap {N : Node} (hN : NodeAp N t) {S : SJ} {s5 p5 : ℤ} (hS : SinAp w t S) (h5 : Ap (Sd w 5 t) s5 (2 ^ 40) 714376)
    (hp : Ap (Pd w 5 t) p5 (3281780240000200 * 2 ^ 38) 35430000) {c a1 a2 a3 b1 b2 b3 : ℤ}
    (hc : |c| ≤ ((32768 : ℕ) : ℤ)) (h1 : |a1| ≤ ((32768 : ℕ) : ℤ)) (h2 : |a2| ≤ ((32768 : ℕ) : ℤ)) (h3 : |a3| ≤ ((32768 : ℕ) : ℤ))
    (k1 : |b1| ≤ ((32768 : ℕ) : ℤ)) (k2 : |b2| ≤ ((32768 : ℕ) : ℤ)) (k3 : |b3| ≤ ((32768 : ℕ) : ℤ)) :
    ∃ A : ℕ, Ap (Vr5 w c a1 a2 a3 b1 b2 b3 t) (part5J N S s5 p5 c a1 a2 a3 b1 b2 b3) (25639999999999 * 2 ^ 60) A := by
  obtain ⟨X1, Y1⟩ := XY_ap (hN.z6.weaken 84798 (by norm_num)) h1 k1
  obtain ⟨X2, Y2⟩ := XY_ap (hN.z12.weaken 84798 (by norm_num)) h2 k2
  obtain ⟨X3, Y3⟩ := XY_ap hN.z18 h3 k3
  have T0 := ((X1.add X2).add X3).weaken' (2 ^ 35) 196608 (by norm_num) (by norm_num)
  have T1 := (((Y1.imul 6 6 (by norm_num)).add (Y2.imul 12 12 (by norm_num))).add (Y3.imul 18 18 (by norm_num))).weaken' (2 ^ 39) 2359296
    (by norm_num) (by norm_num)
  have T2 := ((((X1.imul 36 36 (by norm_num)).add (X2.imul 144 144 (by norm_num))).add (X3.imul 324 324 (by norm_num))).neg).weaken' (2 ^ 42)
    33030144 (by norm_num) (by norm_num)
  have T3 := ((((Y1.imul 216 216 (by norm_num)).add (Y2.imul 1728 1728 (by norm_num))).add (Y3.imul 5832 5832 (by norm_num))).neg).weaken'
    (2 ^ 46) 509607936 (by norm_num) (by norm_num)
  have T4 := (((X1.imul 1296 1296 (by norm_num)).add (X2.imul 20736 20736 (by norm_num))).add (X3.imul 104976 104976 (by norm_num))).weaken'
    (2 ^ 50) 8323596288 (by norm_num) (by norm_num)
  have T5 := (((Y1.imul 7776 7776 (by norm_num)).add (Y2.imul 248832 248832 (by norm_num))).add (Y3.imul 1889568 1889568 (by norm_num))).weaken'
    (2 ^ 55) 140651790336 (by norm_num) (by norm_num)
  obtain ⟨S0, S1, S2, S3, S4⟩ := hS
  refine ⟨_, Ap.congr (((((((hp.imul c 32768 hc).add (T5.mul S0)).add ((T4.mul S1).imul 5 5 (by norm_num))).add
    ((T3.mul S2).imul 10 10 (by norm_num))).add ((T2.mul S3).imul 10 10 (by norm_num))).add ((T1.mul S4).imul 5 5 (by norm_num))).add
      (T0.mul h5) |>.weaken' (25639999999999 * 2 ^ 60) _ (by norm_num) le_rfl) ?_⟩
  simp only [Vr5]
  push_cast
  ring

/-- **The number of order 5 is an upper bound.** -/
theorem w5J_le {N : Node} (hN : NodeAp N t) (hs0 : 3022314549036572936766 ≤ N.z3.im.natAbs) {r : IntWave} (hr : RowOK r) (hn : RowN r) :
    ‖iteratedDeriv 5 (wt r.toCoef) t‖ * 2 ^ 40 ≤ (w5J N r : ℝ) := by
  have hk := hr.norm_k
  obtain ⟨h3, hp, hq, -, hh, c1, c2, hab⟩ := hr
  obtain ⟨a1, a1', b1, b1'⟩ := hab 0 (by simp)
  obtain ⟨a2, a2', b2, b2'⟩ := hab 1 (by simp)
  obtain ⟨a3, a3', b3, b3'⟩ := hab 2 (by simp)
  have hp' : |r.p| ≤ ((4 : ℕ) : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hp
  have hE : CS (ph r.toCoef t) (CI.mul (pick N.U r.p) (pick N.V r.q)) (2 ^ 20) := by
    refine (((hN.U r.p hp).mul (hN.V r.q hq) (by norm_num) (by norm_num)).weaken (2 ^ 20) (by norm_num)).congr ?_
    rw [ph_eq, aU, aV]
    simp only [IntWave.toCoef]
    push_cast
    ring
  have hf : Ap (ph r.toCoef t) (r.p * N.A + (2 * r.q - r.p) * N.B) 105304 13 := by
    refine ((((hN.A.imul r.p 4 hp').add (hN.B.imul (2 * r.q - r.p) 12 hh))).congr (ph_eq r.toCoef t).symm).weaken 105304 (by norm_num) ?_
    exact (abs_ph_le _ _).trans (by exact_mod_cast hk)
  have ha : Ap (ph1 r.toCoef t) ((2 * r.q - r.p) * N.B' - r.p * N.A') 105304 13 := by
    refine ((((hN.B'.imul (2 * r.q - r.p) 12 hh).sub (hN.A'.imul r.p 4 hp'))).congr (ph1_eq r.toCoef t).symm).weaken 105304 (by norm_num) ?_
    exact (abs_ph1_le _ _).trans (by exact_mod_cast hk)
  have hS := sinJ_ap hf ha hE.1 hE.2
  have hQ := polJ_ap hS (polSize hn t) hN.z3.1 hN.z3.2 hs0
  have h5 := s5J_ap hf ha hE.1 hE.2
  have hp5 := p5J_ap hS hQ h5 hN.z3.1 hN.z3.2 hs0 (A8.size5 hn t)
  obtain ⟨_, u⟩ := part5J_ap hN hS h5 hp5 c1 a1 a2 a3 b1 b2 b3
  obtain ⟨_, v⟩ := part5J_ap hN hS h5 hp5 c2 a1' a2' a3' b1' b2' b3'
  obtain ⟨e1, e2⟩ := wave_form5 r h3 t
  have h := norm_le_modB (z := iteratedDeriv 5 (wt r.toCoef) t * ((1048576 : ℝ) : ℂ))
    (by rw [Complex.re_mul_ofReal, e1]; exact u) (by rw [Complex.im_mul_ofReal, e2]; exact v) 25640000000000 (by norm_num) (by norm_num)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)] at h
  calc _ = ‖iteratedDeriv 5 (wt r.toCoef) t‖ * 1048576 * 2 ^ 20 := by ring
    _ ≤ _ := h

/- ### The check, fast in the kernel -/

def s5F (f a c s : ℤ) (K : ℤ → Bool) : Bool :=
  letZ (zmu a a) fun a2 : ℤ => letZ (zmu a f) fun af : ℤ =>
  letZ (zadd (zsub (zadd (zmu a2 a2) (zml 10 a2)) (zml 15 (zmu f f))) (Int.ofNat 1208925819614629174706176)) fun B : ℤ =>
  letZ (zsub (zmu (zmu a B) c) (zmu (zmu af (zadd (zml 10 a2) (Int.ofNat 18133887294219437620592640))) s)) K

theorem s5F_eq (f a c s : ℤ) (K : ℤ → Bool) : s5F f a c s K = K (s5J f a c s) := by
  simp only [s5F, letZ_eq, zsub_eq, zadd_eq, zmu_eq, zml_eq]
  rfl

def p5F (c3 s3 S0 S1 S2 S3 S4 P0 P1 P2 P3 P4 s5 : ℤ) (K : ℤ → Bool) : Bool :=
  letZ (zdv (zsub
    (zml 3 (zsub (zadd (zadd (zsub (zsub (zmu c3 s5) (zml 15 (zmu s3 S4))) (zml 90 (zmu c3 S3))) (zml 270 (zmu s3 S2))) (zml 405 (zmu c3 S1)))
      (zml 243 (zmu s3 S0))))
    (zadd (zadd (zsub (zsub (zml 15 (zmu c3 P4)) (zml 90 (zmu s3 P3))) (zml 270 (zmu c3 P2))) (zml 405 (zmu s3 P1))) (zml 243 (zmu c3 P0)))) s3) K

theorem p5F_eq (c3 s3 : ℤ) (S P : SJ) (s5 : ℤ) (K : ℤ → Bool) :
    p5F c3 s3 S.s0 S.s1 S.s2 S.s3 S.s4 P.s0 P.s1 P.s2 P.s3 P.s4 s5 K = K (p5J c3 s3 S P s5) := by
  simp only [p5F, letZ_eq, zsub_eq, zadd_eq, zmu_eq, zml_eq, zdv_eq]
  rfl

def part5F (x6 y6 x12 y12 x18 y18 S0 S1 S2 S3 S4 s5 p5 c a1 a2 a3 b1 b2 b3 : ℤ) (K : ℤ → Bool) : Bool :=
  letZ (zadd (zmul a1 x6) (zmul b1 y6)) fun X1 : ℤ => letZ (zsub (zmul b1 x6) (zmul a1 y6)) fun Y1 : ℤ =>
  letZ (zadd (zmul a2 x12) (zmul b2 y12)) fun X2 : ℤ => letZ (zsub (zmul b2 x12) (zmul a2 y12)) fun Y2 : ℤ =>
  letZ (zadd (zmul a3 x18) (zmul b3 y18)) fun X3 : ℤ => letZ (zsub (zmul b3 x18) (zmul a3 y18)) fun Y3 : ℤ =>
  letZ (zadd (zadd (zadd (zadd (zadd (zadd (zmul c p5) (zmu (zadd (zadd (zml 7776 Y1) (zml 248832 Y2)) (zml 1889568 Y3)) S0))
    (zml 5 (zmu (zadd (zadd (zml 1296 X1) (zml 20736 X2)) (zml 104976 X3)) S1)))
    (zml 10 (zmu (zneg (zadd (zadd (zml 216 Y1) (zml 1728 Y2)) (zml 5832 Y3))) S2)))
    (zml 10 (zmu (zneg (zadd (zadd (zml 36 X1) (zml 144 X2)) (zml 324 X3))) S3)))
    (zml 5 (zmu (zadd (zadd (zml 6 Y1) (zml 12 Y2)) (zml 18 Y3)) S4))) (zmu (zadd (zadd X1 X2) X3) s5)) K

theorem part5F_eq (nd : Node) (S : SJ) (s5 p5 c a1 a2 a3 b1 b2 b3 : ℤ) (K : ℤ → Bool) :
    part5F nd.z6.re nd.z6.im nd.z12.re nd.z12.im nd.z18.re nd.z18.im S.s0 S.s1 S.s2 S.s3 S.s4 s5 p5 c a1 a2 a3 b1 b2 b3 K =
      K (part5J nd S s5 p5 c a1 a2 a3 b1 b2 b3) := by
  simp only [part5F, letZ_eq, zsub_eq, zadd_eq, zmul_eq, zmu_eq, zml_eq, zneg_eq]
  rfl

def wave5F (nd : Node) (r : FW) (K : ℕ → Bool) : Bool :=
  pickF nd.U r.p fun u v : ℤ => pickF nd.V r.q fun x y : ℤ => cmF u v x y fun c s : ℤ =>
  letZ (zsub (zml 2 r.q) r.p) fun h : ℤ =>
  letZ (zadd (zmul r.p nd.A) (zmul h nd.B)) fun f : ℤ => letZ (zsub (zmul h nd.B') (zmul r.p nd.A')) fun a : ℤ =>
  s5F f a c s fun s5 : ℤ => sinF f a c s fun S1 S2 S3 S4 : ℤ => polF nd.z3.re nd.z3.im s S1 S2 S3 S4 fun P0 P1 P2 P3 P4 : ℤ =>
  p5F nd.z3.re nd.z3.im s S1 S2 S3 S4 P0 P1 P2 P3 P4 s5 fun p5 : ℤ =>
  part5F nd.z6.re nd.z6.im nd.z12.re nd.z12.im nd.z18.re nd.z18.im s S1 S2 S3 S4 s5 p5 r.c1 r.a1 r.a2 r.a3 r.b1 r.b2 r.b3 fun u : ℤ =>
  part5F nd.z6.re nd.z6.im nd.z12.re nd.z12.im nd.z18.re nd.z18.im s S1 S2 S3 S4 s5 p5 r.c2 r.a1' r.a2' r.a3' r.b1' r.b2' r.b3' fun v : ℤ =>
  modF 25640000000000 u v K

theorem wave5F_eq (nd : Node) (r : FW) (K : ℕ → Bool) : wave5F nd r K = K (w5J nd r.toWave) := by
  have h2 : zml 2 r.q = 2 * r.q := zml_eq _ _
  rw [wave5F, pickF_eq, pickF_eq, cmF_eq]
  simp only [letZ_eq, zsub_eq, zadd_eq, zmul_eq, h2]
  rw [s5F_eq, sinF_eq]
  have hw : w5J nd r.toWave = (fun (S : SJ) (s5 : ℤ) => (fun p5 : ℤ => modB 25640000000000
      (part5J nd S s5 p5 r.c1 r.a1 r.a2 r.a3 r.b1 r.b2 r.b3) (part5J nd S s5 p5 r.c2 r.a1' r.a2' r.a3' r.b1' r.b2' r.b3'))
      (p5J nd.z3.re nd.z3.im S (polJ nd.z3.re nd.z3.im S) s5))
      (sinJ (r.p * nd.A + (2 * r.q - r.p) * nd.B) ((2 * r.q - r.p) * nd.B' - r.p * nd.A') (CI.mul (pick nd.U r.p) (pick nd.V r.q)).re
        (CI.mul (pick nd.U r.p) (pick nd.V r.q)).im)
      (s5J (r.p * nd.A + (2 * r.q - r.p) * nd.B) ((2 * r.q - r.p) * nd.B' - r.p * nd.A') (CI.mul (pick nd.U r.p) (pick nd.V r.q)).re
        (CI.mul (pick nd.U r.p) (pick nd.V r.q)).im) := rfl
  rw [hw]
  clear hw
  have hs : (CI.mul (pick nd.U r.p) (pick nd.V r.q)).im = (sinJ (r.p * nd.A + (2 * r.q - r.p) * nd.B) ((2 * r.q - r.p) * nd.B' - r.p * nd.A')
    (CI.mul (pick nd.U r.p) (pick nd.V r.q)).re (CI.mul (pick nd.U r.p) (pick nd.V r.q)).im).s0 := rfl
  generalize s5J (r.p * nd.A + (2 * r.q - r.p) * nd.B) ((2 * r.q - r.p) * nd.B' - r.p * nd.A') (CI.mul (pick nd.U r.p) (pick nd.V r.q)).re
    (CI.mul (pick nd.U r.p) (pick nd.V r.q)).im = s5 at *
  generalize sinJ (r.p * nd.A + (2 * r.q - r.p) * nd.B) ((2 * r.q - r.p) * nd.B' - r.p * nd.A')
    (CI.mul (pick nd.U r.p) (pick nd.V r.q)).re (CI.mul (pick nd.U r.p) (pick nd.V r.q)).im = S at *
  rw [hs, polF_eq, p5F_eq, part5F_eq, part5F_eq, modF_eq]

/-- `Σ_k W_k·n_k` over the lines with their weights. -/
def sum5F (nd : Node) (L : List (FW × ℕ)) : (ℕ → Bool) → Bool :=
  @List.rec (FW × ℕ) (fun _ => (ℕ → Bool) → Bool) (fun K => K 0)
    (fun x _ ih K => ih fun s : ℕ => wave5F nd x.1 fun n : ℕ => letN (Nat.add (Nat.mul x.2 n) s) K) L

theorem sum5F_eq (nd : Node) (L : List (FW × ℕ)) : ∀ K : ℕ → Bool, sum5F nd L K = K (L.map fun x : FW × ℕ => x.2 * w5J nd x.1.toWave).sum := by
  induction L with
  | nil => exact fun K => rfl
  | cons x L ih =>
    intro K
    have h : sum5F nd (x :: L) K = sum5F nd L fun s : ℕ => wave5F nd x.1 fun n : ℕ => letN (Nat.add (Nat.mul x.2 n) s) K := rfl
    rw [h, ih, wave5F_eq, letN_eq, List.map_cons, List.sum_cons]
    rfl

/-- **The check of one direction**: `Σ W_k n_k + e² M ≤ C`. -/
def node5F (L : List (FW × ℕ)) (M C : ℕ) (n : ℤ × ℕ) : Bool :=
  mkF n.1 fun nd : Node => andF (Nat.ble 3022314549036572936766 (zabs nd.z3.im))
    (letN (Nat.mul (Nat.mul n.2 n.2) M) fun e : ℕ => sum5F nd L fun s : ℕ => Nat.ble (Nat.add s e) C)

def all5F (L : List (FW × ℕ)) (M C : ℕ) (l : List (ℤ × ℕ)) : Bool :=
  @List.rec (ℤ × ℕ) (fun _ => Bool) true (fun n _ ih => andF (node5F L M C n) ih) l

theorem all5F_ok {L : List (FW × ℕ)} {M C : ℕ} {l : List (ℤ × ℕ)} (h : all5F L M C l = true) : ∀ n ∈ l, node5F L M C n = true := by
  induction l with
  | nil => exact fun n hn => absurd hn (List.not_mem_nil)
  | cons a l ih =>
    have h1 : all5F L M C (a :: l) = andF (node5F L M C a) (all5F L M C l) := rfl
    rw [h1, andF_eq, Bool.and_eq_true] at h
    intro n hn
    rcases List.mem_cons.1 hn with rfl | hn
    · exact h.1
    · exact ih h.2 n hn

/-- The lines with their weights: allowed lines, weights at least those of the changed table. -/
def LineOK (x : FW × ℕ) : Prop := (RowOK x.1.toWave ∧ RowN x.1.toWave) ∧ wN 0 true x.1.toWave ≤ x.2

instance (x : FW × ℕ) : Decidable (LineOK x) := by unfold LineOK; infer_instance

theorem sum5_ge {N : Node} (hN : NodeAp N t) (hs0 : 3022314549036572936766 ≤ N.z3.im.natAbs) (L : List (FW × ℕ)) (hL : ∀ x ∈ L, LineOK x) :
    wsum (gw 0 true) (L.map fun x : FW × ℕ => x.1.toWave) 5 t * 2 ^ 64 ≤ (((L.map fun x : FW × ℕ => x.2 * w5J N x.1.toWave).sum : ℕ) : ℝ) := by
  induction L with
  | nil => simp [wsum]
  | cons x L ih =>
    have h1 := ih fun y h => hL y (by simp [h])
    obtain ⟨⟨h2, h2'⟩, h3⟩ := hL x (by simp)
    have h4 := w5J_le hN hs0 h2 h2'
    have h5 : gw 0 true x.1.toWave * 2 ^ 24 ≤ (x.2 : ℝ) := (gw_le h2 0 true).trans (by exact_mod_cast h3)
    rw [List.map_cons, wsum_cons, List.map_cons, List.sum_cons]
    push_cast at h1 ⊢
    have h6 := mul_le_mul h5 h4 (by positivity) (Nat.cast_nonneg _)
    nlinarith

theorem node5F_ok {L : List (FW × ℕ)} (hL : ∀ x ∈ L, LineOK x) {M C : ℕ} {n : ℤ × ℕ} (hn : |((n.1 : ℤ) : ℝ) / 2 ^ 20| ≤ 39 / 10)
    (h : node5F L M C n = true) : wsum (gw 0 true) (L.map fun x : FW × ℕ => x.1.toWave) 5 ((n.1 : ℝ) / 2 ^ 20) * 2 ^ 64 + (n.2 : ℝ) ^ 2 * M ≤ C := by
  rw [node5F, mkF_eq, andF_eq, letN_eq, sum5F_eq, zabs_eq, Bool.and_eq_true] at h
  have h1 := sum5_ge (mkNode_ap n.1 hn) (Nat.le_of_ble_eq_true h.1) L hL
  have h2 := Nat.le_of_ble_eq_true h.2
  have h3 : (((L.map fun x : FW × ℕ => x.2 * w5J (mkNode n.1) x.1.toWave).sum : ℕ) : ℝ) + (n.2 : ℝ) * n.2 * M ≤ C := by exact_mod_cast h2
  nlinarith

/- ### All directions -/

/-- **All directions from the nodes** (the second half of `grid` in `E99Hoop/Sound/BoundsGrid.lean`, for any order). -/
theorem grid_of_nodes {T : List IntWave} {ns : List (ℤ × ℕ)} (hns : spans ns) {g : IntWave → ℝ} (hg : ∀ r ∈ T, 0 ≤ g r) {j m C : ℕ}
    (hnode : ∀ n ∈ ns, wsum g T j ((n.1 : ℝ) / 2 ^ 20) * 2 ^ 64 + (n.2 : ℝ) ^ 2 * m ≤ C) {M : ℝ} (hM' : M * 2 ^ 21 ≤ (m : ℝ))
    (hM : ∀ t : ℝ, wsum g T (j + 2) t ≤ M) (t : ℝ) : wsum g T j t * 2 ^ 64 ≤ (C : ℝ) := by
  obtain ⟨hch, a, b, l, rfl, ha, hlast, -, -⟩ := hns
  obtain ⟨y, hy, hty⟩ := (wsum_periodic g T j).exists_mem_Ico₀ Real.pi_pos t
  rw [hty]
  have hpi : π * 2 ^ 20 ≤ 3294199 := by
    have h := Real.pi_lt_d20
    norm_num at h ⊢
    linarith
  have hy0 : ((a.1 : ℤ) : ℝ) ≤ y * 2 ^ 20 := by
    have h1 : ((a.1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast ha
    have h2 : 0 ≤ y * 2 ^ 20 := mul_nonneg hy.1 (by positivity)
    linarith
  have hy1 : y * 2 ^ 20 ≤ ((((a :: b :: l).getLast (by simp)).1 : ℤ) : ℝ) := by
    have h1 : (3294199 : ℝ) ≤ ((((a :: b :: l).getLast (by simp)).1 : ℤ) : ℝ) := by exact_mod_cast hlast
    have h2 : y * 2 ^ 20 ≤ π * 2 ^ 20 := mul_le_mul_of_nonneg_right hy.2.le (by positivity)
    exact h2.trans (hpi.trans h1)
  obtain ⟨u, hu, v, hv, hux, hxv, huv, h1, h2⟩ := chain_cover (b :: l) a hch (y * 2 ^ 20) hy0 hy1 (by simp)
  have ku := hnode u hu
  have kv := hnode v hv
  have hM0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  set d : ℝ := (v.1 : ℝ) - u.1 with hd
  have hd0 : 0 < d := by
    have : (u.1 : ℝ) < v.1 := by exact_mod_cast huv
    rw [hd]; linarith
  have hdu : d ≤ u.2 := by rw [hd]; exact_mod_cast h1
  have hdv : d ≤ v.2 := by rw [hd]; exact_mod_cast h2
  have ku' : wsum g T j ((u.1 : ℝ) / 2 ^ 20) ≤ (C - d ^ 2 * m) / 2 ^ 64 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd0.le hdu 2) hM0
    linarith
  have kv' : wsum g T j ((v.1 : ℝ) / 2 ^ 20) ≤ (C - d ^ 2 * m) / 2 ^ 64 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd0.le hdv 2) hM0
    linarith
  have h20 : (0 : ℝ) < 2 ^ 20 := by positivity
  have h3 := wsum_between hg hM (a := (u.1 : ℝ) / 2 ^ 20) (b := (v.1 : ℝ) / 2 ^ 20) (x := y)
    (by rw [div_lt_div_iff_of_pos_right h20]; linarith) ku' kv' (by rw [div_le_iff₀ h20]; exact hux) (by rw [le_div_iff₀ h20]; exact hxv)
  have h4 : ((v.1 : ℝ) / 2 ^ 20 - (u.1 : ℝ) / 2 ^ 20) ^ 2 / 8 * M = d ^ 2 * (M * 2 ^ 21) / 2 ^ 64 := by
    rw [← sub_div, ← hd]
    ring
  rw [h4] at h3
  have h5 : d ^ 2 * (M * 2 ^ 21) ≤ d ^ 2 * m := mul_le_mul_of_nonneg_left hM' (sq_nonneg _)
  have h6 : wsum g T j y ≤ C / 2 ^ 64 := by
    refine h3.trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rwa [le_div_iff₀ (by positivity)] at h6

/-- **`c50` from the checks of the kernel.** -/
theorem k50_of_check {T : List IntWave} {L : List (FW × ℕ)} {ns : List (ℤ × ℕ)} (hns : spans ns) (hLT : (L.map fun x : FW × ℕ => x.1.toWave) = T)
    (hL : ∀ x ∈ L, LineOK x) {M C : ℕ} (hok : ∀ n ∈ ns, node5F L M C n = true) (M70 : ℕ)
    (h70 : (T.map fun r => wN 0 true r * A8.apW r 7).sum ≤ M70 * 2 ^ 54) (hM : M70 * 2 ^ 21 ≤ M) {c : ℝ} (hC : (C : ℝ) ≤ c * 2 ^ 64) (t : ℝ) :
    derivSum ((T.map IntWave.toCoef).map changed) 5 0 t ≤ c := by
  have hT : ∀ r ∈ T, RowOK r ∧ RowN r := by
    intro r hr
    rw [← hLT] at hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    exact (hL x hx).1
  rw [derivSum_changed_eq_wsum T fun r hr => (hT r hr).1]
  have hnode : ∀ n ∈ ns, wsum (gw 0 true) T 5 ((n.1 : ℝ) / 2 ^ 20) * 2 ^ 64 + (n.2 : ℝ) ^ 2 * M ≤ C := by
    intro n hn
    have hb : |((n.1 : ℤ) : ℝ) / 2 ^ 20| ≤ 39 / 10 := by
      obtain ⟨-, -, -, -, -, -, -, -, h5⟩ := hns
      have h6 : |((n.1 : ℤ) : ℝ)| ≤ 4000000 := by exact_mod_cast h5 n hn
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 20), div_le_iff₀ (by positivity)]
      exact h6.trans (by norm_num)
    have h := node5F_ok hL hb (hok n hn)
    rwa [hLT] at h
  have h7 : ∀ t : ℝ, wsum (gw 0 true) T (5 + 2) t ≤ (M70 : ℝ) := fun t => by
    have h1 : wsum (gw 0 true) T 7 t * 2 ^ 54 ≤ (M70 : ℝ) * 2 ^ 54 := (A8.apW_sum T hT 0 true 7 (by norm_num) t).trans (by exact_mod_cast h70)
    exact le_of_mul_le_mul_right h1 (by positivity)
  have h := grid_of_nodes hns (fun r hr => gw_nonneg (hT r hr).1 0 true) hnode (by exact_mod_cast hM) h7 t
  exact le_of_mul_le_mul_right (h.trans hC) (by positivity)

end

end E99Hoop.Slim.S04.FB_
