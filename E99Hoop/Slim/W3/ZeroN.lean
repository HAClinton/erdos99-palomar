module

public import E99Hoop.Slim.W3.RayN
public import E99Hoop.Slim.W3.ZeroCov

@[expose] public section

/-!
# The test at the shape `(1, 1, √3)` with whole numbers

`zeroB` computes the loss of a box of rays over `ℚ`. Here the loss is computed with natural numbers over `2^80`, rounded up, as in `RayN`; only the comparison with the margins
of the tiny box stays in `ℚ`, where the numbers are short.

* `lossN`: the conditions on a box, and a bound of its loss handed to the rest of the test; `lossN_ok`: what it says over `ℚ`;
* `zeroN`: the test; **`zeroB_of_N`**: if it passes, then `zeroB` does.
-/

open E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04

set_option autoImplicit false

namespace E99Hoop.Slim.W3.N

noncomputable section

/- ### The sides -/

/-- `sZ` with whole numbers. -/
def shortV (d b : ℕ) : SB ℕ :=
  letN (mu b b) fun bb => letN (mu bb b) fun b3 => letN (mu d d) fun dd =>
  mkV 866 Hf (fr 8661 10000 b) (dv (bb + mu (8 * d) b) 2)
    (dv (mu (fr 4157 100 dd) b + fr 17321 10000 b3 + mu (b3 + 80 * mu dd d + mu (12 * d) bb) b) 2) (mu (fr 4619 1000 d) b)

theorem shortV_up {d b : ℚ} {n m : ℕ} (hd : Up d n) (hb : Up b m) (hU : mu (shortV n m).U (shortV n m).U < D) : SUp (sZ d b) (shortV n m) := by
  simp only [shortV, letN_eq] at hU ⊢
  have e : sZ d b = mkSB (slow (((866 : ℕ) : ℚ) / 1000) (1 / 2 + (8661 / 10000 * b + ((b ^ 2 + 8 * d * b) / 2 +
      (4157 / 100 * d ^ 2 * b + 17321 / 10000 * b ^ 3 + (b ^ 3 + 80 * d ^ 3 + 12 * d * b ^ 2) * b) / 2)))) (1 / 2) (8661 / 10000 * b)
      ((b ^ 2 + 8 * d * b) / 2) ((4157 / 100 * d ^ 2 * b + 17321 / 10000 * b ^ 3 + (b ^ 3 + 80 * d ^ 3 + 12 * d * b ^ 2) * b) / 2)
      (4619 / 1000 * d * b) := by
    simp only [sZ, shortZ, mkSB, Nat.cast_ofNat]
  rw [e]
  have t1 : Up (8661 / 10000 * b) _ := Up.frac 8661 10000 (by norm_num) (by norm_num) hb
  have t2 : Up (8 * d) _ := Up.lit (k := 8) hd
  have t3 : Up (4157 / 100 * d ^ 2) _ := Up.frac 4157 100 (by norm_num) (by norm_num) hd.p2
  have t4 : Up (17321 / 10000 * b ^ 3) _ := Up.frac 17321 10000 (by norm_num) (by norm_num) hb.p3
  have t5 : Up (80 * d ^ 3) _ := Up.lit (k := 80) hd.p3
  have t6 : Up (12 * d) _ := Up.lit (k := 12) hd
  have t7 : Up (4619 / 1000 * d) _ := Up.frac 4619 1000 (by norm_num) (by norm_num) hd
  have s2 := Up.dv 2 (by norm_num) (c := 2) (by norm_num) (hb.p2.add (t2.mul hb))
  have s3 := Up.dv 2 (by norm_num) (c := 2) (by norm_num) (((t3.mul hb).add t4).add (((hb.p3.add t5).add (t6.mul hb.p2)).mul hb))
  exact mkV_up (g := 866) (by norm_num) .half t1 s2 s3 (t7.mul hb) hU

/-- `fZ` with whole numbers. -/
def farV (d t l : ℕ) : SB ℕ :=
  letN (mu d d) fun dd => letN (mu dd d) fun d3 => letN (mu t t) fun tt => letN (mu tt t) fun t3 =>
  mkV 500 (fr 8661 10000 D) (dv l 2) (fr 8661 10000 (dd + mu (6 * d) t + tt))
    (fr 11 20 d3 + mu (fr 2265 100 dd) t + mu (fr 33 20 d) tt + dv t3 2 + (mu (40 * d3) t + mu (fr 13 5 dd) tt + mu (fr 39 5 d) t3 + fr 867 1000 (mu tt tt)))
    (mu (fr 13857 1000 d) t)

theorem farV_up {d t l : ℚ} {n m k : ℕ} (hd : Up d n) (ht : Up t m) (hl : Up l k) (hU : mu (farV n m k).U (farV n m k).U < D) : SUp (fZ d t l) (farV n m k) := by
  simp only [farV, letN_eq] at hU ⊢
  have e : fZ d t l = mkSB (slow (((500 : ℕ) : ℚ) / 1000) (8661 / 10000 * 1 + (l / 2 + (8661 / 10000 * (d ^ 2 + 6 * d * t + t ^ 2) +
      (11 / 20 * d ^ 3 + 2265 / 100 * d ^ 2 * t + 33 / 20 * d * t ^ 2 + t ^ 3 / 2 +
        (40 * d ^ 3 * t + 13 / 5 * d ^ 2 * t ^ 2 + 39 / 5 * d * t ^ 3 + 867 / 1000 * t ^ 4)))))) (8661 / 10000 * 1) (l / 2)
      (8661 / 10000 * (d ^ 2 + 6 * d * t + t ^ 2)) (11 / 20 * d ^ 3 + 2265 / 100 * d ^ 2 * t + 33 / 20 * d * t ^ 2 + t ^ 3 / 2 +
        (40 * d ^ 3 * t + 13 / 5 * d ^ 2 * t ^ 2 + 39 / 5 * d * t ^ 3 + 867 / 1000 * t ^ 4)) (13857 / 1000 * d * t) := by
    have h : ((500 : ℕ) : ℚ) / 1000 = 1 / 2 := by norm_num
    simp only [fZ, farZ, mkSB, h, mul_one]
  rw [e]
  have t0 : Up (8661 / 10000 * 1) _ := Up.frac 8661 10000 (by norm_num) (by norm_num) .one
  have t1 : Up (l / 2) _ := Up.dv 2 (by norm_num) (by norm_num) hl
  have t2 : Up (6 * d) _ := Up.lit (k := 6) hd
  have t3 : Up (8661 / 10000 * (d ^ 2 + 6 * d * t + t ^ 2)) _ := Up.frac 8661 10000 (by norm_num) (by norm_num) ((hd.p2.add (t2.mul ht)).add ht.p2)
  have a1 : Up (11 / 20 * d ^ 3) _ := Up.frac 11 20 (by norm_num) (by norm_num) hd.p3
  have a2 : Up (2265 / 100 * d ^ 2) _ := Up.frac 2265 100 (by norm_num) (by norm_num) hd.p2
  have a3 : Up (33 / 20 * d) _ := Up.frac 33 20 (by norm_num) (by norm_num) hd
  have a4 : Up (t ^ 3 / 2) _ := Up.dv 2 (by norm_num) (by norm_num) ht.p3
  have a5 : Up (40 * d ^ 3) _ := Up.lit (k := 40) hd.p3
  have a6 : Up (13 / 5 * d ^ 2) _ := Up.frac 13 5 (by norm_num) (by norm_num) hd.p2
  have a7 : Up (39 / 5 * d) _ := Up.frac 39 5 (by norm_num) (by norm_num) hd
  have a8 : Up (867 / 1000 * t ^ 4) _ := Up.frac 867 1000 (by norm_num) (by norm_num) ht.p4
  have a9 : Up (13857 / 1000 * d) _ := Up.frac 13857 1000 (by norm_num) (by norm_num) hd
  have s3 := (((a1.add (a2.mul ht)).add (a3.mul ht.p2)).add a4).add ((((a5.mul ht).add (a6.mul ht.p2)).add (a7.mul ht.p3)).add a8)
  exact mkV_up (g := 500) (by norm_num) t0 t1 t3 s3 (a9.mul ht) hU

theorem shortZ_lt {d b : ℚ} {n : SB ℕ} (h : SUp (sZ d b) n) (hU' : n.U + 1 ≤ D) : (shortZ 1 d b).U < 1 := by
  have hU : n.U < D := hU'
  have h1 : (shortZ 1 d b).U * (D : ℚ) ≤ (n.U : ℚ) := h.U.2
  have h2 : (n.U : ℚ) < 1 * (D : ℚ) := by rw [one_mul]; exact_mod_cast hU
  exact lt_of_mul_lt_mul_right (h1.trans_lt h2) D0.le

theorem farZ_lt {d t l : ℚ} {n : SB ℕ} (h : SUp (fZ d t l) n) (hU' : n.U + 1 ≤ D) : (farZ 1 d t l).U < 1 := by
  have hU : n.U < D := hU'
  have h1 : (farZ 1 d t l).U * (D : ℚ) ≤ (n.U : ℚ) := h.U.2
  have h2 : (n.U : ℚ) < 1 * (D : ℚ) := by rw [one_mul]; exact_mod_cast hU
  exact lt_of_mul_lt_mul_right (h1.trans_lt h2) D0.le

/- ### The loss of a box -/

theorem max_up1 {x y : ℚ} {a b c d : ℕ} (h1 : x = (a : ℚ) - (b : ℚ)) (h2 : y = (c : ℚ) - (d : ℚ)) : Up (θq * max |x| |y|) (th (Nat.max (ds a b) (ds c d))) := by
  have e : max |x| |y| = ((Nat.max (ds a b) (ds c d) : ℕ) : ℚ) := by
    rw [show Nat.max (ds a b) (ds c d) = max (ds a b) (ds c d) from rfl, Nat.cast_max, ds_eq, ds_eq, ← h1, ← h2]
  rw [e]
  exact th_up _

/-- The sum of the bounds of a box of rays, from the numbers of its three sides. -/
def rayZN (K : K3 ℕ) (n1 n2 n3 : SB ℕ) (l x₀ x₁ y₀ y₁ z₀ z₁ : ℕ) : ℕ :=
  letN (th (x₁ + y₁ + z₁)) fun t =>
  rayN K n1 n2 n3 (th (x₁ + y₁)) (th (x₁ + z₁)) (th (2 * x₁ + y₁ + z₁)) l t (th (Nat.max (ds (x₀ + z₀) y₁) (ds (x₁ + z₁) y₀)))
    (th (Nat.max (ds (x₀ + y₀) z₁) (ds (x₁ + y₁) z₀))) t

/-- The conditions of `halfZ`, and then the test `f` of a bound of `lossZ` at the part `w / W`. -/
def lossN (K : K3 ℕ) (w W x₀ x₁ y₀ y₁ z₀ z₁ : ℕ) (f : ℕ → Bool) : Bool :=
  andB (andB (Nat.ble (w + 1) W) (Nat.ble (20 * (3141593 * x₁)) 6291456000000)) <|
  andB (andB (Nat.ble (20 * (3141593 * y₁)) 6291456000000) (Nat.ble (20 * (3141593 * z₁)) 6291456000000)) <|
  letN (th x₁) fun d => letN (th (Nat.max (ds (y₀ + z₀) x₁) (ds (y₁ + z₁) x₀))) fun l =>
  letS (shortV d (th y₁)) fun n1 => letS (shortV d (th z₁)) fun n2 => letS (farV d (th (y₁ + z₁)) l) fun n3 =>
  andB (andB (andB (Nat.ble (mu n1.U n1.U + 1) D) (Nat.ble (mu n2.U n2.U + 1) D)) (Nat.ble (mu n3.U n3.U + 1) D)) <|
  andB (andB (andB (Nat.ble (n1.U + 1) D) (Nat.ble (n2.U + 1) D)) (Nat.ble (n3.U + 1) D)) <|
  letN (rayZN K n1 n2 n3 l x₀ x₁ y₀ y₁ z₀ z₁) fun R => letN ((W - w) * D / W + 1) fun s => letN (mu (dv (mu s s) 24) R) f

theorem small {x : ℕ} (h : 20 * (3141593 * x) ≤ 6291456000000) : θq * (x : ℚ) ≤ 1 / 20 := by
  have h4 : 20 * (3141593 * (x : ℚ)) ≤ 6291456000000 := by exact_mod_cast h
  rw [θq]
  linarith

theorem rayZN_up {K : K3 ℚ} {k : K3 ℕ} (hK : KUp K k) {x₀ x₁ y₀ y₁ z₀ z₁ l : ℕ} {n1 n2 n3 : SB ℕ} (h1 : SUp (sZ (θq * (x₁ : ℚ)) (θq * (y₁ : ℚ))) n1)
    (h2 : SUp (sZ (θq * (x₁ : ℚ)) (θq * (z₁ : ℚ))) n2)
    (h3 : SUp (fZ (θq * (x₁ : ℚ)) (θq * ((y₁ : ℚ) + (z₁ : ℚ))) (θq * max |(y₀ : ℚ) + (z₀ : ℚ) - (x₁ : ℚ)| |(y₁ : ℚ) + (z₁ : ℚ) - (x₀ : ℚ)|)) n3)
    (hl : Up (θq * max |(y₀ : ℚ) + (z₀ : ℚ) - (x₁ : ℚ)| |(y₁ : ℚ) + (z₁ : ℚ) - (x₀ : ℚ)|) l) :
    Up (rayP K (rnZ θq (x₀ : ℚ) (x₁ : ℚ) (y₀ : ℚ) (y₁ : ℚ) (z₀ : ℚ) (z₁ : ℚ))) (rayZN k n1 n2 n3 l x₀ x₁ y₀ y₁ z₀ z₁) := by
  rw [rayZN, letN_eq]
  have c1 : Up (θq * ((x₁ : ℚ) + (y₁ : ℚ))) (th (x₁ + y₁)) := by rw [← Nat.cast_add]; exact th_up _
  have c2 : Up (θq * ((x₁ : ℚ) + (z₁ : ℚ))) (th (x₁ + z₁)) := by rw [← Nat.cast_add]; exact th_up _
  have c3 : Up (θq * (2 * (x₁ : ℚ) + (y₁ : ℚ) + (z₁ : ℚ))) (th (2 * x₁ + y₁ + z₁)) := by
    have e : 2 * (x₁ : ℚ) + (y₁ : ℚ) + (z₁ : ℚ) = ((2 * x₁ + y₁ + z₁ : ℕ) : ℚ) := by push_cast; rfl
    rw [e]
    exact th_up _
  have c4 : Up (θq * ((x₁ : ℚ) + (y₁ : ℚ) + (z₁ : ℚ))) (th (x₁ + y₁ + z₁)) := by rw [← Nat.cast_add, ← Nat.cast_add]; exact th_up _
  have c5 : Up (θq * max |(x₀ : ℚ) + (z₀ : ℚ) - (y₁ : ℚ)| |(x₁ : ℚ) + (z₁ : ℚ) - (y₀ : ℚ)|) _ :=
    max_up1 (a := x₀ + z₀) (b := y₁) (c := x₁ + z₁) (d := y₀) (by rw [Nat.cast_add]) (by rw [Nat.cast_add])
  have c6 : Up (θq * max |(x₀ : ℚ) + (y₀ : ℚ) - (z₁ : ℚ)| |(x₁ : ℚ) + (y₁ : ℚ) - (z₀ : ℚ)|) _ :=
    max_up1 (a := x₀ + y₀) (b := z₁) (c := x₁ + y₁) (d := z₀) (by rw [Nat.cast_add]) (by rw [Nat.cast_add])
  exact rayN_up hK (x := rnZ θq (x₀ : ℚ) (x₁ : ℚ) (y₀ : ℚ) (y₁ : ℚ) (z₀ : ℚ) (z₁ : ℚ)) h1 h2 h3 c1 c2 c3 hl c4 c5 c6 c4

theorem lossN_ok {K : K3 ℚ} {k : K3 ℕ} (hK : KUp K k) {w W x₀ x₁ y₀ y₁ z₀ z₁ : ℕ} {f : ℕ → Bool} (h : lossN k w W x₀ x₁ y₀ y₁ z₀ z₁ f = true) :
    w < W ∧ halfZ x₀ x₁ y₀ y₁ z₀ z₁ = true ∧ ∃ n : ℕ, Up (lossZ K ((w : ℚ) / (W : ℚ)) x₀ x₁ y₀ y₁ z₀ z₁) n ∧ f n = true := by
  simp only [lossN, letN_eq, letS_eq, andB_iff, ble_iff] at h
  obtain ⟨⟨hw, hx⟩, ⟨hy, hz⟩, ⟨⟨m1, m2⟩, m3⟩, ⟨⟨l1, l2⟩, l3⟩, hf⟩ := h
  have hl : Up (θq * max |(y₀ : ℚ) + (z₀ : ℚ) - (x₁ : ℚ)| |(y₁ : ℚ) + (z₁ : ℚ) - (x₀ : ℚ)|) _ :=
    max_up1 (a := y₀ + z₀) (b := x₁) (c := y₁ + z₁) (d := x₀) (by rw [Nat.cast_add]) (by rw [Nat.cast_add])
  have ht : Up (θq * ((y₁ : ℚ) + (z₁ : ℚ))) (th (y₁ + z₁)) := by rw [← Nat.cast_add]; exact th_up _
  have n1 := shortV_up (th_up x₁) (th_up y₁) m1
  have n2 := shortV_up (th_up x₁) (th_up z₁) m2
  have n3 := farV_up (th_up x₁) ht hl m3
  have g1 := shortZ_lt n1 l1
  have g2 := shortZ_lt n2 l2
  have g3 := farZ_lt n3 l3
  have L := (Up.dv 24 (by norm_num) (c := 24) (by norm_num) (part_up hw).p2).mul (rayZN_up hK n1 n2 n3 hl)
  refine ⟨hw, ?_, _, L, hf⟩
  rw [halfZ, decide_eq_true (small hx), decide_eq_true (small hy), decide_eq_true (small hz), decide_eq_true g1, decide_eq_true g2, decide_eq_true g3]
  rfl

/- ### The trees -/

/-- `coneT` with whole numbers. -/
def coneN (K : K3 ℕ) (S : Cov_.RT) (t : Tiny) (W₀ W : ℕ) : ZT → ℕ → ℕ → ℕ → ℕ → Bool
  | .o, u₀, _, _, v₁ => Nat.ble (v₁ + 1) u₀
  | .t, u₀, u₁, v₀, v₁ => andB (andB (meetX t W u₁ v₁) (Nat.ble t.xa W₀)) (lossN K t.xa W W W u₀ u₁ v₀ v₁ fun n =>
      decide (((4 * n * t.xa : ℕ) : ℚ) / ((W * D : ℕ) : ℚ) ≤ fromX t W u₀ u₁ v₀ v₁))
  | .r k, u₀, u₁, v₀, v₁ => andB (andB (meetX t W u₁ v₁) (andB (Nat.ble t.xa W₀) (Nat.ble k 128))) (lossN K t.xa W W W u₀ u₁ v₀ v₁ fun n =>
      andB (decide (((k * k * n * t.xa : ℕ) : ℚ) / ((4096 * W * D : ℕ) : ℚ) ≤ fromX t W u₀ u₁ v₀ v₁))
        (Cov_.hasT S W u₀ u₁ v₀ v₁ ((128 - k) * (128 - k) * (n * 1152921504606846976) / (4096 * D) + 1)))
  | .q k w, u₀, u₁, v₀, v₁ => andB (andB (Nat.ble 1 w) (andB (Nat.ble w W₀) (Nat.ble k 128))) (lossN K w W W W u₀ u₁ v₀ v₁ fun n =>
      andB (Cov_.hasT S w (u₀ * w / W) (cdN (u₁ * w) W) (v₀ * w / W) (cdN (v₁ * w) W) (k * k * (n * 1152921504606846976) * w / (4096 * W * D) + 1))
        (Cov_.hasT S W u₀ u₁ v₀ v₁ ((128 - k) * (128 - k) * (n * 1152921504606846976) / (4096 * D) + 1)))
  | .u x a b, u₀, u₁, v₀, v₁ => andB (coneN K S t W₀ W a u₀ x v₀ v₁) (coneN K S t W₀ W b x u₁ v₀ v₁)
  | .v x a b, u₀, u₁, v₀, v₁ => andB (coneN K S t W₀ W a u₀ u₁ v₀ x) (coneN K S t W₀ W b u₀ u₁ x v₁)

/-- `wallT` with whole numbers. -/
def wallN (K : K3 ℕ) (t : Tiny) (V : ℕ) : ZT → ℕ → ℕ → ℕ → ℕ → Bool
  | .o, _, _, _, _ => false
  | .t, x₀, x₁, y₀, y₁ => andB (andB (Nat.ble y₁ V) (Nat.ble (x₁ * t.xv) (V * t.xa))) (lossN K t.xv V x₀ x₁ y₀ y₁ V V fun n =>
      decide (((4 * n * t.xv : ℕ) : ℚ) / ((V * D : ℕ) : ℚ) ≤ fromZ t V x₀ x₁ y₀ y₁))
  | .r _, _, _, _, _ => false
  | .q _ _, _, _, _, _ => false
  | .u x a b, x₀, x₁, y₀, y₁ => andB (wallN K t V a x₀ x y₀ y₁) (wallN K t V b x x₁ y₀ y₁)
  | .v x a b, x₀, x₁, y₀, y₁ => andB (wallN K t V a x₀ x₁ y₀ x) (wallN K t V b x₀ x₁ x y₁)

/-- `zeroB` with whole numbers. -/
def zeroN (KL : LConst) (K : K3 ℕ) (S : Cov_.RT) (t : Tiny) (W V : ℕ) (T₁ T₂ : ZT) (l₁ l₂ : List Strip) : Bool :=
  andB (andB (andB (t.B KL S) (decide (t.xa < W) && decide (t.xv < V) && decide (W * t.xv = V * t.xa) && decide (W + V ≤ 2 ^ 20)))
    (andB (coneN K S t t.xa W T₁ 0 V 0 V) (wallN K t V T₂ 0 W 0 V))) (andB (faceA KL S W V 0 l₁) (faceV KL S W V 0 l₂))

/- ### They imply the tests over the rationals -/

theorem four_le {q : ℚ} {n a W : ℕ} (hW : 0 < W) (L : Up q n) {m : ℚ} (h : ((4 * n * a : ℕ) : ℚ) / ((W * D : ℕ) : ℚ) ≤ m) :
    4 * q * ((a : ℚ) / (W : ℚ)) ≤ m := by
  have hW' : (0 : ℚ) < (W : ℚ) := by exact_mod_cast hW
  refine le_trans ?_ h
  have L2 : q ≤ (n : ℚ) / (D : ℚ) := (le_div_iff₀ D0).2 L.2
  have e : ((4 * n * a : ℕ) : ℚ) / ((W * D : ℕ) : ℚ) = 4 * ((n : ℚ) / (D : ℚ)) * ((a : ℚ) / (W : ℚ)) := by
    have := D0.ne'
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    field_simp
    push_cast
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left L2 (by norm_num)) (by positivity)

theorem part_le {q : ℚ} {n a W k : ℕ} (hW : 0 < W) (L : Up q n) {m : ℚ} (h : ((k * k * n * a : ℕ) : ℚ) / ((4096 * W * D : ℕ) : ℚ) ≤ m) :
    ((k : ℚ) / 64) ^ 2 * q * ((a : ℚ) / (W : ℚ)) ≤ m := by
  have hW' : (0 : ℚ) < (W : ℚ) := by exact_mod_cast hW
  refine le_trans ?_ h
  have L2 : q ≤ (n : ℚ) / (D : ℚ) := (le_div_iff₀ D0).2 L.2
  have e : ((k * k * n * a : ℕ) : ℚ) / ((4096 * W * D : ℕ) : ℚ) = ((k : ℚ) / 64) ^ 2 * ((n : ℚ) / (D : ℚ)) * ((a : ℚ) / (W : ℚ)) := by
    have := D0.ne'
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    field_simp
    push_cast
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left L2 (_root_.sq_nonneg _)) (by positivity)

theorem coneT_of_N {K : K3 ℚ} {k' : K3 ℕ} (hK : KUp K k') {S : Cov_.RT} {t : Tiny} {W₀ W : ℕ} :
    ∀ (T : ZT) (u₀ u₁ v₀ v₁ : ℕ), coneN k' S t W₀ W T u₀ u₁ v₀ v₁ = true → coneT K S t W₀ W T u₀ u₁ v₀ v₁ = true
  | .o, u₀, u₁, v₀, v₁, h => by
    simp only [coneN, ble_iff] at h
    simp only [coneT, decide_eq_true_eq]
    exact h
  | .t, u₀, u₁, v₀, v₁, h => by
    simp only [coneN, andB_iff, ble_iff] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨hw, h4, n, L, h5⟩ := lossN_ok hK h3
    have h6 := four_le (Nat.zero_lt_of_lt hw) L (of_decide_eq_true h5)
    rw [coneT, h4, h1, decide_eq_true h2, decide_eq_true h6]
    rfl
  | .r k, u₀, u₁, v₀, v₁, h => by
    simp only [coneN, andB_iff, ble_iff] at h
    obtain ⟨⟨h1, h2, hk⟩, h3⟩ := h
    obtain ⟨hw, h4, n, L, h5⟩ := lossN_ok hK h3
    obtain ⟨h7, h8⟩ := andB_iff.1 h5
    have h6 := part_le (Nat.zero_lt_of_lt hw) L (of_decide_eq_true h7)
    have h9 := hasT_mono (mar1 hk L) h8
    rw [← mul_assoc] at h9
    rw [coneT, h4, h1, decide_eq_true h2, decide_eq_true h6, h9]
    rfl
  | .q k w, u₀, u₁, v₀, v₁, h => by
    simp only [coneN, andB_iff, ble_iff] at h
    obtain ⟨⟨h1, h2, hk⟩, h3⟩ := h
    obtain ⟨hw, h4, n, L, h5⟩ := lossN_ok hK h3
    obtain ⟨h7, h8⟩ := andB_iff.1 h5
    have h9 := hasT_mono (mar1 hk L) h8
    have h6 := hasT_mono (mar0 (Nat.zero_lt_of_lt hw) L) h7
    rw [← mul_assoc] at h9
    rw [← mul_assoc, mul_right_comm] at h6
    rw [coneT, h4, decide_eq_true (show 0 < w from h1), decide_eq_true hw, decide_eq_true h2, h6, h9]
    rfl
  | .u x a b, u₀, u₁, v₀, v₁, h => by
    simp only [coneN, andB_iff] at h
    simp only [coneT, Bool.and_eq_true]
    exact ⟨coneT_of_N hK a _ _ _ _ h.1, coneT_of_N hK b _ _ _ _ h.2⟩
  | .v x a b, u₀, u₁, v₀, v₁, h => by
    simp only [coneN, andB_iff] at h
    simp only [coneT, Bool.and_eq_true]
    exact ⟨coneT_of_N hK a _ _ _ _ h.1, coneT_of_N hK b _ _ _ _ h.2⟩

theorem wallT_of_N {K : K3 ℚ} {k' : K3 ℕ} (hK : KUp K k') {t : Tiny} {V : ℕ} :
    ∀ (T : ZT) (x₀ x₁ y₀ y₁ : ℕ), wallN k' t V T x₀ x₁ y₀ y₁ = true → wallT K t V T x₀ x₁ y₀ y₁ = true
  | .o, _, _, _, _, h => h
  | .t, x₀, x₁, y₀, y₁, h => by
    simp only [wallN, andB_iff, ble_iff] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨hw, h4, n, L, h5⟩ := lossN_ok hK h3
    have h6 := four_le (Nat.zero_lt_of_lt hw) L (of_decide_eq_true h5)
    rw [wallT, h4, decide_eq_true hw, decide_eq_true h1, decide_eq_true h2, decide_eq_true h6]
    rfl
  | .r _, _, _, _, _, h => h
  | .q _ _, _, _, _, _, h => h
  | .u x a b, x₀, x₁, y₀, y₁, h => by
    simp only [wallN, andB_iff] at h
    simp only [wallT, Bool.and_eq_true]
    exact ⟨wallT_of_N hK a _ _ _ _ h.1, wallT_of_N hK b _ _ _ _ h.2⟩
  | .v x a b, x₀, x₁, y₀, y₁, h => by
    simp only [wallN, andB_iff] at h
    simp only [wallT, Bool.and_eq_true]
    exact ⟨wallT_of_N hK a _ _ _ _ h.1, wallT_of_N hK b _ _ _ _ h.2⟩

/-- **The test with whole numbers gives the test over the rationals.** -/
theorem zeroB_of_N {KL : LConst} {K : K3 ℚ} {k' : K3 ℕ} (hK : KUp K k') {S : Cov_.RT} {t : Tiny} {W V : ℕ} {T₁ T₂ : ZT} {l₁ l₂ : List Strip}
    (h : zeroN KL k' S t W V T₁ T₂ l₁ l₂ = true) : zeroB KL K S t W V T₁ T₂ l₁ l₂ = true := by
  obtain ⟨h1, h2⟩ := andB_iff.1 h
  obtain ⟨h3, h4⟩ := andB_iff.1 h1
  obtain ⟨h5, h6⟩ := andB_iff.1 h3
  obtain ⟨h7, h8⟩ := andB_iff.1 h4
  obtain ⟨h9, h10⟩ := andB_iff.1 h2
  rw [zeroB, cornerB, h5, h6, coneT_of_N hK _ _ _ _ _ h7, wallT_of_N hK _ _ _ _ _ h8, h9, h10]
  rfl

end

end E99Hoop.Slim.W3.N
