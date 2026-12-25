module

public import E99Hoop.Slim.S04.FB

@[expose] public section

/-!
# The check behind `StepBounds`: the products of a wave on natural numbers

Written by a script; don't edit by hand. `partJ` (real and imaginary part of `w_k` and its derivatives) is most
of the work of `nodeF`. Here it runs on `ℕ`: a number `x` stands as `x + b` with a fixed bias `b` (`2^120` for the values, `2^16` for the coefficients), so
no sign is looked at; every difference is one subtraction, right because the sizes are checked (`ck`). **`allN_ok`**: what `allN` accepts, `nodeOK` accepts.
-/

set_option autoImplicit false

open E99Hoop.Sound.Bounds

namespace E99Hoop.Slim.S04.FB_

noncomputable section

/- ### Biased numbers -/

/-- `x'` stands for the value `x`. -/
def Bz (x' : ℕ) (x : ℤ) : Prop := (x' : ℤ) = x + 1329227995784915872903807060280344576 ∧ |x| ≤ 1329227995784915872903807060280344576
/-- `a'` stands for the coefficient `a`. -/
def Bc (a' : ℕ) (a : ℤ) : Prop := (a' : ℤ) = a + 65536 ∧ |a| ≤ 131072

theorem subN {P N : ℕ} {v : ℤ} (h : (P : ℤ) - (N : ℤ) = v) (hv : 0 ≤ v) : ((Nat.sub P N : ℕ) : ℤ) = v := by
  have e : Nat.sub P N = P - N := rfl
  rw [e]
  omega

theorem mul_bd {a x A X : ℤ} (ha : |a| ≤ A) (hx : |x| ≤ X) : -(A * X) ≤ a * x ∧ a * x ≤ A * X := by
  rw [← abs_le, abs_mul]
  exact mul_le_mul ha hx (abs_nonneg _) ((abs_nonneg _).trans ha)

def bz (x : ℤ) : ℕ := @Int.rec (fun _ => ℕ) (fun n => Nat.add 1329227995784915872903807060280344576 n) (fun n => Nat.sub 1329227995784915872903807060280344576 (Nat.succ n)) x
def ck (x : ℕ) : Bool := andF (Nat.ble 1 x) (Nat.ble x 2658455991569831745807614120560689152)

theorem bz_ok {x : ℤ} (h : ck (bz x) = true) : Bz (bz x) x := by
  rw [ck, andF_eq, Bool.and_eq_true] at h
  have h1 := Nat.le_of_ble_eq_true h.1
  have h2 := Nat.le_of_ble_eq_true h.2
  cases x with
  | ofNat n =>
    have e : bz (Int.ofNat n) = 1329227995784915872903807060280344576 + n := rfl
    rw [e] at h1 h2 ⊢
    constructor
    · rw [Int.ofNat_eq_natCast]
      omega
    · rw [Int.ofNat_eq_natCast, abs_le]
      constructor <;> omega
  | negSucc n =>
    have e : bz (Int.negSucc n) = 1329227995784915872903807060280344576 - (n + 1) := rfl
    rw [e] at h1 h2 ⊢
    constructor
    · rw [Int.negSucc_eq]
      omega
    · rw [Int.negSucc_eq, abs_le]
      constructor <;> omega

/- ### The parts -/

/-- `a x + b y` -/
def xN (a b x y : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.add (Nat.mul a x) (Nat.mul b y)) 1568021146771684439639230191045587918389248) (Nat.add (Nat.mul 1329227995784915872903807060280344576 (Nat.add a b)) (Nat.mul 65536 (Nat.add x y)))
/-- `b x - a y` -/
def yN (a b x y : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.add (Nat.mul b x) (Nat.mul 1329227995784915872903807060280344576 a)) (Nat.add (Nat.mul 65536 y) 1393796574908163946345982392040522594123776))
    (Nat.add (Nat.add (Nat.mul a y) (Nat.mul 1329227995784915872903807060280344576 b)) (Nat.mul 65536 x))

theorem xN_eq {a' b' x' y' : ℕ} {a b x y : ℤ} (ha : Bc a' a) (hb : Bc b' b) (hx : Bz x' x) (hy : Bz y' y) :
    ((xN a' b' x' y' : ℕ) : ℤ) = a * x + b * y + 1393796574908163946345982392040522594123776 ∧ |a * x + b * y| ≤ 348449143727040986586495598010130648530944 := by
  have h1 := mul_bd ha.2 hx.2
  have h2 := mul_bd hb.2 hy.2
  norm_num at h1 h2
  refine ⟨subN ?_ (by linarith [h1.1, h2.1]), abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩⟩
  change (((a' * x' + b' * y' + 1568021146771684439639230191045587918389248 : ℕ) : ℤ)) - ((1329227995784915872903807060280344576 * (a' + b') + 65536 * (x' + y') : ℕ) : ℤ) = _
  push_cast
  rw [ha.1, hb.1, hx.1, hy.1]
  ring

theorem yN_eq {a' b' x' y' : ℕ} {a b x y : ℤ} (ha : Bc a' a) (hb : Bc b' b) (hx : Bz x' x) (hy : Bz y' y) :
    ((yN a' b' x' y' : ℕ) : ℤ) = b * x - a * y + 1393796574908163946345982392040522594123776 ∧ |b * x - a * y| ≤ 348449143727040986586495598010130648530944 := by
  have h1 := mul_bd hb.2 hx.2
  have h2 := mul_bd ha.2 hy.2
  norm_num at h1 h2
  refine ⟨subN ?_ (by linarith [h1.1, h2.2]), abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩⟩
  change (((b' * x' + 1329227995784915872903807060280344576 * a' + (65536 * y' + 1393796574908163946345982392040522594123776) : ℕ) : ℤ)) - ((a' * y' + 1329227995784915872903807060280344576 * b' + 65536 * x' : ℕ) : ℤ) = _
  push_cast
  rw [ha.1, hb.1, hx.1, hy.1]
  ring

/-- The product of two values, rounded down as `mu` does, with the bias `2^200`. -/
def mN (t s : ℕ) : ℕ := Nat.shiftRight (Nat.sub (Nat.add (Nat.mul t s) 2177973238943377956493172365447253847452456666450758349372187271013736777514152361984) (Nat.add (Nat.mul 1329227995784915872903807060280344576 t) (Nat.mul 177023315385936086497510531648282693634472542208 s))) 80

theorem mN_eq {t' s' : ℕ} {t s : ℤ} (ht : (t' : ℤ) = t + 177023315385936086497510531648282693634472542208) (bt : |t| ≤ 44255828846484021624377632912070673408618135552) (hs : Bz s' s) : ((mN t' s' : ℕ) : ℤ) = mu t s + 1606938044258990275541962092341162602522202993782792835301376 := by
  have h1 := mul_bd bt hs.2
  norm_num at h1
  have h2 : ((Nat.sub (Nat.add (Nat.mul t' s') 2177973238943377956493172365447253847452456666450758349372187271013736777514152361984) (Nat.add (Nat.mul 1329227995784915872903807060280344576 t') (Nat.mul 177023315385936086497510531648282693634472542208 s')) : ℕ) : ℤ) = t * s + 1606938044258990275541962092341162602522202993782792835301376 * 1208925819614629174706176 := by
    refine subN ?_ (by linarith [h1.1])
    change (((t' * s' + 2177973238943377956493172365447253847452456666450758349372187271013736777514152361984 : ℕ) : ℤ)) - ((1329227995784915872903807060280344576 * t' + 177023315385936086497510531648282693634472542208 * s' : ℕ) : ℤ) = _
    push_cast
    rw [ht, hs.1]
    ring
  have e1 : mN t' s' = Nat.sub (Nat.add (Nat.mul t' s') 2177973238943377956493172365447253847452456666450758349372187271013736777514152361984) (Nat.add (Nat.mul 1329227995784915872903807060280344576 t') (Nat.mul 177023315385936086497510531648282693634472542208 s')) / 2 ^ 80 := Nat.shiftRight_eq_div_pow _ 80
  have e2 : mu t s = (t * s) / ((2 ^ 80 : ℕ) : ℤ) := Int.shiftRight_eq_div_pow _ _
  rw [e1, e2, Int.natCast_div, h2]
  norm_num
  omega

/-- `c p` and the rest `m` of a line, with the bias `17·2^200`. -/
def cN (c p m : ℕ) : ℕ := Nat.sub (Nat.add (Nat.mul c p) m) (Nat.add (Nat.mul 1329227995784915872903807060280344576 c) (Nat.mul 65536 p))

theorem cN_eq {c' p' m' : ℕ} {c p m : ℤ} (hc : Bc c' c) (hp : Bz p' p) (hm : (m' : ℤ) = m + 27317946752402834684300467855731524489524074793810010862256128) (h0 : -(16 * 1606938044258990275541962092341162602522202993782792835301376) ≤ m) :
    ((cN c' p' m' : ℕ) : ℤ) = c * p + m + 27317946752402834684213355569799764242877450894307478200123392 := by
  have h1 := mul_bd hc.2 hp.2
  norm_num at h1 h0
  refine subN ?_ (by linarith [h1.1])
  change (((c' * p' + m' : ℕ) : ℤ)) - ((1329227995784915872903807060280344576 * c' + 65536 * p' : ℕ) : ℤ) = _
  push_cast
  rw [hc.1, hp.1, hm]
  ring

def l0N (X Y Z : ℕ) : ℕ := Nat.add (Nat.add X Y) (Nat.add Z 177019133996211362005671493701106572066690170880)
def l1N (X Y Z : ℕ) : ℕ := Nat.add (Nat.add (Nat.mul 6 X) (Nat.mul 12 Y)) (Nat.add (Nat.mul 18 Z) 176973138709239392595442076282169234821084086272)
def l2N (X Y Z : ℕ) : ℕ := Nat.sub 177725788859689801126468906773871117021910925312 (Nat.add (Nat.add (Nat.mul 36 X) (Nat.mul 144 Y)) (Nat.mul 324 Z))
def l3N (X Y Z : ℕ) : ℕ := Nat.sub 187861477552421969344296890728789797326379024384 (Nat.add (Nat.add (Nat.mul 216 X) (Nat.mul 1728 Y)) (Nat.mul 5832 Z))
def l4N (X Y Z : ℕ) : ℕ := Nat.add (Nat.add (Nat.mul 1296 X) (Nat.mul 20736 Y)) (Nat.mul 104976 Z)

theorem l0N_eq {X Y Z : ℕ} {x y z : ℤ} (hx : (X : ℤ) = x + 1393796574908163946345982392040522594123776) (hy : (Y : ℤ) = y + 1393796574908163946345982392040522594123776) (hz : (Z : ℤ) = z + 1393796574908163946345982392040522594123776)
    (bx : |x| ≤ 348449143727040986586495598010130648530944) (by' : |y| ≤ 348449143727040986586495598010130648530944) (bz' : |z| ≤ 348449143727040986586495598010130648530944) :
    ((l0N X Y Z : ℕ) : ℤ) = x + y + z + 177023315385936086497510531648282693634472542208 ∧ |x + y + z| ≤ 44255828846484021624377632912070673408618135552 := by
  rw [abs_le] at bx by' bz'
  refine ⟨?_, abs_le.2 ⟨by omega, by omega⟩⟩
  simp only [l0N, Nat.add_eq]
  omega

theorem l1N_eq {X Y Z : ℕ} {x y z : ℤ} (hx : (X : ℤ) = x + 1393796574908163946345982392040522594123776) (hy : (Y : ℤ) = y + 1393796574908163946345982392040522594123776) (hz : (Z : ℤ) = z + 1393796574908163946345982392040522594123776)
    (bx : |x| ≤ 348449143727040986586495598010130648530944) (by' : |y| ≤ 348449143727040986586495598010130648530944) (bz' : |z| ≤ 348449143727040986586495598010130648530944) :
    ((l1N X Y Z : ℕ) : ℤ) = 6 * x + 12 * y + 18 * z + 177023315385936086497510531648282693634472542208 ∧ |6 * x + 12 * y + 18 * z| ≤ 44255828846484021624377632912070673408618135552 := by
  rw [abs_le] at bx by' bz'
  refine ⟨?_, abs_le.2 ⟨by omega, by omega⟩⟩
  simp only [l1N, Nat.add_eq, Nat.mul_eq]
  omega

theorem l2N_eq {X Y Z : ℕ} {x y z : ℤ} (hx : (X : ℤ) = x + 1393796574908163946345982392040522594123776) (hy : (Y : ℤ) = y + 1393796574908163946345982392040522594123776) (hz : (Z : ℤ) = z + 1393796574908163946345982392040522594123776)
    (bx : |x| ≤ 348449143727040986586495598010130648530944) (by' : |y| ≤ 348449143727040986586495598010130648530944) (bz' : |z| ≤ 348449143727040986586495598010130648530944) :
    ((l2N X Y Z : ℕ) : ℤ) = -(36 * x + 144 * y + 324 * z) + 177023315385936086497510531648282693634472542208 ∧ |-(36 * x + 144 * y + 324 * z)| ≤ 44255828846484021624377632912070673408618135552 := by
  rw [abs_le] at bx by' bz'
  refine ⟨?_, abs_le.2 ⟨by omega, by omega⟩⟩
  simp only [l2N, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  omega

theorem l3N_eq {X Y Z : ℕ} {x y z : ℤ} (hx : (X : ℤ) = x + 1393796574908163946345982392040522594123776) (hy : (Y : ℤ) = y + 1393796574908163946345982392040522594123776) (hz : (Z : ℤ) = z + 1393796574908163946345982392040522594123776)
    (bx : |x| ≤ 348449143727040986586495598010130648530944) (by' : |y| ≤ 348449143727040986586495598010130648530944) (bz' : |z| ≤ 348449143727040986586495598010130648530944) :
    ((l3N X Y Z : ℕ) : ℤ) = -(216 * x + 1728 * y + 5832 * z) + 177023315385936086497510531648282693634472542208 ∧ |-(216 * x + 1728 * y + 5832 * z)| ≤ 44255828846484021624377632912070673408618135552 := by
  rw [abs_le] at bx by' bz'
  refine ⟨?_, abs_le.2 ⟨by omega, by omega⟩⟩
  simp only [l3N, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  omega

theorem l4N_eq {X Y Z : ℕ} {x y z : ℤ} (hx : (X : ℤ) = x + 1393796574908163946345982392040522594123776) (hy : (Y : ℤ) = y + 1393796574908163946345982392040522594123776) (hz : (Z : ℤ) = z + 1393796574908163946345982392040522594123776)
    (bx : |x| ≤ 348449143727040986586495598010130648530944) (by' : |y| ≤ 348449143727040986586495598010130648530944) (bz' : |z| ≤ 348449143727040986586495598010130648530944) :
    ((l4N X Y Z : ℕ) : ℤ) = 1296 * x + 20736 * y + 104976 * z + 177023315385936086497510531648282693634472542208 ∧ |1296 * x + 20736 * y + 104976 * z| ≤ 44255828846484021624377632912070673408618135552 := by
  rw [abs_le] at bx by' bz'
  refine ⟨?_, abs_le.2 ⟨by omega, by omega⟩⟩
  simp only [l4N, Nat.add_eq, Nat.mul_eq]
  omega

def partN (x6 y6 x12 y12 x18 y18 S0 S1 S2 S3 S4 P0 P1 P2 P3 P4 c a1 a2 a3 b1 b2 b3 : ℕ) (K : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  letN (xN a1 b1 x6 y6) fun X1 : ℕ => letN (yN a1 b1 x6 y6) fun Y1 : ℕ => letN (xN a2 b2 x12 y12) fun X2 : ℕ => letN (yN a2 b2 x12 y12) fun Y2 : ℕ =>
  letN (xN a3 b3 x18 y18) fun X3 : ℕ => letN (yN a3 b3 x18 y18) fun Y3 : ℕ =>
  letN (l0N X1 X2 X3) fun T0 : ℕ =>
  letN (l1N Y1 Y2 Y3) fun T1 : ℕ =>
  letN (l2N X1 X2 X3) fun T2 : ℕ =>
  letN (l3N Y1 Y2 Y3) fun T3 : ℕ =>
  letN (l4N X1 X2 X3) fun T4 : ℕ =>
    K (cN c P0 (Nat.add (mN T0 S0) 25711008708143844408758505763390361887001871800027218026954752))
      (cN c P1 (Nat.add (Nat.add (mN T1 S0) (mN T0 S1)) 24104070663884854133216543671049199284479668806244425191653376))
      (cN c P2 (Nat.add (Nat.add (Nat.add (mN T2 S0) (Nat.mul 2 (mN T1 S1))) (mN T0 S2)) 20890194575366873582132619486366874079435262818678839521050624))
      (cN c P3 (Nat.add (Nat.add (Nat.add (Nat.add (mN T3 S0) (Nat.mul 3 (mN T2 S1))) (Nat.mul 3 (mN T1 S2))) (mN T0 S3)) 14462442398330912479964771117002223669346450843547668179845120))
      (cN c P4 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (mN T4 S0) (Nat.mul 4 (mN T3 S1))) (Nat.mul 6 (mN T2 S2))) (Nat.mul 4 (mN T1 S3))) (mN T0 S4)) 1606938044258990275629074378272922849168826893285325497434112))

/-- The size of the values of a wave. -/
structure BS (S' : ℕ × ℕ × ℕ × ℕ × ℕ) (S : SJ) : Prop where
  h0 : Bz S'.1 S.s0
  h1 : Bz S'.2.1 S.s1
  h2 : Bz S'.2.2.1 S.s2
  h3 : Bz S'.2.2.2.1 S.s3
  h4 : Bz S'.2.2.2.2 S.s4

theorem partN_eq (nd : Node) {S P : SJ} {x6 y6 x12 y12 x18 y18 S0 S1 S2 S3 S4 P0 P1 P2 P3 P4 c' a1' a2' a3' b1' b2' b3' : ℕ} {c a1 a2 a3 b1 b2 b3 : ℤ}
    (z1 : Bz x6 nd.z6.re) (z2 : Bz y6 nd.z6.im) (z3 : Bz x12 nd.z12.re) (z4 : Bz y12 nd.z12.im) (z5 : Bz x18 nd.z18.re) (z6 : Bz y18 nd.z18.im)
    (hS : BS (S0, S1, S2, S3, S4) S) (hP : BS (P0, P1, P2, P3, P4) P) (hc : Bc c' c) (h1 : Bc a1' a1) (h2 : Bc a2' a2) (h3 : Bc a3' a3)
    (k1 : Bc b1' b1) (k2 : Bc b2' b2) (k3 : Bc b3' b3) (K : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    ∃ v0 v1 v2 v3 v4 : ℕ, partN x6 y6 x12 y12 x18 y18 S0 S1 S2 S3 S4 P0 P1 P2 P3 P4 c' a1' a2' a3' b1' b2' b3' K = K v0 v1 v2 v3 v4 ∧
      (v0 : ℤ) = (partJ nd S P c a1 a2 a3 b1 b2 b3).s0 + 27317946752402834684213355569799764242877450894307478200123392 ∧ (v1 : ℤ) = (partJ nd S P c a1 a2 a3 b1 b2 b3).s1 + 27317946752402834684213355569799764242877450894307478200123392 ∧
      (v2 : ℤ) = (partJ nd S P c a1 a2 a3 b1 b2 b3).s2 + 27317946752402834684213355569799764242877450894307478200123392 ∧ (v3 : ℤ) = (partJ nd S P c a1 a2 a3 b1 b2 b3).s3 + 27317946752402834684213355569799764242877450894307478200123392 ∧
      (v4 : ℤ) = (partJ nd S P c a1 a2 a3 b1 b2 b3).s4 + 27317946752402834684213355569799764242877450894307478200123392 := by
  obtain ⟨X1, dX1⟩ := xN_eq h1 k1 z1 z2
  obtain ⟨Y1, dY1⟩ := yN_eq h1 k1 z1 z2
  obtain ⟨X2, dX2⟩ := xN_eq h2 k2 z3 z4
  obtain ⟨Y2, dY2⟩ := yN_eq h2 k2 z3 z4
  obtain ⟨X3, dX3⟩ := xN_eq h3 k3 z5 z6
  obtain ⟨Y3, dY3⟩ := yN_eq h3 k3 z5 z6
  obtain ⟨S0', S1', S2', S3', S4'⟩ := hS
  obtain ⟨P0', P1', P2', P3', P4'⟩ := hP
  simp only at S0' S1' S2' S3' S4' P0' P1' P2' P3' P4'
  simp only [partN, letN_eq]
  refine ⟨_, _, _, _, _, rfl, ?_⟩
  simp only [partJ]
  generalize xN a1' b1' x6 y6 = U1 at *
  generalize yN a1' b1' x6 y6 = V1 at *
  generalize xN a2' b2' x12 y12 = U2 at *
  generalize yN a2' b2' x12 y12 = V2 at *
  generalize xN a3' b3' x18 y18 = U3 at *
  generalize yN a3' b3' x18 y18 = V3 at *
  generalize a1 * nd.z6.re + b1 * nd.z6.im = x1 at *
  generalize b1 * nd.z6.re - a1 * nd.z6.im = y1 at *
  generalize a2 * nd.z12.re + b2 * nd.z12.im = x2 at *
  generalize b2 * nd.z12.re - a2 * nd.z12.im = y2 at *
  generalize a3 * nd.z18.re + b3 * nd.z18.im = x3 at *
  generalize b3 * nd.z18.re - a3 * nd.z18.im = y3 at *
  obtain ⟨t0, d0⟩ := l0N_eq X1 X2 X3 dX1 dX2 dX3
  obtain ⟨t1, d1⟩ := l1N_eq Y1 Y2 Y3 dY1 dY2 dY3
  obtain ⟨t2, d2⟩ := l2N_eq X1 X2 X3 dX1 dX2 dX3
  obtain ⟨t3, d3⟩ := l3N_eq Y1 Y2 Y3 dY1 dY2 dY3
  obtain ⟨t4, d4⟩ := l4N_eq X1 X2 X3 dX1 dX2 dX3
  generalize l0N U1 U2 U3 = t0' at *
  generalize l1N V1 V2 V3 = t1' at *
  generalize l2N U1 U2 U3 = t2' at *
  generalize l3N V1 V2 V3 = t3' at *
  generalize l4N U1 U2 U3 = t4' at *
  generalize x1 + x2 + x3 = q0 at *
  generalize 6 * y1 + 12 * y2 + 18 * y3 = q1 at *
  generalize -(36 * x1 + 144 * x2 + 324 * x3) = q2 at *
  generalize -(216 * y1 + 1728 * y2 + 5832 * y3) = q3 at *
  generalize 1296 * x1 + 20736 * x2 + 104976 * x3 = q4 at *
  have m00 := mN_eq t0 d0 S0'
  have m01 := mN_eq t0 d0 S1'
  have m02 := mN_eq t0 d0 S2'
  have m03 := mN_eq t0 d0 S3'
  have m04 := mN_eq t0 d0 S4'
  have m10 := mN_eq t1 d1 S0'
  have m11 := mN_eq t1 d1 S1'
  have m12 := mN_eq t1 d1 S2'
  have m13 := mN_eq t1 d1 S3'
  have m20 := mN_eq t2 d2 S0'
  have m21 := mN_eq t2 d2 S1'
  have m22 := mN_eq t2 d2 S2'
  have m30 := mN_eq t3 d3 S0'
  have m31 := mN_eq t3 d3 S1'
  have m40 := mN_eq t4 d4 S0'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine cN_eq hc P0' (m := mu q0 S.s0) ?_ ?_
    · change ((mN t0' S0 + 25711008708143844408758505763390361887001871800027218026954752 : ℕ) : ℤ) = _
      omega
    · omega
  · refine (cN_eq hc P1' (m := mu q1 S.s0 + mu q0 S.s1) ?_ ?_).trans (by ring)
    · change ((mN t1' S0 + mN t0' S1 + 24104070663884854133216543671049199284479668806244425191653376 : ℕ) : ℤ) = _
      omega
    · omega
  · refine (cN_eq hc P2' (m := mu q2 S.s0 + 2 * mu q1 S.s1 + mu q0 S.s2) ?_ ?_).trans (by ring)
    · change ((mN t2' S0 + 2 * mN t1' S1 + mN t0' S2 + 20890194575366873582132619486366874079435262818678839521050624 : ℕ) : ℤ) = _
      omega
    · omega
  · refine (cN_eq hc P3' (m := mu q3 S.s0 + 3 * mu q2 S.s1 + 3 * mu q1 S.s2 + mu q0 S.s3) ?_ ?_).trans (by ring)
    · change ((mN t3' S0 + 3 * mN t2' S1 + 3 * mN t1' S2 + mN t0' S3 + 14462442398330912479964771117002223669346450843547668179845120 : ℕ) : ℤ) = _
      omega
    · omega
  · refine (cN_eq hc P4' (m := mu q4 S.s0 + 4 * mu q3 S.s1 + 6 * mu q2 S.s2 + 4 * mu q1 S.s3 + mu q0 S.s4) ?_ ?_).trans (by ring)
    · change ((mN t4' S0 + 4 * mN t3' S1 + 6 * mN t2' S2 + 4 * mN t1' S3 + mN t0' S4 + 1606938044258990275629074378272922849168826893285325497434112 : ℕ) : ℤ) = _
      omega
    · omega

/- ### The modulus -/

/-- `|x|` from `x + 17·2^200`. -/
def absN (x : ℕ) : ℕ := Nat.add (Nat.sub x 27317946752402834684213355569799764242877450894307478200123392) (Nat.sub 27317946752402834684213355569799764242877450894307478200123392 x)

theorem absN_eq {x' : ℕ} {x : ℤ} (h : (x' : ℤ) = x + 27317946752402834684213355569799764242877450894307478200123392) : absN x' = Int.natAbs x := by
  have e : absN x' = (x' - 27317946752402834684213355569799764242877450894307478200123392) + (27317946752402834684213355569799764242877450894307478200123392 - x') := rfl
  apply Int.natCast_inj.1
  rw [e, Int.natCast_natAbs]
  rcases abs_cases x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> omega

def modN (δ : ℕ) (x y : ℕ) (K : ℕ → Bool) : Bool :=
  letN (Nat.add (Nat.div (absN x) 1152921504606846976) δ) fun a : ℕ => letN (Nat.add (Nat.div (absN y) 1152921504606846976) δ) fun b : ℕ =>
  letN (Nat.add (Nat.mul a a) (Nat.mul b b)) fun X : ℕ => lgF X fun L : ℕ => letN (Nat.pow 2 (Nat.add (Nat.div L 2) 1)) fun a : ℕ =>
  letN (Nat.succ (Nat.div (Nat.add a (Nat.div X a)) 2)) fun a : ℕ => letN (Nat.succ (Nat.div (Nat.add a (Nat.div X a)) 2)) fun a : ℕ =>
  letN (Nat.succ (Nat.div (Nat.add a (Nat.div X a)) 2)) fun a : ℕ => letN (Nat.succ (Nat.div (Nat.add a (Nat.div X a)) 2)) fun a : ℕ => K a

theorem modN_eq (δ : ℕ) {x' y' : ℕ} {x y : ℤ} (hx : (x' : ℤ) = x + 27317946752402834684213355569799764242877450894307478200123392) (hy : (y' : ℤ) = y + 27317946752402834684213355569799764242877450894307478200123392) (K : ℕ → Bool) :
    modN δ x' y' K = K (modB δ x y) := by
  simp only [modN, letN_eq, absN_eq hx, absN_eq hy, lgF_eq]
  rfl

/- ### The wave, the node -/

/-- A line of a table: the frequency, and the coefficients plus `2^16`. -/
structure FN where
  p : ℤ
  q : ℤ
  c1 : ℕ
  c2 : ℕ
  a1 : ℕ
  a1' : ℕ
  a2 : ℕ
  a2' : ℕ
  a3 : ℕ
  a3' : ℕ
  b1 : ℕ
  b1' : ℕ
  b2 : ℕ
  b2' : ℕ
  b3 : ℕ
  b3' : ℕ

/-- The coefficient behind the number. -/
def ub (n : ℕ) : ℤ := Int.subNatNat n 65536

def FN.toWave (r : FN) : IntWave :=
  ⟨r.p, r.q, (ub r.c1, ub r.c2), [(ub r.a1, ub r.a1'), (ub r.a2, ub r.a2'), (ub r.a3, ub r.a3')], [(ub r.b1, ub r.b1'), (ub r.b2, ub r.b2'), (ub r.b3, ub r.b3')]⟩

/-- No coefficient is over `2^17`. -/
def FN.OK (r : FN) : Prop := (r.c1 ≤ 131072 ∧ r.c2 ≤ 131072) ∧ (r.a1 ≤ 131072 ∧ r.a1' ≤ 131072 ∧ r.a2 ≤ 131072 ∧ r.a2' ≤ 131072 ∧ r.a3 ≤ 131072 ∧ r.a3' ≤ 131072) ∧
  r.b1 ≤ 131072 ∧ r.b1' ≤ 131072 ∧ r.b2 ≤ 131072 ∧ r.b2' ≤ 131072 ∧ r.b3 ≤ 131072 ∧ r.b3' ≤ 131072

instance (r : FN) : Decidable r.OK := by unfold FN.OK; infer_instance

theorem ub_ok {n : ℕ} (h : n ≤ 131072) : Bc n (ub n) := by
  have e : ub n = (n : ℤ) - 65536 := by rw [ub, Int.subNatNat_eq_coe]; rfl
  rw [e]
  refine ⟨by ring, abs_le.2 ⟨by omega, by omega⟩⟩

/-- The six numbers of the node that `partN` needs. -/
def waveN (x6 y6 x12 y12 x18 y18 : ℕ) (nd : Node) (r : FN) (K : B5 → Bool) : Bool :=
  pickF nd.U r.p fun u v : ℤ => pickF nd.V r.q fun x y : ℤ => cmF u v x y fun c s : ℤ =>
  letZ (zsub (zml 2 r.q) r.p) fun h : ℤ =>
  letZ (zadd (zmul r.p nd.A) (zmul h nd.B)) fun f : ℤ => letZ (zsub (zmul h nd.B') (zmul r.p nd.A')) fun a : ℤ =>
  sinF f a c s fun S1 S2 S3 S4 : ℤ => polF nd.z3.re nd.z3.im s S1 S2 S3 S4 fun P0 P1 P2 P3 P4 : ℤ =>
  letN (bz s) fun S0 : ℕ => letN (bz S1) fun S1 : ℕ => letN (bz S2) fun S2 : ℕ => letN (bz S3) fun S3 : ℕ => letN (bz S4) fun S4 : ℕ =>
  letN (bz P0) fun P0 : ℕ => letN (bz P1) fun P1 : ℕ => letN (bz P2) fun P2 : ℕ => letN (bz P3) fun P3 : ℕ => letN (bz P4) fun P4 : ℕ =>
  andF (andF (andF (ck S0) (andF (ck S1) (andF (ck S2) (andF (ck S3) (ck S4))))) (andF (ck P0) (andF (ck P1) (andF (ck P2) (andF (ck P3) (ck P4))))))
  (partN x6 y6 x12 y12 x18 y18 S0 S1 S2 S3 S4 P0 P1 P2 P3 P4 r.c1 r.a1 r.a2 r.a3 r.b1 r.b2 r.b3 fun u0 u1 u2 u3 u4 : ℕ =>
  partN x6 y6 x12 y12 x18 y18 S0 S1 S2 S3 S4 P0 P1 P2 P3 P4 r.c2 r.a1' r.a2' r.a3' r.b1' r.b2' r.b3' fun v0 v1 v2 v3 v4 : ℕ =>
  modN 4 u0 v0 fun n0 : ℕ => modN 4 u1 v1 fun n1 : ℕ => modN 512 u2 v2 fun n2 : ℕ => modN 2097152 u3 v3 fun n3 : ℕ =>
  modN 8589934592 u4 v4 fun n4 : ℕ => K ⟨n0, n1, n2, n3, n4⟩)

/-- The sizes of the six numbers of a node. -/
structure ZN (x6 y6 x12 y12 x18 y18 : ℕ) (nd : Node) : Prop where
  z1 : Bz x6 nd.z6.re
  z2 : Bz y6 nd.z6.im
  z3 : Bz x12 nd.z12.re
  z4 : Bz y12 nd.z12.im
  z5 : Bz x18 nd.z18.re
  z6 : Bz y18 nd.z18.im

theorem waveN_ok {x6 y6 x12 y12 x18 y18 : ℕ} {nd : Node} (hz : ZN x6 y6 x12 y12 x18 y18 nd) {r : FN} (hr : r.OK) {K : B5 → Bool}
    (h : waveN x6 y6 x12 y12 x18 y18 nd r K = true) : K (waveJ nd r.toWave) = true := by
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := hz
  obtain ⟨⟨o1, o2⟩, ⟨o3, o4, o5, o6, o7, o8⟩, o9, o10, o11, o12, o13, o14⟩ := hr
  have h2 : zml 2 r.q = 2 * r.q := zml_eq _ _
  rw [waveN, pickF_eq, pickF_eq, cmF_eq] at h
  simp only [letZ_eq, zsub_eq, zadd_eq, zmul_eq, h2] at h
  rw [sinF_eq] at h
  have h3 := (polF_eq nd.z3.re nd.z3.im (sinJ (r.p * nd.A + (2 * r.q - r.p) * nd.B) ((2 * r.q - r.p) * nd.B' - r.p * nd.A')
    (CI.mul (pick nd.U r.p) (pick nd.V r.q)).re (CI.mul (pick nd.U r.p) (pick nd.V r.q)).im) _).symm.trans h
  clear h
  have hw : waveJ nd r.toWave = (fun S : SJ => (fun P : SJ => (fun u v : SJ =>
      (⟨modB 4 u.s0 v.s0, modB 4 u.s1 v.s1, modB 512 u.s2 v.s2, modB 2097152 u.s3 v.s3, modB 8589934592 u.s4 v.s4⟩ : B5))
      (partJ nd S P (ub r.c1) (ub r.a1) (ub r.a2) (ub r.a3) (ub r.b1) (ub r.b2) (ub r.b3))
      (partJ nd S P (ub r.c2) (ub r.a1') (ub r.a2') (ub r.a3') (ub r.b1') (ub r.b2') (ub r.b3'))) (polJ nd.z3.re nd.z3.im S))
      (sinJ (r.p * nd.A + (2 * r.q - r.p) * nd.B) ((2 * r.q - r.p) * nd.B' - r.p * nd.A')
        (CI.mul (pick nd.U r.p) (pick nd.V r.q)).re (CI.mul (pick nd.U r.p) (pick nd.V r.q)).im) := rfl
  rw [hw]
  clear hw
  beta_reduce
  have hs : (CI.mul (pick nd.U r.p) (pick nd.V r.q)).im = (sinJ (r.p * nd.A + (2 * r.q - r.p) * nd.B) ((2 * r.q - r.p) * nd.B' - r.p * nd.A')
    (CI.mul (pick nd.U r.p) (pick nd.V r.q)).re (CI.mul (pick nd.U r.p) (pick nd.V r.q)).im).s0 := rfl
  simp only [letN_eq] at h3
  generalize sinJ (r.p * nd.A + (2 * r.q - r.p) * nd.B) ((2 * r.q - r.p) * nd.B' - r.p * nd.A')
    (CI.mul (pick nd.U r.p) (pick nd.V r.q)).re (CI.mul (pick nd.U r.p) (pick nd.V r.q)).im = S at *
  rw [hs] at h3
  generalize polJ nd.z3.re nd.z3.im S = P at *
  simp only [andF_eq, Bool.and_eq_true] at h3
  obtain ⟨⟨⟨c0, c1, c2, c3, c4⟩, e0, e1, e2, e3, e4⟩, h4⟩ := h3
  have hS : BS (bz S.s0, bz S.s1, bz S.s2, bz S.s3, bz S.s4) S := ⟨bz_ok c0, bz_ok c1, bz_ok c2, bz_ok c3, bz_ok c4⟩
  have hP : BS (bz P.s0, bz P.s1, bz P.s2, bz P.s3, bz P.s4) P := ⟨bz_ok e0, bz_ok e1, bz_ok e2, bz_ok e3, bz_ok e4⟩
  obtain ⟨u0, u1, u2, u3, u4, eu, f0, f1, f2, f3, f4⟩ :=
    partN_eq nd z1 z2 z3 z4 z5 z6 hS hP (ub_ok o1) (ub_ok o3) (ub_ok o5) (ub_ok o7) (ub_ok o9) (ub_ok o11) (ub_ok o13) _
  have h5 := eu.symm.trans h4
  obtain ⟨v0, v1, v2, v3, v4, ev, g0, g1, g2, g3, g4⟩ :=
    partN_eq nd z1 z2 z3 z4 z5 z6 hS hP (ub_ok o2) (ub_ok o4) (ub_ok o6) (ub_ok o8) (ub_ok o10) (ub_ok o12) (ub_ok o14) _
  have h6 := ev.symm.trans h5
  have h7 := (modN_eq 4 f0 g0 _).symm.trans h6
  have h8 := (modN_eq 4 f1 g1 _).symm.trans h7
  have h9 := (modN_eq 512 f2 g2 _).symm.trans h8
  have h10 := (modN_eq 2097152 f3 g3 _).symm.trans h9
  exact (modN_eq 8589934592 f4 g4 _).symm.trans h10

def esN (x6 y6 x12 y12 x18 y18 : ℕ) (nd : Node) (T : List FN) : (List B5 → Bool) → Bool :=
  @List.rec FN (fun _ => (List B5 → Bool) → Bool) (fun K => K List.nil)
    (fun r _ ih K => ih fun l : List B5 => waveN x6 y6 x12 y12 x18 y18 nd r fun b : B5 => K (List.cons b l)) T

theorem esN_ok {x6 y6 x12 y12 x18 y18 : ℕ} {nd : Node} (hz : ZN x6 y6 x12 y12 x18 y18 nd) (T : List FN) (hT : ∀ r ∈ T, r.OK) :
    ∀ K : List B5 → Bool, esN x6 y6 x12 y12 x18 y18 nd T K = true → K (T.map fun r : FN => waveJ nd r.toWave) = true := by
  induction T with
  | nil => exact fun K h => h
  | cons r T ih =>
    intro K h
    exact waveN_ok hz (hT r (by simp)) (ih (fun r' h' => hT r' (by simp [h'])) (fun l : List B5 => waveN x6 y6 x12 y12 x18 y18 nd r fun b : B5 => K (b :: l)) h)

/-- **The check of one direction.** -/
def nodeN (T : List FN) (keys : List Key) (n : ℤ × ℕ) : Bool :=
  mkF n.1 fun nd : Node => letN (bz nd.z6.re) fun x6 : ℕ => letN (bz nd.z6.im) fun y6 : ℕ => letN (bz nd.z12.re) fun x12 : ℕ =>
    letN (bz nd.z12.im) fun y12 : ℕ => letN (bz nd.z18.re) fun x18 : ℕ => letN (bz nd.z18.im) fun y18 : ℕ =>
      andF (andF (Nat.ble 3022314549036572936766 (zabs nd.z3.im)) (andF (ck x6) (andF (ck y6) (andF (ck x12) (andF (ck y12) (andF (ck x18) (ck y18)))))))
        (letN (Nat.mul n.2 n.2) fun e : ℕ => esN x6 y6 x12 y12 x18 y18 nd T fun es : List B5 => keysF keys e es)

theorem nodeN_ok {T : List FN} (hT : ∀ r ∈ T, r.OK) {keys : List Key} {n : ℤ × ℕ} (h : nodeN T keys n = true) : nodeOK (T.map FN.toWave) keys n = true := by
  rw [nodeN, mkF_eq] at h
  simp only [letN_eq, andF_eq, Bool.and_eq_true] at h
  obtain ⟨⟨h1, c1, c2, c3, c4, c5, c6⟩, h2⟩ := h
  have h3 := esN_ok ⟨bz_ok c1, bz_ok c2, bz_ok c3, bz_ok c4, bz_ok c5, bz_ok c6⟩ T hT _ h2
  rw [zabs_eq] at h1
  have h4 := (keysF_eq keys _ _).symm.trans h3
  rw [nodeOK]
  simp only [List.map_map]
  exact Bool.and_eq_true_iff.2 ⟨h1, h4⟩

/-- The check of a list of directions. -/
def allN (T : List FN) (keys : List Key) (l : List (ℤ × ℕ)) : Bool :=
  @List.rec (ℤ × ℕ) (fun _ => Bool) true (fun n _ ih => andF (nodeN T keys n) ih) l

theorem allN_ok {T : List FN} (hT : ∀ r ∈ T, r.OK) {keys : List Key} {l : List (ℤ × ℕ)} (h : allN T keys l = true) :
    ∀ n ∈ l, nodeOK (T.map FN.toWave) keys n = true := by
  induction l with
  | nil => exact fun n hn => absurd hn (List.not_mem_nil)
  | cons a l ih =>
    have h1 : allN T keys (a :: l) = andF (nodeN T keys a) (allN T keys l) := rfl
    rw [h1, andF_eq, Bool.and_eq_true] at h
    intro n hn
    rcases List.mem_cons.1 hn with rfl | hn
    · exact nodeN_ok hT h.1
    · exact ih h.2 n hn

end

end E99Hoop.Slim.S04.FB_
