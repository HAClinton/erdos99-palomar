module

public import E99Hoop.Slim.S02.LevS
public import E99Hoop.Slim.S02.PPole
public import E99Hoop.Slim.S03.PackW
public import E99Hoop.Cert.RealsArc

@[expose] public section

/-!
# The level function: its small numbers

`kap_of`: the constants of the sides; `trigN_of`: the cosines and sines of the positions; `sd_of`, `off_of`: the sides and the offsets.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.Slim.S02.Lev

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 E99Hoop.Sound

noncomputable section

namespace Num

/- ### Angles -/

theorem ang_a (a : ℕ) : ang (1048576 + a) = π / 6 + ang a := by unfold ang; push_cast; ring

theorem ang_in {x : ℕ} (hx : x ≤ 6291456) : 0 ≤ ang x ∧ ang x ≤ π := by
  have h : (x : ℝ) ≤ 6291456 := by exact_mod_cast hx
  have h2 : (x : ℝ) / 2 ^ 20 ≤ 6 := by rw [div_le_iff₀ (by positivity)]; linarith
  unfold ang
  exact ⟨by positivity, by nlinarith [Real.pi_pos]⟩

theorem sa_err {a : ℕ} (ha : a ≤ 1048576) : |((csU (1048576 + a)).s : ℝ) * uu - Real.sin (π / 6 + ang a)| ≤ 512 * uu := by
  rw [← ang_a]
  exact (parts_of_norm (csU_err (by omega))).2

theorem sin_lo {a : ℕ} (ha : a ≤ 1048576) : 1 / 2 ≤ Real.sin (π / 6 + ang a) := by
  have h : (a : ℝ) ≤ 1048576 := by exact_mod_cast ha
  have h2 : (a : ℝ) / 2 ^ 20 ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h0 : 0 ≤ (a : ℝ) / 2 ^ 20 := by positivity
  have hp := Real.pi_pos
  rw [← Real.sin_pi_div_six]
  unfold ang
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by nlinarith) (by nlinarith)

/- ### (1) The constants of the sides -/

theorem quo {S s σ y δ : ℝ} (hS : 1 / 2 ≤ S) (hS1 : S ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hs : |s - S| ≤ δ) (hσ : |σ - y| ≤ δ) (hδ : δ ≤ 1 / 100) :
    |σ / s ^ 2 - y / S ^ 2| ≤ 100 * δ := by
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans hs
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have q1 : 1 / 5 ≤ s ^ 2 := by nlinarith
  have q2 : 1 / 4 ≤ S ^ 2 := by nlinarith
  have q3 : S ^ 2 ≤ 1 := by nlinarith
  have q4 : 1 / 5 * (1 / 4) ≤ s ^ 2 * S ^ 2 := mul_le_mul q1 q2 (by norm_num) (by positivity)
  have q5 : 0 < s ^ 2 * S ^ 2 := by linarith
  rw [div_sub_div _ _ (by linarith : (0 : ℝ) < s ^ 2).ne' (by linarith : (0 : ℝ) < S ^ 2).ne', abs_div, abs_of_pos q5, div_le_iff₀ q5,
    show σ * S ^ 2 - s ^ 2 * y = (σ - y) * S ^ 2 + y * ((S - s) * (S + s)) by ring]
  have a1 : |(σ - y) * S ^ 2| ≤ δ * 1 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg S)]
    exact mul_le_mul hσ q3 (sq_nonneg S) δ0
  have a2 : |y * ((S - s) * (S + s))| ≤ 1 * (δ * 3) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hy, abs_sub_comm S s, abs_of_nonneg (by linarith : 0 ≤ S + s)]
    exact mul_le_mul hy1 (mul_le_mul hs (by linarith) (by linarith) δ0) (mul_nonneg (abs_nonneg _) (by linarith)) (by norm_num)
  have a3 := mul_le_mul_of_nonneg_left q4 (by linarith : 0 ≤ 100 * δ)
  refine (abs_add_le _ _).trans ?_
  linarith

theorem kf {S : ℝ} {sa x : ℕ} (hS : 1 / 2 ≤ S) (hS1 : S ≤ 1) (hs : |(sa : ℝ) * uu - S| ≤ 512 * uu) (hx : x ≤ 6291456) :
    |((sinU x * 2 ^ 217 / (sa * sa) : ℕ) : ℝ) - 2 ^ 57 * (Real.sin (ang x) / S ^ 2)| ≤ 3 / 2 := by
  have hu := uu_pos
  have hu2 := uu_small
  obtain ⟨g0, g1⟩ := ang_in hx
  have h1 := quo hS hS1 (Real.sin_nonneg_of_nonneg_of_le_pi g0 g1) (Real.sin_le_one _) hs (sinU_err hx) (by linarith)
  have h2 : (2 : ℝ) ^ 57 * (100 * (512 * uu)) ≤ 1 / 2 := by unfold uu; norm_num
  have h3 := (mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ 57)).trans h2
  have t0 : 0 < (sa : ℝ) * uu := by linarith [(abs_le.1 hs).1]
  have sa0 : (0 : ℝ) < sa := (mul_pos_iff_of_pos_right hu).1 t0
  have sa1 : 0 < sa := by exact_mod_cast sa0
  have e : ((sinU x * 2 ^ 217 : ℕ) : ℝ) / ((sa * sa : ℕ) : ℝ) = 2 ^ 57 * ((sinU x : ℝ) * uu / ((sa : ℝ) * uu) ^ 2) := by
    push_cast
    rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
    linear_combination ((sinU x : ℝ) * sa ^ 2 * uu * 2 ^ 57) * uu_mul
  have f1 : ((sinU x * 2 ^ 217 / (sa * sa) : ℕ) : ℝ) ≤ ((sinU x * 2 ^ 217 : ℕ) : ℝ) / ((sa * sa : ℕ) : ℝ) := Nat.cast_div_le
  have f2 : ((sinU x * 2 ^ 217 : ℕ) : ℝ) / ((sa * sa : ℕ) : ℝ) ≤ ((sinU x * 2 ^ 217 / (sa * sa) : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ (by push_cast; positivity)]
    exact_mod_cast (Nat.lt_mul_of_div_lt (Nat.lt_succ_self (sinU x * 2 ^ 217 / (sa * sa))) (Nat.mul_pos sa1 sa1)).le
  rw [e] at f1 f2
  rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 57), ← abs_mul, mul_sub] at h3
  obtain ⟨b1, b2⟩ := abs_le.1 h3
  rw [abs_le]
  constructor <;> linarith

/-- `kapU` with the constant `K` for `2^60 (1 + √3/12)`. -/
def kapK (K sa A : Nat) : Nat :=
  (fun f : Nat → Nat => @Bool.rec (fun _ => Nat) (Nat.add K (f (Nat.sub (Nat.mul 2 A) 6291456))) (Nat.sub K (f (Nat.mul 2 A))) (Nat.ble (Nat.mul 2 A) 6291456))
    (fun x : Nat => Nat.div (Nat.mul (sinU x) (Nat.pow 2 217)) (Nat.mul sa sa))

/-- The right constant. -/
theorem K_ok : |((1319331389866664842 : ℕ) : ℝ) - 2 ^ 60 * (1 + √3 / 12)| ≤ 1 := by
  have h1 : (1.7320508075688772935 : ℝ) ≤ √3 := by apply Real.le_sqrt_of_sq_le; norm_num
  have h2 : √3 ≤ (1.7320508075688772936 : ℝ) := by rw [Real.sqrt_le_left (by positivity)]; norm_num
  rw [abs_le]
  constructor <;> · push_cast; linarith

theorem kap_core {K sa A : ℕ} {S : ℝ} (hK : |(K : ℝ) - 2 ^ 60 * (1 + √3 / 12)| ≤ 1) (hS : 1 / 2 ≤ S) (hS1 : S ≤ 1) (hs : |(sa : ℝ) * uu - S| ≤ 512 * uu) (hA : A ≤ 6291456) :
    |(kapK K sa A : ℝ) - (2 ^ 60 * (1 + √3 / 12) - 2 ^ 57 * (Real.sin (2 * ang A) / S ^ 2))| ≤ 3 := by
  obtain ⟨k1, k2⟩ := abs_le.1 hK
  rcases le_or_gt (2 * A) 6291456 with h | h
  · have b : Nat.ble (Nat.mul 2 A) 6291456 = true := Nat.ble_eq_true_of_le h
    have k : kapK K sa A = K - sinU (2 * A) * 2 ^ 217 / (sa * sa) := by unfold kapK; rw [b]; rfl
    have f := kf hS hS1 hs h
    rw [show ang (2 * A) = 2 * ang A by unfold ang; push_cast; ring] at f
    obtain ⟨f1, f2⟩ := abs_le.1 f
    have m : Real.sin (2 * ang A) / S ^ 2 ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.sin_le_one (2 * ang A)]
    have le : sinU (2 * A) * 2 ^ 217 / (sa * sa) ≤ K := by
      have : ((sinU (2 * A) * 2 ^ 217 / (sa * sa) : ℕ) : ℝ) ≤ K := by linarith [Real.sqrt_nonneg 3]
      exact_mod_cast this
    rw [k, Nat.cast_sub le, abs_le]
    constructor <;> linarith
  · have b : Nat.ble (Nat.mul 2 A) 6291456 = false := by
      rw [Bool.eq_false_iff]
      exact fun h' => absurd (Nat.le_of_ble_eq_true h') (not_le.2 h)
    have k : kapK K sa A = K + sinU (2 * A - 6291456) * 2 ^ 217 / (sa * sa) := by unfold kapK; rw [b]; rfl
    have f := kf hS hS1 hs (by omega : 2 * A - 6291456 ≤ 6291456)
    rw [show ang (2 * A - 6291456) = 2 * ang A - π by unfold ang; rw [Nat.cast_sub h.le]; push_cast; ring, Real.sin_sub_pi, neg_div, mul_neg] at f
    obtain ⟨f1, f2⟩ := abs_le.1 f
    rw [k, Nat.cast_add, abs_le]
    constructor <;> linarith

theorem kap_of {K : ℕ} (hK : |(K : ℝ) - 2 ^ 60 * (1 + √3 / 12)| ≤ 1) {a A : ℕ} (ha : a ≤ 1048576) (hA : A ≤ 6291456) :
    |(kapK K (csU (1048576 + a)).s A : ℝ) - 2 ^ 60 * (1 - shr (circR (π / 6 + ang a)) A)| ≤ 3 := by
  have e : 2 ^ 60 * (1 - shr (circR (π / 6 + ang a)) A) = 2 ^ 60 * (1 + √3 / 12) - 2 ^ 57 * (Real.sin (2 * ang A) / Real.sin (π / 6 + ang a) ^ 2) := by
    unfold shr circR; ring
  rw [e]
  exact kap_core hK (sin_lo ha) (Real.sin_le_one _) (sa_err ha) hA

/- ### (2) The cosines and sines of the positions -/

theorem rd_err (tt v : ℕ) : |(rdT tt v : ℝ) - tt * (v * uu)| ≤ 1 / 2 := by
  have h := p_div (tt * v) (D := 2 ^ 159) (by positivity)
  have e : rdT tt v = (tt * v + 2 ^ 159) >>> 160 := rfl
  rw [e, Nat.shiftRight_eq_div_pow, show (2 : ℕ) ^ 160 = 2 * 2 ^ 159 by norm_num]
  refine (le_of_eq ?_).trans h
  congr 2
  unfold uu
  push_cast
  ring

/-- The signs in the quadrant `q`. -/
def qd (c s q : ℕ) : SI × SI :=
  @Nat.rec (fun _ => Prod SI SI) (Prod.mk (SI.mk false c) (SI.mk false s))
    (fun q _ => @Nat.rec (fun _ => Prod SI SI) (Prod.mk (SI.mk true s) (SI.mk false c))
      (fun q _ => @Nat.rec (fun _ => Prod SI SI) (Prod.mk (SI.mk true c) (SI.mk true s)) (fun _ _ => Prod.mk (SI.mk false s) (SI.mk true c)) q) q) q

theorem csL_qd (tt N m : ℕ) :
    csL tt N m = qd (rdT tt (csU (m % (N / 4) * (12582912 / N))).c) (rdT tt (csU (m % (N / 4) * (12582912 / N))).s) (m / (N / 4)) := rfl

theorem neg_near {x y t e : ℝ} (h : |x - t * y| ≤ e) : |-x - t * -y| ≤ e := by
  rwa [show -x - t * -y = -(x - t * y) by ring, abs_neg]

theorem quad {c s q tt : ℕ} (hq : q < 4) {θ eT : ℝ} (c1 : |(c : ℝ) - tt * Real.cos θ| ≤ eT) (s1 : |(s : ℝ) - tt * Real.sin θ| ≤ eT) :
    |((qd c s q).1.z : ℝ) - tt * Real.cos (θ + q * (π / 2))| ≤ eT ∧ |((qd c s q).2.z : ℝ) - tt * Real.sin (θ + q * (π / 2))| ≤ eT := by
  interval_cases q
  · rw [show (qd c s 0).1.z = (c : ℤ) from rfl, show (qd c s 0).2.z = (s : ℤ) from rfl, show θ + ((0 : ℕ) : ℝ) * (π / 2) = θ by simp]
    simp only [Int.cast_natCast]
    exact ⟨c1, s1⟩
  · rw [show (qd c s 1).1.z = -(s : ℤ) from rfl, show (qd c s 1).2.z = (c : ℤ) from rfl, show θ + ((1 : ℕ) : ℝ) * (π / 2) = θ + π / 2 by simp,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    simp only [Int.cast_neg, Int.cast_natCast]
    exact ⟨neg_near s1, c1⟩
  · rw [show (qd c s 2).1.z = -(c : ℤ) from rfl, show (qd c s 2).2.z = -(s : ℤ) from rfl, show θ + ((2 : ℕ) : ℝ) * (π / 2) = θ + π by push_cast; ring,
      Real.cos_add_pi, Real.sin_add_pi]
    simp only [Int.cast_neg, Int.cast_natCast]
    exact ⟨neg_near c1, neg_near s1⟩
  · rw [show (qd c s 3).1.z = (s : ℤ) from rfl, show (qd c s 3).2.z = -(c : ℤ) from rfl, show θ + ((3 : ℕ) : ℝ) * (π / 2) = θ + π / 2 + π by push_cast; ring,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_neg]
    simp only [Int.cast_neg, Int.cast_natCast]
    exact ⟨s1, neg_near c1⟩

theorem trig_core {tt N : ℕ} (h4 : 4 ∣ N) (hN : N ∣ 12582912) (h0 : 0 < N) {E eT : ℝ}
    (H : ∀ r < N / 4, |(rdT tt (csU (r * (12582912 / N))).c : ℝ) - tt * ((csU (r * (12582912 / N))).c * uu)| ≤ E ∧
      |(rdT tt (csU (r * (12582912 / N))).s : ℝ) - tt * ((csU (r * (12582912 / N))).s * uu)| ≤ E)
    (he : E + tt * (512 * uu) ≤ eT) : TrigN tt N (ctN tt N) (snN tt N) eT := by
  intro k
  have z1 : ctN tt N k = (csL tt N (k % N)).1.z := rfl
  have z2 : snN tt N k = (csL tt N (k % N)).2.z := rfl
  rw [z1, z2, csL_qd]
  obtain ⟨M, rfl⟩ := h4
  obtain ⟨d, hd⟩ := hN
  have M0 : 0 < M := by omega
  have e1 : 4 * M / 4 = M := by omega
  have e2 : 12582912 / (4 * M) = d := by rw [hd, Nat.mul_div_cancel_left _ h0]
  rw [e1, e2] at H ⊢
  have hr : k % (4 * M) % M < M := Nat.mod_lt _ M0
  have hq : k % (4 * M) / M < 4 := Nat.div_lt_of_lt_mul ((Nat.mod_lt k h0).trans_eq (mul_comm 4 M))
  have hk : k = 4 * M * (k / (4 * M)) + (M * (k % (4 * M) / M) + k % (4 * M) % M) := by rw [Nat.div_add_mod, Nat.div_add_mod]
  have hx : k % (4 * M) % M * d ≤ 3145728 := by
    have h1 : k % (4 * M) % M * d ≤ M * d := Nat.mul_le_mul_right d hr.le
    have h2 : 4 * (M * d) = 12582912 := by rw [← mul_assoc]; exact hd.symm
    omega
  generalize k % (4 * M) % M = r at *
  generalize k % (4 * M) / M = q at *
  generalize k / (4 * M) = u at *
  have hA : 2 * π * k / ((4 * M : ℕ) : ℝ) = ang (r * d) + q * (π / 2) + u * (2 * π) := by
    have M1 : (0 : ℝ) < ((4 * M : ℕ) : ℝ) := by exact_mod_cast h0
    have k' : (k : ℝ) = 4 * M * u + (M * q + r) := by exact_mod_cast hk
    have d' : (12582912 : ℝ) = 4 * M * d := by exact_mod_cast hd
    rw [div_eq_iff M1.ne']
    unfold ang
    push_cast
    linear_combination (2 * π) * k' + (π / 6 * r / 2 ^ 20) * d'
  rw [hA, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  obtain ⟨p1, p2⟩ := parts_of_norm (csU_err hx)
  obtain ⟨h1, h2⟩ := H r hr
  have tt0 : (0 : ℝ) ≤ tt := Nat.cast_nonneg tt
  have near : ∀ {R v y : ℝ}, |R - tt * v| ≤ E → |v - y| ≤ 512 * uu → |R - tt * y| ≤ eT := fun {R v y} a b => by
    rw [show R - tt * y = (R - tt * v) + tt * (v - y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg tt0]
    linarith [mul_le_mul_of_nonneg_left b tt0]
  exact quad hq (near h1 p1) (near h2 p2)

/-- `|rdT tt v·2^160 - tt·v| ≤ e` -/
def rdOK (tt e v : Nat) : Bool :=
  andB (Nat.ble (Nat.mul (rdT tt v) (Nat.pow 2 160)) (Nat.add (Nat.mul tt v) e)) (Nat.ble (Nat.mul tt v) (Nat.add (Nat.mul (rdT tt v) (Nat.pow 2 160)) e))

/-- All cosines and sines of the first quadrant are rounded with an error of at most `e/2^160`. -/
def trigOK (tt N e : Nat) : Bool :=
  allL (fun k : Nat => (fun w : Cs => andB (rdOK tt e w.c) (rdOK tt e w.s)) (csU (Nat.mul k (Nat.div 12582912 N)))) (iota 0 (Nat.div N 4))

theorem rdOK_sound {tt e v : ℕ} (h : rdOK tt e v = true) : |(rdT tt v : ℝ) - tt * (v * uu)| ≤ e * uu := by
  unfold rdOK at h
  rw [andB_iff, ble_iff, ble_iff] at h
  have a : (rdT tt v : ℝ) * 2 ^ 160 ≤ tt * v + e := by exact_mod_cast h.1
  have b : (tt : ℝ) * v ≤ rdT tt v * 2 ^ 160 + e := by exact_mod_cast h.2
  have k : (rdT tt v : ℝ) * 2 ^ 160 * uu = rdT tt v := by rw [mul_assoc, mul_comm _ uu, uu_mul, mul_one]
  have a' := mul_le_mul_of_nonneg_right a uu_pos.le
  have b' := mul_le_mul_of_nonneg_right b uu_pos.le
  rw [add_mul, k] at a' b'
  rw [abs_le]
  constructor <;> linarith

end Num

open E99Hoop.Slim.S02.Lev.Num

/-- **The cosines and sines of the positions**, from a check of the first quadrant. -/
theorem trigN_of {tt N e : ℕ} (h4 : 4 ∣ N) (hN : N ∣ 12582912) (h0 : 0 < N) (h : trigOK tt N e = true) {eT : ℝ} (he : ((e : ℝ) + tt * 512) / 2 ^ 160 ≤ eT) :
    TrigN tt N (ctN tt N) (snN tt N) eT := by
  refine trig_core h4 hN h0 (E := e * uu) (fun r hr => ?_) (le_trans (le_of_eq (by unfold uu; ring)) he)
  have h1 := allL_mem _ _ h r (by rw [iota_eq]; exact List.mem_range'_1.2 ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact hr⟩)
  obtain ⟨h2, h3⟩ := andB_iff.1 h1
  exact ⟨rdOK_sound h2, rdOK_sound h3⟩

/-- The same without any check: half a unit. -/
theorem trigN_half {tt N : ℕ} (h4 : 4 ∣ N) (hN : N ∣ 12582912) (h0 : 0 < N) {eT : ℝ} (he : 1 / 2 + (tt : ℝ) * 512 / 2 ^ 160 ≤ eT) :
    TrigN tt N (ctN tt N) (snN tt N) eT :=
  trig_core h4 hN h0 (E := 1 / 2) (fun _ _ => ⟨rd_err _ _, rd_err _ _⟩) (le_trans (le_of_eq (by unfold uu; ring)) he)

theorem trigN_le {tt N : ℕ} {ct sn : ℕ → ℤ} {eT : ℝ} (h : TrigN tt N ct sn eT) (h1 : eT < 1) (k : ℕ) : |ct k| ≤ tt ∧ |sn k| ≤ tt := by
  have key : ∀ {z : ℤ} {y : ℝ}, |(z : ℝ) - tt * y| ≤ eT → |y| ≤ 1 → |z| ≤ tt := fun {z y} a b => by
    have h2 := abs_add_le ((z : ℝ) - tt * y) (tt * y)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg (Nat.cast_nonneg tt : (0 : ℝ) ≤ tt)] at h2
    have h3 := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg tt : (0 : ℝ) ≤ tt)
    have h4 : |(z : ℝ)| < tt + 1 := by linarith
    exact Int.lt_add_one_iff.1 (by exact_mod_cast h4)
  exact ⟨key (h k).1 (Real.abs_cos_le_one _), key (h k).2 (Real.abs_sin_le_one _)⟩

/- ### (3) and (4): the sides and the offsets -/

theorem sd_of {P : Par} {a : ℕ} (ha : a ≤ 1048576) (hJ : 20 + P.ff ≤ 62) {offs : List Off} {s : Sd}
    (h : sdOK (tabAt (20 + P.ff)) (20 + P.ff) P.st (csU (1048576 + a)).s offs s = true) :
    SdFits P offs.length s ∧ (offs.getD s.e1 ⟨0, 0, 0⟩).f = s.p1 % P.st ∧ (offs.getD s.e2 ⟨0, 0, 0⟩).f = s.p2 % P.st ∧ (s.p1 + 2 * s.A) % 12582912 = s.p2 ∧
      |fine P s.B - Real.arccos (circR (π / 6 + ang a) * Real.sin (ang s.A))| ≤ fine P 1 := by
  unfold sdOK at h
  simp only [andB_iff, ble_iff] at h
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, d⟩ := h
  rw [S03.PackW.lenL_eq] at b1 b2
  have c1' := Nat.eq_of_beq_eq_true c1
  have c2' := Nat.eq_of_beq_eq_true c2
  rw [nthL_eq, List.getD_eq_getElem _ _ b1] at c1'
  rw [nthL_eq, List.getD_eq_getElem _ _ b2] at c2'
  obtain ⟨g0, g1⟩ := ang_in a3
  obtain ⟨r1, r2⟩ := arcOK_sound hJ (sin_lo ha) (sa_err ha) (Real.sin_nonneg_of_nonneg_of_le_pi g0 g1) (sinU_err a3) d
  refine ⟨⟨a1, a2, a3, (Nat.le_succ _).trans r1, b1, b2⟩, ?_, ?_, Nat.eq_of_beq_eq_true a4, r2⟩
  · rw [List.getD_eq_getElem _ _ b1]; exact c1'.symm
  · rw [List.getD_eq_getElem _ _ b2]; exact c2'.symm

theorem off_of {P : Par} {a : ℕ} (ha : a ≤ 1048576) {offs : List Off} (h : allL (offOK (Nat.pow 2 (Nat.add P.su 1)) P.st (csU (1048576 + a)).s) offs = true) (d : Off) :
    ∀ e < offs.length, OffOK P (circR (π / 6 + ang a)) (offs.getD e d) ∧ (offs.getD e d).f ≤ P.st := fun e he => by
  rw [List.getD_eq_getElem _ _ he]
  exact offOK_sound (sin_lo ha) (sa_err ha) (allL_mem _ _ h _ (List.getElem_mem he))

/-- **The constants of the sides.** -/
theorem kapStmt : KapStmt := fun _ _ ha hA => kap_of K_ok ha hA

end

end E99Hoop.Slim.S02.Lev
