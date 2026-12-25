module

public import E99Hoop.Slim.S04.PanNumDef
public import E99Hoop.Cert.TreeLoss
public import E99Hoop.Cert.Reals

@[expose] public section

/-!
# The numbers of a panel are right

`panErrB_ok`: the kernel's test `panErrB` (`PanNumDef.lean`) gives `Pan.Err`. The parts: `sideN_up` (`sideQ` from above), `pieceN_up` (`sideD4` on a piece), `rh_mono` (`ρ` falls),
`ptN_ok` (the numbers at an end of a piece), `goN_ok` (all pieces), `sideB_ok` (`SideLe` of a range), `err_ok` (the sum of the errors).
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound

set_option autoImplicit false

namespace E99Hoop.Slim.S04

noncomputable section

namespace Num_

/- ### Bounds from below -/

theorem pow_dd : (((2 : ℕ) ^ 100 : ℕ) : ℝ) = dd := by
  rw [Nat.cast_pow]
  rfl

theorem up_eq {x : ℕ} {a b : ℝ} (h : Up x a) (e : b = a) : Up x b := by rw [e]; exact h
theorem lw_eq {x : ℕ} {a b : ℝ} (h : Lw x a) (e : b = a) : Lw x b := by rw [e]; exact h
theorem up_of_le {x y : ℕ} {a : ℝ} (h : Up x a) (hxy : x ≤ y) : Up y a := ⟨h.1, h.2.trans (by exact_mod_cast hxy)⟩
theorem lw_of_le {x y : ℕ} {a b : ℝ} (h : Lw y a) (hxy : x ≤ y) (hab : a ≤ b) : Lw x b := by
  have h1 : (x : ℝ) ≤ y := by exact_mod_cast hxy
  exact h1.trans (le_trans h (mul_le_mul_of_nonneg_right hab dd_pos.le))

theorem lw_DD : Lw DD 1 := by
  unfold Lw
  rw [DD_cast, one_mul]

theorem lw_add {x y : ℕ} {a b : ℝ} (hx : Lw x a) (hy : Lw y b) : Lw (Nat.add x y) (a + b) := by
  have h : ((Nat.add x y : ℕ) : ℝ) = x + y := Nat.cast_add x y
  unfold Lw at *
  rw [h, add_mul]
  exact add_le_add hx hy

theorem lw_nat {x : ℕ} {a : ℝ} (k : ℕ) (hx : Lw x a) : Lw (Nat.mul k x) (k * a) := by
  have h : ((Nat.mul k x : ℕ) : ℝ) = k * x := Nat.cast_mul k x
  unfold Lw at *
  rw [h, mul_assoc]
  exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg k)

theorem lw_mul {x y : ℕ} {a b : ℝ} (hx : Lw x a) (hy : Lw y b) : Lw (mulL x y) (a * b) := by
  have e : mulL x y = (x * y) / 2 ^ 100 := Nat.shiftRight_eq_div_pow (x * y) 100
  have h := @Nat.cast_div_le ℝ _ _ _ (x * y) (2 ^ 100)
  rw [Nat.cast_mul, pow_dd] at h
  unfold Lw at *
  rw [e]
  refine h.trans ?_
  rw [div_le_iff₀ dd_pos]
  calc (x : ℝ) * y ≤ a * dd * (b * dd) := mul_le_mul hx hy (Nat.cast_nonneg y) ((Nat.cast_nonneg x).trans hx)
    _ = _ := by ring

theorem lw_div {x y : ℕ} {a b : ℝ} (hx : Lw x a) (hy : Up y b) (hb : 0 < b) : Lw (divL x y) (a / b) := by
  have hd := dd_pos
  have hy0 : (0 : ℝ) < y := lt_of_lt_of_le (mul_pos hb hd) hy.2
  have h := @Nat.cast_div_le ℝ _ _ _ (Nat.shiftLeft x 100) y
  rw [shl_cast] at h
  have e : divL x y = Nat.shiftLeft x 100 / y := rfl
  unfold Lw at *
  rw [e]
  refine h.trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hy0 hb]
  calc (x : ℝ) * dd * b = x * (b * dd) := by ring
    _ ≤ a * dd * y := mul_le_mul hx hy.2 (mul_nonneg hb.le hd.le) ((Nat.cast_nonneg x).trans hx)

theorem lw_un {sU x : ℕ} {s b : ℝ} (hx : Lw x b) (hs : Up sU s) (h0 : 0 < s) : Lw (unN sU x) (b / (2 * s)) := by
  have hd := dd_pos
  have hy0 : (0 : ℝ) < sU := lt_of_lt_of_le (mul_pos h0 hd) hs.2
  have h := @Nat.cast_div_le ℝ _ _ _ (Nat.shiftLeft x 99) sU
  have e1 : ((Nat.shiftLeft x 99 : ℕ) : ℝ) = x * (dd / 2) := by
    have e2 : Nat.shiftLeft x 99 = x * 2 ^ 99 := Nat.shiftLeft_eq x 99
    rw [e2, Nat.cast_mul, Nat.cast_pow]
    unfold dd
    norm_num
  rw [e1] at h
  have e : unN sU x = Nat.shiftLeft x 99 / sU := rfl
  unfold Lw at *
  rw [e]
  refine h.trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hy0 (by linarith)]
  calc (x : ℝ) * (dd / 2) * (2 * s) = x * (s * dd) := by ring
    _ ≤ b * dd * sU := mul_le_mul hx hs.2 (mul_nonneg h0.le hd.le) ((Nat.cast_nonneg x).trans hx)

theorem mxN_eq (x y : ℕ) : mxN x y = maxN x y := by
  unfold mxN
  simp only [letN_eq]

/- ### `quart` and `sideQ` -/

theorem iw_nn : 0 ≤ iw := by
  unfold iw
  positivity

theorem iw_le : iw ≤ ((275665 : ℕ) : ℝ) / ((1000000 : ℕ) : ℝ) := by
  have h1 : √3 ≤ 1.7320509 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h2 := Real.pi_gt_d6
  have e : ((275665 : ℕ) : ℝ) / ((1000000 : ℕ) : ℝ) = 0.275665 := by norm_num
  unfold iw
  rw [e, div_le_iff₀ (by linarith)]
  linarith

variable {C : StepConst} {cn : KConst}

theorem quartN_up (hc : cn.Is C) {T b2 b3 b4 Z1 Z2 Z3 Z4 : ℕ} {t r2 r3 r4 z1 z2 z3 z4 : ℝ} (ht : Up T t) (h2 : Up b2 r2) (h3 : Up b3 r3) (h4 : Up b4 r4)
    (hz1 : Up Z1 z1) (hz2 : Up Z2 z2) (hz3 : Up Z3 z3) (hz4 : Up Z4 z4) : Up (quartN cn T b2 b3 b4 Z1 Z2 Z3 Z4) (1000 * quart C t r2 r3 r4 z1 z2 z3 z4) := by
  unfold quartN
  simp only [letN_eq]
  have ht2 := ht.mul ht
  have hy2 := hz1.mul hz1
  have hA := (ht2.mul ht2).nat cn.k40
  have hU := ((((ht2.mul h2).nat cn.k31).nat 6).add ((((h2.mul h2).nat 3).add ((ht.mul h3).nat 4)).nat cn.k21)).add (h4.nat cn.k11)
  have hB := (hU.cm (c := 275665) (d := 1000000) (by norm_num) rfl).le (mul_nonneg iw_nn hU.1) (mul_le_mul_of_nonneg_right iw_le hU.1)
  have hC := (hz1.mul ((((ht2.mul ht).nat cn.k31).add (((ht.mul h2).nat cn.k21).nat 3)).add (h3.nat cn.k11))).nat 4
  have hD := ((ht2.mul ((hy2.nat cn.k22).add (hz2.nat cn.k21))).add (h2.mul ((hy2.nat cn.k12).add (hz2.nat cn.k11)))).nat 6
  have hE := (ht.mul ((((hy2.mul hz1).nat cn.k13).add (((hz1.mul hz2).nat cn.k12).nat 3)).add (hz3.nat cn.k11))).nat 4
  have hF := ((((hy2.mul hy2).nat cn.k04).add (((hy2.mul hz2).nat cn.k03).nat 6)).add ((((hz2.mul hz2).nat 3).add ((hz1.mul hz3).nat 4)).nat cn.k02)).add (hz4.nat cn.k01)
  refine up_eq (((((hA.add hB).add hC).add hD).add hE).add hF) ?_
  unfold quart
  rw [hc.h40, hc.h31, hc.h22, hc.h21, hc.h13, hc.h12, hc.h11, hc.h04, hc.h03, hc.h02, hc.h01]
  push_cast
  ring

theorem sideN_up (hc : cn.Is C) {v w b2 b3 b4 : ℕ} {x y r2 r3 r4 : ℝ} (hv : Up v x) (hw : Up w y) (h2 : Up b2 r2) (h3 : Up b3 r3) (h4 : Up b4 r4) :
    Up (sideN cn v w b2 b3 b4) (2000 * sideQ C x y r2 r3 r4) := by
  unfold sideN ejN
  simp only [letN_eq]
  have two : ∀ {a b : ℕ} {r s : ℝ}, Up a r → Up b s → Up (Nat.add (Nat.mul 2 a) b) (2 * r + s) := fun ha hb => up_eq ((ha.nat 2).add hb) (by push_cast; ring)
  have ej : ∀ {v : ℕ} {x : ℝ}, Up v x → Up v (ej1 x) ∧ Up (Nat.add (mulN v v) b2) (ej2 x r2) ∧ Up (Nat.add (mulN v (Nat.add (mulN v v) (Nat.mul 3 b2))) b3) (ej3 x r2 r3) ∧
      Up (Nat.add (Nat.add (Nat.add (mulN (mulN v v) (Nat.add (mulN v v) (Nat.mul 6 b2))) (Nat.mul 3 (mulN b2 b2))) (Nat.mul 4 (mulN v b3))) b4) (ej4 x r2 r3 r4) := by
    intro v x hv
    have hs := hv.mul hv
    refine ⟨hv, up_eq (hs.add h2) ?_, up_eq ((hv.mul (hs.add (h2.nat 3))).add h3) ?_,
      up_eq (((((hs.mul (hs.add (h2.nat 6))).add ((h2.mul h2).nat 3))).add ((hv.mul h3).nat 4)).add h4) ?_⟩
    · unfold ej2; ring
    · unfold ej3; push_cast; ring
    · unfold ej4; push_cast; ring
  obtain ⟨e1, e2, e3, e4⟩ := ej hv
  obtain ⟨f1, f2, f3, f4⟩ := ej hw
  have q1 := quartN_up hc hv h2 h3 h4 e1 e2 e3 e4
  have q2 := quartN_up hc hw h2 h3 h4 f1 f2 f3 f4
  have q3 := quartN_up hc hv h2 h3 h4 (two f1 e1) (two f2 e2) (two f3 e3) (two f4 e4)
  have q4 := quartN_up hc hw h2 h3 h4 (two e1 f1) (two e2 f2) (two e3 f3) (two e4 f4)
  refine up_eq (((q1.add q2).add q3).add q4) ?_
  unfold sideQ
  ring

/- ### A piece -/

theorem polL_lw {kL qL : ℕ} {k q : ℝ} (hk : Lw kL k) (hq : Lw qL q) : Lw (polL kL qL) (4 * q + 4 * (q * q) + 9 * k + 6 * (k * q)) :=
  lw_eq (lw_add (lw_add (lw_add (lw_nat 4 hq) (lw_nat 4 (lw_mul hq hq))) (lw_nat 9 hk)) (lw_nat 6 (lw_mul hk hq))) (by push_cast; ring)

theorem polU_up {kU qU : ℕ} {k q : ℝ} (hk : Up kU k) (hq : Up qU q) : Up (polU kU qU) (4 * q + 4 * (q * q) + 9 * k + 6 * (k * q)) :=
  up_eq ((((hq.nat 4).add ((hq.mul hq).nat 4)).add (hk.nat 9)).add ((hk.mul hq).nat 6)) (by push_cast; ring)

theorem rho_le (ρ : ℝ) : |ρ| ≤ max (max 0 (|1 - ρ| - 1)) (max 0 (|1 + ρ| - 1)) := by
  rcases le_total 0 ρ with h | h
  · refine le_max_of_le_right (le_max_of_le_right ?_)
    rw [abs_of_nonneg h, abs_of_nonneg (by linarith : 0 ≤ 1 + ρ)]
    linarith
  · refine le_max_of_le_left (le_max_of_le_right ?_)
    rw [abs_of_nonpos h, abs_of_nonneg (by linarith : 0 ≤ 1 - ρ)]
    linarith

theorem abs_le_two {N a b : ℝ} (ha : N = a) (hb : -N = b) : |N| ≤ max (max 0 a) (max 0 b) := by
  rcases le_total 0 N with h | h
  · rw [abs_of_nonneg h]
    exact le_max_of_le_left (le_max_of_le_right ha.le)
  · rw [abs_of_nonpos h]
    exact le_max_of_le_right (le_max_of_le_right hb.le)

theorem pieceN_up (hc : cn.Is C) {kU kL co cL v w : ℕ} {k c ρ : ℝ} (hk : 0 < k) (hkU : Up kU k) (hkL : Lw kL k) (hco : Up co c) (hcL : Lw cL c) (h1 : 1 ≤ cosq co)
    (hρ : ρ ^ 2 * (1 - c ^ 2) = 1 - k - c ^ 2) (hv : Up v |1 - ρ|) (hw : Up w |1 + ρ|) :
    Up (pieceN cn kU kL co cL v w) (2000 * sideQ C |1 - ρ| |1 + ρ| (k * |c| / √(1 - c ^ 2) ^ 3) (k * |ρ| * (1 + 2 * c ^ 2) / √(1 - c ^ 2) ^ 4)
      |k * (4 * c * ρ ^ 2 * (2 + c ^ 2) / √(1 - c ^ 2) ^ 5 - k * c * (1 + 2 * c ^ 2) / √(1 - c ^ 2) ^ 7)|) := by
  have hq0 : 0 < 1 - c ^ 2 := (hco.cq h1).pos h1
  have hi : Up (isqN (cosq co)) (1 / √(1 - c ^ 2)) := (hco.cq h1).isq h1
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √(1 - c ^ 2) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.2 hq0
  have hs2 : s ^ 2 = 1 - c ^ 2 := by rw [hs]; exact Real.sq_sqrt hq0.le
  rw [← hs] at hi ⊢
  unfold pieceN
  simp only [letN_eq, mxN_eq]
  have hc0 := hco.1
  have i2 := hi.mul hi
  have i4 := i2.mul i2
  have hqU := hco.mul hco
  have hqL := lw_mul hcL hcL
  have hb2 : Up _ (k * |c| / s ^ 3) := up_eq ((hkU.mul hco).mul (i2.mul hi)) (by rw [abs_of_nonneg hc0]; ring)
  have hr := ((hv.sub lw_DD).max (hw.sub lw_DD)).le (abs_nonneg ρ) (rho_le ρ)
  have hb3 : Up _ (k * |ρ| * (1 + 2 * c ^ 2) / s ^ 4) := up_eq (((hkU.mul hr).mul (up_one.add (hqU.nat 2))).mul i4) (by push_cast; ring)
  have hN := (((up_one.nat 8).sub (polL_lw hkL hqL)).max ((polU_up hkU hqU).sub (lw_nat 8 lw_DD))).le
    (abs_nonneg (8 - (4 * (c * c) + 4 * (c * c * (c * c)) + 9 * k + 6 * (k * (c * c))))) (abs_le_two (by push_cast; ring) (by push_cast; ring))
  have hb4 : Up _ |k * (4 * c * ρ ^ 2 * (2 + c ^ 2) / s ^ 5 - k * c * (1 + 2 * c ^ 2) / s ^ 7)| := up_eq ((hb2.mul i4).mul hN) (by
    have e1 : 4 * c * ρ ^ 2 * (2 + c ^ 2) / s ^ 5 = 4 * c * (1 - k - c ^ 2) * (2 + c ^ 2) / s ^ 7 := by
      rw [← hρ, ← hs2, div_eq_div_iff (by positivity) (by positivity)]
      ring
    have e2 : k * (4 * c * ρ ^ 2 * (2 + c ^ 2) / s ^ 5 - k * c * (1 + 2 * c ^ 2) / s ^ 7) =
        k * c / s ^ 7 * (8 - (4 * (c * c) + 4 * (c * c * (c * c)) + 9 * k + 6 * (k * (c * c)))) := by
      rw [e1]
      ring
    have e3 : 0 ≤ k * c / s ^ 7 := by positivity
    rw [e2, abs_mul, abs_of_nonneg e3, abs_of_nonneg hc0]
    ring)
  exact sideN_up hc hv hw hb2 hb3 hb4

/- ### `ρ` -/

/-- `ρ = R cos A/√(1 - (R sin A)²)` -/
def rh (R A : ℝ) : ℝ := R * Real.cos A / √(1 - (R * Real.sin A) ^ 2)

theorem co_eq (R A : ℝ) : 1 - (R * Real.sin A) ^ 2 = 1 - R ^ 2 + (R * Real.cos A) ^ 2 := by
  have := Real.sin_sq_add_cos_sq A
  linear_combination (-(R ^ 2)) * this

theorem rh_base {R : ℝ} (h0 : 0 ≤ R) (h1 : R < 1) (A : ℝ) :
    0 < 1 - (R * Real.sin A) ^ 2 ∧ rh R A ^ 2 * (1 - (R * Real.sin A) ^ 2) = 1 - (1 - R ^ 2) - (R * Real.sin A) ^ 2 ∧ -1 ≤ rh R A ∧ rh R A ≤ 1 := by
  have hk : 0 < 1 - R ^ 2 := by nlinarith
  have hp : 0 < 1 - (R * Real.sin A) ^ 2 := by
    rw [co_eq]
    linarith [sq_nonneg (R * Real.cos A)]
  have h2 : |rh R A| ≤ 1 := by
    have h3 : |R * Real.cos A| ≤ √(1 - (R * Real.sin A) ^ 2) := Real.abs_le_sqrt (by rw [co_eq]; linarith)
    unfold rh
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_one (Real.sqrt_pos.2 hp)]
    exact h3
  refine ⟨hp, ?_, (abs_le.1 h2).1, (abs_le.1 h2).2⟩
  unfold rh
  rw [div_pow, Real.sq_sqrt hp.le, div_mul_cancel₀ _ hp.ne']
  have := Real.sin_sq_add_cos_sq A
  linear_combination R ^ 2 * this

theorem frac_aux {k u v : ℝ} (hk : 0 < k) (hu : 0 ≤ u) (h : u ≤ v) : u * √(k + v ^ 2) ≤ v * √(k + u ^ 2) := by
  have hv := hu.trans h
  have h2 : u ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hu h 2
  refine (pow_le_pow_iff_left₀ (mul_nonneg hu (Real.sqrt_nonneg _)) (mul_nonneg hv (Real.sqrt_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith

theorem frac_mono {k u v : ℝ} (hk : 0 < k) (h : u ≤ v) : u / √(k + u ^ 2) ≤ v / √(k + v ^ 2) := by
  rw [div_le_div_iff₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity))]
  rcases le_total 0 u with hu | hu
  · exact frac_aux hk hu h
  · rcases le_total 0 v with hv | hv
    · exact (mul_nonpos_of_nonpos_of_nonneg hu (Real.sqrt_nonneg _)).trans (mul_nonneg hv (Real.sqrt_nonneg _))
    · have h3 := frac_aux hk (by linarith : 0 ≤ -v) (by linarith : -v ≤ -u)
      rw [neg_sq, neg_sq] at h3
      linarith

/-- `ρ` falls on `[0, π]`. -/
theorem rh_mono {R x y : ℝ} (h0 : 0 ≤ R) (h1 : R < 1) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π) : rh R y ≤ rh R x := by
  unfold rh
  rw [co_eq, co_eq]
  exact frac_mono (by nlinarith) (mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi hx hy hxy) h0)

/- ### The numbers at an end of a piece -/

/-- The numbers of a level: `s = sin α`, `R = 1/(2 s)`. -/
structure Lev (s R : ℝ) (sL sU RU kU : ℕ) : Prop where
  pos : 0 < s
  hR : R = 1 / (2 * s)
  low : Lw sL s
  low1 : 1 ≤ sL
  upp : Up sU s
  RU : Up RU R
  kU : Up kU (1 - R ^ 2)

structure PtOK (R : ℝ) (x cU cL m p : ℕ) : Prop where
  hx : x ≤ 6291456
  upp : Up cU (R * Real.sin (ang x))
  low : Lw cL (R * Real.sin (ang x))
  g : 1 ≤ cosq cU
  hm : Up m (1 - rh R (ang x))
  hp : Up p (1 + rh R (ang x))

variable {s R : ℝ} {sL sU RU kU : ℕ}

theorem pt_core (h : Lev s R sL sU RU kU) (h1 : R < 1) {c d : ℕ} {cz σ : ℝ} (hc : |(c : ℝ) * uu - cz| ≤ 512 * uu) (hd : |(d : ℝ) * uu - σ| ≤ 512 * uu) (hcz : 0 ≤ cz) (hσ : 0 ≤ σ)
    (e : cz ^ 2 + σ ^ 2 = 1) (hg : 1 ≤ cosq (ovN sL (upN d))) :
    Up (ovN sL (upN d)) (R * σ) ∧ Lw (unN sU (loN d)) (R * σ) ∧
      Up (Nat.add DD (mulN (mulN RU (upN c)) (isqN (cosq (ovN sL (upN d)))))) (1 + R * cz / √(1 - (R * σ) ^ 2)) ∧
      Up (Nat.sub DD (divL (unN sU (loN c)) (rtN (Nat.sub DD (mulL (unN sU (loN d)) (unN sU (loN d))))))) (1 - R * cz / √(1 - (R * σ) ^ 2)) := by
  have h0 : 0 ≤ R := h.RU.1
  have hcU : Up (ovN sL (upN d)) (R * σ) := up_eq (ovN_up (up_upN hd hσ) h.low h.low1) (by rw [h.hR]; ring)
  have hcL : Lw (unN sU (loN d)) (R * σ) := lw_eq (lw_un (lw_loN hd hσ) h.upp h.pos) (by rw [h.hR]; ring)
  have hq := hcU.cq hg
  have hq0 := hq.pos hg
  refine ⟨hcU, hcL, up_eq (up_one.add ((h.RU.mul (up_upN hc hcz)).mul (hq.isq hg))) (by ring), ?_⟩
  have hd1 : Up (Nat.sub DD (mulL (unN sU (loN d)) (unN sU (loN d)))) (1 - (R * σ) ^ 2) :=
    (up_one.sub (lw_mul hcL hcL)).le hq0.le (by rw [← pow_two]; exact le_max_right _ _)
  have hr0 := Real.sqrt_pos.2 hq0
  have hL : Lw (unN sU (loN c)) (R * cz) := lw_eq (lw_un (lw_loN hc hcz) h.upp h.pos) (by rw [h.hR]; ring)
  have hr := lw_div hL hd1.rt hr0
  have h2 : R * cz / √(1 - (R * σ) ^ 2) ≤ 1 := by
    rw [div_le_one hr0]
    apply Real.le_sqrt_of_sq_le
    have e1 : (R * cz) ^ 2 + (R * σ) ^ 2 = R ^ 2 := by linear_combination R ^ 2 * e
    nlinarith
  exact (up_one.sub hr).le (by linarith) (le_max_right _ _)

theorem ptN_ok (h : Lev s R sL sU RU kU) (h1 : R < 1) {x : ℕ} {f : ℕ → ℕ → ℕ → ℕ → Bool} (hf : ptN sL sU RU x f = true) :
    ∃ cU cL m p : ℕ, PtOK R x cU cL m p ∧ f cU cL m p = true := by
  unfold ptN at hf
  simp only [letN_eq] at hf
  generalize hw : csU (ifN (Nat.ble x 3145728) x (Nat.sub 6291456 x)) = w at hf
  obtain ⟨c, d⟩ := w
  dsimp only at hf
  rw [andB_iff, andB_iff] at hf
  obtain ⟨⟨h2, h3⟩, h4⟩ := hf
  have hx : x ≤ 6291456 := ble_iff.1 h2
  have hg := ble_iff.1 h3
  have hσ : 0 ≤ Real.sin (ang x) := Real.sin_nonneg_of_nonneg_of_le_pi (ang_nonneg x) (by rw [← ang_180]; exact ang_le _ _ hx)
  have hone := Real.cos_sq_add_sin_sq (ang x)
  by_cases hb : Nat.ble x 3145728 = true
  · rw [ifN_true hb] at hw
    have e := csU_err (ble_iff.1 hb)
    rw [hw] at e
    obtain ⟨k1, k2, k3, k4⟩ := pt_core h h1 (parts_of_norm e).1 (parts_of_norm e).2 (cos_nn (ble_iff.1 hb)) hσ hone hg
    rw [hb] at h4
    exact ⟨_, _, _, _, ⟨hx, k1, k2, hg, k4, k3⟩, h4⟩
  · have h5 : 3145728 ≤ x := le_of_not_ge fun h' => hb (ble_iff.2 h')
    rw [ifN_false hb] at hw
    have h6 : 6291456 - x ≤ 3145728 := by omega
    have e : ‖cv (csU (6291456 - x)) - zz (ang (6291456 - x))‖ ≤ 512 * uu := csU_err h6
    have hw' : csU (6291456 - x) = ⟨c, d⟩ := hw
    rw [hw'] at e
    have e1 : ang (6291456 - x) = π - ang x := by
      have : ang (6291456 - x) + ang x = π := by rw [← ang_plus, Nat.sub_add_cancel hx, ang_180]
      linarith
    have e2 := (parts_of_norm e).1
    have e3 := (parts_of_norm e).2
    have e4 := cos_nn h6
    rw [e1, Real.cos_pi_sub] at e2 e4
    rw [e1, Real.sin_pi_sub] at e3
    obtain ⟨k1, k2, k3, k4⟩ := pt_core h h1 e2 e3 e4 hσ (by rw [neg_sq]; exact hone) hg
    rw [Bool.not_eq_true] at hb
    rw [hb] at h4
    exact ⟨_, _, _, _, ⟨hx, k1, k2, hg, up_eq k3 (by unfold rh; ring), up_eq k4 (by unfold rh; ring)⟩, h4⟩

/- ### All pieces -/

theorem sin_up {A B : ℝ} (h0 : 0 ≤ A) (hAB : A ≤ B) (hB : B ≤ π / 2) : Real.sin A ≤ Real.sin B :=
  Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hB hAB

theorem sin_down {A B : ℝ} (h0 : π / 2 ≤ A) (hAB : A ≤ B) (hB : B ≤ π) : Real.sin B ≤ Real.sin A := by
  rw [← Real.sin_pi_sub A, ← Real.sin_pi_sub B]
  exact sin_up (by linarith) (by linarith) (by linarith)

theorem piece_ok (hc : cn.Is C) (h : Lev s R sL sU RU kU) (h1 : R < 1) (hk : 1 ≤ cosq RU) {y y1 cU cL m p cU' cL' m' p' : ℕ} (hy : PtOK R y cU cL m p)
    (hy1 : PtOK R y1 cU' cL' m' p') {A : ℝ} (hA1 : ang y ≤ A) (hA2 : A ≤ ang y1) :
    Up (pieceN cn kU (cosq RU) (ifN (andB (Nat.ble y 3145728) (Nat.ble 3145728 y1)) RU (maxN cU cU')) (minN cL cL') m' p) (2000 * sideD4 C R A) := by
  have h0 : 0 ≤ R := h.RU.1
  have hA0 : 0 ≤ A := (ang_nonneg y).trans hA1
  have h6 : ang y1 ≤ π := by rw [← ang_180]; exact ang_le _ _ hy1.hx
  have hAp : A ≤ π := hA2.trans h6
  have hσ : 0 ≤ Real.sin A := Real.sin_nonneg_of_nonneg_of_le_pi hA0 hAp
  obtain ⟨-, b2, b3, b4⟩ := rh_base h0 h1 A
  have hv : Up m' |1 - rh R A| := hy1.hm.le (abs_nonneg _) (by rw [abs_of_nonneg (by linarith)]; linarith [rh_mono h0 h1 hA0 hA2 h6])
  have hw : Up p |1 + rh R A| := hy.hp.le (abs_nonneg _) (by rw [abs_of_nonneg (by linarith)]; linarith [rh_mono h0 h1 (ang_nonneg y) hA1 hAp])
  have hcL : Lw (minN cL cL') (R * Real.sin A) := by
    rw [minN_eq]
    rcases le_total A (π / 2) with hA | hA
    · exact lw_of_le hy.low (min_le_left _ _) (mul_le_mul_of_nonneg_left (sin_up (ang_nonneg y) hA1 hA) h0)
    · exact lw_of_le hy1.low (min_le_right _ _) (mul_le_mul_of_nonneg_left (sin_down hA hA2 h6) h0)
  have hco : Up (ifN (andB (Nat.ble y 3145728) (Nat.ble 3145728 y1)) RU (maxN cU cU')) (R * Real.sin A) ∧
      1 ≤ cosq (ifN (andB (Nat.ble y 3145728) (Nat.ble 3145728 y1)) RU (maxN cU cU')) := by
    by_cases hb : andB (Nat.ble y 3145728) (Nat.ble 3145728 y1) = true
    · rw [ifN_true hb]
      exact ⟨h.RU.le (mul_nonneg h0 hσ) (mul_le_of_le_one_right h0 (Real.sin_le_one A)), hk⟩
    · rw [ifN_false hb]
      rw [andB_iff, ble_iff, ble_iff] at hb
      refine ⟨(hy.upp.max hy1.upp).le (mul_nonneg h0 hσ) ?_, ?_⟩
      · by_cases h7 : y ≤ 3145728
        · have h8 : y1 ≤ 3145728 := by
            by_contra h9
            exact hb ⟨h7, by omega⟩
          exact le_max_of_le_right (mul_le_mul_of_nonneg_left (sin_up hA0 hA2 (by rw [← ang_90]; exact ang_le _ _ h8)) h0)
        · exact le_max_of_le_left (mul_le_mul_of_nonneg_left (sin_down (by rw [← ang_90]; exact ang_le _ _ (by omega)) hA1 hAp) h0)
      · rw [maxN_eq]
        rcases max_choice cU cU' with h7 | h7
        · rw [h7]; exact hy.g
        · rw [h7]; exact hy1.g
  exact pieceN_up hc (k := 1 - R ^ 2) (by nlinarith) h.kU (h.RU.cq hk) hco.1 hcL hco.2 b2 hv hw

theorem goN_ok (hc : cn.Is C) (h : Lev s R sL sU RU kU) (h1 : R < 1) (hk : 1 ≤ cosq RU) {st x1 : ℕ} {k : ℕ → Bool} : ∀ (n y cU cL m p acc : ℕ), PtOK R y cU cL m p →
    goN cn sL sU RU kU (cosq RU) st x1 k n y cU cL p acc = true →
      ∃ M : ℕ, acc ≤ M ∧ k M = true ∧ ∀ A : ℝ, (1 ≤ n ∨ y < x1) → ang y ≤ A → A ≤ ang x1 → Up M (2000 * sideD4 C R A)
  | 0, y, cU, cL, m, p, acc, _, hf => by
    have hf' : andB (Nat.ble x1 y) (k acc) = true := hf
    rw [andB_iff, ble_iff] at hf'
    refine ⟨acc, le_rfl, hf'.2, fun A hn _ _ => ?_⟩
    have := hf'.1
    omega
  | n + 1, y, cU, cL, m, p, acc, hy, hf => by
    have hf' : goS cn sL sU RU kU (cosq RU) st x1 (goN cn sL sU RU kU (cosq RU) st x1 k n) y cU cL p acc = true := hf
    unfold goS at hf'
    simp only [letN_eq, mxN_eq] at hf'
    obtain ⟨cU', cL', m', p', hy1, hf2⟩ := ptN_ok h h1 hf'
    obtain ⟨M, hM1, hM2, hM3⟩ := goN_ok hc h h1 hk n _ _ _ _ _ _ hy1 hf2
    rw [maxN_eq] at hM1
    refine ⟨M, (le_max_left _ _).trans hM1, hM2, fun A _ hA1 hA2 => ?_⟩
    rcases le_or_gt A (ang (minN (Nat.add y st) x1)) with hA | hA
    · exact up_of_le (piece_ok hc h h1 hk hy hy1 hA1 hA) ((le_max_right _ _).trans hM1)
    · refine hM3 A (Or.inr ?_) hA.le hA2
      by_contra h9
      exact absurd (hA.trans_le hA2) (not_lt.2 (ang_le _ _ (not_lt.1 h9)))

theorem finN_ok {acc : ℕ} {S : ℝ} (hR : Up RU R) (h : Up acc (2000 * S)) : S / 16 + R ^ 2 / 2 ≤ ((finN RU acc : ℕ) : ℝ) / 2 ^ 100 := by
  have h1 := (h.cm (c := 1) (d := 32000) (by norm_num) rfl).add ((hR.mul hR).cm (c := 1) (d := 2) (by norm_num) rfl)
  have h2 := h1.2
  have e : ((1 : ℕ) : ℝ) / ((32000 : ℕ) : ℝ) * (2000 * S) + ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) * (R * R) = S / 16 + R ^ 2 / 2 := by push_cast; ring
  rw [e] at h2
  rw [le_div_iff₀ (by positivity)]
  exact h2

/-- **The number of a range of half arcs.** -/
theorem sideB_ok (hc : cn.Is C) {a x0 x1 n : ℕ} {k : ℕ → Bool} (h : Lev (Real.sin (π / 6 + ang a)) (circR (π / 6 + ang a)) sL sU RU kU)
    (hf : sideB cn a sL sU RU kU (cosq RU) x0 x1 n k = true) : ∃ M : ℕ, SideLe C (circR (π / 6 + ang a)) (ang x0) (ang x1) ((M : ℝ) / 2 ^ 100) ∧ k M = true := by
  unfold sideB at hf
  simp only [letN_eq] at hf
  by_cases h0 : Nat.beq a 0 = true
  · rw [h0] at hf
    have ha : a = 0 := Nat.eq_of_beq_eq_true h0
    have hR : circR (π / 6 + ang a) = 1 := by
      have e : π / 6 + ang a = π / 6 := by rw [ha]; unfold ang; simp
      unfold circR
      rw [e, Real.sin_pi_div_six]
      norm_num
    refine ⟨finN RU (sideN cn 0 (Nat.mul 2 DD) 0 0 0), ?_, hf⟩
    have h1 := h.RU
    rw [hR] at h1 ⊢
    have h2 : Up (Nat.mul 2 DD) 2 := up_eq (up_one.nat 2) (by push_cast; ring)
    have h3 := finN_ok h1 (sideN_up hc up_zero h2 up_zero up_zero up_zero)
    unfold SideLe
    rw [if_neg (lt_irrefl _)]
    rwa [one_pow] at h3
  · rw [Bool.not_eq_true] at h0
    rw [h0] at hf
    have hf' := andB_iff.1 hf
    obtain ⟨h1, h2⟩ := hf'
    rw [andB_iff, ble_iff, ble_iff] at h1
    obtain ⟨hk, hn⟩ := h1
    have hR1 : circR (π / 6 + ang a) < 1 := by
      have h3 := (h.RU.cq hk).pos hk
      have h4 := h.RU.1
      nlinarith
    obtain ⟨cU, cL, m, p, hy, h5⟩ := ptN_ok h hR1 h2
    obtain ⟨M, -, h6, h7⟩ := goN_ok hc h hR1 hk n _ _ _ _ _ _ hy h5
    refine ⟨finN RU M, ?_, h6⟩
    unfold SideLe
    rw [if_pos hR1]
    intro A hA1 hA2
    exact finN_ok h.RU (h7 A (Or.inl hn) hA1 hA2)

/- ### The sum of the errors -/

theorem err_ok (hc : cn.Is C) {n g kx ky ν M1 M3 m m' rho : ℕ} {α : ℝ} (hn : 0 < n) (hr : 2 * √(circR α ^ 2 + √3 / 2 * √(circR α ^ 2 - 1 / 4)) ≤ (rho : ℝ) / 2 ^ 20)
    (h : m' * 2 ^ 100 + e1N cn n rho + e2N (9 * kx + ν * ky) g (M1 + M3) ≤ m * 2 ^ 100) :
    (m' : ℝ) / 2 ^ 60 + errL C ((M1 : ℝ) / 2 ^ 100 + (M3 : ℝ) / 2 ^ 100) α n (2 * ang g) ((kx : ℝ) / 1152) ((ν : ℝ) / 9) ((ky : ℝ) / 1152) ≤ (m : ℝ) / 2 ^ 60 := by
  have hu := uu_pos
  have h1 : ((m' * 2 ^ 100 : ℕ) : ℝ) + (e1N cn n rho : ℝ) + (e2N (9 * kx + ν * ky) g (M1 + M3) : ℝ) ≤ ((m * 2 ^ 100 : ℕ) : ℝ) := by
    rw [← Nat.cast_add, ← Nat.cast_add]
    exact Nat.cast_le.2 h
  have h2 := mul_le_mul_of_nonneg_right h1 hu.le
  rw [add_mul, add_mul, units60, units60] at h2
  have t1 : 35 / 1152 * (2 * π / (n : ℝ)) ^ 4 * C.d4tot (circR α) ≤ (e1N cn n rho : ℝ) * uu := by
    have t := turnN_sound hc hn hr
    have t2 : ((35 * turnN cn n rho : ℕ) : ℝ) / ((27 : ℕ) : ℝ) ≤ (e1N cn n rho : ℝ) := succ_div (35 * turnN cn n rho) 27 (by norm_num)
    have t3 := mul_le_mul_of_nonneg_right t2 hu.le
    have e : 35 / 1152 * (2 * π / (n : ℝ)) ^ 4 * C.d4tot (circR α) = 35 / 27 * turnErr C (circR α) n := by unfold turnErr; ring
    rw [e]
    refine le_trans ?_ t3
    calc 35 / 27 * turnErr C (circR α) n ≤ 35 / 27 * ((turnN cn n rho : ℝ) * uu) := mul_le_mul_of_nonneg_left t (by norm_num)
      _ = _ := by push_cast; ring
  have t2 : 5 / 3 * ((kx : ℝ) / 1152 + (ν : ℝ) / 9 * ((ky : ℝ) / 1152)) * (2 * ang g) ^ 4 * ((M1 : ℝ) / 2 ^ 100 + (M3 : ℝ) / 2 ^ 100) ≤
      (e2N (9 * kx + ν * ky) g (M1 + M3) : ℝ) * uu := by
    have t : ((779272730 * (9 * kx + ν * ky) * g ^ 4 * (M1 + M3) : ℕ) : ℝ) / ((4031078400000 * 2 ^ 20 : ℕ) : ℝ) ≤ (e2N (9 * kx + ν * ky) g (M1 + M3) : ℝ) :=
      succ_div (779272730 * (9 * kx + ν * ky) * g ^ 4 * (M1 + M3)) (4031078400000 * 2 ^ 20) (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right t hu.le)
    have hX : 0 ≤ 5 / 3 * ((kx : ℝ) / 1152 + (ν : ℝ) / 9 * ((ky : ℝ) / 1152)) * ((g : ℝ) ^ 4 / (1296 * 2 ^ 80)) * ((M1 : ℝ) / 2 ^ 100 + (M3 : ℝ) / 2 ^ 100) := by positivity
    calc _ = (2 * π) ^ 4 * (5 / 3 * ((kx : ℝ) / 1152 + (ν : ℝ) / 9 * ((ky : ℝ) / 1152)) * ((g : ℝ) ^ 4 / (1296 * 2 ^ 80)) * ((M1 : ℝ) / 2 ^ 100 + (M3 : ℝ) / 2 ^ 100)) := by
          unfold ang
          ring
      _ ≤ 155854546 / 100000 * (5 / 3 * ((kx : ℝ) / 1152 + (ν : ℝ) / 9 * ((ky : ℝ) / 1152)) * ((g : ℝ) ^ 4 / (1296 * 2 ^ 80)) * ((M1 : ℝ) / 2 ^ 100 + (M3 : ℝ) / 2 ^ 100)) :=
          mul_le_mul_of_nonneg_right pi4 hX
      _ = _ := by
          unfold uu
          push_cast
          ring
  unfold errL
  linarith

end Num_

open Num_

/-- **The test of the numbers of a panel is right.** -/
theorem panErrB_ok {C : StepConst} {cn : KConst} (hc : cn.Is C) {p : Pan} {n1 n3 m' : ℕ} (h : panErrB cn p n1 n3 m' = true) : p.Err C m' := by
  unfold panErrB at h
  simp only [letN_eq, andB_iff] at h
  obtain ⟨⟨⟨g1, g2⟩, g3, g4⟩, ⟨g5, g6⟩, h1, h2⟩ := h
  have g3' : p.a ≤ 1048576 := ble_iff.1 g3
  have hs := sin_half (a := p.a) (by omega)
  have e : π / 6 + ang p.a = ang (1048576 + p.a) := by rw [ang_plus, ang_30]
  have hsa : |((csU (Nat.add 1048576 p.a)).s : ℝ) * uu - Real.sin (π / 6 + ang p.a)| ≤ 512 * uu := by
    rw [e]
    exact (parts_of_norm (csU_err (x := 1048576 + p.a) (by omega))).2
  obtain ⟨hL, hL1⟩ : Lw (loN (csU (Nat.add 1048576 p.a)).s) (Real.sin (π / 6 + ang p.a)) ∧ 1 ≤ loN (csU (Nat.add 1048576 p.a)).s := saN_ok (by omega)
  have hU := up_upN hsa (by linarith)
  have hR := ovN_up up_one hL hL1
  have hR1 : circR (π / 6 + ang p.a) ≤ 1 := by
    unfold circR
    rw [div_le_one (by linarith)]
    linarith
  have hr := lw_un lw_DD hU (by linarith)
  have hlev : Lev (Real.sin (π / 6 + ang p.a)) (circR (π / 6 + ang p.a)) (loN (csU (Nat.add 1048576 p.a)).s) (upN (csU (Nat.add 1048576 p.a)).s)
      (ovN (loN (csU (Nat.add 1048576 p.a)).s) DD) (Nat.sub DD (mulL (unN (upN (csU (Nat.add 1048576 p.a)).s) DD) (unN (upN (csU (Nat.add 1048576 p.a)).s) DD))) := by
    refine ⟨by linarith, rfl, hL, hL1, hU, hR, ?_⟩
    have h0 : 0 ≤ circR (π / 6 + ang p.a) := hR.1
    refine (up_one.sub (lw_mul hr hr)).le (by nlinarith) (le_trans (le_of_eq ?_) (le_max_right _ _))
    unfold circR
    ring
  obtain ⟨M1, s1, h3⟩ := sideB_ok hc hlev h2
  obtain ⟨M3, s3, h4⟩ := sideB_ok hc hlev h3
  have p20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  have hn : 1 ≤ p.n := ble_iff.1 g1
  have g6' : 2 * p.a + p.g * (p.hx + p.hy) ≤ 4 * 1048576 := ble_iff.1 g6
  rw [minN_eq, maxN_eq] at s1
  unfold Pan.Err
  rw [p20]
  exact ⟨hn, ble_iff.1 g2, g3', ble_iff.1 g4, ble_iff.1 g5, g6', (M1 : ℝ) / 2 ^ 100, (M3 : ℝ) / 2 ^ 100, by positivity, by positivity, s1, s3,
    err_ok hc hn (rhoOK_sound hs hsa h1) (ble_iff.1 h4)⟩

end

end E99Hoop.Slim.S04
