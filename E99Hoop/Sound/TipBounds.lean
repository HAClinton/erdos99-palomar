module

public import E99Hoop.Sound.Arc

@[expose] public section

/-!
# Lines from the unit triangle: the rates (push HSOUND, helper TIP; `cert/CERT_READY.md`, 8)

The shape at `s` is `α = 60° - s/3`, `A_i = α + s·t_i`. Half a side is `hc t s = R·sin A = (cos(st) + cot α·sin(st))/2`.
* `hc_path`: its two derivatives `hc1`, `hc2`; `hc_eq`: it is `circR α·sin A`;
* `rate_bounds`: `hc ∈ [.5, .5003]`, `0 ≤ hc1 ≤ .2893t`, `hc2` between two quadratic polynomials in `t`, for `0 ≤ s ≤ 1/1000`, `0 ≤ t ≤ 1`;
* `arc_bounds`: `B'² ≤ .1117t²`, `|B''| ≤ .52t - .51t² + .002` for `B = arccos (hc t s)`.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert

namespace E99Hoop.Sound.TipH

noncomputable section

/-- The parameters. -/
def Ip : Set ℝ := Set.Icc 0 (1 / 1000)

/-- `cot (60° - s/3)`. -/
def kap (s : ℝ) : ℝ := Real.cos (π / 3 - s / 3) / Real.sin (π / 3 - s / 3)
/-- Its derivative. -/
def kap1 (s : ℝ) : ℝ := (1 + kap s ^ 2) / 3
/-- Its second derivative. -/
def kap2 (s : ℝ) : ℝ := 2 / 3 * kap s * kap1 s

/-- Half the side opposite `α + s·t`. -/
def hc (t s : ℝ) : ℝ := (Real.cos (s * t) + kap s * Real.sin (s * t)) / 2
/-- Its derivative. -/
def hc1 (t s : ℝ) : ℝ := (-(t * Real.sin (s * t)) + kap1 s * Real.sin (s * t) + kap s * t * Real.cos (s * t)) / 2
/-- Its second derivative. -/
def hc2 (t s : ℝ) : ℝ :=
  (-(t ^ 2 * Real.cos (s * t)) + kap2 s * Real.sin (s * t) + 2 * kap1 s * t * Real.cos (s * t) - kap s * t ^ 2 * Real.sin (s * t)) / 2

theorem ang_bounds {s : ℝ} (hs : s ∈ Ip) : 0.8657 ≤ Real.sin (π / 3 - s / 3) ∧ Real.sin (π / 3 - s / 3) ≤ 0.86603 ∧
    0.5 ≤ Real.cos (π / 3 - s / 3) ∧ Real.cos (π / 3 - s / 3) ≤ 0.50029 := by
  obtain ⟨h0, h1⟩ := hs
  have x0 : 0 ≤ s / 3 := by linarith
  have x1 : s / 3 ≤ 1 / 3000 := by linarith
  have hpi := Real.pi_gt_three
  have a1 : 0 ≤ Real.sin (s / 3) := Real.sin_nonneg_of_nonneg_of_le_pi x0 (by linarith)
  have a2 : Real.sin (s / 3) ≤ 1 / 3000 := (Real.sin_le x0).trans x1
  have a3 : Real.cos (s / 3) ≤ 1 := Real.cos_le_one _
  have a4 : 0.9999 ≤ Real.cos (s / 3) := by
    have := Real.one_sub_sq_div_two_le_cos (x := s / 3)
    nlinarith
  have r0 : (1.73205 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have r1 : √3 ≤ 1.732051 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have c0 : 0.5 ≤ Real.cos (π / 3 - s / 3) := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ π / 3 - s / 3) (by linarith : π / 3 ≤ π) (by linarith)
    rw [Real.cos_pi_div_three] at h
    linarith
  rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
  refine ⟨?_, ?_, c0, ?_⟩
  · nlinarith
  · nlinarith
  · rw [Real.cos_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
    nlinarith

theorem kap_bounds {s : ℝ} (hs : s ∈ Ip) : 0.577 ≤ kap s ∧ kap s ≤ 0.578 ∧ 0.4443 ≤ kap1 s ∧ kap1 s ≤ 0.4447 ∧ 0 ≤ kap2 s ∧ kap2 s ≤ 0.172 := by
  obtain ⟨h1, h2, h3, h4⟩ := ang_bounds hs
  have h5 : 0 < Real.sin (π / 3 - s / 3) := by linarith
  have k0 : 0.577 ≤ kap s := by
    rw [kap, le_div_iff₀ h5]
    linarith
  have k1 : kap s ≤ 0.578 := by
    rw [kap, div_le_iff₀ h5]
    linarith
  have k2 : 0.4443 ≤ kap1 s := by
    rw [kap1]
    nlinarith
  have k3 : kap1 s ≤ 0.4447 := by
    rw [kap1]
    nlinarith
  refine ⟨k0, k1, k2, k3, ?_, ?_⟩
  · rw [kap2]
    have : 0 ≤ kap s := by linarith
    have : 0 ≤ kap1 s := by linarith
    positivity
  · have := mul_le_mul k1 k3 (by linarith) (by norm_num)
    rw [kap2]
    linarith

theorem kap_path : Path2 Ip kap kap1 kap2 := by
  have h0 : ∀ s ∈ Ip, HasDerivAt kap (kap1 s) s := by
    intro s hs
    have h5 : Real.sin (π / 3 - s / 3) ≠ 0 := by
      have := (ang_bounds hs).1
      intro h
      rw [h] at this
      norm_num at this
    have ha : HasDerivAt (fun x : ℝ => π / 3 - x / 3) (-(1 / 3)) s := ((hasDerivAt_id s).div_const 3).const_sub (π / 3)
    refine (ha.cos.div ha.sin h5).congr_deriv ?_
    rw [kap1, kap]
    generalize Real.sin (π / 3 - s / 3) = S at *
    generalize Real.cos (π / 3 - s / 3) = X
    field_simp
    ring
  refine ⟨h0, fun s hs => ?_⟩
  refine ((((h0 s hs).pow 2).const_add 1).div_const 3).congr_deriv ?_
  rw [kap2]
  simp
  ring

theorem hc_path (t : ℝ) : Path2 Ip (hc t) (hc1 t) (hc2 t) := by
  have hu : Path2 Ip (fun s : ℝ => s * t) (fun _ : ℝ => t) (fun _ : ℝ => 0) := (Path2.lin 0 t).congr' fun s => by ring
  have h := (hu.cos.add (kap_path.mul hu.sin)).const_smul (1 / 2 : ℝ)
  refine (h.congr' fun s => ?_).congr_deriv (fun s => ?_) fun s => ?_
  · simp only [hc, smul_eq_mul]
    ring
  · simp only [hc1, smul_eq_mul]
    ring
  · simp only [hc2, smul_eq_mul]
    ring

/-- `hc` is half a side. -/
theorem hc_eq {s : ℝ} (hs : s ∈ Ip) (t : ℝ) : circR (π / 3 - s / 3) * Real.sin (π / 3 - s / 3 + s * t) = hc t s := by
  have h5 : Real.sin (π / 3 - s / 3) ≠ 0 := by
    have := (ang_bounds hs).1
    intro h
    rw [h] at this
    norm_num at this
  rw [hc, kap, circR, Real.sin_add]
  generalize Real.sin (π / 3 - s / 3) = S at *
  generalize Real.cos (π / 3 - s / 3) = X
  field_simp

/-- The arithmetic of `hc1`. -/
theorem alg1 {t S X k l : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (S0 : 0 ≤ S) (S3 : S ≤ 1 / 1000 * t) (X0 : 0.9999995 ≤ X) (X1 : X ≤ 1)
    (k0 : 0.577 ≤ k) (k1 : k ≤ 0.578) (l0 : 0.4443 ≤ l) (l1 : l ≤ 0.4447) :
    0.2879 * t ≤ (-(t * S) + l * S + k * t * X) / 2 ∧ (-(t * S) + l * S + k * t * X) / 2 ≤ 0.2893 * t := by
  have lS0 : 0 ≤ l * S := mul_nonneg (by linarith) S0
  have lS1 : l * S ≤ 0.4447 * S := mul_le_mul_of_nonneg_right l1 S0
  have tS0 : 0 ≤ t * S := mul_nonneg t0 S0
  have tS1 : t * S ≤ 1 * S := mul_le_mul_of_nonneg_right t1 S0
  have kX0 : 0.577 * 0.9999995 ≤ k * X := mul_le_mul k0 X0 (by norm_num) (by linarith)
  have kX1 : k * X ≤ 0.578 * 1 := mul_le_mul k1 X1 (by linarith) (by norm_num)
  have a0 := mul_le_mul_of_nonneg_right kX0 t0
  have a1 := mul_le_mul_of_nonneg_right kX1 t0
  rw [show k * t * X = k * X * t by ring]
  constructor <;> linarith

/-- The arithmetic of `hc2`. -/
theorem alg2 {t S X k l m : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (S0 : 0 ≤ S) (S3 : S ≤ 1 / 1000 * t) (X0 : 0.9999995 ≤ X) (X1 : X ≤ 1)
    (k0 : 0.577 ≤ k) (k1 : k ≤ 0.578) (l0 : 0.4443 ≤ l) (l1 : l ≤ 0.4447) (m0 : 0 ≤ m) (m1 : m ≤ 0.172) :
    0.4442 * t - 0.5003 * t ^ 2 ≤ (-(t ^ 2 * X) + m * S + 2 * l * t * X - k * t ^ 2 * S) / 2 ∧
      (-(t ^ 2 * X) + m * S + 2 * l * t * X - k * t ^ 2 * S) / 2 ≤ 0.4449 * t - 0.4999 * t ^ 2 := by
  have tt : 0 ≤ t ^ 2 := sq_nonneg t
  have mS0 : 0 ≤ m * S := mul_nonneg m0 S0
  have mS1 : m * S ≤ 0.172 * S := mul_le_mul_of_nonneg_right m1 S0
  have lX0 : 0.4443 * 0.9999995 ≤ l * X := mul_le_mul l0 X0 (by norm_num) (by linarith)
  have lX1 : l * X ≤ 0.4447 * 1 := mul_le_mul l1 X1 (by linarith) (by norm_num)
  have a0 := mul_le_mul_of_nonneg_right lX0 t0
  have a1 := mul_le_mul_of_nonneg_right lX1 t0
  have b0 := mul_le_mul_of_nonneg_left X0 tt
  have b1 := mul_le_mul_of_nonneg_left X1 tt
  have kS0 : 0 ≤ k * S := mul_nonneg (by linarith) S0
  have kS1 : k * S ≤ 0.578 * (1 / 1000) := mul_le_mul k1 (by linarith) S0 (by norm_num)
  have d0 := mul_le_mul_of_nonneg_right kS0 tt
  have d1 := mul_le_mul_of_nonneg_right kS1 tt
  rw [show 2 * l * t * X = 2 * (l * X * t) by ring, show k * t ^ 2 * S = k * S * t ^ 2 by ring]
  constructor <;> linarith

theorem rate_bounds {s t : ℝ} (hs : s ∈ Ip) (t0 : 0 ≤ t) (t1 : t ≤ 1) : (0.5 ≤ hc t s ∧ hc t s ≤ 0.5003) ∧
    (0.2879 * t ≤ hc1 t s ∧ hc1 t s ≤ 0.2893 * t) ∧
      0.4442 * t - 0.5003 * t ^ 2 ≤ hc2 t s ∧ hc2 t s ≤ 0.4449 * t - 0.4999 * t ^ 2 := by
  obtain ⟨k0, k1, l0, l1, m0, m1⟩ := kap_bounds hs
  obtain ⟨s0, s1⟩ := hs
  have u0 : 0 ≤ s * t := mul_nonneg s0 t0
  have u1 : s * t ≤ 1 / 1000 * t := mul_le_mul_of_nonneg_right s1 t0
  have u2 : s * t ≤ 1 / 1000 := by linarith
  have hpi := Real.pi_gt_three
  have S0 : 0 ≤ Real.sin (s * t) := Real.sin_nonneg_of_nonneg_of_le_pi u0 (by linarith)
  have S1 : Real.sin (s * t) ≤ s * t := Real.sin_le u0
  have X1 : Real.cos (s * t) ≤ 1 := Real.cos_le_one _
  have X2 := Real.one_sub_sq_div_two_le_cos (x := s * t)
  have u3 : (s * t) ^ 2 ≤ 1 / 1000 * (s * t) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right u2 u0
  have X0 : 0.9999995 ≤ Real.cos (s * t) := by linarith
  have S2 : 0.99 * (s * t) ≤ Real.sin (s * t) := by
    rcases u0.eq_or_lt with h | h
    · rw [← h]
      simp
    · have h1 := Real.sin_gt_sub_cube h
      have h3 : (s * t) ^ 3 ≤ 1 / 100 * (s * t) := by
        calc (s * t) ^ 3 = (s * t) ^ 2 * (s * t) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) u0
      linarith
  have S3 : Real.sin (s * t) ≤ 1 / 1000 * t := S1.trans u1
  refine ⟨?_, alg1 t0 t1 S0 S3 X0 X1 k0 k1 l0 l1, alg2 t0 t1 S0 S3 X0 X1 k0 k1 l0 l1 m0 m1⟩
  have kS0 : 0.577 * Real.sin (s * t) ≤ kap s * Real.sin (s * t) := mul_le_mul_of_nonneg_right k0 S0
  have kS1 : kap s * Real.sin (s * t) ≤ 0.578 * Real.sin (s * t) := mul_le_mul_of_nonneg_right k1 S0
  rw [hc]
  constructor <;> linarith

theorem hc_lt_one {s t : ℝ} (hs : s ∈ Ip) (t0 : 0 ≤ t) (t1 : t ≤ 1) : |hc t s| < 1 := by
  obtain ⟨⟨h0, h1⟩, -⟩ := rate_bounds hs t0 t1
  rw [abs_lt]
  constructor <;> linarith

/-- The derivatives of `B = arccos (hc t s)`. -/
theorem arc_bounds {s t : ℝ} (hs : s ∈ Ip) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (-(hc1 t s / √(1 - hc t s ^ 2))) ^ 2 ≤ 0.1117 * t ^ 2 ∧
      |-((hc2 t s + hc t s * (hc1 t s ^ 2 / (1 - hc t s ^ 2))) / √(1 - hc t s ^ 2))| ≤ 0.52 * t - 0.51 * t ^ 2 + 0.002 := by
  obtain ⟨⟨c0, c1⟩, ⟨d0, d1⟩, e0, e1⟩ := rate_bounds hs t0 t1
  generalize hc t s = c at *
  generalize hc1 t s = d at *
  generalize hc2 t s = f at *
  have q0 : 0.7496 ≤ 1 - c ^ 2 := by nlinarith
  have q1 : 1 - c ^ 2 ≤ 0.75 := by nlinarith
  have q : 0 < 1 - c ^ 2 := by linarith
  have r0 : 0.8657 ≤ √(1 - c ^ 2) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have tt1 : t ^ 2 ≤ t := by nlinarith
  have dd1 : d ^ 2 ≤ (0.2893 * t) ^ 2 := pow_le_pow_left₀ (le_trans (by positivity) d0) d1 2
  have dd0 : (0.2879 * t) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) d0 2
  have b1 : d ^ 2 / (1 - c ^ 2) ≤ 0.1117 * t ^ 2 := by
    rw [div_le_iff₀ q]
    nlinarith [sq_nonneg t]
  have b0 : 0.1105 * t ^ 2 ≤ d ^ 2 / (1 - c ^ 2) := by
    rw [le_div_iff₀ q]
    nlinarith [sq_nonneg t]
  constructor
  · rw [neg_sq, div_pow, Real.sq_sqrt q.le]
    exact b1
  · generalize d ^ 2 / (1 - c ^ 2) = b at *
    generalize √(1 - c ^ 2) = r at *
    have hr : 0 < r := by linarith
    have tt := sq_nonneg t
    have hb : 0 ≤ b := le_trans (by positivity) b0
    have cb1 : c * b ≤ 0.5003 * (0.1117 * t ^ 2) := mul_le_mul c1 b1 hb (by norm_num)
    have cb0 : 0.5 * (0.1105 * t ^ 2) ≤ c * b := mul_le_mul c0 b0 (by positivity) (by linarith)
    have hT : 0 ≤ 0.52 * t - 0.51 * t ^ 2 + 0.002 := by linarith
    rw [abs_neg, abs_div, abs_of_pos hr, div_le_iff₀ hr]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left r0 hT)
    rw [abs_le]
    constructor <;> linarith

end

end E99Hoop.Sound.TipH
