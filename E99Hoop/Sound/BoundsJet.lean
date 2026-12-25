module

public import E99Hoop.Sound.Step

@[expose] public section

/-!
# The derivatives of one wave (push HSOUND, helper BOUNDS)

`ph w t = π⟨k, e t⟩`, `sinP = sin ∘ ph`, `polP w t = 3cot 3t · sin(ph)` (`polK`). `iter_W`: a derivative of `wt w` by those of `polP` and of
`cos(nt)·sinP`, `sin(nt)·sinP`; `sinP_formulas`, `polP_formulas`: the orders 0 to 4 in closed form; `Apri`: a priori bounds for the orders up
to 7 of `sinP` and up to 6 of `polP` (at a maximum of `|polP^(j)|` the next derivative is 0, so the pole does no harm).
-/

set_option autoImplicit false

open scoped EuclideanGeometry
open Real E99Hoop.PairCert

namespace E99Hoop.Sound.Bounds

noncomputable section

/- ### Tools -/

theorem iter_ofReal {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (j : ℕ) :
    iteratedDeriv j (fun t : ℝ => ((f t : ℝ) : ℂ)) = fun t : ℝ => ((iteratedDeriv j f t : ℝ) : ℂ) := by
  induction j with
  | zero => simp only [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext t
    exact ((hf.differentiable_iteratedDeriv j (by exact_mod_cast WithTop.coe_lt_top _) t).hasDerivAt.ofReal_comp).deriv

theorem iter_sinN (n : ℝ) (j : ℕ) : iteratedDeriv j (fun t : ℝ => Real.sin (n * t)) = fun t : ℝ => n ^ j * Real.sin (n * t + j * (π / 2)) := by
  induction j with
  | zero => funext t; simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h1 : HasDerivAt (fun t : ℝ => n * t + j * (π / 2)) n t := by simpa using ((hasDerivAt_id t).const_mul n).add_const (j * (π / 2))
    rw [(h1.sin.const_mul (n ^ j)).deriv]
    push_cast
    rw [show n * t + ((j : ℝ) + 1) * (π / 2) = (n * t + j * (π / 2)) + π / 2 by ring, Real.sin_add_pi_div_two]
    ring

theorem iter_cosN (n : ℝ) (j : ℕ) : iteratedDeriv j (fun t : ℝ => Real.cos (n * t)) = fun t : ℝ => n ^ j * Real.cos (n * t + j * (π / 2)) := by
  induction j with
  | zero => funext t; simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h1 : HasDerivAt (fun t : ℝ => n * t + j * (π / 2)) n t := by simpa using ((hasDerivAt_id t).const_mul n).add_const (j * (π / 2))
    rw [(h1.cos.const_mul (n ^ j)).deriv]
    push_cast
    rw [show n * t + ((j : ℝ) + 1) * (π / 2) = (n * t + j * (π / 2)) + π / 2 by ring, Real.cos_add_pi_div_two]
    ring

theorem contDiff_sinN (n : ℝ) {m : WithTop ℕ∞} : ContDiff ℝ m fun t : ℝ => Real.sin (n * t) := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
theorem contDiff_cosN (n : ℝ) {m : WithTop ℕ∞} : ContDiff ℝ m fun t : ℝ => Real.cos (n * t) := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

theorem abs_iter_sinN (n : ℝ) (hn : 0 ≤ n) (j : ℕ) (t : ℝ) : |iteratedDeriv j (fun t : ℝ => Real.sin (n * t)) t| ≤ n ^ j := by
  rw [iter_sinN]
  simp only [abs_mul, abs_of_nonneg (pow_nonneg hn j)]
  exact mul_le_of_le_one_right (pow_nonneg hn j) (Real.abs_sin_le_one _)

theorem abs_iter_cosN (n : ℝ) (hn : 0 ≤ n) (j : ℕ) (t : ℝ) : |iteratedDeriv j (fun t : ℝ => Real.cos (n * t)) t| ≤ n ^ j := by
  rw [iter_cosN]
  simp only [abs_mul, abs_of_nonneg (pow_nonneg hn j)]
  exact mul_le_of_le_one_right (pow_nonneg hn j) (Real.abs_cos_le_one _)

/-- Leibniz with bounds. -/
theorem abs_iter_mul_le {f g : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (F G : ℕ → ℝ) (j : ℕ) (t : ℝ)
    (h1 : ∀ i ≤ j, |iteratedDeriv i f t| ≤ F i) (h2 : ∀ i ≤ j, |iteratedDeriv i g t| ≤ G i) :
    |iteratedDeriv j (fun x : ℝ => f x * g x) t| ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * F i * G (j - i) := by
  rw [iteratedDeriv_fun_mul (hf.of_le (by exact_mod_cast le_top)).contDiffAt (hg.of_le (by exact_mod_cast le_top)).contDiffAt]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [abs_mul, abs_mul, Nat.abs_cast]
  have h3 := h1 i hi'
  have h4 := h2 (j - i) (Nat.sub_le _ _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)) h4 (abs_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans h3))

/- ### The parts of a wave -/

variable (w : WaveCoef)

/-- `π⟨k, e t⟩` -/
def ph (t : ℝ) : ℝ := π * inner ℝ w.k (e t)
/-- `π⟨k, J(e t)⟩` -/
def ph1 (t : ℝ) : ℝ := π * inner ℝ w.k (J (e t))
def sinP (t : ℝ) : ℝ := Real.sin (ph w t)
def cosP (t : ℝ) : ℝ := Real.cos (ph w t)
def polP (t : ℝ) : ℝ := polK w.k (e t)

theorem ph_eq (t : ℝ) : ph w t = (w.p : ℝ) * (π * Real.cos t) + ((2 * w.q - w.p : ℤ) : ℝ) * (π * (1 / √3) * Real.sin t) := by
  rw [ph, inner_eq]
  simp [WaveCoef.k]
  ring

theorem ph1_eq (t : ℝ) : ph1 w t = ((2 * w.q - w.p : ℤ) : ℝ) * (π * (1 / √3) * Real.cos t) - (w.p : ℝ) * (π * Real.sin t) := by
  rw [ph1, inner_eq]
  simp [WaveCoef.k]
  ring

theorem hasDerivAt_ph (t : ℝ) : HasDerivAt (ph w) (ph1 w t) t := by
  have h : ph w = fun t : ℝ => (w.p : ℝ) * (π * Real.cos t) + ((2 * w.q - w.p : ℤ) : ℝ) * (π * (1 / √3) * Real.sin t) := funext (ph_eq w)
  rw [h, ph1_eq]
  refine ((((Real.hasDerivAt_cos t).const_mul π).const_mul _).add (((Real.hasDerivAt_sin t).const_mul _).const_mul _)).congr_deriv ?_
  ring

theorem hasDerivAt_ph1 (t : ℝ) : HasDerivAt (ph1 w) (-ph w t) t := by
  have h : ph1 w = fun t : ℝ => ((2 * w.q - w.p : ℤ) : ℝ) * (π * (1 / √3) * Real.cos t) - (w.p : ℝ) * (π * Real.sin t) := funext (ph1_eq w)
  rw [h, ph_eq]
  refine ((((Real.hasDerivAt_cos t).const_mul _).const_mul _).sub (((Real.hasDerivAt_sin t).const_mul π).const_mul _)).congr_deriv ?_
  ring

theorem ph1_add (t : ℝ) : ph1 w (t + π / 2) = -ph w t := by
  rw [ph1_eq, ph_eq, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  ring

theorem iter_ph1 (j : ℕ) : iteratedDeriv j (ph1 w) = fun t : ℝ => ph1 w (t + j * (π / 2)) := by
  induction j with
  | zero => funext t; simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h1 := (hasDerivAt_ph1 w (t + j * (π / 2))).comp_add_const t (j * (π / 2))
    rw [h1.deriv, ← ph1_add]
    push_cast
    congr 1
    ring

theorem norm_J_e (t : ℝ) : ‖J (e t)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq]
  simp

theorem abs_ph_le (t : ℝ) : |ph w t| ≤ π * ‖w.k‖ := by
  rw [ph, abs_mul, abs_of_pos Real.pi_pos]
  have := abs_real_inner_le_norm w.k (e t)
  rw [norm_e, mul_one] at this
  exact mul_le_mul_of_nonneg_left this Real.pi_pos.le

theorem abs_ph1_le (t : ℝ) : |ph1 w t| ≤ π * ‖w.k‖ := by
  rw [ph1, abs_mul, abs_of_pos Real.pi_pos]
  have := abs_real_inner_le_norm w.k (J (e t))
  rw [norm_J_e, mul_one] at this
  exact mul_le_mul_of_nonneg_left this Real.pi_pos.le

theorem contDiff_ph {m : WithTop ℕ∞} : ContDiff ℝ m (ph w) := contDiff_const.mul (contDiff_const.inner ℝ contDiff_e)
theorem contDiff_ph1 {m : WithTop ℕ∞} : ContDiff ℝ m (ph1 w) := by
  have h : ph1 w = fun t : ℝ => ((2 * w.q - w.p : ℤ) : ℝ) * (π * (1 / √3) * Real.cos t) - (w.p : ℝ) * (π * Real.sin t) := funext (ph1_eq w)
  rw [h]
  exact (contDiff_const.mul (contDiff_const.mul Real.contDiff_cos)).sub (contDiff_const.mul (contDiff_const.mul Real.contDiff_sin))
theorem contDiff_sinP {m : WithTop ℕ∞} : ContDiff ℝ m (sinP w) := Real.contDiff_sin.comp (contDiff_ph w)
theorem contDiff_cosP {m : WithTop ℕ∞} : ContDiff ℝ m (cosP w) := Real.contDiff_cos.comp (contDiff_ph w)
theorem contDiff_polP {m : WithTop ℕ∞} : ContDiff ℝ m (polP w) := (contDiff_polK w.k).comp contDiff_e

theorem deriv_sinP : deriv (sinP w) = fun t : ℝ => ph1 w t * cosP w t := by
  funext t
  rw [show sinP w = fun t : ℝ => Real.sin (ph w t) from rfl, (hasDerivAt_ph w t).sin.deriv, cosP]
  ring

theorem deriv_cosP : deriv (cosP w) = fun t : ℝ => ph1 w t * -sinP w t := by
  funext t
  rw [show cosP w = fun t : ℝ => Real.cos (ph w t) from rfl, (hasDerivAt_ph w t).cos.deriv, sinP]
  ring

/-- The equation without a pole. -/
theorem polP_mul (t : ℝ) : Real.sin (3 * t) * polP w t = 3 * (Real.cos (3 * t) * sinP w t) := by
  by_cases h : Real.sin (3 * t) = 0
  · rw [h, sinP, ph, sin_pi_inner_row w.k_mem h]
    ring
  · rw [polP, polK_e w.k_mem h, sinP, ph]
    field_simp

/- ### A derivative of the wave -/

theorem wt_eq (t : ℝ) : wt w t = w.c * ((polP w t : ℝ) : ℂ) + ∑ l ∈ Finset.range w.deg,
    (w.α l * ((Real.cos (((6 * (l + 1) : ℕ) : ℝ) * t) * sinP w t : ℝ) : ℂ) + w.β l * ((Real.sin (((6 * (l + 1) : ℕ) : ℝ) * t) * sinP w t : ℝ) : ℂ)) := by
  rw [wt, WaveCoef.W, WaveCoef.trigU_e, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show Real.sin (π * inner ℝ w.k (e t)) = sinP w t from rfl]
  push_cast
  ring

theorem iter_W (j : ℕ) (t : ℝ) : iteratedDeriv j (wt w) t = w.c * ((iteratedDeriv j (polP w) t : ℝ) : ℂ) + ∑ l ∈ Finset.range w.deg,
    (w.α l * ((iteratedDeriv j (fun t : ℝ => Real.cos (((6 * (l + 1) : ℕ) : ℝ) * t) * sinP w t) t : ℝ) : ℂ) +
      w.β l * ((iteratedDeriv j (fun t : ℝ => Real.sin (((6 * (l + 1) : ℕ) : ℝ) * t) * sinP w t) t : ℝ) : ℂ)) := by
  have hr : ∀ {f : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → ∀ {m : WithTop ℕ∞}, m ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) → ContDiff ℝ m fun t : ℝ => ((f t : ℝ) : ℂ) :=
    fun hf m hm => contDiff_ofReal'.comp (hf.of_le hm)
  have hj : ((j : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hc : ∀ l : ℕ, ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ => Real.cos (((6 * (l + 1) : ℕ) : ℝ) * t) * sinP w t := fun l =>
    (contDiff_cosN _).mul (contDiff_sinP w)
  have hs : ∀ l : ℕ, ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ => Real.sin (((6 * (l + 1) : ℕ) : ℝ) * t) * sinP w t := fun l =>
    (contDiff_sinN _).mul (contDiff_sinP w)
  have hP : ContDiff ℝ (⊤ : ℕ∞) (polP w) := contDiff_polP w
  rw [show wt w = _ from funext (wt_eq w)]
  rw [iteratedDeriv_fun_add (contDiff_const.mul (hr hP hj)).contDiffAt
    (ContDiff.sum fun l _ => (contDiff_const.mul (hr (hc l) hj)).add (contDiff_const.mul (hr (hs l) hj))).contDiffAt,
    iteratedDeriv_fun_sum fun l _ => ((contDiff_const.mul (hr (hc l) hj)).add (contDiff_const.mul (hr (hs l) hj))).contDiffAt,
    iteratedDeriv_const_mul_field, iter_ofReal hP]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [iteratedDeriv_fun_add (contDiff_const.mul (hr (hc l) hj)).contDiffAt (contDiff_const.mul (hr (hs l) hj)).contDiffAt,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iter_ofReal (hc l), iter_ofReal (hs l)]

/- ### A priori bounds -/

/-- `S j` will bound the derivatives of `sinP`, `P j` those of `polP`, for `π‖k‖ ≤ z`. -/
structure Apri (z : ℝ) (S P : ℕ → ℝ) : Prop where
  s0 : 1 ≤ S 0
  s1 : ∀ j < 7, ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * z * S (j - i) ≤ S (j + 1)
  p1 : ∀ j < 7, ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 ≤ 1 ∧
    3 * (∑ i ∈ Finset.range (j + 1 + 1), ((j + 1).choose i : ℝ) * 3 ^ i * S (j + 1 - i)) +
      ∑ i ∈ Finset.range j, ((j + 1).choose (i + 1 + 1) : ℝ) * 3 ^ (i + 1 + 1) * P (j + 1 - (i + 1 + 1)) ≤ 3 * (j + 1) * x * P j ∧
    3 * (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * 3 ^ i * S (j - i)) +
      ∑ i ∈ Finset.range j, (j.choose (i + 1) : ℝ) * 3 ^ (i + 1) * P (j - (i + 1)) ≤ y * P j

variable {w} {z : ℝ} {S P : ℕ → ℝ}

theorem Apri.sin_cos (h : Apri z S P) (hz : π * ‖w.k‖ ≤ z) (j : ℕ) (hj : j ≤ 7) :
    ∀ t : ℝ, |iteratedDeriv j (sinP w) t| ≤ S j ∧ |iteratedDeriv j (cosP w) t| ≤ S j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro t
    rcases j with _ | j
    · simp only [iteratedDeriv_zero]
      exact ⟨(Real.abs_sin_le_one _).trans h.s0, (Real.abs_cos_le_one _).trans h.s0⟩
    · have h1 : ∀ i ≤ j, |iteratedDeriv i (ph1 w) t| ≤ z := fun i _ => by
        rw [iter_ph1]
        exact (abs_ph1_le w _).trans hz
      rw [iteratedDeriv_succ', iteratedDeriv_succ', deriv_sinP, deriv_cosP]
      constructor
      · exact (abs_iter_mul_le (contDiff_ph1 w) (contDiff_cosP w) (fun _ => z) S j t h1 fun i hi =>
          (ih i (by omega) (by omega) t).2).trans (h.s1 j (by omega))
      · refine (abs_iter_mul_le (contDiff_ph1 w) (contDiff_sinP w).neg (fun _ => z) S j t h1 fun i hi => ?_).trans (h.s1 j (by omega))
        rw [iteratedDeriv_fun_neg, abs_neg]
        exact (ih i (by omega) (by omega) t).1

/-- The equation of `polP`, differentiated `n` times. -/
theorem polP_leibniz (w : WaveCoef) (n : ℕ) (t : ℝ) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedDeriv i (fun t : ℝ => Real.sin (3 * t)) t * iteratedDeriv (n - i) (polP w) t =
      3 * iteratedDeriv n (fun t : ℝ => Real.cos (3 * t) * sinP w t) t := by
  rw [← iteratedDeriv_fun_mul (contDiff_sinN 3).contDiffAt (contDiff_polP w).contDiffAt, ← iteratedDeriv_const_mul_field]
  congr 1
  funext x
  exact polP_mul w x

/-- A smooth function with period `2π` has a point where its modulus is greatest; the derivative vanishes there. -/
theorem exists_max {f : ℝ → ℝ} (hf : Continuous f) (hp : Function.Periodic f (2 * π)) :
    ∃ t₀ : ℝ, (∀ t : ℝ, |f t| ≤ |f t₀|) ∧ deriv f t₀ = 0 := by
  obtain ⟨t₀, -, h0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_isMaxOn ⟨0, by simp [Real.pi_pos.le]⟩ hf.abs.continuousOn
  have h1 : ∀ t : ℝ, |f t| ≤ |f t₀| := by
    intro t
    obtain ⟨y, hy, hty⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos t
    rw [hty]
    exact h0 (Set.Ico_subset_Icc_self hy)
  refine ⟨t₀, h1, ?_⟩
  rcases le_total 0 (f t₀) with h | h
  · refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun t => ?_)
    have := h1 t
    rw [abs_of_nonneg h] at this
    exact (le_abs_self _).trans this
  · refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun t => ?_)
    have := h1 t
    rw [abs_of_nonpos h] at this
    exact neg_le_neg_iff.1 ((neg_le_abs _).trans this)

theorem periodic_iter {f : ℝ → ℝ} {c : ℝ} (hp : Function.Periodic f c) (j : ℕ) : Function.Periodic (iteratedDeriv j f) c := by
  intro t
  have h : (fun x : ℝ => f (x + c)) = f := funext hp
  have h2 := congrFun (iteratedDeriv_comp_add_const j f c) t
  rw [h] at h2
  exact h2.symm

theorem periodic_polP (w : WaveCoef) : Function.Periodic (polP w) (2 * π) := by
  intro t
  have : e (t + 2 * π) = e t := by apply ext2 <;> simp
  rw [polP, polP, this]

theorem Apri.pol (h : Apri z S P) (hz : π * ‖w.k‖ ≤ z) (j : ℕ) (hj : j < 7) : ∀ t : ℝ, |iteratedDeriv j (polP w) t| ≤ P j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    obtain ⟨t₀, h1, h2⟩ := exists_max ((contDiff_polP w (m := (⊤ : ℕ∞))).continuous_iteratedDeriv j (by exact_mod_cast le_top))
      (periodic_iter (periodic_polP w) j)
    rw [← iteratedDeriv_succ] at h2
    intro t
    refine (h1 t).trans ?_
    obtain ⟨x, y, hx, hy, hxy, hX, hY⟩ := h.p1 j hj
    have hR : ∀ n ≤ 7, |iteratedDeriv n (fun t : ℝ => Real.cos (3 * t) * sinP w t) t₀| ≤
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * 3 ^ i * S (n - i) := fun n hn =>
      abs_iter_mul_le (contDiff_cosN 3) (contDiff_sinP w) (fun i => 3 ^ i) S n t₀ (fun i _ => abs_iter_cosN 3 (by norm_num) i t₀)
        fun i hi => (h.sin_cos hz i (hi.trans hn) t₀).1
    have key : |Real.cos (3 * t₀)| ≥ x ∨ |Real.sin (3 * t₀)| ≥ y := by
      by_contra hcon
      push Not at hcon
      have a1 := mul_self_lt_mul_self (abs_nonneg _) hcon.1
      have a2 := mul_self_lt_mul_self (abs_nonneg _) hcon.2
      rw [abs_mul_abs_self] at a1 a2
      nlinarith [Real.sin_sq_add_cos_sq (3 * t₀)]
    have hD : ∀ i : ℕ, |iteratedDeriv i (fun t : ℝ => Real.sin (3 * t)) t₀| ≤ 3 ^ i := fun i => abs_iter_sinN 3 (by norm_num) i t₀
    rcases key with hc | hs
    · have e1 := polP_leibniz w (j + 1) t₀
      rw [Finset.sum_range_succ', Finset.sum_range_succ'] at e1
      simp only [Nat.sub_zero, zero_add, Nat.add_sub_cancel, h2, mul_zero, add_zero, Nat.choose_one_right] at e1
      have e2 : iteratedDeriv 1 (fun t : ℝ => Real.sin (3 * t)) t₀ = 3 * Real.cos (3 * t₀) := by
        rw [iter_sinN]
        simp only [pow_one, Nat.cast_one, one_mul, Real.sin_add_pi_div_two]
      rw [e2] at e1
      set Z₁ := ∑ i ∈ Finset.range j, ((j + 1).choose (i + 1 + 1) : ℝ) * iteratedDeriv (i + 1 + 1) (fun t : ℝ => Real.sin (3 * t)) t₀ *
        iteratedDeriv (j + 1 - (i + 1 + 1)) (polP w) t₀ with hZ
      have hZ1 : |Z₁| ≤ ∑ i ∈ Finset.range j, ((j + 1).choose (i + 1 + 1) : ℝ) * 3 ^ (i + 1 + 1) * P (j + 1 - (i + 1 + 1)) := by
        rw [hZ]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        have hi' := Finset.mem_range.1 hi
        rw [abs_mul, abs_mul, Nat.abs_cast]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hD _) (Nat.cast_nonneg _)) (ih _ (by omega) (by omega) t₀) (abs_nonneg _) (by positivity)
      have e3 : ((j + 1 : ℕ) : ℝ) * (3 * Real.cos (3 * t₀)) * iteratedDeriv j (polP w) t₀ =
          3 * iteratedDeriv (j + 1) (fun t : ℝ => Real.cos (3 * t) * sinP w t) t₀ - Z₁ := by linarith
      have e4 : 3 * ((j : ℝ) + 1) * |Real.cos (3 * t₀)| * |iteratedDeriv j (polP w) t₀| ≤
          3 * (∑ i ∈ Finset.range (j + 1 + 1), ((j + 1).choose i : ℝ) * 3 ^ i * S (j + 1 - i)) +
            ∑ i ∈ Finset.range j, ((j + 1).choose (i + 1 + 1) : ℝ) * 3 ^ (i + 1 + 1) * P (j + 1 - (i + 1 + 1)) := by
        have e5 := congrArg abs e3
        rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at e5
        have e6 := abs_sub (3 * iteratedDeriv (j + 1) (fun t : ℝ => Real.cos (3 * t) * sinP w t) t₀) Z₁
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at e6
        have e7 := hR (j + 1) (by omega)
        push_cast at e5
        linarith
      have e8 : 3 * ((j : ℝ) + 1) * x * |iteratedDeriv j (polP w) t₀| ≤ 3 * ((j : ℝ) + 1) * |Real.cos (3 * t₀)| * |iteratedDeriv j (polP w) t₀| := by
        gcongr
      exact le_of_mul_le_mul_left ((e8.trans e4).trans hX) (by positivity)
    · have e1 := polP_leibniz w j t₀
      rw [Finset.sum_range_succ'] at e1
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero] at e1
      set Z₁ := ∑ i ∈ Finset.range j, (j.choose (i + 1) : ℝ) * iteratedDeriv (i + 1) (fun t : ℝ => Real.sin (3 * t)) t₀ *
        iteratedDeriv (j - (i + 1)) (polP w) t₀ with hZ
      have hZ1 : |Z₁| ≤ ∑ i ∈ Finset.range j, (j.choose (i + 1) : ℝ) * 3 ^ (i + 1) * P (j - (i + 1)) := by
        rw [hZ]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        have hi' := Finset.mem_range.1 hi
        rw [abs_mul, abs_mul, Nat.abs_cast]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hD _) (Nat.cast_nonneg _)) (ih _ (by omega) (by omega) t₀) (abs_nonneg _) (by positivity)
      have e3 : Real.sin (3 * t₀) * iteratedDeriv j (polP w) t₀ =
          3 * iteratedDeriv j (fun t : ℝ => Real.cos (3 * t) * sinP w t) t₀ - Z₁ := by linarith
      have e4 : |Real.sin (3 * t₀)| * |iteratedDeriv j (polP w) t₀| ≤ 3 * (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * 3 ^ i * S (j - i)) +
          ∑ i ∈ Finset.range j, (j.choose (i + 1) : ℝ) * 3 ^ (i + 1) * P (j - (i + 1)) := by
        have e5 := congrArg abs e3
        rw [abs_mul] at e5
        have e6 := abs_sub (3 * iteratedDeriv j (fun t : ℝ => Real.cos (3 * t) * sinP w t) t₀) Z₁
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at e6
        have e7 := hR j (by omega)
        linarith
      have e8 : y * |iteratedDeriv j (polP w) t₀| ≤ |Real.sin (3 * t₀)| * |iteratedDeriv j (polP w) t₀| := by gcongr
      exact le_of_mul_le_mul_left ((e8.trans e4).trans hY) hy

/-- **A priori bound of a derivative of the wave.** -/
theorem Apri.wave (h : Apri z S P) (hz : π * ‖w.k‖ ≤ z) (j : ℕ) (hj : j < 7) (t : ℝ) :
    ‖iteratedDeriv j (wt w) t‖ ≤ ‖w.c‖ * P j + ∑ l ∈ Finset.range w.deg, (‖w.α l‖ + ‖w.β l‖) *
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ((6 * (l + 1) : ℕ) : ℝ) ^ i * S (j - i) := by
  rw [iter_W]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)))
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.pol hz j hj t) (norm_nonneg _)
  · have hS : ∀ i ≤ j, |iteratedDeriv i (sinP w) t| ≤ S i := fun i hi => (h.sin_cos hz i (by omega) t).1
    have h1 := abs_iter_mul_le (contDiff_cosN ((6 * (l + 1) : ℕ) : ℝ)) (contDiff_sinP w) (fun i => ((6 * (l + 1) : ℕ) : ℝ) ^ i) S j t
      (fun i _ => abs_iter_cosN _ (Nat.cast_nonneg _) i t) hS
    have h2 := abs_iter_mul_le (contDiff_sinN ((6 * (l + 1) : ℕ) : ℝ)) (contDiff_sinP w) (fun i => ((6 * (l + 1) : ℕ) : ℝ) ^ i) S j t
      (fun i _ => abs_iter_sinN _ (Nat.cast_nonneg _) i t) hS
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))

end

end E99Hoop.Sound.Bounds
