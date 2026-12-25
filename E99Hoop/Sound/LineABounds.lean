module

public import E99Hoop.Sound.Arc

@[expose] public section

/-!
# The a-lines: half lengths, their derivatives, monotone bounds (push HSOUND, helper LINEA)

`cert/CERT_READY.md`, 5 and 7. With `R = circR a`, `b` and `s = b₁ + b₂` fixed:

* `cS b a = R·sin(a + b)`, a short side's half length; `cS_path`: derivatives `-cH b a`, `cK b a`;
* `cL s a = cos(a + s) + R·sin s = R·sin(2a + s)`, half of the longest side; `cL_path`: derivatives `cP s a`, `cQ s a`;
* `cS_le`, `cH_le`, `cK_le`, `cL_le`, `cP_le`, `cQ_le`: the bounds used in `boundA`.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert

namespace E99Hoop.Sound.LineAH

noncomputable section

/-- Half of a short side. -/
def cS (b a : ℝ) : ℝ := circR a * Real.sin (a + b)
/-- `-(cS b)'`. -/
def cH (b a : ℝ) : ℝ := 2 * circR a ^ 2 * Real.sin b
/-- `(cS b)''`. -/
def cK (b a : ℝ) : ℝ := 8 * circR a ^ 3 * Real.cos a * Real.sin b
/-- Half of the longest side. -/
def cL (s a : ℝ) : ℝ := Real.cos (s + 1 * a) + Real.sin s * circR a
/-- `(cL s)'`. -/
def cP (s a : ℝ) : ℝ := -Real.sin (a + s) - 2 * circR a ^ 2 * Real.cos a * Real.sin s
/-- `(cL s)''`. -/
def cQ (s a : ℝ) : ℝ := -Real.cos (a + s) + 4 * circR a ^ 3 * (1 + Real.cos a ^ 2) * Real.sin s

theorem circR_mul {a : ℝ} (h : 0 < Real.sin a) : 2 * circR a * Real.sin a = 1 := by
  rw [circR]
  field_simp

theorem circR_pos {a : ℝ} (h : 0 < Real.sin a) : 0 < circR a := by
  rw [circR]
  positivity

/- ### Paths -/

theorem circR_path {I : Set ℝ} (hI : ∀ a ∈ I, 0 < Real.sin a) :
    Path2 I circR (fun a : ℝ => -(2 * circR a ^ 2 * Real.cos a)) (fun a : ℝ => 4 * circR a ^ 3 * (1 + Real.cos a ^ 2)) := by
  have h1 : ∀ a ∈ I, HasDerivAt circR (-(2 * circR a ^ 2 * Real.cos a)) a := by
    intro a ha
    have hs := hI a ha
    have h := (hasDerivAt_const a (1 : ℝ)).div ((Real.hasDerivAt_sin a).const_mul 2) (by positivity : 2 * Real.sin a ≠ 0)
    refine HasDerivAt.congr_deriv (f := circR) h ?_
    rw [circR]
    field_simp
    ring
  refine ⟨h1, fun a ha => ?_⟩
  have h := (((((h1 a ha).pow 2).const_mul 2).mul (Real.hasDerivAt_cos a))).neg
  refine HasDerivAt.congr_deriv (f := fun a : ℝ => -(2 * circR a ^ 2 * Real.cos a)) h ?_
  have e1 := circR_mul (hI a ha)
  have e2 := Real.sin_sq_add_cos_sq a
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
  linear_combination (-(2 * circR a ^ 2 * Real.sin a)) * e1 + (4 * circR a ^ 3) * e2

theorem cS_path (b : ℝ) {I : Set ℝ} (hI : ∀ a ∈ I, 0 < Real.sin a) :
    Path2 I (cS b) (fun a : ℝ => -cH b a) (cK b) := by
  have hR := circR_path hI
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h := (hR.d1 a ha).mul (((hasDerivAt_id a).add_const b).sin)
    refine HasDerivAt.congr_deriv (f := cS b) h ?_
    have e1 := circR_mul (hI a ha)
    have e2 := Real.sin_sq_add_cos_sq a
    simp only [cH, id, Real.sin_add, Real.cos_add]
    linear_combination (-(Real.cos b * Real.cos a * circR a) + Real.sin b * circR a * Real.sin a) * e1 -
      (2 * circR a ^ 2 * Real.sin b) * e2
  · have h := ((((hR.d1 a ha).pow 2).const_mul 2).mul_const (Real.sin b)).neg
    refine HasDerivAt.congr_deriv (f := fun a : ℝ => -cH b a) h ?_
    simp only [cK, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring

theorem cL_path (s : ℝ) {I : Set ℝ} (hI : ∀ a ∈ I, 0 < Real.sin a) : Path2 I (cL s) (cP s) (cQ s) := by
  have h := (Path2.cos (Path2.lin (I := I) s 1)).add ((circR_path hI).const_smul (Real.sin s))
  refine (h.congr' fun a => ?_).congr_deriv (fun a => ?_) fun a => ?_
  · simp only [cL, smul_eq_mul]
  · simp only [cP, smul_eq_mul, one_mul, add_comm s a]
    ring
  · simp only [cQ, smul_eq_mul, one_mul, add_comm s a]
    ring

theorem cL_eq (s : ℝ) {a : ℝ} (h : 0 < Real.sin a) : cL s a = circR a * Real.sin (2 * a + s) := by
  have e1 := circR_mul h
  rw [cL, one_mul, show 2 * a + s = a + (s + a) by ring, Real.sin_add a, Real.sin_add s, Real.cos_add s]
  linear_combination (-(Real.cos s * Real.cos a) + Real.sin s * Real.sin a) * e1 - (circR a * Real.sin s) * Real.sin_sq_add_cos_sq a

/-- `cS b a = cos b/2 + R·cos a·sin b`. -/
theorem cS_eq (b : ℝ) {a : ℝ} (h : 0 < Real.sin a) : cS b a = Real.cos b / 2 + circR a * Real.cos a * Real.sin b := by
  have e1 := circR_mul h
  rw [cS, Real.sin_add]
  linear_combination (Real.cos b / 2) * e1

/- ### Monotone bounds -/

theorem sin_mono {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) (h1 : y ≤ π / 2) : Real.sin x ≤ Real.sin y :=
  Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h1 h

/-- `0 < sin a`, `0 ≤ cos a ≤ cos a₀` and `R(a) ≤ R(a₀) ≤ 1` for `30° ≤ a₀ ≤ a ≤ 60°`. -/
theorem base {a₀ a : ℝ} (h0 : π / 6 ≤ a₀) (h : a₀ ≤ a) (h1 : a ≤ π / 3) :
    0 < Real.sin a ∧ 0 ≤ Real.cos a ∧ Real.cos a ≤ Real.cos a₀ ∧ 0 < circR a ∧ circR a ≤ circR a₀ ∧ circR a₀ ≤ 1 := by
  have hpi := Real.pi_pos
  have s0 : 1 / 2 ≤ Real.sin a₀ := by
    rw [← Real.sin_pi_div_six]
    exact sin_mono (by linarith) h0 (by linarith)
  have s1 : Real.sin a₀ ≤ Real.sin a := sin_mono (by linarith) h (by linarith)
  have s2 : 0 < Real.sin a := by linarith
  refine ⟨s2, Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩, Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h,
    circR_pos s2, ?_, ?_⟩
  · rw [circR, circR]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · rw [circR, div_le_one (by linarith)]
    linarith

section Short

variable {a₀ a b u : ℝ} (h0 : π / 6 ≤ a₀) (h : a₀ ≤ a) (h1 : a ≤ π / 3) (hb : 0 ≤ b) (hu : b ≤ u) (hau : a₀ + u < π / 2)

include h0 h h1 hb hu hau

theorem cS_le : 0 ≤ cS b a ∧ cS b a ≤ circR a₀ * Real.sin (a₀ + u) := by
  have hpi := Real.pi_pos
  obtain ⟨s, c, cc, r, rr, -⟩ := base h0 h h1
  obtain ⟨s', -, -, r', -, -⟩ := base h0 le_rfl (h.trans h1)
  have sb : 0 ≤ Real.sin b := Real.sin_nonneg_of_nonneg_of_le_pi hb (by linarith)
  constructor
  · rw [cS]
    exact mul_nonneg r.le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  · have e1 : cS b a ≤ cS b a₀ := by
      rw [cS_eq b s, cS_eq b s']
      gcongr
    refine e1.trans ?_
    rw [cS]
    exact mul_le_mul_of_nonneg_left (sin_mono (by linarith) (by linarith) hau.le) r'.le

theorem cS_lt : 0 < 1 - (circR a₀ * Real.sin (a₀ + u)) ^ 2 := by
  have hpi := Real.pi_pos
  obtain ⟨-, -, -, r, -, r1⟩ := base h0 le_rfl (h.trans h1)
  have h2 : Real.sin (a₀ + u) < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl hau
  have h3 : 0 ≤ Real.sin (a₀ + u) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h4 : circR a₀ * Real.sin (a₀ + u) < 1 := lt_of_le_of_lt (mul_le_of_le_one_left h3 r1) h2
  have h5 : 0 ≤ circR a₀ * Real.sin (a₀ + u) := mul_nonneg r.le h3
  nlinarith

theorem cH_le : 0 ≤ cH b a ∧ cH b a ≤ 2 * circR a₀ ^ 2 * Real.sin u := by
  have hpi := Real.pi_pos
  obtain ⟨s, c, cc, r, rr, -⟩ := base h0 h h1
  have sb : 0 ≤ Real.sin b := Real.sin_nonneg_of_nonneg_of_le_pi hb (by linarith)
  have su : Real.sin b ≤ Real.sin u := sin_mono hb hu (by linarith)
  rw [cH]
  exact ⟨by positivity, by gcongr⟩

theorem cK_le : 0 ≤ cK b a ∧ cK b a ≤ 8 * circR a₀ ^ 3 * Real.cos a₀ * Real.sin u := by
  have hpi := Real.pi_pos
  obtain ⟨s, c, cc, r, rr, -⟩ := base h0 h h1
  have sb : 0 ≤ Real.sin b := Real.sin_nonneg_of_nonneg_of_le_pi hb (by linarith)
  have su : Real.sin b ≤ Real.sin u := sin_mono hb hu (by linarith)
  have c0 : 0 ≤ Real.cos a₀ := c.trans cc
  have r0 : 0 ≤ circR a₀ := r.le.trans rr
  rw [cK]
  exact ⟨by positivity, by gcongr⟩

end Short

section Long

variable {a₀ a₁ a s s₀ s₁ : ℝ} (h0 : π / 6 ≤ a₀) (h : a₀ ≤ a) (h1 : a ≤ a₁) (hs : 0 ≤ s₀) (hs0 : s₀ ≤ s) (hs1 : s ≤ s₁)
  (h3 : 3 * a₁ + s₁ ≤ π)

include h0 h h1 hs hs0 hs1 h3

theorem cL_le : cL s a ≤ circR a₀ * (if 2 * a₀ + s₀ ≤ π / 2 ∧ π / 2 ≤ 2 * a₀ + s₁ then 1 else
    max (Real.sin (2 * a₀ + s₀)) (Real.sin (2 * a₀ + s₁))) := by
  have hpi := Real.pi_pos
  obtain ⟨p, c, cc, r, rr, -⟩ := base h0 h (by linarith)
  obtain ⟨p', -, -, r', -, -⟩ := base h0 le_rfl (by linarith)
  have ss : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have e1 : cL s a ≤ cL s a₀ := by
    rw [cL, cL]
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ s + 1 * a₀) (by linarith : s + 1 * a ≤ π) (by linarith)
    gcongr
  refine e1.trans ?_
  rw [cL_eq s p']
  refine mul_le_mul_of_nonneg_left ?_ r'.le
  split_ifs with hc
  · exact Real.sin_le_one _
  · rcases le_total (2 * a₀ + s₁) (π / 2) with h4 | h4
    · exact (sin_mono (by linarith) (by linarith) h4).trans (le_max_right _ _)
    · have h5 : π / 2 ≤ 2 * a₀ + s₀ := by
        by_contra h6
        exact hc ⟨(not_le.1 h6).le, h4⟩
      refine le_trans ?_ (le_max_left _ _)
      rw [← Real.sin_pi_sub (2 * a₀ + s), ← Real.sin_pi_sub (2 * a₀ + s₀)]
      exact sin_mono (by linarith) (by linarith) (by linarith)

theorem cP_le : |cP s a| ≤ (if a₁ + s₁ ≤ π / 2 then Real.sin (a₁ + s₁) else 1) +
    2 * circR a₀ ^ 2 * Real.cos a₀ * Real.sin (min s₁ (π / 2)) := by
  have hpi := Real.pi_pos
  obtain ⟨p, c, cc, r, rr, -⟩ := base h0 h (by linarith)
  have ss : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have c0 : 0 ≤ Real.cos a₀ := c.trans cc
  have ss1 : Real.sin s ≤ Real.sin (min s₁ (π / 2)) := sin_mono (by linarith) (le_min hs1 (by linarith)) (min_le_right _ _)
  have p1 : 0 ≤ Real.sin (a + s) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have p2 : Real.sin (a + s) ≤ if a₁ + s₁ ≤ π / 2 then Real.sin (a₁ + s₁) else 1 := by
    split_ifs with h4
    · exact sin_mono (by linarith) (by linarith) h4
    · exact Real.sin_le_one _
  have p3 : 2 * circR a ^ 2 * Real.cos a * Real.sin s ≤ 2 * circR a₀ ^ 2 * Real.cos a₀ * Real.sin (min s₁ (π / 2)) := by gcongr
  have p4 : 0 ≤ 2 * circR a ^ 2 * Real.cos a * Real.sin s := by positivity
  rw [cP, abs_le]
  constructor <;> linarith

theorem cQ_le : |cQ s a| ≤ max (Real.cos (a₀ + s₀))
    (4 * circR a₀ ^ 3 * (1 + Real.cos a₀ ^ 2) * Real.sin (min s₁ (π / 2)) - Real.cos (a₁ + s₁)) := by
  have hpi := Real.pi_pos
  obtain ⟨p, c, cc, r, rr, -⟩ := base h0 h (by linarith)
  have ss : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have c0 : 0 ≤ Real.cos a₀ := c.trans cc
  have ss1 : Real.sin s ≤ Real.sin (min s₁ (π / 2)) := sin_mono (by linarith) (le_min hs1 (by linarith)) (min_le_right _ _)
  have q1 : Real.cos (a + s) ≤ Real.cos (a₀ + s₀) := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have q2 : Real.cos (a₁ + s₁) ≤ Real.cos (a + s) := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have r0 : 0 ≤ circR a₀ := r.le.trans rr
  have q3 : 4 * circR a ^ 3 * (1 + Real.cos a ^ 2) * Real.sin s ≤
      4 * circR a₀ ^ 3 * (1 + Real.cos a₀ ^ 2) * Real.sin (min s₁ (π / 2)) := by gcongr
  have q4 : 0 ≤ 4 * circR a ^ 3 * (1 + Real.cos a ^ 2) * Real.sin s := by positivity
  rw [cQ, abs_le]
  constructor
  · have := le_max_left (Real.cos (a₀ + s₀)) (4 * circR a₀ ^ 3 * (1 + Real.cos a₀ ^ 2) * Real.sin (min s₁ (π / 2)) - Real.cos (a₁ + s₁))
    linarith
  · refine le_trans ?_ (le_max_right _ _)
    linarith

end Long

end

end E99Hoop.Sound.LineAH
