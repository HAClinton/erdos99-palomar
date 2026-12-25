module

public import Mathlib

@[expose] public section

/-!
# Cosine and sine against their Taylor sums, and Horner's scheme with rounding (push PAIRCERT, helper C)

`cos_taylor`, `sin_taylor`: the remainder is at most the first term left out. `HR`: the value of the scheme `a₀ - τ (a₁ - τ (a₂ - … ))` in real numbers.
`mI`: the rounded product `⌊(X Y + 2^(su-1))/2^su⌋` of the kernel; `hornerI`: the scheme with it.
-/

open Real

set_option autoImplicit false

namespace E99Hoop.PairCert.Tab

/-- A function is bounded by another one when its derivative is. -/
theorem abs_le_of_deriv {f f' g g' : ℝ → ℝ} (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hg : ∀ x : ℝ, HasDerivAt g (g' x) x) (f0 : f 0 = 0) (g0 : g 0 = 0)
    (h : ∀ x : ℝ, 0 ≤ x → |f' x| ≤ g' x) : ∀ x : ℝ, 0 ≤ x → |f x| ≤ g x := by
  intro x hx
  have h1 : MonotoneOn (fun t : ℝ => g t - f t) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t : ℝ => g' t - f' t) (convex_Ici 0)
    · exact fun t _ => ((hg t).sub (hf t)).continuousAt.continuousWithinAt
    · exact fun t _ => ((hg t).sub (hf t)).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have := (abs_le.1 (h t (le_of_lt ht))).2
      simp only [sub_nonneg]; exact this
  have h2 : MonotoneOn (fun t : ℝ => g t + f t) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t : ℝ => g' t + f' t) (convex_Ici 0)
    · exact fun t _ => ((hg t).add (hf t)).continuousAt.continuousWithinAt
    · exact fun t _ => ((hg t).add (hf t)).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have := (abs_le.1 (h t (le_of_lt ht))).1
      show 0 ≤ g' t + f' t
      linarith
  have k1 := h1 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  have k2 := h2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp only [f0, g0, sub_zero, add_zero] at k1 k2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `Σ_(j<n) (-1)^j x^(2j)/(2j)!` -/
noncomputable def cosT (n : ℕ) (x : ℝ) : ℝ := ∑ j ∈ Finset.range n, (-1) ^ j * (x ^ (2 * j) / (2 * j).factorial)
/-- `Σ_(j<n) (-1)^j x^(2j+1)/(2j+1)!` -/
noncomputable def sinT (n : ℕ) (x : ℝ) : ℝ := ∑ j ∈ Finset.range n, (-1) ^ j * (x ^ (2 * j + 1) / (2 * j + 1).factorial)

theorem hasDeriv_pow_fac (m : ℕ) (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ (m + 1) / ((m + 1).factorial : ℝ)) (x ^ m / (m.factorial : ℝ)) x := by
  have h := (hasDerivAt_pow (m + 1) x).div_const ((m + 1).factorial : ℝ)
  refine h.congr_deriv ?_
  have hm : (m.factorial : ℝ) ≠ 0 := by positivity
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.factorial_succ]
  push_cast
  field_simp

theorem hasDeriv_sinT (n : ℕ) (x : ℝ) : HasDerivAt (sinT n) (cosT n x) x := by
  unfold sinT cosT
  exact HasDerivAt.fun_sum fun j _ => (hasDeriv_pow_fac (2 * j) x).const_mul _

theorem cosT_succ (n : ℕ) (x : ℝ) : cosT (n + 1) x = 1 - ∑ j ∈ Finset.range n, (-1) ^ j * (x ^ (2 * j + 1 + 1) / (2 * j + 1 + 1).factorial) := by
  unfold cosT
  rw [Finset.sum_range_succ', sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, pow_succ]; ring

theorem hasDeriv_cosT (n : ℕ) (x : ℝ) : HasDerivAt (cosT (n + 1)) (-sinT n x) x := by
  have h : HasDerivAt (fun t : ℝ => 1 - ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * (t ^ (2 * j + 1 + 1) / (2 * j + 1 + 1).factorial)) (-sinT n x) x := by
    have h1 : HasDerivAt (fun t : ℝ => ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * (t ^ (2 * j + 1 + 1) / (2 * j + 1 + 1).factorial)) (sinT n x) x := by
      unfold sinT
      exact HasDerivAt.fun_sum fun j _ => (hasDeriv_pow_fac (2 * j + 1) x).const_mul _
    exact (h1.const_sub 1)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => cosT_succ n t)

theorem cosT_zero (n : ℕ) : cosT (n + 1) 0 = 1 := by rw [cosT_succ]; simp
theorem sinT_zero (n : ℕ) : sinT n 0 = 0 := by unfold sinT; simp

theorem taylor_nonneg (n : ℕ) : (∀ x : ℝ, 0 ≤ x → |Real.cos x - cosT n x| ≤ x ^ (2 * n) / (2 * n).factorial) ∧
    ∀ x : ℝ, 0 ≤ x → |Real.sin x - sinT n x| ≤ x ^ (2 * n + 1) / (2 * n + 1).factorial := by
  have step : ∀ n : ℕ, (∀ x : ℝ, 0 ≤ x → |Real.cos x - cosT n x| ≤ x ^ (2 * n) / (2 * n).factorial) →
      ∀ x : ℝ, 0 ≤ x → |Real.sin x - sinT n x| ≤ x ^ (2 * n + 1) / (2 * n + 1).factorial := by
    intro n hn
    exact abs_le_of_deriv (f' := fun x : ℝ => Real.cos x - cosT n x) (g' := fun x : ℝ => x ^ (2 * n) / (2 * n).factorial)
      (fun x => (Real.hasDerivAt_sin x).sub (hasDeriv_sinT n x)) (fun x => hasDeriv_pow_fac (2 * n) x) (by simp [sinT_zero]) (by simp) hn
  induction n with
  | zero =>
    have h0 : ∀ x : ℝ, 0 ≤ x → |Real.cos x - cosT 0 x| ≤ x ^ (2 * 0) / (2 * 0).factorial := by
      intro x _; simpa [cosT] using Real.abs_cos_le_one x
    exact ⟨h0, step 0 h0⟩
  | succ n ih =>
    have h1 : ∀ x : ℝ, 0 ≤ x → |Real.cos x - cosT (n + 1) x| ≤ x ^ (2 * (n + 1)) / (2 * (n + 1)).factorial := by
      refine abs_le_of_deriv (f' := fun x : ℝ => -Real.sin x - -sinT n x) (g' := fun x : ℝ => x ^ (2 * n + 1) / (2 * n + 1).factorial)
        (fun x => (Real.hasDerivAt_cos x).sub (hasDeriv_cosT n x)) (fun x => hasDeriv_pow_fac (2 * n + 1) x) (by simp [cosT_zero])
        (by simp) ?_
      intro x hx
      have := ih.2 x hx
      rwa [show -Real.sin x - -sinT n x = -(Real.sin x - sinT n x) by ring, abs_neg]
    exact ⟨h1, step (n + 1) h1⟩

theorem cos_taylor (n : ℕ) (x : ℝ) : |Real.cos x - cosT n x| ≤ |x| ^ (2 * n) / (2 * n).factorial := by
  have h := (taylor_nonneg n).1 |x| (abs_nonneg x)
  have e : cosT n |x| = cosT n x := by
    unfold cosT; refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_mul, pow_mul, sq_abs]
  rwa [Real.cos_abs, e] at h

theorem sinT_neg (n : ℕ) (x : ℝ) : sinT n (-x) = -sinT n x := by
  unfold sinT
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Odd.neg_pow ⟨j, rfl⟩]; ring

theorem sin_taylor (n : ℕ) (x : ℝ) : |Real.sin x - sinT n x| ≤ |x| ^ (2 * n + 1) / (2 * n + 1).factorial := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact (taylor_nonneg n).2 x h
  · have := (taylor_nonneg n).2 (-x) (by linarith)
    rw [Real.sin_neg, sinT_neg, show -Real.sin x - -sinT n x = -(Real.sin x - sinT n x) by ring, abs_neg] at this
    rwa [abs_of_nonpos h]

/- ### Horner's scheme -/

/-- `a_m - τ (a_(m+1) - τ (… a_(m+k)))` -/
noncomputable def HR (a : ℕ → ℝ) (τ : ℝ) : ℕ → ℕ → ℝ
  | 0, m => a m
  | k + 1, m => a m - τ * HR a τ k (m + 1)

theorem HR_bd {a : ℕ → ℝ} (ha : ∀ m : ℕ, a (m + 1) ≤ a m) (h0 : ∀ m : ℕ, 0 ≤ a m) {τ : ℝ} (t0 : 0 ≤ τ) (t1 : τ ≤ 1) (k : ℕ) :
    ∀ m : ℕ, 0 ≤ HR a τ k m ∧ HR a τ k m ≤ a m := by
  induction k with
  | zero => intro m; exact ⟨h0 m, le_rfl⟩
  | succ k ih =>
    intro m
    obtain ⟨h1, h2⟩ := ih (m + 1)
    have h3 := ha m
    have h4 : τ * HR a τ k (m + 1) ≤ HR a τ k (m + 1) := by nlinarith
    have h5 : 0 ≤ τ * HR a τ k (m + 1) := mul_nonneg t0 h1
    exact ⟨by simp only [HR]; linarith, by simp only [HR]; linarith⟩

theorem HR_sum (a : ℕ → ℝ) (τ : ℝ) (k : ℕ) : ∀ m : ℕ, HR a τ k m = ∑ j ∈ Finset.range (k + 1), (-1) ^ j * (τ ^ j * a (m + j)) := by
  induction k with
  | zero => intro m; simp [HR]
  | succ k ih =>
    intro m
    rw [Finset.sum_range_succ', HR, ih (m + 1), Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [show m + 1 + j = m + (j + 1) by ring, pow_succ, pow_succ]; ring
    · simp

theorem HR_cos (k : ℕ) (y : ℝ) : HR (fun m : ℕ => 1 / ((2 * m).factorial : ℝ)) (y ^ 2) k 0 = cosT (k + 1) y := by
  rw [HR_sum]; unfold cosT
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_mul, zero_add]; ring

theorem HR_sin (k : ℕ) (y : ℝ) : y * HR (fun m : ℕ => 1 / ((2 * m + 1).factorial : ℝ)) (y ^ 2) k 0 = sinT (k + 1) y := by
  rw [HR_sum, Finset.mul_sum]; unfold sinT
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_mul, zero_add, pow_succ]; ring

/-- The rounded product `⌊(X Y + 2^(su-1))/2^su⌋`. -/
def mI (su : ℕ) (X Y : ℤ) : ℤ := (X * Y + 2 ^ (su - 1)) / 2 ^ su

theorem floor_err (z : ℤ) {k : ℕ} (hk : 0 < k) : |(((z + 2 ^ (k - 1)) / 2 ^ k : ℤ) : ℝ) - (z : ℝ) / 2 ^ k| ≤ 1 / 2 := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hp : (0 : ℤ) < 2 ^ (r + 1) := by positivity
  have h1 := Int.emod_add_mul_ediv (z + 2 ^ r) (2 ^ (r + 1))
  have h2 := Int.emod_nonneg (z + 2 ^ r) hp.ne'
  have h3 := Int.emod_lt_of_pos (z + 2 ^ r) hp
  set q : ℤ := (z + 2 ^ r) / 2 ^ (r + 1)
  set s : ℤ := (z + 2 ^ r) % 2 ^ (r + 1)
  have hR : (0 : ℝ) < 2 ^ (r + 1) := by positivity
  have e1 : (s : ℝ) + 2 ^ (r + 1) * q = z + 2 ^ r := by exact_mod_cast h1
  have e2 : (0 : ℝ) ≤ s := by exact_mod_cast h2
  have e3 : (s : ℝ) < 2 ^ (r + 1) := by exact_mod_cast h3
  have e4 : (q : ℝ) - z / 2 ^ (r + 1) = (2 ^ r - s) / 2 ^ (r + 1) := by
    field_simp; linarith
  have e5 : (2 : ℝ) ^ (r + 1) = 2 * 2 ^ r := by ring
  rw [e4, abs_le]
  constructor
  · rw [le_div_iff₀ hR]; linarith
  · rw [div_le_iff₀ hR]; linarith

theorem mI_err {su : ℕ} (hs : 0 < su) (X Y : ℤ) : |(mI su X Y : ℝ) - (X : ℝ) * Y / 2 ^ su| ≤ 1 / 2 := by
  have := floor_err (X * Y) hs
  push_cast at this
  unfold mI; exact this

/-- Horner's scheme with rounded products. -/
def hornerI (su : ℕ) (T : ℤ) (l : List ℕ) (last : ℤ) : ℤ := l.foldr (fun (C : ℕ) (ih : ℤ) => (C : ℤ) - mI su T ih) last

/-- The error of the scheme: `(1.51 + η/2)/(1 - τ)`, when all coefficients after the first one are at most `η`. -/
theorem horner_err {a : ℕ → ℝ} (ha : ∀ m : ℕ, a (m + 1) ≤ a m) (h0 : ∀ m : ℕ, 0 ≤ a m) {su : ℕ} (hs : 24 ≤ su) {τ η E : ℝ} (t0 : 0 ≤ τ) (t1 : τ ≤ 83 / 100)
    (e1 : η ≤ 1) (hE : E * (1 - τ) = 151 / 100 + η / 2) {T last : ℤ} (hT : |(T : ℝ) - 2 ^ su * τ| ≤ 1 / 2) (l : List ℕ) :
    ∀ m : ℕ, a (m + 1) ≤ η → 0 ≤ η → (∀ j < l.length, |((l.getD j 0 : ℕ) : ℝ) - 2 ^ su * a (m + j)| ≤ 1) → |(last : ℝ) - 2 ^ su * a (m + l.length)| ≤ 1 →
      |(hornerI su T l last : ℝ) - 2 ^ su * HR a τ l.length m| ≤ E := by
  have hS : (2 : ℝ) ^ 24 ≤ 2 ^ su := pow_le_pow_right₀ (by norm_num) hs
  have hS0 : (0 : ℝ) < 2 ^ su := by positivity
  induction l with
  | nil =>
    intro m _ hη _ hl
    simp only [hornerI, List.foldr_nil, List.length_nil, HR, add_zero] at hl ⊢
    have : 1 ≤ E := by nlinarith
    linarith
  | cons C l ih =>
    intro m hm hη hc hl
    have i1 := ih (m + 1) (le_trans (ha (m + 1)) hm) hη
      (by
        intro j hj
        have := hc (j + 1) (by simpa using hj)
        rwa [List.getD_cons_succ, show m + (j + 1) = m + 1 + j by ring] at this)
      (by rwa [List.length_cons, show m + (l.length + 1) = m + 1 + l.length by ring] at hl)
    have c0 := hc 0 (by simp)
    rw [List.getD_cons_zero, add_zero] at c0
    obtain ⟨b1, b2⟩ := HR_bd ha h0 t0 (by linarith : τ ≤ 1) l.length (m + 1)
    have e : hornerI su T (C :: l) last = (C : ℤ) - mI su T (hornerI su T l last) := rfl
    rw [e, List.length_cons, HR]
    set h : ℤ := hornerI su T l last
    set H : ℝ := HR a τ l.length (m + 1)
    have r := mI_err (su := su) (by omega) T h
    push_cast
    -- `T h/S - S τ H = τ (h - S H) + (T - S τ) h/S`
    have E0 : 0 ≤ E := by nlinarith
    have E1 : E ≤ 13 := by nlinarith
    have hh : |(h : ℝ) / 2 ^ su| ≤ η + 1 / 1000000 := by
      rw [abs_div, abs_of_pos hS0, div_le_iff₀ hS0]
      have : |(h : ℝ)| ≤ |(h : ℝ) - 2 ^ su * H| + |2 ^ su * H| := by simpa using abs_add_le ((h : ℝ) - 2 ^ su * H) (2 ^ su * H)
      rw [abs_of_nonneg (mul_nonneg hS0.le b1)] at this
      have k1 : 2 ^ su * H ≤ 2 ^ su * η := mul_le_mul_of_nonneg_left (b2.trans hm) hS0.le
      have k2 : (13 : ℝ) ≤ 2 ^ su * (1 / 1000000) := by
        have : (13 : ℝ) ≤ 2 ^ 24 * (1 / 1000000) := by norm_num
        nlinarith
      nlinarith
    have k3 : (T : ℝ) * h / 2 ^ su - 2 ^ su * (τ * H) = τ * (h - 2 ^ su * H) + (T - 2 ^ su * τ) * (h / 2 ^ su) := by field_simp; ring
    have k4 : |τ * ((h : ℝ) - 2 ^ su * H)| ≤ τ * E := by rw [abs_mul, abs_of_nonneg t0]; exact mul_le_mul_of_nonneg_left i1 t0
    have k5 : |((T : ℝ) - 2 ^ su * τ) * (h / 2 ^ su)| ≤ 1 / 2 * (η + 1 / 1000000) := by
      rw [abs_mul]; exact mul_le_mul hT hh (abs_nonneg _) (by norm_num)
    have k6 : (C : ℝ) - (mI su T h : ℝ) - 2 ^ su * (a m - τ * H) =
        ((C : ℝ) - 2 ^ su * a m) - ((mI su T h : ℝ) - T * h / 2 ^ su) - (τ * (h - 2 ^ su * H) + (T - 2 ^ su * τ) * (h / 2 ^ su)) := by
      rw [← k3]; ring
    rw [k6]
    rw [abs_le] at c0 r k4 k5 ⊢
    constructor <;> nlinarith [c0.1, c0.2, r.1, r.2, k4.1, k4.2, k5.1, k5.2]

end E99Hoop.PairCert.Tab
