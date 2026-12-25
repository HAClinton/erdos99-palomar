module

public import E99Hoop.Lattice.Statements

@[expose] public section

/-!
# One lattice on a clean disk: plane waves, 1 (tools; Lean push HD2, helper he)

Tools for the statement `PlaneWaves`:
- `ex x` is `exp(ix)`; its distance from 1 is at most `|x|`, and at least `|x|/2` when `|x| ≤ π`;
- the hexagon `HX r'` with `0.95 r ≤ r' ≤ r` has between `r²/5` and `6r²` nodes;
- `hyers_ulam`: a real function on `0, …, L` that is additive up to `μ` is within `3μ` of a linear one;
- `nearUnit`: in `NearConst`, for a function with values of modulus 1, the constant can be taken of modulus 1.
-/

open Real

namespace E99Hoop.Lat

noncomputable section

/- ### The unit circle -/

/-- `exp(ix)`. -/
def ex (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

theorem norm_ex (x : ℝ) : ‖ex x‖ = 1 := by
  rw [ex, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by
  rw [ex, ex, ex, ← Complex.exp_add]
  push_cast
  ring_nf

@[simp] theorem ex_zero : ex 0 = 1 := by simp [ex]

theorem ex_mul_neg (x : ℝ) : ex x * ex (-x) = 1 := by
  rw [← ex_add, add_neg_cancel, ex_zero]

theorem norm_ex_sub_one_le (x : ℝ) : ‖ex x - 1‖ ≤ |x| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)
  rwa [Real.norm_eq_abs] at h

theorem norm_ex_sub_ex (x y : ℝ) : ‖ex x - ex y‖ = ‖ex (x - y) - 1‖ := by
  have h : ex x - ex y = ex y * (ex (x - y) - 1) := by
    rw [mul_sub, ← ex_add, mul_one]
    ring_nf
  rw [h, norm_mul, norm_ex, one_mul]

theorem norm_ex_sub_ex_le (x y : ℝ) : ‖ex x - ex y‖ ≤ |x - y| := by
  rw [norm_ex_sub_ex]
  exact norm_ex_sub_one_le _

theorem abs_le_of_ex {x : ℝ} (hx : |x| ≤ π) : |x| ≤ 2 * ‖ex x - 1‖ := by
  have h1 : ‖ex x - 1‖ = ‖2 * Real.sin (x / 2)‖ := Complex.norm_exp_I_mul_ofReal_sub_one x
  have h2 : |x / 2| ≤ π / 2 := by
    rw [abs_div, abs_two]
    linarith
  have h3 := Real.mul_abs_le_abs_sin h2
  rw [h1, Real.norm_eq_abs, abs_mul, abs_two]
  rw [abs_div, abs_two] at h3
  have h4 : 1 / 2 ≤ 2 / π := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
    linarith [Real.pi_le_four]
  have h5 : 1 / 2 * (|x| / 2) ≤ 2 / π * (|x| / 2) := mul_le_mul_of_nonneg_right h4 (by positivity)
  linarith

theorem ex_arg {A : ℂ} (hA : ‖A‖ = 1) : ex (Complex.arg A) = A := by
  have h := Complex.norm_mul_exp_arg_mul_I A
  rw [hA, Complex.ofReal_one, one_mul, mul_comm] at h
  exact h

/-- Two products of two unit numbers. -/
theorem norm_mul_sub_mul {a b a' b' : ℂ} (hb : ‖b‖ ≤ 1) (ha' : ‖a'‖ ≤ 1) : ‖a * b - a' * b'‖ ≤ ‖a - a'‖ + ‖b - b'‖ := by
  have h : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h1 := mul_le_mul_of_nonneg_left hb (norm_nonneg (a - a'))
  have h2 := mul_le_mul_of_nonneg_right ha' (norm_nonneg (b - b'))
  linarith

theorem conj_mul_self {a : ℂ} (ha : ‖a‖ = 1) : (starRingEnd ℂ) a * a = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]
  norm_num

theorem norm_conj' (a : ℂ) : ‖(starRingEnd ℂ) a‖ = ‖a‖ := Complex.norm_conj a

theorem norm_conj_sub (a b : ℂ) : ‖(starRingEnd ℂ) a - (starRingEnd ℂ) b‖ = ‖a - b‖ := by
  rw [← map_sub, Complex.norm_conj]

/- ### Numbers of nodes -/

theorem card_low {r r' : ℝ} (hr : 0 ≤ r) (h : 95 / 100 * r ≤ r') : r ^ 2 / 5 ≤ ((HX r').card : ℝ) := by
  have h1 := le_card_HX (r := r') (by linarith)
  nlinarith

theorem card_up {r r' : ℝ} (hr : 1 ≤ r) (h : r' ≤ r) : ((HX r').card : ℝ) ≤ 6 * r ^ 2 := by
  refine le_trans ?_ (card_HX_le hr)
  exact_mod_cast Finset.card_le_card (HX_mono h)

/-- A number that is at most `f n` at all nodes is at most the mean of `f`. -/
theorem le_of_sum {r r' x B : ℝ} {f : G → ℝ} (hr : 0 < r) (h : 95 / 100 * r ≤ r') (hx : 0 ≤ x) (hf : ∀ n ∈ HX r', x ≤ f n)
    (hB : ∑ n ∈ HX r', f n ≤ B) : x ≤ 5 * (B / r ^ 2) := by
  have h1 : ((HX r').card : ℝ) * x ≤ ∑ n ∈ HX r', f n := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ hf
  have h2 := mul_le_mul_of_nonneg_right (card_low hr.le h) hx
  have h3 : 0 < r ^ 2 := by positivity
  rw [← mul_div_assoc, le_div_iff₀ h3]
  linarith

theorem sum_const_le {r r' x : ℝ} (hr : 1 ≤ r) (h : r' ≤ r) (hx : 0 ≤ x) : ∑ _n ∈ HX r', x ≤ 6 * r ^ 2 * x := by
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_up hr h) hx

/- ### Shifts -/

theorem ShiftLE.mono {a : G → ℂ} {r r' : ℝ} {j : Fin 3} {t : ℕ} {K K' : ℝ} (h : ShiftLE a r j t K) (hr : r' ≤ r) (hK : K ≤ K') :
    ShiftLE a r' j t K' := by
  refine le_trans ?_ (h.trans hK)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
  intro n hn
  rw [Finset.mem_filter] at hn ⊢
  exact ⟨HX_mono hr hn.1, HX_mono hr hn.2⟩

/-- The change under a shift, summed over translated nodes. -/
theorem ShiftLE.translate {a : G → ℂ} {r r' : ℝ} {j : Fin 3} {t : ℕ} {K : ℝ} (h : ShiftLE a r j t K) (v : G) (hv : r' + hN v ≤ r) :
    ∑ n ∈ (HX r').filter (fun n => n + t • E j ∈ HX r'), ‖a (n + v + t • E j) - a (n + v)‖ ≤ K := by
  refine le_trans ?_ h
  rw [← Finset.sum_image (s := (HX r').filter (fun n => n + t • E j ∈ HX r')) (g := fun n => n + v)
    (f := fun m => ‖a (m + t • E j) - a m‖) (fun _ _ _ _ hab => add_right_cancel hab)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
  intro n hn
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
  rw [Finset.mem_filter] at hm ⊢
  refine ⟨HX_mono hv (add_mem_HX hm.1 le_rfl), ?_⟩
  have h2 := HX_mono hv (add_mem_HX hm.2 (le_refl (hN v : ℝ)))
  rwa [add_right_comm] at h2

/-- The change under a shift, summed over a smaller hexagon from which the shift stays inside. -/
theorem ShiftLE.inner {a : G → ℂ} {r r' : ℝ} {j : Fin 3} {t : ℕ} {K : ℝ} (h : ShiftLE a r j t K) (hv : r' + 2 * t ≤ r) :
    ∑ n ∈ HX r', ‖a (n + t • E j) - a n‖ ≤ K := by
  refine le_trans ?_ h
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
  intro n hn
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  rw [Finset.mem_filter]
  exact ⟨HX_mono (by linarith) hn, HX_mono hv (add_smul_E_mem hn t j)⟩

theorem sum_shift_E {r r' : ℝ} {f : G → ℝ} (hf : ∀ n, 0 ≤ f n) (t : ℕ) (j : Fin 3) (h : r' + 2 * t ≤ r) :
    ∑ n ∈ HX r', f (n + t • E j) ≤ ∑ n ∈ HX r, f n := by
  refine sum_shift_le f hf _ ?_
  rw [hN_smul_E]
  push_cast
  exact h

/- ### The linear forms -/

theorem ell_add_smul (i j : Fin 3) (n : G) (t : ℕ) : ell i (n + t • E j) = ell i n + t * ell i (E j) := by
  fin_cases i <;> simp [ell] <;> ring

theorem ell_self (i : Fin 3) : ell i (E i) = 0 := by fin_cases i <;> rfl

theorem ell_succ (i : Fin 3) : ell i (E (i + 1)) = 1 := by fin_cases i <;> rfl

theorem ell_abs {r : ℝ} {n : G} (hr : 0 ≤ r) (hn : n ∈ HX r) (i : Fin 3) : |(ell i n : ℝ)| ≤ 2 * r := by
  obtain ⟨h1, h2⟩ := HX_coord hn
  rw [abs_le] at h1 h2 ⊢
  fin_cases i <;> simp only [ell, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> push_cast <;> constructor <;>
    linarith [h1.1, h1.2, h2.1, h2.2]

/- ### Nearly additive functions -/

/-- **Hyers and Ulam on `0, …, L`.** -/
theorem hyers_ulam {φ : ℕ → ℝ} {L : ℕ} {μ : ℝ} (hL : 0 < L)
    (h : ∀ s t, s + t ≤ L → |φ (s + t) - φ s - φ t| ≤ μ) : ∀ t ≤ L, |φ t - φ L / L * t| ≤ 3 * μ := by
  set ρ : ℕ → ℝ := fun t => φ t - φ L / L * t with hρ
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hρL : ρ L = 0 := by
    simp only [hρ]
    field_simp
    ring
  have hadd : ∀ s t, s + t ≤ L → |ρ (s + t) - ρ s - ρ t| ≤ μ := by
    intro s t hst
    have h1 : ρ (s + t) - ρ s - ρ t = φ (s + t) - φ s - φ t := by
      simp only [hρ]
      push_cast
      ring
    rw [h1]
    exact h s t hst
  obtain ⟨t₀, ht₀, hmax⟩ := Finset.exists_max_image (Finset.range (L + 1)) (fun t => |ρ t|) ⟨0, by simp⟩
  have hmax' : ∀ t ≤ L, |ρ t| ≤ |ρ t₀| := fun t ht => hmax t (Finset.mem_range.2 (Nat.lt_succ_of_le ht))
  have ht₀' : t₀ ≤ L := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht₀)
  have hμ : 0 ≤ μ := (abs_nonneg _).trans (hadd 0 0 (by simp))
  have hdouble : ∀ s, s + s ≤ L → 2 * |ρ s| ≤ |ρ t₀| + μ := by
    intro s hs
    have h1 := abs_le.1 (hadd s s hs)
    have h2 := abs_le.1 (hmax' _ hs)
    have h3 : |2 * ρ s| ≤ |ρ t₀| + μ := abs_le.2 ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩
    rwa [abs_mul, abs_two] at h3
  have hM : |ρ t₀| ≤ 3 * μ := by
    rcases le_or_gt (t₀ + t₀) L with h1 | h1
    · linarith [hdouble t₀ h1]
    · have h2 := hdouble (L - t₀) (by omega)
      have h3 := hadd t₀ (L - t₀) (by omega)
      rw [Nat.add_sub_cancel' ht₀', hρL] at h3
      have h4 : |ρ t₀| ≤ |ρ (L - t₀)| + μ := by
        have h5 : ρ t₀ = -(0 - ρ t₀ - ρ (L - t₀)) - ρ (L - t₀) := by ring
        have h6 := abs_sub (-(0 - ρ t₀ - ρ (L - t₀))) (ρ (L - t₀))
        rw [← h5, abs_neg] at h6
        linarith
      linarith
  exact fun t ht => (hmax' t ht).trans hM

/- ### Near constant, with a constant of modulus 1 -/

theorem zero_mem_HX {r : ℝ} (hr : 0 ≤ r) : (0 : G) ∈ HX r := by
  rw [mem_HX_iff]
  simp [hr]

theorem nearUnit (hNC : NearConst) {τ : ℝ} (hτ : 0 < τ) : ∃ C r₁ : ℝ, 0 ≤ C ∧ ∀ r ≥ r₁, ∀ (a : G → ℂ) (K : ℝ) (j k : Fin 3), 0 ≤ K → j ≠ k →
    (∀ n, ‖a n‖ = 1) → (∀ t : ℕ, (t : ℝ) ≤ τ * r → ShiftLE a r j t K) → (∀ t : ℕ, (t : ℝ) ≤ τ * r → ShiftLE a r k t K) →
    ∃ A : ℂ, ‖A‖ = 1 ∧ ∑ n ∈ HX (99 / 100 * r), ‖a n - A‖ ≤ C * K := by
  obtain ⟨C, r₁, hC, h⟩ := hNC τ hτ
  refine ⟨2 * C, max r₁ 0, by positivity, fun r hr a K j k hK hjk ha h1 h2 => ?_⟩
  obtain ⟨A, hA⟩ := h r ((le_max_left _ _).trans hr) a K j k hK hjk h1 h2
  have hr0 : 0 ≤ r := (le_max_right _ _).trans hr
  have hne : (HX (99 / 100 * r)).Nonempty := ⟨0, zero_mem_HX (by positivity)⟩
  obtain ⟨n₀, -, hmin⟩ := Finset.exists_min_image (HX (99 / 100 * r)) (fun n => ‖a n - A‖) hne
  refine ⟨a n₀, ha n₀, ?_⟩
  have h3 : ∑ n ∈ HX (99 / 100 * r), ‖a n - a n₀‖ ≤ ∑ n ∈ HX (99 / 100 * r), 2 * ‖a n - A‖ := by
    refine Finset.sum_le_sum fun n hn => ?_
    have h4 := norm_sub_le_norm_sub_add_norm_sub (a n) A (a n₀)
    have h5 := hmin n hn
    rw [norm_sub_rev A (a n₀)] at h4
    linarith
  rw [← Finset.mul_sum] at h3
  linarith

end

end E99Hoop.Lat
