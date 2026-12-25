module

public import E99Hoop.Lattice.Plane0

@[expose] public section

/-!
# One lattice on a clean disk: plane waves, 2 (Lean push HD2, helper he)

`planeWaves : NearConst → PlaneWaves`: three unit waves `u 0, u 1, u 2` on the hexagon of size `r` with product 1, the `i`-th changing by at most
`K` in all along the direction `E i`, and all near 1 in mean, are within `C·K` (sum over the hexagon of size `0.95 r`) of one family of plane waves
`c i·exp(iλ ell i n)` with `|c i| = 1`, `c 0·c 1·c 2 = 1`, `|λ| r ≤ 1/100`.

Steps:
- `ratio_const`: the ratio `u i (n + t E(i+1)) / u i n` hardly depends on `n`;
- `slope`: it is `exp(iλt)` up to a sum `C·K` (the stability of additive functions);
- `single`: `u i` is within `C·K` of one plane wave, of slope `λ_i`;
- `planeWaves`: as the product is 1 the three slopes agree up to `C·K/r³`.
-/

open Real

namespace E99Hoop.Lat

noncomputable section

/-- What the waves satisfy, with the bound `ε r²` for the two small sums. -/
structure Waves (u : Fin 3 → G → ℂ) (r K ε : ℝ) : Prop where
  K_nonneg : 0 ≤ K
  K_le : K ≤ ε * r ^ 2
  unit : ∀ i n, ‖u i n‖ = 1
  prod : ∀ n, u 0 n * u 1 n * u 2 n = 1
  shift : ∀ (i : Fin 3) (t : ℕ), ShiftLE (u i) r i t K
  mean : ∀ i, ∑ n ∈ HX r, ‖u i n - 1‖ ≤ ε * r ^ 2

/-- The ratio of the values at `n + t E(i+1)` and at `n`. -/
def rt (u : Fin 3 → G → ℂ) (i : Fin 3) (t : ℕ) (n : G) : ℂ := u i (n + t • E (i + 1)) * (starRingEnd ℂ) (u i n)

theorem Waves.prod_cyc {u : Fin 3 → G → ℂ} {r K ε : ℝ} (h : Waves u r K ε) (i : Fin 3) (n : G) : u i n * (u (i + 1) n * u (i + 2) n) = 1 := by
  have h1 := h.prod n
  fin_cases i
  · simpa [mul_assoc] using h1
  · change u 1 n * (u 2 n * u 0 n) = 1
    rw [← h1]
    ring
  · change u 2 n * (u 0 n * u 1 n) = 1
    rw [← h1]
    ring

/-- `u i` is the conjugate of the product of the other two. -/
theorem Waves.eq_conj {u : Fin 3 → G → ℂ} {r K ε : ℝ} (h : Waves u r K ε) (i : Fin 3) (n : G) :
    u i n = (starRingEnd ℂ) (u (i + 1) n) * (starRingEnd ℂ) (u (i + 2) n) := by
  have h1 := h.prod_cyc i n
  have h2 := conj_mul_self (h.unit (i + 1) n)
  have h3 := conj_mul_self (h.unit (i + 2) n)
  calc u i n = u i n * (((starRingEnd ℂ) (u (i + 1) n) * u (i + 1) n) * ((starRingEnd ℂ) (u (i + 2) n) * u (i + 2) n)) := by rw [h2, h3]; ring
    _ = (u i n * (u (i + 1) n * u (i + 2) n)) * ((starRingEnd ℂ) (u (i + 1) n) * (starRingEnd ℂ) (u (i + 2) n)) := by ring
    _ = _ := by rw [h1, one_mul]

theorem Waves.norm_rt {u : Fin 3 → G → ℂ} {r K ε : ℝ} (h : Waves u r K ε) (i : Fin 3) (t : ℕ) (n : G) : ‖rt u i t n‖ = 1 := by
  rw [rt, norm_mul, norm_conj', h.unit, h.unit, one_mul]

/-- The ratio hardly changes along `E i`. -/
theorem Waves.rt_shift_self {u : Fin 3 → G → ℂ} {r K ε : ℝ} (h : Waves u r K ε) (i : Fin 3) {t : ℕ} (ht : (t : ℝ) ≤ r / 200) (s : ℕ) :
    ShiftLE (rt u i t) (98 / 100 * r) i s (4 * K) := by
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h1 := (h.shift i s).translate (r' := 98 / 100 * r) (t • E (i + 1)) (by rw [hN_smul_E]; push_cast; linarith)
  have h2 : ShiftLE (u i) (98 / 100 * r) i s K := (h.shift i s).mono (by linarith) le_rfl
  have hK := h.K_nonneg
  calc ∑ n ∈ (HX (98 / 100 * r)).filter (fun n => n + s • E i ∈ HX (98 / 100 * r)), ‖rt u i t (n + s • E i) - rt u i t n‖
      ≤ ∑ n ∈ (HX (98 / 100 * r)).filter (fun n => n + s • E i ∈ HX (98 / 100 * r)),
          (‖u i (n + t • E (i + 1) + s • E i) - u i (n + t • E (i + 1))‖ + ‖u i (n + s • E i) - u i n‖) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [rt, rt, add_right_comm n (s • E i)]
        refine (norm_mul_sub_mul (by rw [norm_conj', h.unit]) (by rw [h.unit])).trans ?_
        rw [norm_conj_sub]
    _ ≤ K + K := by
        rw [Finset.sum_add_distrib]
        exact add_le_add h1 h2
    _ ≤ 4 * K := by linarith

/-- The ratio is near the conjugate ratio of `u (i+2)`. -/
theorem Waves.rt_near {u : Fin 3 → G → ℂ} {r K ε : ℝ} (h : Waves u r K ε) (i : Fin 3) (t : ℕ) (n : G) :
    ‖rt u i t n - (starRingEnd ℂ) (u (i + 2) (n + t • E (i + 1))) * u (i + 2) n‖ ≤ ‖u (i + 1) (n + t • E (i + 1)) - u (i + 1) n‖ := by
  set m := n + t • E (i + 1) with hm
  have h1 : rt u i t n = (starRingEnd ℂ) (u (i + 1) m) * u (i + 1) n * ((starRingEnd ℂ) (u (i + 2) m) * u (i + 2) n) := by
    rw [rt, ← hm, h.eq_conj i m, h.eq_conj i n, map_mul, Complex.conj_conj, Complex.conj_conj]
    ring
  have h2 : rt u i t n - (starRingEnd ℂ) (u (i + 2) m) * u (i + 2) n =
      ((starRingEnd ℂ) (u (i + 1) m) - (starRingEnd ℂ) (u (i + 1) n)) * u (i + 1) n * ((starRingEnd ℂ) (u (i + 2) m) * u (i + 2) n) := by
    rw [h1, sub_mul, conj_mul_self (h.unit (i + 1) n)]
    ring
  rw [h2, norm_mul, norm_mul, norm_mul, norm_conj', h.unit, h.unit, h.unit, norm_conj_sub]
  linarith

/-- The ratio hardly changes along `E (i+2)`. -/
theorem Waves.rt_shift_two {u : Fin 3 → G → ℂ} {r K ε : ℝ} (hr : 0 ≤ r) (h : Waves u r K ε) (i : Fin 3) {t : ℕ} (ht : (t : ℝ) ≤ r / 200) (s : ℕ) :
    ShiftLE (rt u i t) (98 / 100 * r) (i + 2) s (4 * K) := by
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  set F := (HX (98 / 100 * r)).filter (fun n => n + s • E (i + 2) ∈ HX (98 / 100 * r)) with hF
  set f : G → ℝ := fun n => ‖u (i + 1) (n + t • E (i + 1)) - u (i + 1) n‖ with hf
  have h1 := (h.shift (i + 2) s).translate (r' := 98 / 100 * r) (t • E (i + 1)) (by rw [hN_smul_E]; push_cast; linarith)
  have h2 : ShiftLE (u (i + 2)) (98 / 100 * r) (i + 2) s K := (h.shift (i + 2) s).mono (by linarith) le_rfl
  have h3 : ∑ n ∈ HX (98 / 100 * r), f n ≤ K := (h.shift (i + 1) t).inner (by linarith)
  have h4 : ∑ n ∈ F, f n ≤ K := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _)).trans h3
  have h5 : ∑ n ∈ F, f (n + s • E (i + 2)) ≤ K := by
    refine le_trans ?_ h3
    rw [← Finset.sum_image (s := F) (g := fun n => n + s • E (i + 2)) (f := f) (fun _ _ _ _ hab => add_right_cancel hab)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    exact (Finset.mem_filter.1 hm).2
  calc ∑ n ∈ F, ‖rt u i t (n + s • E (i + 2)) - rt u i t n‖
      ≤ ∑ n ∈ F, (f (n + s • E (i + 2)) + f n + (‖u (i + 2) (n + t • E (i + 1) + s • E (i + 2)) - u (i + 2) (n + t • E (i + 1))‖
          + ‖u (i + 2) (n + s • E (i + 2)) - u (i + 2) n‖)) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have a1 := h.rt_near i t (n + s • E (i + 2))
        have a2 := h.rt_near i t n
        have a3 : ‖(starRingEnd ℂ) (u (i + 2) (n + s • E (i + 2) + t • E (i + 1))) * u (i + 2) (n + s • E (i + 2)) -
            (starRingEnd ℂ) (u (i + 2) (n + t • E (i + 1))) * u (i + 2) n‖ ≤ _ :=
          norm_mul_sub_mul (by rw [h.unit]) (by rw [norm_conj', h.unit])
        rw [norm_conj_sub, add_right_comm n (s • E (i + 2))] at a3
        rw [add_right_comm n (s • E (i + 2))] at a1
        have a4 := norm_sub_le_norm_sub_add_norm_sub (rt u i t (n + s • E (i + 2)))
          ((starRingEnd ℂ) (u (i + 2) (n + t • E (i + 1) + s • E (i + 2))) * u (i + 2) (n + s • E (i + 2))) (rt u i t n)
        have a5 := norm_sub_le_norm_sub_add_norm_sub
          ((starRingEnd ℂ) (u (i + 2) (n + t • E (i + 1) + s • E (i + 2))) * u (i + 2) (n + s • E (i + 2)))
          ((starRingEnd ℂ) (u (i + 2) (n + t • E (i + 1))) * u (i + 2) n) (rt u i t n)
        rw [norm_sub_rev (rt u i t n)] at a2
        simp only [hf]
        rw [add_right_comm n (s • E (i + 2))]
        linarith
    _ ≤ K + K + (K + K) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
        exact add_le_add (add_le_add h5 h4) (add_le_add h1 h2)
    _ = 4 * K := by ring

/-- **The ratio is nearly constant.** -/
theorem ratio_const (hNC : NearConst) : ∃ C r₁ : ℝ, 0 ≤ C ∧ ∀ r ≥ r₁, ∀ (u : Fin 3 → G → ℂ) (K ε : ℝ), Waves u r K ε → ∀ (i : Fin 3) (t : ℕ),
    (t : ℝ) ≤ r / 200 → ∃ A : ℂ, ‖A‖ = 1 ∧ ∑ n ∈ HX (97 / 100 * r), ‖rt u i t n - A‖ ≤ C * K := by
  obtain ⟨C, r₁, hC, h⟩ := nearUnit hNC (τ := 1) one_pos
  refine ⟨4 * C, max (2 * r₁) 0, by positivity, fun r hr u K ε hu i t ht => ?_⟩
  have hr0 : 0 ≤ r := (le_max_right _ _).trans hr
  have hr1 : 2 * r₁ ≤ r := (le_max_left _ _).trans hr
  obtain ⟨A, hA, hS⟩ := h (98 / 100 * r) (by show r₁ ≤ _; linarith) (rt u i t) (4 * K) i (i + 2) (by have := hu.K_nonneg; positivity)
    (by fin_cases i <;> decide) (hu.norm_rt i t) (fun s _ => hu.rt_shift_self i ht s) (fun s _ => hu.rt_shift_two hr0 i ht s)
  refine ⟨A, hA, ?_⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg (HX_mono (by linarith)) (fun _ _ _ => norm_nonneg _)).trans (hS.trans (le_of_eq (by ring)))

/-- The ratio is near 1 in mean. -/
theorem Waves.rt_mean {u : Fin 3 → G → ℂ} {r K ε : ℝ} (hr : 0 ≤ r) (h : Waves u r K ε) (i : Fin 3) {t : ℕ} (ht : (t : ℝ) ≤ r / 200) :
    ∑ n ∈ HX (97 / 100 * r), ‖rt u i t n - 1‖ ≤ 2 * ε * r ^ 2 := by
  have h1 := sum_shift_E (r := r) (r' := 97 / 100 * r) (f := fun n => ‖u i n - 1‖) (fun _ => norm_nonneg _) t (i + 1) (by linarith)
  have h2 : ∑ n ∈ HX (97 / 100 * r), ‖u i n - 1‖ ≤ ∑ n ∈ HX r, ‖u i n - 1‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (HX_mono (by linarith)) (fun _ _ _ => norm_nonneg _)
  have h3 := h.mean i
  calc ∑ n ∈ HX (97 / 100 * r), ‖rt u i t n - 1‖ ≤ ∑ n ∈ HX (97 / 100 * r), (‖u i (n + t • E (i + 1)) - 1‖ + ‖u i n - 1‖) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have a1 := norm_mul_sub_mul (a := u i (n + t • E (i + 1))) (b := (starRingEnd ℂ) (u i n)) (a' := 1) (b' := (starRingEnd ℂ) 1)
          (by rw [norm_conj', h.unit]) (by simp)
        rw [norm_conj_sub, map_one, one_mul] at a1
        exact a1
    _ ≤ 2 * ε * r ^ 2 := by
        rw [Finset.sum_add_distrib]
        linarith

theorem rt_add {u : Fin 3 → G → ℂ} (hu : ∀ i n, ‖u i n‖ = 1) (i : Fin 3) (s t : ℕ) (n : G) :
    rt u i (s + t) n = rt u i t (n + s • E (i + 1)) * rt u i s n := by
  have h1 := conj_mul_self (hu i (n + s • E (i + 1)))
  rw [rt, rt, rt, add_nsmul, ← add_assoc]
  calc _ = u i (n + s • E (i + 1) + t • E (i + 1)) * ((starRingEnd ℂ) (u i (n + s • E (i + 1))) * u i (n + s • E (i + 1))) * (starRingEnd ℂ) (u i n) := by
        rw [h1, mul_one]
    _ = _ := by ring

/-- **The ratio is `exp(iλt)`.** -/
theorem slope (hNC : NearConst) : ∃ C r₁ ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ r ≥ r₁, ∀ (u : Fin 3 → G → ℂ) (K ε : ℝ), Waves u r K ε → ε ≤ ε₀ → ∀ i : Fin 3,
    ∃ l : ℝ, |l| * r ≤ C * ε ∧ ∀ t : ℕ, (t : ℝ) ≤ r / 200 → ∑ n ∈ HX (97 / 100 * r), ‖rt u i t n - ex (l * t)‖ ≤ C * K := by
  obtain ⟨C, r₁, hC, h⟩ := ratio_const hNC
  refine ⟨4000 * (C + 2), max r₁ 400, 1 / (10 * (C + 2)), by positivity, by positivity, fun r hr u K ε hu hε i => ?_⟩
  have hr1 : r₁ ≤ r := (le_max_left _ _).trans hr
  have hr4 : 400 ≤ r := (le_max_right _ _).trans hr
  have hr0 : 0 < r := by linarith
  have hrr : 0 < r ^ 2 := by positivity
  have hK := hu.K_nonneg
  have hε0 : 0 ≤ ε := by
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.1 hneg) hrr
    linarith [hu.K_le]
  choose! A hA1 hA2 using h r hr1 u K ε hu i
  set φ : ℕ → ℝ := fun t => Complex.arg (A t) with hφ
  have hexφ : ∀ t : ℕ, (t : ℝ) ≤ r / 200 → ex (φ t) = A t := fun t ht => ex_arg (hA1 t ht)
  have hKr : K / r ^ 2 ≤ ε := (div_le_iff₀ hrr).2 hu.K_le
  have hφs : ∀ t : ℕ, (t : ℝ) ≤ r / 200 → |φ t| ≤ 10 * (C + 2) * ε := by
    intro t ht
    have a1 : ‖A t - 1‖ ≤ 5 * ((C * K + 2 * ε * r ^ 2) / r ^ 2) := by
      refine le_of_sum (r' := 97 / 100 * r) (f := fun n => ‖rt u i t n - A t‖ + ‖rt u i t n - 1‖) hr0 (by linarith) (norm_nonneg _) (fun n _ => ?_) ?_
      · have := norm_sub_le_norm_sub_add_norm_sub (A t) (rt u i t n) 1
        rwa [norm_sub_rev (A t) (rt u i t n)] at this
      · rw [Finset.sum_add_distrib]
        exact add_le_add (hA2 t ht) (hu.rt_mean hr0.le i ht)
    have a2 : (C * K + 2 * ε * r ^ 2) / r ^ 2 = C * (K / r ^ 2) + 2 * ε := by field_simp
    have a3 := mul_le_mul_of_nonneg_left hKr hC
    have a4 := abs_le_of_ex (Complex.abs_arg_le_pi (A t))
    rw [ex_arg (hA1 t ht)] at a4
    rw [a2] at a1
    calc |φ t| ≤ 2 * ‖A t - 1‖ := a4
      _ ≤ 10 * (C + 2) * ε := by linarith
  have hsmall : 10 * (C + 2) * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hε (by positivity : 0 ≤ 10 * (C + 2))
    rwa [mul_one_div_cancel (by positivity)] at this
  set L : ℕ := ⌊r / 200⌋₊ with hL
  have hLle : (L : ℝ) ≤ r / 200 := Nat.floor_le (by positivity)
  have hLge : r / 400 ≤ L := by
    have := Nat.lt_floor_add_one (r / 200)
    rw [← hL] at this
    linarith
  have hLpos : 0 < L := by
    have : (0 : ℝ) < L := by linarith
    exact_mod_cast this
  have hLt : ∀ t : ℕ, t ≤ L → (t : ℝ) ≤ r / 200 := fun t ht => le_trans (by exact_mod_cast ht) hLle
  have hadd : ∀ s t, s + t ≤ L → |φ (s + t) - φ s - φ t| ≤ 30 * C * (K / r ^ 2) := by
    intro s t hst
    have hs := hLt s (by omega)
    have ht := hLt t (by omega)
    have hst' := hLt _ hst
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have b1 : |φ (s + t) - φ s - φ t| ≤ π := by
      have c1 := abs_le.1 (hφs _ hst')
      have c2 := abs_le.1 (hφs _ hs)
      have c3 := abs_le.1 (hφs _ ht)
      rw [abs_le]
      constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, Real.pi_gt_three]
    have b2 := abs_le_of_ex b1
    have b3 : ‖ex (φ (s + t) - φ s - φ t) - 1‖ = ‖A (s + t) - A t * A s‖ := by
      rw [show φ (s + t) - φ s - φ t = φ (s + t) - (φ t + φ s) by ring, ← norm_ex_sub_ex, ex_add, hexφ _ hst', hexφ _ hs, hexφ _ ht]
    have b4 : ‖A (s + t) - A t * A s‖ ≤ 5 * ((C * K + (C * K + C * K)) / r ^ 2) := by
      refine le_of_sum (r' := 95 / 100 * r)
        (f := fun n => ‖rt u i (s + t) n - A (s + t)‖ + (‖rt u i t (n + s • E (i + 1)) - A t‖ + ‖rt u i s n - A s‖)) hr0 le_rfl (norm_nonneg _) (fun n _ => ?_) ?_
      · have c1 := norm_mul_sub_mul (a := rt u i t (n + s • E (i + 1))) (b := rt u i s n) (a' := A t) (b' := A s) (hu.norm_rt i s n).le (hA1 t ht).le
        rw [← rt_add hu.unit] at c1
        have c2 := norm_sub_le_norm_sub_add_norm_sub (A (s + t)) (rt u i (s + t) n) (A t * A s)
        rw [norm_sub_rev (A (s + t)) (rt u i (s + t) n)] at c2
        linarith
      · rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hsub : HX (95 / 100 * r) ⊆ HX (97 / 100 * r) := HX_mono (by linarith)
        have c1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)).trans (hA2 _ hst')
        have c2 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)).trans (hA2 _ hs)
        have c3 := (sum_shift_E (r := 97 / 100 * r) (r' := 95 / 100 * r) (f := fun n => ‖rt u i t n - A t‖) (fun _ => norm_nonneg _) s (i + 1)
          (by linarith)).trans (hA2 _ ht)
        exact add_le_add c1 (add_le_add c3 c2)
    have b5 : (C * K + (C * K + C * K)) / r ^ 2 = 3 * C * (K / r ^ 2) := by ring
    rw [b5] at b4
    rw [b3] at b2
    linarith
  have hHU := hyers_ulam hLpos hadd
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hLpos
  refine ⟨φ L / L, ?_, fun t ht => ?_⟩
  · rw [abs_div, abs_of_pos hL0, div_mul_eq_mul_div, div_le_iff₀ hL0]
    have d1 := hφs L hLle
    have d2 : |φ L| * r ≤ 10 * (C + 2) * ε * r := mul_le_mul_of_nonneg_right d1 hr0.le
    have d3 : 4000 * (C + 2) * ε * (r / 400) ≤ 4000 * (C + 2) * ε * L := mul_le_mul_of_nonneg_left hLge (by positivity)
    linarith
  · have htL : t ≤ L := Nat.le_floor ht
    have e1 := hHU t htL
    have e2 : ∑ n ∈ HX (97 / 100 * r), ‖rt u i t n - ex (φ L / L * t)‖ ≤
        ∑ n ∈ HX (97 / 100 * r), (‖rt u i t n - A t‖ + 3 * (30 * C * (K / r ^ 2))) := by
      refine Finset.sum_le_sum fun n _ => ?_
      have f1 := norm_ex_sub_ex_le (φ t) (φ L / L * t)
      rw [hexφ t ht] at f1
      have f2 := norm_sub_le_norm_sub_add_norm_sub (rt u i t n) (A t) (ex (φ L / L * t))
      linarith
    rw [Finset.sum_add_distrib] at e2
    have e3 := sum_const_le (r := r) (r' := 97 / 100 * r) (x := 3 * (30 * C * (K / r ^ 2))) (by linarith) (by linarith) (by positivity)
    have e4 : 6 * r ^ 2 * (3 * (30 * C * (K / r ^ 2))) = 540 * (C * K) := by field_simp; ring
    have e5 := hA2 t ht
    have e6 : 0 ≤ C * K := mul_nonneg hC hK
    linarith

/-- **Each wave is near one plane wave.** -/
theorem single (hNC : NearConst) : ∃ C r₁ ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ r ≥ r₁, ∀ (u : Fin 3 → G → ℂ) (K ε : ℝ), Waves u r K ε → ε ≤ ε₀ → ∀ i : Fin 3,
    ∃ (l : ℝ) (c : ℂ), |l| * r ≤ C * ε ∧ ‖c‖ = 1 ∧ ∑ n ∈ HX (96 / 100 * r), ‖u i n - c * ex (l * ell i n)‖ ≤ C * K := by
  obtain ⟨C, r₁, ε₀, hC, hε₀, h⟩ := slope hNC
  obtain ⟨C', r₂, hC', h'⟩ := nearUnit hNC (τ := 1 / 400) (by norm_num)
  refine ⟨C + C' * (C + 1), max r₁ (max (2 * r₂) 1), ε₀, by positivity, hε₀, fun r hr u K ε hu hε i => ?_⟩
  have hr1 : r₁ ≤ r := (le_max_left _ _).trans hr
  have hr2 : 2 * r₂ ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
  have hr0 : 1 ≤ r := ((le_max_right _ _).trans (le_max_right _ _)).trans hr
  have hK := hu.K_nonneg
  have hε0 : 0 ≤ ε := by
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.1 hneg) (by positivity : 0 < r ^ 2)
    linarith [hu.K_le]
  obtain ⟨l, hl, hS⟩ := h r hr1 u K ε hu hε i
  set g : G → ℂ := fun n => u i n * ex (-(l * ell i n)) with hg
  have hg1 : ∀ n, ‖g n‖ = 1 := fun n => by simp only [hg]; rw [norm_mul, hu.unit, norm_ex, one_mul]
  have hCK : 0 ≤ C * K := mul_nonneg hC hK
  have hs1 : ∀ t : ℕ, (t : ℝ) ≤ 1 / 400 * (97 / 100 * r) → ShiftLE g (97 / 100 * r) i t ((C + 1) * K) := by
    intro t _
    refine le_trans (le_of_eq ?_) (((hu.shift i t).mono (r' := 97 / 100 * r) (by linarith) (by linarith : K ≤ (C + 1) * K)))
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hg]
    rw [ell_add_smul, ell_self, mul_zero, add_zero, ← sub_mul, norm_mul, norm_ex, mul_one]
  have hs2 : ∀ t : ℕ, (t : ℝ) ≤ 1 / 400 * (97 / 100 * r) → ShiftLE g (97 / 100 * r) (i + 1) t ((C + 1) * K) := by
    intro t ht
    have a1 := hS t (by linarith)
    refine le_trans ?_ (a1.trans (by linarith : C * K ≤ (C + 1) * K))
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _)) (le_of_eq ?_)
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hg]
    have a2 : ex (-(l * ell i (n + t • E (i + 1)))) = ex (-(l * ell i n)) * ex (-(l * t)) := by
      rw [ell_add_smul, ell_succ, ← ex_add]
      push_cast
      ring_nf
    have a3 := conj_mul_self (hu.unit i n)
    have a4 := ex_mul_neg (l * t)
    have a5 : u i (n + t • E (i + 1)) * ex (-(l * ell i (n + t • E (i + 1)))) - u i n * ex (-(l * ell i n)) =
        (rt u i t n - ex (l * t)) * (u i n * (ex (-(l * ell i n)) * ex (-(l * t)))) := by
      rw [a2, rt]
      linear_combination (-(u i (n + t • E (i + 1)) * ex (-(l * ell i n)) * ex (-(l * t)))) * a3 + u i n * ex (-(l * ell i n)) * a4
    rw [a5, norm_mul, norm_mul, norm_mul, norm_ex, norm_ex, hu.unit, mul_one, mul_one, mul_one]
  obtain ⟨c, hc, hc'⟩ := h' (97 / 100 * r) (by show r₂ ≤ _; linarith) g ((C + 1) * K) i (i + 1) (by positivity) (by fin_cases i <;> decide) hg1 hs1 hs2
  refine ⟨l, c, ?_, hc, ?_⟩
  · refine hl.trans (mul_le_mul_of_nonneg_right ?_ hε0)
    have : 0 ≤ C' * (C + 1) := by positivity
    linarith
  · have b1 : ∑ n ∈ HX (96 / 100 * r), ‖u i n - c * ex (l * ell i n)‖ ≤ ∑ n ∈ HX (99 / 100 * (97 / 100 * r)), ‖g n - c‖ := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
        (Finset.sum_le_sum_of_subset_of_nonneg (HX_mono (by linarith)) (fun _ _ _ => norm_nonneg _))
      have b2 : u i n - c * ex (l * ell i n) = (g n - c) * ex (l * ell i n) := by
        simp only [hg]
        linear_combination (-(u i n)) * ex_mul_neg (l * ell i n)
      rw [b2, norm_mul, norm_ex, mul_one]
    refine b1.trans (hc'.trans ?_)
    linarith

/-- The plane wave of the statement, written with `ex`. -/
theorem plane_eq (l : ℝ) (c : Fin 3 → ℂ) (i : Fin 3) (n : G) : plane l c i n = c i * ex (l * ell i n) := rfl

/-- **Plane waves.** -/
theorem planeWaves (hNC : NearConst) : PlaneWaves := by
  obtain ⟨C, r₁, ε₀, hC, hε₀, h⟩ := single hNC
  set ε₂ : ℝ := min ε₀ (1 / (100 * (C + 1))) with hε₂
  have hε₂0 : 0 < ε₂ := lt_min hε₀ (by positivity)
  have hCε : C * ε₂ ≤ 1 / 100 := by
    have a1 : ε₂ ≤ 1 / (100 * (C + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at a1
    linarith
  refine ⟨ε₂, hε₂0, 2000000 * C, max r₁ 400, by positivity, fun r hr u K hK0 hK hunit hprod hshift hmean => ?_⟩
  have hu : Waves u r K ε₂ := ⟨hK0, hK, hunit, hprod, hshift, hmean⟩
  have hr1 : r₁ ≤ r := (le_max_left _ _).trans hr
  have hr4 : 400 ≤ r := (le_max_right _ _).trans hr
  have hr0 : 0 < r := by linarith
  have hrr : 0 < r ^ 2 := by positivity
  choose l c hl hc hS using h r hr1 u K ε₂ hu (min_le_left _ _)
  have hCK : 0 ≤ C * K := mul_nonneg hC hK0
  -- the product of the three plane waves
  set v : Fin 3 → G → ℂ := fun i n => c i * ex (l i * ell i n) with hv
  have hv1 : ∀ i n, ‖v i n‖ = 1 := fun i n => by simp only [hv]; rw [norm_mul, hc, norm_ex, one_mul]
  set P : G → ℂ := fun n => v 0 n * v 1 n * v 2 n with hP
  set S : G → ℝ := fun n => l 0 * ell 0 n + l 1 * ell 1 n + l 2 * ell 2 n with hSdef
  have hPS : ∀ n, P n = c 0 * c 1 * c 2 * ex (S n) := by
    intro n
    simp only [hP, hv, hSdef]
    rw [ex_add, ex_add]
    ring
  have hP1 : ∀ n, ‖P n - 1‖ ≤ ‖u 0 n - v 0 n‖ + ‖u 1 n - v 1 n‖ + ‖u 2 n - v 2 n‖ := by
    intro n
    rw [norm_sub_rev, ← hprod n]
    have a1 := norm_mul_sub_mul (a := u 0 n * u 1 n) (b := u 2 n) (a' := v 0 n * v 1 n) (b' := v 2 n) (hunit 2 n).le
      (by rw [norm_mul, hv1, hv1, one_mul])
    have a2 := norm_mul_sub_mul (a := u 0 n) (b := u 1 n) (a' := v 0 n) (b' := v 1 n) (hunit 1 n).le (hv1 0 n).le
    simp only [hP]
    linarith
  have hPsum : ∑ n ∈ HX (96 / 100 * r), ‖P n - 1‖ ≤ 3 * (C * K) := by
    refine (Finset.sum_le_sum fun n _ => hP1 n).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith [hS 0, hS 1, hS 2]
  have hsub : HX (95 / 100 * r) ⊆ HX (96 / 100 * r) := HX_mono (by linarith)
  have hPsum' : ∑ n ∈ HX (95 / 100 * r), ‖P n - 1‖ ≤ 3 * (C * K) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)).trans hPsum
  -- the slopes agree
  set L : ℕ := ⌊r / 200⌋₊ with hL
  have hLle : (L : ℝ) ≤ r / 200 := Nat.floor_le (by positivity)
  have hLge : r / 400 ≤ L := by
    have := Nat.lt_floor_add_one (r / 200)
    rw [← hL] at this
    linarith
  have hL0 : (0 : ℝ) < L := by linarith
  have hlr : ∀ i, |l i| * r ≤ 1 / 100 := fun i => (hl i).trans hCε
  have hstep : ∀ (j : Fin 3) (x : ℝ), |x| * r ≤ 1 / 50 → (∀ n, S (n + L • E j) = S n + L * x) → |x| * r ≤ 24000 * (C * K / r ^ 2) := by
    intro j x hx hxS
    have a0 : |(L : ℝ) * x| = L * |x| := by rw [abs_mul, abs_of_pos hL0]
    have a1 : |(L : ℝ) * x| ≤ π := by
      rw [a0]
      have := mul_le_mul_of_nonneg_right hLle (abs_nonneg x)
      linarith [Real.pi_gt_three]
    have a2 := abs_le_of_ex a1
    have a3 : ‖ex (L * x) - 1‖ ≤ 5 * ((3 * (C * K) + 3 * (C * K)) / r ^ 2) := by
      refine le_of_sum (r' := 95 / 100 * r) (f := fun n => ‖P (n + L • E j) - 1‖ + ‖P n - 1‖) hr0 le_rfl (norm_nonneg _) (fun n _ => ?_) ?_
      · have b1 : P (n + L • E j) - P n = P n * (ex (L * x) - 1) := by
          rw [hPS, hPS, hxS, ex_add]
          ring
        have b2 : ‖P n‖ = 1 := by simp only [hP]; rw [norm_mul, norm_mul, hv1, hv1, hv1]; norm_num
        have b3 : ‖ex (L * x) - 1‖ = ‖P (n + L • E j) - P n‖ := by rw [b1, norm_mul, b2, one_mul]
        rw [b3]
        have b4 := norm_sub_le_norm_sub_add_norm_sub (P (n + L • E j)) 1 (P n)
        rwa [norm_sub_rev 1 (P n)] at b4
      · rw [Finset.sum_add_distrib]
        refine add_le_add ?_ hPsum'
        exact (sum_shift_E (r := 96 / 100 * r) (r' := 95 / 100 * r) (f := fun n => ‖P n - 1‖) (fun _ => norm_nonneg _) L j (by linarith)).trans hPsum
    rw [a0] at a2
    have a4 : (3 * (C * K) + 3 * (C * K)) / r ^ 2 = 6 * (C * K / r ^ 2) := by ring
    rw [a4] at a3
    have a5 := mul_le_mul_of_nonneg_right hLge (abs_nonneg x)
    linarith
  have hd1 : |l 2 - l 1| * r ≤ 24000 * (C * K / r ^ 2) := by
    refine hstep 0 (l 2 - l 1) ?_ (fun n => ?_)
    · have := mul_le_mul_of_nonneg_right (abs_sub (l 2) (l 1)) hr0.le
      linarith [hlr 2, hlr 1]
    · simp only [hSdef, ell_add_smul]
      simp only [ell, E_zero, Matrix.cons_val]
      push_cast
      ring
  have hd2 : |l 0 - l 2| * r ≤ 24000 * (C * K / r ^ 2) := by
    refine hstep 1 (l 0 - l 2) ?_ (fun n => ?_)
    · have := mul_le_mul_of_nonneg_right (abs_sub (l 0) (l 2)) hr0.le
      linarith [hlr 0, hlr 2]
    · simp only [hSdef, ell_add_smul]
      simp only [ell, E_one, Matrix.cons_val]
      push_cast
      ring
  set D : ℝ := 48000 * (C * K / r ^ 2) with hD
  have hD0 : 0 ≤ D := by positivity
  have hd : ∀ i, |l i - l 0| * r ≤ D := by
    intro i
    fin_cases i
    · simpa using hD0
    · change |l 1 - l 0| * r ≤ D
      have a1 := abs_add_le (l 1 - l 2) (l 2 - l 0)
      rw [abs_sub_comm (l 1) (l 2), abs_sub_comm (l 2) (l 0), show l 1 - l 2 + (l 2 - l 0) = l 1 - l 0 by ring] at a1
      have a2 := mul_le_mul_of_nonneg_right a1 hr0.le
      linarith
    · change |l 2 - l 0| * r ≤ D
      rw [abs_sub_comm]
      have : 0 ≤ C * K / r ^ 2 := by positivity
      linarith
  have hde : ∀ i, ∀ n ∈ HX (95 / 100 * r), |(l i - l 0) * ell i n| ≤ 2 * D := by
    intro i n hn
    have a1 := ell_abs hr0.le (HX_mono (by linarith) hn) i
    rw [abs_mul]
    have a2 := mul_le_mul_of_nonneg_left a1 (abs_nonneg (l i - l 0))
    linarith [hd i]
  -- the constants
  have hc3 : ∀ n ∈ HX (95 / 100 * r), ‖c 0 * c 1 * c 2 - 1‖ ≤ ‖P n - 1‖ + 4 * D := by
    intro n hn
    have a1 : |S n| ≤ 4 * D := by
      have b1 : S n = (l 1 - l 0) * ell 1 n + (l 2 - l 0) * ell 2 n := by
        simp only [hSdef, ell, Matrix.cons_val]
        push_cast
        ring
      rw [b1]
      refine (abs_add_le _ _).trans ?_
      linarith [hde 1 n hn, hde 2 n hn]
    have a2 : ‖c 0 * c 1 * c 2 - P n‖ ≤ |S n| := by
      have b1 : c 0 * c 1 * c 2 - P n = c 0 * c 1 * c 2 * (1 - ex (S n)) := by rw [hPS]; ring
      rw [b1, norm_mul, norm_mul, norm_mul, hc, hc, hc, one_mul, one_mul, one_mul, norm_sub_rev]
      exact norm_ex_sub_one_le _
    have a3 := norm_sub_le_norm_sub_add_norm_sub (c 0 * c 1 * c 2) (P n) 1
    linarith
  set c' : Fin 3 → ℂ := ![c 0, c 1, (starRingEnd ℂ) (c 0 * c 1)] with hc'
  have hcc : ‖c 0 * c 1‖ = 1 := by rw [norm_mul, hc, hc, one_mul]
  have hc'd : ∀ i, ‖c i - c' i‖ ≤ ‖c 0 * c 1 * c 2 - 1‖ := by
    intro i
    fin_cases i
    · simp [hc']
    · simp [hc']
    · change ‖c 2 - (starRingEnd ℂ) (c 0 * c 1)‖ ≤ _
      have a1 := conj_mul_self hcc
      have a2 : c 2 - (starRingEnd ℂ) (c 0 * c 1) = (starRingEnd ℂ) (c 0 * c 1) * (c 0 * c 1 * c 2 - 1) := by
        linear_combination (-(c 2)) * a1
      rw [a2, norm_mul, norm_conj', hcc, one_mul]
  refine ⟨l 0, c', ?_, ?_, hlr 0, fun i => ?_⟩
  · intro i
    fin_cases i
    · exact hc 0
    · exact hc 1
    · change ‖(starRingEnd ℂ) (c 0 * c 1)‖ = 1
      rw [norm_conj', hcc]
  · change c 0 * c 1 * (starRingEnd ℂ) (c 0 * c 1) = 1
    rw [mul_comm]
    exact conj_mul_self hcc
  · have a1 : ∑ n ∈ HX (95 / 100 * r), ‖u i n - plane (l 0) c' i n‖ ≤
        ∑ n ∈ HX (95 / 100 * r), (‖u i n - c i * ex (l i * ell i n)‖ + ‖P n - 1‖ + 6 * D) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have b1 := norm_mul_sub_mul (a := c i) (b := ex (l i * ell i n)) (a' := c' i) (b' := ex (l 0 * ell i n)) (norm_ex _).le
        (by
          have d1 := hc'd i
          fin_cases i
          · exact (hc 0).le
          · exact (hc 1).le
          · change ‖(starRingEnd ℂ) (c 0 * c 1)‖ ≤ 1
            rw [norm_conj', hcc])
      have b2 := norm_ex_sub_ex_le (l i * ell i n) (l 0 * ell i n)
      rw [← sub_mul] at b2
      have b3 := norm_sub_le_norm_sub_add_norm_sub (u i n) (c i * ex (l i * ell i n)) (plane (l 0) c' i n)
      rw [plane_eq] at b3 ⊢
      linarith [hc'd i, hc3 n hn, hde i n hn]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at a1
    have a2 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)).trans (hS i)
    have a3 := sum_const_le (r := r) (r' := 95 / 100 * r) (x := 6 * D) (by linarith) (by linarith) (by positivity)
    have a4 : 6 * r ^ 2 * (6 * D) = 1728000 * (C * K) := by
      rw [hD]
      field_simp
      ring
    linarith

end

end E99Hoop.Lat
