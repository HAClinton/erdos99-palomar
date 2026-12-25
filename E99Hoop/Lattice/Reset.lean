module

public import E99Hoop.Lattice.Law
public import E99Hoop.Lattice.Shifts2
public import E99Hoop.Lattice.Plane

@[expose] public section

/-!
# One lattice on a clean disk: the error is reset (`LDTWO:STEP`, steps 1 to 3; Lean push HD2)

`reset`: unit waves `u i` with product 1 and tilts `δ`, averages `W i` that hardly change along direction `i` (at most `K` in all) and are near
`fm·wv i` (up to `K`), and near 1 in mean (up to `ε₀ R²`) on the hexagon of size `0.9 R`. Then on the hexagon of size `1.05 R` the waves `wv i` are plane waves
of one family, up to `C K`: the old error `ε₀` has gone.
The factor `fm` is the same for the three waves and is `≥ 0`; `|W i|` is nearly invariant along all three directions, so nearly constant.
-/

open Real

namespace E99Hoop.Lat

noncomputable section

theorem near_one_of_mul {s e : ℝ} {z : ℂ} (h0 : 0 ≤ s) (hz : ‖z‖ = 1) (h : ‖(s : ℂ) * z - 1‖ ≤ e) : ‖z - 1‖ ≤ 2 * e := by
  have h1 : |s - 1| ≤ e := by
    have := abs_norm_sub_norm_le ((s : ℂ) * z) 1
    rw [norm_mul, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0, mul_one, norm_one] at this
    exact this.trans h
  have e1 : z - 1 = ((s : ℂ) * z - 1) - ((s - 1 : ℝ) : ℂ) * z := by push_cast; ring
  rw [e1]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, hz, Complex.norm_real, Real.norm_eq_abs]
  linarith

theorem near_one_third {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (h : a * b * c = 1) : ‖c - 1‖ ≤ ‖a - 1‖ + ‖b - 1‖ := by
  have e1 : c - 1 = -((a - 1) * (b * c) + (b - 1) * c) := by linear_combination h
  rw [e1, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, hb, hc]
  linarith

/-- If two of the three waves are near 1, all are. -/
theorem all_near_one {u : Fin 3 → ℂ} (h1 : ∀ i, ‖u i‖ = 1) (hp : u 0 * u 1 * u 2 = 1) {e : Fin 3 → ℝ} (he : ∀ i, 0 ≤ e i) {i j : Fin 3} (hij : i ≠ j)
    (hi : ‖u i - 1‖ ≤ e i) (hj : ‖u j - 1‖ ≤ e j) (k : Fin 3) : ‖u k - 1‖ ≤ e 0 + e 1 + e 2 := by
  have h0 := he 0
  have h1' := he 1
  have h2' := he 2
  have a2 := near_one_third (h1 0) (h1 1) (h1 2) hp
  have a1 := near_one_third (h1 0) (h1 2) (h1 1) (by linear_combination hp)
  have a0 := near_one_third (h1 1) (h1 2) (h1 0) (by linear_combination hp)
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hi hj ⊢ <;> linarith

/-- Three-term bound for shift sums: if `a` follows `W` up to errors `E` at both ends. -/
theorem shiftLE_of_near {a W : G → ℂ} {E : G → ℝ} {r K K' q : ℝ} {j : Fin 3} {t : ℕ} (hq : 0 < q) (hE0 : ∀ n, 0 ≤ E n) (hW : ShiftLE W r j t K)
    (hE : ∑ n ∈ HX r, E n ≤ K') (h : ∀ n ∈ HX r, n + t • E99Hoop.Lat.E j ∈ HX r →
      q * ‖a (n + t • E99Hoop.Lat.E j) - a n‖ ≤ ‖W (n + t • E99Hoop.Lat.E j) - W n‖ + (E n + E (n + t • E99Hoop.Lat.E j))) :
    ShiftLE a r j t ((K + 2 * K') / q) := by
  rw [ShiftLE] at *
  rw [le_div_iff₀ hq, mul_comm, Finset.mul_sum]
  refine (Finset.sum_le_sum fun n hn => h n (Finset.mem_filter.1 hn).1 (Finset.mem_filter.1 hn).2).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : ∑ n ∈ (HX r).filter (fun n => n + t • E99Hoop.Lat.E j ∈ HX r), E n ≤ ∑ n ∈ HX r, E n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ => hE0 n
  have h2 : ∑ n ∈ (HX r).filter (fun n => n + t • E99Hoop.Lat.E j ∈ HX r), E (n + t • E99Hoop.Lat.E j) ≤ ∑ n ∈ HX r, E n := by
    rw [← Finset.sum_image (s := (HX r).filter (fun n => n + t • E99Hoop.Lat.E j ∈ HX r)) (g := fun n => n + t • E99Hoop.Lat.E j) (f := E)
      (fun _ _ _ _ hab => add_right_cancel hab)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => hE0 n
    intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hn
    exact (Finset.mem_filter.1 hp).2
  linarith

/-- **The reset.** -/
theorem reset : ∃ ε₀ > 0, ∃ C R₁ c₁ N : ℝ, 0 ≤ C ∧ 0 < c₁ ∧ ∀ (R K : ℝ) (m : ℕ) (δ : G → ℝ) (u W : Fin 3 → G → ℂ), R₁ ≤ R → 1 ≤ R → 0 ≤ K → K ≤ c₁ * R ^ 2 →
    1 ≤ m → N ≤ m → (∀ i n, ‖u i n‖ = 1) → (∀ n, u 0 n * u 1 n * u 2 n = 1) →
    (∀ (i : Fin 3) (t : ℕ), ShiftLE (W i) (115 / 100 * R) i t K) →
    (∀ i, L1 (W i - fun n => fm m (δ n) * wv δ u i n) (115 / 100 * R) ≤ K) →
    (∀ i, ∑ n ∈ HX (9 / 10 * R), ‖W i n - 1‖ ≤ ε₀ * R ^ 2) →
    ∃ (l : ℝ) (c : Fin 3 → ℂ), (∀ i, ‖c i‖ = 1) ∧ c 0 * c 1 * c 2 = 1 ∧ |l| * R ≤ 1 / 100 ∧
      ∀ i, ∑ n ∈ HX (105 / 100 * R), ‖wv δ u i n - plane l c i n‖ ≤ C * K := by
  obtain ⟨ε₂, hε₂, Cp, rp, hCp, hP⟩ := planeWaves nearConst
  obtain ⟨Cc, rc, hCc, hC⟩ := carry
  obtain ⟨Cn, rn, hCn, hN⟩ := nearConst 1 one_pos
  obtain ⟨Cf, hCf, hF⟩ := avgSymbol
  set Ku : ℝ := (1 + 2 * (Cn * 3 + 1)) / (3 / 4) with hKu
  have hKu0 : 0 ≤ Ku := by positivity
  refine ⟨min (1 / 100) (ε₂ / (12 * (Cc + 1))), by positivity, Cp * Ku + 4 * (Cn * 3), max (max rp rc) rn,
    min (1 / (100 * (Cn * 3 + 1))) (min (ε₂ / (12 * (Cc + 1))) (ε₂ / (Ku + 1))), 6 * Cf, by positivity, by positivity, ?_⟩
  intro R K m δ u W hR hR1 hK hKc hm hNm hu hprod hsh happ hone
  set ε₀ := min (1 / 100) (ε₂ / (12 * (Cc + 1))) with hε₀
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR1
  have hR0 : 0 < R ^ 2 := by positivity
  have k1 : (Cn * 3 + 1) * K ≤ 1 / 100 * R ^ 2 := by
    have h1 := hKc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hR0.le)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Cn * 3 + 1 by positivity)
    refine h2.trans (le_of_eq ?_)
    field_simp
  have k2 : 12 * (Cc + 1) * K ≤ ε₂ * R ^ 2 := by
    have h1 := hKc.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hR0.le)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 12 * (Cc + 1) by positivity)
    refine h2.trans (le_of_eq ?_)
    field_simp
  have k3 : Ku * K ≤ ε₂ * R ^ 2 := by
    have h1 := hKc.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hR0.le)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Ku + 1 by positivity)
    have h3 : (Ku + 1) * (ε₂ / (Ku + 1) * R ^ 2) = ε₂ * R ^ 2 := by field_simp
    rw [h3] at h2
    linarith
  have e1 : ε₀ ≤ 1 / 100 := min_le_left _ _
  have e0 : 0 ≤ ε₀ := by positivity
  have e2 : 12 * (Cc + 1) * ε₀ ≤ ε₂ := by
    have h2 := mul_le_mul_of_nonneg_left (min_le_right (1 / 100) (ε₂ / (12 * (Cc + 1)))) (show 0 ≤ 12 * (Cc + 1) by positivity)
    refine h2.trans (le_of_eq ?_)
    field_simp
  -- the common real factor
  choose f hf using fun n => hF m (δ n) hm
  set h : G → ℝ := fun n => chi (δ n) * f n with hh
  have h0 : ∀ n, 0 ≤ h n := fun n => mul_nonneg (chi_nonneg _) (hf n).2.1
  have hfv : ∀ i n, fm m (δ n) * wv δ u i n = (h n : ℂ) * u i n := by
    intro i n
    rw [(hf n).1, wv, hh]
    push_cast
    ring
  set er : Fin 3 → G → ℝ := fun i n => ‖W i n - (h n : ℂ) * u i n‖ with her
  have her0 : ∀ i n, 0 ≤ er i n := fun i n => norm_nonneg _
  have hers : ∀ i, ∑ n ∈ HX (115 / 100 * R), er i n ≤ K := by
    intro i
    refine le_trans (le_of_eq ?_) (happ i)
    rw [L1]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [her, Pi.sub_apply, hfv]
  -- step 1: the waves are near 1 on the larger hexagon
  obtain ⟨A, hA1, hA2⟩ := hC R ((le_max_right _ _).trans ((le_max_left _ _).trans hR)) W K (ε₀ * R ^ 2) hK (by positivity) hsh hone
  have near1 : ∀ i, ∑ n ∈ HX (115 / 100 * R), ‖u i n - 1‖ ≤ ε₂ * R ^ 2 := by
    intro k
    classical
    set e : Fin 3 → G → ℝ := fun i n => 2 * ((if n ∈ A i then ‖W i n - 1‖ else 0) + er i n) with he
    have he0 : ∀ i n, 0 ≤ e i n := by
      intro i n
      have : 0 ≤ (if n ∈ A i then ‖W i n - 1‖ else 0) := by split_ifs <;> positivity
      have := her0 i n
      simp only [he]
      linarith
    have hb : ∀ i n, n ∈ A i → ‖u i n - 1‖ ≤ e i n := by
      intro i n hn
      refine near_one_of_mul (h0 n) (hu i n) ?_
      rw [if_pos hn]
      have e3 : (h n : ℂ) * u i n - 1 = (W i n - 1) - (W i n - (h n : ℂ) * u i n) := by ring
      rw [e3]
      exact norm_sub_le _ _
    have hs : ∀ i, ∑ n ∈ HX (115 / 100 * R), e i n ≤ 2 * (Cc * (K + ε₀ * R ^ 2) + K) := by
      intro i
      simp only [he]
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have h3 : ∑ n ∈ HX (115 / 100 * R), (if n ∈ A i then ‖W i n - 1‖ else 0) = ∑ n ∈ A i, ‖W i n - 1‖ := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext n
        rw [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨(hA2 i).1 h, h⟩⟩
      rw [h3]
      have := (hA2 i).2
      have := hers i
      linarith
    have h4 : ∑ n ∈ HX (115 / 100 * R), ‖u k n - 1‖ ≤ ∑ n ∈ HX (115 / 100 * R), (e 0 n + e 1 n + e 2 n) := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨i, j, hij, hi, hj⟩ := hA1 n hn
      exact all_near_one (u := fun i => u i n) (fun i => hu i n) (hprod n) (e := fun i => e i n) (fun i => he0 i n) hij (hb i n hi) (hb j n hj) k
    refine h4.trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have := hs 0
    have := hs 1
    have := hs 2
    have h5 : 12 * (Cc + 1) * ε₀ * R ^ 2 ≤ ε₂ * R ^ 2 := by gcongr
    have h6 : 0 ≤ ε₀ * R ^ 2 := by positivity
    have h7 : 0 ≤ Cc * K := by positivity
    linarith
  -- step 2: the factor is nearly constant
  have hsh2 : ∀ (i : Fin 3) (t : ℕ), ShiftLE (fun n => (h n : ℂ)) (115 / 100 * R) i t (3 * K) := by
    intro i t
    have h3 := shiftLE_of_near (a := fun n => (h n : ℂ)) (W := W i) (E := er i) (q := 1) one_pos (her0 i) (hsh i t) (hers i) (by
      intro n _ _
      set n' := n + t • E99Hoop.Lat.E i
      have h5 : ∀ n, ‖(h n : ℂ) * u i n‖ = h n := fun n => by
        rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 n)]
      rw [one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← h5 n', ← h5 n]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      have e3 : (h n' : ℂ) * u i n' - (h n : ℂ) * u i n = (W i n' - W i n) + ((W i n - (h n : ℂ) * u i n) - (W i n' - (h n' : ℂ) * u i n')) := by ring
      rw [e3]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _)))
    refine le_trans h3 (le_of_eq ?_)
    ring
  have hrn : rn ≤ 115 / 100 * R := by
    have := (le_max_right _ _).trans hR
    linarith
  obtain ⟨M, hM⟩ := hN (115 / 100 * R) hrn (fun n => (h n : ℂ)) (3 * K) 0 1 (by positivity) (by decide) (fun t _ => hsh2 0 t) (fun t _ => hsh2 1 t)
  set r := 99 / 100 * (115 / 100 * R) with hr
  have hrR : r ≤ 115 / 100 * R := by rw [hr]; linarith
  set d : G → ℝ := fun n => ‖(h n : ℂ) - M‖ with hd
  have hd0 : ∀ n, 0 ≤ d n := fun n => norm_nonneg _
  have hds : ∑ n ∈ HX r, d n ≤ Cn * 3 * K := by
    rw [mul_assoc]
    exact hM
  have hMn : ‖M - 1‖ ≤ 1 / 4 := by
    have h3 : ∀ n ∈ HX (9 / 10 * R), ‖M - 1‖ ≤ d n + (er 0 n + ‖W 0 n - 1‖) := by
      intro n _
      have h5 : ‖(h n : ℂ) * u 0 n‖ = h n := by
        rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 n)]
      have h6 : ‖(h n : ℂ) - 1‖ ≤ er 0 n + ‖W 0 n - 1‖ := by
        have h7 := abs_norm_sub_norm_le ((h n : ℂ) * u 0 n) 1
        rw [h5, norm_one] at h7
        have h8 : ‖(h n : ℂ) - 1‖ = |h n - 1| := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [h8]
        refine h7.trans ?_
        have e3 : (h n : ℂ) * u 0 n - 1 = (W 0 n - 1) - (W 0 n - (h n : ℂ) * u 0 n) := by ring
        rw [e3]
        refine (norm_sub_le _ _).trans ?_
        rw [add_comm]
      have e4 : M - 1 = ((h n : ℂ) - 1) - ((h n : ℂ) - M) := by ring
      rw [e4]
      refine (norm_sub_le _ _).trans ?_
      simp only [hd]
      linarith
    have h4 := Finset.sum_le_sum h3
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_add_distrib] at h4
    have h5 : ∑ n ∈ HX (9 / 10 * R), d n ≤ Cn * 3 * K :=
      (Finset.sum_le_sum_of_subset_of_nonneg (HX_mono (by rw [hr]; linarith)) fun n _ _ => hd0 n).trans hds
    have h6 : ∑ n ∈ HX (9 / 10 * R), er 0 n ≤ K :=
      (Finset.sum_le_sum_of_subset_of_nonneg (HX_mono (by linarith)) fun n _ _ => her0 0 n).trans (hers 0)
    have h7 := hone 0
    have h8 := le_card_HX (r := 9 / 10 * R) (by linarith)
    have h9 : ε₀ * R ^ 2 ≤ 1 / 100 * R ^ 2 := by gcongr
    have h10 : R ^ 2 / 5 * ‖M - 1‖ ≤ ((HX (9 / 10 * R)).card : ℝ) * ‖M - 1‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      nlinarith
    have h11 : R ^ 2 * ‖M - 1‖ ≤ R ^ 2 * (1 / 10) := by linarith
    have := le_of_mul_le_mul_left h11 hR0
    linarith
  have hMl : 3 / 4 ≤ ‖M‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - M)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at this
    linarith
  -- off the few nodes where the factor is far from M the cut-off is 1
  have hcut : ∀ i n, ‖wv δ u i n - u i n‖ ≤ 4 * d n := by
    intro i n
    have e3 : wv δ u i n - u i n = ((chi (δ n) - 1 : ℝ) : ℂ) * u i n := by rw [wv]; push_cast; ring
    rw [e3, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have c0 := chi_nonneg (δ n)
    have c1 := chi_le_one (δ n)
    by_cases hb : 1 / 4 ≤ d n
    · rw [abs_le]
      constructor <;> linarith
    · rw [not_le] at hb
      have h5 : ‖(h n : ℂ) - 1‖ ≤ 1 / 2 := by
        have e4 : (h n : ℂ) - 1 = ((h n : ℂ) - M) + (M - 1) := by ring
        rw [e4]
        refine (norm_add_le _ _).trans ?_
        have : ‖(h n : ℂ) - M‖ < 1 / 4 := hb
        linarith
      have h8 : ‖(h n : ℂ) - 1‖ = |h n - 1| := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [h8, abs_le] at h5
      have h9 : 1 / 2 ≤ chi (δ n) * f n := by linarith [h5.1]
      have f0 := (hf n).2.1
      have f1 := (hf n).2.2.1
      have g1 : 1 / 2 ≤ f n := h9.trans (mul_le_of_le_one_left f0 c1)
      have g2 : chi (δ n) ≠ 0 := by
        intro h10
        rw [h10, zero_mul] at h9
        norm_num at h9
      have g3 := (hf n).2.2.2 g1 (abs_lt_of_chi_ne g2).le
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      have g4 : Cf / m ≤ 1 / 6 := by
        rw [div_le_iff₀ hm']
        linarith
      rw [chi_eq_one (g3.trans g4)]
      simpa using hd0 n
  -- step 3
  have hush : ∀ (i : Fin 3) (t : ℕ), ShiftLE (u i) r i t (Ku * K) := by
    intro i t
    have hE : ∑ n ∈ HX r, (d n + er i n) ≤ (Cn * 3 + 1) * K := by
      rw [Finset.sum_add_distrib]
      have := (Finset.sum_le_sum_of_subset_of_nonneg (HX_mono hrR) fun n _ _ => her0 i n).trans (hers i)
      linarith
    have h3 := shiftLE_of_near (a := u i) (W := W i) (E := fun n => d n + er i n) (q := 3 / 4) (by norm_num) (fun n => add_nonneg (hd0 n) (her0 i n))
      ((hsh i t).mono hrR le_rfl) hE (by
      intro n _ _
      set n' := n + t • E99Hoop.Lat.E i
      have h5 : ∀ n, ‖W i n - M * u i n‖ ≤ d n + er i n := fun n => by
        have e3 : W i n - M * u i n = ((h n : ℂ) - M) * u i n + (W i n - (h n : ℂ) * u i n) := by ring
        rw [e3]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, hu, mul_one]
      calc 3 / 4 * ‖u i n' - u i n‖ ≤ ‖M‖ * ‖u i n' - u i n‖ := by gcongr
        _ = ‖(W i n' - W i n) + ((W i n - M * u i n) - (W i n' - M * u i n'))‖ := by
          rw [← norm_mul]
          congr 1
          ring
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans (add_le_add (h5 n) (h5 n')))))
    refine le_trans h3 (le_of_eq ?_)
    rw [hKu]
    ring
  have hrR' : R ≤ r := by rw [hr]; linarith
  have hr2 : R ^ 2 ≤ r ^ 2 := by gcongr
  have hrp : rp ≤ r := ((le_max_left _ _).trans ((le_max_left _ _).trans hR)).trans hrR'
  obtain ⟨l, c, hc1, hc2, hl, hs⟩ := hP r hrp u (Ku * K) (by positivity) (k3.trans (by gcongr)) hu hprod hush (fun i =>
    ((Finset.sum_le_sum_of_subset_of_nonneg (HX_mono hrR) fun n _ _ => norm_nonneg _).trans (near1 i)).trans (by gcongr))
  refine ⟨l, c, hc1, hc2, (mul_le_mul_of_nonneg_left hrR' (abs_nonneg l)).trans hl, fun i => ?_⟩
  have h5 : ∑ n ∈ HX (105 / 100 * R), ‖wv δ u i n - plane l c i n‖ ≤ ∑ n ∈ HX (105 / 100 * R), (4 * d n + ‖u i n - plane l c i n‖) := by
    refine Finset.sum_le_sum fun n _ => ?_
    refine (norm_sub_le_norm_sub_add_norm_sub _ (u i n) _).trans (add_le_add (hcut i n) le_rfl)
  refine h5.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h6 : ∑ n ∈ HX (105 / 100 * R), d n ≤ Cn * 3 * K :=
    (Finset.sum_le_sum_of_subset_of_nonneg (HX_mono (by rw [hr]; linarith)) fun n _ _ => hd0 n).trans hds
  have h7 : ∑ n ∈ HX (105 / 100 * R), ‖u i n - plane l c i n‖ ≤ Cp * (Ku * K) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (HX_mono (by rw [hr]; linarith)) fun n _ _ => norm_nonneg _).trans (hs i)
  linarith

end

end E99Hoop.Lat
