module

public import E99Hoop.Wall.Slides
public import E99Hoop.Wall.Statements

@[expose] public section

/-!
# The frequency of the depths at a good tilt, a short proof

No area and no measure. A primitive lattice vector `u` of small height `η > 0` (`Slides.exists_latVec_height_small`, divided by its gcd) and a partner `v` (Bézout)
are a basis; the sites `n v + m u` with depth in `(lo, hi]` over a stretch of length `M` are, up to the ends, those with `n` in an interval of length `Mη/(√3/2)`
and, for each `n`, with `m` in an interval of length `(hi - lo)/η`.
-/

open scoped EuclideanGeometry
open Real Filter Finset

namespace E99Hoop.Slim.S08

noncomputable section

theorem depthSites_finite' (τ : ℝ) (o : ℝ²) (s N lo hi : ℝ) : (depthSites τ o s N lo hi).Finite := by
  refine ((sep_unitLattice τ o).finite_inter ((PiLp.antilipschitzWith_ofLp 2 _).isBounded_preimage (Metric.isBounded_Icc ![s, -hi] ![s + N, -lo]))).subset ?_
  rintro p ⟨⟨hp, h1, h2⟩, h3, h4⟩
  exact ⟨hp, Fin.forall_fin_two.2 ⟨h1, neg_le.1 h4⟩, Fin.forall_fin_two.2 ⟨h2.le, (lt_neg.1 h3).le⟩⟩

/-- The integers in a half-open interval of length `l`. -/
theorem cI (a : ℝ) {l : ℝ} (h : 0 ≤ l) : l - 1 ≤ ((Ico ⌈a⌉ ⌈a + l⌉).card : ℝ) ∧ ((Ico ⌈a⌉ ⌈a + l⌉).card : ℝ) ≤ l + 1 := by
  have h1 : ((⌈a + l⌉ - ⌈a⌉).toNat : ℝ) = ⌈a + l⌉ - ⌈a⌉ := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.2 (Int.ceil_mono (le_add_of_nonneg_right h)))
  rw [Int.card_Ico, h1]
  constructor <;> linarith [Int.le_ceil a, Int.ceil_lt_add_one a, Int.le_ceil (a + l), Int.ceil_lt_add_one (a + l)]

theorem freq' {τ lo hi : ℝ} (hτ : GoodTilt τ) (hl : lo ≤ hi) (s : ℝ → ℝ) (r : ℝ) :
    Tendsto (fun N => √3 / 2 * ((depthSites τ 0 (s N) (N + r) lo hi).ncard : ℝ) / N) atTop (nhds (hi - lo)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  -- the basis: `u = (x, y)` of height `η`, `v = (z, -w)` of height `h`
  obtain ⟨_, ⟨i, j, rfl⟩, h0, h1⟩ := Slides.exists_latVec_height_small hτ (half_pos hε)
  have hg : 0 < i.gcd j := Nat.pos_of_ne_zero fun h => by simp [Int.gcd_eq_zero_iff.1 h] at h0
  obtain ⟨x, y, hc, hi', hj⟩ := Int.exists_gcd_one hg
  obtain ⟨w, z, hb⟩ := Int.isCoprime_iff_gcd_eq_one.2 hc
  have hD := cross_basis τ
  have hD0 : 0 < √3 / 2 := by positivity
  simp only [cross, e_zero_coord, e_one_coord] at hD
  generalize √3 / 2 = D at hD hD0 ⊢
  obtain ⟨η, hη⟩ : ∃ η, η = x * sin τ + y * sin (τ + π / 3) := ⟨_, rfl⟩
  have h2 : ((i : ℝ) • e τ + (j : ℝ) • e (τ + π / 3)) 1 = i.gcd j * η := by
    have h3 : (i : ℝ) = x * i.gcd j := by exact_mod_cast hi'
    have h4 : (j : ℝ) = y * i.gcd j := by exact_mod_cast hj
    simp only [PiLp.add_apply, PiLp.smul_apply, e_one_coord, smul_eq_mul]
    linear_combination sin τ * h3 + sin (τ + π / 3) * h4 - (i.gcd j : ℝ) * hη
  rw [h2] at h0 h1
  have hη0 := pos_of_mul_pos_right h0 (Nat.cast_nonneg _)
  replace h1 := (le_mul_of_one_le_left hη0.le (Nat.one_le_cast.2 hg)).trans_lt h1
  let h := z * sin τ - w * sin (τ + π / 3)
  let a := x * cos τ + y * cos (τ + π / 3)
  let f (c : Σ _ : ℤ, ℤ) : ℝ² := 0 + (((c.1 * z + c.2 * x : ℤ) : ℝ) • e τ + ((c.2 * y - c.1 * w : ℤ) : ℝ) • e (τ + π / 3))
  have hb' : (w : ℝ) * x + z * y = 1 := by exact_mod_cast hb
  have f1 (c) : (f c) 1 = c.1 * h + c.2 * η := by
    simp [f, h, hη]
    ring
  have f0 (c) : η * (f c) 0 = c.1 * D + (f c) 1 * a := by
    rw [f1]
    simp [f, h, hη, a, ← hD]
    linear_combination (c.1 : ℝ) * (cos τ * sin (τ + π / 3) - sin τ * cos (τ + π / 3)) * hb'
  have fi : Function.Injective f := fun c d hcd => by
    have e0 := f0 c
    have e1 := f1 c
    rw [hcd] at e0 e1
    have h2 : (c.1 : ℝ) = d.1 := mul_right_cancel₀ hD0.ne' (by linarith [f0 d])
    rw [h2] at e1
    have h3 : (c.2 : ℝ) = d.2 := mul_right_cancel₀ hη0.ne' (by linarith [f1 d])
    exact Sigma.ext (by exact_mod_cast h2) (heq_of_eq (by exact_mod_cast h3))
  let C := (|lo| + |hi|) * |a|
  have hC : 0 ≤ C := by positivity
  let L := (hi - lo) / η
  have hH := sub_nonneg.2 hl
  have hL : 0 ≤ L := div_nonneg hH hη0.le
  have hL' : L * η = hi - lo := div_mul_cancel₀ _ hη0.ne'
  have bd {t : ℝ} (h1 : lo < -t) (h2 : -t ≤ hi) : -C ≤ t * a ∧ t * a ≤ C := abs_le.1 (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.2 (by constructor <;> linarith [neg_abs_le lo, le_abs_self hi, abs_nonneg lo, abs_nonneg hi])) (abs_nonneg a))
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 * C / η - r),
    eventually_gt_atTop ((|r| * (hi - lo + η) + (2 * C + D) * (L + 1)) / (ε / 2))] with N n0 n1 n2
  rw [sub_le_iff_le_add, div_le_iff₀ hη0] at n1
  rw [div_lt_iff₀ (half_pos hε)] at n2
  generalize s N = s
  generalize hM : N + r = M at n1 ⊢
  -- the sites of a stretch that is longer by `2σ/η`
  let R (σ : ℝ) := Ico ⌈(s * η - σ) / D⌉ ⌈(s * η - σ) / D + (M * η + 2 * σ) / D⌉
  let T (σ : ℝ) := (R σ).sigma fun n : ℤ => Ico ⌈(-hi - n * h) / η⌉ ⌈(-hi - n * h) / η + L⌉
  have mT (σ c) : c ∈ T σ ↔ (s * η - σ ≤ c.1 * D ∧ c.1 * D < s * η - σ + (M * η + 2 * σ)) ∧ -hi - c.1 * h ≤ c.2 * η ∧ c.2 * η < -hi - c.1 * h + (hi - lo) := by
    simp only [T, R, L, mem_sigma, mem_Ico, Int.ceil_le, Int.lt_ceil, ← add_div, div_le_iff₀, lt_div_iff₀, hD0, hη0]
  have cT (σ : ℝ) (hσ : 0 ≤ M * η + 2 * σ) : D * (T σ).card ≤ (M * η + 2 * σ + D) * (L + 1) ∧
      (M * η + 2 * σ - D) * L - (M * η + 2 * σ + D) ≤ D * (T σ).card := by
    obtain ⟨q1, q2⟩ : _ ≤ ((R σ).card : ℝ) ∧ ((R σ).card : ℝ) ≤ _ := cI _ (div_nonneg hσ hD0.le)
    have k1 := card_nsmul_le_sum (R σ) _ _ fun n _ => (cI ((-hi - n * h) / η) hL).1
    have k2 := sum_le_card_nsmul (R σ) _ _ fun n _ => (cI ((-hi - n * h) / η) hL).2
    rw [nsmul_eq_mul, ← Nat.cast_sum, ← card_sigma] at k1 k2
    rw [sub_le_iff_le_add, div_le_iff₀ hD0] at q1
    rw [← sub_le_iff_le_add, le_div_iff₀ hD0] at q2
    constructor <;> nlinarith
  have up : (depthSites τ 0 s M lo hi).ncard ≤ (T C).card := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ fi]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨⟨⟨i, j, rfl⟩, h1, h2⟩, h3, h4⟩
    obtain ⟨c, e⟩ : ∃ c, 0 + ((i : ℝ) • e τ + (j : ℝ) • e (τ + π / 3)) = f c := ⟨⟨i * y - j * x, z * j + w * i⟩, by
      simp only [f]
      congr 4
      · linear_combination -i * hb
      · linear_combination -j * hb⟩
    rw [e] at h1 h2 h3 h4 ⊢
    refine ⟨c, (mT _ _).2 ?_, rfl⟩
    constructor <;> constructor <;>
      linarith [bd h3 h4 |>.1, bd h3 h4 |>.2, f0 c, f1 c, mul_le_mul_of_nonneg_left h1 hη0.le, mul_lt_mul_of_pos_left h2 hη0]
  have low : (T (-C)).card ≤ (depthSites τ 0 s M lo hi).ncard := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ fi]
    refine Set.ncard_le_ncard ?_ (depthSites_finite' _ _ _ _ _ _)
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (mT _ _).1 hc
    have e1 := f1 c
    have e2 := bd (t := (f c) 1) (by linarith) (by linarith)
    have e0 := f0 c
    exact ⟨⟨⟨_, _, rfl⟩, le_of_mul_le_mul_left (by linarith) hη0, lt_of_mul_lt_mul_left (by linarith) hη0.le⟩, by linarith, by linarith⟩
  have u1 := (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 up) hD0.le).trans (cT C (by linarith)).1
  have u2 := (cT (-C) (by linarith)).2.trans (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 low) hD0.le)
  have u3 : M * η * L = M * (hi - lo) := by rw [← hL']; ring
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ n0, div_lt_iff₀ n0]
  subst hM
  constructor <;> linarith [mul_le_mul_of_nonneg_right (neg_abs_le r) hH, mul_le_mul_of_nonneg_right (le_abs_self r) hH,
    mul_le_mul_of_nonneg_right (le_abs_self r) hη0.le, mul_lt_mul_of_pos_left h1 n0]

end

end E99Hoop.Slim.S08
