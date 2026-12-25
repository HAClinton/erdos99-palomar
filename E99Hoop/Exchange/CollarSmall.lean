module

public import E99Hoop.Exchange.WindowSetup
public import E99Hoop.Cut.Good
public import E99Hoop.Price.RimLimit
public import E99Hoop.Lattice.Main

@[expose] public section

/-!
# The exchange: Lemma 2.3 (i), (ii) at the rim (helper F of Lean push HEXCH)

**`collarSmall : CollarSmall`**. At almost every angle of the trace of a class, `Price.collar_of` (Lemma 2.3 (i), first half of (ii)) with `Price.rim_collar_small` gives a
lattice on the collar of every small window, with `R · tiltDist` bounded for each window (`good_scale`). New here is `ρK(x, ρ) → 0`:

* `disk_sub`: the collars of the windows `t` and `u`, `t/2 ≤ u ≤ t`, have a disk of radius `ht/2` in common;
* `compare`: so by Theorem D5 their lattices differ by at most `Cσ/(h R t)` in direction;
* `halving`: going down through `ρ₀ 2^(-j)` the bound for `Rρ · tiltDist` halves at each step, up to `Cσ/h`.

Used: `Price/Collar.lean`, `Price/RimLimit.lean`, `Price/RimTilt.lean` (push HPRICE), `Lattice/Main.lean` (push HD2).
-/

open scoped EuclideanGeometry Topology
open Real MeasureTheory Filter

namespace E99Hoop.Exchange

noncomputable section

namespace ColSm

/-- The collar of a window of width `t` (in the scale of the hoop) at the point `z₀` of the rim. -/
def col (z₀ : ℝ²) (φ h t : ℝ) : Set ℝ² := slab z₀ φ (3 / 5 * t) (-(3 * h * t)) (-(h / 2 * t))

/-- The collars of the windows `t` and `u`, `t/2 ≤ u ≤ t`, have a disk of radius `ht/2` in common. -/
theorem disk_sub (z₀ : ℝ²) (φ : ℝ) {h t u : ℝ} (hh : 0 < h) (hh8 : h ≤ 1 / 8) (ht : 0 < t) (h1 : t / 2 ≤ u) (h2 : u ≤ t) :
    Metric.closedBall (z₀ + (-(h * t)) • e (φ + π / 2)) (h * t / 2) ⊆ col z₀ φ h u := by
  intro z hz
  rw [Metric.mem_closedBall] at hz
  have p0 : pos z₀ φ (z₀ + (-(h * t)) • e (φ + π / 2)) = 0 := by
    rw [pos, add_sub_cancel_left, real_inner_smul_left, inner_e_e, add_sub_cancel_left, Real.cos_pi_div_two, mul_zero]
  have l0 : lvl z₀ φ (z₀ + (-(h * t)) • e (φ + π / 2)) = -(h * t) := by
    rw [lvl, add_sub_cancel_left, real_inner_smul_left, inner_e_e, sub_self, Real.cos_zero, mul_one]
  have p1 := (abs_pos_sub_le z₀ φ z (z₀ + (-(h * t)) • e (φ + π / 2))).trans hz
  have l1 := abs_le.1 ((abs_lvl_sub_le z₀ φ z (z₀ + (-(h * t)) • e (φ + π / 2))).trans hz)
  rw [p0, sub_zero] at p1
  rw [l0] at l1
  have e1 : h * t ≤ 1 / 8 * t := mul_le_mul_of_nonneg_right hh8 ht.le
  have e2 : h * (t / 2) ≤ h * u := mul_le_mul_of_nonneg_left h1 hh.le
  have e3 : h * u ≤ h * t := mul_le_mul_of_nonneg_left h2 hh.le
  refine mem_slab.2 ⟨p1.trans (by linarith), ?_, ?_⟩
  · linarith [l1.1]
  · linarith [l1.2]

/-- The lattice of direction `d n` fits the hoop `A n` on the collar of the window of width `ρ` at the angle `x`, for large `n`. -/
def FitsCol (A : ℕ → Finset ℝ²) (o : ℕ → ℝ²) (x h σ ε ρ : ℝ) (d : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∃ oL : ℝ², Fits (unitLattice (d n) oL) (A n : Set ℝ²)
    (col (o n + radius (A n) • e x) (x - π / 2) h (radius (A n) * ρ)) σ (ε * (radius (A n) * ρ) ^ 2)

/-- Lemma 2.3 (i) and the first half of (ii), for every small window. -/
theorem good_scale {A : ℕ → Finset ℝ²} (hA : HoopSeq A) (L : HoopLimit A) {i : L.ι} {x h : ℝ} (hi : HasTrace (L.E i) x)
    (hm : Tendsto (fun r : ℝ => (L.μ.restrict (Metric.ball 0 1)).real (Metric.closedBall (e x) r) / (2 * r)) (𝓝[>] 0) (𝓝 0))
    (hh : 0 < h) (hh8 : h ≤ 1 / 8) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ ρ₁ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₁ → ∃ d : ℕ → ℝ, Limit.Near (fun n => radius (A n)) d (L.dir i) ∧ FitsCol A L.o x h σ ε ρ d := by
  obtain ⟨ϑ, hϑ, hc⟩ := Price.collar_of oneLatticeChain latticeUnique (3 / 5) (-(3 * h)) (-(h / 2)) (h / 4) (by norm_num) (by linarith) (by positivity)
    σ hσ ε hε
  obtain ⟨ρ₁, hρ₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (Price.rim_collar_small hh hh8 hm hi hϑ)
  refine ⟨ρ₁, hρ₁, fun ρ hρ hρ1 => ?_⟩
  have s1 := hsub ⟨hρ, hρ1⟩
  simp only [Set.mem_ofPred_eq] at s1
  obtain ⟨d, h1, h2⟩ := hc A hA L i (e x) (x - π / 2) ρ hρ s1.1
    (by rw [measureReal_def, ← Measure.restrict_eq_self _ s1.1, ← measureReal_def]; exact s1.2.1) s1.2.2
  refine ⟨d, h1, h2.mono fun n ⟨oL, hn⟩ => ⟨oL, ?_⟩⟩
  have r1 : radius (A n) * (3 / 5 * ρ) = 3 / 5 * (radius (A n) * ρ) := by ring
  have r2 : radius (A n) * (-(3 * h) * ρ) = -(3 * h * (radius (A n) * ρ)) := by ring
  have r3 : radius (A n) * (-(h / 2) * ρ) = -(h / 2 * (radius (A n) * ρ)) := by ring
  rw [r1, r2, r3] at hn
  exact hn

/-- **Two windows of nearly the same width**: by Theorem D5 the directions of their lattices are close. -/
theorem compare : ∃ σa > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : ℕ → Finset ℝ²}, HoopSeq A → ∀ (o : ℕ → ℝ²) (x h σ ε ρ ρ' : ℝ) (d d' : ℕ → ℝ), 0 < h → h ≤ 1 / 8 →
    0 ≤ σ → σ ≤ σa → 0 ≤ ε → ε ≤ h ^ 2 / 400 → 0 < ρ → ρ / 2 ≤ ρ' → ρ' ≤ ρ → FitsCol A o x h σ ε ρ d → FitsCol A o x h σ ε ρ' d' →
    ∀ᶠ n in atTop, radius (A n) * ρ * tiltDist (d' n) (d n) ≤ C * (σ / h) := by
  obtain ⟨σa, hσa, Ha, C, hU⟩ := latticeUnique
  refine ⟨σa, hσa, 2 * |C|, by positivity, fun {A} hA o x h σ ε ρ ρ' d d' hh hh8 hσ hσ1 hε0 hε hρ h1 h2 hd hd' => ?_⟩
  have hhρ : 0 < h * ρ / 2 := by positivity
  filter_upwards [hd, hd', hA.radius_top.eventually_gt_atTop 0, hA.radius_top.eventually_ge_atTop (Ha / (h * ρ / 2))] with n ⟨a, ha⟩ ⟨a', ha'⟩ hR hR1
  rw [div_le_iff₀ hhρ] at hR1
  obtain ⟨t, ht⟩ : ∃ t, t = radius (A n) * ρ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = radius (A n) * ρ' := ⟨_, rfl⟩
  rw [← ht] at ha ⊢
  rw [← hu] at ha'
  have ht0 : 0 < t := by rw [ht]; positivity
  have hu1 : t / 2 ≤ u := by
    rw [ht, hu, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h1 hR.le
  have hu2 : u ≤ t := by
    rw [ht, hu]
    exact mul_le_mul_of_nonneg_left h2 hR.le
  have hH : Ha ≤ h * t / 2 := by
    rw [ht]
    linarith
  have hH0 : 0 < h * t / 2 := by positivity
  have hm : ε * t ^ 2 ≤ (h * t / 2) ^ 2 / 100 := by
    calc ε * t ^ 2 ≤ h ^ 2 / 400 * t ^ 2 := mul_le_mul_of_nonneg_right hε (sq_nonneg _)
      _ = _ := by ring
  have hm' : ε * u ^ 2 ≤ (h * t / 2) ^ 2 / 100 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hu2 2) hε0).trans hm
  have key := hU (A n : Set ℝ²) _ (h * t / 2) σ (d' n) (d n) a' a hH hH0 hσ hσ1 (hA.bare n).1
    (ha'.mono (disk_sub _ _ hh hh8 ht0 hu1 hu2) le_rfl hm') (ha.mono (disk_sub _ _ hh hh8 ht0 (by linarith) le_rfl) le_rfl hm)
  calc t * tiltDist (d' n) (d n) ≤ t * (|C| * σ / (h * t / 2)) := by
        refine mul_le_mul_of_nonneg_left (key.trans ?_) ht0.le
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hσ) hH0.le
    _ = 2 * |C| * (σ / h) := by field_simp

/-- One comparison: a bound `k` at the window `ρ` gives `(ρ'/ρ)(k + c)` at the window `ρ'`, here with a bound `q` for `ρ'/ρ`. -/
theorem step {r ρ ρ' k c q t₁ t₂ t₃ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hq : 0 ≤ q) (h2 : ρ' ≤ q * ρ) (ht1 : 0 ≤ t₁) (h3 : t₁ ≤ t₂ + t₃)
    (hc : r * ρ * t₂ ≤ c) (hk : r * ρ * t₃ ≤ k) : r * ρ' * t₁ ≤ q * (k + c) := by
  calc r * ρ' * t₁ ≤ r * (q * ρ) * t₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hr.le) ht1
    _ = q * (r * ρ * t₁) := by ring
    _ ≤ q * (r * ρ * (t₂ + t₃)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) hq
    _ ≤ q * (k + c) := mul_le_mul_of_nonneg_left (by linarith) hq

/-- **`ρK(x, ρ) → 0`**, the iteration. `d ρ` are the directions at the window `ρ`, `δ` those of the class; neighbouring windows differ by at most `c`. -/
theorem halving {R : ℕ → ℝ} (hR : ∀ᶠ n in atTop, 0 < R n) {d : ℝ → ℕ → ℝ} {δ : ℕ → ℝ} {ρ₁ c : ℝ} (hρ₁ : 0 < ρ₁) (hc : 0 ≤ c)
    (h0 : Limit.Near R (d ρ₁) δ)
    (hcmp : ∀ ρ ρ', 0 < ρ → ρ ≤ ρ₁ → ρ / 2 ≤ ρ' → ρ' ≤ ρ → ∀ᶠ n in atTop, R n * ρ * tiltDist (d ρ' n) (d ρ n) ≤ c) {η : ℝ} (hη : 0 < η) :
    ∃ ρ₂ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₂ → ∀ᶠ n in atTop, R n * ρ * tiltDist (d ρ n) (δ n) ≤ 2 * c + η := by
  obtain ⟨K, hK⟩ := h0
  obtain ⟨k, hk⟩ : ∃ k, k = ρ₁ * |K| := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  have hp : ∀ j : ℕ, (0 : ℝ) < (1 / 2) ^ j := fun j => by positivity
  have hp1 : ∀ j : ℕ, ((1 : ℝ) / 2) ^ j ≤ 1 := fun j => pow_le_one₀ (by norm_num) (by norm_num)
  have hj : ∀ j : ℕ, ∀ᶠ n in atTop, R n * ((1 / 2) ^ j * ρ₁) * tiltDist (d ((1 / 2) ^ j * ρ₁) n) (δ n) ≤ (1 / 2) ^ j * k + c := by
    intro j
    induction j with
    | zero =>
      filter_upwards [hK] with n hn
      rw [pow_zero, one_mul, one_mul]
      have h1 : R n * tiltDist (d ρ₁ n) (δ n) ≤ |K| := hn.trans (le_abs_self K)
      have h2 := mul_le_mul_of_nonneg_left h1 hρ₁.le
      rw [← hk] at h2
      linarith
    | succ j ih =>
      have h1 : ((1 : ℝ) / 2) ^ (j + 1) * ρ₁ = 1 / 2 * ((1 / 2) ^ j * ρ₁) := by rw [pow_succ]; ring
      have h2 : 0 < ((1 : ℝ) / 2) ^ j * ρ₁ := mul_pos (hp j) hρ₁
      filter_upwards [ih, hR, hcmp ((1 / 2) ^ j * ρ₁) ((1 / 2) ^ (j + 1) * ρ₁) h2 (mul_le_of_le_one_left hρ₁.le (hp1 j)) (by linarith) (by linarith)]
        with n i1 i2 i3
      refine (step i2 h2 (by norm_num) h1.le (tiltDist_nonneg _ _) (tiltDist_triangle _ _ _) i3 i1).trans (le_of_eq ?_)
      rw [pow_succ]
      ring
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (show 0 < η / (k + 1) by positivity) (show (1 : ℝ) / 2 < 1 by norm_num)
  rw [lt_div_iff₀ (by positivity)] at hJ
  refine ⟨(1 / 2) ^ J * ρ₁, mul_pos (hp J) hρ₁, fun ρ hρ hρJ => ?_⟩
  have hx1 : ρ / ρ₁ ≤ (1 / 2) ^ J := (div_le_iff₀ hρ₁).2 hρJ
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near_of_lt_one (div_pos hρ hρ₁) (hx1.trans (hp1 J)) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have hJj : J ≤ j := Nat.lt_succ_iff.1 ((pow_lt_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).1 (hj1.trans_le hx1))
  rw [lt_div_iff₀ hρ₁, pow_succ] at hj1
  rw [div_le_iff₀ hρ₁] at hj2
  have h2 : 0 < ((1 : ℝ) / 2) ^ j * ρ₁ := mul_pos (hp j) hρ₁
  filter_upwards [hj j, hR, hcmp ((1 / 2) ^ j * ρ₁) ρ h2 (mul_le_of_le_one_left hρ₁.le (hp1 j)) (by linarith) hj2] with n i1 i2 i3
  refine (step i2 h2 zero_le_one (by linarith) (tiltDist_nonneg _ _) (tiltDist_triangle _ _ _) i3 i1).trans ?_
  have h3 : ((1 : ℝ) / 2) ^ j * k ≤ (1 / 2) ^ J * k := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hJj) hk0
  have h4 := hp J
  linarith

end ColSm

open ColSm

/-- **Lemma 2.3 (i), (ii) at the rim**: at almost every angle where the class `i` has the trace, in every small window a unit lattice fits the hoops on the collar
as well as one likes, and its turn against the class is small against `1/(Rρ)`. -/
theorem collarSmall : CollarSmall := by
  obtain ⟨σa, hσa, C, hC, hcmp⟩ := compare
  intro h hh hh8 A hA L i
  filter_upwards [Price.inner_mass_zero L.μ] with x hm hi κ hκ
  obtain ⟨σ, hσd⟩ : ∃ σ, σ = min κ (min σa (κ * h / (4 * (C + 1)))) := ⟨_, rfl⟩
  obtain ⟨ε, hεd⟩ : ∃ ε, ε = min κ (h ^ 2 / 400) := ⟨_, rfl⟩
  have hσ : 0 < σ := by rw [hσd]; exact lt_min hκ (lt_min hσa (by positivity))
  have hε : 0 < ε := by rw [hεd]; exact lt_min hκ (by positivity)
  have hσ1 : σ ≤ κ := by rw [hσd]; exact min_le_left _ _
  have hσ2 : σ ≤ σa := by rw [hσd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hσ3 : σ ≤ κ * h / (4 * (C + 1)) := by rw [hσd]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hε1 : ε ≤ κ := by rw [hεd]; exact min_le_left _ _
  have hε2 : ε ≤ h ^ 2 / 400 := by rw [hεd]; exact min_le_right _ _
  have hc : C * (σ / h) ≤ κ / 4 := by
    rw [le_div_iff₀ (by positivity)] at hσ3
    rw [← mul_div_assoc, div_le_iff₀ hh]
    nlinarith
  obtain ⟨ρ₁, hρ₁, hgood⟩ := good_scale hA L hi hm hh hh8 hσ hε
  choose! d hd1 hd2 using hgood
  obtain ⟨ρ₂, hρ₂, hsmall⟩ := halving (hA.radius_top.eventually_gt_atTop 0) (d := d) hρ₁ (mul_nonneg hC (by positivity)) (hd1 ρ₁ hρ₁ le_rfl)
    (fun ρ ρ' h1 h2 h3 h4 => hcmp hA L.o x h σ ε ρ ρ' (d ρ) (d ρ') hh hh8 hσ.le hσ2 hε.le hε2 h1 h3 h4 (hd2 ρ h1 h2)
      (hd2 ρ' (by linarith) (h4.trans h2))) (show 0 < κ / 2 by positivity)
  filter_upwards [Ioc_mem_nhdsGT (lt_min hρ₁ hρ₂)] with ρ hρ
  filter_upwards [hd2 ρ hρ.1 (hρ.2.trans (min_le_left _ _)), hsmall ρ hρ.1 (hρ.2.trans (min_le_right _ _))] with n ⟨oL, h1⟩ h2
  exact ⟨d ρ n, oL, h1.mono subset_rfl hσ1 (mul_le_mul_of_nonneg_right hε1 (sq_nonneg _)), by linarith⟩

end

end E99Hoop.Exchange
