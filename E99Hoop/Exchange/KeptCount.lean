module

public import E99Hoop.Exchange.WindowSetup
public import E99Hoop.Cut.Main
public import E99Hoop.Cut.CountAbove
public import E99Hoop.Poly.Triangulated

@[expose] public section

/-!
# The count above the cut in a window at the rim (Lemma 5.4 of the text; Lean push HEXCH, helper G)

* `keptCount : KeptCount`: if a unit lattice fits the hoop on the collar of the window, there is a cut in the collar above which the area of the hull is paid for by the kept
  points and the excess near the window, up to `C h R ρ`. From `cutLemma` (`Cut/Main.lean`) and `IsCut.count_above` (`Cut/CountAbove.lean`), both of push HCUT.
* `Win.slab_subset_hull`: the collar lies in the hull. `Win.lvl_le`: the hull has levels at most `1.1 √D` in every window.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop.Exchange

noncomputable section

namespace Win

variable {A : Finset ℝ²} {o : ℝ²}

theorem pos_centre (o : ℝ²) (R x : ℝ) : pos (o + R • e x) (x - π / 2) o = 0 := by
  rw [pos, sub_add_cancel_left, inner_neg_left, real_inner_smul_left, inner_e_e, sub_sub_cancel, Real.cos_pi_div_two, mul_zero, neg_zero]

theorem lvl_centre (o : ℝ²) (R x : ℝ) : lvl (o + R • e x) (x - π / 2) o = -R := by
  rw [lvl, sub_add_cancel_left, inner_neg_left, real_inner_smul_left, sub_add_cancel, inner_e_e, sub_self, Real.cos_zero, mul_one]

/-- The distance from the centre in the coordinates of a window. -/
theorem dist_sq (o : ℝ²) (R x : ℝ) (z : ℝ²) :
    dist z o ^ 2 = pos (o + R • e x) (x - π / 2) z ^ 2 + (lvl (o + R • e x) (x - π / 2) z + R) ^ 2 := by
  rw [dist_sq_pos_lvl (o + R • e x) (x - π / 2) z o, pos_centre, lvl_centre, sub_zero, sub_neg_eq_add]

/-- The hull has levels at most `1.1 √D`. -/
theorem lvl_le (h : RoundAt A o) (x : ℝ) {z : ℝ²} (hz : z ∈ hull A) :
    lvl (o + radius A • e x) (x - π / 2) z ≤ 11 / 10 * √(Metric.diam (A : Set ℝ²)) := by
  have h1 := h.outer z hz
  have h2 := (abs_le.1 (abs_lvl_sub_le (o + radius A • e x) (x - π / 2) z o)).2
  rw [lvl_centre, sub_neg_eq_add] at h2
  rw [radius] at *
  linarith

/-- **The collar lies in the hull.** -/
theorem slab_subset_hull (h : RoundAt A o) (x : ℝ) {η ρ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 8) (hρ : 0 < ρ) (hρ1 : ρ ≤ η / 10)
    (hD : 5 ≤ η * ρ * √(Metric.diam (A : Set ℝ²))) :
    slab (o + radius A • e x) (x - π / 2) (3 / 5 * (radius A * ρ)) (-(3 * η * (radius A * ρ))) (-(η / 2 * (radius A * ρ))) ⊆ hull A := by
  intro z hz
  obtain ⟨h1, h2, h3⟩ := mem_slab.1 hz
  apply h.inside
  have h4 := dist_sq o (radius A) x z
  have hD0 : 0 ≤ Metric.diam (A : Set ℝ²) := Metric.diam_nonneg
  have hs := Real.sq_sqrt hD0
  have hs0 := Real.sqrt_nonneg (Metric.diam (A : Set ℝ²))
  have hR : radius A = √(Metric.diam (A : Set ℝ²)) ^ 2 / 2 := by rw [radius, hs]
  change dist z o ≤ radius A - _
  generalize pos (o + radius A • e x) (x - π / 2) z = p at *
  generalize lvl (o + radius A • e x) (x - π / 2) z = l at *
  generalize √(Metric.diam (A : Set ℝ²)) = s at *
  generalize radius A = R at *
  have hηρ0 : 0 < η * ρ := mul_pos hη hρ
  have hηρ : η * ρ ≤ 1 / 640 := by
    calc η * ρ ≤ 1 / 8 * (1 / 80) := mul_le_mul hη1 (by linarith) hρ.le (by norm_num)
      _ = _ := by norm_num
  have hs1 : 3200 ≤ s := by linarith [mul_le_mul_of_nonneg_right hηρ hs0]
  have hR0 : 0 < R := by rw [hR]; positivity
  have hRs : 11 / 10 * s ≤ R := by rw [hR]; linarith [mul_le_mul_of_nonneg_right hs1 hs0, sq s]
  have e1 : p ^ 2 ≤ (3 / 5 * (R * ρ)) ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have e2 : 0 ≤ l + R := by
    have := mul_le_mul_of_nonneg_right hηρ hR0.le
    linarith
  have e3 : (l + R) ^ 2 ≤ (R - η / 2 * (R * ρ)) ^ 2 := pow_le_pow_left₀ e2 (by linarith) 2
  -- `11/5 s ≤ 9/10 ηρ R`
  have e4 : 11 / 5 * s ≤ 9 / 10 * (η * ρ) * R := by
    rw [hR]
    have := mul_le_mul_of_nonneg_right hD hs0
    linarith [sq s]
  have e5 : (3 / 5 * (R * ρ)) ^ 2 + (R - η / 2 * (R * ρ)) ^ 2 ≤ R ^ 2 * (1 - 9 / 10 * (η * ρ)) := by
    have k1 : ρ ^ 2 ≤ η * ρ / 10 := by linarith [mul_le_mul_of_nonneg_right hρ1 hρ.le, sq ρ]
    have k2 : (η * ρ) ^ 2 ≤ η * ρ / 640 := by linarith [mul_le_mul_of_nonneg_right hηρ hηρ0.le, sq (η * ρ)]
    have k3 : (3 / 5 * (R * ρ)) ^ 2 + (R - η / 2 * (R * ρ)) ^ 2 = R ^ 2 * (9 / 25 * ρ ^ 2 + (1 - η * ρ + (η * ρ) ^ 2 / 4)) := by ring
    rw [k3]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg R)
  refine le_of_sq_le_sq ?_ (by linarith)
  rw [h4]
  have e6 := mul_le_mul_of_nonneg_left e4 hR0.le
  have e7 : (R - 11 / 10 * s) ^ 2 = R ^ 2 - R * (11 / 5 * s) + (11 / 10 * s) ^ 2 := by ring
  have e8 : R ^ 2 * (1 - 9 / 10 * (η * ρ)) = R ^ 2 - R * (9 / 10 * (η * ρ) * R) := by ring
  rw [e7]
  rw [e8] at e5
  linarith [sq_nonneg (11 / 10 * s)]

theorem le_of_sq_eq {r a b t : ℝ} (h : r ^ 2 = a ^ 2 + b ^ 2) (h1 : |a| + |b| ≤ t) : r ≤ t := by
  have h2 := abs_nonneg a
  have h3 := abs_nonneg b
  refine le_trans (abs_le_of_sq_le_sq ?_ (add_nonneg h2 h3) |> (le_abs_self r).trans) h1
  rw [h, ← sq_abs a, ← sq_abs b, add_sq]
  linarith [mul_nonneg h2 h3]

end Win

open Win

/-- **The count above the cut in a window** (Lemma 5.4). -/
theorem keptCount : KeptCount := by
  obtain ⟨C₁, H₁⟩ := cutLemma
  obtain ⟨C₂, hC₂, H₂⟩ := IsCut.count_above
  refine ⟨6 * C₂, by positivity, fun h hh hh1 => ?_⟩
  set c₁ := |C₁| + 1 with hc₁
  have hc0 : 1 ≤ c₁ := by linarith [abs_nonneg C₁]
  refine ⟨min (1 / 100) (h ^ 2 / (4 * c₁)), by positivity, fun κ ρ hκ hκ1 hρ hρ1 => ?_⟩
  have hκ2 : κ ≤ 1 / 100 := hκ1.trans (min_le_left _ _)
  have hκ3 : κ * (4 * c₁) ≤ h ^ 2 := (le_div_iff₀ (by positivity)).1 (hκ1.trans (min_le_right _ _))
  have hhρ : 0 < h * ρ := mul_pos hh hρ
  refine ⟨max 400 (max ((5 / (h * ρ)) ^ 2) ((800 + 4 * c₁) / (h * ρ))), ?_⟩
  intro A k v o 𝒯 hA hopt hround hdel hD x θl ol hfit
  have hD1 : 400 ≤ Metric.diam (A : Set ℝ²) := (le_max_left _ _).trans hD
  have hD2 : (5 / (h * ρ)) ^ 2 ≤ Metric.diam (A : Set ℝ²) := ((le_max_left _ _).trans (le_max_right _ _)).trans hD
  have hD3 : (800 + 4 * c₁) / (h * ρ) ≤ Metric.diam (A : Set ℝ²) := ((le_max_right _ _).trans (le_max_right _ _)).trans hD
  have hsq : 5 ≤ h * ρ * √(Metric.diam (A : Set ℝ²)) := by
    have h1 := Real.le_sqrt_of_sq_le hD2
    rwa [div_le_iff₀ hhρ, mul_comm] at h1
  have hadm := (hA.admissible hopt hdel).1
  have hcollar := slab_subset_hull hround x hh hh1 hρ hρ1 hsq
  have hlvl : ∀ z ∈ hull A, lvl (o + radius A • e x) (x - π / 2) z ≤ h * (radius A * ρ) := by
    intro z hz
    refine (lvl_le hround x hz).trans ?_
    have h1 := Real.sq_sqrt (Metric.diam_nonneg (s := (A : Set ℝ²)))
    have h2 := Real.sqrt_nonneg (Metric.diam (A : Set ℝ²))
    have h3 : h * (radius A * ρ) = h * ρ * √(Metric.diam (A : Set ℝ²)) * √(Metric.diam (A : Set ℝ²)) / 2 := by
      rw [radius]
      nth_rewrite 1 [← h1]
      ring
    rw [h3]
    nlinarith
  -- `L = Rρ`
  set L := radius A * ρ with hL
  have hLh : 400 + 2 * c₁ ≤ h * L := by
    rw [div_le_iff₀ hhρ] at hD3
    rw [hL, radius]
    linarith
  have hL1 : 3200 ≤ L := by nlinarith
  have hsub : ∀ (a b : ℝ), slab (o + radius A • e x) (x - π / 2) (L * (1 - 2 * h) / 2 + 10) a b ⊆ slab (o + radius A • e x) (x - π / 2) (3 / 5 * L) a b :=
    fun a b z hz => ⟨hz.1.trans (by nlinarith), hz.2⟩
  have hclean : CleanOn 𝒯 (slab (o + radius A • e x) (x - π / 2) (L * (1 - 2 * h) / 2 + 10) (-(3 * h * L)) (-(h / 2 * L))) := by
    refine ⟨fun T hT _ => hadm T hT, ?_⟩
    rw [hdel.cover]
    exact (hsub _ _).trans hcollar
  obtain ⟨c, hc1, hc2, hcut⟩ := H₁ A 𝒯 (fun p hp q hq => hA.sep p hp q hq) hdel (o + radius A • e x) (x - π / 2) (L * (1 - 2 * h)) (-(3 * h * L)) (-(h / 2 * L))
    κ (κ * L ^ 2) θl ol (by nlinarith) (by nlinarith) hκ.le hκ2 (by positivity) hclean (hfit.mono (hsub _ _) le_rfl le_rfl)
  set Q : Cut := ⟨θl, ol, o + radius A • e x, x - π / 2, L * (1 - 2 * h), κ, c⟩ with hQ
  refine ⟨Q, ⟨rfl, rfl, rfl, rfl, by change _ ≤ c; linarith, by change c ≤ _; linarith⟩, rfl, fun d hsk hgen => ?_⟩
  -- the error of the cut
  have hE : C₁ * (κ * (L * (1 - 2 * h)) + κ * L ^ 2 / (-(h / 2 * L) - -(3 * h * L)) + 1) ≤ h * L := by
    have h1 : κ * L ^ 2 / (-(h / 2 * L) - -(3 * h * L)) = κ * L / (5 / 2 * h) := by
      have : -(h / 2 * L) - -(3 * h * L) = 5 / 2 * h * L := by ring
      rw [this]
      field_simp
    rw [h1]
    have hκL : 0 < κ * L := by positivity
    have h2 : κ * (L * (1 - 2 * h)) ≤ κ * L := by nlinarith
    have h3 : 0 ≤ κ * (L * (1 - 2 * h)) := mul_nonneg hκ.le (mul_nonneg (by linarith) (by linarith))
    have h4 : c₁ * (κ * L) ≤ h * L / 32 := by
      have : κ * (4 * c₁) * L ≤ h ^ 2 * L := mul_le_mul_of_nonneg_right hκ3 (by linarith)
      nlinarith
    have h5 : c₁ * (κ * L / (5 / 2 * h)) ≤ h * L / 10 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      have : κ * (4 * c₁) * L ≤ h ^ 2 * L := mul_le_mul_of_nonneg_right hκ3 (by linarith)
      linarith
    have h6 : 0 ≤ κ * L / (5 / 2 * h) := by positivity
    have h7 : C₁ ≤ c₁ := (le_abs_self C₁).trans (by linarith)
    calc _ ≤ c₁ * (κ * (L * (1 - 2 * h)) + κ * L / (5 / 2 * h) + 1) := mul_le_mul_of_nonneg_right h7 (by linarith)
      _ ≤ c₁ * (κ * L + κ * L / (5 / 2 * h) + 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ h * L := by
        rw [mul_add, mul_add]
        linarith
  have hcount := H₂ A 𝒯 Q _ (4 * (h * L)) (fun p hp q hq => hA.sep p hp q hq) hdel (by change 1 ≤ L * (1 - 2 * h); nlinarith) hκ.le hκ2 (by linarith) hcut
    (fun T hT _ => hadm T hT) (fun y hy _ _ => by
      have h1 := hlvl y (subset_convexHull ℝ _ (Finset.mem_coe.2 hy))
      change lvl _ _ y ≤ c + _
      linarith) d hsk hgen
  -- the triangles of `𝒯⁺` have their centroids in the ball
  have hsum : ∑ T ∈ Q.up 𝒯, exF T ≤ exIn 𝒯 (Metric.closedBall (o + radius A • e x) (radius A * ((1 / 2 + 8 * h) * ρ))) := by
    classical
    unfold exIn
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T hT _ => (hadm T (Finset.mem_filter.1 hT).1).exF_nonneg
    obtain ⟨hT1, hTA, hTc, p, hp, hpa⟩ := Cut.mem_up.1 hT
    refine Finset.mem_filter.2 ⟨hT1, ?_⟩
    have hT3 := (hdel.triple T hT1).2.1
    have hcen := Limit.centroid_mem hT3
    have h1 : |pos (o + radius A • e x) (x - π / 2) (centroid T)| ≤ L * (1 - 2 * h) / 2 := hTc
    have h2 := hlvl _ (convexHull_mono (Finset.coe_subset.2 (hdel.triple T hT1).1) hcen)
    have h3 : c - 1 / 100 < lvl (o + radius A • e x) (x - π / 2) p := hpa.lv_gt hκ2
    have h4 := (abs_le.1 (abs_lvl_sub_le (o + radius A • e x) (x - π / 2) p (centroid T))).2
    have h5 := hTA.dist_le_two_of_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 hp)) hcen
    have h6 := dist_sq_pos_lvl (o + radius A • e x) (x - π / 2) (centroid T) (o + radius A • e x)
    have k1 : pos (o + radius A • e x) (x - π / 2) (o + radius A • e x) = 0 := by rw [pos, sub_self, inner_zero_left]
    have k2 : lvl (o + radius A • e x) (x - π / 2) (o + radius A • e x) = 0 := by rw [lvl, sub_self, inner_zero_left]
    rw [k1, k2, sub_zero, sub_zero] at h6
    generalize pos (o + radius A • e x) (x - π / 2) (centroid T) = a at *
    generalize lvl (o + radius A • e x) (x - π / 2) (centroid T) = b at *
    have h7 : |b| ≤ 3 * (h * L) := abs_le.2 ⟨by linarith, by linarith⟩
    rw [Metric.mem_closedBall]
    have h8 : radius A * ((1 / 2 + 8 * h) * ρ) = L / 2 + 8 * (h * L) := by rw [hL]; ring
    rw [h8]
    exact le_of_sq_eq h6 (by linarith)
  have hfin : C₂ * (C₁ * (κ * (L * (1 - 2 * h)) + κ * L ^ 2 / (-(h / 2 * L) - -(3 * h * L)) + 1) + 4 * (h * L) + 1) ≤ 6 * C₂ * h * L := by
    calc _ ≤ C₂ * (h * L + 4 * (h * L) + h * L) := mul_le_mul_of_nonneg_left (by linarith) hC₂
      _ = _ := by ring
  refine le_trans (le_of_eq ?_) (hcount.trans (add_le_add hsum hfin))
  simp only [topPart, kept, keptRim, measureReal_def]

end

end E99Hoop.Exchange
