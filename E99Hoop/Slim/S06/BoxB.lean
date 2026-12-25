module

public import E99Hoop.Box.Closed
public import E99Hoop.Slim.S12.SkinCount
public import E99Hoop.Slim.S12.Star
public import E99Hoop.Slim.S12.Window

@[expose] public section

/-!
# Proposition B with the floor `b` as a parameter

`eAt30`: near 30° the rim structures cost nearly `cStar`, from S12's finite windows of walls (`WallWindow`) and the proofs of `Box/Main`, `Box/LemmaA` with `b` in the place of .2044.
Written by a script.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Slim.S06

noncomputable section

/-- **`cStar ≥ b`** from the wave bound. -/
theorem star {b : ℝ} (hb : 0 < b) (hw : ExistsWave b) : b ≤ cStar := S12.cStarFloor_of (S12.wallWindow_of S12.skinCount) hb hw

section box

open Box

open Box.Mo in
/-- **Lemma A** (9.6), from Lemma 6.4 (`ZigzagWall`), the wave, Lemma 2.3 (ii) (`SideFits`) and Proposition 3.10 at flat points (`PairFloor`). -/
theorem lemmaA_of' {b : ℝ} (hb19 : 19 / 100 ≤ b) (hz : ZigzagWall) (hw : ExistsWave b) (hs : SideFits) (hb : PairFloor b) : LemmaA := by
  intro G R Y o tri μ _ hL K P L x c hx hPL hc hdP hdL hflat hfL hfP
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hlow : b ≤ cStar := star (by linarith) hw
  have hup : cStar ≤ (3 - √3) / 4 := cStarUpper_holds
  obtain ⟨γ, -, hγ⟩ := exists_e_eq (v := ‖c‖⁻¹ • c) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc0.ne'])
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = γ - π / 2 := ⟨_, rfl⟩
  have hν : ‖c‖⁻¹ • c = e (φ + π / 2) := by rw [hγ, hφ, sub_add_cancel]
  have hc1 : c 1 = ‖c‖ * Real.cos φ := by
    have h1 := congrArg (fun v : ℝ² => v 1) hν
    simp only [PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add_pi_div_two] at h1
    rw [← h1, mul_inv_cancel_left₀ hc0.ne']
  rcases le_total (Real.cos φ) (1 / 2) with hsmall | hbig
  · have h1 := hb hL K L P x c hx hPL.symm hc hflat hfL hfP
    have h2 : (1.7 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    have h3 : cStar * Real.cos φ ≤ b := by nlinarith
    rw [hc1]
    nlinarith
  · obtain ⟨η₁, hη₁, C, hC⟩ := zigzag_price hz
    have hcos := Real.cos_le_one φ
    have key : Real.cos φ * cStar ≤ 1 / ‖c‖ := by
      refine Price.density_ge (K := |C|) (k := 4) (by norm_num) hflat.dens fun h hh hh8 => ?_
      set η := min 1 η₁ * h ^ 2 with hηdef
      have hm : 0 < min 1 η₁ := lt_min one_pos hη₁
      have hh1 : h ^ 2 ≤ h := by nlinarith
      have hη : 0 < η := by positivity
      have hηh2 : η ≤ h ^ 2 := by
        have := mul_le_mul_of_nonneg_right (min_le_left 1 η₁) (sq_nonneg h)
        linarith
      have hηη : η ≤ η₁ := by
        have h1 := mul_le_mul_of_nonneg_right (min_le_right 1 η₁) (sq_nonneg h)
        nlinarith
      have hsq : √η ≤ h := by
        rw [← Real.sqrt_sq hh.le]
        exact Real.sqrt_le_sqrt hηh2
      obtain ⟨ℓ₀, hW⟩ := hC η hη hηη
      filter_upwards [scale_price hs hL K hx hc hdP hdL hflat hfL hfP hν hbig hη (by linarith) hW, self_mem_nhdsWithin] with ρ h1 hρ
      have hρ : 0 < ρ := hρ
      have h2 : C * √η ≤ |C| * h := (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)).trans (mul_le_mul_of_nonneg_left hsq (abs_nonneg C))
      have h3 : Real.cos φ * (C * √η) ≤ |C| * h := by
        have h4 : 0 ≤ |C| * h := by positivity
        nlinarith
      calc (Real.cos φ * cStar - |C| * h) * ρ ≤ Real.cos φ * (cStar - C * √η) * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
        _ ≤ _ := h1
        _ ≤ _ := measureReal_mono (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (by linarith) hρ.le)) (measure_ne_top _ _)
    rw [le_div_iff₀ hc0] at key
    rw [hc1]
    linarith

/-- **Lemma S1 (short boxes).** -/
theorem short_boxes' {b₀ : ℝ} (hb19 : 19 / 100 ≤ b₀) (hz : ZigzagWall) (hw : ExistsWave b₀) {c₂ : ℝ}
    (hlim : ∀ (κ b M η η₂ : ℝ), 0 < κ → κ ≤ 1 / 100 → 0 < b → 0 ≤ M → 0 ≤ η → 0 ≤ η₂ → η₂ ≤ c₂ →
      ∀ (Y : ℕ → Finset ℝ²) (tri : ℕ → Finset (Finset ℝ²)) (a : ℕ → ℝ²) (ℓ H x : ℕ → ℝ), (∀ n, Sep (Y n : Set ℝ²)) → (∀ n, IsDelaunay (Y n) (tri n)) →
        (∀ n, 1 ≤ ℓ n) → Tendsto ℓ atTop atTop → (∀ n, |x n| ≤ 1 / 100) → (∀ n, GoodBox κ (κ * b / 16) η₂ η (x n) (Y n) (tri n) (a n) 0 (ℓ n) (H n)) →
        (∀ n, exIn (tri n) (boxPart (a n) 0 (ℓ n) 0 (H n)) ≤ M * ℓ n) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Hb : ℝ) (μ : Measure ℝ²), IsFiniteMeasure μ ∧
          Nonempty (BoxLim κ b M Hb (Y ∘ φ) (tri ∘ φ) (a ∘ φ) (ℓ ∘ φ) (H ∘ φ) (x ∘ φ) μ))
    {κ ε η η₂ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 100) (hε : 0 < ε) (hε1 : ε < 1 / 100) (hη : 0 < η) (hη₂ : 0 < η₂) (hη₂c : η₂ ≤ c₂) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (a : ℝ²) (ℓ H x : ℝ), Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 → N₀ ≤ ℓ → |x| ≤ 1 / 100 → ℓ * |x| ≤ η →
      GoodBox κ (κ * b₀ / 16) η₂ η x Y 𝒯 a 0 ℓ H → (cStar - ε) * ℓ < exIn 𝒯 (boxPart a 0 ℓ 0 H) := by
  have hlow : b₀ ≤ cStar := star (by linarith) hw
  have hup := Fin.cStar_le
  by_contra hcon
  push Not at hcon
  choose Y 𝒯 a ℓ H x h1 h2 h3 h4 h5 h6 h7 using fun n : ℕ => hcon ((n : ℝ) + 1) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hℓ1 : ∀ n, 1 ≤ ℓ n := fun n => by linarith [h3 n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have htop : Tendsto ℓ atTop atTop := tendsto_atTop_mono (fun n => by linarith [h3 n]) (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨φ, hφ, Hb, μ, hμ, ⟨BL⟩⟩ := hlim κ b₀ (cStar - ε) η η₂ hκ hκ1 (by linarith) (by linarith) hη.le hη₂.le hη₂c Y 𝒯 a ℓ H x h1 h2 hℓ1 htop h4 h6 h7
  have hdL : Limit.Near (ℓ ∘ φ) (BL.K.dir BL.L) fun _ => π / 6 := by
    refine BL.dirL.trans (BL.lim.pos.mono fun n hn => hn.le) ⟨η, Eventually.of_forall fun n => ?_⟩
    have h8 : tiltDist (π / 6 + (x ∘ φ) n) (π / 6) ≤ |x (φ n)| := (tiltDist_le_abs _ _).trans (le_of_eq (by simp))
    exact (mul_le_mul_of_nonneg_left h8 (by linarith [hℓ1 (φ n)] : 0 ≤ ℓ (φ n))).trans (h5 (φ n))
  have hpair : PairFloor b₀ := pairFloor (by linarith) hw
  have hV := Fin.vert (s := cStar) BL hκ (by linarith) (by linarith) hpair fun z hzr c hc h8 h9 h10 =>
    lemmaA_of' hb19 hz hw sideFits hpair BL.lim BL.K BL.P BL.L z c hzr BL.ne hc BL.dirP hdL h8 h9 h10
  have h8 := vertFloor hV (by linarith)
  have h9 : μ.real (Box.rect Hb) ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
  linarith [BL.mass]

/-- **Proposition B** for boxes of direction 0. -/
theorem box_zero' {b₀ : ℝ} (hb19 : 19 / 100 ≤ b₀) (hz : ZigzagWall) (hw : ExistsWave b₀) : ∃ c₁ > 0, ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 100 → ∀ ε : ℝ, 0 < ε → ε < 1 / 100 → ∀ η : ℝ, 0 < η → η ≤ 1 / 100 →
    ∃ N₀ : ℝ, ∃ xB > 0, ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (a : ℝ²) (ℓ H x : ℝ), Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 → N₀ ≤ ℓ → |x| ≤ xB →
      GoodBox κ (κ * b₀ / 16) (c₁ * κ * η) η x Y 𝒯 a 0 ℓ H → (cStar - ε) * ℓ < exIn 𝒯 (boxPart a 0 ℓ 0 H) := by
  have hlow : b₀ ≤ cStar := star (by linarith) hw
  have hup := Fin.cStar_le
  have hpair : PairFloor b₀ := pairFloor (by linarith) hw
  obtain ⟨c₂, hc₂, hlim⟩ := boxLimits
  obtain ⟨c₃, hc₃, hhalf⟩ := halves collarFits latticeUnique
  refine ⟨min c₂ c₃, lt_min hc₂ hc₃, fun κ hκ hκ1 ε hε hε1 η hη hη1 => ?_⟩
  have hκη : 0 < κ * η := mul_pos hκ hη
  have hη₂ : 0 < min c₂ c₃ * κ * η := by
    have := lt_min hc₂ hc₃
    positivity
  have hη₂c : min c₂ c₃ * κ * η ≤ c₂ := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hκη.le).trans (mul_le_of_le_one_right hc₂.le (by nlinarith))
  have hη₂3 : min c₂ c₃ * κ * η ≤ c₃ * κ * η := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hκη.le
  generalize min c₂ c₃ * κ * η = η₂ at hη₂ hη₂c hη₂3 ⊢
  obtain ⟨N₀, hN₀, hshort⟩ := short_boxes' hb19 hz hw hlim hκ hκ1 hε hε1 hη hη₂ hη₂c
  refine ⟨N₀, ?_⟩
  by_contra hcon
  push Not at hcon
  -- one bad box for each `n`
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / (100 * ((n : ℝ) + 1)) := fun n => by positivity
  choose Y 𝒯 a₀ ℓ₀ H₀ x hsep hdel hℓ₀ hx hg₀ hb₀ using fun n : ℕ => hcon _ (hpos n)
  -- a nearly shortest one
  let Λ : ℕ → Set ℝ := fun n => {l | N₀ ≤ l ∧ ∃ (a : ℝ²) (H : ℝ), GoodBox κ (κ * b₀ / 16) η₂ η (x n) (Y n) (𝒯 n) a 0 l H ∧
    exIn (𝒯 n) (boxPart a 0 l 0 H) ≤ (cStar - ε) * l}
  have hΛb : ∀ n, BddBelow (Λ n) := fun n => ⟨N₀, fun l hl => hl.1⟩
  have hΛn : ∀ n, (Λ n).Nonempty := fun n => ⟨ℓ₀ n, hℓ₀ n, a₀ n, H₀ n, hg₀ n, hb₀ n⟩
  have hΛ1 : ∀ n, 1 ≤ sInf (Λ n) := fun n => hN₀.trans (le_csInf (hΛn n) fun l hl => hl.1)
  choose ℓ hℓΛ hℓlt using fun n => exists_lt_of_csInf_lt (hΛn n) (show sInf (Λ n) < 1.01 * sInf (Λ n) by linarith [hΛ1 n])
  choose hℓN a H hgood hbad using hℓΛ
  have hmin : ∀ n l, N₀ ≤ l → l ≤ ℓ n / 2 → ∀ (a : ℝ²) (H : ℝ), GoodBox κ (κ * b₀ / 16) η₂ η (x n) (Y n) (𝒯 n) a 0 l H →
      (cStar - ε) * l < exIn (𝒯 n) (boxPart a 0 l 0 H) := by
    intro n l h1 h2 a H h3
    by_contra h4
    have h5 := csInf_le (hΛb n) (show l ∈ Λ n from ⟨h1, a, H, h3, not_lt.1 h4⟩)
    linarith [hℓlt n, hΛ1 n]
  have hℓ1 : ∀ n, 1 ≤ ℓ n := fun n => hN₀.trans (hℓN n)
  have hx1 : ∀ n, |x n| ≤ 1 / 100 := fun n => (hx n).trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  -- by Lemma S1 the lengths tend to infinity
  have htop : Tendsto ℓ atTop atTop := by
    have h1 : ∀ n : ℕ, η * (100 * ((n : ℝ) + 1)) ≤ ℓ n := by
      intro n
      have h2 : η < ℓ n * |x n| := by
        by_contra h3
        exact absurd (hbad n) (not_le.2 (hshort _ _ _ _ _ _ (hsep n) (hdel n) (hℓN n) (hx1 n) (not_lt.1 h3) (hgood n)))
      have h3 : ℓ n * |x n| ≤ ℓ n * (1 / (100 * ((n : ℝ) + 1))) := mul_le_mul_of_nonneg_left (hx n) (by linarith [hℓ1 n])
      have h4 := h2.le.trans h3
      rwa [mul_one_div, le_div_iff₀ (by positivity)] at h4
    refine tendsto_atTop_mono h1 ?_
    exact ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num : (0 : ℝ) < 100) |>.const_mul_atTop hη
  obtain ⟨φ, hφ, Hb, μ, hμ, ⟨BL⟩⟩ := hlim κ b₀ (cStar - ε) η η₂ hκ hκ1 (by linarith) (by linarith) hη.le hη₂.le hη₂c Y 𝒯 a ℓ H x hsep hdel hℓ1 htop hx1 hgood hbad
  -- the price of the boundary, from small boxes
  have hV := Fin.vert (s := cStar - ε) BL hκ (by linarith) (by linarith) hpair fun z hzr c hc h8 h9 h10 =>
    small_price sideFits hpair BL.lim BL.K BL.ne hzr hc BL.dirP BL.dirL h8 h9 h10 hκ hκ1 (ϑ := κ * b₀ / 16) (by have : 0 < κ * b₀ := mul_pos hκ (by linarith); linarith) hη₂ hη (by linarith) (by linarith)
      fun ρ hρ hρ1 => by
        filter_upwards [BL.lim.top.eventually_ge_atTop (N₀ / ρ), BL.lim.pos] with n h1 h2 a' h3
        rw [div_le_iff₀ hρ] at h1
        refine (hmin (φ n) _ h1 ?_ a' _ h3).le
        have : (ℓ ∘ φ) n * ρ ≤ (ℓ ∘ φ) n * (1 / 2) := mul_le_mul_of_nonneg_left hρ1 h2.le
        exact this.trans (le_of_eq (by simp [div_eq_mul_inv]))
  have h9 : μ.real (Box.rect Hb) ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
  have h10 := vertFloor hV (by linarith)
  have hmass := BL.mass
  obtain ⟨lo, hi, g1, g2, g3, g4, g5, g6⟩ := vertStrip hV (by linarith) (by linarith)
  have hout : μ (Box.rect Hb)ᶜ = 0 := by
    rw [← measureReal_eq_zero_iff, measureReal_compl BL.lim.isOpen.measurableSet]
    linarith
  have hgap : hi - lo ≤ 2 := g4.trans (by rw [div_le_iff₀ (by linarith)]; linarith)
  -- the halves
  obtain ⟨n, ⟨u, w, hu, hwH, hhalves⟩, h11, h12⟩ := ((hhalf BL hκ hκ1 (by linarith) hη (by linarith) hη₂ hη₂3 (fun n => hgood (φ n)) g1 g2 g3 hgap g5 g6 hout).and
    ((BL.lim.top.eventually_ge_atTop (2 * N₀)).and BL.lim.pos)).exists
  simp only [Function.comp_apply] at hhalves h11 h12 hwH
  have hN : N₀ ≤ ℓ (φ n) / 2 := by linarith
  have b1 := hmin (φ n) _ hN le_rfl _ _ (hhalves 0 (Or.inl rfl))
  have b2 := hmin (φ n) _ hN le_rfl _ _ (hhalves (ℓ (φ n) / 2) (Or.inr rfl))
  have hsum : exIn (𝒯 (φ n)) (boxPart (a (φ n) + !₂[0, u]) 0 (ℓ (φ n) / 2) 0 (w - u)) +
      exIn (𝒯 (φ n)) (boxPart (a (φ n) + !₂[ℓ (φ n) / 2, u]) 0 (ℓ (φ n) / 2) 0 (w - u)) ≤ exIn (𝒯 (φ n)) (boxPart (a (φ n)) 0 (ℓ (φ n)) 0 (H (φ n))) := by
    classical
    simp only [exIn, Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun T hT => ?_
    have hpos : centroid T ∈ boxPart (a (φ n)) 0 (ℓ (φ n)) 0 (H (φ n)) → 0 ≤ exF T := fun hc =>
      ((hgood (φ n)).clean.1 T hT ⟨_, Price.centroid_mem_hull ((hdel (φ n)).triple T hT).2.1, Metric.self_subset_cthickening _ hc⟩).exF_nonneg
    by_cases c1 : centroid T ∈ boxPart (a (φ n) + !₂[0, u]) 0 (ℓ (φ n) / 2) 0 (w - u)
    · have c2 : centroid T ∉ boxPart (a (φ n) + !₂[ℓ (φ n) / 2, u]) 0 (ℓ (φ n) / 2) 0 (w - u) := fun c2 => by
        have d1 := (Ha.mem_half.1 c1).2.1
        have d2 := (Ha.mem_half.1 c2).1
        linarith
      have c3 : centroid T ∈ boxPart (a (φ n)) 0 (ℓ (φ n)) 0 (H (φ n)) := by
        obtain ⟨d1, d2, d3, d4⟩ := Ha.mem_half.1 c1
        exact Ha.mem_whole.2 ⟨by linarith, by linarith, by linarith, by linarith⟩
      rw [if_pos c1, if_neg c2, if_pos c3, add_zero]
    · by_cases c2 : centroid T ∈ boxPart (a (φ n) + !₂[ℓ (φ n) / 2, u]) 0 (ℓ (φ n) / 2) 0 (w - u)
      · have c3 : centroid T ∈ boxPart (a (φ n)) 0 (ℓ (φ n)) 0 (H (φ n)) := by
          obtain ⟨d1, d2, d3, d4⟩ := Ha.mem_half.1 c2
          exact Ha.mem_whole.2 ⟨by linarith, by linarith, by linarith, by linarith⟩
        rw [if_neg c1, if_pos c2, if_pos c3, zero_add]
      · rw [if_neg c1, if_neg c2, add_zero]
        split_ifs with c3
        · exact hpos c3
        · exact le_rfl
  have hb := hbad (φ n)
  linarith

/-- **Proposition B** from Lemma 6.4 and the wave certificate. -/
theorem boxPrice_of' {b₀ : ℝ} (hb19 : 19 / 100 ≤ b₀) (hz : ZigzagWall) (hw : ExistsWave b₀) : BoxPrice b₀ := by
  obtain ⟨c₁, hc₁, h⟩ := box_zero' hb19 hz hw
  refine ⟨c₁, hc₁, fun κ hκ hκ1 ε hε hε1 => ⟨1 / 100, by norm_num, fun η hη hη1 => ?_⟩⟩
  obtain ⟨N₀, xB, hxB, h1⟩ := h κ hκ hκ1 ε hε hε1 η hη hη1
  refine ⟨N₀, xB, hxB, fun Y 𝒯 a β ℓ H x hsep hdel _ hℓ hx hg => ?_⟩
  have h2 := h1 _ _ _ ℓ H x (Mo.sep_mv hsep) (Mo.isDelaunay_mv hdel) hℓ hx (Mo.goodBox_zero hdel hg)
  rwa [Mo.exIn_box_zero hdel] at h2

/-- **Proposition B** from the wave functions. -/
theorem boxPrice' {b : ℝ} (hb : 19 / 100 ≤ b) (hw : ExistsWave b) : BoxPrice b := boxPrice_of' hb Zigzag.zigzagWall hw

end box

/-- **Near 30° the rim structures cost nearly `cStar`**, from the wave functions. -/
theorem eAt30 {b : ℝ} (hb : 19 / 100 ≤ b) (hw : ExistsWave b) : S12.EAt30 := S12.eAt30_of (S12.wallWindow_of S12.skinCount) (by linarith) (boxPrice' hb hw)

end

end E99Hoop.Slim.S06
