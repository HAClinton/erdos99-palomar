module

public import E99Hoop.Box.SmallBox
public import E99Hoop.Box.Halve
public import E99Hoop.Box.LemmaA
public import E99Hoop.Box.VertMain

@[expose] public section

/-!
# Proposition B (9.7, 9.8): `BoxPrice 0.2044` (Lean push HBOX)

**`boxPrice_of : ZigzagWall → ExistsWave 0.2044 → BoxPrice 0.2044`**: a long good box between a lattice of direction 0 and one of nearly 30° has excess more than `(c_* - ε) ℓ`.
`ZigzagWall` is Lemma 6.4 (push HZIG), `ExistsWave 0.2044` the wave certificate.

* `Fin.vert`: the limit of good boxes meets the hypotheses of the vertical flux argument.
* `short_boxes`: Lemma S1, good boxes of length `ℓ ≥ N₀` with `ℓ |x| ≤ η` aren't bad (Lemma A and `VertFloor`).
* `box_zero`: Proposition B for boxes of direction 0: a nearly shortest bad box, whose small boxes price the boundary (`small_price`), so that its mass lies between two levels
  (`VertStrip`) and its two halves are good (`halves`), hence not bad.
* `boxPrice_of`: any direction, by a turn.

Rows proposed (the registry holds the reviewed verdict): `GAINR:BOX`.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Box

noncomputable section

namespace Fin

/-- The hypotheses of the flux argument, from the limit, the price `b` and a price `s ν_y` where `L` lies under `P`. -/
theorem vert {κ b M Hb s : ℝ} {Y : ℕ → Finset ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {a : ℕ → ℝ²} {ℓ H x : ℕ → ℝ} {μ : Measure ℝ²} [IsFiniteMeasure μ]
    (BL : BoxLim κ b M Hb Y tri a ℓ H x μ) (hκ : 0 < κ) (hb : 0 < b) (hs : 0 < s) (hp : PairFloor b)
    (hPL : ∀ z ∈ rect Hb, ∀ c : ℝ², c ≠ 0 → Dens.FlatAt μ z c → Dens.FillsHalf (BL.K.E BL.L) z (-c) → Dens.FillsHalf (BL.K.E BL.P) z c → s * c 1 ≤ 1) :
    Vert κ b s Hb μ BL.K.E BL.P BL.L where
  κ_pos := hκ
  b_pos := hb
  s_pos := hs
  height := BL.Hb_ge
  part := BL.K.part
  iso := BL.K.iso
  ne := BL.ne
  areaP := BL.areaP
  areaL := BL.areaL
  massP := BL.massP
  massL := BL.massL
  priceAll := Eventually.of_forall fun z hz i j c hij hc h1 h2 h3 => hp BL.lim BL.K i j z c hz hij hc h1 h2 h3
  pricePL := Eventually.of_forall fun z hz c hc h1 h2 h3 => hPL z hz c hc h1 h2 h3

/-- The numbers: `.2044 ≤ c_* ≤ .3175`. -/
theorem cStar_le : cStar ≤ 0.3175 := by
  have h1 : cStar ≤ (3 - √3) / 4 := cStarUpper_holds
  have h2 : (1.73 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith

end Fin

/-- **Lemma S1 (short boxes).** -/
theorem short_boxes (hz : ZigzagWall) (hw : ExistsWave 0.2044) {c₂ : ℝ}
    (hlim : ∀ (κ b M η η₂ : ℝ), 0 < κ → κ ≤ 1 / 100 → 0 < b → 0 ≤ M → 0 ≤ η → 0 ≤ η₂ → η₂ ≤ c₂ →
      ∀ (Y : ℕ → Finset ℝ²) (tri : ℕ → Finset (Finset ℝ²)) (a : ℕ → ℝ²) (ℓ H x : ℕ → ℝ), (∀ n, Sep (Y n : Set ℝ²)) → (∀ n, IsDelaunay (Y n) (tri n)) →
        (∀ n, 1 ≤ ℓ n) → Tendsto ℓ atTop atTop → (∀ n, |x n| ≤ 1 / 100) → (∀ n, GoodBox κ (κ * b / 16) η₂ η (x n) (Y n) (tri n) (a n) 0 (ℓ n) (H n)) →
        (∀ n, exIn (tri n) (boxPart (a n) 0 (ℓ n) 0 (H n)) ≤ M * ℓ n) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Hb : ℝ) (μ : Measure ℝ²), IsFiniteMeasure μ ∧
          Nonempty (BoxLim κ b M Hb (Y ∘ φ) (tri ∘ φ) (a ∘ φ) (ℓ ∘ φ) (H ∘ φ) (x ∘ φ) μ))
    {κ ε η η₂ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 100) (hε : 0 < ε) (hε1 : ε < 1 / 100) (hη : 0 < η) (hη₂ : 0 < η₂) (hη₂c : η₂ ≤ c₂) :
    ∃ N₀ : ℝ, 1 ≤ N₀ ∧ ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (a : ℝ²) (ℓ H x : ℝ), Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 → N₀ ≤ ℓ → |x| ≤ 1 / 100 → ℓ * |x| ≤ η →
      GoodBox κ (κ * 0.2044 / 16) η₂ η x Y 𝒯 a 0 ℓ H → (cStar - ε) * ℓ < exIn 𝒯 (boxPart a 0 ℓ 0 H) := by
  have hlow : 0.2044 ≤ cStar := cStarFloor_of_wave hw
  have hup := Fin.cStar_le
  by_contra hcon
  push Not at hcon
  choose Y 𝒯 a ℓ H x h1 h2 h3 h4 h5 h6 h7 using fun n : ℕ => hcon ((n : ℝ) + 1) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hℓ1 : ∀ n, 1 ≤ ℓ n := fun n => by linarith [h3 n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have htop : Tendsto ℓ atTop atTop := tendsto_atTop_mono (fun n => by linarith [h3 n]) (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨φ, hφ, Hb, μ, hμ, ⟨BL⟩⟩ := hlim κ 0.2044 (cStar - ε) η η₂ hκ hκ1 (by norm_num) (by linarith) hη.le hη₂.le hη₂c Y 𝒯 a ℓ H x h1 h2 hℓ1 htop h4 h6 h7
  have hdL : Limit.Near (ℓ ∘ φ) (BL.K.dir BL.L) fun _ => π / 6 := by
    refine BL.dirL.trans (BL.lim.pos.mono fun n hn => hn.le) ⟨η, Eventually.of_forall fun n => ?_⟩
    have h8 : tiltDist (π / 6 + (x ∘ φ) n) (π / 6) ≤ |x (φ n)| := (tiltDist_le_abs _ _).trans (le_of_eq (by simp))
    exact (mul_le_mul_of_nonneg_left h8 (by linarith [hℓ1 (φ n)] : 0 ≤ ℓ (φ n))).trans (h5 (φ n))
  have hpair : PairFloor 0.2044 := pairFloor (by norm_num) hw
  have hV := Fin.vert (s := cStar) BL hκ (by norm_num) (by linarith) hpair fun z hzr c hc h8 h9 h10 =>
    lemmaA_of hz hw sideFits hpair BL.lim BL.K BL.P BL.L z c hzr BL.ne hc BL.dirP hdL h8 h9 h10
  have h8 := vertFloor hV (by linarith)
  have h9 : μ.real (rect Hb) ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
  linarith [BL.mass]

/-- **Proposition B** for boxes of direction 0. -/
theorem box_zero (hz : ZigzagWall) (hw : ExistsWave 0.2044) : ∃ c₁ > 0, ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 100 → ∀ ε : ℝ, 0 < ε → ε < 1 / 100 → ∀ η : ℝ, 0 < η → η ≤ 1 / 100 →
    ∃ N₀ : ℝ, ∃ xB > 0, ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (a : ℝ²) (ℓ H x : ℝ), Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 → N₀ ≤ ℓ → |x| ≤ xB →
      GoodBox κ (κ * 0.2044 / 16) (c₁ * κ * η) η x Y 𝒯 a 0 ℓ H → (cStar - ε) * ℓ < exIn 𝒯 (boxPart a 0 ℓ 0 H) := by
  have hlow : 0.2044 ≤ cStar := cStarFloor_of_wave hw
  have hup := Fin.cStar_le
  have hpair : PairFloor 0.2044 := pairFloor (by norm_num) hw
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
  obtain ⟨N₀, hN₀, hshort⟩ := short_boxes hz hw hlim hκ hκ1 hε hε1 hη hη₂ hη₂c
  refine ⟨N₀, ?_⟩
  by_contra hcon
  push Not at hcon
  -- one bad box for each `n`
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / (100 * ((n : ℝ) + 1)) := fun n => by positivity
  choose Y 𝒯 a₀ ℓ₀ H₀ x hsep hdel hℓ₀ hx hg₀ hb₀ using fun n : ℕ => hcon _ (hpos n)
  -- a nearly shortest one
  let Λ : ℕ → Set ℝ := fun n => {l | N₀ ≤ l ∧ ∃ (a : ℝ²) (H : ℝ), GoodBox κ (κ * 0.2044 / 16) η₂ η (x n) (Y n) (𝒯 n) a 0 l H ∧
    exIn (𝒯 n) (boxPart a 0 l 0 H) ≤ (cStar - ε) * l}
  have hΛb : ∀ n, BddBelow (Λ n) := fun n => ⟨N₀, fun l hl => hl.1⟩
  have hΛn : ∀ n, (Λ n).Nonempty := fun n => ⟨ℓ₀ n, hℓ₀ n, a₀ n, H₀ n, hg₀ n, hb₀ n⟩
  have hΛ1 : ∀ n, 1 ≤ sInf (Λ n) := fun n => hN₀.trans (le_csInf (hΛn n) fun l hl => hl.1)
  choose ℓ hℓΛ hℓlt using fun n => exists_lt_of_csInf_lt (hΛn n) (show sInf (Λ n) < 1.01 * sInf (Λ n) by linarith [hΛ1 n])
  choose hℓN a H hgood hbad using hℓΛ
  have hmin : ∀ n l, N₀ ≤ l → l ≤ ℓ n / 2 → ∀ (a : ℝ²) (H : ℝ), GoodBox κ (κ * 0.2044 / 16) η₂ η (x n) (Y n) (𝒯 n) a 0 l H →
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
  obtain ⟨φ, hφ, Hb, μ, hμ, ⟨BL⟩⟩ := hlim κ 0.2044 (cStar - ε) η η₂ hκ hκ1 (by norm_num) (by linarith) hη.le hη₂.le hη₂c Y 𝒯 a ℓ H x hsep hdel hℓ1 htop hx1 hgood hbad
  -- the price of the boundary, from small boxes
  have hV := Fin.vert (s := cStar - ε) BL hκ (by norm_num) (by linarith) hpair fun z hzr c hc h8 h9 h10 =>
    small_price sideFits hpair BL.lim BL.K BL.ne hzr hc BL.dirP BL.dirL h8 h9 h10 hκ hκ1 (ϑ := κ * 0.2044 / 16) (by positivity) hη₂ hη (by linarith) (by linarith)
      fun ρ hρ hρ1 => by
        filter_upwards [BL.lim.top.eventually_ge_atTop (N₀ / ρ), BL.lim.pos] with n h1 h2 a' h3
        rw [div_le_iff₀ hρ] at h1
        refine (hmin (φ n) _ h1 ?_ a' _ h3).le
        have : (ℓ ∘ φ) n * ρ ≤ (ℓ ∘ φ) n * (1 / 2) := mul_le_mul_of_nonneg_left hρ1 h2.le
        exact this.trans (le_of_eq (by simp [div_eq_mul_inv]))
  have h9 : μ.real (rect Hb) ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
  have h10 := vertFloor hV (by linarith)
  have hmass := BL.mass
  obtain ⟨lo, hi, g1, g2, g3, g4, g5, g6⟩ := vertStrip hV (by linarith) (by linarith)
  have hout : μ (rect Hb)ᶜ = 0 := by
    rw [← measureReal_eq_zero_iff, measureReal_compl BL.lim.isOpen.measurableSet]
    linarith
  have hgap : hi - lo ≤ 2 := g4.trans (by rw [div_le_iff₀ (by norm_num)]; linarith)
  -- the halves
  obtain ⟨n, ⟨u, w, hu, hwH, hhalves⟩, h11, h12⟩ := ((hhalf BL hκ hκ1 (by norm_num) hη (by linarith) hη₂ hη₂3 (fun n => hgood (φ n)) g1 g2 g3 hgap g5 g6 hout).and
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

/-- **Proposition B** (`GAINR:BOX`) from Lemma 6.4 and the wave certificate. -/
theorem boxPrice_of (hz : ZigzagWall) (hw : ExistsWave 0.2044) : BoxPrice 0.2044 := by
  obtain ⟨c₁, hc₁, h⟩ := box_zero hz hw
  refine ⟨c₁, hc₁, fun κ hκ hκ1 ε hε hε1 => ⟨1 / 100, by norm_num, fun η hη hη1 => ?_⟩⟩
  obtain ⟨N₀, xB, hxB, h1⟩ := h κ hκ hκ1 ε hε hε1 η hη hη1
  refine ⟨N₀, xB, hxB, fun Y 𝒯 a β ℓ H x hsep hdel _ hℓ hx hg => ?_⟩
  have h2 := h1 _ _ _ ℓ H x (Mo.sep_mv hsep) (Mo.isDelaunay_mv hdel) hℓ hx (Mo.goodBox_zero hdel hg)
  rwa [Mo.exIn_box_zero hdel] at h2

end

end E99Hoop.Box
