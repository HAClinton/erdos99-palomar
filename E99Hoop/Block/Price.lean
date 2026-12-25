module

public import E99Hoop.Block.Calib
public import E99Hoop.Block.Supply
public import E99Hoop.Block.Vector
public import E99Hoop.Wall.CertAssembly
public import E99Hoop.Wall.Packing
public import E99Hoop.Zigzag.Supply

@[expose] public section

/-!
# The price of the limit of the blocks (Section 6.6; Lean push HBLK)

`Pr.limit_price`: if at almost all indices `W ≤ min(w(τ n), √3 b)`, then the limit measure has mass at least `(W - C(ι + √η)) lam`. The vector `v` of 6.6 comes from `vectorExists` for the
price `φ(ν)` of push HZIG, with Lemma 6.4 (`SawtoothWall`) and (6.4) (`PriceBounds`) at the tilt `-τ₀`; the constants are 1 on the class of the strips, 0 on the classes along the sides and 1/2
on the others; the calibration then needs the three prices `PairSupply`, `PairFloor` and the rim (`RimOwn`, `RimOther`).

Rows proposed (the registry holds the reviewed verdict): none of its own; a step of Proposition 6.3.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Block

noncomputable section

namespace Pr

/-- The tilts under the mirror. -/
theorem tilt_neg (α β : ℝ) : tiltDist (-α) (-β) = tiltDist α β := by
  rw [tiltDist, tiltDist, show -α - -β = -(α - β) by ring, AddCircle.coe_neg, norm_neg]

theorem tilt_sub (α β γ : ℝ) : tiltDist (α - β) (-γ) = tiltDist (β - α) γ := by
  rw [← tilt_neg (β - α) γ, neg_sub]

theorem eRim_add_int (τ : ℝ) (k : ℤ) : eRim (τ + k * (π / 3)) = eRim τ := eRim_periodic.int_mul k τ

/-- **The numbers of push HZIG for a block**: the tilts `θ n - β n`, turned by multiples of 60° to lie near `-τ₀`. -/
theorem exists_para (S : Runs) (hR : Tendsto S.R atTop atTop) {θ τ : ℕ → ℝ} {τ₀ r η L B₀ : ℝ} (hη : 0 < η) (hr : ∀ n, tiltDist (S.β n - θ n) τ₀ ≤ r)
    (hτ : ∀ n, S.R n * tiltDist (τ n) (S.β n - θ n) ≤ B₀) :
    ∃ Z : Zigzag.Para, Z.η = η ∧ Z.h = η ∧ 0 ≤ Z.B ∧ (Z.𝒰 : Filter ℕ) ≤ atTop ∧ (∀ n, Z.H n = S.R n) ∧ (∀ n, tiltDist (Z.t n) (θ n - S.β n) = 0) ∧
      (∀ η₁ L₁ r₁, η ≤ η₁ → L₁ ≤ L → r ≤ r₁ → Z.Ok (-τ₀) η₁ L₁ r₁) ∧ ∀ W : ℝ, (∀ᶠ n in atTop, W ≤ w (τ n)) → Z.Floor W := by
  choose x k h1 h2 using fun n => exists_offset (θ n - S.β n) (-τ₀)
  have h3 : ∀ n, |x n| ≤ r := fun n => by
    rw [← h2, tilt_sub]
    exact hr n
  have h4 : ∀ n, tiltDist (-τ₀ + x n) (θ n - S.β n) = 0 := fun n => by
    rw [h1 n, tiltDist_comm, tiltDist_add_int, tiltDist_self]
  have hU : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact hyperfilter_le_cofinite
  refine ⟨⟨η, η, L, |B₀|, fun n => -τ₀ + x n, S.R, hyperfilter ℕ⟩, rfl, rfl, abs_nonneg _, hU, fun _ => rfl, h4, fun η₁ L₁ r₁ a1 a2 a3 => ?_, fun W hW => ?_⟩
  · exact ⟨hη, a1, hη, le_rfl, by change η ≤ 2 * η; linarith, a2, abs_nonneg _, hR.mono_left hU, Eventually.of_forall fun n => by
      change |-τ₀ + x n - -τ₀| ≤ r₁
      rw [add_sub_cancel_left]
      exact (h3 n).trans a3⟩
  · refine hU ?_
    filter_upwards [hW, hR.eventually_gt_atTop 0] with n h5 h6
    obtain ⟨y, l, h7, h8⟩ := exists_offset (-τ n) (-τ₀ + x n)
    refine ⟨-τ₀ + x n + y, ?_, ?_⟩
    · rw [add_sub_cancel_left, ← h8, le_div_iff₀ h6, mul_comm]
      refine (mul_le_mul_of_nonneg_left ?_ h6.le).trans ((hτ n).trans (le_abs_self _))
      refine (tiltDist_triangle _ (θ n - S.β n) _).trans ?_
      rw [tiltDist_comm (θ n - S.β n) (-τ₀ + x n), h4, add_zero, tiltDist_comm, tilt_sub, tiltDist_comm]
    · rw [← eRim_add_int _ l, ← h7, eRim_neg]
      exact h5.trans (w_le_eRim _)

/-- A price that is supplied at all is at most what the supply costs; the lower bound of (6.4) excludes that the costs are unbounded below. -/
theorem price_le {Z : Zigzag.Para} {ν : ℝ²} {c b : ℝ} (hb : 0 < b) (h : b ≤ Z.price ν) (hc : Z.Supplied ν c) : Z.price ν ≤ c := by
  refine csInf_le ?_ hc
  by_contra h1
  have h2 : Z.price ν = 0 := Real.sInf_of_not_bddBelow h1
  linarith

/-- The class of the strips isn't along the sides. -/
theorem not_along {S : Runs} {ι : ℝ} {θ : ℕ → ℝ} (B : Blk S ι θ) {τ₀ : ℝ} (hτ₀ : 0 < tiltDist τ₀ 0) (hr : ∀ n, tiltDist (S.β n - θ n) τ₀ ≤ tiltDist τ₀ 0 / 2) :
    ¬ S.Along (B.K.dir B.p) := by
  rintro ⟨C₁, h1⟩
  obtain ⟨C₂, h2⟩ := B.near
  have hR : Tendsto S.R atTop atTop := B.lim.top
  obtain ⟨n, h1, h2, h3, h4⟩ := (h1.and (h2.and ((hR.eventually_gt_atTop 0).and (hR.eventually_gt_atTop ((C₁ + C₂) / (tiltDist τ₀ 0 / 2)))))).exists
  rw [div_lt_iff₀ (by positivity)] at h4
  have h5 := tiltDist_triangle (S.β n) (B.K.dir B.p n) (θ n)
  rw [tiltDist_comm (S.β n) (B.K.dir B.p n)] at h5
  have h6: tiltDist (S.β n) (θ n) = tiltDist (S.β n - θ n) 0 := by rw [tiltDist, tiltDist, sub_zero]
  have h7 := tiltDist_triangle τ₀ (S.β n - θ n) 0
  rw [tiltDist_comm τ₀ (S.β n - θ n)] at h7
  have h8 : S.R n * (tiltDist τ₀ 0 / 2) ≤ S.R n * (tiltDist (B.K.dir B.p n) (S.β n) + tiltDist (B.K.dir B.p n) (θ n)) :=
    mul_le_mul_of_nonneg_left (by linarith [hr n]) h3.le
  rw [mul_add] at h8
  linarith

/-- **The mass of the limit of the blocks.** -/
theorem limit_price {b : ℝ} (hb : 0 < b) (hb2 : b ≤ 1 / 2) (hP : Zigzag.PriceBounds b) (hS : Zigzag.SawtoothWall) (hF : Box.PairFloor b) (hO : RimOther b) (hW : RimOwn)
    (hC : Calibration) (hV : VectorExists) (hU : PairSupply) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ η₀ > 0, ∀ τ₀ : ℝ, GoodTilt τ₀ → NoCoincidence τ₀ → ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ r > 0,
      ∀ (S : Runs) (ι : ℝ) (θ τ : ℕ → ℝ) (B : Blk S ι θ) (W B₀ : ℝ), 0 < ι → ι ≤ 1 / 100 → volume.real (S.strip ι \ B.K.E B.p) ≤ C₁ * η * ι * S.lam ^ 2 →
        (∀ n, tiltDist (S.β n - θ n) τ₀ ≤ r) → (∀ n, GoodTilt (τ n)) → (∀ n, S.R n * tiltDist (τ n) (S.β n - θ n) ≤ B₀) →
        (∀ᶠ n in atTop, W ≤ w (τ n)) → W ≤ √3 * b → (W - C * (ι + √η)) * S.lam ≤ B.μ.real Set.univ := by
  obtain ⟨C₂, hC₂, η₂, hη₂, hW⟩ := hW
  obtain ⟨C₃, hC₃, hC⟩ := hC
  obtain ⟨η₃, hη₃, Cp, hP⟩ := hP
  obtain ⟨η₄, hη₄, C₄, hS⟩ := hS
  refine ⟨C₂ + |C₄| + 8 + C₃ + C₃ * (C₁ + 1), by positivity, min (min η₂ η₃) (min η₄ (1 / 8)), by positivity, fun τ₀ hg hτ₀ η hη hη0 => ?_⟩
  have e2 : η ≤ η₂ := hη0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e3 : η ≤ η₃ := hη0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e4 : η ≤ η₄ := hη0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e5 : η ≤ 1 / 8 := hη0.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨r₂, hr₂, hW⟩ := hW τ₀ hg η hη e2
  obtain ⟨L₃, r₃, hr₃, hP⟩ := hP (-τ₀) (noCoincidence_neg hτ₀) η hη e3
  obtain ⟨L₄, r₄, hr₄, hS⟩ := hS (-τ₀) (noCoincidence_neg hτ₀) η hη e4
  have hω : 0 < tiltDist τ₀ 0 := Zigzag.Rd.tilt_pos hτ₀
  refine ⟨min (min r₂ r₃) (min r₄ (tiltDist τ₀ 0 / 2)), by positivity, fun S ι θ τ B W B₀ hι hι1 hvol hr hgood hτ hWw hWb => ?_⟩
  have hR : Tendsto S.R atTop atTop := B.lim.top
  have hlam := S.lam_pos
  have hμ : 0 ≤ B.μ.real Set.univ := measureReal_nonneg
  have hsη : 0 < √η := Real.sqrt_pos.2 hη
  have hηs : η ≤ √η := by
    rw [Real.le_sqrt hη.le hη.le]
    nlinarith
  -- the height of the vector
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, m₀ = W - (C₂ + |C₄|) * √η := ⟨_, rfl⟩
  have k1 : 0 ≤ (C₂ + |C₄|) * ι := by positivity
  have k2 : 0 ≤ C₃ * √η := by positivity
  have k3 : 0 ≤ C₃ * (C₁ + 1) * ι := by positivity
  have k4 : C₃ * (C₁ + 1) * η ≤ C₃ * (C₁ + 1) * √η := mul_le_mul_of_nonneg_left hηs (by positivity)
  have k5 : 0 ≤ C₂ * √η := by positivity
  have k6 : C₄ * √η ≤ |C₄| * √η := mul_le_mul_of_nonneg_right (le_abs_self _) hsη.le
  have k7 : 0 ≤ |C₄| * √η := by positivity
  have hsum : W - (C₂ + |C₄| + 8 + C₃ + C₃ * (C₁ + 1)) * (ι + √η) ≤ m₀ - (8 * η + C₃ * (ι + (C₁ + 1) * η)) := by
    rw [hm₀]
    linarith
  rcases le_or_gt m₀ 0 with h0 | h0
  · refine le_trans (mul_nonpos_of_nonpos_of_nonneg (hsum.trans ?_) hlam.le) hμ
    have : 0 ≤ 8 * η + C₃ * (ι + (C₁ + 1) * η) := by positivity
    linarith
  -- the numbers of push HZIG
  obtain ⟨Z, z1, z2, z3, z4, z5, z6, z7, z8⟩ := exists_para S hR (L := max L₃ L₄) hη hr hτ
  have hP := hP Z z1 (z7 _ _ _ e3 (le_max_left _ _) ((min_le_left _ _).trans (min_le_right _ _)))
  have hS := hS Z z1 (z7 _ _ _ e4 (le_max_right _ _) ((min_le_right _ _).trans (min_le_left _ _)))
  -- the vector
  obtain ⟨v', v1, v2, v3⟩ := hV Z.price (b / 2) Cp m₀ (by positivity) (fun ν hν => (hP ν hν).2) (Zigzag.Rd.price_turn Z) h0.le fun k lam ν a1 a2 a3 => by
    refine le_trans ?_ (hS W k lam ν (z8 W hWw) a1 a2 a3)
    rw [hm₀]
    linarith
  have s3 : (0 : ℝ) < √3 := by positivity
  have hm₀W : m₀ ≤ √3 * b := by
    rw [hm₀]
    linarith
  have hv2 : ‖v'‖ ≤ 2 * b := v2.trans (by
    calc 2 / √3 * m₀ ≤ 2 / √3 * (√3 * b) := mul_le_mul_of_nonneg_left hm₀W (by positivity)
      _ = 2 * b := by field_simp)
  have hin : ∀ α, (inner ℝ (rot S.φ v') (e α) : ℝ) = inner ℝ v' (e (α - S.φ)) := fun α => by
    rw [Ve.inner_rot_left, rot_e, sub_eq_add_neg]
  -- the constants
  classical
  obtain ⟨co, hco⟩ : ∃ co : B.K.ι → ℝ, co = fun i => if i = B.p then 1 else if S.Along (B.K.dir i) then 0 else 1 / 2 := ⟨_, rfl⟩
  have hna : ¬ S.Along (B.K.dir B.p) := not_along B hω fun n => (hr n).trans ((min_le_right _ _).trans (min_le_right _ _))
  have cp : co B.p = 1 := by rw [hco]; simp
  have ca : ∀ i, S.Along (B.K.dir i) → co i = 0 := fun i hi => by
    have : i ≠ B.p := fun h => hna (h ▸ hi)
    rw [hco]
    simp [this, hi]
  have cn : ∀ i, i ≠ B.p → ¬ S.Along (B.K.dir i) → co i = 1 / 2 := fun i h1 h2 => by
    rw [hco]
    simp [h1, h2]
  have hcal := hC S ι ((C₁ + 1) * η) m₀ (1 + 8 * η) 0 B.μ B.K.E B.p co (rot S.φ v') hι hι1 (by positivity) h0.le (by linarith) le_rfl B.K.part B.K.iso
    (hvol.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hη.le) hι.le) (sq_nonneg _)))
    (fun i => by
      rw [hco]
      dsimp only
      split_ifs <;> norm_num) cp (by rw [norm_rot]; linarith) (by
      rw [show S.ν = e (S.φ + π / 2) from rfl, hin, add_sub_cancel_left]
      exact v1) (Eventually.of_forall fun x i j c hx hij hc hflat hi hj => ?_) fun x i D hx hD => ?_
  · -- the end
    rw [zero_add] at hcal
    rcases le_or_gt S.lam (B.μ.real Set.univ) with h1 | h1
    · refine le_trans (mul_le_mul_of_nonneg_right (hsum.trans ?_) hlam.le) ((one_mul S.lam).le.trans h1)
      have h2 : 0 ≤ 8 * η + C₃ * (ι + (C₁ + 1) * η) := by positivity
      have h3 : √3 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      nlinarith
    · have h2 : 8 * η * B.μ.real Set.univ ≤ 8 * η * S.lam := mul_le_mul_of_nonneg_left h1.le (by positivity)
      refine (mul_le_mul_of_nonneg_right hsum hlam.le).trans ?_
      linarith
  · -- two classes that meet along a line
    have hc0 := norm_pos_iff.2 hc
    obtain ⟨γ, -, hγ⟩ := exists_e_eq (v := ‖c‖⁻¹ • c) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc0.ne'])
    have hsupply : ∀ (j : B.K.ι) (c : ℝ²), S.Along (B.K.dir j) → c ≠ 0 → Dens.FlatAt (B.μ.restrict (S.G ι)) x c → Dens.FillsHalf (B.K.E B.p) x (-c) →
        Dens.FillsHalf (B.K.E j) x c → (inner ℝ (rot S.φ v') c : ℝ) ≤ 1 + 8 * η := by
      intro j c hj hc hflat hp hj'
      have hc0 := norm_pos_iff.2 hc
      obtain ⟨γ, -, hγ⟩ := exists_e_eq (v := ‖c‖⁻¹ • c) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc0.ne'])
      have hγ' : ‖c‖⁻¹ • c = e (γ - π / 2 + π / 2) := by rw [hγ, sub_add_cancel]
      have h1 := hU S ι θ B Z j x c (γ - π / 2) hι hj hx (fun h => hna (h ▸ hj)) hc hγ' hflat hp hj' (by rw [z1]; exact hη) (by rw [z2]; exact hη)
        (by rw [z2]; exact e5) z3 z4 z5 z6
      rw [z2, show γ - π / 2 - S.φ + π / 2 = γ - S.φ by ring] at h1
      have h2 := price_le (b := b / 2) (by positivity) (hP _ (norm_e _)).2.1 h1
      have h3 := (v3 _ (norm_e (γ - S.φ))).trans h2
      have h4 : c = ‖c‖ • e γ := by rw [← hγ, smul_inv_smul₀ hc0.ne']
      rw [le_div_iff₀ hc0] at h3
      calc (inner ℝ (rot S.φ v') c : ℝ) = ‖c‖ * inner ℝ v' (e (γ - S.φ)) := by
            conv_lhs => rw [h4]
            rw [inner_smul_right, hin]
        _ ≤ _ := by linarith
    have hhalf : |co i - co j| ≤ 1 / 2 → (co i - co j) * (inner ℝ (rot S.φ v') c : ℝ) ≤ 1 + 8 * η := by
      intro h1
      have h2 := hF B.lim B.K i j x c hx hij hc hflat hi hj
      have h3 := abs_real_inner_le_norm (rot S.φ v') c
      rw [norm_rot] at h3
      have h4 : ‖v'‖ * ‖c‖ ≤ 2 * b * ‖c‖ := mul_le_mul_of_nonneg_right hv2 hc0.le
      calc (co i - co j) * (inner ℝ (rot S.φ v') c : ℝ) ≤ |(co i - co j) * (inner ℝ (rot S.φ v') c : ℝ)| := le_abs_self _
        _ = |co i - co j| * |(inner ℝ (rot S.φ v') c : ℝ)| := abs_mul _ _
        _ ≤ 1 / 2 * (2 * b * ‖c‖) := mul_le_mul h1 (h3.trans h4) (abs_nonneg _) (by norm_num)
        _ ≤ 1 + 8 * η := by linarith
    by_cases hip : i = B.p
    · subst hip
      by_cases hja : S.Along (B.K.dir j)
      · rw [cp, ca j hja, sub_zero, one_mul]
        exact hsupply j c hja hc hflat hi hj
      · exact hhalf (by rw [cp, cn j hij.symm hja]; norm_num)
    · by_cases hia : S.Along (B.K.dir i)
      · by_cases hjp : j = B.p
        · subst hjp
          rw [cp, ca i hia, zero_sub, neg_one_mul, ← inner_neg_right]
          exact hsupply i (-c) hia (neg_ne_zero.2 hc) (Box.flatAt_neg hflat) (by rwa [neg_neg]) hi
        · by_cases hja : S.Along (B.K.dir j)
          · exact hhalf (by rw [ca i hia, ca j hja]; norm_num)
          · exact hhalf (by rw [ca i hia, cn j hjp hja, zero_sub, abs_neg, abs_of_pos] <;> norm_num)
      · by_cases hjp : j = B.p
        · subst hjp
          exact hhalf (by rw [cp, cn i hip hia, abs_le]; constructor <;> norm_num)
        · by_cases hja : S.Along (B.K.dir j)
          · exact hhalf (by rw [cn i hip hia, ca j hja, sub_zero, abs_of_pos] <;> norm_num)
          · exact hhalf (by rw [cn i hip hia, cn j hjp hja]; norm_num)
  · -- the rim
    rw [add_zero]
    by_cases hip : i = B.p
    · subst hip
      have h1 := hW S ι θ τ B x D W B₀ hι hx hD (fun n => (hr n).trans ((min_le_left _ _).trans (min_le_left _ _))) hgood hτ hWw
      rw [cp, one_mul, hm₀]
      linarith
    · by_cases hia : S.Along (B.K.dir i)
      · rw [ca i hia, zero_mul]
        refine ge_of_tendsto hD ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hr : 0 < r := hr
        exact div_nonneg measureReal_nonneg (by positivity)
      · rw [cn i hip hia]
        have h1 := hO S ι θ B i x D hι hia hx hD
        have h3 : √3 ≤ 2 := by
          rw [Real.sqrt_le_left (by norm_num)]
          norm_num
        have h4 : √3 * b ≤ 2 * b := mul_le_mul_of_nonneg_right h3 hb.le
        linarith

end Pr

end

end E99Hoop.Block
