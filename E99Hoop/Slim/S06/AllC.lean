module

public import E99Hoop.Block.Closed
public import E99Hoop.Slim.S06.Vector
public import E99Hoop.Slim.S06.LongC
public import E99Hoop.Slim.S12.RimOwn
public import E99Hoop.Slim.S12.RimFlat
public import E99Hoop.Slim.S12.RimSlab

@[expose] public section

/-!
# The one rim theorem with a price function

`rimAll : ExistsWave b → IsPrice b 1.95 G → Under u → RimPriceE G u`: at the rim `a ≥ G(u(tilt))` for every measurable `u ≤ eRim` of period 60°. From S12's rim copy (`RimFlat`, `RimSlab`,
`RimOwn`: numbers under `eRim` in the place of `w`) and the pulled vector of `Vector.lean`. No case of short runs: the long step uses runs of a fixed part of the length only.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Slim.S06

noncomputable section

/-- A function of the tilt under `eRim`. -/
structure Under (u : ℝ → ℝ) : Prop where
  meas : Measurable u
  nonneg : ∀ τ, 0 ≤ u τ
  half : ∀ τ, u τ ≤ 1 / 2
  le : ∀ τ, u τ ≤ eRim τ

/-- **The one rim theorem**: the rim over the class `i` costs at least `G(u(τ))`. -/
def RimPriceE (G u : ℝ → ℝ) : Prop :=
  ∀ (A : ℕ → Finset ℝ²), HoopSeq A → ∀ (L : HoopLimit A) (i : L.ι), ∀ᵐ α, α ∈ L.K i → G (u (L.tilt i α)) ≤ L.a α

section block

open Block Block.Pr

/-- **The numbers of `E99Hoop/Zigzag` for a block**: the tilts `θ n - β n`, turned by multiples of 60° to lie near `-τ₀`. -/
theorem exists_para' (S : Runs) (hR : Tendsto S.R atTop atTop) {θ τ : ℕ → ℝ} {τ₀ r η L B₀ : ℝ} (hη : 0 < η) (hr : ∀ n, tiltDist (S.β n - θ n) τ₀ ≤ r)
    (hτ : ∀ n, S.R n * tiltDist (τ n) (S.β n - θ n) ≤ B₀) :
    ∃ Z : Zigzag.Para, Z.η = η ∧ Z.h = η ∧ 0 ≤ Z.B ∧ (Z.𝒰 : Filter ℕ) ≤ atTop ∧ (∀ n, Z.H n = S.R n) ∧ (∀ n, tiltDist (Z.t n) (θ n - S.β n) = 0) ∧
      (∀ η₁ L₁ r₁, η ≤ η₁ → L₁ ≤ L → r ≤ r₁ → Z.Ok (-τ₀) η₁ L₁ r₁) ∧ ∀ W : ℝ, (∀ᶠ n in atTop, W ≤ eRim (τ n)) → Z.Floor W := by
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
      exact h5

/-- **The mass of the limit of the blocks**, with the pulled vector: `W'` in place of `W ≤ √3 b`. -/
theorem limit_priceE {b : ℝ} (hb : 0 < b) (hb2 : b ≤ 1 / 2) (hP : Zigzag.PriceBounds b) (hS : Zigzag.SawtoothWall) (hF : Box.PairFloor b) (hO : RimOther b) (hW : S12.RimOwn)
    (hC : Calibration) (hU : PairSupply) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ η₀ > 0, ∀ τ₀ : ℝ, NoCoincidence τ₀ → ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ r > 0,
      ∀ (S : Runs) (ι : ℝ) (θ τ : ℕ → ℝ) (B : Blk S ι θ) (W W' B₀ : ℝ), 0 < ι → ι ≤ 1 / 100 → volume.real (S.strip ι \ B.K.E B.p) ≤ C₁ * η * ι * S.lam ^ 2 →
        (∀ n, tiltDist (S.β n - θ n) τ₀ ≤ r) → (∀ n, S.R n * tiltDist (τ n) (S.β n - θ n) ≤ B₀) →
        W ≤ 1 / 2 → (∀ᶠ n in atTop, W ≤ eRim (τ n)) → Pull (2 * b) W W' → (W' - C * (ι + √η)) * S.lam ≤ B.μ.real Set.univ := by
  obtain ⟨C₂, hC₂, η₂, hη₂, hW⟩ := hW
  obtain ⟨C₃, hC₃, hC⟩ := hC
  obtain ⟨η₃, hη₃, Cp, hP⟩ := hP
  obtain ⟨η₄, hη₄, C₄, hS⟩ := hS
  refine ⟨C₂ + |C₄| + 8 + C₃ + C₃ * (C₁ + 1), by positivity, min (min η₂ η₃) (min η₄ (1 / 8)), by positivity, fun τ₀ hτ₀ η hη hη0 => ?_⟩
  have e2 : η ≤ η₂ := hη0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e3 : η ≤ η₃ := hη0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e4 : η ≤ η₄ := hη0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e5 : η ≤ 1 / 8 := hη0.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨r₂, hr₂, hW⟩ := hW τ₀ hτ₀ η hη e2
  obtain ⟨L₃, r₃, hr₃, hP⟩ := hP (-τ₀) (noCoincidence_neg hτ₀) η hη e3
  obtain ⟨L₄, r₄, hr₄, hS⟩ := hS (-τ₀) (noCoincidence_neg hτ₀) η hη e4
  have hω : 0 < tiltDist τ₀ 0 := Zigzag.Rd.tilt_pos hτ₀
  refine ⟨min (min r₂ r₃) (min r₄ (tiltDist τ₀ 0 / 2)), by positivity, fun S ι θ τ B W W' B₀ hι hι1 hvol hr hτ hWh hWw hWb => ?_⟩
  have hR : Tendsto S.R atTop atTop := B.lim.top
  have hlam := S.lam_pos
  have hμ : 0 ≤ B.μ.real Set.univ := measureReal_nonneg
  have hsη : 0 < √η := Real.sqrt_pos.2 hη
  have hηs : η ≤ √η := by
    rw [Real.le_sqrt hη.le hη.le]
    nlinarith
  -- the height of the vector
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, m₀ = W' - (C₂ + |C₄|) * √η := ⟨_, rfl⟩
  have hWW := hWb.le
  have k1 : 0 ≤ (C₂ + |C₄|) * ι := by positivity
  have k2 : 0 ≤ C₃ * √η := by positivity
  have k3 : 0 ≤ C₃ * (C₁ + 1) * ι := by positivity
  have k4 : C₃ * (C₁ + 1) * η ≤ C₃ * (C₁ + 1) * √η := mul_le_mul_of_nonneg_left hηs (by positivity)
  have k5 : 0 ≤ C₂ * √η := by positivity
  have k6 : C₄ * √η ≤ |C₄| * √η := mul_le_mul_of_nonneg_right (le_abs_self _) hsη.le
  have k7 : 0 ≤ |C₄| * √η := by positivity
  have hsum : W' - (C₂ + |C₄| + 8 + C₃ + C₃ * (C₁ + 1)) * (ι + √η) ≤ m₀ - (8 * η + C₃ * (ι + (C₁ + 1) * η)) := by
    rw [hm₀]
    linarith
  rcases le_or_gt m₀ 0 with h0 | h0
  · refine le_trans (mul_nonpos_of_nonpos_of_nonneg (hsum.trans ?_) hlam.le) hμ
    have : 0 ≤ 8 * η + C₃ * (ι + (C₁ + 1) * η) := by positivity
    linarith
  -- the numbers of `E99Hoop/Zigzag`
  obtain ⟨Z, z1, z2, z3, z4, z5, z6, z7, z8⟩ := exists_para' S hR (L := max L₃ L₄) hη hr hτ
  have hP := hP Z z1 (z7 _ _ _ e3 (le_max_left _ _) ((min_le_left _ _).trans (min_le_right _ _)))
  have hS := hS Z z1 (z7 _ _ _ e4 (le_max_right _ _) ((min_le_right _ _).trans (min_le_left _ _)))
  -- the vector
  have hpull : Pull (2 * b) (W - (C₂ + |C₄|) * √η) m₀ := by
    rw [hm₀]
    exact hWb.shift (by positivity) (by linarith)
  obtain ⟨v', v1, hv2, v3⟩ := vectorPulled (F := Z.price) (a := b / 2) (C := Cp) (by positivity) (fun ν hν => (hP ν hν).2) (Zigzag.Rd.price_turn Z) h0
    (fun k lam ν a1 a2 a3 => by
      refine le_trans ?_ (hS W k lam ν (z8 W hWw) a1 a2 a3)
      linarith) (by positivity) hpull
  have hm2 : m₀ ≤ 2 * b := by
    have h1 := real_inner_le_norm v' (e (π / 2))
    rw [v1, norm_e, mul_one] at h1
    exact h1.trans hv2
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
      linarith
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
      have h1 := hW S ι θ τ B x D W B₀ hι hx hD (fun n => (hr n).trans ((min_le_left _ _).trans (min_le_left _ _))) hτ hWh hWw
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
        linarith

end block

section price

open Block Rim

theorem IsPrice.abs_le {b c : ℝ} {G : ℝ → ℝ} (h : IsPrice b c G) (x y : ℝ) : |G x - G y| ≤ |x - y| := by
  rcases le_total x y with h1 | h1
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.2 (h.mono _ _ h1)), abs_of_nonneg (sub_nonneg.2 h1)]
    exact h.lip _ _ h1
  · rw [abs_of_nonneg (sub_nonneg.2 (h.mono _ _ h1)), abs_of_nonneg (sub_nonneg.2 h1)]
    exact h.lip _ _ h1

theorem IsPrice.continuous {b c : ℝ} {G : ℝ → ℝ} (h : IsPrice b c G) : Continuous G :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    exact h.abs_le x y).continuous

/-- **Proposition 6.3** with the price function `G`. -/
def BlockPriceE (G : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ ι : ℝ, 0 < ι → ι ≤ 1 / 100 → ∃ η₀ > 0, ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ τ₀ : ℝ, NoCoincidence τ₀ → ∃ r > 0, ∃ ϑ > 0,
    ∀ K Λ B : ℝ, ∃ D₀ : ℝ, ∀ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ) (i : ℤ) (θ τ W : ℝ) (p : ℝ²), D₀ ≤ H.D →
      √H.D ≤ Λ * N → (N : ℝ) ≤ Λ * √H.D → H.turn a N ≤ K * N / H.D → H.Clean ι ϑ a N → H.FitsStrip ι (ι * η) a N θ p →
      a ≤ i → i < a + N → tiltDist (H.α i - θ) τ₀ ≤ r → √H.D * tiltDist τ (H.α i - θ) ≤ B →
      0 ≤ W → W ≤ 1 / 2 → W ≤ eRim τ → (G W - C * (ι + √η)) * N ≤ H.cost ι a N

/-- **Proposition 6.3 from its lemmas**, for a price function. -/
theorem blockPriceE_of {b c : ℝ} {G : ℝ → ℝ} (hb : 0 < b) (hb2 : b ≤ 1 / 2) (hG : IsPrice b c G) (hE : BlockExists) (hP : Zigzag.PriceBounds b) (hZ : Zigzag.SawtoothWall)
    (hF : Box.PairFloor b) (hO : RimOther b) (hW : S12.RimOwn) (hC : Calibration) (hU : PairSupply) : BlockPriceE G := by
  obtain ⟨σ₁, hσ₁, C₁, hC₁, hE⟩ := hE
  obtain ⟨C, hC0, η₀, hη₀, hL⟩ := limit_priceE hb hb2 hP hZ hF hO hW hC hU hC₁
  refine ⟨C + 2, fun ι hι hι1 => ⟨min (min η₀ σ₁) 1, by positivity, fun η hη hη0 τ₀ hnc => ?_⟩⟩
  have e1 : η ≤ η₀ := hη0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : η ≤ σ₁ := hη0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : η ≤ 1 := hη0.trans (min_le_right _ _)
  obtain ⟨r, hr, hL⟩ := hL τ₀ hnc η hη e1
  refine ⟨r, hr, 1, one_pos, fun K Λ B₀ => ?_⟩
  by_contra hcon
  push Not at hcon
  choose A H a N i θ τ V p h1 h2 h3 h4 _ h6 h7 h8 h9 h11 w0 w1 w2 h12 using fun n : ℕ => hcon n
  have hs : 0 < ι + √η := by positivity
  have hD : ∀ n, 0 < (H n).D := fun n => lt_of_lt_of_le (by norm_num) (H n).big
  have hR : ∀ n, 0 < √(H n).D := fun n => Real.sqrt_pos.2 (hD n)
  have hΛ : 0 < Λ := by
    by_contra h
    have h5 : Λ * (N 0 : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (Nat.cast_nonneg _)
    linarith [h2 0, hR 0]
  -- a subsequence along which everything converges
  obtain ⟨⟨lam, u, W⟩, ⟨⟨hl1, -⟩, hu, hW1, hW2⟩, ψ₀, hψ₀, hlim⟩ := (isCompact_Icc.prod ((isCompact_sphere (0 : ℝ²) 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2)))).tendsto_subseq
    (x := fun n => ((N n : ℝ) / √(H n).D, e ((H n).α (i n) + π), V n)) (s := Set.Icc (1 / Λ) Λ ×ˢ _) fun n => by
      refine ⟨⟨?_, ?_⟩, ?_, w0 n, w1 n⟩
      · rw [div_le_div_iff₀ hΛ (hR n)]
        linarith [h2 n]
      · rw [div_le_iff₀ (hR n)]
        exact h3 n
      · rw [mem_sphere_zero_iff_norm, norm_e]
  obtain ⟨t1, t23⟩ := Prod.tendsto_iff _ _ |>.1 hlim
  obtain ⟨t2, t3⟩ := Prod.tendsto_iff _ _ |>.1 t23
  obtain ⟨φ, -, hφ⟩ := exists_e_eq (v := u) (by simpa using hu)
  have hlam : 0 < lam := lt_of_lt_of_le (by positivity) hl1
  let S : Runs :=
    { A := fun n => A (ψ₀ n)
      H := fun n => H (ψ₀ n)
      a := fun n => a (ψ₀ n)
      N := fun n => N (ψ₀ n)
      i := fun n => i (ψ₀ n)
      φ := φ
      lam := lam
      K := K
      lam_pos := hlam
      top := tendsto_atTop_mono (fun n => (Nat.cast_le.2 (hψ₀.id_le n)).trans (h1 (ψ₀ n))) tendsto_natCast_atTop_atTop
      len := t1
      turn := fun n => h4 (ψ₀ n)
      lo := fun n => h7 (ψ₀ n)
      hi := fun n => h8 (ψ₀ n)
      dir := by
        rw [← hφ]
        exact t2 }
  -- the limit of the blocks
  obtain ⟨ψ, hψ, X, hX⟩ := hE S ι η (1 / 2 * Λ) (fun n => θ (ψ₀ n)) (fun n => p (ψ₀ n)) hι hι1 hη e3
    ((mul_le_mul_of_nonneg_right (hι1.trans (by norm_num)) hη.le).trans ((one_mul η).le.trans e2)) (fun n => h6 (ψ₀ n)) fun n => by
      refine (h12 (ψ₀ n)).le.trans ?_
      have g1 : G (V (ψ₀ n)) - (C + 2) * (ι + √η) ≤ 1 / 2 := by
        have : 0 ≤ (C + 2) * (ι + √η) := by positivity
        linarith [hG.le_self (w0 (ψ₀ n)), w1 (ψ₀ n)]
      calc _ ≤ 1 / 2 * (N (ψ₀ n) : ℝ) := mul_le_mul_of_nonneg_right g1 (Nat.cast_nonneg _)
        _ ≤ 1 / 2 * (Λ * √(H (ψ₀ n)).D) := mul_le_mul_of_nonneg_left (h3 _) (by norm_num)
        _ = _ := (mul_assoc _ _ _).symm
  have t1' : Tendsto (fun n => (N (ψ₀ (ψ n)) : ℝ) / √(H (ψ₀ (ψ n))).D) atTop (𝓝 lam) := t1.comp hψ.tendsto_atTop
  have t3' : Tendsto (fun n => V (ψ₀ (ψ n))) atTop (𝓝 W) := t3.comp hψ.tendsto_atTop
  have t4' : Tendsto (fun n => G (V (ψ₀ (ψ n)))) atTop (𝓝 (G W)) := (hG.continuous.tendsto W).comp t3'
  -- the height
  obtain ⟨x, hx⟩ : ∃ x, x = max 0 (W - ι) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact le_max_left _ _
  have hx1 : W - ι ≤ x := by rw [hx]; exact le_max_right _ _
  have hGx : G W - ι ≤ G x := by
    have := hG.lip x W (by rw [hx]; exact max_le hW1 (by linarith))
    linarith
  obtain ⟨W₁, -, hW₁, hpull⟩ := hG.pull x hx0
  -- its mass from below
  have low := hL (S.comp hψ) ι ((fun n => θ (ψ₀ n)) ∘ ψ) (fun n => τ (ψ₀ (ψ n))) X W₁ (G x) B₀ hι hι1 hX (fun n => h9 _) (fun n => h11 _) (hW₁.trans (by rw [hx]; exact max_le (by norm_num) (by linarith)))
    ((t3'.eventually_const_lt (show W - ι < W by linarith)).mono fun n hn => hW₁.trans (by rw [hx]; exact max_le ((w0 _).trans (w2 _)) (hn.le.trans (w2 _)))) hpull
  -- and from above
  have up : X.μ.real Set.univ ≤ (G W - (C + 2) * (ι + √η)) * lam := by
    refine le_of_forall_pos_le_add fun ε hε => X.mass _ ?_
    filter_upwards [((t4'.sub_const ((C + 2) * (ι + √η))).mul t1').eventually_lt_const (lt_add_of_pos_right _ hε)] with n hn
    have g1 := hR (ψ₀ (ψ n))
    rw [← mul_div_assoc, div_lt_iff₀ g1] at hn
    exact (h12 (ψ₀ (ψ n))).le.trans hn.le
  have h13 : (G x - C * (ι + √η)) * lam ≤ (G W - (C + 2) * (ι + √η)) * lam := low.trans up
  have h14 := le_of_mul_le_mul_right h13 hlam
  have h15 : 0 < √η := Real.sqrt_pos.2 hη
  linarith

/-- **Proposition 6.3** for a price function, from the wave functions. -/
theorem blockPriceE {b c : ℝ} {G : ℝ → ℝ} (hb : 0 < b) (hb2 : b ≤ 1 / 2) (hG : IsPrice b c G) (hw : ExistsWave b) (hW : S12.RimOwn) : BlockPriceE G :=
  blockPriceE_of hb hb2 hG (blockExists_of hullLocal column) (Zigzag.priceBounds hb hw) (Zigzag.sawtoothWall hb hw) (Box.pairFloor hb hw) (rimOther hw) hW calibration pairSupply

end price

section few

open ShortRun ShortRun.Fr Rim

/-- **Almost every tilt is a density point of the tilts with nearly as large a value of `u`.** -/
theorem ae_density' {u : ℝ → ℝ} (hum : Measurable u) : ∀ᵐ τ₀ : ℝ, ∀ q : ℚ, (q : ℝ) ≤ u τ₀ → ∀ κ > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
    volume.real (Metric.closedBall τ₀ r ∩ {τ | u τ < q}) ≤ κ * r := by
  rw [ae_all_iff]
  intro q
  have hm : MeasurableSet {τ : ℝ | u τ < q} := measurableSet_lt hum measurable_const
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet (volume : Measure ℝ) hm] with τ₀ h hq κ hκ
  have hn : τ₀ ∉ {τ : ℝ | u τ < q} := fun h1 => absurd (show u τ₀ < q from h1) (not_lt.2 hq)
  rw [Set.indicator_of_notMem hn] at h
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at h2
  filter_upwards [h2.eventually_lt_const (show 0 < κ / 2 by positivity), self_mem_nhdsWithin] with r h3 hr
  have hr : 0 < r := hr
  rw [Function.comp_apply, ENNReal.toReal_div, ← measureReal_def, ← measureReal_def, Real.volume_real_closedBall hr.le, div_lt_iff₀ (by positivity),
    Set.inter_comm] at h3
  linarith

/-- **Few exceptional sides.** -/
theorem excFewE {u : ℝ → ℝ} (hum : Measurable u) : S12.ExcFew u := by
  classical
  filter_upwards [ae_noCoincidence, ae_density' hum] with τ₀ g2 g3
  refine ⟨g2, fun ε hε => ?_⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show u τ₀ - ε < u τ₀ by linarith)
  obtain ⟨r₁, hr₁, h1⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (g3 q hq2.le (ε / 24) (by positivity))
  have hr₁ : 0 < r₁ := hr₁
  refine ⟨min (r₁ / 4) (1 / 100), by positivity, fun ρ hρ hρ1 => ⟨((7 / ρ) ^ 2) ^ 2, fun A H a N θr hD hN1 hN2 htilt => ?_⟩⟩
  have hρ2 : ρ ≤ r₁ / 4 := hρ1.trans (min_le_left _ _)
  have hρ3 : ρ ≤ 1 / 100 := hρ1.trans (min_le_right _ _)
  have hG : volume.real (Metric.closedBall τ₀ (4 * ρ) ∩ {τ | u τ < q}) ≤ ε / 24 * (4 * ρ) := h1 (show 4 * ρ ∈ Set.Ioc 0 r₁ from ⟨by positivity, by linarith⟩)
  obtain ⟨q1, q2⟩ := sqrt_facts H.D_ge
  have hD0 : 0 < H.D := by linarith [H.D_ge]
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN1
  obtain ⟨t1, t2⟩ := turn_run H hρ (by linarith) hD a hN1
  have t3 : 5 * (N : ℝ) / H.D ≤ 5 * ρ := by
    rw [div_le_iff₀ hD0]
    linarith
  obtain ⟨k, hk⟩ := common_turn H hρ3 (by exact_mod_cast hN0) (t2.trans t3) htilt
  obtain ⟨h, hh⟩ : ∃ h, h = 1 / √H.D := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; positivity
  have hhs : √H.D * h = 1 := by rw [hh, mul_one_div, div_self (by linarith)]
  have hhρ : h ≤ ρ := by
    rw [div_le_iff₀ hρ] at t1
    refine le_of_mul_le_mul_left ?_ (show 0 < √H.D by linarith)
    rw [hhs]
    linarith
  -- the exceptional sides
  obtain ⟨V, hV⟩ : ∃ V, V = (Finset.Ico a (a + N)).filter fun j => ¬ ∃ τ, √H.D * tiltDist τ (H.α j - θr) ≤ 1 ∧ u τ₀ - ε ≤ u τ := ⟨_, rfl⟩
  refine ⟨V, ?_, fun j hj1 hj2 hj => ?_⟩
  · have hcount := card_mul_le (f := fun j => H.α j - θr - k * (π / 3)) (V := V) (c := 3 * √H.D) hh0 (by positivity)
      (fun i _ j _ hij hd => count_short H hij (by rw [← hh]; linarith)) (G := Metric.closedBall τ₀ (4 * ρ) ∩ {τ | u τ < q})
      ((measure_mono Set.inter_subset_left).trans_lt measure_closedBall_lt_top).ne (fun j hj τ hτ => by
        rw [hV, Finset.mem_filter, Finset.mem_Ico] at hj
        rw [Metric.mem_closedBall, Real.dist_eq] at hτ
        have b1 := abs_le.1 hτ
        have b2 := abs_le.1 (hk j hj.1.1 hj.1.2)
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_closedBall, Real.dist_eq]
          exact abs_le.2 ⟨by linarith, by linarith⟩
        · by_contra hw
          have hw : (q : ℝ) ≤ u τ := not_lt.1 hw
          refine hj.2 ⟨τ, ?_, by linarith⟩
          have b3 : tiltDist τ (H.α j - θr) ≤ h := by
            have b4 := tiltDist_le_abs τ (H.α j - θr - k * (π / 3))
            have b5 := tiltDist_add_int (H.α j - θr - k * (π / 3)) τ k
            rw [sub_add_cancel] at b5
            rw [tiltDist_comm, b5, tiltDist_comm]
            exact b4.trans hτ
          rw [← hhs]
          exact mul_le_mul_of_nonneg_left b3 (Real.sqrt_nonneg _))
    have c1 : (V.card : ℝ) * h ≤ 3 * √H.D * (ε / 24 * (4 * ρ)) := hcount.trans (mul_le_mul_of_nonneg_left hG (by positivity))
    have c2 := mul_le_mul_of_nonneg_left c1 (Real.sqrt_nonneg H.D)
    have c3 : √H.D * ((V.card : ℝ) * h) = V.card := by
      rw [mul_left_comm, hhs, mul_one]
    have c4 : √H.D * (3 * √H.D * (ε / 24 * (4 * ρ))) = ε * (ρ / 2 * H.D) := by
      calc _ = √H.D ^ 2 * (ε * (ρ / 2)) := by ring
        _ = _ := by rw [q2]; ring
    rw [c3, c4] at c2
    exact c2.trans (mul_le_mul_of_nonneg_left hN1 hε.le)
  · by_contra hcon
    exact hj (by rw [hV]; exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hj1, hj2⟩, hcon⟩)

end few

section run

open ShortRun ShortRun.As Rim E99Hoop.Price

variable {A : Finset ℝ²}

/-- **No run of the class is bad**, for one hoop: the induction. The hypotheses are what the two cases say for this hoop. -/
theorem no_badE {u : ℝ → ℝ} {H : RimData A} {ι σ ϑ η θr g m w₀ ε s Λ C B K r τ₀ N₀ : ℝ} {V V₁ V₂ : Finset ℤ} {a : ℤ} {N : ℕ} (hD : 0 < √H.D) (hη : 0 < η) (hs : 0 < s) (hC : 0 < C) (hsC : s * C ≤ Λ)
    (hΛ : 1 / s ≤ Λ) (hB : B = 1 + 4 * η / s) (hg1 : g < 1) (hε : 0 < ε) (hg : g = m - 3 * ε) (hm : m ≤ w₀) (hV₁ : V₁ ⊆ V) (hV₂ : V₂ ⊆ V) (hN₀ : 1 ≤ N₀) (hN₀s : N₀ ≤ s * √H.D) (hr : 4 * η / N₀ ≤ r / 2)
    (htilt : ∀ j, a ≤ j → j < a + N → tiltDist (H.α j - θr) τ₀ ≤ r / 2)
    (hexc : ∀ j, a ≤ j → j < a + N → j ∉ V₁ → ∃ τ, √H.D * tiltDist τ (H.α j - θr) ≤ 1 ∧ w₀ - ε ≤ u τ)
    (hsharp : ∀ (a' : ℤ) (N' : ℕ), 1 ≤ N' → a ≤ a' → a' + N' ≤ a + N → H.turn a' N' ≤ K * N' / H.D ∨ ∀ j, a' ≤ j → j < a' + N' → j ∈ V₂)
    (hH : ∀ (a' : ℤ) (N' : ℕ) (i : ℤ) (θ τ : ℝ) (p : ℝ²), √H.D ≤ Λ * N' → (N' : ℝ) ≤ Λ * √H.D → H.turn a' N' ≤ K * N' / H.D → H.Clean ι ϑ a' N' →
      H.FitsStrip ι σ a' N' θ p → a' ≤ i → i < a' + N' → tiltDist (H.α i - θ) τ₀ ≤ r → √H.D * tiltDist τ (H.α i - θ) ≤ B → w₀ - ε ≤ u τ →
      (m - ε - ε) * N' ≤ H.cost ι a' N')
    (hT : ∀ (a' : ℤ) (N' : ℕ), a ≤ a' → a' + N' ≤ a + N → Λ * √H.D ≤ N' → Right H ι σ ϑ η θr a' N' → Lg.Shorter H ι σ ϑ η θr g (N' / C) V a' N' → NotBad H ι g V a' N') :
    ∀ (N' : ℕ) (a' : ℤ), a ≤ a' → a' + N' ≤ a + N → s * √H.D ≤ N' → Right H ι σ ϑ η θr a' N' → NotBad H ι g V a' N' := by
  intro N'
  induction N' using Nat.strong_induction_on with
  | _ N' ih =>
  intro a' ha1 ha2 h1 hQ
  have hN := hN₀s.trans h1
  have hN1 : (1 : ℝ) ≤ N' := hN₀.trans hN
  have hN0 : (0 : ℝ) < N' := by linarith
  have hN1' : 1 ≤ N' := by exact_mod_cast hN1
  by_cases hall : ∀ j, a' ≤ j → j < a' + N' → j ∈ V
  · have h1 := share_full hall
    have h2 := cost_nonneg H ι a' N'
    unfold NotBad
    nlinarith
  push Not at hall
  obtain ⟨i, hi1, hi2, hiV⟩ := hall
  have hturn : H.turn a' N' ≤ K * N' / H.D := (hsharp a' N' hN1' ha1 ha2).resolve_right fun h => hiV (hV₂ (h i hi1 hi2))
  obtain ⟨θ, p, hfit, hθ⟩ := hQ.lat
  obtain ⟨τ, hτi, hwτ⟩ := hexc i (by omega) (by omega) fun h => hiV (hV₁ h)
  have hθr : tiltDist (H.α i - θ) (H.α i - θr) ≤ 4 * η / N' := by rwa [tiltDist_sub_left]
  have h4 : 4 * η / N' ≤ r / 2 := (div_le_div_of_nonneg_left (by positivity) (by linarith) hN).trans hr
  have hnear : tiltDist (H.α i - θ) τ₀ ≤ r := by
    have h5 := tiltDist_triangle (H.α i - θ) (H.α i - θr) τ₀
    have h6 := htilt i (by omega) (by omega)
    linarith
  have hττ : tiltDist τ (H.α i - θ) ≤ tiltDist τ (H.α i - θr) + 4 * η / N' := by
    have h5 := tiltDist_triangle τ (H.α i - θr) (H.α i - θ)
    rw [tiltDist_comm (H.α i - θr)] at h5
    linarith
  have hsh := share_nonneg V a' N'
  have hsD : √H.D ≤ 1 / s * N' := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hs, mul_comm]
    exact h1
  by_cases h2 : (N' : ℝ) ≤ Λ * √H.D
  · have h3 : √H.D * (4 * η / N') ≤ 4 * η / s := by
      calc √H.D * (4 * η / N') ≤ 1 / s * N' * (4 * η / N') := mul_le_mul_of_nonneg_right hsD (by positivity)
        _ = 4 * η / s := by field_simp
    have h4 := hH a' N' i θ τ p (hsD.trans (mul_le_mul_of_nonneg_right hΛ hN0.le)) h2 hturn hQ.clean hfit hi1 hi2 hnear (by
      have h5 := mul_le_mul_of_nonneg_left hττ hD.le
      rw [mul_add] at h5
      rw [hB]
      linarith) hwτ
    unfold NotBad
    have h5 : g * N' < (m - ε - ε) * N' := mul_lt_mul_of_pos_right (by linarith) hN0
    linarith
  · have h2 := (not_le.1 h2).le
    refine hT a' N' ha1 ha2 h2 hQ fun a'' N'' h3 h4 h5 h6 h7 => ih N'' h5 a'' (by omega) (by omega) (le_trans ?_ h6) h7
    rw [le_div_iff₀ hC, mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hsC hD.le).trans h2

set_option maxHeartbeats 1600000 in
/-- **The one rim theorem from the parts of 6.7**, for a price function and a function `u ≤ eRim`. -/
theorem rimAll_of_parts {b : ℝ} {G u : ℝ → ℝ} (hu : Under u) (hb : 0 < b) (hb1 : 39 / 20 * b < 1) (hG : IsPrice b (39 / 20) G) (hFR : FirstRun) (hEF : S12.ExcFew u) (hSF : SharpFew) (hRL : Rim.RunLattice) 
    (hBP : BlockPriceE G) (hLS : LongStepC b) : RimPriceE G u := by
  obtain ⟨σ₀, hσ₀, hFR⟩ := hFR
  obtain ⟨c₁, hc₁, hc₁1, hRL⟩ := hRL
  obtain ⟨CB, hBP⟩ := hBP
  obtain ⟨ι₀, hι₀, hLS⟩ := hLS
  intro A hA L i
  have hae : ∀ᵐ α : ℝ, NoCoincidence (L.tilt i α) ∧ ∀ ε > 0, ∃ ρ₁ > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ → ∃ D₀ : ℝ,
      ∀ (A : Finset ℝ²) (H : RimData A) (a : ℤ) (N : ℕ) (θr : ℝ), D₀ ≤ H.D → ρ / 2 * H.D ≤ N → (N : ℝ) ≤ ρ * H.D →
        (∀ j, a ≤ j → j < a + N → tiltDist (H.α j - θr) (L.tilt i α) ≤ 3 * ρ) →
        ∃ V : Finset ℤ, (V.card : ℝ) ≤ ε * N ∧ ∀ j, a ≤ j → j < a + N → j ∉ V →
          ∃ τ, √H.D * tiltDist τ (H.α j - θr) ≤ 1 ∧ u (L.tilt i α) - ε ≤ u τ := by
    have h1 := (measurePreserving_add_right (volume : Measure ℝ) (π / 2 - L.θ i)).quasiMeasurePreserving.ae hEF
    filter_upwards [h1] with α h
    have h2 : L.tilt i α = α + (π / 2 - L.θ i) := by rw [HoopLimit.tilt]; ring
    rw [h2]
    exact h
  filter_upwards [hFR A hA L i, hae, L.a_lim] with α h1 h2 h3 hα
  obtain ⟨hnoc, h2⟩ := h2
  have ha0 : 0 ≤ L.a α := by
    refine ge_of_tendsto h3 ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr : 0 < r := hr
    positivity
  by_contra hcon
  rw [not_le] at hcon
  set τ₀ := L.tilt i α with hτ₀
  set m := G (u τ₀) with hm
  have hm1 : m ≤ 39 / 20 * b := hG.top _
  have hm2 : m ≤ u τ₀ := hG.le_self (hu.nonneg _)
  obtain ⟨ε, hε, hεa⟩ : ∃ ε : ℝ, 0 < ε ∧ L.a α ≤ m - 20 * ε := ⟨(m - L.a α) / 20, by linarith, by linarith⟩
  obtain ⟨K, hK⟩ := hSF ε hε
  -- ι
  set C := |CB| + 1 with hC
  have hC1 : 1 ≤ C := by linarith [abs_nonneg CB]
  have hCB : CB ≤ C := by linarith [le_abs_self CB]
  obtain ⟨ι, hι, hι1, hι2, hι3, hι4⟩ : ∃ ι : ℝ, 0 < ι ∧ ι ≤ ι₀ ∧ ι ≤ 1 / 100 ∧ ι ≤ ε / 10 ∧ ι ≤ ε / (2 * C) :=
    ⟨min (min ι₀ (1 / 100)) (min (ε / 10) (ε / (2 * C))), lt_min (lt_min hι₀ (by norm_num)) (lt_min (by positivity) (by positivity)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨ηB, hηB, hBP⟩ := hBP ι hι hι2
  -- η
  obtain ⟨η, hη, hη1, hη2, hη3, hη4, hη5, hη6⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 200 ∧ η ≤ 1 / 200 ∧ η ≤ ηB ∧ η ≤ σ₀ ∧ η ≤ ι₀ ∧ η ≤ (ε / (2 * C)) ^ 2 :=
    ⟨min (min (1 / 200) (1 / 200)) (min (min ηB σ₀) (min ι₀ ((ε / (2 * C)) ^ 2))),
      lt_min (lt_min (by norm_num) (by norm_num)) (lt_min (lt_min hηB hσ₀) (lt_min hι₀ (by positivity))),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hsq : √η ≤ ε / (2 * C) := (Real.sqrt_le_sqrt hη6).trans (by rw [Real.sqrt_sq (by positivity)])
  have herr : ∀ C' : ℝ, C' ≤ C → C' * (ι + √η) ≤ ε := by
    intro C' hC'
    calc C' * (ι + √η) ≤ C * (ι + √η) := mul_le_mul_of_nonneg_right hC' (by positivity)
      _ ≤ C * (ε / (2 * C) + ε / (2 * C)) := mul_le_mul_of_nonneg_left (add_le_add hι4 hsq) (by linarith)
      _ = ε := by field_simp; ring
  have hη7 : η < 1 / 100 := by linarith
  obtain ⟨ϑR, hϑR, NR, hRL⟩ := hRL ι hι hι2 η hη hη7
  obtain ⟨rB, hrB, ϑB, hϑB, hBP⟩ := hBP η hη hη3 τ₀ hnoc
  set σ := c₁ * ι * η with hσ
  have hσ1 : 0 < σ := by positivity
  have hσ2 : σ ≤ ι * η := by rw [hσ, mul_assoc]; exact mul_le_of_le_one_left (by positivity) hc₁1
  have hση : σ ≤ η := hσ2.trans (mul_le_of_le_one_left hη.le (by linarith))
  obtain ⟨ϑ, hϑ, hϑ1, hϑ2, hϑ3⟩ : ∃ ϑ : ℝ, 0 < ϑ ∧ ϑ ≤ ϑR ∧ ϑ ≤ ϑB ∧ ϑ ≤ ι * b / 8 :=
    ⟨min (min ϑR ϑB) (ι * b / 8), lt_min (lt_min hϑR hϑB) (by positivity), (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  obtain ⟨N₀, hN₀1, hN₀2, hN₀3, hN₀4⟩ : ∃ N₀ : ℝ, 1 ≤ N₀ ∧ NR ≤ N₀ ∧ 0 ≤ N₀ ∧ 8 * η / rB ≤ N₀ :=
    ⟨max (max 1 NR) (max 0 (8 * η / rB)), (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hU : Unique ι σ η N₀ := fun A' H a N hN hN' θ θ' p p' hθ hθ' => (hRL A' H a N (hN₀2.trans hN) hN').2 θ θ' p p' hθ hθ'
  obtain ⟨ΛL, CL, hCL, ρL, hρL, DL, hLS⟩ := hLS ι hι hι1 η σ ϑ N₀ hη hη7 hσ1 (hση.trans hη5) hϑ hϑ3 hU
  obtain ⟨Λ, hΛ1, hΛ2, hΛ3⟩ : ∃ Λ : ℝ, 1 ≤ Λ ∧ ΛL ≤ Λ ∧ CL ≤ Λ := ⟨max 1 (max ΛL CL), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Λ / CL := ⟨_, rfl⟩
  have hsC : s * CL = Λ := by rw [hs, div_mul_cancel₀ _ hCL.ne']
  have hs1 : 1 ≤ s := by rwa [hs, one_le_div hCL]
  have hs0 : 0 < s := by linarith
  obtain ⟨DB, hBP⟩ := hBP K Λ (1 + 4 * η / s)
  obtain ⟨ρ₁, hρ₁, h1⟩ := h1 hα ι σ ϑ N₀ hι hι2 hσ1 (hση.trans hη4) hϑ
    (fun A' H a N hN hN' hcl => (hRL A' H a N (hN₀2.trans hN) hN').1 (clean_mono hcl hϑ1)) ε hε
  obtain ⟨ρ₂, hρ₂, h2⟩ := h2 ε hε
  obtain ⟨ρ, hρ, hρ1, hρ2, hρ3, hρ4, hρ5⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ ∧ ρ ≤ ρL ∧ ρ ≤ 1 / 1000 ∧ ρ ≤ rB / 6 :=
    ⟨min (min ρ₁ ρ₂) (min (min ρL (1 / 1000)) (rB / 6)), lt_min (lt_min hρ₁ hρ₂) (lt_min (lt_min hρL (by norm_num)) (by positivity)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨De, h2⟩ := h2 ρ hρ hρ2
  obtain ⟨Ds, hK⟩ := hK ρ hρ (by linarith)
  have hev := hA.diam.eventually_ge_atTop (max (max (max De Ds) (max DL DB)) (max (N₀ ^ 2) ((2 * s / ρ) ^ 2)))
  obtain ⟨n, ⟨H, a, N, θr, p, hN1, hN2, hcl, hfit, hcost, htilt⟩, hD⟩ := ((h1 ρ hρ hρ1).and hev).exists
  have hD : max (max (max De Ds) (max DL DB)) (max (N₀ ^ 2) ((2 * s / ρ) ^ 2)) ≤ H.D := hD
  have hDe : De ≤ H.D := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hD
  have hDs : Ds ≤ H.D := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hD
  have hDL : DL ≤ H.D := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hD
  have hDB : DB ≤ H.D := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hD
  have hD0 : 0 < H.D := by have := H.big; rw [RimData.D]; linarith
  have hsD : 0 < √H.D := Real.sqrt_pos.2 hD0
  have hN₀D : N₀ ≤ s * √H.D := (Real.le_sqrt_of_sq_le (((le_max_left _ _).trans (le_max_right _ _)).trans hD)).trans (le_mul_of_one_le_left hsD.le hs1)
  have hDN : s * √H.D ≤ N := by
    have h4 : 2 * s / ρ ≤ √H.D := Real.le_sqrt_of_sq_le (((le_max_right _ _).trans (le_max_right _ _)).trans hD)
    rw [div_le_iff₀ hρ] at h4
    have h5 := mul_le_mul_of_nonneg_right h4 hsD.le
    rw [show √H.D * ρ * √H.D = ρ * (√H.D * √H.D) by ring, Real.mul_self_sqrt hD0.le] at h5
    linarith
  obtain ⟨V₁, hV₁, hexc⟩ := h2 (A n) H a N θr hDe hN1 hN2 htilt
  obtain ⟨V₂, hV₂, hsharp⟩ := hK (A n) H a N hDs hN1 hN2
  have hN0 : (0 : ℝ) < N := by linarith
  have hND : (N : ℝ) ≤ H.D / 1000 := hN2.trans (by have := mul_le_mul_of_nonneg_right hρ4 hD0.le; linarith)
  have key := no_badE (u := u) (H := H) (w₀ := u τ₀) (ι := ι) (σ := σ) (ϑ := ϑ) (η := η) (θr := θr) (g := m - 3 * ε) (m := m) (ε := ε) (s := s) (Λ := Λ) (C := CL)
    (B := 1 + 4 * η / s) (K := K) (r := rB) (τ₀ := τ₀) (N₀ := N₀) (V := V₁ ∪ V₂) (V₁ := V₁) (V₂ := V₂) (a := a) (N := N) hsD hη hs0 hCL hsC.le (((div_le_one hs0).2 hs1).trans hΛ1) rfl
    (by linarith) hε rfl hm2 Finset.subset_union_left Finset.subset_union_right hN₀1 hN₀D
    (by
      rw [div_le_iff₀ hrB] at hN₀4
      rw [div_le_iff₀ (by linarith)]
      linarith)
    (fun j h4 h5 => (htilt j h4 h5).trans (by linarith))
    (fun j h4 h5 h6 => by
      obtain ⟨τ, h7, h8⟩ := hexc j h4 h5 h6
      exact ⟨τ, h7, h8⟩)
    hsharp
    (fun a' N' i θ τ p h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 => by
      have h15 := hBP (A n) H a' N' i θ τ (u τ) p hDB h4 h5 h6 (clean_mono h7 hϑ2) (fitsStrip_mono h8 hσ2) h9 h10 h11 h13 (hu.nonneg τ) (hu.half τ) (hu.le τ)
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) h15
      have h16 : m - ε ≤ G (u τ) := by
        have h17 := hG.mono _ _ h14
        have h18 := hG.lip _ _ (show u τ₀ - ε ≤ u τ₀ by linarith)
        linarith
      linarith [herr CB hCB])
    (fun a' N' h4 h5 h6 h7 h8 => by
      have h9 : (N' : ℝ) ≤ N := by
        have : (N' : ℤ) ≤ N := by omega
        exact_mod_cast this
      exact hLS (A n) H (m - 3 * ε) θr (V₁ ∪ V₂) a' N' (by linarith) (by linarith) hDL ((mul_le_mul_of_nonneg_right hΛ2 hsD.le).trans h6)
        (h9.trans (hN2.trans (mul_le_mul_of_nonneg_right hρ3 hD0.le))) h7 h8)
  have hQ : Right H ι σ ϑ η θr a N := ⟨hcl, θr, p, hfit, by rw [tiltDist_self]; positivity⟩
  have hbad := key N a le_rfl le_rfl hDN hQ
  unfold NotBad at hbad
  have h4 : share (V₁ ∪ V₂) a N ≤ 2 * ε * N := by
    refine (share_le _ _ _).trans ?_
    have h5 : ((V₁ ∪ V₂).card : ℝ) ≤ V₁.card + V₂.card := by exact_mod_cast Finset.card_union_le _ _
    linarith
  have h5 : L.a α * (1 + 10 * ι) + ε ≤ m - 18 * ε := by
    have h6 : L.a α * (10 * ι) ≤ 1 * ε := mul_le_mul (by linarith) (by linarith) (by positivity) zero_le_one
    linarith
  have h6 := mul_le_mul_of_nonneg_right h5 hN0.le
  have h7 : 0 < ε * N := mul_pos hε hN0
  nlinarith

/-- **The one rim theorem**, from the wave functions. -/
theorem rimAll {b : ℝ} {G u : ℝ → ℝ} (hb : 0 < b) (hb2 : b ≤ 1 / 2) (hG : IsPrice b (39 / 20) G) (hw : ExistsWave b) (hu : Under u) : RimPriceE G u :=
  have hs := S12.rimSlab_of S12.rimFlat
  rimAll_of_parts hu hb (by linarith) hG firstRun (excFewE hu.meas) sharpFew Rim.runLattice
    (blockPriceE hb hb2 hG hw (S12.rimOwn_of hs)) (longStepC hb hw)

end run

end

end E99Hoop.Slim.S06
