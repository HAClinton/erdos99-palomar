module

public import E99Hoop.Block.Exists
public import E99Hoop.Block.Geo
public import E99Hoop.Block.Price
public import E99Hoop.Block.RimOther
public import E99Hoop.Block.RimOwn
public import E99Hoop.Box.PairFloor
public import E99Hoop.Zigzag.Main

@[expose] public section

/-!
# Proposition 6.3: the price of a block (Lean push HBLK)

**`blockPrice : ExistsWave 0.2044 → Rim.BlockPrice 0.2044`**, the text's Proposition 6.3 in the form push HFLAT gave it in `Rim/Statement.lean`: the wave of the certificate is all that is assumed.

`blockPrice_of`: from the lemmas. If the claim fails for some `K, Λ, B`, there are counterexamples `H n` with `D n ≥ n`. Along a subsequence `N/√D`, the direction of the side `i` and
`min (w τ) (√3 b)` converge, so the runs form a sequence `Runs`; `blockExists_of` gives the limit `Blk`, `Pr.limit_price` its mass from below, the costs its mass from above.
The constant is that of `limit_price` plus 2.

Used from other pushes: `Rim.flatSlab` (HFLAT), `Zigzag.priceBounds`, `Zigzag.sawtoothWall` (HZIG), `Box.pairFloor`, `Box.classesExist`, `Box.sideFits`, `Box.collarFits` (HBOX), `rimWindowPrice` (HPRICE).
Rows proposed (the registry holds the reviewed verdict): none of its own; Proposition 6.3 of the written proof.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Block

noncomputable section

/-- **Proposition 6.3 from its lemmas.** -/
theorem blockPrice_of {b : ℝ} (hb : 0 < b) (hb2 : b ≤ 1 / 2) (hE : BlockExists) (hP : Zigzag.PriceBounds b) (hZ : Zigzag.SawtoothWall) (hF : Box.PairFloor b) (hO : RimOther b)
    (hW : RimOwn) (hC : Calibration) (hV : VectorExists) (hU : PairSupply) : Rim.BlockPrice b := by
  obtain ⟨σ₁, hσ₁, C₁, hC₁, hE⟩ := hE
  obtain ⟨C, hC0, η₀, hη₀, hL⟩ := Pr.limit_price hb hb2 hP hZ hF hO hW hC hV hU hC₁
  refine ⟨C + 2, fun ι hι hι1 => ⟨min (min η₀ σ₁) 1, by positivity, fun η hη hη0 τ₀ hg hnc => ?_⟩⟩
  have e1 : η ≤ η₀ := hη0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : η ≤ σ₁ := hη0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : η ≤ 1 := hη0.trans (min_le_right _ _)
  obtain ⟨r, hr, hL⟩ := hL τ₀ hg hnc η hη e1
  refine ⟨r, hr, 1, one_pos, fun K Λ B₀ => ?_⟩
  by_contra hcon
  push Not at hcon
  choose A H a N i θ τ p h1 h2 h3 h4 _ h6 h7 h8 h9 h10 h11 h12 using fun n : ℕ => hcon n
  have hs : 0 < ι + √η := by positivity
  have h3b : 0 < √3 * b := by positivity
  have hD : ∀ n, 0 < (H n).D := fun n => lt_of_lt_of_le (by norm_num) (H n).big
  have hR : ∀ n, 0 < √(H n).D := fun n => Real.sqrt_pos.2 (hD n)
  have hΛ : 0 < Λ := by
    by_contra h
    have h5 : Λ * (N 0 : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (Nat.cast_nonneg _)
    linarith [h2 0, hR 0]
  -- a subsequence along which everything converges
  obtain ⟨⟨lam, u, W⟩, ⟨⟨hl1, -⟩, hu, -, hW2⟩, ψ₀, hψ₀, hlim⟩ := (isCompact_Icc.prod ((isCompact_sphere (0 : ℝ²) 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := √3 * b)))).tendsto_subseq
    (x := fun n => ((N n : ℝ) / √(H n).D, e ((H n).α (i n) + π), min (w (τ n)) (√3 * b))) (s := Set.Icc (1 / Λ) Λ ×ˢ _) fun n => by
      refine ⟨⟨?_, ?_⟩, ?_, le_min (w_nonneg _) h3b.le, min_le_right _ _⟩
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
  obtain ⟨ψ, hψ, X, hX⟩ := hE S ι η (√3 * b * Λ) (fun n => θ (ψ₀ n)) (fun n => p (ψ₀ n)) hι hι1 hη e3
    ((mul_le_mul_of_nonneg_right (hι1.trans (by norm_num)) hη.le).trans ((one_mul η).le.trans e2)) (fun n => h6 (ψ₀ n)) fun n => by
      refine (h12 (ψ₀ n)).le.trans ?_
      have g1 : min (w (τ (ψ₀ n))) (√3 * b) - (C + 2) * (ι + √η) ≤ √3 * b := by
        have : 0 ≤ (C + 2) * (ι + √η) := by positivity
        linarith [min_le_right (w (τ (ψ₀ n))) (√3 * b)]
      calc _ ≤ √3 * b * (N (ψ₀ n) : ℝ) := mul_le_mul_of_nonneg_right g1 (Nat.cast_nonneg _)
        _ ≤ √3 * b * (Λ * √(H (ψ₀ n)).D) := mul_le_mul_of_nonneg_left (h3 _) h3b.le
        _ = _ := (mul_assoc _ _ _).symm
  have t1' : Tendsto (fun n => (N (ψ₀ (ψ n)) : ℝ) / √(H (ψ₀ (ψ n))).D) atTop (𝓝 lam) := t1.comp hψ.tendsto_atTop
  have t3' : Tendsto (fun n => min (w (τ (ψ₀ (ψ n)))) (√3 * b)) atTop (𝓝 W) := t3.comp hψ.tendsto_atTop
  -- its mass from below
  have low := hL (S.comp hψ) ι ((fun n => θ (ψ₀ n)) ∘ ψ) (fun n => τ (ψ₀ (ψ n))) X (W - ι) B₀ hι hι1 hX (fun n => h9 _) (fun n => h10 _) (fun n => h11 _)
    ((t3'.eventually_const_lt (show W - ι < W by linarith)).mono fun n hn => hn.le.trans (min_le_left _ _)) (by linarith)
  -- and from above
  have up : X.μ.real Set.univ ≤ (W - (C + 2) * (ι + √η)) * lam := by
    refine le_of_forall_pos_le_add fun ε hε => X.mass _ ?_
    filter_upwards [((t3'.sub_const ((C + 2) * (ι + √η))).mul t1').eventually_lt_const (lt_add_of_pos_right _ hε)] with n hn
    have g1 := hR (ψ₀ (ψ n))
    rw [← mul_div_assoc, div_lt_iff₀ g1] at hn
    exact (h12 (ψ₀ (ψ n))).le.trans hn.le
  have h13 : (W - ι - C * (ι + √η)) * lam ≤ (W - (C + 2) * (ι + √η)) * lam := low.trans up
  have h14 := le_of_mul_le_mul_right h13 hlam
  have h15 : 0 < √η := Real.sqrt_pos.2 hη
  linarith

/-- **Proposition 6.3**, for every price `b ≤ 1/2` that has a wave. -/
theorem blockPrice_wave {b : ℝ} (hb : 0 < b) (hb2 : b ≤ 1 / 2) (hw : ExistsWave b) : Rim.BlockPrice b :=
  blockPrice_of hb hb2 (blockExists_of hullLocal column) (Zigzag.priceBounds hb hw) (Zigzag.sawtoothWall hb hw) (Box.pairFloor hb hw) (rimOther hw) rimOwn calibration vectorExists pairSupply

/-- **Proposition 6.3** at the price of the certificate. -/
theorem blockPrice (hw : ExistsWave 0.2044) : Rim.BlockPrice 0.2044 := blockPrice_wave (by norm_num) (by norm_num) hw

end

end E99Hoop.Block
