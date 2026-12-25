module

public import E99Hoop.Exchange.WindowSetup
public import E99Hoop.Exchange.FiniteWall
public import E99Hoop.Exchange.Block
public import E99Hoop.Wall.Main

@[expose] public section

/-!
# The exchange: walls for nearly all tilts at once (5.2 (1), (2) of the text; Lean push HEXCH, helper E)

The first draft of the statement had the error `ε`. It can't hold for `ε < π/4`: `blockBad` reaches up to the line `y = η` with `η = min ε (1/4) / 2`, and this strip of height `η` over the
line of the wall is paid for by every block, whatever the wall. So every rate is at least `w + η`, and the rates of a full round add up to at least `∫ w + 2πη`.
(Argued by hand, not in Lean: lay such blocks side by side, with all deep sites, and compare with the infimum `w`.) Proved here is what holds:

* `tiltRates_eta`: for a free `η ≤ 1`, the rates add up to at most `∫ w + 7η + ε`.
* `TiltRates4`, `tiltRates4`: the error `4 ε`, with `η = min ε (1/4) / 2`. One block length `N`, one depth `B`, one tolerance `ρ` for nearly all tilts.

The walls come from `wallBlock finiteWall` (`Exchange/Block.lean`, `Exchange/FiniteWall.lean`), `w` from `wallBasics_holds` (`Wall/Main.lean`), the good tilts from
`countable_not_goodTilt` (`Wall/Measurable.lean`). No measurability of the set of tilts with a given block length is needed: outer measure is continuous from below, and the
set is replaced by its measurable hull.
-/

open scoped EuclideanGeometry Topology
open Real MeasureTheory Filter

namespace E99Hoop.Exchange

noncomputable section

namespace Rate

/-- All tilts within `ρ` of `τ` have a block of length `N`, depth `B`, with top line `η`, at the rate `c`. -/
def Serve (η c τ : ℝ) (N : ℕ) (B ρ : ℝ) : Prop :=
  ∀ (τ' : ℝ) (o : ℝ²) (P : Set ℝ²), |τ' - τ| ≤ ρ → Tile τ' P →
    ∃ V : Finset ℝ², Sep (V : Set ℝ²) ∧ (∀ p ∈ V, (1 ≤ p 0 ∧ p 0 ≤ N - 1) ∧ -B ≤ p 1 ∧ p 1 ≤ 0) ∧
      volume.real (blockBad τ' o P N B η V) ≤ √3 / 2 * (V.card : ℝ) + N * (c - √3 / 4)

theorem Serve.mono {η c τ B ρ ρ' : ℝ} {N : ℕ} (h : Serve η c τ N B ρ) (hρ : ρ' ≤ ρ) : Serve η c τ N B ρ' :=
  fun τ' o P h1 h2 => h τ' o P (h1.trans hρ) h2

theorem vol_blockBad_ne_top (τ : ℝ) (o : ℝ²) (P : Set ℝ²) {N B η : ℝ} (hN : 0 ≤ N) (V : Finset ℝ²) : volume (blockBad τ o P N B η V) ≠ ⊤ := by
  refine measure_ne_top_of_subset ?_ (Blk.vol_rect_ne_top (-3) (-(B + 3)) (a := N + 6) (η + (B + 3)) (by linarith))
  rintro z ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩
  exact ⟨⟨h1, by linarith⟩, h3, by linarith⟩

/-- A deeper box and a higher top line add two end strips and one strip along the line. -/
theorem blockBad_subset {τ : ℝ} {o : ℝ²} {P : Set ℝ²} (hP : Tile τ P) {N B B₀ η η₀ : ℝ} (hη₀ : 0 ≤ η₀) (hB₀ : 0 ≤ B₀) {V : Finset ℝ²}
    (hV : ∀ p ∈ V, -B₀ ≤ p 1) :
    blockBad τ o P N B η V ⊆ blockBad τ o P N B₀ η₀ V ∪ (Blk.bRect (-3) (-(B + 3)) 5 (B - B₀) ∪ (Blk.bRect (N - 2) (-(B + 3)) 5 (B - B₀) ∪
      Blk.bRect (-3) 0 (N + 6) η)) := by
  rintro z ⟨⟨h1, h2⟩, ⟨h3, h4⟩, x, hx, hzx, h5⟩
  rcases le_or_gt 0 (z 1) with h6 | h6
  · exact Or.inr (Or.inr (Or.inr ⟨⟨h1, by linarith⟩, h6, by linarith⟩))
  rcases le_or_gt (-(B₀ + 3)) (z 1) with h7 | h7
  · exact Or.inl ⟨⟨h1, h2⟩, ⟨h7, by linarith⟩, x, hx, hzx, h5⟩
  have h8 := abs_le.1 ((Rep.abs_coord_one_le (z - x)).trans (hP.small _ hzx))
  have h9 := abs_le.1 ((Rep.abs_coord_zero_le (z - x)).trans (hP.small _ hzx))
  rw [PiLp.sub_apply] at h8 h9
  rcases h5 with ⟨p, hp, hd⟩ | h5 | h5 | h5
  · exfalso
    have h10 := abs_le.1 (Rep.abs_coord_one_le (x - p))
    rw [PiLp.sub_apply, ← dist_eq_norm] at h10
    linarith [h10.1, hV p hp, h8.1]
  · linarith [h8.1]
  · exact Or.inr (Or.inl ⟨⟨h1, by linarith [h9.2]⟩, h3, by linarith⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨⟨by linarith [h9.1], by linarith⟩, h3, by linarith⟩))

/-- **One good tilt**: from some size on, every block length `N` and depth `B` serve, if `N` is large against `B`. -/
theorem one {τ ε η : ℝ} (hτ : GoodTilt τ) (hε : 0 < ε) (hη : 0 ≤ η) :
    ∃ m₀ : ℕ, ∀ (N : ℕ) (B : ℝ), (m₀ : ℝ) ≤ N → (m₀ : ℝ) ≤ B → 6 * η + 10 * B ≤ ε * N → ∃ ρ > 0, Serve η (w τ + η + 2 * ε) τ N B ρ := by
  obtain ⟨N₀, B₀, hB₀, h⟩ := wallBlock finiteWall τ hτ ε hε
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (max N₀ B₀)
  refine ⟨m₀, fun N B hN hB hNB => ?_⟩
  have hB1 : B₀ ≤ B := ((le_max_right _ _).trans hm₀).trans hB
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  obtain ⟨ρ, hρ, h1⟩ := h N (((le_max_left _ _).trans hm₀).trans hN)
  refine ⟨ρ, hρ, fun τ' o P h2 hP => ?_⟩
  obtain ⟨V, hs, hV, hA⟩ := h1 τ' o P h2 hP
  refine ⟨V, hs, fun p hp => ⟨(hV p hp).1, by linarith [(hV p hp).2.1], (hV p hp).2.2⟩, ?_⟩
  have h5 : (0 : ℝ) ≤ 5 := by norm_num
  have hsub := blockBad_subset (o := o) hP (N := N) (B := B) (η := η) (half_pos hε).le hB₀ fun p hp => (hV p hp).2.1
  have hfin : volume (blockBad τ' o P N B₀ (ε / 2) V ∪ (Blk.bRect (-3) (-(B + 3)) 5 (B - B₀) ∪ (Blk.bRect ((N : ℝ) - 2) (-(B + 3)) 5 (B - B₀) ∪
      Blk.bRect (-3) 0 ((N : ℝ) + 6) η))) ≠ ⊤ :=
    measure_union_ne_top (vol_blockBad_ne_top _ _ _ hN0 _) (measure_union_ne_top (Blk.vol_rect_ne_top _ _ _ h5)
      (measure_union_ne_top (Blk.vol_rect_ne_top _ _ _ h5) (Blk.vol_rect_ne_top _ _ _ (by linarith))))
  have h6 := measureReal_mono hsub hfin
  have h7 := measureReal_union_le (μ := volume) (blockBad τ' o P N B₀ (ε / 2) V) (Blk.bRect (-3) (-(B + 3)) 5 (B - B₀) ∪
    (Blk.bRect ((N : ℝ) - 2) (-(B + 3)) 5 (B - B₀) ∪ Blk.bRect (-3) 0 ((N : ℝ) + 6) η))
  have h8 := measureReal_union_le (μ := volume) (Blk.bRect (-3) (-(B + 3)) 5 (B - B₀))
    (Blk.bRect ((N : ℝ) - 2) (-(B + 3)) 5 (B - B₀) ∪ Blk.bRect (-3) 0 ((N : ℝ) + 6) η)
  have h9 := measureReal_union_le (μ := volume) (Blk.bRect ((N : ℝ) - 2) (-(B + 3)) 5 (B - B₀)) (Blk.bRect (-3) 0 ((N : ℝ) + 6) η)
  rw [Blk.vol_rect _ _ h5 (by linarith)] at h8 h9
  rw [Blk.vol_rect _ _ (by linarith) hη] at h9
  nlinarith

/-- Outer measure is continuous from below: one member of a growing sequence of sets has nearly all of the union. -/
theorem exists_stage (ν : Measure ℝ) [IsFiniteMeasure ν] {s : ℕ → Set ℝ} (hs : Monotone s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n, ν (⋃ i, s i) ≤ ν (s n) + ENNReal.ofReal δ := by
  rcases eq_or_ne (ν (⋃ i, s i)) 0 with h0 | h0
  · exact ⟨0, by rw [h0]; exact zero_le⟩
  have h1 : ν (⋃ i, s i) - ENNReal.ofReal δ < ν (⋃ i, s i) := ENNReal.sub_lt_self (measure_ne_top _ _) h0 (ENNReal.ofReal_pos.2 hδ).ne'
  obtain ⟨n, hn⟩ := ((tendsto_measure_iUnion_atTop hs).eventually (lt_mem_nhds h1)).exists
  exact ⟨n, tsub_le_iff_right.1 hn.le⟩

/-- **The rate of one cell.** `E` is any set, `F` its measurable hull. If `E` meets the cell `C`, take a point of `E ∩ C` where `f` is nearly least; else the rate 9. Almost
everywhere on `C` the rate is at most `f` plus the error, plus 9 off `F`. -/
theorem cell_rate (ν : Measure ℝ) [IsFiniteMeasure ν] {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (E : Set ℝ) {C : Set ℝ} (hC : MeasurableSet C)
    {ε e : ℝ} (hε : 0 < ε) (he0 : 0 ≤ e) (he : e ≤ 8) :
    ∃ c : ℝ, (0 ≤ c ∧ c ≤ 9) ∧ (¬ (E ∩ C).Nonempty → c = 9) ∧ ((E ∩ C).Nonempty → ∃ y ∈ E ∩ C, c = f y + e) ∧
      ∀ᵐ x ∂ν, x ∈ C → c ≤ f x + 9 * (toMeasurable ν E)ᶜ.indicator (fun _ => (1 : ℝ)) x + (e + ε) := by
  by_cases hne : (E ∩ C).Nonempty
  · have hbd : BddBelow (f '' (E ∩ C)) := ⟨0, by rintro _ ⟨x, -, rfl⟩; exact (hf0 x).1⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hne.image f) (lt_add_of_pos_right (sInf (f '' (E ∩ C))) hε)
    refine ⟨f y + e, ⟨by linarith [(hf0 y).1], by linarith [(hf0 y).2]⟩, fun h => absurd hne h, fun _ => ⟨y, hy, rfl⟩, ?_⟩
    have hG : MeasurableSet (C ∩ {x | f x < sInf (f '' (E ∩ C))}) := hC.inter (measurableSet_lt hf measurable_const)
    have h1 : ν (toMeasurable ν E ∩ (C ∩ {x | f x < sInf (f '' (E ∩ C))})) = 0 := by
      rw [Measure.measure_toMeasurable_inter_of_sFinite hG]
      have h2 : E ∩ (C ∩ {x | f x < sInf (f '' (E ∩ C))}) = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 ?_
        rintro x ⟨h3, h4, h5⟩
        exact absurd (csInf_le hbd ⟨x, ⟨h3, h4⟩, rfl⟩) (not_le.2 h5)
      rw [h2, measure_empty]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with x hx hxC
    by_cases hxF : x ∈ toMeasurable ν E
    · have h2 : sInf (f '' (E ∩ C)) ≤ f x := not_lt.1 fun h => hx ⟨hxF, hxC, h⟩
      rw [Set.indicator_of_notMem (by simpa using hxF)]
      linarith
    · rw [Set.indicator_of_mem (by simpa using hxF)]
      linarith [(hf0 x).1, (hf0 y).2]
  · refine ⟨9, ⟨by norm_num, le_rfl⟩, fun _ => rfl, fun h => absurd h hne, ?_⟩
    have h1 : ν (toMeasurable ν E ∩ C) = 0 := by
      rw [Measure.measure_toMeasurable_inter_of_sFinite hC, Set.not_nonempty_iff_eq_empty.1 hne, measure_empty]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with x hx hxC
    have hxF : x ∉ toMeasurable ν E := fun h => hx ⟨h, hxC⟩
    rw [Set.indicator_of_mem (by simpa using hxF)]
    linarith [(hf0 x).1]

/-- The cell `q` of the round that starts at `a`, cut into cells of length `δ`. -/
def cel (a δ : ℝ) (q : ℕ) : Set ℝ := Set.Ioc (a + q * δ) (a + (q + 1) * δ)

theorem vol_cel (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (q : ℕ) : volume.real (cel a δ q) = δ := by
  rw [cel, Real.volume_real_Ioc_of_le (by nlinarith)]
  ring

theorem disjoint_cel (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {p q : ℕ} (h : p ≠ q) : Disjoint (cel a δ p) (cel a δ q) := by
  wlog hpq : p < q generalizing p q
  · exact (this h.symm (lt_of_le_of_ne (not_lt.1 hpq) h.symm)).symm
  rw [Set.disjoint_left]
  rintro x ⟨-, h1⟩ ⟨h2, -⟩
  have h3 : ((p : ℝ) + 1) * δ ≤ q * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hpq) hδ
  linarith

theorem cel_sub {a δ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2 * π) (hδ : 0 ≤ δ) {Q q : ℕ} (hq : q < Q) (hQ : Q * δ = 2 * π) : cel a δ q ⊆ Set.Icc 0 (4 * π) := by
  rintro x ⟨h1, h2⟩
  have h3 : ((q : ℝ) + 1) * δ ≤ Q * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hq) hδ
  have h4 : 0 ≤ (q : ℝ) * δ := by positivity
  exact ⟨by linarith, by linarith⟩

/-- **The rates add up**: rates that are almost everywhere at most `f + 9·1_G + e`. -/
theorem sum_cells {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {G : Set ℝ} (hG : MeasurableSet G) {a δ e r : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2 * π)
    (hδ : 0 ≤ δ) (he : 0 ≤ e) {Q : ℕ} (hQ : Q * δ = 2 * π) (hGr : (volume.restrict (Set.Icc 0 (4 * π))).real G ≤ r) {c : ℕ → ℝ}
    (hc : ∀ q, ∀ᵐ x ∂volume.restrict (Set.Icc 0 (4 * π)), x ∈ cel a δ q → c q ≤ f x + 9 * G.indicator (fun _ => (1 : ℝ)) x + e)
    {S : Finset ℕ} (hS : S ⊆ Finset.range Q) :
    ∑ q ∈ S, δ * c q ≤ ∑ q ∈ S, (∫ x in cel a δ q, f x) + (9 * r + 2 * π * e) := by
  have hsub : ∀ q ∈ S, cel a δ q ⊆ Set.Icc 0 (4 * π) := fun q hq => cel_sub ha ha' hδ (Finset.mem_range.1 (hS hq)) hQ
  have hmeas : ∀ q, MeasurableSet (cel a δ q) := fun q => measurableSet_Ioc
  have h1 : ∀ q ∈ S, δ * c q ≤ (∫ x in cel a δ q, f x) + 9 * volume.real (G ∩ cel a δ q) + δ * e := by
    intro q hq
    have : IsFiniteMeasure (volume.restrict (cel a δ q)) := by
      rw [cel]
      infer_instance
    have i1 : Integrable f (volume.restrict (cel a δ q)) :=
      Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hf0 x).1]
        exact (hf0 x).2)
    have i2 : Integrable (G.indicator fun _ => (1 : ℝ)) (volume.restrict (cel a δ q)) := (integrable_const 1).indicator hG
    have i3 : Integrable (fun x => f x + 9 * G.indicator (fun _ => (1 : ℝ)) x) (volume.restrict (cel a δ q)) := i1.add (i2.const_mul 9)
    have h2 : ∀ᵐ x ∂volume.restrict (cel a δ q), c q ≤ f x + 9 * G.indicator (fun _ => (1 : ℝ)) x + e := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub q hq) (hc q), ae_restrict_mem (hmeas q)] with x h3 h4 using h3 h4
    have h3 := integral_mono_ae (integrable_const (c q)) (i3.add (integrable_const e)) h2
    simp only [Pi.add_apply] at h3
    rw [integral_add i3 (integrable_const e), integral_add i1 (i2.const_mul 9), integral_const_mul, integral_indicator hG, integral_const, integral_const,
      integral_const, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, measureReal_restrict_apply MeasurableSet.univ, measureReal_restrict_apply MeasurableSet.univ,
      Set.univ_inter, Set.univ_inter, measureReal_restrict_apply hG, vol_cel a hδ] at h3
    exact h3
  have h2 : ∑ q ∈ S, volume.real (G ∩ cel a δ q) ≤ r := by
    have hI : volume (G ∩ Set.Icc 0 (4 * π)) ≠ ⊤ := measure_ne_top_of_subset Set.inter_subset_right measure_Icc_lt_top.ne
    rw [← measureReal_biUnion_finset (fun p _ q _ hpq => (disjoint_cel a hδ hpq).mono Set.inter_subset_right Set.inter_subset_right)
      (fun q _ => hG.inter (hmeas q)) (fun q hq => measure_ne_top_of_subset (Set.inter_subset_inter_right _ (hsub q hq)) hI)]
    refine le_trans (measureReal_mono (Set.iUnion₂_subset fun q hq => Set.inter_subset_inter_right _ (hsub q hq)) hI) ?_
    rwa [measureReal_restrict_apply hG] at hGr
  have h3 : ∑ _q ∈ S, δ * e ≤ 2 * π * e := by
    have h4 : (S.card : ℝ) ≤ Q := by
      have := Finset.card_le_card hS
      rw [Finset.card_range] at this
      exact_mod_cast this
    rw [Finset.sum_const, nsmul_eq_mul, ← hQ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hδ) he
  have h4 := Finset.sum_le_sum h1
  have h5 : ∑ q ∈ S, 9 * volume.real (G ∩ cel a δ q) ≤ 9 * r := by
    rw [← Finset.mul_sum]
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h4
  linarith

/-- The tilts that a set of cells sees, as a function of the direction `x` of the first side. -/
def tl (θ x : ℝ) : ℝ := θ - (x + π)

theorem w_le_one (τ : ℝ) : w τ ≤ 1 := by
  have h1 : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  linarith [(wallBasics_holds.2 τ).2]

/-- **One block length, one depth and one tolerance for nearly all tilts.** -/
theorem exists_uniform (θ : ℝ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 ≤ η) (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν ≪ volume) :
    ∃ (N : ℕ) (B ρ : ℝ), 4 ≤ N ∧ 0 ≤ B ∧ 0 < ρ ∧ ν Set.univ ≤ ν {x | Serve η (w (tl θ x) + (η + 2 * ε)) (tl θ x) N B ρ} + ENNReal.ofReal (2 * ε) := by
  set E₁ : ℕ → Set ℝ := fun m => {x | ∀ (N : ℕ) (B : ℝ), (m : ℝ) ≤ N → (m : ℝ) ≤ B → 6 * η + 10 * B ≤ ε * N →
    ∃ ρ > 0, Serve η (w (tl θ x) + (η + 2 * ε)) (tl θ x) N B ρ} with hE₁
  have hm₁ : Monotone E₁ := fun m m' hmm x hx N B h1 h2 h3 => by
    have h4 : (m : ℝ) ≤ m' := by exact_mod_cast hmm
    exact hx N B (h4.trans h1) (h4.trans h2) h3
  have hall : ν Set.univ ≤ ν (⋃ m, E₁ m) := by
    have h0 : ν (tl θ ⁻¹' {τ | ¬ GoodTilt τ}) = 0 := by
      refine hν (Set.Countable.measure_zero (countable_not_goodTilt.preimage fun x y hxy => ?_) _)
      simp only [tl] at hxy
      linarith
    have h1 : (Set.univ : Set ℝ) ⊆ (⋃ m, E₁ m) ∪ tl θ ⁻¹' {τ | ¬ GoodTilt τ} := by
      intro x _
      by_cases hx : GoodTilt (tl θ x)
      · obtain ⟨m₀, h⟩ := one hx hε hη
        refine Or.inl (Set.mem_iUnion.2 ⟨m₀, fun N B h1 h2 h3 => ?_⟩)
        have h4 := h N B h1 h2 h3
        rwa [add_assoc] at h4
      · exact Or.inr hx
    calc ν Set.univ ≤ ν ((⋃ m, E₁ m) ∪ tl θ ⁻¹' {τ | ¬ GoodTilt τ}) := measure_mono h1
      _ ≤ ν (⋃ m, E₁ m) + ν (tl θ ⁻¹' {τ | ¬ GoodTilt τ}) := measure_union_le _ _
      _ = ν (⋃ m, E₁ m) := by rw [h0, add_zero]
  obtain ⟨m, hm⟩ := exists_stage ν hm₁ hε
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge ((6 * η + 10 * m) / ε)
  set N : ℕ := max (max m 4) N₁ with hN
  have hNm : (m : ℝ) ≤ N := by exact_mod_cast (le_max_left m 4).trans (le_max_left _ N₁)
  have hN4 : 4 ≤ N := (le_max_right m 4).trans (le_max_left _ N₁)
  have hNN : (N₁ : ℝ) ≤ N := by exact_mod_cast le_max_right _ N₁
  have hNB : 6 * η + 10 * (m : ℝ) ≤ ε * N := by
    rw [div_le_iff₀ hε] at hN₁
    nlinarith
  set E₂ : ℕ → Set ℝ := fun j => {x | Serve η (w (tl θ x) + (η + 2 * ε)) (tl θ x) N m (1 / ((j : ℝ) + 1))} with hE₂
  have hm₂ : Monotone E₂ := fun j j' hjj x hx => by
    refine Serve.mono hx (one_div_le_one_div_of_le (by positivity) ?_)
    have h4 : (j : ℝ) ≤ j' := by exact_mod_cast hjj
    linarith
  have hsub : E₁ m ⊆ ⋃ j, E₂ j := by
    intro x hx
    obtain ⟨ρ, hρ, h⟩ := hx N m hNm le_rfl hNB
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hρ
    exact Set.mem_iUnion.2 ⟨j, h.mono hj.le⟩
  obtain ⟨j, hj⟩ := exists_stage ν hm₂ hε
  refine ⟨N, m, 1 / ((j : ℝ) + 1), hN4, Nat.cast_nonneg m, by positivity, ?_⟩
  calc ν Set.univ ≤ ν (E₁ m) + ENNReal.ofReal ε := hall.trans hm
    _ ≤ (ν (E₂ j) + ENNReal.ofReal ε) + ENNReal.ofReal ε := by gcongr; exact (measure_mono hsub).trans hj
    _ = ν (E₂ j) + ENNReal.ofReal (2 * ε) := by rw [add_assoc, ← ENNReal.ofReal_add hε.le hε.le, two_mul]

end Rate

open Rate in
/-- **Walls for nearly all tilts at once, with a free top line `η`** (5.2 (1), (2)): the rates add up to at most the integral of `w`, plus `7η` for the strip of height `η`
over the line of the wall, plus `ε`. -/
theorem tiltRates_eta (θ ε η : ℝ) (hε : 0 < ε) (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    ∃ (N : ℕ) (B ρ : ℝ), 4 ≤ N ∧ 0 ≤ B ∧ 0 < ρ ∧ ∀ a : ℝ, 0 ≤ a → a ≤ 2 * π → ∀ Q : ℕ, 0 < Q → 2 * π / Q ≤ ρ →
      ∃ (c : ℕ → ℝ) (g : ℕ → Prop), (∀ q, 0 ≤ c q ∧ c q ≤ 9) ∧ (∀ q < Q, ¬ g q → c q = 9) ∧
        (∀ q < Q, g q → ∀ x : ℝ, a + q * (2 * π / Q) ≤ x → x ≤ a + (q + 1) * (2 * π / Q) → ∀ θ' : ℝ, |θ' - θ| ≤ ρ → ∀ (o : ℝ²) (P : Set ℝ²), Tile (θ' - (x + π)) P →
          ∃ V : Finset ℝ², Sep (V : Set ℝ²) ∧ (∀ p ∈ V, (1 ≤ p 0 ∧ p 0 ≤ N - 1) ∧ -B ≤ p 1 ∧ p 1 ≤ 0) ∧
            volume.real (blockBad (θ' - (x + π)) o P N B η V) ≤ √3 / 2 * (V.card : ℝ) + N * (c q - √3 / 4)) ∧
        ∀ S ⊆ Finset.range Q, ∑ q ∈ S, 2 * π / Q * c q ≤
          ∑ q ∈ S, (∫ x in Set.Ioc (a + q * (2 * π / Q)) (a + (q + 1) * (2 * π / Q)), w (θ - (x + π))) + (7 * η + ε) := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_d2
  set ε₁ := min ε 1 / 40 with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₁1 : ε₁ ≤ ε / 40 := by
    have := min_le_left ε 1
    linarith
  have hε₁2 : ε₁ ≤ 1 / 40 := by
    have := min_le_right ε 1
    linarith
  set ν := volume.restrict (Set.Icc (0 : ℝ) (4 * π)) with hν
  have : IsFiniteMeasure ν := by
    rw [hν]
    infer_instance
  obtain ⟨N, B, ρ, hN, hB, hρ, hE⟩ := exists_uniform θ hε₁0 hη ν Measure.restrict_le_self.absolutelyContinuous
  set E := {x | Serve η (w (tl θ x) + (η + 2 * ε₁)) (tl θ x) N B ρ} with hEdef
  have hF : MeasurableSet (toMeasurable ν E)ᶜ := (measurableSet_toMeasurable ν E).compl
  have hFr : ν.real (toMeasurable ν E)ᶜ ≤ 2 * ε₁ := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [measure_compl (measurableSet_toMeasurable ν E) (measure_ne_top _ _), measure_toMeasurable, tsub_le_iff_left]
    exact hE
  have hw : Measurable fun x => w (tl θ x) := by
    refine wallBasics_holds.1.comp ?_
    unfold tl
    fun_prop
  have hw0 : ∀ x, 0 ≤ w (tl θ x) ∧ w (tl θ x) ≤ 1 := fun x => ⟨(wallBasics_holds.2 _).1, w_le_one _⟩
  refine ⟨N, B, ρ / 2, hN, hB, by positivity, fun a ha ha' Q hQ hQρ => ?_⟩
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hδ : 0 ≤ 2 * π / Q := by positivity
  have hcell := fun q : ℕ => cell_rate ν hw hw0 E (C := cel a (2 * π / Q) q) measurableSet_Ioc hε₁0 (by positivity : 0 ≤ η + 2 * ε₁) (by linarith)
  choose c hc9 hcn hcg hcae using hcell
  refine ⟨c, fun q => (E ∩ cel a (2 * π / Q) q).Nonempty, hc9, fun q _ h => hcn q h, fun q _ hg x hx1 hx2 θ' hθ' o P hP => ?_, fun S hS => ?_⟩
  · obtain ⟨y, ⟨hyE, hy1, hy2⟩, hcy⟩ := hcg q hg
    rw [hcy]
    refine hyE _ o P ?_ hP
    rw [add_mul, one_mul] at hx2 hy2
    have h1 : θ' - (x + π) - tl θ y = (θ' - θ) + (y - x) := by
      unfold tl
      ring
    rw [h1]
    have h2 : |y - x| ≤ ρ / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith [abs_add_le (θ' - θ) (y - x)]
  · have h1 := sum_cells hw hw0 hF ha ha' hδ (by positivity : 0 ≤ η + 2 * ε₁ + ε₁) (mul_div_cancel₀ _ hQ0.ne') hFr hcae hS
    refine h1.trans (add_le_add le_rfl ?_)
    have h2 : 2 * π * (η + 2 * ε₁ + ε₁) ≤ 7 * (η + 2 * ε₁ + ε₁) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

/-- **Walls for nearly all tilts at once.** A lattice of direction near `θ`; the first side of a block has the direction `x`. The round `[a, a + 2π)` is cut into `Q`
cells; `g q` says that the cell `q` has walls, `c q` is its rate (9 without walls). The error is `4 ε` (the strip of height `min ε (1/4) / 2` over the line of
the wall costs up to `π ε` on a full round). -/
def TiltRates4 : Prop :=
  ∀ (θ ε : ℝ), 0 < ε → ∃ (N : ℕ) (B ρ : ℝ), 4 ≤ N ∧ 0 ≤ B ∧ 0 < ρ ∧ ∀ a : ℝ, 0 ≤ a → a ≤ 2 * π → ∀ Q : ℕ, 0 < Q → 2 * π / Q ≤ ρ →
    ∃ (c : ℕ → ℝ) (g : ℕ → Prop), (∀ q, 0 ≤ c q ∧ c q ≤ 9) ∧ (∀ q < Q, ¬ g q → c q = 9) ∧
      (∀ q < Q, g q → ∀ x : ℝ, a + q * (2 * π / Q) ≤ x → x ≤ a + (q + 1) * (2 * π / Q) → ∀ θ' : ℝ, |θ' - θ| ≤ ρ → ∀ (o : ℝ²) (P : Set ℝ²), Tile (θ' - (x + π)) P →
        ∃ V : Finset ℝ², Sep (V : Set ℝ²) ∧ (∀ p ∈ V, (1 ≤ p 0 ∧ p 0 ≤ N - 1) ∧ -B ≤ p 1 ∧ p 1 ≤ 0) ∧
          volume.real (blockBad (θ' - (x + π)) o P N B (min ε (1 / 4) / 2) V) ≤ √3 / 2 * (V.card : ℝ) + N * (c q - √3 / 4)) ∧
      ∀ S ⊆ Finset.range Q, ∑ q ∈ S, 2 * π / Q * c q ≤
        ∑ q ∈ S, (∫ x in Set.Ioc (a + q * (2 * π / Q)) (a + (q + 1) * (2 * π / Q)), w (θ - (x + π))) + 4 * ε

theorem tiltRates4 : TiltRates4 := by
  intro θ ε hε
  have h1 := min_le_left ε (1 / 4)
  have h2 := min_le_right ε (1 / 4)
  have h3 : 0 < min ε (1 / 4) := by positivity
  obtain ⟨N, B, ρ, hN, hB, hρ, h⟩ := tiltRates_eta θ (ε / 2) (min ε (1 / 4) / 2) (by positivity) (by positivity) (by linarith)
  refine ⟨N, B, ρ, hN, hB, hρ, fun a ha ha' Q hQ hQρ => ?_⟩
  obtain ⟨c, g, hc, hn, hg, hS⟩ := h a ha ha' Q hQ hQρ
  exact ⟨c, g, hc, hn, hg, fun S hs => (hS S hs).trans (add_le_add le_rfl (by linarith))⟩

end

end E99Hoop.Exchange
