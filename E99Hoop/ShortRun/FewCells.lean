module

public import E99Hoop.ShortRun.Statement
public import E99Hoop.Wall.Main

@[expose] public section

/-!
# Few exceptional sides: what is left when the hoop is taken away (Lean push HRIM, helper D)

* `ae_noCoincidence`: almost every tilt is no coincidence angle. (A dual vector `q ≠ 0` of both lattices has whole products with `e τ`; there are countably many `q`, and each value is
  taken at countably many `τ`.)
* `ae_density`: almost every tilt `τ₀` is a density point of `{w ≥ q}` for every rational `q ≤ w τ₀` (Lebesgue; `w` is measurable by `wallBasics_holds` of push HWALL).
* `card_mul_le`: let `f` be a sequence of tilts of which at most `c` lie in any interval shorter than `h`. The places `j` for which the whole interval of radius `h` round `f j` lies in a
  set `G` number at most `c/h` times the length of `G` (cut the line into cells of length `h`).

Rows proposed (the registry holds the reviewed verdict): none.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop

namespace ShortRun

namespace Fr

noncomputable section

/- ### Coincidence angles -/

/-- A product with a vector of the circle takes each value at countably many angles. -/
theorem countable_inner_eq {q : ℝ²} (hq : q ≠ 0) (c : ℝ) : {τ : ℝ | (inner ℝ q (e τ) : ℝ) = c}.Countable := by
  rcases Set.eq_empty_or_nonempty {τ : ℝ | (inner ℝ q (e τ) : ℝ) = c} with h | ⟨τ₁, h1⟩
  · rw [h]
    exact Set.countable_empty
  have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq
  obtain ⟨β, -, hβ⟩ := exists_e_eq (v := ‖q‖⁻¹ • q) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
  have hq2 : q = ‖q‖ • e β := by rw [← hβ, smul_smul, mul_inv_cancel₀ hn, one_smul]
  have key : ∀ τ : ℝ, (inner ℝ q (e τ) : ℝ) = ‖q‖ * Real.cos (β - τ) := fun τ => by
    conv_lhs => rw [hq2]
    rw [real_inner_smul_left, inner_e_e]
  refine ((Set.countable_range fun k : ℤ => τ₁ + 2 * k * π).union (Set.countable_range fun k : ℤ => 2 * β - τ₁ - 2 * k * π)).mono ?_
  intro τ hτ
  have h1 : (inner ℝ q (e τ₁) : ℝ) = c := h1
  have hτ : (inner ℝ q (e τ) : ℝ) = c := hτ
  rw [← h1, key, key] at hτ
  obtain ⟨k, hk | hk⟩ := (Real.cos_eq_cos_iff).1 (mul_left_cancel₀ hn hτ)
  · exact Or.inl ⟨k, by linarith⟩
  · exact Or.inr ⟨k, by linarith⟩

theorem countable_dualLat_zero : (dualLat 0 : Set ℝ²).Countable := by
  refine Set.countable_of_injective_of_countable_image (f := fun q : ℝ² => ((inner ℝ q (e 0) : ℝ), (inner ℝ q (e (0 + π / 3)) : ℝ))) ?_
    (((Set.countable_range fun m : ℤ => (m : ℝ)).prod (Set.countable_range fun m : ℤ => (m : ℝ))).mono ?_)
  · intro q _ q' _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [inner_eq, e_zero_coord, e_one_coord, Real.cos_zero, Real.sin_zero, zero_add, Real.cos_pi_div_three, Real.sin_pi_div_three, mul_one, mul_zero,
      add_zero] at h1 h2
    have h3 : √3 ≠ 0 := by positivity
    refine ext2 h1 ?_
    rw [h1] at h2
    have h4 : √3 * q 1 = √3 * q' 1 := by linarith
    exact mul_left_cancel₀ h3 h4
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_dualLat_iff.1 hq
    exact ⟨⟨m, hm.symm⟩, ⟨n, hn.symm⟩⟩

/-- **Almost every tilt is no coincidence angle.** -/
theorem ae_noCoincidence : ∀ᵐ τ : ℝ, NoCoincidence τ := by
  have h1 : (⋃ q ∈ ((dualLat 0 : Set ℝ²) \ {0}), ⋃ m : ℤ, {τ : ℝ | (inner ℝ q (e τ) : ℝ) = m}).Countable :=
    (countable_dualLat_zero.mono Set.sdiff_subset).biUnion fun q hq => Set.countable_iUnion fun m => countable_inner_eq (fun h => hq.2 h) _
  filter_upwards [h1.ae_notMem volume] with τ hτ q hq hq'
  by_contra h0
  obtain ⟨⟨m, hm⟩, -⟩ := mem_dualLat_iff.1 hq'
  exact hτ (Set.mem_iUnion₂.2 ⟨q, ⟨hq, h0⟩, Set.mem_iUnion.2 ⟨m, hm⟩⟩)

/- ### Density points -/

/-- **Almost every tilt is a density point of the tilts with nearly as large a value of `w`.** -/
theorem ae_density : ∀ᵐ τ₀ : ℝ, ∀ q : ℚ, (q : ℝ) ≤ w τ₀ → ∀ κ > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
    volume.real (Metric.closedBall τ₀ r ∩ {τ | w τ < q}) ≤ κ * r := by
  rw [ae_all_iff]
  intro q
  have hm : MeasurableSet {τ : ℝ | w τ < q} := measurableSet_lt wallBasics_holds.1 measurable_const
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet (volume : Measure ℝ) hm] with τ₀ h hq κ hκ
  have hn : τ₀ ∉ {τ : ℝ | w τ < q} := fun h1 => absurd (show w τ₀ < q from h1) (not_lt.2 hq)
  rw [Set.indicator_of_notMem hn] at h
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at h2
  filter_upwards [h2.eventually_lt_const (show 0 < κ / 2 by positivity), self_mem_nhdsWithin] with r h3 hr
  have hr : 0 < r := hr
  rw [Function.comp_apply, ENNReal.toReal_div, ← measureReal_def, ← measureReal_def, Real.volume_real_closedBall hr.le, div_lt_iff₀ (by positivity),
    Set.inter_comm] at h3
  linarith

/- ### Cells -/

/-- The cells of length `h` of two different numbers are disjoint. -/
theorem cell_disjoint {h : ℝ} (hh : 0 < h) (S : Set ℤ) : S.PairwiseDisjoint fun m : ℤ => Set.Ico (m * h) ((m + 1) * h) := by
  intro m _ m' _ hne
  refine Set.disjoint_left.2 fun x hx hx' => hne ?_
  have h1 : ∀ k : ℤ, x ∈ Set.Ico (k * h) ((k + 1) * h) → ⌊x / h⌋ = k := fun k hk => by
    rw [Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh]
    exact ⟨hk.1, hk.2⟩
  rw [← h1 m hx, h1 m' hx']

/-- **Counting by cells.** -/
theorem card_mul_le {f : ℤ → ℝ} {V : Finset ℤ} {h c : ℝ} (hh : 0 < h) (hc0 : 0 ≤ c)
    (hc : ∀ i ∈ V, ∀ j ∈ V, i ≤ j → f j - f i ≤ h → (j : ℝ) - i + 1 ≤ c) {G : Set ℝ} (hG : volume G ≠ ⊤)
    (hV : ∀ j ∈ V, Metric.closedBall (f j) h ⊆ G) : (V.card : ℝ) * h ≤ c * volume.real G := by
  classical
  have hcell : ∀ j, f j ∈ Set.Ico ((⌊f j / h⌋ : ℝ) * h) (((⌊f j / h⌋ : ℝ) + 1) * h) := fun j =>
    ⟨(le_div_iff₀ hh).1 (Int.floor_le _), (div_lt_iff₀ hh).1 (Int.lt_floor_add_one _)⟩
  obtain ⟨S, hS⟩ : ∃ S, S = V.image fun j => ⌊f j / h⌋ := ⟨_, rfl⟩
  -- the places in one cell
  have h1 : (V.card : ℝ) ≤ c * S.card := by
    rw [Finset.card_eq_sum_card_image (fun j => ⌊f j / h⌋) V, ← hS]
    push_cast
    have h2 : ∀ m ∈ S, ((V.filter fun j => ⌊f j / h⌋ = m).card : ℝ) ≤ c := by
      intro m hm
      obtain ⟨W, hW⟩ : ∃ W, W = V.filter fun j => ⌊f j / h⌋ = m := ⟨_, rfl⟩
      rw [← hW]
      rcases W.eq_empty_or_nonempty with h0 | hne
      · rw [h0]
        simpa using hc0
      have hWm : ∀ x ∈ W, x ∈ V ∧ ⌊f x / h⌋ = m := fun x hx => by
        rw [hW] at hx
        exact Finset.mem_filter.1 hx
      obtain ⟨i1, i2⟩ := hWm _ (W.min'_mem hne)
      obtain ⟨j1, j2⟩ := hWm _ (W.max'_mem hne)
      have hij := W.min'_le_max' hne
      set i := W.min' hne
      set j := W.max' hne
      have h3 : W ⊆ Finset.Icc i j := fun x hx => Finset.mem_Icc.2 ⟨W.min'_le x hx, W.le_max' x hx⟩
      have h4 := Finset.card_le_card h3
      rw [Int.card_Icc] at h4
      have h5 : ((W.card : ℤ) : ℝ) ≤ ((j + 1 - i : ℤ) : ℝ) := Int.cast_le.2 (by omega)
      push_cast at h5
      have c1 := hcell i
      have c2 := hcell j
      rw [i2] at c1
      rw [j2] at c2
      have h6 := hc i i1 j j1 hij (by linarith [c1.1, c2.2])
      linarith
    refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- the cells lie in `G`
  have h2 : (S.card : ℝ) * h ≤ volume.real G := by
    have h3 : (⋃ m ∈ S, Set.Ico ((m : ℝ) * h) (((m : ℝ) + 1) * h)) ⊆ G := by
      refine Set.iUnion₂_subset fun m hm x hx => ?_
      rw [hS] at hm
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hm
      refine hV j hj ?_
      have h4 := hcell j
      rw [Metric.mem_closedBall, Real.dist_eq]
      exact abs_le.2 ⟨by linarith [h4.2, hx.1], by linarith [h4.1, hx.2]⟩
    have h4 := measureReal_mono (μ := volume) h3 hG
    rw [measureReal_biUnion_finset (cell_disjoint hh _) (fun _ _ => measurableSet_Ico) fun _ _ => measure_Ico_lt_top.ne] at h4
    refine le_trans (le_of_eq ?_) h4
    have h5 : ∀ m ∈ S, volume.real (Set.Ico ((m : ℝ) * h) (((m : ℝ) + 1) * h)) = h := fun m _ => by
      rw [Real.volume_real_Ico_of_le (by linarith)]
      ring
    rw [Finset.sum_congr rfl h5, Finset.sum_const, nsmul_eq_mul]
  calc (V.card : ℝ) * h ≤ c * S.card * h := mul_le_mul_of_nonneg_right h1 hh.le
    _ = c * (S.card * h) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hc0

end

end Fr

end ShortRun

end E99Hoop
