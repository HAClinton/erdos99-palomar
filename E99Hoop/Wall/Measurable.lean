module

public import E99Hoop.Wall.RepeatTools

@[expose] public section

/-!
# From `RepeatWall`: `w` is measurable, and the finite form of walls says the same as `w`

* `eventually_w_lt`: `w` is upper semicontinuous at every good tilt (Lemma 4.4).
* `countable_not_goodTilt`: the other tilts are countably many.
* `measurable_w`: `w` is measurable.
* `wallFinite_of`: `WallFinite`, every finite wall at a good tilt `τ` costs at least `w τ - δ` per unit of length, up to a constant times its depth.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

noncomputable section

/-- A wall, seen from the start `s` of a stretch. -/
theorem Rep.shift_facts {τ : ℝ} {o : ℝ²} {X : Set ℝ²} {T : ℝ} (h : IsWallBelow (unitLattice τ o) X T) (s : ℝ) :
    IsWallBelow (unitLattice τ (o - s • e 0)) {p | p + s • e 0 ∈ X} T := by
  have c1 : ∀ p : ℝ², (p + s • e 0) 1 = p 1 := fun p => by simp
  refine ⟨fun p hp q hq hne => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have := h.1 _ hp _ hq fun h => hne (add_right_cancel h)
    rwa [dist_add_right] at this
  · rw [← c1]
    exact h.2.1 _ hp
  · rw [Set.mem_ofPred_eq, h.2.2 _ (by rw [c1]; exact hp), mem_unitLattice_iff_sub, mem_unitLattice_iff_sub, sub_sub_eq_add_sub]

/-- **`w` is upper semicontinuous at every good tilt** (Lemma 4.4). -/
theorem eventually_w_lt (hR : RepeatWall) (hb : WallPacking) {τ₀ c : ℝ} (hτ : GoodTilt τ₀) (hc : w τ₀ < c) :
    ∃ r > 0, ∀ τ : ℝ, |τ - τ₀| ≤ r → w τ < c := by
  obtain ⟨c₁, hc₁, hlt⟩ := exists_lt_of_csInf_lt (wallCosts_nonempty τ₀) hc
  obtain ⟨o, X, hX⟩ := hc₁
  set η := (c - c₁) / 5 with hη
  have hη0 : 0 < η := by linarith
  obtain ⟨C, hC⟩ := hR τ₀ hτ
  obtain ⟨S, hS0, hS⟩ := hC η hη0
  set M := max 10 (max (C / η) (S / η)) with hM
  have hM1 : 10 ≤ M := le_max_left _ _
  have hM2 : C / η ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : S / η ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨T, K, s, N, hT, hK, hN, hMK, hMN, hw, hcost⟩ := hX η hη0 M
  have hP : 1 ≤ T + K + 1 := by linarith
  have hN1 : 1 ≤ N := by nlinarith
  have hw' := Rep.shift_facts hw s
  obtain ⟨r, hr, h⟩ := hS T K N (c₁ + η) (o - s • e 0) {p | p + s • e 0 ∈ X} hT (hM1.trans hMK) hN1 hw'.1 hw'.2.1
    (fun p _ _ _ hp => hw'.2.2 p hp) (by rw [stretchCost_shift]; exact hcost)
  refine ⟨r, hr, fun τ h1 => ?_⟩
  obtain ⟨c', hc', hle⟩ := h τ h1
  have h2 : C / K ≤ η := by
    rw [div_le_iff₀ hK]
    rw [div_le_iff₀ hη0] at hM2
    nlinarith
  have h3 : S * (T + K + 1) / N ≤ η := by
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hη0] at hM3
    calc S * (T + K + 1) ≤ M * η * (T + K + 1) := mul_le_mul_of_nonneg_right hM3 (by linarith)
      _ = η * (M * (T + K + 1)) := by ring
      _ ≤ η * N := mul_le_mul_of_nonneg_left hMN hη0.le
  have h4 := w_le_of_mem hb hc'
  linarith

/-- The tilts at which the lattice vector `(a, b)` is along the wall. -/
def Rep.flatTilts (a b : ℤ) : Set ℝ := {τ : ℝ | ((a : ℝ) • e τ + (b : ℝ) • e (τ + π / 3)) 1 = 0}

/-- The vector `(a, b)` at tilt `τ` is `R e(φ + τ)`, with `R > 0` and `φ` free of `τ`. -/
theorem Rep.exists_polar (a b : ℤ) (hab : ¬(a = 0 ∧ b = 0)) :
    ∃ R φ : ℝ, 0 < R ∧ ∀ τ : ℝ, (a : ℝ) • e τ + (b : ℝ) • e (τ + π / 3) = R • e (φ + τ) := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ², v = (a : ℝ) • e 0 + (b : ℝ) • e (0 + π / 3) := ⟨_, rfl⟩
  have hv0 : v ≠ 0 := by
    intro h
    have h1 := lat_coord_unique (θ := 0) (a := a) (b := b) (c := 0) (d := 0) (by rw [← hv, h, zero_smul, zero_smul, add_zero])
    exact hab ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have h1 : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  obtain ⟨φ, -, hφ⟩ := exists_e_eq h1
  have h3 : v = ‖v‖ • e φ := by rw [← hφ, smul_inv_smul₀ hn.ne']
  refine ⟨‖v‖, φ, hn, fun τ => ?_⟩
  have h2 : rot τ v = (a : ℝ) • e τ + (b : ℝ) • e (τ + π / 3) := by
    rw [hv, rot_add, rot_smul, rot_smul, rot_e, rot_e, zero_add, zero_add, add_comm (π / 3) τ]
  have h4 : rot τ v = ‖v‖ • e (φ + τ) := (congrArg (rot τ) h3).trans (by rw [rot_smul, rot_e])
  rw [← h2, h4]

theorem Rep.countable_flatTilts (a b : ℤ) (hab : ¬(a = 0 ∧ b = 0)) : (Rep.flatTilts a b).Countable := by
  obtain ⟨R, φ, hR, h⟩ := Rep.exists_polar a b hab
  refine (Set.countable_range fun k : ℤ => (k : ℝ) * π - φ).mono fun τ hτ => ?_
  have h1 : ((a : ℝ) • e τ + (b : ℝ) • e (τ + π / 3)) 1 = 0 := hτ
  rw [h, PiLp.smul_apply, smul_eq_mul, e_one_coord, mul_eq_zero] at h1
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 (h1.resolve_left hR.ne')
  exact ⟨k, by change (k : ℝ) * π - φ = τ; rw [hk]; ring⟩

/-- **The tilts with a lattice vector along the wall are countably many.** -/
theorem countable_not_goodTilt : {τ : ℝ | ¬ GoodTilt τ}.Countable := by
  have h1 : (⋃ c : {c : ℤ × ℤ // ¬(c.1 = 0 ∧ c.2 = 0)}, Rep.flatTilts c.1.1 c.1.2).Countable :=
    Set.countable_iUnion fun c => Rep.countable_flatTilts c.1.1 c.1.2 c.2
  refine h1.mono fun τ hτ => ?_
  by_contra hno
  refine hτ fun v hv hv1 => ?_
  obtain ⟨a, b, rfl⟩ := hv
  by_cases hab : a = 0 ∧ b = 0
  · rw [hab.1, hab.2, Int.cast_zero, zero_smul, zero_smul, add_zero]
  · exact absurd (Set.mem_iUnion.2 ⟨⟨(a, b), hab⟩, hv1⟩) hno

/-- **`w` is measurable** (Lemma 4.4, last lines). -/
theorem measurable_w (hR : RepeatWall) (hb : WallPacking) : Measurable w := by
  refine measurable_of_Iio fun c => ?_
  have h1 : w ⁻¹' Set.Iio c = interior (w ⁻¹' Set.Iio c) ∪ (w ⁻¹' Set.Iio c \ interior (w ⁻¹' Set.Iio c)) :=
    (Set.union_sdiff_cancel interior_subset).symm
  rw [h1]
  refine isOpen_interior.measurableSet.union (Set.Countable.measurableSet (countable_not_goodTilt.mono ?_))
  rintro τ ⟨h2, h3⟩ hg
  obtain ⟨r, hr, h4⟩ := eventually_w_lt hR hb hg h2
  refine h3 (mem_interior.2 ⟨Metric.ball τ r, fun σ hσ => h4 σ ?_, Metric.isOpen_ball, Metric.mem_ball_self hr⟩)
  rw [Metric.mem_ball, Real.dist_eq] at hσ
  exact hσ.le

/-- **The finite form of walls says the same as `w`**, at every good tilt. -/
theorem wallFinite_of (hR : RepeatWall) (hb : WallPacking) : WallFinite := by
  intro τ hτ δ hδ
  obtain ⟨C, hC⟩ := hR τ hτ
  obtain ⟨S, hS0, hS⟩ := hC (δ / 2) (by positivity)
  refine ⟨max 10 (2 * C / δ), S + |w τ| + 8, fun N K T o X hN hK hK0 hT hs hy hl => ?_⟩
  have hK10 : 10 ≤ K := (le_max_left _ _).trans hK0
  have hP : 1 ≤ T + K + 1 := by linarith
  have hw := le_abs_self (w τ)
  rcases le_or_gt 1 N with hN1 | hN1
  · obtain ⟨r, hr, h⟩ := hS T K N (stretchCost X T K 0 N / N) o X hT hK10 hN1 hs hy hl (div_mul_cancel₀ _ hN.ne').ge
    obtain ⟨c', hc', hle⟩ := h τ (by rw [sub_self, abs_zero]; exact hr.le)
    have h1 := w_le_of_mem hb hc'
    have h2 : C / K ≤ δ / 2 := by
      have h3 := (le_max_right 10 (2 * C / δ)).trans hK0
      rw [div_le_iff₀ hδ] at h3
      rw [div_le_iff₀ hK]
      linarith
    have h3 : w τ - δ ≤ (stretchCost X T K 0 N + S * (T + K + 1)) / N := by
      rw [add_div]
      linarith
    rw [le_div_iff₀ hN] at h3
    have h4 : 0 ≤ (|w τ| + 8) * (T + K + 1) := by positivity
    linarith
  · have h1 := Rep.le_stretchCost (s := 0) hs hy hN.le hT hK.le
    have h2 : (w τ - δ) * N ≤ |w τ| * (T + K + 1) := by
      have h3 : w τ * N ≤ |w τ| * N := mul_le_mul_of_nonneg_right hw hN.le
      have h4 : |w τ| * N ≤ |w τ| * (T + K + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      nlinarith [mul_pos hδ hN]
    have h3 : 4 * (N + 1) * (T + K + 1) ≤ 8 * (T + K + 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h4 : 0 ≤ S * (T + K + 1) := by positivity
    linarith

end

end E99Hoop
