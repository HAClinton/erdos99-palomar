module

public import E99Hoop.ShortRun.FewCells
public import E99Hoop.Rim.Hull
public import E99Hoop.Poly.Runs

@[expose] public section

/-!
# Few exceptional sides (Lean push HRIM, helper D)

* **`sharpFew : SharpFew`**: at most `εN` sides of a run lie in a run inside it that turns by more than `K/D` a side (`Hoop.sharp_sides_le` of push HPOLY; the whole run turns by at most
  `5N/D`, `turn_le`).
* **`excFew : ExcFew`**: almost every tilt `τ₀` is good, no coincidence angle, and a density point of the tilts with `w ≥ w τ₀ - ε`. A side is exceptional if no good tilt within `1/√D` of
  its own has such a value: then the whole interval of radius `1/√D` round its tilt lies in a set of small measure. At most `3√D` sides have directions in an interval of length `1/√D`
  (`Hoop.flat_run` of push HPOLY: chords against partners at distance `D`), so `card_mul_le` counts them.

Rows proposed (the registry holds the reviewed verdict): none.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop

namespace ShortRun

namespace Fr

open Rim

noncomputable section

/-- The turning of `N` sides, `N ≥ ρD/2`, for large `D`. -/
theorem turn_run {A : Finset ℝ²} (H : RimData A) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hD : ((7 / ρ) ^ 2) ^ 2 ≤ H.D) (a : ℤ) {N : ℕ} (hN : ρ / 2 * H.D ≤ N) :
    7 / ρ ≤ √H.D ∧ H.α (a + N) - H.α a ≤ 5 * N / H.D := by
  have h1 : 7 / ρ ≤ √√H.D := Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le hD)
  have h7 : 7 ≤ 7 / ρ := by rw [le_div_iff₀ hρ]; linarith
  have hD0 : 0 < H.D := by linarith [H.D_ge]
  obtain ⟨q1, q2⟩ := sqrt_facts H.D_ge
  have h2 : √√H.D ^ 2 = √H.D := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h3 : 7 / ρ ≤ √H.D := by
    rw [← h2]
    nlinarith
  refine ⟨h3, (H.turn_le a N).trans ?_⟩
  have h4 : 2 * (33 / 10 / √√H.D) ≤ ρ := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hρ] at h1
    linarith
  have h5 : ρ ≤ 2 * N / H.D := by
    rw [le_div_iff₀ hD0]
    linarith
  have h6 : 9 / √H.D ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h8 : 2 * (N : ℝ) / H.D * (1 + 9 / √H.D) ≤ 2 * N / H.D * (3 / 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h9 : 5 * (N : ℝ) / H.D = 5 / 2 * (2 * N / H.D) := by ring
  rw [h9]
  linarith

/-- **Few sides in sharply turning runs.** -/
theorem _root_.E99Hoop.ShortRun.sharpFew : SharpFew := by
  intro ε hε
  obtain ⟨K, hK⟩ : ∃ K, K = 8 / ε := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨2 * K, fun ρ hρ hρ1 => ⟨((7 / ρ) ^ 2) ^ 2, fun A H a N hD hN1 hN2 => ?_⟩⟩
  have hD0 : 0 < H.D := by linarith [H.D_ge]
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN1
  have hN : 1 ≤ N := by exact_mod_cast hN0
  refine ⟨sharpSides H.α (K / (H.D / 2)) a (a + N - 1), ?_, fun a' N' h1 h2 h3 => ?_⟩
  · refine (H.hoop.sharp_sides_le H.angles hK0 (by omega)).trans ?_
    have h1 := (turn_run H hρ (by linarith) hD a hN1).2
    have h2 : H.α (a + N - 1) ≤ H.α (a + N) := H.α_mono.monotone (by omega)
    have h3 : 3 * (H.D / 2 / K) * (H.α (a + N - 1) - H.α a) ≤ 3 * (H.D / 2 / K) * (5 * N / H.D) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine h3.trans ?_
    have h4 : 3 * (H.D / 2 / K) * (5 * N / H.D) = 15 / 16 * (ε * N) := by
      rw [hK]
      field_simp
      ring
    rw [h4]
    have : 0 < ε * N := by positivity
    linarith
  · by_cases h : H.turn a' N' ≤ 2 * K * N' / H.D
    · exact Or.inl h
    · refine Or.inr fun j hj1 hj2 => mem_sharpSides.2 ⟨a', a' + N' - 1, h2, hj1, by omega, by omega, ?_⟩
      rw [not_le, RimData.turn] at h
      refine lt_of_eq_of_lt ?_ h
      push_cast
      field_simp
      ring

/-- The sides with directions in a short interval. -/
theorem count_short {A : Finset ℝ²} (H : RimData A) {i j : ℤ} (hij : i ≤ j) (h : H.α j - H.α i ≤ 1 / √H.D) : (j : ℝ) - i + 1 ≤ 3 * √H.D := by
  obtain ⟨q1, q2⟩ := sqrt_facts H.D_ge
  have h1 : 1 / √H.D ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) q1
  have h0 : 0 ≤ 1 / √H.D := by positivity
  have h2 := H.hoop.flat_run H.angles hij (by linarith) h
  change _ ≤ 2 + H.D * (1 / √H.D) / Real.cos (1 / √H.D) at h2
  have h3 : H.D * (1 / √H.D) = √H.D := by
    rw [mul_one_div, Real.div_sqrt]
  have h4 : 1 / 2 ≤ Real.cos (1 / √H.D) := by
    have := Real.one_sub_sq_div_two_le_cos (x := 1 / √H.D)
    nlinarith
  rw [h3] at h2
  have h5 : √H.D / Real.cos (1 / √H.D) ≤ 2 * √H.D := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- The tilts of the sides of a short run, all near `τ₀` modulo 60°, are near it after one common turn. -/
theorem common_turn {A : Finset ℝ²} (H : RimData A) {ρ τ₀ θr : ℝ} (hρ1 : ρ ≤ 1 / 100) {a : ℤ} {N : ℕ} (hN : 0 < N) (hturn : H.α (a + N) - H.α a ≤ 5 * ρ)
    (h : ∀ j, a ≤ j → j < a + N → tiltDist (H.α j - θr) τ₀ ≤ 3 * ρ) :
    ∃ k : ℤ, ∀ j, a ≤ j → j < a + N → |H.α j - θr - k * (π / 3) - τ₀| ≤ 3 * ρ := by
  obtain ⟨x, k, h1, h2⟩ := exists_offset (H.α a - θr) τ₀
  have h3 := h a le_rfl (by omega)
  rw [h2] at h3
  refine ⟨k, fun j hj1 hj2 => ?_⟩
  obtain ⟨y, l, h4, h5⟩ := exists_offset (H.α j - θr) τ₀
  have h6 := h j hj1 hj2
  rw [h5] at h6
  have m1 := H.α_mono.monotone hj1
  have m2 := H.α_mono.monotone hj2.le
  have a1 := abs_le.1 h3
  have a2 := abs_le.1 h6
  have hpi := Real.pi_gt_three
  have hkl : l = k := by
    have e1 : ((l : ℝ) - k) * (π / 3) = H.α j - H.α a - y + x := by linarith
    have b1 : ((l : ℝ) - k) * (π / 3) < 1 * (π / 3) := by linarith
    have b2 : -1 * (π / 3) < ((l : ℝ) - k) * (π / 3) := by linarith
    have c1 := lt_of_mul_lt_mul_right b1 (by positivity)
    have c2 := lt_of_mul_lt_mul_right b2 (by positivity)
    have d1 : l - k < 1 := by exact_mod_cast c1
    have d2 : -1 < l - k := by exact_mod_cast c2
    omega
  rw [← hkl, show H.α j - θr - l * (π / 3) - τ₀ = y by linarith]
  exact h6

/-- **Few exceptional sides.** -/
theorem _root_.E99Hoop.ShortRun.excFew : ExcFew := by
  classical
  filter_upwards [countable_not_goodTilt.ae_notMem volume, ae_noCoincidence, ae_density] with τ₀ g1 g2 g3
  refine ⟨not_not.1 g1, g2, fun ε hε => ?_⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show w τ₀ - ε < w τ₀ by linarith)
  obtain ⟨r₁, hr₁, h1⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (g3 q hq2.le (ε / 24) (by positivity))
  have hr₁ : 0 < r₁ := hr₁
  refine ⟨min (r₁ / 4) (1 / 100), by positivity, fun ρ hρ hρ1 => ⟨((7 / ρ) ^ 2) ^ 2, fun A H a N θr hD hN1 hN2 htilt => ?_⟩⟩
  have hρ2 : ρ ≤ r₁ / 4 := hρ1.trans (min_le_left _ _)
  have hρ3 : ρ ≤ 1 / 100 := hρ1.trans (min_le_right _ _)
  have hG : volume.real (Metric.closedBall τ₀ (4 * ρ) ∩ {τ | w τ < q}) ≤ ε / 24 * (4 * ρ) := h1 (show 4 * ρ ∈ Set.Ioc 0 r₁ from ⟨by positivity, by linarith⟩)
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
  obtain ⟨V, hV⟩ : ∃ V, V = (Finset.Ico a (a + N)).filter fun j => ¬ ∃ τ, GoodTilt τ ∧ √H.D * tiltDist τ (H.α j - θr) ≤ 1 ∧ w τ₀ - ε ≤ w τ := ⟨_, rfl⟩
  refine ⟨V, ?_, fun j hj1 hj2 hj => ?_⟩
  · obtain ⟨G, hGe⟩ : ∃ G, G = (Metric.closedBall τ₀ (4 * ρ) ∩ {τ | w τ < q}) ∪ {τ | ¬ GoodTilt τ} := ⟨_, rfl⟩
    have hnull : volume {τ : ℝ | ¬ GoodTilt τ} = 0 := countable_not_goodTilt.measure_zero volume
    have hfin : volume (Metric.closedBall τ₀ (4 * ρ) ∩ {τ | w τ < q}) ≠ ⊤ := ((measure_mono Set.inter_subset_left).trans_lt measure_closedBall_lt_top).ne
    have hGv : volume G = volume (Metric.closedBall τ₀ (4 * ρ) ∩ {τ | w τ < q}) := by
      rw [hGe]
      exact le_antisymm ((measure_union_le _ _).trans (by rw [hnull, add_zero])) (measure_mono Set.subset_union_left)
    have hcount := card_mul_le (f := fun j => H.α j - θr - k * (π / 3)) (V := V) (c := 3 * √H.D) hh0 (by positivity)
      (fun i _ j _ hij hd => count_short H hij (by rw [← hh]; linarith)) (G := G) (by rw [hGv]; exact hfin) (fun j hj τ hτ => by
        rw [hV, Finset.mem_filter, Finset.mem_Ico] at hj
        rw [hGe]
        by_cases hgt : GoodTilt τ
        · refine Or.inl ?_
          rw [Metric.mem_closedBall, Real.dist_eq] at hτ
          have b1 := abs_le.1 hτ
          have b2 := abs_le.1 (hk j hj.1.1 hj.1.2)
          refine ⟨?_, ?_⟩
          · rw [Metric.mem_closedBall, Real.dist_eq]
            exact abs_le.2 ⟨by linarith, by linarith⟩
          · by_contra hw
            have hw : (q : ℝ) ≤ w τ := not_lt.1 hw
            refine hj.2 ⟨τ, hgt, ?_, by linarith⟩
            have b3 : tiltDist τ (H.α j - θr) ≤ h := by
              have b4 := tiltDist_le_abs τ (H.α j - θr - k * (π / 3))
              have b5 := tiltDist_add_int (H.α j - θr - k * (π / 3)) τ k
              rw [sub_add_cancel] at b5
              rw [tiltDist_comm, b5, tiltDist_comm]
              exact b4.trans hτ
            rw [← hhs]
            exact mul_le_mul_of_nonneg_left b3 (Real.sqrt_nonneg _)
        · exact Or.inr hgt)
    rw [measureReal_def, hGv, ← measureReal_def] at hcount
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

end

end Fr

end ShortRun

end E99Hoop
