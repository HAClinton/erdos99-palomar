module

public import E99Hoop.LargeCell.PhaseDisk

@[expose] public section

/-!
# E99Hoop, Section 1: one phase for all long strips (Lean push HLARGE, piece PHASE)

* `ph_one`: the phases of the disks of all radii `r < 1` agree (they share the disk of radius 1/2, which has many rhombi).
* `ph_ring`: few rhombi are outside the disk of radius r, for r near 1 (areas).
* `exists_phase`: M strips with at least cR rhombi and a direction farther than θ from the six of ω give at least McR/16 rhombi with a phase
  farther than θ⁶/2 from that of ω; there are `o(R²)` of them.
-/

open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsLexMinimalOptimum core edgesT)
open E99Hoop.SecOne

namespace E99Hoop.LargeC

noncomputable section

variable (S : LexSeq)

open LexSeq

/-- One phase for all disks. -/
theorem ph_one (hF : ShortSides S) (hS : SmallCells S) : ∃ p : ℂ, ‖p‖ = 1 ∧ ∀ r < 1, ∀ η > 0,
    S.Negl2 (fun k => (((S.rh k).filter (fun Q => S.phIn k 0 r Q ∧ S.phFar k p η Q)).card : ℝ)) := by
  obtain ⟨p, hp, h⟩ := ph_disk S hF hS (r := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨p, hp, fun r hr η hη => ?_⟩
  have hr' : max r (1 / 2) < 1 := max_lt hr (by norm_num)
  obtain ⟨q, hq, h'⟩ := ph_disk S hF hS (r := max r (1 / 2)) (by positivity) hr'
  have hpq : p = q := by
    by_contra hne
    have hd : 0 < ‖p - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    refine ph_fill_not S hF hS (x := 0) (s := 1 / 2) (by norm_num) (by norm_num) ?_
    refine ((h (‖p - q‖ / 3) (by positivity)).add (h' (‖p - q‖ / 3) (by positivity))).mono (Eventually.of_forall fun k => ?_)
    have hsub : (S.rh k).filter (S.phIn k 0 (1 / 2)) ⊆
        (S.rh k).filter (fun Q => S.phIn k 0 (1 / 2) Q ∧ S.phFar k p (‖p - q‖ / 3) Q) ∪
        (S.rh k).filter (fun Q => S.phIn k 0 (max r (1 / 2)) Q ∧ S.phFar k q (‖p - q‖ / 3) Q) := by
      intro Q hQ
      obtain ⟨hQ1, hQ2⟩ := Finset.mem_filter.1 hQ
      obtain ⟨s, hs, hsQ⟩ := ph_exists_on_st S k hQ1
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h1 : ‖p - q‖ / 3 < ‖phDir s - p‖
      · exact Or.inl ⟨hQ1, hQ2, s, hs, hsQ, h1⟩
      · refine Or.inr ⟨hQ1, fun v hv => (hQ2 v hv).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (S.R_pos k).le),
          s, hs, hsQ, ?_⟩
        have h2 : ‖p - q‖ ≤ ‖phDir s - p‖ + ‖phDir s - q‖ := by
          rw [norm_sub_rev (phDir s) p]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        push Not at h1
        linarith
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  subst hpq
  refine (h' η hη).mono (Eventually.of_forall fun k => Nat.cast_le.2 (Finset.card_le_card (fun Q hQ => ?_)))
  obtain ⟨hQ1, hQ2, hQ3⟩ := Finset.mem_filter.1 hQ
  exact Finset.mem_filter.2 ⟨hQ1, fun v hv => (hQ2 v hv).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (S.R_pos k).le), hQ3⟩

/-- Few rhombi are outside a large disk. -/
theorem ph_ring (hF : ShortSides S) (hS : SmallCells S) {ε : ℝ} (hε : 0 < ε) : ∃ r < 1, ∀ᶠ k in U,
    (((S.rh k).filter (fun Q => ¬ S.phIn k 0 r Q)).card : ℝ) ≤ ε * S.R k ^ 2 := by
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_four
  set t : ℝ := min (ε / 100) (1 / 4) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ ε / 100 := min_le_left _ _
  have ht2 : t ≤ 1 / 4 := min_le_right _ _
  refine ⟨1 - t, by linarith, ?_⟩
  have h1 := ph_fill S hF hS (x := 0) (s := 1 - 2 * t) (ε := t) (by linarith) (by rw [norm_zero]; linarith) ht0
  filter_upwards [h1, ph_total_le S ht0] with k h1 h2
  rw [show 1 - 2 * t + t = 1 - t by ring] at h1
  have hR := S.R_pos k
  have h3 := Finset.sum_filter_add_sum_filter_not (S.rh k) (S.phIn k 0 (1 - t)) rhombusArea
  have h4 : (((S.rh k).filter (fun Q => ¬ S.phIn k 0 (1 - t) Q)).card : ℝ) * (1 / 2) ≤
      ∑ Q ∈ (S.rh k).filter (fun Q => ¬ S.phIn k 0 (1 - t) Q), rhombusArea Q := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ (fun Q hQ => ?_)
    have h5 := (ph_area_bounds S k (Finset.mem_filter.1 hQ).1).1
    have h6 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
    linarith
  have h7 : (Real.pi + t) * S.R k ^ 2 - (Real.pi * (1 - 2 * t) ^ 2 - t) * S.R k ^ 2 ≤ (18 * t) * S.R k ^ 2 := by
    rw [← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have i1 : 0 ≤ t * (4 - Real.pi) := mul_nonneg ht0.le (by linarith)
    have i2 : 0 ≤ Real.pi * t ^ 2 := by positivity
    linarith [show Real.pi + t - (Real.pi * (1 - 2 * t) ^ 2 - t) = 18 * t - 4 * (t * (4 - Real.pi)) - 4 * (Real.pi * t ^ 2) by ring]
  have h8 : 36 * t * S.R k ^ 2 ≤ ε * S.R k ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith

/-- **Lemmas 1.20 and 1.21: long strips have the six directions of one ω.** -/
theorem exists_phase (hF : ShortSides S) (hS : SmallCells S) : ∃ ω, IsPhase S ω := by
  obtain ⟨p, hp, hone⟩ := ph_one S hF hS
  obtain ⟨ω, rfl⟩ := ph_exists_angle hp
  refine ⟨ω, fun θ hθ c hc ε hε => ?_⟩
  obtain ⟨r, hr, hring⟩ := ph_ring S hF hS (ε := c * ε / 32) (by positivity)
  filter_upwards [hring, hone r hr (θ ^ 6 / 2) (by positivity) (c * ε / 32) (by positivity)] with k h1 h2
  have hR := S.R_pos k
  set M := (S.st k).filter (fun p => c * S.R k ≤ S.len k p ∧ ∀ m : ℤ, θ < ‖edir p - e (ω + m * (Real.pi / 3))‖) with hM
  set V := (S.rh k).filter (fun Q => S.phFar k (Erdos99.dir6 (e ω)) (θ ^ 6 / 2) Q) with hV
  have hVle : (V.card : ℝ) ≤ c * ε / 32 * S.R k ^ 2 + c * ε / 32 * S.R k ^ 2 := by
    refine le_trans ?_ (add_le_add h2 h1)
    have hsub : V ⊆ (S.rh k).filter (fun Q => S.phIn k 0 r Q ∧ S.phFar k (Erdos99.dir6 (e ω)) (θ ^ 6 / 2) Q) ∪
        (S.rh k).filter (fun Q => ¬ S.phIn k 0 r Q) := by
      intro Q hQ
      obtain ⟨hQ1, hQ2⟩ := Finset.mem_filter.1 hQ
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h : S.phIn k 0 r Q
      · exact Or.inl ⟨hQ1, h, hQ2⟩
      · exact Or.inr ⟨hQ1, h⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hdc : (M.card : ℝ) * (c * S.R k) ≤ 16 * V.card := by
    have h3 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := M) (t := V)
      (fun s Q => phOn (core (S.A k)) s Q)
    have h4 : (M.card : ℝ) * (c * S.R k) ≤
        ((∑ s ∈ M, (V.bipartiteAbove (fun s Q => phOn (core (S.A k)) s Q) s).card : ℕ) : ℝ) := by
      rw [← nsmul_eq_mul, Nat.cast_sum]
      refine Finset.card_nsmul_le_sum _ _ _ (fun s hs => ?_)
      obtain ⟨hs1, hs2, hs3⟩ := Finset.mem_filter.1 hs
      refine hs2.trans (Nat.cast_le.2 ?_)
      have hcard : ((S.rh k).filter (phOn (core (S.A k)) s)).card = S.len k s := ph_card_on (S.sep k) (S.tri k)
      rw [← hcard]
      refine Finset.card_le_card (fun Q hQ => ?_)
      obtain ⟨hQ1, hQ2⟩ := Finset.mem_filter.1 hQ
      rw [Finset.mem_bipartiteAbove]
      refine ⟨Finset.mem_filter.2 ⟨hQ1, s, hs1, hQ2, ?_⟩, hQ2⟩
      have := ph_dir6_far (S.norm_edir hs1) hθ hs3
      have h6 : 0 < θ ^ 6 := by positivity
      unfold phDir
      linarith
    have h5 : ∑ Q ∈ V, (M.bipartiteBelow (fun s Q => phOn (core (S.A k)) s Q) Q).card ≤ V.card * 16 := by
      rw [← smul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ (fun Q _ => le_trans (Finset.card_le_card (fun s hs => ?_)) (ph_card_on_le (S.sep k) (S.tri k) (S.st k) (fun s hs => S.mem_st.1 hs) Q))
      rw [Finset.mem_bipartiteBelow] at hs
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs.1).1, hs.2⟩
    rw [h3] at h4
    refine h4.trans ?_
    have : ((∑ Q ∈ V, (M.bipartiteBelow (fun s Q => phOn (core (S.A k)) s Q) Q).card : ℕ) : ℝ) ≤ ((V.card * 16 : ℕ) : ℝ) :=
      Nat.cast_le.2 h5
    push_cast at this ⊢
    linarith
  have h9 : (M.card : ℝ) * (c * S.R k) ≤ ε * S.R k * (c * S.R k) := by
    nlinarith
  exact le_of_mul_le_mul_right h9 (by positivity)

end

end E99Hoop.LargeC
