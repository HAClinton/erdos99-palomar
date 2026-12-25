module

public import E99Hoop.LargeCell.Fill
public import E99Hoop.LargeCell.Heavy

@[expose] public section

/-!
# E99Hoop, Section 1: one phase on every disk inside (Lean push HLARGE, piece PHASE)

`ph_disk`: near each point of the closed disk of radius r exactly one phase of a finite set is heavy (`ph_fill_not`: at least one,
`ph_exclude`: at most one, with one δ for all points), so the heavy phase is locally constant on a connected set.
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

/-- The disk of radius `s` has a positive share of the rhombi. -/
theorem ph_fill_not (hF : ShortSides S) (hS : SmallCells S) {x : ℝ²} {s : ℝ} (hs : 0 < s) (hx : ‖x‖ + s < 1) :
    ¬ S.Negl2 (fun k => (((S.rh k).filter (S.phIn k x s)).card : ℝ)) := by
  intro h
  have hπ := Real.pi_gt_three
  have h1 := ph_fill S hF hS (x := x) (s := s / 2) (ε := min (s / 2) (s ^ 2 / 4)) (by positivity) (by linarith) (by positivity)
  obtain ⟨k, h1, h2⟩ := (h1.and (h (s ^ 2 / 8) (by positivity))).exists
  have hR := S.R_pos k
  have h3 : ∑ Q ∈ (S.rh k).filter (S.phIn k x (s / 2 + min (s / 2) (s ^ 2 / 4))), rhombusArea Q ≤
      (((S.rh k).filter (S.phIn k x s)).card : ℝ) := by
    calc _ ≤ ∑ Q ∈ (S.rh k).filter (S.phIn k x (s / 2 + min (s / 2) (s ^ 2 / 4))), (1 : ℝ) :=
          Finset.sum_le_sum (fun Q hQ => (ph_area_bounds S k (Finset.mem_filter.1 hQ).1).2)
      _ = (((S.rh k).filter (S.phIn k x (s / 2 + min (s / 2) (s ^ 2 / 4)))).card : ℝ) := by simp
      _ ≤ _ := by
        refine Nat.cast_le.2 (Finset.card_le_card (fun Q hQ => ?_))
        obtain ⟨hQ1, hQ2⟩ := Finset.mem_filter.1 hQ
        refine Finset.mem_filter.2 ⟨hQ1, fun v hv => (hQ2 v hv).trans ?_⟩
        have := min_le_left (s / 2) (s ^ 2 / 4)
        exact mul_le_mul_of_nonneg_right (by linarith) hR.le
  have h4 := min_le_right (s / 2) (s ^ 2 / 4)
  have h5 : (s ^ 2 / 4) * S.R k ^ 2 ≤ (Real.pi * (s / 2) ^ 2 - min (s / 2) (s ^ 2 / 4)) * S.R k ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg s]) (by positivity)
  have h6 : 0 < s ^ 2 * S.R k ^ 2 := by positivity
  linarith

/-- The points of a finite set are apart. -/
theorem ph_apart (P : Finset ℂ) : ∃ κ > 0, ∀ p ∈ P, ∀ q ∈ P, p ≠ q → κ ≤ ‖p - q‖ := by
  rcases (P.offDiag).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun p hp q hq hne => ?_⟩
    have : (p, q) ∈ P.offDiag := Finset.mem_offDiag.2 ⟨hp, hq, hne⟩
    rw [h] at this
    exact absurd this (Finset.notMem_empty _)
  · obtain ⟨t, ht, hmin⟩ := P.offDiag.exists_min_image (fun t => ‖t.1 - t.2‖) h
    refine ⟨‖t.1 - t.2‖, norm_pos_iff.2 (sub_ne_zero.2 (Finset.mem_offDiag.1 ht).2.2), fun p hp q hq hne => ?_⟩
    exact hmin (p, q) (Finset.mem_offDiag.2 ⟨hp, hq, hne⟩)

/-- Near the points of the disk of radius r all but `o(R²)` rhombi have all their phases near one finite set. -/
theorem ph_classified {r : ℝ} (hr : r < 1) : ∃ P : Finset ℂ, (∀ p ∈ P, ‖p‖ = 1) ∧ ∀ η > 0, ∃ B : (k : ℕ) → Finset (Finset ℝ²),
    S.Negl2 (fun k => ((B k).card : ℝ)) ∧ ∀ᶠ k in U, ∀ Q ∈ S.rh k, Q ∉ B k → ∀ x : ℝ², ‖x‖ ≤ r → S.phIn k x ((1 - r) / 8) Q →
      ∀ s ∈ S.st k, phOn (core (S.A k)) s Q → ∃ p ∈ P, ‖phDir s - p‖ ≤ η := by
  have hρ : 0 < (1 - r) / 4 := by linarith
  obtain ⟨P, hP1, hP⟩ := ph_clusters S hρ
  refine ⟨P, hP1, fun η hη => ?_⟩
  let T : (k : ℕ) → Finset (ℝ² × ℝ²) := fun k =>
    (S.st k).filter (fun s => (1 - r) / 4 * S.R k ≤ S.len k s ∧ ∀ p ∈ P, η < ‖phDir s - p‖)
  have h2 := ph_negl_on S (T := T) (fun k => Finset.filter_subset _ _) (hP η hη)
  have h3 := ph_bad S (m := 1) (r' := (1 + r) / 2) one_pos (by linarith)
  refine ⟨fun k => (S.rh k).filter (fun Q => ∃ s ∈ T k, phOn (core (S.A k)) s Q) ∪
    (S.rh k).filter (fun Q => ¬ phGood S k 1 ((1 + r) / 2) Q), ?_, ?_⟩
  · exact (h2.add h3).mono (Eventually.of_forall fun k => by exact_mod_cast Finset.card_union_le _ _)
  · filter_upwards [S.R_ge (8 / (1 - r))] with k hk Q hQ hB x hx hin s hs ho
    have hR := S.R_pos k
    rw [div_le_iff₀ (by linarith)] at hk
    rw [Finset.mem_union, not_or, Finset.mem_filter, Finset.mem_filter] at hB
    obtain ⟨b1, b2⟩ := hB
    have hg : phGood S k 1 ((1 + r) / 2) Q := by
      by_contra h
      exact b2 ⟨hQ, h⟩
    obtain ⟨g1, g2⟩ := hg.2 s hs ho
    obtain ⟨i, hi, i1, -, -⟩ := ph_index S hs ho hx hin g1 g2
    by_contra hno
    push Not at hno
    refine b1 ⟨hQ, s, Finset.mem_filter.2 ⟨hs, ?_, hno⟩, ho⟩
    have : (i : ℝ) ≤ S.len k s := Nat.cast_le.2 hi
    linarith

/-- One phase on the disk of radius `r`. -/
theorem ph_disk (hF : ShortSides S) (hS : SmallCells S) {r : ℝ} (hr0 : 0 < r) (hr : r < 1) :
    ∃ p : ℂ, ‖p‖ = 1 ∧ ∀ η > 0, S.Negl2 (fun k => (((S.rh k).filter (fun Q => S.phIn k 0 r Q ∧ S.phFar k p η Q)).card : ℝ)) := by
  obtain ⟨P, hP1, hP⟩ := ph_classified S hr
  obtain ⟨κ, hκ, hap⟩ := ph_apart P
  obtain ⟨δ, hδ, hδ1, hex⟩ := ph_exclude S hr hκ
  -- heavy at scale t
  let H : ℝ → ℝ² → ℂ → Prop := fun t x p => ¬ S.Negl2 (fun k => (((S.rh k).filter (fun Q => S.phIn k x t Q ∧ S.phNear k p (κ / 3) Q)).card : ℝ))
  have hmono : ∀ x y : ℝ², ‖x - y‖ ≤ δ / 2 → ∀ p, H (δ / 2) y p → H δ x p := by
    intro x y hxy p h1 h2
    refine h1 (h2.mono (Eventually.of_forall fun k => Nat.cast_le.2 (Finset.card_le_card (fun Q hQ => ?_))))
    obtain ⟨q1, q2, q3⟩ := Finset.mem_filter.1 hQ
    refine Finset.mem_filter.2 ⟨q1, fun v hv => ?_, q3⟩
    have hR := S.R_pos k
    have e : v - S.o k - S.R k • x = (v - S.o k - S.R k • y) - S.R k • (x - y) := by module
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    have := q2 v hv
    have h3 : S.R k * ‖x - y‖ ≤ S.R k * (δ / 2) := mul_le_mul_of_nonneg_left hxy hR.le
    linarith
  have huniq : ∀ x : ℝ², ‖x‖ ≤ r → ∀ p ∈ P, ∀ q ∈ P, H δ x p → H δ x q → p = q := by
    intro x hx p hp q hq h1 h2
    by_contra hne
    rcases hex x hx p q (hap p hp q hq hne) with h | h
    · exact h1 h
    · exact h2 h
  have hexi : ∀ x : ℝ², ‖x‖ ≤ r → ∃ p ∈ P, H (δ / 2) x p := by
    intro x hx
    by_contra hno
    push Not at hno
    have hno' : ∀ p ∈ P, S.Negl2 (fun k => (((S.rh k).filter (fun Q => S.phIn k x (δ / 2) Q ∧ S.phNear k p (κ / 3) Q)).card : ℝ)) :=
      fun p hp => not_not.1 (hno p hp)
    obtain ⟨B, hB1, hB2⟩ := hP (κ / 3) (by positivity)
    refine ph_fill_not S hF hS (x := x) (s := δ / 2) (by positivity) (by linarith) ?_
    refine (hB1.add (ph_negl2_sum S P _ hno')).mono ?_
    filter_upwards [hB2] with k hk
    have hR := S.R_pos k
    have hsub : (S.rh k).filter (S.phIn k x (δ / 2)) ⊆ B k ∪ P.biUnion (fun p =>
        (S.rh k).filter (fun Q => S.phIn k x (δ / 2) Q ∧ S.phNear k p (κ / 3) Q)) := by
      intro Q hQ
      obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hQ
      rw [Finset.mem_union]
      by_cases hb : Q ∈ B k
      · exact Or.inl hb
      · obtain ⟨s, hs, ho⟩ := ph_exists_on_st S k q1
        obtain ⟨p, hp, hd⟩ := hk Q q1 hb x hx (fun v hv => (q2 v hv).trans (mul_le_mul_of_nonneg_right (by linarith) hR.le)) s hs ho
        exact Or.inr (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_filter.2 ⟨q1, q2, s, hs, ho, hd⟩⟩)
    have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    exact_mod_cast h1
  choose! φ hφ1 hφ2 using hexi
  -- the heavy phase is constant on the disk
  have hconst : ∀ x : ℝ², ‖x‖ ≤ r → φ x = φ 0 := by
    let D : Set ℝ² := Metric.closedBall 0 r
    have : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.1 (convex_closedBall (0 : ℝ²) r).isPreconnected
    have hloc : IsLocallyConstant (fun x : D => φ x) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      have hx : ‖(x : ℝ²)‖ ≤ r := mem_closedBall_zero_iff.1 x.2
      have hn : ∀ᶠ y : D in nhds x, dist y x < δ / 2 := Metric.ball_mem_nhds x (by positivity)
      filter_upwards [hn] with y hy
      have hy' : ‖(y : ℝ²)‖ ≤ r := mem_closedBall_zero_iff.1 y.2
      have hd : ‖(x : ℝ²) - y‖ ≤ δ / 2 := by
        rw [← dist_eq_norm, dist_comm]
        exact hy.le
      exact huniq x hx _ (hφ1 y hy') _ (hφ1 x hx) (hmono x y hd _ (hφ2 y hy'))
        (hmono x x (by rw [sub_self, norm_zero]; positivity) _ (hφ2 x hx))
    intro x hx
    have h0 : (0 : ℝ²) ∈ D := Metric.mem_closedBall_self hr0.le
    exact hloc.apply_eq_of_preconnectedSpace (⟨x, mem_closedBall_zero_iff.2 hx⟩ : D) ⟨0, h0⟩
  have h00 : ‖(0 : ℝ²)‖ ≤ r := by rw [norm_zero]; exact hr0.le
  refine ⟨φ 0, hP1 _ (hφ1 0 h00), fun η hη => ?_⟩
  have hlight : ∀ x : ℝ², ‖x‖ ≤ r → ∀ q ∈ P, q ≠ φ 0 →
      S.Negl2 (fun k => (((S.rh k).filter (fun Q => S.phIn k x δ Q ∧ S.phNear k q (κ / 3) Q)).card : ℝ)) := by
    intro x hx q hq hne
    by_contra h
    refine hne ?_
    rw [← hconst x hx]
    exact huniq x hx q hq _ (hφ1 x hx) h (hmono x x (by rw [sub_self, norm_zero]; positivity) _ (hφ2 x hx))
  obtain ⟨F, hF1, hF2, hF3⟩ := (isCompact_closedBall (0 : ℝ²) r).finite_cover_balls (show 0 < δ / 2 by positivity)
  obtain ⟨B, hB1, hB2⟩ := hP (min η (κ / 3)) (by positivity)
  have hsum := ph_negl2_sum S (hF2.toFinset ×ˢ P.erase (φ 0))
    (fun t k => (((S.rh k).filter (fun Q => S.phIn k t.1 δ Q ∧ S.phNear k t.2 (κ / 3) Q)).card : ℝ)) (by
      rintro ⟨x, q⟩ ht
      obtain ⟨t1, t2⟩ := Finset.mem_product.1 ht
      obtain ⟨t3, t4⟩ := Finset.mem_erase.1 t2
      exact hlight x (mem_closedBall_zero_iff.1 (hF1 (hF2.mem_toFinset.1 t1))) q t4 t3)
  refine (hB1.add hsum).mono ?_
  filter_upwards [hB2, S.R_ge (4 / δ)] with k hk hRk
  have hR := S.R_pos k
  rw [div_le_iff₀ hδ] at hRk
  have hsub : (S.rh k).filter (fun Q => S.phIn k 0 r Q ∧ S.phFar k (φ 0) η Q) ⊆ B k ∪ (hF2.toFinset ×ˢ P.erase (φ 0)).biUnion
      (fun t => (S.rh k).filter (fun Q => S.phIn k t.1 δ Q ∧ S.phNear k t.2 (κ / 3) Q)) := by
    intro Q hQ
    obtain ⟨q1, q2, s, hs, ho, hfar⟩ := Finset.mem_filter.1 hQ
    rw [Finset.mem_union]
    by_cases hb : Q ∈ B k
    · exact Or.inl hb
    · obtain ⟨-, -, v, hv, -⟩ := phOn_near (S.sep k) (S.tri k) (S.mem_st.1 hs) ho
      have hv1 := q2 v hv
      rw [smul_zero, sub_zero] at hv1
      have hv2 : (S.R k)⁻¹ • (v - S.o k) ∈ Metric.closedBall (0 : ℝ²) r := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR]
        linarith
      obtain ⟨x, hx, hxv⟩ := Set.mem_iUnion₂.1 (hF3 hv2)
      have hxr : ‖x‖ ≤ r := mem_closedBall_zero_iff.1 (hF1 hx)
      have hv3 : ‖v - S.o k - S.R k • x‖ ≤ δ / 2 * S.R k := by
        have e : v - S.o k - S.R k • x = S.R k • ((S.R k)⁻¹ • (v - S.o k) - x) := by
          rw [smul_sub, smul_inv_smul₀ hR.ne']
        rw [e, norm_smul, Real.norm_of_nonneg hR.le, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ hR.le
        rw [← dist_eq_norm]
        exact (Metric.mem_ball.1 hxv).le
      have hin : S.phIn k x δ Q := by
        intro w hw
        have h1 := ph_diam S k q1 hw hv
        have e : w - S.o k - S.R k • x = (w - v) + (v - S.o k - S.R k • x) := by abel
        rw [e]
        refine (norm_add_le _ _).trans ?_
        linarith
      obtain ⟨q, hq, hd⟩ := hk Q q1 hb x hxr (fun w hw => (hin w hw).trans (mul_le_mul_of_nonneg_right hδ1 hR.le)) s hs ho
      have hne : q ≠ φ 0 := by
        rintro rfl
        exact absurd (hd.trans (min_le_left _ _)) (not_le.2 hfar)
      refine Or.inr (Finset.mem_biUnion.2 ⟨(x, q), Finset.mem_product.2 ⟨hF2.mem_toFinset.2 hx, Finset.mem_erase.2 ⟨hne, hq⟩⟩, ?_⟩)
      exact Finset.mem_filter.2 ⟨q1, hin, s, hs, ho, hd.trans (min_le_right _ _)⟩
  have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  exact_mod_cast h1

end

end E99Hoop.LargeC
