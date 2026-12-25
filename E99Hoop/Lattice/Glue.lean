module

public import E99Hoop.Lattice.Unique
public import E99Hoop.Dens.Defs

@[expose] public section

/-!
# One lattice on a clean disk: gluing lattices on overlapping disks (Lean push HD2, task F, part 2)

- `ring_card`: a finite 1-separated set in the ring `ρ ≤ |x - c| ≤ R` has at most `4(R + ρ)(R - ρ + 1)` points.
- `LatRel L L' c H s`: every site `p` of `L`, anywhere in the plane, is within `s(H + |p - c|)` of a site of `L'`. It can be composed (`LatRel.trans`).
- `rel_of_fits`: two lattices that fit `Y` on a common disk of radius `ρ` are related, both ways, with `s` a constant times `σ/ρ`.
- `rel_chain`: along a chain in which each lattice shares a disk with an earlier one, all lattices are related to the first.
- `glue_fits`: if the lattices on finitely many disks are related to `L₀` closely enough, `L₀` fits `Y` on the union of the disks.
- `fits_ring`: a lattice that fits on a disk fits on a slightly larger one, at the cost of the points in the ring.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Lat

noncomputable section

/- ### Counting in a ring -/

theorem ring_card {S : Finset ℝ²} (hS : Sep (S : Set ℝ²)) {c : ℝ²} {ρ R : ℝ} (hρ : 1 / 2 ≤ ρ) (hR : ρ ≤ R)
    (h : ∀ p ∈ S, ρ ≤ dist p c ∧ dist p c ≤ R) : (S.card : ℝ) ≤ 4 * (R + ρ) * (R - ρ + 1) := by
  have hdisj : Set.PairwiseDisjoint (S : Set ℝ²) (fun p => Metric.ball p (1 / 2)) := by
    intro p hp q hq hne
    refine Metric.ball_disjoint_ball ?_
    have := hS p hp q hq hne
    linarith
  have h1 : MeasureTheory.volume.real (⋃ p ∈ S, Metric.ball p (1 / 2)) = S.card * (π * (1 / 2) ^ 2) := by
    rw [MeasureTheory.measureReal_biUnion_finset hdisj (fun p _ => measurableSet_ball)]
    rw [Finset.sum_congr rfl (fun p _ => Dens.volume_real_ball p (by norm_num : (0 : ℝ) ≤ 1 / 2)), Finset.sum_const, nsmul_eq_mul]
  have hsub : (⋃ p ∈ S, Metric.ball p (1 / 2)) ⊆ Metric.closedBall c (R + 1 / 2) \ Metric.ball c (ρ - 1 / 2) := by
    refine Set.iUnion₂_subset fun p hp x hx => ?_
    obtain ⟨a1, a2⟩ := h p hp
    rw [Metric.mem_ball] at hx
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall]
      have := dist_triangle x p c
      linarith
    · rw [Metric.mem_ball, not_lt]
      have := dist_triangle_left p c x
      linarith
  have hfin : MeasureTheory.volume (Metric.closedBall c (R + 1 / 2)) ≠ ⊤ := MeasureTheory.measure_closedBall_lt_top.ne
  have hfin' : MeasureTheory.volume (Metric.closedBall c (R + 1 / 2) \ Metric.ball c (ρ - 1 / 2)) ≠ ⊤ :=
    ((MeasureTheory.measure_mono Set.sdiff_subset).trans_lt MeasureTheory.measure_closedBall_lt_top).ne
  have h2 : MeasureTheory.volume.real (Metric.closedBall c (R + 1 / 2) \ Metric.ball c (ρ - 1 / 2)) =
      π * (R + 1 / 2) ^ 2 - π * (ρ - 1 / 2) ^ 2 := by
    rw [MeasureTheory.measureReal_sdiff (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))) measurableSet_ball hfin,
      Dens.volume_real_closedBall _ (by linarith), Dens.volume_real_ball _ (by linarith)]
  have h3 := MeasureTheory.measureReal_mono hsub hfin'
  rw [h1, h2] at h3
  have hπ := Real.pi_pos
  have h4 : π * (S.card : ℝ) ≤ π * (4 * (R + ρ) * (R - ρ + 1)) := by nlinarith
  exact le_of_mul_le_mul_left h4 hπ

/- ### Related lattices -/

/-- Every site `p` of `L` is within `s(H + |p - c|)` of a site of `L'`. -/
def LatRel (L L' : Set ℝ²) (c : ℝ²) (H s : ℝ) : Prop := ∀ p ∈ L, ∃ p' ∈ L', dist p p' ≤ s * (H + dist p c)

theorem LatRel.mono {L L' : Set ℝ²} {c : ℝ²} {H s t : ℝ} (h : LatRel L L' c H s) (hH : 0 ≤ H) (hst : s ≤ t) : LatRel L L' c H t := fun p hp => by
  obtain ⟨p', hp', hd⟩ := h p hp
  exact ⟨p', hp', hd.trans (mul_le_mul_of_nonneg_right hst (by positivity))⟩

theorem LatRel.refl (L : Set ℝ²) (c : ℝ²) (H : ℝ) : LatRel L L c H 0 := fun p hp => ⟨p, hp, by simp⟩

theorem LatRel.trans {L L' L'' : Set ℝ²} {c : ℝ²} {H s t : ℝ} (h : LatRel L L' c H s) (h' : LatRel L' L'' c H t) (ht : 0 ≤ t) :
    LatRel L L'' c H (s + t + t * s) := fun p hp => by
  obtain ⟨p', hp', hd⟩ := h p hp
  obtain ⟨p'', hp'', hd'⟩ := h' p' hp'
  refine ⟨p'', hp'', ?_⟩
  have h1 : dist p' c ≤ dist p c + s * (H + dist p c) := by
    have := dist_triangle_left p' c p
    linarith
  have h2 : t * (H + dist p' c) ≤ t * (H + (dist p c + s * (H + dist p c))) := by gcongr
  have h3 := dist_triangle p p' p''
  nlinarith

theorem rel_of_fits {Y : Set ℝ²} {z o o' c : ℝ²} {ρ σ θ θ' H D : ℝ} (hρ : 100 ≤ ρ) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1 / 100) (hρH : ρ ≤ H) (hD : 0 ≤ D)
    (hz : dist z c ≤ D * H) (h : Fits (unitLattice θ o) Y (Metric.closedBall z ρ) σ (ρ ^ 2 / 100))
    (h' : Fits (unitLattice θ' o') Y (Metric.closedBall z ρ) σ (ρ ^ 2 / 100)) :
    LatRel (unitLattice θ o) (unitLattice θ' o') c H (36 * σ / ρ * (1 + D)) := fun p hp => by
  obtain ⟨p', hp', hd⟩ := site_close hρ hσ hσ1 h h' p hp
  refine ⟨p', hp', hd.trans ?_⟩
  rw [mul_assoc]
  have hρ0 : 0 < ρ := by linarith
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 := dist_triangle_right p z c
  have h2 : 0 ≤ D * dist p c := by positivity
  nlinarith

theorem rel_chain {Y : Set ℝ²} {θ : ℕ → ℝ} {o : ℕ → ℝ²} {c₀ : ℝ²} {ρ σ H D : ℝ} {N : ℕ} (hρ : 100 ≤ ρ) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1 / 100)
    (hρH : ρ ≤ H) (hD : 0 ≤ D) (hN : 2 * N * (36 * σ / ρ * (1 + D)) ≤ 1)
    (h : ∀ j < N, 0 < j → ∃ i < j, ∃ z, dist z c₀ ≤ D * H ∧ Fits (unitLattice (θ i) (o i)) Y (Metric.closedBall z ρ) σ (ρ ^ 2 / 100) ∧
      Fits (unitLattice (θ j) (o j)) Y (Metric.closedBall z ρ) σ (ρ ^ 2 / 100)) :
    ∀ j < N, LatRel (unitLattice (θ 0) (o 0)) (unitLattice (θ j) (o j)) c₀ H (2 * N * (36 * σ / ρ * (1 + D))) ∧
      LatRel (unitLattice (θ j) (o j)) (unitLattice (θ 0) (o 0)) c₀ H (2 * N * (36 * σ / ρ * (1 + D))) := by
  have hρ0 : 0 < ρ := by linarith
  have hH0 : 0 ≤ H := by linarith
  set t := 36 * σ / ρ * (1 + D) with ht
  have ht0 : 0 ≤ t := by positivity
  have key : ∀ j < N, LatRel (unitLattice (θ 0) (o 0)) (unitLattice (θ j) (o j)) c₀ H (2 * j * t) ∧
      LatRel (unitLattice (θ j) (o j)) (unitLattice (θ 0) (o 0)) c₀ H (2 * j * t) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp only [Nat.cast_zero, mul_zero, zero_mul]
        exact ⟨LatRel.refl _ _ _, LatRel.refl _ _ _⟩
      · obtain ⟨i, hi, z, hz, f1, f2⟩ := h j hj hj0
        obtain ⟨r1, r2⟩ := ih i hi (hi.trans hj)
        have s1 := rel_of_fits hρ hσ hσ1 hρH hD hz f1 f2
        have s2 := rel_of_fits hρ hσ hσ1 hρH hD hz f2 f1
        rw [← ht] at s1 s2
        have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hi
        have h2 : (j : ℝ) ≤ N := by exact_mod_cast hj.le
        have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        have h3 : 2 * (i : ℝ) * t ≤ 1 := by
          refine le_trans ?_ hN
          gcongr
          linarith
        have h4 : 2 * (i : ℝ) * t + t + t * (2 * i * t) ≤ 2 * j * t := by nlinarith
        refine ⟨(r1.trans s1 ht0).mono hH0 h4, (s2.trans r2 (by positivity)).mono hH0 ?_⟩
        linarith
  intro j hj
  obtain ⟨r1, r2⟩ := key j hj
  have h2 : (j : ℝ) ≤ N := by exact_mod_cast hj.le
  have h3 : 2 * (j : ℝ) * t ≤ 2 * N * t := by gcongr
  exact ⟨r1.mono hH0 h3, r2.mono hH0 h3⟩

/- ### The fit on a union of disks -/

theorem glue_fits {ι : Type*} {Y L₀ : Set ℝ²} (hL₀ : Sep L₀) (P : Finset ι) (c : ι → ℝ²) (r : ι → ℝ) (L : ι → Set ℝ²)
    {c₀ : ℝ²} {H D s σ σ' m : ℝ} (hH : 1 ≤ H) (hσ : σ ≤ 1 / 4) (hσ' : σ' ≤ σ / 2) (hs0 : 0 ≤ s)
    (hs : s * (H * (D + 3)) ≤ σ / 2) (hr : ∀ q ∈ P, 2 ≤ r q ∧ r q ≤ H) (hc : ∀ q ∈ P, dist (c q) c₀ ≤ D * H)
    (hfit : ∀ q ∈ P, Fits (L q) Y (Metric.closedBall (c q) (r q)) σ' m)
    (hrel : ∀ q ∈ P, LatRel L₀ (L q) c₀ H s ∧ LatRel (L q) L₀ c₀ H s) :
    Fits L₀ Y (⋃ q ∈ P, Metric.closedBall (c q) (r q)) σ (P.card * (m + 16 * H)) := by
  classical
  have hfit' : ∀ q ∈ P, ∃ B B' : Finset ℝ², (B.card : ℝ) ≤ m ∧ (B'.card : ℝ) ≤ m ∧
    (∀ y ∈ Y ∩ Metric.closedBall (c q) (r q), y ∉ B → ∃ x ∈ L q, dist y x ≤ σ') ∧
    (∀ x ∈ L q ∩ Metric.closedBall (c q) (r q), x ∉ B' → ∃ y ∈ Y, dist x y ≤ σ') := hfit
  choose! B B' hB hB' h3 h4 using hfit'
  have hf : ∀ q ∈ P, ∀ p ∈ L₀, ∃ p' ∈ L q, dist p p' ≤ s * (H + dist p c₀) := fun q hq => (hrel q hq).1
  choose! f hfL hfd using hf
  have hbd : ∀ q ∈ P, ∀ x : ℝ², dist x (c q) ≤ r q + 1 → s * (H + dist x c₀) ≤ σ / 2 := by
    intro q hq x hx
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hs0) hs
    have h5 := dist_triangle x (c q) c₀
    have h6 := hc q hq
    have h7 := (hr q hq).2
    nlinarith
  set S : ι → Finset ℝ² := fun q => (hL₀.finite_inter (U := Metric.closedBall (c q) (r q)) Metric.isBounded_closedBall).toFinset with hS
  have hmS : ∀ q x, x ∈ S q ↔ x ∈ L₀ ∧ dist x (c q) ≤ r q := by
    intro q x
    rw [hS, Set.Finite.mem_toFinset, Set.mem_inter_iff, Metric.mem_closedBall]
  set A : ι → Finset ℝ² := fun q => (S q).filter (fun x => r q - 1 ≤ dist x (c q)) ∪ (S q).filter (fun x => f q x ∈ B' q) with hA
  have hAc : ∀ q ∈ P, ((A q).card : ℝ) ≤ m + 16 * H := by
    intro q hq
    obtain ⟨r1, r2⟩ := hr q hq
    have a1 : (((S q).filter (fun x => r q - 1 ≤ dist x (c q))).card : ℝ) ≤ 16 * H := by
      have h5 := ring_card (S := (S q).filter (fun x => r q - 1 ≤ dist x (c q))) (c := c q) (ρ := r q - 1) (R := r q)
        (hL₀.mono (fun x hx => ((hmS q x).1 (Finset.mem_filter.1 hx).1).1)) (by linarith) (by linarith)
        (fun x hx => ⟨(Finset.mem_filter.1 hx).2, ((hmS q x).1 (Finset.mem_filter.1 hx).1).2⟩)
      refine h5.trans ?_
      nlinarith
    have a2 : (((S q).filter (fun x => f q x ∈ B' q)).card : ℝ) ≤ m := by
      refine le_trans ?_ (hB' q hq)
      have h5 : ((S q).filter (fun x => f q x ∈ B' q)).card ≤ (B' q).card := by
        refine Finset.card_le_card_of_injOn (f q) (fun x hx => (Finset.mem_filter.1 hx).2) ?_
        intro x hx x' hx' hxx
        have b1 := (hmS q x).1 (Finset.mem_filter.1 hx).1
        have b2 := (hmS q x').1 (Finset.mem_filter.1 hx').1
        refine hL₀.eq_of_dist_lt b1.1 b2.1 ?_
        have c1 := (hfd q hq x b1.1).trans (hbd q hq x (by linarith [b1.2]))
        have c2 := (hfd q hq x' b2.1).trans (hbd q hq x' (by linarith [b2.2]))
        rw [← hxx] at c2
        have := dist_triangle_right x x' (f q x)
        linarith
      exact_mod_cast h5
    have a3 : ((A q).card : ℝ) ≤ ((S q).filter (fun x => r q - 1 ≤ dist x (c q))).card + ((S q).filter (fun x => f q x ∈ B' q)).card := by
      exact_mod_cast Finset.card_union_le _ _
    linarith
  refine ⟨P.biUnion B, P.biUnion A, ?_, ?_, ?_, ?_⟩
  · have h5 : ((P.biUnion B).card : ℝ) ≤ ∑ q ∈ P, ((B q).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    refine h5.trans ((Finset.sum_le_sum fun q hq => (hB q hq).trans (by linarith : m ≤ m + 16 * H)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  · have h5 : ((P.biUnion A).card : ℝ) ≤ ∑ q ∈ P, ((A q).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    refine h5.trans ((Finset.sum_le_sum fun q hq => hAc q hq).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  · rintro y ⟨hy, hyU⟩ hyB
    obtain ⟨q, hq, hyq⟩ := Set.mem_iUnion₂.1 hyU
    obtain ⟨x, hx, hd⟩ := h3 q hq y ⟨hy, hyq⟩ (fun h => hyB (Finset.mem_biUnion.2 ⟨q, hq, h⟩))
    obtain ⟨x', hx', hd'⟩ := (hrel q hq).2 x hx
    refine ⟨x', hx', ?_⟩
    rw [Metric.mem_closedBall] at hyq
    have h5 := hbd q hq x (by
      have := dist_triangle_left x (c q) y
      linarith)
    have := dist_triangle y x x'
    linarith
  · rintro x ⟨hx, hxU⟩ hxA
    obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.1 hxU
    rw [Metric.mem_closedBall] at hxq
    have h5 : x ∉ A q := fun h => hxA (Finset.mem_biUnion.2 ⟨q, hq, h⟩)
    have hxS : x ∈ S q := (hmS q x).2 ⟨hx, hxq⟩
    rw [hA] at h5
    simp only [Finset.mem_union, Finset.mem_filter, hxS, true_and, not_or, not_le] at h5
    have h6 := (hfd q hq x hx).trans (hbd q hq x (by linarith))
    obtain ⟨y, hy, hd⟩ := h4 q hq (f q x) ⟨hfL q hq x hx, by
      rw [Metric.mem_closedBall]
      have := dist_triangle_left (f q x) (c q) x
      linarith [h5.1]⟩ h5.2
    refine ⟨y, hy, ?_⟩
    have := dist_triangle x (f q x) y
    linarith

/-- The ring between two disks costs its points and sites. -/
theorem fits_ring {Y L U : Set ℝ²} (hY : Sep Y) (hL : Sep L) {c : ℝ²} {ρ H σ m : ℝ} (hρ : 1 / 2 ≤ ρ) (hρH : ρ ≤ H)
    (hU : Metric.closedBall c ρ ⊆ U) (h : Fits L Y U σ m) : Fits L Y (Metric.closedBall c H) σ (m + 4 * (H + ρ) * (H - ρ + 1)) := by
  classical
  have key : ∀ X : Set ℝ², Sep X → ∃ R : Finset ℝ², (R.card : ℝ) ≤ 4 * (H + ρ) * (H - ρ + 1) ∧
      ∀ x ∈ X, x ∈ Metric.closedBall c H → x ∉ R → x ∈ U := by
    intro X hX
    have hfin := hX.finite_inter (U := Metric.closedBall c H) Metric.isBounded_closedBall
    refine ⟨hfin.toFinset.filter (fun x => ρ ≤ dist x c), ?_, ?_⟩
    · refine ring_card (c := c) (hX.mono ?_) hρ hρH ?_
      · intro x hx
        exact ((Set.Finite.mem_toFinset hfin).1 (Finset.mem_filter.1 hx).1).1
      · intro x hx
        have h1 := Finset.mem_filter.1 hx
        exact ⟨h1.2, Metric.mem_closedBall.1 ((Set.Finite.mem_toFinset hfin).1 h1.1).2⟩
    · intro x hx hxH hxR
      refine hU ?_
      rw [Metric.mem_closedBall]
      by_contra h1
      exact hxR (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset hfin).2 ⟨hx, hxH⟩, (not_le.1 h1).le⟩)
  obtain ⟨B, B', h1, h2, h3, h4⟩ := h
  obtain ⟨R, hR, hR'⟩ := key Y hY
  obtain ⟨Q, hQ, hQ'⟩ := key L hL
  refine ⟨B ∪ R, B' ∪ Q, ?_, ?_, ?_, ?_⟩
  · have : ((B ∪ R).card : ℝ) ≤ B.card + R.card := by exact_mod_cast Finset.card_union_le _ _
    linarith
  · have : ((B' ∪ Q).card : ℝ) ≤ B'.card + Q.card := by exact_mod_cast Finset.card_union_le _ _
    linarith
  · rintro y ⟨hy, hyH⟩ hyB
    rw [Finset.mem_union, not_or] at hyB
    exact h3 y ⟨hy, hR' y hy hyH hyB.2⟩ hyB.1
  · rintro x ⟨hx, hxH⟩ hxB
    rw [Finset.mem_union, not_or] at hxB
    exact h4 x ⟨hx, hQ' x hx hxH hxB.2⟩ hxB.1

end

end E99Hoop.Lat
