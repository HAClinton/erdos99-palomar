module

public import E99Hoop.Slim.S12.Statements
public import E99Hoop.Zigzag.Cheap

@[expose] public section

/-!
# A finite window from a wall with a row
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Slim.S12

namespace Wi

/-- A point of a wall with a row is at distance at least 1 from the sites of the row's lattice above it. -/
theorem one_le_dist {X : Set ℝ²} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) (hr : HasRow X) {p q : ℝ²} (hp : p ∈ X) (hq : q ∈ unitLattice 0 0) (hq1 : 0 < q 1) :
    1 ≤ dist p q := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h30 : 0 < √3 := by positivity
  have hp1 := hy p hp
  by_cases hpL : p ∈ unitLattice 0 0
  · exact sep_unitLattice 0 0 p hpL q hq (by rintro rfl; linarith)
  obtain ⟨a, b, rfl⟩ := hq
  have far : ∀ m : ℤ, 1 ≤ (p 0 - m) ^ 2 + p 1 ^ 2 := fun m => by
    have h1 := hs p hp _ (hr m) (by rintro rfl; exact hpL ⟨m, 0, by apply ext2 <;> simp⟩)
    have h2 := dist_sq_eq p !₂[(m : ℝ), 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero] at h2
    nlinarith
  rw [← one_le_sq_iff₀ dist_nonneg, dist_sq_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, e_zero_coord, e_one_coord, smul_eq_mul, zero_add, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_three,
    Real.sin_pi_div_three, mul_one, mul_zero] at hq1 ⊢
  have hb : 0 < b := by exact_mod_cast pos_of_mul_pos_left hq1 (by positivity)
  rcases (show 1 ≤ b by omega).eq_or_lt with rfl | hb2
  · have h1 := far a
    have h2 := far (a + 1)
    push_cast at h2 ⊢
    nlinarith [mul_nonneg h30.le (neg_nonneg.2 hp1)]
  · have hb3 : (2 : ℝ) ≤ b := by exact_mod_cast hb2
    nlinarith [sq_nonneg (p 0 - (a + b * (1 / 2))), mul_le_mul_of_nonneg_right hb3 h30.le]

end Wi

open Zigzag.Ch in
/-- **A finite window from a wall with a row**, from the count of the skin. -/
theorem wallWindow_of (h : SkinCount) : WallWindow := by
  classical
  obtain ⟨C, hC, h⟩ := h
  intro τ c o X hr hX δ κ B M hδ hκ hκB
  obtain ⟨T, K, s, N, hT, hK, hN, hMK, hMN, hwall, hcost⟩ := hX (δ / 2) (by linarith) (1 + |M| + 21 / κ + 4 * C / δ)
  obtain ⟨hs, hy, hl⟩ := id hwall
  have a1 := abs_nonneg M
  have a2 : 0 < 21 / κ := by positivity
  have a3 : 0 ≤ 4 * C / δ := by positivity
  have big : ∀ x, 0 ≤ x → x ≤ 1 + |M| + 21 / κ + 4 * C / δ → x * (T + K + 1) ≤ N := fun x _ hx =>
    (mul_le_mul_of_nonneg_right hx (by linarith)).trans hMN
  have hNM : M ≤ N := by nlinarith [big (1 + |M|) (by linarith) (by linarith), le_abs_self M]
  have hK1 : 1 ≤ K := by linarith
  have hN1 : 1 ≤ N := by linarith [big 1 zero_le_one (by linarith)]
  have hκN : T + K + 20 ≤ κ * N := by
    have h1 := mul_le_mul_of_nonneg_left (big (21 / κ) a2.le (by linarith)) hκ.le
    rw [← mul_assoc, mul_div_cancel₀ _ hκ.ne'] at h1
    linarith
  have hBN : κ * N ≤ B * N := mul_le_mul_of_nonneg_right hκB hN.le
  have herr : C * (N / K + T + K + 1) ≤ δ / 2 * N := by
    have h1 := mul_le_mul_of_nonneg_left (big (4 * C / δ) a3 (by linarith)) hδ.le
    have h2 : C * (N / K) ≤ δ / 4 * N := by
      rw [← mul_div_assoc, div_le_iff₀ hK]
      have := mul_le_mul_of_nonneg_left (by linarith : 4 * C / δ ≤ K) hδ.le
      rw [mul_div_cancel₀ _ hδ.ne'] at this
      nlinarith
    rw [← mul_assoc, mul_div_cancel₀ _ hδ.ne'] at h1
    linarith
  obtain ⟨Z, hSZ, hZ, hsat⟩ := exists_saturated (S := X ∪ {p | p ∈ unitLattice 0 0 ∧ 0 < p 1}) (by
    rintro p (hp | ⟨hp, hp1⟩) q (hq | ⟨hq, hq1⟩) hne
    · exact hs p hp q hq hne
    · exact Wi.one_le_dist hs hy hr hp hq hq1
    · rw [dist_comm]
      exact Wi.one_le_dist hs hy hr hq hp hp1
    · exact sep_unitLattice 0 0 p hp q hq hne)
  have ht : ∀ x y : ℝ², |x 1 - y 1| ≤ dist x y := fun x y => by simpa [Price.lvl_eq] using abs_lvl_sub_le 0 0 x y
  have up : ∀ z ∈ Z, 1 ≤ z 1 → z ∈ unitLattice 0 0 := fun z hz h1 => by
    obtain ⟨q, hq, hd⟩ := Floor.exists_site_lt 0 0 z
    rwa [hZ.eq_of_dist_lt hz (hSZ (Or.inr ⟨hq, by linarith [(abs_le.1 (ht z q)).2]⟩)) hd]
  have low : ∀ z ∈ Z, z 1 < -(T + 1) → z ∈ unitLattice τ o := fun z hz h1 => by
    obtain ⟨q, hq, hd⟩ := Floor.exists_site_lt τ o z
    rwa [hZ.eq_of_dist_lt hz (hSZ (Or.inl ((hl q (by linarith [(abs_le.1 (ht z q)).1])).2 hq))) hd]
  set z₀ : ℝ² := !₂[s + N / 2, 0] with hz₀
  have z0 : z₀ 0 = s + N / 2 := by simp [hz₀]
  have z1 : z₀ 1 = 0 := by simp [hz₀]
  have mem : ∀ {z : ℝ²} {l a c : ℝ}, z ∈ slab z₀ 0 l a c ↔ |z 0 - (s + N / 2)| ≤ l ∧ a ≤ z 1 ∧ z 1 ≤ c := by
    intro z l a c
    simp [mem_slab, Price.pos_eq, Price.lvl_eq, z0, z1]
  set U := slab z₀ 0 (N / 2 + 20) (-(B * N) - 20) (B * N + 20) with hU
  set ρ : ℝ := N / 2 + 20 + (B * N + 20) with hρ
  have hUb : U ⊆ Metric.closedBall z₀ ρ := fun z hz => by
    obtain ⟨h1, h2, h3⟩ := mem.1 hz
    have h4 := Price.dist_le_pos_lvl z₀ 0 z z₀
    simp only [Price.pos_eq, Price.lvl_eq, z0, z1, sub_self, neg_zero, add_zero, sub_zero, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_add] at h4
    exact Metric.mem_closedBall.2 (h4.trans (add_le_add h1 (abs_le.2 ⟨by linarith, h3⟩)))
  have hcov : ∀ z ∈ U, ∀ x : ℝ², dist x z ≤ 11 / 10 → ∃ y ∈ Z, dist x y ≤ 1 := fun _ _ x _ => (hsat x).imp fun _ h => ⟨h.1, h.2.le⟩
  have hR : ρ + 3 ≤ ρ + 4 := by linarith
  obtain ⟨Y, 𝒯, hY, hd⟩ := exists_region hZ ⟨z₀, mem.2 ⟨by rw [z0, sub_self, abs_zero]; linarith, by linarith, by linarith⟩⟩ hUb hR hcov
  have hreg := hd.region hZ hUb hR hcov hY
  have hYZ : ∀ y ∈ Y, y ∈ Z := fun y hy => ((hY y).1 hy).1
  have hUY : ∀ z ∈ Z, z ∈ U → z ∈ Y := fun z hz hzU => (hY z).2 ⟨hz, by linarith [Metric.mem_closedBall.1 (hUb hzU)]⟩
  have hcl : CleanOn 𝒯 U := ⟨fun T hT hne => (hreg.2 T hT hne).1, fun z hz => by simpa using hreg.1 z hz⟩
  have hsY : Sep (Y : Set ℝ²) := hZ.mono fun y hy => hYZ y (Finset.mem_coe.1 hy)
  have zero : ∀ S ∈ 𝒯, centroid S ∈ slab z₀ 0 (N / 2) (-(B * N)) (B * N) → (8 < centroid S 1 ∨ centroid S 1 < -(T + 8)) → exF S = 0 := by
    intro S hS hc hv
    have hc' := Price.centroid_mem_hull (hd.triple S hS).2.1
    have hcU : centroid S ∈ U := Price.slab_mono (by linarith) (by linarith) (by linarith) hc
    have hA := (hreg.2 S hS ⟨_, hc', hcU⟩).1
    obtain ⟨a, haS⟩ : S.Nonempty := Finset.card_pos.1 (by rw [(hd.triple S hS).2.1]; norm_num)
    have haZ := hYZ a ((hd.triple S hS).1 haS)
    have h1 := hA.dist_le_two_of_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 haS)) hc'
    have h2 := Metric.mem_closedBall.1 (hUb hcU)
    have h3 := abs_le.1 ((ht a _).trans h1)
    have near : ∀ x : ℝ², dist x a ≤ 2 → dist x z₀ ≤ ρ + 4 := fun x hx => by linarith [dist_triangle x a z₀, dist_triangle a (centroid S) z₀]
    rcases hv with hv | hv
    · have haP := up a haZ (by linarith)
      refine exF_eq_zero (θ := 0) (hd.dtri hS) hA haS (fun y hy hya => ?_) (fun x hx hxa => ?_) <;> rw [unitLattice_eq_of_mem haP] at *
      · exact up y (hYZ y hy) (by linarith [(abs_le.1 (ht y a)).1])
      · exact (hY x).2 ⟨hSZ (Or.inr ⟨hx, by linarith [(abs_le.1 (ht x a)).1]⟩), near x hxa⟩
    · have haP := low a haZ (by linarith)
      refine exF_eq_zero (θ := τ) (hd.dtri hS) hA haS (fun y hy hya => ?_) (fun x hx hxa => ?_) <;> rw [unitLattice_eq_of_mem haP] at *
      · exact low y (hYZ y hy) (by linarith [(abs_le.1 (ht y a)).2])
      · exact (hY x).2 ⟨hSZ (Or.inl ((hl x (by linarith [(abs_le.1 (ht x a)).2])).2 hx)), near x hxa⟩
  refine ⟨Y, 𝒯, z₀, N, hNM, hN1, hsY, hd, hcl.hp_mono (Price.slab_mono (by linarith) (by linarith) (by linarith)), fun y hy => ?_, fun y hy => ?_,
    fun S hS hc hv => zero S hS hc ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := mem.1 hy
    exact ⟨fun h => up y (hYZ y h) (by linarith), fun h => hUY y (hSZ (Or.inr ⟨h, by linarith⟩)) (mem.2 ⟨by linarith, by linarith, by linarith⟩)⟩
  · obtain ⟨h1, h2, h3⟩ := mem.1 hy
    exact ⟨fun h => low y (hYZ y h) (by linarith), fun h => hUY y (hSZ (Or.inl ((hl y (by linarith)).2 h))) (mem.2 ⟨by linarith, by linarith, by linarith⟩)⟩
  · have e1 : lvl z₀ 0 (centroid S) = centroid S 1 := by simp [Price.lvl_eq, z1]
    rw [e1] at hv
    exact (le_abs'.1 hv).symm.imp (fun h => by linarith) fun h => by linarith
  have key := h τ o X Y 𝒯 T K s N hT hK1 hN1 hwall hsY hd (hcl.hp_mono fun z hz => ?_) fun p h1 h2 h3 h4 => ⟨fun hp => ?_, fun hp h5 => ?_, fun hp h5 => ?_⟩
  · refine (Finset.sum_subset (fun S hS => ?_) fun S hS hS' => ?_).symm.trans_le (key.trans (by linarith))
    · simp only [Finset.mem_filter, Set.mem_ofPred_eq] at hS
      obtain ⟨h0, ⟨h1, h2⟩, h3, h4⟩ := hS
      exact Finset.mem_filter.2 ⟨h0, mem.2 ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩
    · obtain ⟨h0, h1⟩ := Finset.mem_filter.1 hS
      refine zero S h0 h1 (by_contra fun hcon => ?_)
      rw [not_or, not_lt, not_lt] at hcon
      have h2 := abs_le.1 (mem.1 h1).1
      simp only [Finset.mem_filter, Set.mem_ofPred_eq] at hS'
      exact hS' ⟨h0, ⟨by linarith, by linarith⟩, hcon.2, hcon.1⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    exact mem.2 ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · exact hUY p (hSZ hp) (mem.2 ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
  · exact low p (hYZ p hp) (by linarith)
  · exact up p (hYZ p hp) (by linarith)

end E99Hoop.Slim.S12
