module

public import E99Hoop.Lattice.Net

@[expose] public section

/-!
# One lattice on a clean disk: sums of local excesses, and a centre that is good at all scales (Lean push HD2, task G)

- `exMeet_eq`: the excess of the triangles that meet a set, as a sum over all triangles.
- `sum_exMeet_le`: if every triangle meets at most `N` of finitely many sets inside a clean set, their excesses add up to at most `N` times that of the clean set.
- `sumLocEx : SumLocEx`: a triangle meets the 60-disks of at most `125²` nodes.
- `goodCentre : GoodCentre`: a clean disk of radius `H` with excess at most `ϑH`, `ϑ ≤ η/1000`, has a point `x` within `H/20` of its centre with excess at most `ηt`
  on every disk `B(x, t)`, `1 ≤ t ≤ 9H/10` (Vitali's covering lemma on the net of nodes).
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Lat

noncomputable section

/- ### The excess of the triangles that meet a set -/

open Classical in
theorem exMeet_eq (𝒯 : Finset (Finset ℝ²)) (U : Set ℝ²) : exMeet 𝒯 U = ∑ T ∈ 𝒯, if (hull T ∩ U).Nonempty then exF T else 0 := by
  rw [exMeet, Finset.sum_filter]

open Classical in
/-- If every triangle meets at most `N` of the sets `V i ⊆ U`, their excesses add up to at most `N` times that of the clean set `U`. -/
theorem sum_exMeet_le {ι : Type*} {𝒯 : Finset (Finset ℝ²)} {U : Set ℝ²} (h : CleanOn 𝒯 U) (s : Finset ι) (V : ι → Set ℝ²) (hV : ∀ i ∈ s, V i ⊆ U)
    {N : ℝ} (hN : ∀ T ∈ 𝒯, AdmissibleF T → ((s.filter fun i => (hull T ∩ V i).Nonempty).card : ℝ) ≤ N) :
    ∑ i ∈ s, exMeet 𝒯 (V i) ≤ N * exMeet 𝒯 U := by
  simp only [exMeet_eq]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun T hT => ?_
  by_cases h1 : (hull T ∩ U).Nonempty
  · have hA := h.1 T hT h1
    rw [if_pos h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hN T hT hA) hA.exF_nonneg
  · rw [if_neg h1, mul_zero]
    refine (Finset.sum_eq_zero fun i hi => if_neg fun h2 => h1 ?_).le
    exact h2.mono (Set.inter_subset_inter_right _ (hV i hi))

/- ### The local excesses at the nodes -/

/-- **The local excesses add up.** -/
theorem sumLocEx : SumLocEx := by
  classical
  refine ⟨125 ^ 2, by norm_num, ?_⟩
  intro Y 𝒯 x θ D hD _ hcl
  refine sum_exMeet_le hcl (HX D) (fun n => Metric.closedBall (nd θ x n) 60) ?_ ?_
  · intro n hn
    refine Metric.closedBall_subset_closedBall' ?_
    have h1 := dist_nd_le_hN θ x n
    have h2 := mem_HX.1 hn
    linarith
  · intro T _ hA
    rcases ((HX D).filter fun n => (hull T ∩ Metric.closedBall (nd θ x n) 60).Nonempty).eq_empty_or_nonempty with h0 | ⟨n₀, hn₀⟩
    · rw [h0]
      norm_num
    obtain ⟨q, hq, -⟩ := (Finset.mem_filter.1 hn₀).2
    rw [← Finset.card_image_of_injective _ (nd_injective θ x)]
    have h := card_le_of_sep (sep_image_nd θ x ((HX D).filter fun n => (hull T ∩ Metric.closedBall (nd θ x n) 60).Nonempty)) (z := q) (ρ := 62)
      (by norm_num) (by
        intro p hp
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨w, hw, hwn⟩ := (Finset.mem_filter.1 hn).2
        have h1 := hA.dist_le_two_of_mem hw hq
        have h2 := Metric.mem_closedBall.1 hwn
        linarith [dist_triangle_left (nd θ x n) q w])
    norm_num at h ⊢
    exact h

/- ### A centre that is good at all scales -/

/-- **A good centre.** -/
theorem goodCentre : GoodCentre := by
  classical
  refine ⟨1 / 1000, by norm_num, 1, ?_⟩
  intro Y 𝒯 c H η ϑ hH hη hϑ hϑη _ hcl hex
  by_contra hcon
  push Not at hcon
  choose! t ht1 ht2 ht3 using hcon
  -- the finite net of centres
  set S := net 0 c (H / 12) with hS
  have hSc : ∀ a ∈ S, dist a c ≤ H / 20 := by
    intro a ha
    have := (netFacts 0 c (H / 12)).2.2.1 a ha
    linarith
  have hsub : ∀ a ∈ S, Metric.closedBall a (t a) ⊆ Metric.closedBall c H := by
    intro a ha
    refine Metric.closedBall_subset_closedBall' ?_
    linarith [hSc a ha, ht2 a (hSc a ha)]
  obtain ⟨u, huS, hdis, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall (S : Set ℝ²) (fun a => a) (fun a => t a + 2) (H + 2)
    (fun a ha => by linarith [ht2 a (hSc a (Finset.mem_coe.1 ha))]) 5 (by norm_num)
  have hufin : u.Finite := S.finite_toSet.subset huS
  set V := hufin.toFinset with hV
  have hVS : ∀ a ∈ V, a ∈ S := fun a ha => Finset.mem_coe.1 (huS (hufin.mem_toFinset.1 ha))
  -- each triangle meets at most one of the chosen disks
  have h1 := sum_exMeet_le hcl V (fun a => Metric.closedBall a (t a)) (fun a ha => hsub a (hVS a ha)) (N := 1) (by
    intro T _ hA
    have : (V.filter fun a => (hull T ∩ Metric.closedBall a (t a)).Nonempty).card ≤ 1 := by
      refine Finset.card_le_one.2 ?_
      intro a ha b hb
      obtain ⟨haV, p, hp, hpa⟩ := Finset.mem_filter.1 ha
      obtain ⟨hbV, q, hq, hqb⟩ := Finset.mem_filter.1 hb
      by_contra hne
      have hd := hdis (hufin.mem_toFinset.1 haV) (hufin.mem_toFinset.1 hbV) hne
      have h2 := hA.dist_le_two_of_mem hp hq
      rw [Metric.mem_closedBall] at hpa hqb
      have k1 : p ∈ Metric.closedBall a (t a + 2) := Metric.mem_closedBall.2 (by linarith)
      have k2 : p ∈ Metric.closedBall b (t b + 2) := Metric.mem_closedBall.2 (by linarith [dist_triangle p q b])
      exact Set.disjoint_left.1 hd k1 k2
    exact_mod_cast this)
  -- the radii add up to at most `H/1000`
  have h2 : η * ∑ a ∈ V, t a ≤ η * (H / 1000) := by
    calc η * ∑ a ∈ V, t a = ∑ a ∈ V, η * t a := by rw [Finset.mul_sum]
      _ ≤ ∑ a ∈ V, exMeet 𝒯 (Metric.closedBall a (t a)) := Finset.sum_le_sum fun a ha => (ht3 a (hSc a (hVS a ha))).le
      _ ≤ 1 * exMeet 𝒯 (Metric.closedBall c H) := h1
      _ ≤ ϑ * H := by rw [one_mul]; exact hex
      _ ≤ 1 / 1000 * η * H := mul_le_mul_of_nonneg_right hϑη (by linarith)
      _ = η * (H / 1000) := by ring
  have h3 : ∑ a ∈ V, t a ≤ H / 1000 := le_of_mul_le_mul_left h2 hη
  have ht0 : ∀ a ∈ V, 0 ≤ t a := fun a ha => by linarith [ht1 a (hSc a (hVS a ha))]
  -- the enlarged disks hold the whole net
  have h4 : S ⊆ V.biUnion fun b => S.filter fun a => dist a b ≤ 15 * t b := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := hcov a (Finset.mem_coe.2 ha)
    have hbV : b ∈ V := hufin.mem_toFinset.2 hb
    refine Finset.mem_biUnion.2 ⟨b, hbV, Finset.mem_filter.2 ⟨ha, ?_⟩⟩
    have h5 := Metric.mem_closedBall.1 (hab (Metric.mem_closedBall_self (by linarith [ht1 a (hSc a ha)])))
    linarith [ht1 b (hSc b (hVS b hbV))]
  have h5 : (S.card : ℝ) ≤ ∑ b ∈ V, 961 * t b ^ 2 := by
    calc (S.card : ℝ) ≤ ((V.biUnion fun b => S.filter fun a => dist a b ≤ 15 * t b).card : ℝ) := by exact_mod_cast Finset.card_le_card h4
      _ ≤ ∑ b ∈ V, ((S.filter fun a => dist a b ≤ 15 * t b).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ b ∈ V, 961 * t b ^ 2 := by
        refine Finset.sum_le_sum fun b hb => ?_
        have hb1 := ht1 b (hSc b (hVS b hb))
        have h6 := card_le_of_sep (s := S.filter fun a => dist a b ≤ 15 * t b) (z := b) (ρ := 15 * t b)
          ((sep_net 0 c (H / 12)).mono (by exact_mod_cast Finset.filter_subset _ S)) (by linarith)
          (fun p hp => (Finset.mem_filter.1 hp).2)
        nlinarith
  have h6 : ∑ b ∈ V, t b ^ 2 ≤ (∑ b ∈ V, t b) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg ht0
  have h7 : (∑ b ∈ V, t b) ^ 2 ≤ (H / 1000) ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg ht0) h3 2
  have h8 := le_card_HX (r := H / 12) (by linarith)
  rw [← card_net 0 c (H / 12), ← hS] at h8
  rw [← Finset.mul_sum] at h5
  nlinarith

end

end E99Hoop.Lat
