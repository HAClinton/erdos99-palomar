module

public import E99Hoop.Cut.Perturb

@[expose] public section

/-!
# The cut 4: part (d) of Lemma 3.9 at a good level (Lean push HCUT)

- `GoodLevel.cover`: near the line the column is covered by `𝒯⁺` and by the lattice triangles below the path, but for an area `C (σ ℓ + |B| + 1)`.
- `GoodLevel.below`: `𝒯⁺` meets the lattice triangles below the path in an area `C (σ ℓ + |B| + 1)` at most.
Both go through the same three cases: a point near `B`, a point near an end of the column, and a point of a triangle that is close to a lattice triangle.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

noncomputable section

namespace Cut

variable {Q : Cut} {Y B : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)}

open Classical in
/-- The triangles whose corners are all near the line and near the column. -/
def band (Q : Cut) (𝒯 : Finset (Finset ℝ²)) : Finset (Finset ℝ²) :=
  𝒯.filter fun T => ∀ t ∈ T, |Q.lv t - Q.c| ≤ 12 ∧ |Q.ps t| ≤ Q.ℓ / 2 + 2

theorem mem_band {T : Finset ℝ²} : T ∈ Q.band 𝒯 ↔ T ∈ 𝒯 ∧ ∀ t ∈ T, |Q.lv t - Q.c| ≤ 12 ∧ |Q.ps t| ≤ Q.ℓ / 2 + 2 := by
  classical
  exact Finset.mem_filter

/-- There are at most `1326 ℓ` of them. -/
theorem GoodLevel.card_band (h : Q.GoodLevel Y 𝒯 B) : ((Q.band 𝒯).card : ℝ) ≤ 1326 * Q.ℓ := by
  classical
  have h1 := h.del.card_le_two_mul (𝒮 := Q.band 𝒯) (fun T hT => (mem_band.1 hT).1)
    (V := Y.filter fun t => |Q.lv t - Q.c| ≤ 12 ∧ |Q.ps t| ≤ Q.ℓ / 2 + 2)
    fun T hT t ht => Finset.mem_filter.2 ⟨(h.del.triple T (mem_band.1 hT).1).1 ht, (mem_band.1 hT).2 t ht⟩
  have hl := h.len
  have h2 := card_sep_rect_le (S := Y.filter fun t => |Q.lv t - Q.c| ≤ 12 ∧ |Q.ps t| ≤ Q.ℓ / 2 + 2)
    (h.sep.mono (by exact_mod_cast Finset.filter_subset _ _)) Q.z₀ Q.φ (p₀ := 0) (l₀ := Q.c) (A := Q.ℓ / 2 + 2) (H := 12) (by linarith)
    (by norm_num) fun z hz => by
      obtain ⟨-, h3, h4⟩ := Finset.mem_filter.1 hz
      exact ⟨by rwa [sub_zero], h3⟩
  linarith

/-- The part of the triangles of the band outside the lattice triangles they are close to. -/
def slivers (Q : Cut) (𝒯 : Finset (Finset ℝ²)) : Set ℝ² := {z | ∃ T ∈ Q.band 𝒯, z ∈ hull T ∧ ∃ a k, Q.Close T a k ∧ z ∉ utri Q.θ a k}

/-- Two lattice triangles close to the same triangle are equal, so one choice serves. -/
theorem Close.unique {T : Finset ℝ²} {a b : ℝ²} {k l : ℕ} (hσ : Q.σ ≤ 1 / 100) (h : Q.Close T a k) (h' : Q.Close T b l) :
    utriSet Q.θ a k = utriSet Q.θ b l := by
  have key : ∀ {a b : ℝ²} {k l : ℕ}, Q.Close T a k → Q.Close T b l → utriSet Q.θ a k ⊆ utriSet Q.θ b l := by
    rintro a b k l ⟨ha, p, q, r, hT, h1, h2, h3⟩ ⟨hb, p', q', r', hT', h1', h2', h3'⟩
    have one : ∀ t ∈ T, ∀ x ∈ Q.lat, dist t x ≤ Q.σ → x ∈ utriSet Q.θ b l := by
      intro t ht x hx hd
      rcases hT'.mem_iff.1 ht with rfl | rfl | rfl
      · exact Or.inl (partner_unique hσ hx hb hd h1')
      · exact Or.inr (Or.inl (partner_unique hσ hx (lat_nbr hb l) hd h2'))
      · exact Or.inr (Or.inr (partner_unique hσ hx (lat_nbr hb (l + 1)) hd h3'))
    rintro x (rfl | rfl | rfl)
    · exact one p hT.ha _ ha h1
    · exact one q hT.hb _ (lat_nbr ha k) h2
    · exact one r hT.hc _ (lat_nbr ha (k + 1)) h3
  exact Set.Subset.antisymm (key h h') (key h' h)

theorem GoodLevel.volume_slivers (h : Q.GoodLevel Y 𝒯 B) : volume (Q.slivers 𝒯) ≤ ENNReal.ofReal (1326 * Q.ℓ * (288 * Q.σ)) := by
  classical
  have h1 : Q.slivers 𝒯 ⊆ ⋃ T ∈ Q.band 𝒯, {z | z ∈ hull T ∧ ∃ a k, Q.Close T a k ∧ z ∉ utri Q.θ a k} := by
    rintro z ⟨T, hT, hz⟩
    exact Set.mem_iUnion₂.2 ⟨T, hT, hz⟩
  have h0 := h.σ0
  refine (measure_mono h1).trans ((volume_biUnion_le _ _ (by positivity : 0 ≤ 288 * Q.σ) fun T _ => ?_).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h.card_band (by positivity))))
  by_cases hT : ∃ a k, Q.Close T a k
  · obtain ⟨a, k, hc⟩ := hT
    refine (measure_mono ?_).trans (hc.diff_le h.σ1)
    rintro z ⟨hz, b, l, hc', hn⟩
    refine ⟨hz, ?_⟩
    rwa [utri, show ({a, nbr Q.θ a k, nbr Q.θ a (k + 1)} : Set ℝ²) = utriSet Q.θ b l from hc.unique h.σ1 hc']
  · refine (measure_mono_null (t := ∅) ?_ measure_empty).le.trans (by positivity)
    rintro z ⟨-, a, k, hc, -⟩
    exact hT ⟨a, k, hc⟩

/-- **(d), first half.** -/
theorem GoodLevel.cover : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Cut) (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (B : Finset ℝ²), Q.GoodLevel Y 𝒯 B →
    (volume ({z ∈ Q.column | Q.c - 10 ≤ Q.lv z ∧ Q.lv z ≤ Q.c + 5} \ (Q.upSet 𝒯 ∪ Q.lowTri))).toReal ≤ C * (Q.σ * Q.ℓ + B.card + 1) := by
  refine ⟨400000, by norm_num, fun Q Y 𝒯 B h => ?_⟩
  have h0 := h.σ0
  have hl := h.len
  have hsub : {z ∈ Q.column | Q.c - 10 ≤ Q.lv z ∧ Q.lv z ≤ Q.c + 5} \ (Q.upSet 𝒯 ∪ Q.lowTri) ⊆
      Q.slivers 𝒯 ∪ ({z : ℝ² | ∃ b ∈ B, dist z b ≤ 4} ∪
        {z | Q.ℓ / 2 - 2 ≤ |Q.ps z| ∧ |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z ∧ Q.lv z ≤ Q.c + 5}) := by
    rintro z ⟨⟨hz, h1, h2⟩, hn⟩
    have hz' : |Q.ps z| ≤ Q.ℓ / 2 := hz
    have hslab : z ∈ slab Q.z₀ Q.φ (Q.ℓ / 2 + 10) (Q.c - 20) (Q.c + 20) := mem_slab.2 ⟨by linarith, by linarith, by linarith⟩
    obtain ⟨T, hT, hzT⟩ := Set.mem_iUnion₂.1 (h.clean.2 hslab)
    have hA := h.clean.1 T hT ⟨z, hzT, hslab⟩
    have h3 := (h.del.triple T hT).2.1
    by_cases hc : centroid T ∈ Q.column
    swap
    · exact Or.inr (Or.inr ⟨(far_end hA h3 hc hzT hz').1, hz', h1, h2⟩)
    have hcor : ∀ t ∈ T, |Q.lv t - Q.c| ≤ 12 ∧ |Q.ps t| ≤ Q.ℓ / 2 + 2 := by
      intro t ht
      have ht' := subset_convexHull ℝ _ (Finset.mem_coe.2 ht)
      have k1 := (lv_sub_le (Q := Q) t z).trans (hA.dist_le_two_of_mem ht' hzT)
      have k2 := (lv_sub_le (Q := Q) z t).trans (hA.dist_le_two_of_mem hzT ht')
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, ps_corner hA h3 hc ht⟩
    obtain ⟨t, ht⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
    rcases h.tri_near hT ht (hcor t ht).1 (by linarith [(hcor t ht).2]) with ⟨a, k, hcl⟩ | ⟨b, hb, hd⟩
    · refine Or.inl ⟨T, mem_band.2 ⟨hT, hcor⟩, hzT, a, k, hcl, fun hzu => ?_⟩
      by_cases hab : ∃ t ∈ T, Q.Above t
      · exact hn (Or.inl (Set.mem_iUnion₂.2 ⟨T, mem_up.2 ⟨hT, hA, hc, hab⟩, hzT⟩))
      · rw [hcl.above h.σ1, not_not] at hab
        exact hn (Or.inr ⟨a, hcl.1, k, hab.1, hab.2.1, hab.2.2, hzu⟩)
    · refine Or.inr (Or.inl ⟨b, hb, ?_⟩)
      have := hA.dist_le_two_of_mem hzT (subset_convexHull ℝ _ (Finset.mem_coe.2 ht))
      linarith [dist_triangle z t b]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add h.volume_slivers ((measure_union_le _ _).trans (add_le_add (volume_near_le B) (ends_area (by linarith))))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by linarith), ← ENNReal.ofReal_add (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) B.card])]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : 0 ≤ Q.σ * Q.ℓ := by positivity
  have h6 : (0 : ℝ) ≤ B.card := by positivity
  nlinarith

/-- **(d), second half.** -/
theorem GoodLevel.below : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Cut) (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (B : Finset ℝ²), Q.GoodLevel Y 𝒯 B →
    (volume (Q.upSet 𝒯 ∩ Q.lowTri)).toReal ≤ C * (Q.σ * Q.ℓ + B.card + 1) := by
  refine ⟨400000, by norm_num, fun Q Y 𝒯 B h => ?_⟩
  have h0 := h.σ0
  have hl := h.len
  -- overlaps of different lattice triangles
  set N : Set ℝ² := ⋃ a ∈ Q.lat, ⋃ k : ℕ, ⋃ b ∈ Q.lat, ⋃ l : ℕ, ⋃ _ : utriSet Q.θ a k ≠ utriSet Q.θ b l, utri Q.θ a k ∩ utri Q.θ b l with hN
  have hN0 : volume N = 0 := by
    have hcount := countable_unitLattice Q.θ Q.o
    refine (measure_biUnion_null_iff hcount).2 fun a ha => measure_iUnion_null fun k => (measure_biUnion_null_iff hcount).2 fun b hb =>
      measure_iUnion_null fun l => measure_iUnion_null fun hne => ?_
    exact aedisjoint_utri ha hb hne
  have hsub : Q.upSet 𝒯 ∩ Q.lowTri ⊆ Q.slivers 𝒯 ∪ ({z : ℝ² | ∃ b ∈ B, dist z b ≤ 4} ∪ N) := by
    rintro z ⟨hz, b, hb, l, l1, l2, l3, hzl⟩
    obtain ⟨T, hTu, hzT⟩ := Set.mem_iUnion₂.1 hz
    obtain ⟨hT, hA, hc, hab⟩ := mem_up.1 hTu
    have h3 := (h.del.triple T hT).2.1
    obtain ⟨p, hp, hpa⟩ := hab
    -- the point `z` is at most at level `c`, the corner `p` nearly above `c`
    have hzc : Q.lv z ≤ Q.c + 1 := by
      have := (lv_sub_le (Q := Q) z b).trans (dist_le_of_mem_utri (show z ∈ utri Q.θ b l from hzl))
      linarith
    have hpc := hpa.lv_gt h.σ1
    have hcor : ∀ t ∈ T, |Q.lv t - Q.c| ≤ 12 ∧ |Q.ps t| ≤ Q.ℓ / 2 + 2 := by
      intro t ht
      have ht' := subset_convexHull ℝ _ (Finset.mem_coe.2 ht)
      have k1 := (lv_sub_le (Q := Q) t z).trans (hA.dist_le_two_of_mem ht' hzT)
      have k2 := (lv_sub_le (Q := Q) p t).trans (hA.dist_le_two hp ht)
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, ps_corner hA h3 hc ht⟩
    rcases h.tri_near hT hp (hcor p hp).1 (by linarith [(hcor p hp).2]) with ⟨a, k, hcl⟩ | ⟨b', hb', hd⟩
    · by_cases hzu : z ∈ utri Q.θ a k
      · refine Or.inr (Or.inr ?_)
        have hne : utriSet Q.θ a k ≠ utriSet Q.θ b l := by
          intro heq
          refine (hcl.above h.σ1).1 ⟨p, hp, hpa⟩ ?_
          have low : ∀ x ∈ utriSet Q.θ a k, Q.lv x ≤ Q.c := by
            intro x hx
            rw [heq] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          exact ⟨low _ (Or.inl rfl), low _ (Or.inr (Or.inl rfl)), low _ (Or.inr (Or.inr rfl))⟩
        simp only [hN, Set.mem_iUnion]
        exact ⟨a, hcl.1, k, b, hb, l, hne, hzu, hzl⟩
      · exact Or.inl ⟨T, mem_band.2 ⟨hT, hcor⟩, hzT, a, k, hcl, hzu⟩
    · refine Or.inr (Or.inl ⟨b', hb', ?_⟩)
      have := hA.dist_le_two_of_mem hzT (subset_convexHull ℝ _ (Finset.mem_coe.2 hp))
      linarith [dist_triangle z p b']
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add h.volume_slivers ((measure_union_le _ _).trans (add_le_add (volume_near_le B) hN0.le))).trans ?_
  rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : 0 ≤ Q.σ * Q.ℓ := by positivity
  have h6 : (0 : ℝ) ≤ B.card := by positivity
  nlinarith

end Cut

end

end E99Hoop
