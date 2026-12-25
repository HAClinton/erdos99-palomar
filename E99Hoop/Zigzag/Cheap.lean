module

public import E99Hoop.Zigzag.Defs
public import E99Hoop.Cut.Good
public import E99Hoop.Delaunay.Main
public import E99Hoop.Wall.FloorSet
public import E99Hoop.Price.CollarGrid

@[expose] public section

/-!
# Cheap windows exist: the upper half of (6.4) (Lean push HZIG, helper B)

`cheapWindow`: for every direction `α`, every tilt `t`, every `η ≥ 0` and every `ℓ ≥ 1` with `h ℓ ≥ 3` there is a window of excess at most `45 ℓ`.

The sites of `unitLattice 0 0` of level at least 1/2 and those of `unitLattice t 0` of level at most -1/2 are together 1-separated (`sep_seed`). A maximal 1-separated set
`Z` that holds them (`exists_saturated`) is within 1 of every point. At levels over 3/2 it has no other point than the sites of the upper lattice, and the like below. So both
lattices fit exactly, and a triangle with a corner of level over 9/2 or under -9/2 is a unit triangle (`exF_eq_zero`). The others lie in a rectangle of area
`9 ℓ + 36`, and their excess is less than their area.

Used from elsewhere: `exists_region`, `IsDelaunay.region`, `DTri.triangle_at_site`, `IsDelaunay.sum_triVol_sub` (push HDEL), `Floor.exists_site_lt` (push HWALL),
`Price.Col.volume_slab` (push HPRICE), the coordinates `lvl`, `pos` (push HCUT).
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Zigzag

noncomputable section

namespace Ch

/-- The sites that are kept: the upper lattice from level 1/2 on, the lower one up to level -1/2. -/
def seed (α t : ℝ) : Set ℝ² :=
  {p | p ∈ unitLattice 0 0 ∧ 1 / 2 ≤ lvl 0 α p} ∪ {q | q ∈ unitLattice t 0 ∧ lvl 0 α q ≤ -(1 / 2)}

theorem sep_seed (α t : ℝ) : Sep (seed α t) := by
  have key : ∀ p q : ℝ², 1 / 2 ≤ lvl 0 α p → lvl 0 α q ≤ -(1 / 2) → 1 ≤ dist p q := fun p q h1 h2 => by
    linarith [(abs_le.1 (abs_lvl_sub_le 0 α p q)).2]
  rintro p (⟨hp, hp'⟩ | ⟨hp, hp'⟩) q (⟨hq, hq'⟩ | ⟨hq, hq'⟩) hne
  · exact sep_unitLattice 0 0 p hp q hq hne
  · exact key p q hp' hq'
  · rw [dist_comm]
    exact key q p hq' hp'
  · exact sep_unitLattice t 0 p hp q hq hne

/-- **A 1-separated set lies in a saturated one**: a 1-separated set at distance less than 1 from every point. -/
theorem exists_saturated {S : Set ℝ²} (hS : Sep S) : ∃ Z : Set ℝ², S ⊆ Z ∧ Sep Z ∧ ∀ x : ℝ², ∃ y ∈ Z, dist x y < 1 := by
  obtain ⟨M, hSM, hM⟩ := zorn_subset_nonempty {Z : Set ℝ² | Sep Z} (by
    intro c hc hchain hne
    refine ⟨⋃₀ c, ?_, fun s hsc => Set.subset_sUnion_of_mem hsc⟩
    rintro p ⟨s, hsc, hps⟩ q ⟨t, htc, hqt⟩ hpq
    rcases hchain.total hsc htc with hst | hst
    · exact hc htc p (hst hps) q hqt hpq
    · exact hc hsc p hps q (hst hqt) hpq) S hS
  have hMs : Sep M := hM.prop
  refine ⟨M, hSM, hMs, fun x => ?_⟩
  by_contra hcon
  push Not at hcon
  have hins : Sep (insert x M) := by
    rintro p (rfl | hp) q (rfl | hq) hne
    · exact absurd rfl hne
    · exact hcon q hq
    · rw [dist_comm]
      exact hcon p hp
    · exact hMs p hp q hq hne
  have hx : x ∈ M := hM.le_of_ge hins (Set.subset_insert x M) (Set.mem_insert x M)
  have h1 := hcon x hx
  rw [dist_self] at h1
  linarith

/-- **A Delaunay triangle at a site is a unit triangle**, if the points near the site are exactly the sites near it. -/
theorem exF_eq_zero {Y T : Finset ℝ²} (hd : DTri Y T) (hA : AdmissibleF T) {θ : ℝ} {a : ℝ²} (haT : a ∈ T)
    (hsite : ∀ y ∈ Y, dist y a ≤ 3 → y ∈ unitLattice θ a) (hpt : ∀ x ∈ unitLattice θ a, dist x a ≤ 2 → x ∈ Y) : exF T = 0 := by
  have hm : Match Y θ a 0 :=
    ⟨by norm_num, fun y hy h => ⟨y, hsite y hy h, (dist_self y).le⟩, fun x hx h => ⟨x, hpt x hx h, (dist_self x).le⟩⟩
  obtain ⟨k, -, p, q, hT, hp, hq⟩ := hd.triangle_at_site hm (dist_self a).le haT hA
  have hp' := dist_le_zero.1 hp
  have hq' := dist_le_zero.1 hq
  have h1 : ori a p q = √3 / 2 := by
    rw [ori, hp', hq', nbr, nbr, add_sub_cancel_left, add_sub_cancel_left, cross_e_e, ← Real.sin_pi_div_three]
    congr 1
    push_cast
    ring
  rw [exF, hT.triVol_eq_ori, h1]
  ring

/-- Points of small level make a convex set. -/
theorem convex_level (α K : ℝ) : Convex ℝ {z : ℝ² | |lvl 0 α z| ≤ K} := by
  have hl : IsLinearMap ℝ fun z : ℝ² => (inner ℝ z (e (α + π / 2)) : ℝ) :=
    ⟨fun x y => inner_add_left _ _ _, fun c x => by rw [real_inner_smul_left, smul_eq_mul]⟩
  have h1 := (convex_halfSpace_ge hl (-K)).inter (convex_halfSpace_le hl K)
  have h2 : {z : ℝ² | |lvl 0 α z| ≤ K} = {w : ℝ² | -K ≤ (inner ℝ w (e (α + π / 2)) : ℝ)} ∩ {w | (inner ℝ w (e (α + π / 2)) : ℝ) ≤ K} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, lvl, sub_zero, abs_le]
  rw [h2]
  exact h1

theorem dist_zero_le (α : ℝ) (z : ℝ²) : dist z 0 ≤ |pos 0 α z| + |lvl 0 α z| := by
  have h := dist_sq_pos_lvl 0 α z 0
  have e1 : pos 0 α (0 : ℝ²) = 0 := by rw [pos, sub_self, inner_zero_left]
  have e2 : lvl 0 α (0 : ℝ²) = 0 := by rw [lvl, sub_self, inner_zero_left]
  rw [e1, e2, sub_zero, sub_zero, ← sq_abs (pos 0 α z), ← sq_abs (lvl 0 α z)] at h
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [h]
  nlinarith [mul_nonneg (abs_nonneg (pos 0 α z)) (abs_nonneg (lvl 0 α z))]

/-- Triangles near a stretch of the line have a total area of at most that of a rectangle. -/
theorem sum_exF_le {Y : Finset ℝ²} {𝒯 𝒢 : Finset (Finset ℝ²)} (hd : IsDelaunay Y 𝒯) (hG : 𝒢 ⊆ 𝒯) {α ℓ K : ℝ} (hℓ : 0 ≤ ℓ) (hK : 0 < K)
    (hA : ∀ T ∈ 𝒢, AdmissibleF T) (hc : ∀ T ∈ 𝒢, |pos 0 α (centroid T)| ≤ ℓ / 2) (hl : ∀ T ∈ 𝒢, ∀ v ∈ T, |lvl 0 α v| ≤ K) :
    ∑ T ∈ 𝒢, exF T ≤ 2 * K * (ℓ + 4) := by
  have h1 : ∑ T ∈ 𝒢, exF T ≤ ∑ T ∈ 𝒢, triVol T := Finset.sum_le_sum fun T _ => by
    rw [exF]
    linarith [Real.sqrt_nonneg 3]
  have hv := Price.Col.volume_slab 0 α (l := ℓ / 2 + 2) (a := -K) (c := K) (by linarith) (by linarith)
  have hfin : volume (slab 0 α (ℓ / 2 + 2) (-K) K) ≠ ⊤ := by
    intro h
    rw [Measure.real, h, ENNReal.toReal_top] at hv
    have : 0 < 2 * (ℓ / 2 + 2) * (K - -K) := by
      have : 0 < K - -K := by linarith
      positivity
    linarith
  have h2 : (⋃ T ∈ 𝒢, convexHull ℝ (T : Set ℝ²)) ⊆ slab 0 α (ℓ / 2 + 2) (-K) K := by
    intro z hz
    obtain ⟨T, hT, hzT⟩ := Set.mem_iUnion₂.1 hz
    have k1 : |lvl 0 α z| ≤ K := convexHull_min (fun v hv => hl T hT v (Finset.mem_coe.1 hv)) (convex_level α K) hzT
    have k2 := (hA T hT).dist_le_two_of_mem hzT (Cut.centroid_mem (hd.triple T (hG hT)).2.1)
    have k3 := abs_le.1 ((abs_pos_sub_le 0 α z (centroid T)).trans k2)
    have k4 := abs_le.1 (hc T hT)
    exact mem_slab.2 ⟨abs_le.2 ⟨by linarith [k3.1, k4.1], by linarith [k3.2, k4.2]⟩, abs_le.1 k1⟩
  have h3 : (volume (⋃ T ∈ 𝒢, convexHull ℝ (T : Set ℝ²))).toReal ≤ volume.real (slab 0 α (ℓ / 2 + 2) (-K) K) :=
    measureReal_mono h2 hfin
  rw [← hd.sum_triVol_sub hG, hv] at h3
  linarith

end Ch

open Ch in
/-- **Cheap windows exist** (the upper half of (6.4)): for every direction, every tilt and every length `ℓ ≥ 1` with `h ℓ ≥ L` there is a window, with both lattices exact on
the collars, that costs at most `C` per unit of length; `C` and `L` are absolute (45 and 3). -/
theorem cheapWindow : ∃ C L : ℝ, 0 ≤ C ∧ ∀ (α ℓ h η t : ℝ), 0 < h → 0 ≤ η → 1 ≤ ℓ → L ≤ h * ℓ →
    ∃ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)), IsWindow Y 𝒯 α ℓ h η t ∧ windowEx 𝒯 α ℓ h ≤ C * ℓ := by
  classical
  refine ⟨45, 3, by norm_num, fun α ℓ h η t hh hη hℓ hL => ?_⟩
  obtain ⟨Z, hSZ, hZ, hsat⟩ := exists_saturated (sep_seed α t)
  -- the points of `Z` off the middle are sites
  have up : ∀ z ∈ Z, 3 / 2 ≤ lvl 0 α z → z ∈ unitLattice 0 0 := by
    intro z hz h1
    obtain ⟨s, hs, hd⟩ := Floor.exists_site_lt 0 0 z
    have h2 := (abs_le.1 (abs_lvl_sub_le 0 α z s)).2
    rwa [hZ.eq_of_dist_lt hz (hSZ (Or.inl ⟨hs, by linarith⟩)) hd]
  have low : ∀ z ∈ Z, lvl 0 α z ≤ -(3 / 2) → z ∈ unitLattice t 0 := by
    intro z hz h1
    obtain ⟨s, hs, hd⟩ := Floor.exists_site_lt t 0 z
    have h2 := (abs_le.1 (abs_lvl_sub_le 0 α z s)).1
    rwa [hZ.eq_of_dist_lt hz (hSZ (Or.inr ⟨hs, by linarith⟩)) hd]
  -- the finite part
  set U := slab 0 α (ℓ / 2 + 10) (-(4 * h * ℓ) - 10) (4 * h * ℓ + 10) with hU
  set ρ : ℝ := ℓ / 2 + 10 + (4 * h * ℓ + 10) with hρ
  have hUb : U ⊆ Metric.closedBall 0 ρ := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := mem_slab.1 hz
    have h4 : |lvl 0 α z| ≤ 4 * h * ℓ + 10 := abs_le.2 ⟨by linarith, h3⟩
    exact Metric.mem_closedBall.2 ((dist_zero_le α z).trans (add_le_add h1 h4))
  have h0U : (0 : ℝ²) ∈ U := by
    refine mem_slab.2 ⟨?_, ?_, ?_⟩ <;> simp only [pos, lvl, sub_self, inner_zero_left, abs_zero] <;> nlinarith
  have hcov : ∀ z ∈ U, ∀ x : ℝ², dist x z ≤ 11 / 10 → ∃ y ∈ Z, dist x y ≤ 1 := fun _ _ x _ => by
    obtain ⟨y, hy, hd⟩ := hsat x
    exact ⟨y, hy, hd.le⟩
  have hR : ρ + 3 ≤ ρ + 4 := by linarith
  obtain ⟨Y, 𝒯, hY, hd⟩ := exists_region hZ ⟨0, h0U⟩ hUb hR hcov
  have hreg := hd.region hZ hUb hR hcov hY
  have hYZ : ∀ y ∈ Y, y ∈ Z := fun y hy => ((hY y).1 hy).1
  have hUY : ∀ z ∈ Z, z ∈ U → z ∈ Y := fun z hz hzU => (hY z).2 ⟨hz, by linarith [Metric.mem_closedBall.1 (hUb hzU)]⟩
  have hm0 : 0 ≤ η * h * ℓ ^ 2 := by positivity
  have hηℓ : 0 ≤ η / ℓ := by positivity
  refine ⟨Y, 𝒯, ⟨hZ.mono fun y hy => hYZ y (Finset.mem_coe.1 hy), hd, ⟨fun T hT hne => (hreg.2 T hT hne).1, fun z hz => ?_⟩, ?_, ?_⟩, ?_⟩
  · obtain ⟨T, hT, hzT⟩ := hreg.1 z hz
    exact Set.mem_iUnion₂.2 ⟨T, hT, hzT⟩
  · -- the upper lattice fits exactly
    refine ⟨0, 0, by rwa [tiltDist_self], ∅, ∅, by simpa using hm0, by simpa using hm0, fun y hy _ => ?_, fun x hx _ => ?_⟩
    · obtain ⟨-, h2, -⟩ := mem_slab.1 hy.2
      exact ⟨y, up y (hYZ y (Finset.mem_coe.1 hy.1)) (by linarith), by rwa [dist_self]⟩
    · obtain ⟨h1, h2, h3⟩ := mem_slab.1 hx.2
      refine ⟨x, Finset.mem_coe.2 (hUY x (hSZ (Or.inl ⟨hx.1, by linarith⟩)) (mem_slab.2 ⟨h1, by linarith, by linarith⟩)), by rwa [dist_self]⟩
  · -- the lower lattice fits exactly
    refine ⟨t, 0, by rwa [tiltDist_self], ∅, ∅, by simpa using hm0, by simpa using hm0, fun y hy _ => ?_, fun x hx _ => ?_⟩
    · obtain ⟨-, -, h3⟩ := mem_slab.1 hy.2
      exact ⟨y, low y (hYZ y (Finset.mem_coe.1 hy.1)) (by linarith), by rwa [dist_self]⟩
    · obtain ⟨h1, h2, h3⟩ := mem_slab.1 hx.2
      refine ⟨x, Finset.mem_coe.2 (hUY x (hSZ (Or.inr ⟨hx.1, by linarith⟩)) (mem_slab.2 ⟨h1, by linarith, by linarith⟩)), by rwa [dist_self]⟩
  -- the excess
  have hcU : ∀ T, centroid T ∈ slab 0 α (ℓ / 2) (-(4 * h * ℓ)) (4 * h * ℓ) → centroid T ∈ U := by
    intro T hT
    obtain ⟨h1, h2, h3⟩ := mem_slab.1 hT
    exact mem_slab.2 ⟨by linarith, by linarith, by linarith⟩
  have hadm : ∀ T ∈ 𝒯, centroid T ∈ slab 0 α (ℓ / 2) (-(4 * h * ℓ)) (4 * h * ℓ) → AdmissibleF T := fun T hT hc =>
    (hreg.2 T hT ⟨centroid T, Cut.centroid_mem (hd.triple T hT).2.1, hcU T hc⟩).1
  have zero : ∀ T ∈ 𝒯, centroid T ∈ slab 0 α (ℓ / 2) (-(4 * h * ℓ)) (4 * h * ℓ) → (¬ ∀ v ∈ T, |lvl 0 α v| ≤ 9 / 2) → exF T = 0 := by
    intro T hT hc hv
    push Not at hv
    obtain ⟨a, haT, ha⟩ := hv
    have hA := hadm T hT hc
    have haZ := hYZ a ((hd.triple T hT).1 haT)
    have h1 := hA.dist_le_two_of_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 haT)) (Cut.centroid_mem (hd.triple T hT).2.1)
    have h2 := Metric.mem_closedBall.1 (hUb (hcU T hc))
    have near : ∀ x : ℝ², dist x a ≤ 2 → dist x 0 ≤ ρ + 4 := fun x hx => by
      linarith [dist_triangle x a 0, dist_triangle a (centroid T) 0]
    rcases lt_abs.1 ha with h3 | h3
    · have haP := up a haZ (by linarith)
      refine exF_eq_zero (θ := 0) (hd.dtri hT) hA haT (fun y hy hya => ?_) (fun x hx hxa => ?_)
      · rw [unitLattice_eq_of_mem haP]
        exact up y (hYZ y hy) (by linarith [(abs_le.1 (abs_lvl_sub_le 0 α y a)).1])
      · rw [unitLattice_eq_of_mem haP] at hx
        exact (hY x).2 ⟨hSZ (Or.inl ⟨hx, by linarith [(abs_le.1 (abs_lvl_sub_le 0 α x a)).1]⟩), near x hxa⟩
    · have haP := low a haZ (by linarith)
      refine exF_eq_zero (θ := t) (hd.dtri hT) hA haT (fun y hy hya => ?_) (fun x hx hxa => ?_)
      · rw [unitLattice_eq_of_mem haP]
        exact low y (hYZ y hy) (by linarith [(abs_le.1 (abs_lvl_sub_le 0 α y a)).2])
      · rw [unitLattice_eq_of_mem haP] at hx
        exact (hY x).2 ⟨hSZ (Or.inr ⟨hx, by linarith [(abs_le.1 (abs_lvl_sub_le 0 α x a)).2]⟩), near x hxa⟩
  unfold windowEx exIn
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun T : Finset ℝ² => ∀ v ∈ T, |lvl 0 α v| ≤ 9 / 2),
    Finset.sum_eq_zero (s := Finset.filter (fun T : Finset ℝ² => ¬ ∀ v ∈ T, |lvl 0 α v| ≤ 9 / 2) _) fun T hT => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hT
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
      exact zero T h3 h4 h2, add_zero]
  refine (sum_exF_le hd (α := α) (ℓ := ℓ) (K := 9 / 2) ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) (by linarith) (by norm_num)
    (fun T hT => ?_) (fun T hT => ?_) (fun T hT => (Finset.mem_filter.1 hT).2)).trans (by linarith)
  · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hT).1
    exact hadm T h3 h4
  · exact (mem_slab.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hT).1).2).1

end

end Zigzag

end E99Hoop
