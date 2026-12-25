module

public import E99Hoop.Slim.S12.Statements
public import E99Hoop.Zigzag.Main

@[expose] public section

/-!
# A flat stretch of the rim, laid under the half lattice

`rimFlat : RimFlat`. The points above a cut in the lattice under the rim are a `Zigzag.Piece`. Below it is a copy as in `Zigzag/Copy.lean`; above, the points of the rim
lie `δ` under the gaps of a row of the half lattice: the sites over that row are kept, the upper halves of its tiles are lost, and the points of the rim pay for them.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop.Slim.S12

open Zigzag Zigzag.Cp

noncomputable section

namespace Rf

theorem ps0 (v z : ℝ²) : pos v 0 z = z 0 - v 0 := by simp [Price.pos_eq]
theorem lv0 (v z : ℝ²) : lvl v 0 z = z 1 - v 1 := by simp [Price.lvl_eq]
theorem ps1 (z : ℝ²) : pos 0 0 z = z 0 := by simp [ps0]
theorem lv1 (z : ℝ²) : lvl 0 0 z = z 1 := by simp [lv0]

theorem ints (x₀ : ℝ) {L : ℝ} (hL : 0 ≤ L) : ∃ J : Finset ℤ, (∀ j, j ∈ J ↔ |j + x₀| ≤ L) ∧ 2 * L - 1 ≤ J.card ∧ J.card ≤ 2 * L + 1 := by
  refine ⟨Finset.Icc ⌈-L - x₀⌉ ⌊L - x₀⌋, fun j => ?_, ?_⟩
  · rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le, sub_le_iff_le_add, le_sub_iff_add_le]
  · have h1 := Int.ceil_lt_add_one (-L - x₀)
    have h2 := Int.le_ceil (-L - x₀)
    have h3 := Int.floor_le (L - x₀)
    have h4 := Int.lt_floor_add_one (L - x₀)
    have h5 : ⌈-L - x₀⌉ < ⌊L - x₀⌋ + 2 := by
      rw [← Int.cast_lt (R := ℝ)]
      push_cast
      linarith
    have h6 := congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg (show 0 ≤ ⌊L - x₀⌋ + 1 - ⌈-L - x₀⌉ by omega))
    rw [Int.cast_natCast] at h6
    push_cast at h6
    rw [Int.card_Icc, h6]
    constructor <;> linarith

/-- The upper half of a tile. -/
theorem top_tile {P : Set ℝ²} (hP : Exchange.Tile 0 P) (p : ℝ²) : volume {z | z - p ∈ P ∧ p 1 < z 1} ≤ ENNReal.ofReal (√3 / 4) := by
  refine (measure_mono (t := (fun z => p - z) ⁻¹' (Exchange.cellAt P 0 ∩ Wc.low)) fun z hz =>
    ⟨by simpa [Exchange.cellAt] using hP.symm _ hz.1, by simpa [Wc.low] using hz.2⟩).trans ?_
  rw [(Measure.measurePreserving_sub_left volume p).measure_preimage ((hP.measurableSet_cellAt 0).inter Wc.measurableSet_low).nullMeasurableSet]
  exact (ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top (Wc.cell_ne_top hP 0) (measure_mono Set.inter_subset_left)) (by positivity)).2 (Wc.half_tile hP rfl)

variable {Y : Finset ℝ²} {ℓ k η s δ x₀ : ℝ} (hY : Sep (Y : Set ℝ²)) (hη : 0 < η) (hηs : η ≤ s) (hs : s ≤ 1 / 4096) (hδ : 8 * s ≤ δ)
  (htop : ∀ z ∈ hull Y, |z 0| ≤ ℓ / 2 + 10 → z 1 ≤ k + 1 + η)
  (hrim : ∀ j : ℤ, |j + x₀| ≤ ℓ / 2 + 2 → ∃ q ∈ Y, q ∈ frontier (hull Y) ∧ |q 0 - (j + x₀)| ≤ η ∧ k + 1 - η ≤ q 1)

include hY hη hηs hs hδ htop hrim

/-- **The sites over the row are kept**: `u` is a site of the row `b ≥ 1`, `w` a point of the piece. -/
theorem row_far {w u : ℝ²} (hw : w ∈ Y) (hw0 : |w 0| ≤ ℓ / 2) {a b : ℤ} (hb : 1 ≤ b) (h0 : |u 0 - (x₀ + a + b / 2)| ≤ s) (h1 : k + 1 + δ - s + b * (√3 / 2) ≤ u 1) :
    1 ≤ dist u w := by
  have r3 : 1.73 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have q3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have w1 := htop w (subset_convexHull ℝ _ hw) (by linarith)
  refine (one_le_sq_iff₀ dist_nonneg).1 ?_
  rw [dist_sq_eq]
  have far : 1 ≤ u 1 - w 1 → 1 ≤ (u 0 - w 0) ^ 2 + (u 1 - w 1) ^ 2 := fun h => by nlinarith
  rcases hb.eq_or_lt with rfl | hb
  · push_cast at h0 h1
    by_cases hlow : w 1 ≤ k + 4 / 5
    · exact far (by linarith)
    have hj := abs_sub_round (w 0 - x₀)
    set j := round (w 0 - x₀)
    rw [abs_le] at hj hw0 h0
    obtain ⟨q, hq, -, hq0, hq1⟩ := hrim j (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [abs_le] at hq0
    have q1 := htop q (subset_convexHull ℝ _ hq) (abs_le.2 ⟨by linarith, by linarith⟩)
    obtain rfl : w = q := hY.eq_of_dist_lt hw hq (by
      rw [← sq_lt_one_iff₀ dist_nonneg, dist_sq_eq]
      nlinarith)
    have d1 : (√3 / 2 + 6 * s) ^ 2 ≤ (u 1 - w 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have d0 : (1 / 2 - 2 * s) ^ 2 ≤ (u 0 - w 0) ^ 2 := by
      rcases le_or_gt j a with h | h
      · rify at h
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      · rify [← Int.add_one_le_iff] at h
        rw [← neg_sq (u 0 - w 0)]
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  · have h2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
    exact far (by nlinarith)

/-- **The bad area of one copy**: the region over the cut, the upper halves of a row of tiles, a strip and the ends. -/
theorem bad_le {V : Finset ℝ²} {τ x c : ℝ} {o d p₀ q v : ℝ²} (hk : 10 ≤ k) (hkℓ : 4 * k ≤ ℓ) (hc1 : 30 - 3 * k ≤ c) (hc2 : c ≤ -k - 20)
    (h : Side ⟨τ + x, o, 0, 0, ℓ, s, c⟩ τ q v V δ (4 * s) (2 * ℓ)) (hd0 : Far 0 d) (hdτ : Far τ d) (hV : ∀ w ∈ V, w ∈ Y ∧ |w 0| ≤ ℓ / 2)
    (hin : ∀ z : ℝ², |z 0| ≤ ℓ / 2 + 10 → -(3 * k) ≤ z 1 → z 1 ≤ k + 1 - η → z ∈ hull Y)
    (hp : p₀ ∈ latVec 0) (hp0 : |p₀ 0 - v 0 - x₀| ≤ s) (hp1 : |p₀ 1 - v 1 - (k + 1 + δ)| ≤ s) :
    volume.real (badSet τ (cellD 0 d) (cellD τ d) 0 ℓ k V v) ≤
      volume.real ({z ∈ hull Y | |pos 0 0 z| ≤ ℓ / 2 ∧ c - 10 ≤ lvl 0 0 z} \ (Cut.mk (τ + x) o 0 0 ℓ s c).lowD d) +
        (2 * (4 * s * (8 * k + 2)) + ((2 * δ + 6 * s) * ℓ + (ℓ + 3) * (√3 / 4))) := by
  set Q : Cut := ⟨τ + x, o, 0, 0, ℓ, s, c⟩ with hQ
  set M := {z ∈ hull Y | |pos 0 0 z| ≤ ℓ / 2 ∧ c - 10 ≤ lvl 0 0 z} \ Q.lowD d
  have hs0 : 0 < s := by linarith
  have hP := far_tile hd0
  have r3 := Real.sqrt_nonneg 3
  obtain ⟨J, hJ, -, hJc⟩ := ints (p₀ 0 - v 0) (L := ℓ / 2 + 1) (by linarith)
  set T : ℤ → Set ℝ² := fun j => {z | z - (p₀ + !₂[(j : ℝ), 0]) ∈ cellD 0 d ∧ (p₀ + !₂[(j : ℝ), 0]) 1 < z 1}
  set S := {z | (-(ℓ / 2) ≤ pos v 0 z ∧ pos v 0 z ≤ ℓ / 2) ∧ k + 1 - δ - 5 * s ≤ lvl v 0 z ∧ lvl v 0 z ≤ k + 1 + δ + s} with hS
  have hsub : badSet τ (cellD 0 d) (cellD τ d) 0 ℓ k V v ⊆
      Exchange.Blk.mo Q.o (Q.θ - τ) q ⁻¹' (M ∪ (ends Q (4 * s) k ∪ Exchange.Mv.highD Q d)) ∪ (S ∪ ⋃ j ∈ J, T j) := by
    rintro z ⟨hz, h4, h5⟩
    obtain ⟨h1, h2, h3⟩ := mem_slab.1 hz
    rcases le_or_gt (lvl v 0 z) (k + 1 - δ - 5 * s) with hz | hz
    · refine Or.inl ?_
      have hn1 := norm_le_frame 0 (z - v)
      rw [shift_ps, shift_lv] at hn1
      have hn2 : |lvl v 0 z| ≤ 4 * k := abs_le.2 ⟨h2, h3⟩
      obtain ⟨a, ha, hac, hga⟩ := h.key hdτ (z := z) (by linarith) (k := k) (by change c + 4 * s ≤ -k; linarith) fun t ht ht1 ht2 =>
        h5 t ht ((shift_lv 0 t v).ge.trans ht1) ht2
      have hn := h.near z (by linarith)
      set g := Exchange.Blk.mo Q.o (Q.θ - τ) q z with hg
      obtain ⟨n0, n1⟩ := LatK.abs_coord_le (g - z - (δ • e (Q.φ + π / 2) - v))
      have n0 := abs_le.1 (n0.trans hn)
      have n1 := abs_le.1 (n1.trans hn)
      simp only [hQ, zero_add, PiLp.sub_apply, PiLp.smul_apply, e_zero_coord, e_one_coord, cos_pi_div_two, sin_pi_div_two, smul_eq_mul, mul_zero, mul_one] at n0 n1
      have h6 := Cut.dist_le_of_mem_D hga
      have h7 := Cut.lv_sub_le (Q := Q) a g
      rw [dist_comm] at h7
      have h8 : c < Q.lv a := hac
      rw [show Q.lv g = g 1 from lv1 g] at h7
      rw [ps0, abs_le] at h1
      rw [lv0] at hz h2
      by_cases hlow : g ∈ Q.lowD d
      · exact Or.inr (Or.inr (Set.mem_biUnion (show a ∈ {a ∈ Q.lat | Q.c < Q.lv a} from ⟨ha, hac⟩) ⟨hga, hlow⟩))
      have g0 : |g 0| ≤ ℓ / 2 + 4 * s := abs_le.2 ⟨by linarith, by linarith⟩
      by_cases hps : |g 0| ≤ ℓ / 2
      · exact Or.inl ⟨⟨hin g (by linarith) (by linarith) (by linarith), by rwa [ps1], by rw [lv1]; linarith⟩, hlow⟩
      · refine Or.inr (Or.inl ?_)
        change (ℓ / 2 ≤ |pos 0 0 g| ∧ |pos 0 0 g| ≤ ℓ / 2 + 4 * s) ∧ |lvl 0 0 g| ≤ _
        rw [ps1, lv1]
        exact ⟨⟨(not_le.1 hps).le, g0⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    refine Or.inr ?_
    rcases le_or_gt (lvl v 0 z) (k + 1 + δ + s) with hz' | hz'
    · exact Or.inl ⟨abs_le.1 h1, hz.le, hz'⟩
    refine Or.inr ?_
    rw [lv0] at hz'
    rw [ps0, abs_le] at h1
    rw [abs_le] at hp0 hp1
    obtain ⟨_, ⟨a, b, rfl⟩, hzp⟩ := hP.cover p₀ z
    set p := p₀ + ((a : ℝ) • e 0 + (b : ℝ) • e (0 + π / 3)) with hpd
    have c0 : p 0 = p₀ 0 + (a + b / 2) := by simp [hpd]; ring
    have c1 : p 1 = p₀ 1 + b * (√3 / 2) := by simp [hpd]
    have t1 := abs_le.1 (Mn.cellD_low d _ hzp)
    rw [PiLp.sub_apply] at t1
    have hb0 : ¬ 1 ≤ b := fun hb => by
      have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
      have hb2 : √3 / 2 ≤ b * (√3 / 2) := by nlinarith
      refine h4 p ?_ (by rw [lv0]; linarith) (fun w hw => ?_) hzp
      · rw [mem_unitLattice_iff_sub, sub_zero]
        exact add_mem hp ⟨a, b, rfl⟩
      · have h6 := row_far hY hη hηs hs hδ htop hrim (u := p - v) (hV w hw).1 (hV w hw).2 (a := a) hb
          (by rw [PiLp.sub_apply, abs_le]; constructor <;> linarith) (by rw [PiLp.sub_apply]; linarith)
        rwa [dist_eq_norm, sub_sub, add_comm v w, ← dist_eq_norm] at h6
    have hb1 : ¬ b ≤ -1 := fun hb => by
      have hb' : (b : ℝ) ≤ -1 := by exact_mod_cast hb
      nlinarith [t1.2]
    obtain rfl : b = 0 := by omega
    have ep : p = p₀ + !₂[(a : ℝ), 0] := by
      rw [hpd]
      congr 1
      apply ext2 <;> simp
    have t0 := abs_le.1 ((LatK.abs_coord_le (z - p)).1.trans (hP.small _ hzp))
    rw [PiLp.sub_apply] at t0
    push_cast at c0 c1
    exact Set.mem_biUnion ((hJ a).2 (abs_le.2 ⟨by linarith, by linarith⟩)) (show z - _ ∈ _ ∧ (_ : ℝ²) 1 < _ from ep ▸ ⟨hzp, by linarith⟩)
  have hδ0 := h.δ0
  have hℓ0 : 0 ≤ ℓ := by linarith
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ← add_assoc]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ((measure_union_le _ _).trans (add_le_add ?_ ?_))))
  · rw [Exchange.Blk.vol_mo_preimage]
    refine (measure_union_le _ _).trans (add_le_add (ENNReal.ofReal_toReal ?_).ge ((measure_union_le _ _).trans ?_))
    · exact ne_top_of_le_ne_top (volume_hull_ne_top Y) (measure_mono fun z hz => hz.1.1)
    · rw [Exchange.Mv.volume_highD, add_zero]
      exact volume_ends Q (by linarith) (by linarith)
  · rw [hS, rect_area v 0 (by linarith) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · refine (measure_biUnion_finset_le J T).trans ((Finset.sum_le_sum fun j _ => top_tile hP _).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end Rf

open Rf

open Classical in
/-- **A flat stretch of the rim over its lattice costs `eRim`.** -/
theorem rimFlat : RimFlat := by
  obtain ⟨K, hcut⟩ := cutLemma
  obtain ⟨C₂, hC₂, hcount⟩ := IsCut.count_above
  refine ⟨70 + C₂ * (|K| + 4) + 48, by positivity, 1 / 40960, by norm_num, fun τ₀ hτ₀ η hη hη1 => ?_⟩
  obtain ⟨R, hR, r, hr, hmov⟩ := moves τ₀ hτ₀ (10 * η) (by positivity)
  refine ⟨r, hr, R + 100, ?_⟩
  intro Y 𝒯 ℓ k m θ τ x₀ o hY hD hadm hk hkℓ hm htop hin hfit hrim hτ hθ
  obtain ⟨x, o', hx, ho, hL⟩ := recenter o hθ
  rw [hL] at hfit
  obtain ⟨s, hs⟩ : ∃ s, s = 10 * η := ⟨_, rfl⟩
  rw [← hs] at hmov hx
  have hs0 : 0 < s := by linarith
  have hs1 : s ≤ 1 / 4096 := by linarith
  have hηs : η ≤ s := by linarith
  obtain ⟨c, hc1, hc2, hQ⟩ := hcut Y 𝒯 hY hD 0 0 ℓ (10 - 3 * k) (-k) s m (τ + x) o' (by linarith) (by linarith) hs0.le (by linarith) hm
    ⟨fun T hT _ => hadm T hT, fun z hz => hD.cover.ge (by
      obtain ⟨h1, h2, h3⟩ := mem_slab.1 hz
      rw [ps1] at h1
      rw [lv1] at h2 h3
      exact hin z h1 (by linarith) (by linarith))⟩ (hfit.mono subset_rfl hηs le_rfl)
  set Q := Cut.mk (τ + x) o' 0 0 ℓ s c
  set δ := 8 * √s with hδ
  have hsq : √s ^ 2 = s := Real.sq_sqrt hs0.le
  have hsp : 0 < √s := Real.sqrt_pos.2 hs0
  have hss : √s ≤ 1 / 64 := (Real.sqrt_le_left (by norm_num)).2 (by linarith)
  have hsδ : s ≤ √s := by nlinarith
  have hYt : ∀ y ∈ Y, |y 0| ≤ ℓ / 2 + 10 → y 1 ≤ k + 1 + η := fun y hy => htop y (subset_convexHull ℝ _ hy)
  obtain ⟨d, hd0, hdτ, hgen⟩ := Mn.exists_far Y 0 τ
  have hab : ∀ {p}, Q.Above p → c - 1 / 100 < lvl 0 0 p := fun h => h.lv_gt (show s ≤ 1 / 100 by linarith)
  set V : Finset ℝ² := {p ∈ Y | |pos 0 0 p| ≤ ℓ / 2 ∧ Q.Above p}
  have hVm : ∀ p ∈ V, p ∈ Y ∧ |p 0| ≤ ℓ / 2 ∧ |p 1| ≤ 4 * k - 2 := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hp
    have h4 := hab h3
    rw [ps1] at h2
    rw [lv1] at h4
    exact ⟨h1, h2, abs_le.2 ⟨by linarith, by linarith [hYt p h1 (by linarith)]⟩⟩
  have hskew : Q.Skew d := far_skew hdτ Q (by
    change |τ + x - τ| ≤ _
    rw [add_sub_cancel_left]
    exact hx.trans ((div_le_self hs0.le (by linarith)).trans (by linarith)))
  have hN := hcount Y 𝒯 Q _ (4 * k) hY hD (by change 1 ≤ ℓ; linarith) hs0.le (by change s ≤ _; linarith) (by linarith) hQ (fun T hT _ => hadm T hT)
    (fun y hy _ (h2 : |pos 0 0 y| ≤ ℓ / 2 + 4) => by
      rw [ps1] at h2
      change lvl 0 0 y ≤ c + _
      rw [lv1]
      linarith [hYt y hy (by linarith)]) d hskew hgen
  set F : Finset ℝ² := {p ∈ Y | (|Q.ps p| ≤ Q.ℓ / 2 ∧ Q.Above p) ∧ p ∈ frontier (hull Y)}
  set X := exIn 𝒯 (slab 0 0 (ℓ / 2) (-(3 * k)) (k + 1 + η)) with hX
  have hex : ∑ T ∈ Q.up 𝒯, exF T ≤ X := by
    refine Price.Ex_le_exIn (fun T hT => ?_) fun T hT _ => hadm T hT
    obtain ⟨h1, h2, h3, p, hp, hpa⟩ := Cut.mem_up.1 hT
    have hcT := Cut.centroid_mem (hD.triple T h1).2.1
    have h4 := hab hpa
    have h5 := h2.dist_le_two_of_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 hp)) hcT
    have h6 : lvl 0 0 p - lvl 0 0 (centroid T) ≤ _ := Cut.lv_sub_le (Q := Q) p (centroid T)
    have h7 : |pos 0 0 (centroid T)| ≤ ℓ / 2 := h3
    have h8 := htop _ (convexHull_mono (Finset.coe_subset.2 (hD.triple T h1).1) hcT) (by rw [← ps1]; linarith)
    exact ⟨h1, mem_slab.2 ⟨h7, by linarith, by rwa [lv1]⟩⟩
  -- the points of the rim
  have hf : ℓ - 3 ≤ F.card := by
    obtain ⟨J, hJ, hJc, -⟩ := ints x₀ (L := ℓ / 2 - 1) (by linarith)
    choose! g hg using hrim
    have hg' := fun j hj => hg j (((hJ j).1 hj).trans (by linarith))
    have h1 : J.card ≤ F.card := by
      refine Finset.card_le_card_of_injOn g (fun j hj => ?_) fun i hi j hj hij => ?_
      · have h2 := (hJ j).1 hj
        obtain ⟨h3, h4, h5, h6⟩ := hg' j hj
        rw [abs_le] at h2 h5
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨h3, ⟨?_, Or.inl ?_⟩, h4⟩)
        · change |pos 0 0 _| ≤ ℓ / 2
          rw [ps1]
          exact abs_le.2 ⟨by linarith, by linarith⟩
        · change c + 3 < lvl 0 0 _
          rw [lv1]
          linarith
      · have h2 := abs_le.1 (hg' i hi).2.2.1
        have h3 := abs_le.1 (hg' j hj).2.2.1
        rw [hij] at h2
        have h4 : (i : ℝ) < j + 1 := by linarith
        have h5 : (j : ℝ) < i + 1 := by linarith
        norm_cast at h4 h5
        omega
    have h2 : (J.card : ℝ) ≤ F.card := Nat.cast_le.2 h1
    linarith
  -- the numbers
  have hk0 : 0 < k := by linarith
  have hη0 := Real.sqrt_nonneg η
  have hη2 := Real.sq_sqrt hη.le
  have hsη : √s ≤ 4 * √η := (Real.sqrt_le_left (by positivity)).2 (by linarith)
  have hsη' : s ≤ √η := by nlinarith [(Real.sqrt_le_left (x := η) (y := 1 / 10) (by norm_num)).2 (by linarith)]
  have hμ : 0 ≤ m / k := div_nonneg hm hk0.le
  set U := √η * ℓ + m / k + k + 1 with hU
  have hu : 0 ≤ √η * ℓ := mul_nonneg hη0 (by linarith)
  have hE : K * (s * ℓ + m / (-k - (10 - 3 * k)) + 1) + 4 * k + 1 ≤ (|K| + 4) * U := by
    have h1 : m / (-k - (10 - 3 * k)) ≤ m / k := div_le_div_of_nonneg_left hm hk0 (by linarith)
    have h2 : s * ℓ ≤ √η * ℓ := mul_le_mul_of_nonneg_right hsη' (by linarith)
    have h3 : 0 ≤ s * ℓ + m / (-k - (10 - 3 * k)) + 1 := add_nonneg (add_nonneg (mul_nonneg hs0.le (by linarith)) (div_nonneg hm (by linarith))) zero_le_one
    linarith [mul_le_mul (le_abs_self K) (show _ ≤ U by linarith) h3 (abs_nonneg K)]
  have hB : 2 * (4 * s * (8 * k + 2)) + (2 * δ + 6 * s) * ℓ + 6 * (√3 / 4) ≤ 70 * U := by
    have h1 : (2 * δ + 6 * s) * ℓ ≤ 70 * √η * ℓ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : √3 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hs1 hk0.le]
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun T hT => (hadm T (Finset.mem_filter.1 hT).1).exF_nonneg
  have hN' := (add_le_add_right (mul_le_mul_of_nonneg_left hf (by positivity)) _).trans (hN.trans (add_le_add hex (mul_le_mul_of_nonneg_left hE hC₂)))
  -- the piece
  set t : ℝ² := δ • e (Q.φ + π / 2) - Q.o with ht
  have hfin := Ge.flat (far_tile hd0) (Mn.cellD_low d) (far_tile hdτ) (K := ⟨0, ℓ, k, R, X + (70 + C₂ * (|K| + 4)) * U, V,
      fun v => (∃ p ∈ latVec 0, ‖v - -!₂[x₀, k + 1 + δ] - p‖ ≤ s) ∧ ∃ q ∈ latVec τ, ‖v - t - q‖ ≤ s⟩)
    ⟨⟨hY.mono fun p hp => (hVm p hp).1, fun p hp => ?_, fun z => ?_, ?_⟩, fun p hp => (lv1 p).symm ▸ (hVm p hp).2.2, by change 1 ≤ ℓ; linarith, hR,
      by change R + 10 ≤ k; linarith, by positivity⟩ (by rw [zero_add])
  · rw [le_div_iff₀ (by change 0 < ℓ; linarith)] at hfin
    change _ ≤ X + _ + 48 * k at hfin
    linarith
  · rw [ps1, lv1]
    exact ⟨(hVm p hp).2.1, (hVm p hp).2.2.trans (by change _ ≤ 4 * k; linarith)⟩
  · obtain ⟨v, hv, ⟨p, hp, h1⟩, q, hq, h2⟩ := hmov τ hτ (-!₂[x₀, k + 1 + δ] - z) (t - z)
    exact ⟨v + z, by rwa [dist_eq_norm, add_sub_cancel_right], ⟨p, hp, by convert h1 using 2; abel⟩,
      q, hq, by convert h2 using 2; abel⟩
  · rintro v ⟨⟨p, hp, hvp⟩, q, hq, hvq⟩
    have hside : Side Q τ q v V δ (4 * s) (2 * ℓ) := mkSide rfl rfl rfl ho hs0 hs1 (by linarith) hx (by positivity) (by rw [hδ, mul_pow, hsq]; norm_num) (by linarith)
      hq hvq fun w hw => (Finset.mem_filter.1 hw).2.2
    obtain ⟨n0, n1⟩ := LatK.abs_coord_le (v - -!₂[x₀, k + 1 + δ] - p)
    have n0 := abs_le.1 (n0.trans hvp)
    have n1 := abs_le.1 (n1.trans hvp)
    simp only [PiLp.sub_apply, PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at n0 n1
    have hb := bad_le hY hη hηs hs1 (by linarith) htop hrim (by linarith) hkℓ (by linarith) hc2 hside hd0 hdτ (fun w hw => ⟨(hVm w hw).1, (hVm w hw).2.1⟩) hin hp
      (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    change _ - √3 / 2 * (V.card : ℝ) + _ ≤ _ at hN'
    refine (hb.trans (add_le_add (sub_le_iff_le_add.1 (le_sub_iff_add_le.2 hN')) le_rfl)).trans ?_
    change _ ≤ √3 / 2 * (V.card : ℝ) + (X + _)
    linarith

end

end E99Hoop.Slim.S12
