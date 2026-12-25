module

public import E99Hoop.Rim.PieceBad
public import E99Hoop.Cut.Main

@[expose] public section

/-!
# Lemma 6.2 in a rectangle (Lean push HFLAT, helper B)

**`flatSlab_of : WallOfPieces → FlatSlab`.** Under a flat run of the rim the cut lemma gives a level at which the lattice below and the set above can be parted. The points above the
cut are the piece `V` that `WallOfPieces` lays again and again; its bad area is bounded in `Rim/PieceBad.lean` by the area of the hull above the cut without the cells of the low sites,
and `IsCut.count_above` turns that area into `√3/2` for each point of `V`, less `√3/4` for each one on the rim, plus the excess of the triangles above the cut.

Used: `cutLemma`, `exists_skew`, `IsCut.count_above` (push HCUT), `AdmissibleF.exF_nonneg` (push HDEL), and what `Rim/PieceBad.lean` names.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Rim

noncomputable section

namespace Pb

open Exchange Exchange.Blk Exchange.DTile

/-- A direction within `ε` of another modulo 60°, written out. -/
theorem exists_turn {α τ ε : ℝ} (h : tiltDist α τ ≤ ε) : ∃ (κ : ℝ) (k : ℤ), |κ| ≤ ε ∧ α = τ + κ + k * (π / 3) := by
  refine ⟨α - τ - (round ((π / 3)⁻¹ * (α - τ)) : ℝ) * (π / 3), round ((π / 3)⁻¹ * (α - τ)), ?_, by ring⟩
  rwa [tiltDist, AddCircle.norm_eq] at h

theorem norm_le_abs_add (v : ℝ²) : ‖v‖ ≤ |v 0| + |v 1| := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_eq, add_sq, sq_abs, sq_abs]
  nlinarith [mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1))]

/-- The excess of the triangles above the cut is part of the excess of the rectangle. -/
theorem sum_up_le {Q : Cut} {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} {ca η : ℝ} (hD : IsDelaunay Y 𝒯) (hadm : ∀ T ∈ 𝒯, AdmissibleF T) (hσ : Q.σ ≤ 1 / 100)
    (hca : ca + 20 ≤ Q.c) (htop : ∀ z ∈ hull Y, |pos Q.z₀ Q.φ z| ≤ Q.ℓ / 2 + 10 → lvl Q.z₀ Q.φ z ≤ η) :
    ∑ T ∈ Q.up 𝒯, exF T ≤ exIn 𝒯 (slab Q.z₀ Q.φ (Q.ℓ / 2) ca η) := by
  classical
  rw [exIn]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T hT _ => (hadm T (Finset.mem_filter.1 hT).1).exF_nonneg
  obtain ⟨hT1, hA, hc, p, hp, hpa⟩ := Cut.mem_up.1 hT
  have hc' : |pos Q.z₀ Q.φ (centroid T)| ≤ Q.ℓ / 2 := hc
  have h3 := (hD.triple T hT1).2.1
  have hcT := Cut.centroid_mem h3
  have h1 := hA.dist_le_two_of_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 hp)) hcT
  have h2 := (abs_le.1 (abs_lvl_sub_le Q.z₀ Q.φ p (centroid T))).2
  have h4 : Q.c - 1 / 100 < lvl Q.z₀ Q.φ p := hpa.lv_gt hσ
  have h5 : centroid T ∈ hull Y := convexHull_mono (by exact_mod_cast (hD.triple T hT1).1) hcT
  exact Finset.mem_filter.2 ⟨hT1, mem_slab.2 ⟨hc', by linarith, htop _ h5 (by linarith)⟩⟩

/-- The last sum. -/
theorem last_sum {W M v f n exUp Ex X X' μ D L ℓ S Cc Ccut Cw h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (hCc : 0 ≤ Cc) (hX : 0 ≤ X) (hXX : 0 ≤ X') (hXX' : X' ≤ X) (hμ : 0 ≤ μ)
    (hD : 0 ≤ D) (hL : ℓ - n ≤ L) (hL0 : 0 ≤ L) (hnf : n ≤ f) (hu : exUp ≤ Ex) (hS : Cw * (S + 1) ≤ X)
    (hcount : M - v + h * f ≤ exUp + Cc * (Ccut * (X' + μ + 1) + D + 1))
    (hwall : W - h * ℓ ≤ M + (8 * (D + 2) + 10 * X) - v + Cw * (S + 1)) :
    W ≤ Ex + (Cc * (|Ccut| + 1) + 40) * (X + μ + D + L + 1) := by
  have a1 : h * (ℓ - f) ≤ L := by
    have b1 : h * (ℓ - f) ≤ h * L := mul_le_mul_of_nonneg_left (by linarith) h0
    have b2 : h * L ≤ 1 * L := mul_le_mul_of_nonneg_right h1 hL0
    linarith
  have a2 : Cc * (Ccut * (X' + μ + 1)) ≤ Cc * |Ccut| * (X + μ + 1) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hCc
    exact (mul_le_mul_of_nonneg_right (le_abs_self Ccut) (by linarith)).trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
  have a3 : 0 ≤ Cc * |Ccut| * (D + L) := by positivity
  have a4 : 0 ≤ Cc * (X + μ + L) := by positivity
  nlinarith

end Pb

open Pb Exchange Exchange.Blk Exchange.DTile

/-- **Lemma 6.2 in a rectangle**, from the walls made of pieces. -/
theorem flatSlab_of (hW : WallOfPieces) : FlatSlab := by
  classical
  obtain ⟨Cw, hCw, hW⟩ := hW
  obtain ⟨Ccut, hcut⟩ := cutLemma
  obtain ⟨Cc, hCc, hcount⟩ := IsCut.count_above
  refine ⟨Cc * (|Ccut| + 1) + 40, by positivity, 1 / 1024, by norm_num, fun τ₀ hτ₀ η hη0 hη => ?_⟩
  obtain ⟨S, hS, r, hr, hlay⟩ := exists_lay hτ₀ hη0
  obtain ⟨r0, r1, r2, r3⟩ := Pb.sqrt_facts hη0 hη
  refine ⟨r / 2, by positivity, max (4 * (S + 20)) (max (Cw * (S + 1) / √η) (20 * η / r)), ?_⟩
  intro Y 𝒯 z₀ φ ℓ ca cb m θ τ o n hs hD hadm hR hℓ hcab hcb hca hm htop hin hfit hn hτ hττ htilt
  have hR1 : 4 * (S + 20) ≤ ℓ := (le_max_left _ _).trans hR
  have hR2 : Cw * (S + 1) ≤ √η * ℓ := by
    have h1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
    rw [div_le_iff₀ r0] at h1
    linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hR3 : 10 * η / ℓ ≤ r / 2 := by
    have h1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
    rw [div_le_iff₀ hr] at h1
    rw [div_le_iff₀ hℓ0]
    linarith
  -- the cut
  have hclean : CleanOn 𝒯 (slab z₀ φ (ℓ / 2 + 10) ca cb) := by
    refine ⟨fun T hT _ => hadm T hT, fun z hz => ?_⟩
    obtain ⟨T, hT, hzT⟩ := hD.exists_mem (hin ⟨hz.1, hz.2.1, hz.2.2.trans (by linarith)⟩)
    exact Set.mem_iUnion₂.2 ⟨T, hT, hzT⟩
  obtain ⟨c, hc1, hc2, hQ⟩ := hcut Y 𝒯 hs hD z₀ φ ℓ ca cb η m θ o hℓ hcab hη0.le (by linarith) hm hclean hfit
  set Q : Cut := ⟨θ, o, z₀, φ, ℓ, η, c⟩ with hQdef
  obtain ⟨d, hsk, hgen⟩ := exists_skew Y Q
  have hcnt := hcount Y 𝒯 Q _ (-ca) hs hD hℓ hη0.le (show η ≤ 1 / 100 by linarith) (by linarith) hQ (fun T hT _ => hadm T hT) (fun y hy _ h2 => by
    have h3 := htop y (subset_convexHull ℝ _ (Finset.mem_coe.2 hy)) (h2.trans (show ℓ / 2 + 4 ≤ ℓ / 2 + 10 by linarith))
    change lvl z₀ φ y ≤ c + -ca
    linarith) d hsk hgen
  set V₀ : Finset ℝ² := {p ∈ Y | |Q.ps p| ≤ Q.ℓ / 2 ∧ Q.Above p} with hV₀
  -- the turn
  obtain ⟨κ, k, hκ, hθ⟩ := exists_turn htilt
  have hθ' : θ = τ + (φ + κ) + k * (π / 3) := by linarith
  have hκ' : |τ + κ - τ₀| ≤ r := by
    have h1 := abs_add_le (τ - τ₀) κ
    rw [show τ + κ - τ₀ = τ - τ₀ + κ by ring]
    linarith
  -- the wall
  have hwall := hW τ (rot (-(φ + κ)) '' dT θ d) (V₀.image (F z₀ φ ℓ η)) ℓ (-ca) S
    (volume.real ({z ∈ hull Y | |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z} \ Q.lowD d) + (8 * (-ca + 2) + 10 * √η * ℓ)) hτ (tile hθ' hsk) (by
      rw [Finset.coe_image]
      exact Sep.image (hs.mono (by exact_mod_cast Finset.filter_subset _ _)) (dist_F z₀ φ ℓ η)) hℓ (by linarith) hS (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨hqY, hq1, hq2⟩ := Finset.mem_filter.1 hq
      have hq1 : |pos z₀ φ q| ≤ ℓ / 2 := hq1
      have h1 := abs_le.1 hq1
      have h2 : c - 1 / 100 < lvl z₀ φ q := hq2.lv_gt (show η ≤ 1 / 100 by linarith)
      have h3 := htop q (subset_convexHull ℝ _ (Finset.mem_coe.2 hqY)) (by linarith)
      rw [F_zero, F_one]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩) (fun o' t₀ => by
      obtain ⟨s, g, c₀, hs0, hs1, hc₀, hlat, herr⟩ := hlay θ φ κ τ k hθ' hκ' z₀ o o' !₂[t₀ + ℓ / 2, 0] ℓ (8 * √η) t₀
      refine ⟨s, hs0, hs1, ?_⟩
      refine pieceBad_le (Q := Q) (V₀ := V₀) (g := g) (c₀ := c₀) (κ := κ) hℓ hη0.le le_rfl hη0 hη hc1 (by linarith) hin hlat (fun y h1 h2 h3 h4 => ?_) (fun p hp => ?_)
        fun q hq => (Finset.mem_filter.1 hq).2.2
      · refine (herr y).trans ?_
        have h2 : y 0 ≤ s + ℓ + 4 := h2
        have k0 := abs_le.1 ((Slides.abs_coord_le (c₀ - !₂[t₀ + ℓ / 2, 0]) 0).trans hc₀)
        have k1 := abs_le.1 ((Slides.abs_coord_le (c₀ - !₂[t₀ + ℓ / 2, 0]) 1).trans hc₀)
        simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at k0 k1
        have k2 : ‖y - c₀‖ ≤ ℓ := by
          refine (norm_le_abs_add _).trans ?_
          have b0 : |(y - c₀) 0| ≤ ℓ / 2 + S + 6 := by
            rw [PiLp.sub_apply]
            exact abs_le.2 ⟨by linarith [k0.2], by linarith [k0.1]⟩
          have b1 : |(y - c₀) 1| ≤ -ca + 6 := by
            rw [PiLp.sub_apply]
            exact abs_le.2 ⟨by linarith [k1.2], by linarith [k1.1]⟩
          linarith
        have k3 : |κ| * ‖y - c₀‖ ≤ 10 * η / ℓ * ℓ := mul_le_mul hκ k2 (norm_nonneg _) (by positivity)
        rw [div_mul_cancel₀ _ hℓ0.ne'] at k3
        linarith
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
        exact ⟨q, hq, rfl⟩)
  rw [Finset.card_image_of_injective _ (F_injective z₀ φ ℓ η)] at hwall
  -- the points on the rim
  have hrim : (n : ℝ) ≤ (({p ∈ Y | (|Q.ps p| ≤ Q.ℓ / 2 ∧ Q.Above p) ∧ p ∈ frontier (hull Y)} : Finset ℝ²).card : ℝ) := by
    refine Nat.cast_le.2 (hn.trans (Finset.card_le_card fun p hp => ?_))
    obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.1 hp
    refine Finset.mem_filter.2 ⟨h1, ⟨h2, Or.inl ?_⟩, h3⟩
    change c + 3 < lvl z₀ φ p
    linarith
  have hsum := sum_up_le (Q := Q) hD hadm (show η ≤ 1 / 100 by linarith) hc1 htop
  have h3 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h30 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hX : η * ℓ ≤ √η * ℓ := mul_le_mul_of_nonneg_right (by linarith) hℓ0.le
  refine last_sum (h := √3 / 4) (X := √η * ℓ) (X' := η * ℓ) (S := S) (Cw := Cw) (by positivity) (by linarith) hCc (by positivity) (by positivity) hX
    (div_nonneg hm (by linarith)) (by linarith) (le_abs_self _) (abs_nonneg _) hrim hsum hR2 hcnt ?_
  rw [measureReal_def] at hwall
  linarith

end

end Rim

end E99Hoop
