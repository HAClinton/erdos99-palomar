module

public import E99Hoop.Exchange.BlockMove
public import E99Hoop.Wall.FloorCount

@[expose] public section

/-!
# A block of wall over any lattice of nearly the right tilt (Lean push HEXCH, helper B)

`wallBlock : FiniteWall → WallBlock` (Lemma 5.3 with 5.5 (c) of the text, in the form without angles).

The new points are a stretch of the wall of `FiniteWall`, down to its level `t`, slid back by `a` (`Blk.piece`). The motion `Blk.mo` takes the given lattice to the
lattice of the wall and lifts it by `δ`. So (`Blk.bad_subset`) the bad area goes into four parts: a strip over the line `y = 0`, two end rectangles of bounded width, and the
tiles over the stretch of the sites of depth `≤ t`, which `FiniteWall` pays for with the points of the stretch.

Used: `Floor.rect_volume` (`Wall/FloorCount.lean`), `Rep.card_pts_le`, `Rep.mem_pts` (`Wall/RepeatTools.lean`), `Rep.exists_delta` (`Wall/Repeat.lean`).
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Exchange

noncomputable section

namespace Blk

/-- The closed rectangle with lower left corner `(x, y)` and sides `a`, `c`. -/
def bRect (x y a c : ℝ) : Set ℝ² := {z | (x ≤ z 0 ∧ z 0 ≤ x + a) ∧ (y ≤ z 1 ∧ z 1 ≤ y + c)}

theorem vol_rect (x y : ℝ) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) : volume.real (bRect x y a c) = a * c := by
  rw [measureReal_def, bRect, Floor.rect_volume x y a c ha, ENNReal.toReal_ofReal (mul_nonneg ha hc)]

theorem vol_rect_ne_top (x y : ℝ) {a : ℝ} (c : ℝ) (ha : 0 ≤ a) : volume (bRect x y a c) ≠ ⊤ := by
  rw [bRect, Floor.rect_volume x y a c ha]
  exact ENNReal.ofReal_ne_top

theorem norm_le_abs_add (v : ℝ²) : ‖v‖ ≤ |v 0| + |v 1| := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [norm_sq_eq, add_sq, sq_abs, sq_abs]
  nlinarith [mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1))]

/-- The area of the tiles is finite. -/
theorem vol_tileArea_ne_top {τ : ℝ} {o : ℝ²} {P : Set ℝ²} (hP : Tile τ P) {s N t : ℝ} (hN : 0 ≤ N) : volume (tileArea τ o P s N t) ≠ ⊤ := by
  refine measure_ne_top_of_subset ?_ (vol_rect_ne_top s (-(t + 1)) (t + 1) hN)
  rintro z ⟨h1, h2, h3, x, -, hx, hx1⟩
  have h4 := abs_le.1 ((Rep.abs_coord_one_le (z - x)).trans (hP.small _ hx))
  rw [PiLp.sub_apply] at h4
  exact ⟨⟨h1, h2⟩, by linarith [h4.1], by linarith⟩

open Classical in
/-- The new points: the points of the wall over `[a + 1, a + N - 1]` down to depth `t`, slid back by `a`. -/
def piece (X : Set ℝ²) (a N t : ℝ) : Finset ℝ² :=
  ((Rep.pts X a N t).filter fun p => a + 1 ≤ p 0 ∧ p 0 ≤ a + N - 1).image fun p => p - !₂[a, 0]

section Piece

variable {X : Set ℝ²} {a N t : ℝ}

theorem mem_piece (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) {q : ℝ²} :
    q ∈ piece X a N t ↔ ∃ p ∈ X, a + 1 ≤ p 0 ∧ p 0 ≤ a + N - 1 ∧ -t ≤ p 1 ∧ q = p - !₂[a, 0] := by
  classical
  rw [piece, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hp
    obtain ⟨g1, -, -, g4⟩ := (Rep.mem_pts hs hy).1 h1
    exact ⟨p, g1, h2, h3, g4, rfl⟩
  · rintro ⟨p, h1, h2, h3, h4, rfl⟩
    exact ⟨p, Finset.mem_filter.2 ⟨(Rep.mem_pts hs hy).2 ⟨h1, by linarith, by linarith, h4⟩, h2, h3⟩, rfl⟩

theorem sep_piece (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) : Sep (piece X a N t : Set ℝ²) := by
  intro p hp q hq hne
  obtain ⟨p', hp', -, -, -, rfl⟩ := (mem_piece hs hy).1 (Finset.mem_coe.1 hp)
  obtain ⟨q', hq', -, -, -, rfl⟩ := (mem_piece hs hy).1 (Finset.mem_coe.1 hq)
  rw [dist_sub_right]
  exact hs p' hp' q' hq' fun h => hne (by rw [h])

theorem piece_coords (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) {q : ℝ²} (hq : q ∈ piece X a N t) :
    (1 ≤ q 0 ∧ q 0 ≤ N - 1) ∧ -t ≤ q 1 ∧ q 1 ≤ 0 := by
  obtain ⟨p, hp, h1, h2, h3, rfl⟩ := (mem_piece hs hy).1 hq
  have e0 : (p - !₂[a, 0]) 0 = p 0 - a := by simp
  have e1 : (p - !₂[a, 0]) 1 = p 1 := by simp
  rw [e0, e1]
  exact ⟨⟨by linarith, by linarith⟩, h3, hy p hp⟩

/-- **The count.** The stretch `[s, s + N)` has few points more than the piece cut from it with a slide `a ∈ [s, s + S]`. -/
theorem ncard_strip_le (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) {s S : ℝ} (hS : 0 ≤ S) (ht : 0 ≤ t) (h1 : s ≤ a) (h2 : a ≤ s + S) :
    ((strip X s N t).ncard : ℝ) ≤ (piece X a N t).card + 4 * (S + 6) * (t + 1) := by
  classical
  have e1 : strip X s N t = (Rep.pts X s N t : Set ℝ²) := by
    ext p
    rw [Finset.mem_coe, Rep.mem_pts hs hy]
    rfl
  have e2 : (piece X a N t).card = ((Rep.pts X a N t).filter fun p => a + 1 ≤ p 0 ∧ p 0 ≤ a + N - 1).card := by
    rw [piece]
    exact Finset.card_image_of_injective _ sub_left_injective
  rw [e1, Set.ncard_coe_finset, e2]
  have h3 : Rep.pts X s N t ⊆ (((Rep.pts X a N t).filter fun p => a + 1 ≤ p 0 ∧ p 0 ≤ a + N - 1) ∪ Rep.pts X s (S + 2) t) ∪ Rep.pts X (s + N - 1) 2 t := by
    intro p hp
    obtain ⟨g1, g2, g3, g4⟩ := (Rep.mem_pts hs hy).1 hp
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Rep.mem_pts hs hy, Rep.mem_pts hs hy, Rep.mem_pts hs hy]
    rcases lt_or_ge (p 0) (a + 1) with h5 | h5
    · exact Or.inl (Or.inr ⟨g1, g2, by linarith, g4⟩)
    · rcases le_or_gt (p 0) (a + N - 1) with h6 | h6
      · exact Or.inl (Or.inl ⟨⟨g1, by linarith, by linarith, g4⟩, h5, h6⟩)
      · exact Or.inr ⟨g1, by linarith, by linarith, g4⟩
  have h4 := (Finset.card_le_card h3).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have h5 := (Nat.cast_le (α := ℝ)).2 h4
  rw [Nat.cast_add, Nat.cast_add] at h5
  have h6 := Rep.card_pts_le (s := s) (N := S + 2) (D := t) hs hy (by linarith) ht
  have h7 := Rep.card_pts_le (s := s + N - 1) (N := 2) (D := t) hs hy (by norm_num) ht
  linarith

/-- **Where the bad area goes.** -/
theorem bad_subset {τ τ' : ℝ} {o o' q c : ℝ²} {P : Set ℝ²} {T s S B η δ ε : ℝ} (hP : Tile τ' P) (hX : IsWallBelow (unitLattice τ o) X T)
    (hT : 2 ≤ T) (hTt : T ≤ t) (htB : t ≤ B) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hδε : (1 + ε) ^ 2 ≤ 1 + δ ^ 2)
    (hη : 0 ≤ η) (hN : 0 ≤ N) (h1 : s ≤ a) (h2 : a ≤ s + S) (hmap : ∀ x ∈ unitLattice τ' o', mo q (τ - τ') c x ∈ unitLattice τ o)
    (hnear : ∀ x : ℝ², ‖x‖ ≤ N + B + η + 10 → ‖mo q (τ - τ') c x - x - !₂[a, δ]‖ ≤ ε) :
    blockBad τ' o' P N B η (piece X a N t) ⊆ mo q (τ - τ') c ⁻¹'
      (((bRect (a - 4) 0 (N + 8) (η + δ + ε) ∪ bRect (s - 4) (-(B + 4)) (S + 7) (B + 4)) ∪ bRect (s + N - 3) (-(B + 4)) (S + 7) (B + 4)) ∪
        tileArea τ o (rot (τ - τ') '' P) s N t) := by
  rintro z ⟨⟨z1, z2⟩, ⟨z3, z4⟩, x, hx, hzx, hcase⟩
  have hsmall := hP.small _ hzx
  have d0 := abs_le.1 ((Rep.abs_coord_zero_le (z - x)).trans hsmall)
  have d1 := abs_le.1 ((Rep.abs_coord_one_le (z - x)).trans hsmall)
  rw [PiLp.sub_apply] at d0 d1
  have crd : ∀ y : ℝ², -4 ≤ y 0 → y 0 ≤ N + 4 → -(B + 4) ≤ y 1 → y 1 ≤ η + 1 →
      ‖mo q (τ - τ') c y - y - !₂[a, δ]‖ ≤ ε ∧ |mo q (τ - τ') c y 0 - y 0 - a| ≤ ε ∧ |mo q (τ - τ') c y 1 - y 1 - δ| ≤ ε := by
    intro y y1 y2 y3 y4
    have hy' : ‖y‖ ≤ N + B + η + 10 := by
      have b0 : |y 0| ≤ N + 4 := abs_le.2 ⟨by linarith, y2⟩
      have b1 : |y 1| ≤ B + η + 4 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith [norm_le_abs_add y]
    have h3 := hnear y hy'
    have h4 := (Rep.abs_coord_zero_le _).trans h3
    have h5 := (Rep.abs_coord_one_le _).trans h3
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h4 h5
    exact ⟨h3, h4, h5⟩
  obtain ⟨-, k0, k1⟩ := crd z (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨m, m0, m1⟩ := crd x (by linarith [d0.2]) (by linarith [d0.1]) (by linarith [d1.2]) (by linarith [d1.1])
  rw [abs_le] at k0 k1 m0 m1
  rw [Set.mem_preimage]
  set y := mo q (τ - τ') c z with hyd
  rcases lt_or_ge 0 (y 1) with hy0 | hy0
  · exact Or.inl (Or.inl (Or.inl ⟨⟨by linarith [k0.1], by linarith [k0.2]⟩, hy0.le, by linarith [k1.2]⟩))
  have hyB : -(B + 4) ≤ y 1 := by linarith [k1.1]
  rcases le_or_gt (y 0) (s + S + 3) with hl | hl
  · exact Or.inl (Or.inl (Or.inr ⟨⟨by linarith [k0.1], by linarith⟩, hyB, by linarith⟩))
  rcases le_or_gt (s + N - 3) (y 0) with hr | hr
  · exact Or.inl (Or.inr ⟨⟨hr, by linarith [k0.2]⟩, hyB, by linarith⟩)
  refine Or.inr ⟨by linarith [k0.1], by linarith, hy0, mo q (τ - τ') c x, hmap x hx, ⟨z - x, hzx, (mo_sub _ _ _ _ _).symm⟩, ?_⟩
  rcases hcase with ⟨p, hp, hd⟩ | h3 | h3 | h3
  · obtain ⟨p', hp', -, -, p3, rfl⟩ := (mem_piece hX.1 hX.2.1).1 hp
    exact height_ge hX hTt hδ hε hδε hp' p3 (hmap x hx) m hd
  · linarith [m1.1]
  · linarith [k0.2, d0.2]
  · linarith [k0.1, d0.1]

end Piece

end Blk

open Blk

/-- **A block of wall over any lattice of nearly the right tilt** (Lemma 5.3 with 5.5 (c)): the good finite stretches of `FiniteWall`, moved, pay for the bad area. -/
theorem wallBlock (hF : FiniteWall) : WallBlock := by
  intro τ hτ ε hε
  obtain ⟨T, T₁, C, o, X, hT, hTT, hC, hX, hfin⟩ := hF τ (ε / 8) (by positivity)
  obtain ⟨δ, ε', hδ, hδ1, hε', hε1, hδε, hsum⟩ := Rep.exists_delta hε
  obtain ⟨S, hS, hmot⟩ := exists_motion hτ δ hε'
  set M : ℝ := 5 * ε + 2 * (S + 7) * (T₁ + 4) + 4 * (S + 6) * (T₁ + 1) + C with hM
  have hT1 : 2 ≤ T₁ := hT.trans hTT
  have hM0 : 0 ≤ M := by positivity
  refine ⟨1 + 4 * M / ε, T₁, by linarith, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := by
    have : 0 ≤ 4 * M / ε := by positivity
    linarith
  have hNM : 4 * M ≤ N * ε := by
    have h1 : 4 * M / ε ≤ N := by linarith
    exact (div_le_iff₀ hε).1 h1
  have hN0 : 0 ≤ N := by linarith
  obtain ⟨ρ, hρ, hmo⟩ := hmot (N + T₁ + ε / 2 + 10) (by positivity)
  refine ⟨ρ, hρ, fun τ' o' P hτ' hP => ?_⟩
  have hP₀ : Tile τ (rot (τ - τ') '' P) := by
    have h1 := tile_rot hP (τ - τ')
    rwa [add_sub_cancel] at h1
  obtain ⟨s, t, htT, htT₁, hA⟩ := hfin _ hP₀ N hN1
  obtain ⟨a, q, c, ha0, ha1, hmap, hnear⟩ := hmo τ' o o' s hτ'
  have ht0 : 0 ≤ t := by linarith
  refine ⟨piece X a N t, sep_piece hX.1 hX.2.1, fun p hp => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := piece_coords hX.1 hX.2.1 hp
    exact ⟨h1, by linarith, h3⟩
  have hsub := bad_subset (B := T₁) (η := ε / 2) hP hX hT htT htT₁ hδ.le hε'.le hε1 hδε (by positivity) hN0 ha0 ha1 hmap hnear
  set R₁ := bRect (a - 4) 0 (N + 8) (ε / 2 + δ + ε') with hR₁
  set R₂ := bRect (s - 4) (-(T₁ + 4)) (S + 7) (T₁ + 4) with hR₂
  set R₃ := bRect (s + N - 3) (-(T₁ + 4)) (S + 7) (T₁ + 4) with hR₃
  set A := tileArea τ o (rot (τ - τ') '' P) s N t with hAdef
  have n1 : volume R₁ ≠ ⊤ := vol_rect_ne_top (a - 4) 0 (ε / 2 + δ + ε') (show 0 ≤ N + 8 by linarith)
  have n2 : volume R₂ ≠ ⊤ := vol_rect_ne_top (s - 4) (-(T₁ + 4)) (T₁ + 4) (show 0 ≤ S + 7 by linarith)
  have n3 : volume R₃ ≠ ⊤ := vol_rect_ne_top (s + N - 3) (-(T₁ + 4)) (T₁ + 4) (show 0 ≤ S + 7 by linarith)
  have f1 : volume (R₁ ∪ R₂ ∪ R₃ ∪ A) ≠ ⊤ :=
    measure_union_ne_top (measure_union_ne_top (measure_union_ne_top n1 n2) n3) (vol_tileArea_ne_top hP₀ hN0)
  have v1 : volume.real (blockBad τ' o' P N T₁ (ε / 2) (piece X a N t)) ≤ volume.real (R₁ ∪ R₂ ∪ R₃ ∪ A) := by
    refine ENNReal.toReal_mono f1 ((measure_mono hsub).trans ?_)
    rw [vol_mo_preimage]
  have v2 : volume.real (R₁ ∪ R₂ ∪ R₃ ∪ A) ≤ (N + 8) * (ε / 2 + δ + ε') + (S + 7) * (T₁ + 4) + (S + 7) * (T₁ + 4) + volume.real A := by
    have g1 := measureReal_union_le (μ := volume) (R₁ ∪ R₂ ∪ R₃) A
    have g2 := measureReal_union_le (μ := volume) (R₁ ∪ R₂) R₃
    have g3 := measureReal_union_le (μ := volume) R₁ R₂
    rw [vol_rect _ _ (by linarith) (by positivity), vol_rect _ _ (by linarith) (by linarith)] at g3
    rw [vol_rect _ _ (by linarith) (by linarith)] at g2
    linarith
  have hcount := ncard_strip_le (N := N) hX.1 hX.2.1 hS ht0 ha0 ha1
  have hcount' : √3 / 2 * ((strip X s N t).ncard : ℝ) ≤ √3 / 2 * ((piece X a N t).card : ℝ) + 4 * (S + 6) * (T₁ + 1) := by
    have g1 : √3 / 2 ≤ 1 := by linarith [Rep.sqrt3_le]
    have g2 : 0 ≤ √3 / 2 := by positivity
    have g3 : 4 * (S + 6) * (t + 1) ≤ 4 * (S + 6) * (T₁ + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have g4 : 0 ≤ 4 * (S + 6) * (t + 1) := by positivity
    calc √3 / 2 * ((strip X s N t).ncard : ℝ) ≤ √3 / 2 * ((piece X a N t).card + 4 * (S + 6) * (t + 1)) := mul_le_mul_of_nonneg_left hcount g2
      _ = √3 / 2 * ((piece X a N t).card : ℝ) + √3 / 2 * (4 * (S + 6) * (t + 1)) := by ring
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right g1 g4]
  have hsum' : δ + ε' ≤ ε / 8 := by linarith
  have hstrip : (N + 8) * (ε / 2 + δ + ε') ≤ (N + 8) * (ε / 2 + ε / 8) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have key : volume.real (blockBad τ' o' P N T₁ (ε / 2) (piece X a N t)) ≤
      (N + 8) * (ε / 2 + ε / 8) + 2 * ((S + 7) * (T₁ + 4)) + (√3 / 2 * ((piece X a N t).card : ℝ) + 4 * (S + 6) * (T₁ + 1) + N * (w τ - √3 / 4 + ε / 8) + C) := by
    linarith
  refine key.trans ?_
  rw [hM] at hNM
  nlinarith

end

end Exchange

end E99Hoop
