module

public import E99Hoop.ShortRun.Parts
public import E99Hoop.Box.Move

@[expose] public section

/-!
# The price of a boundary in a rectangle, 2: the frame (Lean push HRIM, helper B)

`St.fr z₀ φ` is the motion that takes `z₀` to 0 and the direction `φ` to 0: the coordinates of `fr z₀ φ z` are `pos z₀ φ z` and `lvl z₀ φ z`. It takes `win z₀ φ …` to the closed
rectangle `St.cbox …` and `unitLattice θ o` to a lattice of direction `θ - φ`. The motions of finite sets, triangulations, excess and fits are those of `Box/Move.lean`
(push HBOX, helper D).
Rows proposed (the registry holds the reviewed verdict): none.
-/

open scoped EuclideanGeometry
open Real MeasureTheory Filter

namespace E99Hoop.ShortRun

open Rim Price Box.Mo

noncomputable section

namespace St

/-- The closed rectangle. -/
def cbox (t₁ t₂ y₁ y₂ : ℝ) : Set ℝ² := {z | (t₁ ≤ z 0 ∧ z 0 ≤ t₂) ∧ y₁ ≤ z 1 ∧ z 1 ≤ y₂}

/-- The frame. -/
def fr (z₀ : ℝ²) (φ : ℝ) : ℝ² ≃ᵃⁱ[ℝ] ℝ² := (shift (-z₀)).trans (Box.Mo.turn (-φ))

theorem fr_apply (z₀ : ℝ²) (φ : ℝ) (z : ℝ²) : fr z₀ φ z = rot (-φ) (-z₀ + z) := rfl

theorem fr_zero (z₀ : ℝ²) (φ : ℝ) (z : ℝ²) : fr z₀ φ z 0 = pos z₀ φ z := by
  rw [fr_apply, pos_eq]
  simp only [rot, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, J_zero_coord, smul_eq_mul, Real.cos_neg, Real.sin_neg]
  ring

theorem fr_one (z₀ : ℝ²) (φ : ℝ) (z : ℝ²) : fr z₀ φ z 1 = lvl z₀ φ z := by
  rw [fr_apply, lvl_eq]
  simp only [rot, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, J_one_coord, smul_eq_mul, Real.cos_neg, Real.sin_neg]
  ring

theorem fr_win (z₀ : ℝ²) (φ t₁ t₂ y₁ y₂ : ℝ) : fr z₀ φ '' win z₀ φ t₁ t₂ y₁ y₂ = cbox t₁ t₂ y₁ y₂ :=
  image_eq_of fun z => by
    unfold cbox win
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, fr_zero, fr_one]

theorem fr_lattice (z₀ : ℝ²) (φ θ : ℝ) (o : ℝ²) : fr z₀ φ '' unitLattice θ o = unitLattice (θ - φ) (rot (-φ) (-z₀ + o)) := by
  have h1 : fr z₀ φ '' unitLattice θ o = Box.Mo.turn (-φ) '' (shift (-z₀) '' unitLattice θ o) := by
    rw [Set.image_image]
    rfl
  rw [h1, shift_lattice, turn_lattice, sub_eq_add_neg]

/-- A fit on a window, seen in the frame. -/
theorem fr_fits {z₀ : ℝ²} {φ θ t₁ t₂ y₁ y₂ σ m : ℝ} {o : ℝ²} {Y : Finset ℝ²} (h : Fits (unitLattice θ o) Y (win z₀ φ t₁ t₂ y₁ y₂) σ m) :
    Fits (unitLattice (θ - φ) (rot (-φ) (-z₀ + o))) (mv (fr z₀ φ) Y : Finset ℝ²) (cbox t₁ t₂ y₁ y₂) σ m := by
  rw [← fr_lattice, ← fr_win z₀]
  exact fits_mv h

theorem fr_exIn {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} (h : IsDelaunay Y 𝒯) (z₀ : ℝ²) (φ t₁ t₂ y₁ y₂ : ℝ) :
    exIn (mvT (fr z₀ φ) 𝒯) (cbox t₁ t₂ y₁ y₂) = exIn 𝒯 (win z₀ φ t₁ t₂ y₁ y₂) := by
  rw [← fr_win z₀ φ, exIn_mv h]

theorem fr_admissible {𝒯 : Finset (Finset ℝ²)} (z₀ : ℝ²) (φ : ℝ) (h : ∀ T ∈ 𝒯, AdmissibleF T) : ∀ T ∈ mvT (fr z₀ φ) 𝒯, AdmissibleF T := by
  intro T hT
  obtain ⟨S, hS, rfl⟩ := mem_mvT.1 hT
  exact admissibleF_mv (h S hS)

theorem fr_hull {Y : Finset ℝ²} {z₀ : ℝ²} {φ t₁ t₂ y₁ y₂ : ℝ} (h : win z₀ φ t₁ t₂ y₁ y₂ ⊆ hull Y) : cbox t₁ t₂ y₁ y₂ ⊆ hull (mv (fr z₀ φ) Y) := by
  rw [hull_mv, ← fr_win z₀ φ]
  exact Set.image_mono h

/-- An open rectangle at the scale `S` lies in the closed one. -/
theorem scaled_box_subset {S : ℝ} (hS : 0 < S) (t₁ t₂ y₁ y₂ : ℝ) : scaled S (box t₁ t₂ y₁ y₂) ⊆ cbox (t₁ * S) (t₂ * S) (y₁ * S) (y₂ * S) := by
  rintro z ⟨⟨h1, h2⟩, h3, h4⟩
  simp only [PiLp.smul_apply, smul_eq_mul] at h1 h2 h3 h4
  rw [inv_mul_eq_div] at h1 h2 h3 h4
  exact ⟨⟨((lt_div_iff₀ hS).1 h1).le, ((div_lt_iff₀ hS).1 h2).le⟩, ((lt_div_iff₀ hS).1 h3).le, ((div_lt_iff₀ hS).1 h4).le⟩

theorem isOpen_box (t₁ t₂ y₁ y₂ : ℝ) : IsOpen (box t₁ t₂ y₁ y₂) := by
  have c : ∀ i : Fin 2, Continuous fun w : ℝ² => w i := fun i => by fun_prop
  exact ((isOpen_lt continuous_const (c 0)).inter (isOpen_lt (c 0) continuous_const)).inter
    ((isOpen_lt continuous_const (c 1)).inter (isOpen_lt (c 1) continuous_const))

theorem isBounded_box (t₁ t₂ y₁ y₂ : ℝ) : Bornology.IsBounded (box t₁ t₂ y₁ y₂) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℝ²)) (r := (|t₁| + |t₂|) + (|y₁| + |y₂|))).subset ?_
  rintro p ⟨⟨h1, h2⟩, h3, h4⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have a0 : |p 0| ≤ |t₁| + |t₂| := abs_le.2 ⟨by linarith [neg_abs_le t₁, abs_nonneg t₂], by linarith [le_abs_self t₂, abs_nonneg t₁]⟩
  have a1 : |p 1| ≤ |y₁| + |y₂| := abs_le.2 ⟨by linarith [neg_abs_le y₁, abs_nonneg y₂], by linarith [le_abs_self y₂, abs_nonneg y₁]⟩
  refine le_trans ?_ (add_le_add a0 a1)
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [norm_sq_eq, add_sq, sq_abs, sq_abs]
  nlinarith [mul_nonneg (abs_nonneg (p 0)) (abs_nonneg (p 1))]

theorem box_subset {t₁ t₂ y₁ y₂ t₁' t₂' y₁' y₂' : ℝ} (h1 : t₁' ≤ t₁) (h2 : t₂ ≤ t₂') (h3 : y₁' ≤ y₁) (h4 : y₂ ≤ y₂') : box t₁ t₂ y₁ y₂ ⊆ box t₁' t₂' y₁' y₂' :=
  fun _ h => ⟨⟨h1.trans_lt h.1.1, h.1.2.trans_le h2⟩, h3.trans_lt h.2.1, h.2.2.trans_le h4⟩

end St

end

end E99Hoop.ShortRun
