module

public import E99Hoop.Slim.S12.Statements
public import E99Hoop.Box.Move

@[expose] public section

/-!
# The rim copy in any frame

`rimSlab_of`: the isometry `Rs.fr` takes the frame `z₀, φ` with the rim at the level 0 to the frame of the axes with the rim at the height `k + 1`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Slim.S12

noncomputable section

open Box.Mo

namespace Rs

/-- `z ↦ rot (-φ) (z - z₀) + (0, t)`. -/
def fr (z₀ : ℝ²) (φ t : ℝ) : ℝ² ≃ᵃⁱ[ℝ] ℝ² := ((shift (-z₀)).trans (Box.Mo.turn (-φ))).trans (shift !₂[0, t])

variable {z₀ : ℝ²} {φ t : ℝ}

theorem fr_coord (z : ℝ²) : fr z₀ φ t z 0 = pos z₀ φ z ∧ fr z₀ φ t z 1 = lvl z₀ φ z + t := by
  change (!₂[0, t] + rot (-φ) (-z₀ + z)) 0 = _ ∧ (!₂[0, t] + rot (-φ) (-z₀ + z)) 1 = _
  rw [Price.pos_eq, Price.lvl_eq]
  constructor <;> simp [rot] <;> ring

theorem fr_slab {l a c a' c' : ℝ} (ha : a + t = a') (hc : c + t = c') : fr z₀ φ t '' slab z₀ φ l a c = slab 0 0 l a' c' :=
  image_eq_of fun z => by
    obtain ⟨h0, h1⟩ := fr_coord (z₀ := z₀) (φ := φ) (t := t) z
    rw [mem_slab, mem_slab, Price.pos_eq, Price.lvl_eq]
    simp only [PiLp.zero_apply, sub_zero, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, zero_add, h0, h1, ← ha, ← hc, add_le_add_iff_right]

theorem fr_lattice (θ : ℝ) (o : ℝ²) : fr z₀ φ t '' unitLattice θ o = unitLattice (θ - φ) (!₂[0, t] + rot (-φ) (-z₀ + o)) := by
  rw [sub_eq_add_neg, ← shift_lattice, ← turn_lattice, ← shift_lattice, Set.image_image, Set.image_image]
  rfl

end Rs

open Rs

/-- **The rim copy in any frame**, from the one in its own frame. -/
theorem rimSlab_of (h : RimFlat) : RimSlab := by
  obtain ⟨C, hC, η₀, hη₀, h⟩ := h
  refine ⟨C, hC, η₀, hη₀, fun τ₀ hτ₀ η hη hη1 => ?_⟩
  obtain ⟨r, hr, R₁, h⟩ := h τ₀ hτ₀ η hη hη1
  refine ⟨r, hr, R₁, fun Y 𝒯 z₀ φ ℓ k m θ τ x₀ o hs hd ha h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_⟩
  have hc := fr_coord (z₀ := z₀) (φ := φ) (t := k + 1)
  have key := h (mv (fr z₀ φ (k + 1)) Y) (mvT (fr z₀ φ (k + 1)) 𝒯) ℓ k m (θ - φ) τ x₀ (!₂[0, k + 1] + rot (-φ) (-z₀ + o)) (sep_mv hs) (isDelaunay_mv hd)
    (fun T hT => by
      obtain ⟨S, hS, rfl⟩ := mem_mvT.1 hT
      exact admissibleF_mv (ha S hS)) h1 h2 h3
    (fun w hw h => by
      rw [hull_mv] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      rw [(hc z).1] at h
      rw [(hc z).2]
      linarith [h4 z hz h])
    (fun w w1 w2 w3 => by
      obtain ⟨z, rfl⟩ := (fr z₀ φ (k + 1)).surjective w
      rw [(hc z).1] at w1
      rw [(hc z).2] at w2 w3
      rw [hull_mv]
      exact ⟨z, h5 (mem_slab.2 ⟨w1, by linarith, by linarith⟩), rfl⟩)
    (by
      rw [← fr_lattice, ← fr_slab (z₀ := z₀) (φ := φ) (t := k + 1) (a := 9 - 4 * k) (c := -(2 * k + 1)) (by ring) (by ring)]
      exact fits_mv h6)
    (fun j hj => by
      obtain ⟨q, q1, q2, q3, q4⟩ := h7 j hj
      refine ⟨_, mem_mv_of q1, ?_, by rwa [(hc q).1], by rw [(hc q).2]; linarith⟩
      rw [hull_mv]
      exact ((fr z₀ φ (k + 1)).toHomeomorph.image_frontier (hull Y)).subset ⟨q, q2, rfl⟩) h8 h9
  rwa [← fr_slab (z₀ := z₀) (φ := φ) (t := k + 1) (a := -(4 * k + 1)) (c := η) (by ring) (by ring), exIn_mv hd] at key

end

end E99Hoop.Slim.S12
