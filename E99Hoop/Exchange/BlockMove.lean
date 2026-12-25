module

public import E99Hoop.Exchange.Setup
public import E99Hoop.Wall.Slides
public import E99Hoop.Wall.Repeat

@[expose] public section

/-!
# The motion that lays a lattice of nearly the right tilt on the lattice of the wall (Lean push HEXCH, helper B)

* `Blk.mo q θ c x = q + rot θ (x - c)`: a motion; it keeps distances and areas (`Blk.vol_mo_preimage`).
* `Blk.tile_rot`: a tile, turned, is a tile for the turned lattices.
* `Blk.exists_motion`: at a good tilt `τ` some length `S` of slides serves all near tilts: the motion takes `unitLattice τ' o'` into `unitLattice τ o`, and near the
  origin it is the shift by `(a, δ)` up to `ε`, with `a ∈ [s, s + S]`.
* `Blk.height_ge`: a site at distance < 1 from a point of the wall, moved up by `δ`, isn't deeper than the wall's own points (the trick of `Rep.Slid.far`, turned round).

Used: `slides_from`, `Slides.exists_near`, `norm_rot_sub_le` (`Wall/Slides.lean`), `Rep.abs_coord_zero_le`, `Rep.abs_coord_one_le` (`Wall/RepeatCore.lean`).
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Exchange

noncomputable section

namespace Blk

/-- The turn by `θ` as a linear isometry. -/
def rotL (θ : ℝ) : ℝ² ≃ₗᵢ[ℝ] ℝ² where
  toFun := rot θ
  invFun := rot (-θ)
  map_add' := rot_add θ
  map_smul' := fun c v => rot_smul θ c v
  left_inv := fun z => by
    have h := rot_rot_neg (-θ) z
    rwa [neg_neg] at h
  right_inv := fun z => rot_rot_neg θ z
  norm_map' := norm_rot θ

theorem coe_rotL (θ : ℝ) : (rotL θ : ℝ² → ℝ²) = rot θ := rfl

theorem vol_rot_preimage (θ : ℝ) (s : Set ℝ²) : volume (rot θ ⁻¹' s) = volume s :=
  MeasurePreserving.measure_preimage_equiv (f := (rotL θ).toMeasurableEquiv) (rotL θ).measurePreserving s

theorem rot_image_eq (θ : ℝ) (s : Set ℝ²) : rot θ '' s = rot (-θ) ⁻¹' s := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h := rot_rot_neg (-θ) x
    rw [neg_neg] at h
    rwa [Set.mem_preimage, h]
  · exact fun hz => ⟨rot (-θ) z, hz, rot_rot_neg θ z⟩

theorem vol_rot_image (θ : ℝ) (s : Set ℝ²) : volume (rot θ '' s) = volume s := by
  rw [rot_image_eq, vol_rot_preimage]

theorem measurable_rot (θ : ℝ) : Measurable (rot θ) := (rotL θ).continuous.measurable

theorem rot_neg_rot (θ : ℝ) (z : ℝ²) : rot (-θ) (rot θ z) = z := by
  have h := rot_rot_neg (-θ) z
  rwa [neg_neg] at h

theorem rot_neg' (θ : ℝ) (z : ℝ²) : rot θ (-z) = -rot θ z := map_neg (rotL θ) z

theorem rot_mem_latVec {θ : ℝ} {v : ℝ²} (β : ℝ) (hv : v ∈ latVec θ) : rot β v ∈ latVec (θ + β) := by
  obtain ⟨a, b, rfl⟩ := hv
  refine ⟨a, b, ?_⟩
  rw [rot_add, rot_smul, rot_smul, rot_e, rot_e, add_right_comm θ (π / 3) β]

/-- **A tile, turned, is a tile for the turned lattices.** -/
theorem tile_rot {θ : ℝ} {P : Set ℝ²} (h : Tile θ P) (t : ℝ) : Tile (θ + t) (rot t '' P) where
  meas := by
    rw [rot_image_eq]
    exact measurable_rot _ h.meas
  symm := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨-z, h.symm z hz, rot_neg' t z⟩
  small := by
    rintro _ ⟨z, hz, rfl⟩
    rw [norm_rot]
    exact h.small z hz
  vol := by rw [vol_rot_image, h.vol]
  cover := by
    intro o z
    obtain ⟨x, hx, hz⟩ := h.cover (rot (-t) o) (rot (-t) z)
    refine ⟨rot t x, ?_, rot (-t) z - x, hz, ?_⟩
    · have h1 := rot_mem_unitLattice t hx
      rwa [rot_rot_neg] at h1
    · rw [rot_sub, rot_rot_neg]
  null := by
    intro v hv hv0
    have hv' : rot (-t) v ∈ latVec θ := by
      have h1 := rot_mem_latVec (-t) hv
      rwa [add_neg_cancel_right] at h1
    have hv0' : rot (-t) v ≠ 0 := by
      intro h1
      have h2 := norm_rot (-t) v
      rw [h1, norm_zero] at h2
      exact hv0 (norm_eq_zero.1 h2.symm)
    have h1 := h.null _ hv' hv0'
    refine le_antisymm ?_ zero_le
    rw [← h1, ← vol_rot_image t (P ∩ {z | z - rot (-t) v ∈ P})]
    refine measure_mono ?_
    rintro _ ⟨⟨z, hz, rfl⟩, y, hy, hyz⟩
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    have h2 : z - rot (-t) v = y := by
      have h3 := congrArg (rot (-t)) hyz
      rw [rot_neg_rot, rot_sub, rot_neg_rot] at h3
      exact h3.symm
    rw [Set.mem_ofPred_eq, h2]
    exact hy

/-- The motion that turns by `θ` and takes `c` to `q`. -/
def mo (q : ℝ²) (θ : ℝ) (c x : ℝ²) : ℝ² := q + rot θ (x - c)

theorem mo_sub (q : ℝ²) (θ : ℝ) (c x y : ℝ²) : mo q θ c x - mo q θ c y = rot θ (x - y) := by
  rw [mo, mo, add_sub_add_left_eq_sub, ← rot_sub, sub_sub_sub_cancel_right]

/-- A motion keeps areas. -/
theorem vol_mo_preimage (q : ℝ²) (θ : ℝ) (c : ℝ²) (s : Set ℝ²) : volume (mo q θ c ⁻¹' s) = volume s := by
  have h1 : mo q θ c ⁻¹' s = (fun x => x - c) ⁻¹' (rot θ ⁻¹' ((fun x => q + x) ⁻¹' s)) := rfl
  have h2 : (fun x : ℝ² => x - c) = fun x => x + -c := by
    funext x
    exact sub_eq_add_neg x c
  rw [h1, h2, measure_preimage_add_right, vol_rot_preimage, measure_preimage_add]

theorem mo_mem {τ τ' : ℝ} {q c o x : ℝ²} (hq : q ∈ unitLattice τ o) (hx : x ∈ unitLattice τ' c) : mo q (τ - τ') c x ∈ unitLattice τ o := by
  refine add_mem_unitLattice hq ?_
  have h := rot_mem_latVec (τ - τ') (mem_unitLattice_iff_sub.1 hx)
  rwa [add_sub_cancel] at h

/-- **The motion.** At a good tilt `τ` there is a length `S` of slides so that for every radius `R` and all tilts `τ'` near `τ` the lattices of tilt `τ'` are taken into
`unitLattice τ o` by a turn by `τ - τ'` that near the origin is the shift by `(a, δ)` up to `ε`, with `a` in any given stretch of length `S`. -/
theorem exists_motion {τ : ℝ} (hτ : GoodTilt τ) (δ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ R : ℝ, 0 ≤ R → ∃ ρ > 0, ∀ (τ' : ℝ) (o o' : ℝ²) (s : ℝ), |τ' - τ| ≤ ρ →
      ∃ (a : ℝ) (q c : ℝ²), s ≤ a ∧ a ≤ s + S ∧ (∀ x ∈ unitLattice τ' o', mo q (τ - τ') c x ∈ unitLattice τ o) ∧
        ∀ x : ℝ², ‖x‖ ≤ R → ‖mo q (τ - τ') c x - x - !₂[a, δ]‖ ≤ ε := by
  obtain ⟨S, hS, hs⟩ := slides_from hτ (half_pos hε)
  refine ⟨S, hS, fun R hR => ⟨ε / 2 / (R + 2), by positivity, fun τ' o o' s hτ' => ?_⟩⟩
  obtain ⟨l₀, hl₀, hc⟩ := Slides.exists_near τ' o'
  set c := o' + l₀ with hcdef
  have hcL : unitLattice τ' c = unitLattice τ' o' := unitLattice_eq_of_mem (add_mem_unitLattice (self_mem_unitLattice τ' o') hl₀)
  obtain ⟨a, ha0, ha1, l, hl, hal⟩ := hs s (o - c - !₂[0, δ])
  refine ⟨a, o + l, c, ha0, ha1, fun x hx => ?_, fun x hx => ?_⟩
  · rw [← hcL] at hx
    exact mo_mem (add_mem_unitLattice (self_mem_unitLattice τ o) hl) hx
  · have e1 : (!₂[a, δ] : ℝ²) = !₂[a, 0] + !₂[0, δ] := by apply ext2 <;> simp
    have e2 : mo (o + l) (τ - τ') c x - x - !₂[a, δ] = (rot (τ - τ') (x - c) - (x - c)) - (!₂[a, 0] - (o - c - !₂[0, δ]) - l) := by
      rw [mo, e1]
      abel
    have h1 : ‖rot (τ - τ') (x - c) - (x - c)‖ ≤ ε / 2 := by
      refine (norm_rot_sub_le _ _).trans ?_
      have h2 : ‖x - c‖ ≤ R + 2 := (norm_sub_le _ _).trans (add_le_add hx hc)
      rw [abs_sub_comm]
      calc |τ' - τ| * ‖x - c‖ ≤ ε / 2 / (R + 2) * (R + 2) := mul_le_mul hτ' h2 (norm_nonneg _) (by positivity)
        _ = ε / 2 := div_mul_cancel₀ _ (by linarith)
    rw [e2]
    exact (norm_sub_le _ _).trans (by linarith)

/-- **Two points.** `X` is a wall over `Λ` of skin depth `T ≤ t`, `p ∈ X` a point of depth `≤ t`, `y ∈ Λ` the image of a site `x`, moved by `(a, δ)` up to `ε`.
If `x` is at distance < 1 from `p` slid back by `a`, then `y` has depth `≤ t` too. -/
theorem height_ge {Λ X : Set ℝ²} {T t a δ ε : ℝ} (hX : IsWallBelow Λ X T) (hTt : T ≤ t) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hδε : (1 + ε) ^ 2 ≤ 1 + δ ^ 2)
    {p x y : ℝ²} (hp : p ∈ X) (hpt : -t ≤ p 1) (hy : y ∈ Λ) (hxy : ‖y - x - !₂[a, δ]‖ ≤ ε) (hd : dist x (p - !₂[a, 0]) < 1) : -t ≤ y 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have hyX : y ∈ X := (hX.2.2 y (by linarith)).2 hy
  have hne : p ≠ y := fun h => by
    rw [h] at hpt
    linarith
  have h1 : 1 ≤ ‖p - y‖ := by
    rw [← dist_eq_norm]
    exact hX.1 p hp y hyX hne
  have h2 : 0 ≤ (p - y) 1 := by
    rw [PiLp.sub_apply]
    linarith
  have h3 : 1 + ε ≤ ‖(p - y) + !₂[0, δ]‖ := by
    refine (sq_le_sq₀ (by linarith) (norm_nonneg _)).1 (hδε.trans ?_)
    have h5 : ‖(p - y) + !₂[0, δ]‖ ^ 2 = ‖p - y‖ ^ 2 + 2 * δ * (p - y) 1 + δ ^ 2 := by
      rw [norm_sq_eq, norm_sq_eq]
      simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [h5]
    have h6 := mul_nonneg hδ h2
    nlinarith
  have h4 : p - !₂[a, 0] - x = ((p - y) + !₂[0, δ]) + (y - x - !₂[a, δ]) := by
    have e1 : (!₂[a, δ] : ℝ²) = !₂[a, 0] + !₂[0, δ] := by apply ext2 <;> simp
    rw [e1]
    abel
  rw [dist_comm, dist_eq_norm, h4] at hd
  have h5 := norm_sub_le ((p - y) + !₂[0, δ] + (y - x - !₂[a, δ])) (y - x - !₂[a, δ])
  rw [add_sub_cancel_right] at h5
  linarith

end Blk

end

end Exchange

end E99Hoop
