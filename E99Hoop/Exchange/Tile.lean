module

public import E99Hoop.Exchange.Setup
public import E99Hoop.Wall.LatSumCell

@[expose] public section

/-!
# Centred tiles of a unit lattice (Lean push HEXCH, helper A)

* `exists_tile`: the closed centred cell `{s·e θ + t·e(θ + π/3) : |s|, |t| ≤ 1/2}` is a `Tile θ`. The coordinates, the area and the covering come from
  `Wall/LatSumCell.lean` (push HWALL).
* `Tile.rot`: a turned tile is a tile of the turned lattice. `Tile.add_int_mul`: directions count modulo 60°.
* `rotLI`: the turn as a linear isometry (it preserves area); `mem_rot_image`, `volume_rot_image`.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Exchange

noncomputable section

/- ### Turns preserve area -/

/-- The turn by `t` as a linear isometry. -/
def rotLI (t : ℝ) : ℝ² ≃ₗᵢ[ℝ] ℝ² where
  toFun := rot t
  invFun := rot (-t)
  map_add' := rot_add t
  map_smul' c v := rot_smul t c v
  left_inv z := by
    have h := rot_rot_neg (-t) z
    rwa [neg_neg] at h
  right_inv z := rot_rot_neg t z
  norm_map' := norm_rot t

@[simp] theorem rotLI_apply (t : ℝ) (z : ℝ²) : rotLI t z = rot t z := rfl

theorem rot_neg_rot (t : ℝ) (z : ℝ²) : rot (-t) (rot t z) = z := (rotLI t).left_inv z

theorem mp_rot (t : ℝ) : MeasurePreserving (rot t) volume volume := (rotLI t).measurePreserving

theorem mem_rot_image {t : ℝ} {P : Set ℝ²} {z : ℝ²} : z ∈ rot t '' P ↔ rot (-t) z ∈ P := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [rot_neg_rot]
  · intro h
    exact ⟨_, h, rot_rot_neg t z⟩

theorem rot_image_eq (t : ℝ) (P : Set ℝ²) : rot t '' P = rot (-t) ⁻¹' P := Set.ext fun _ => mem_rot_image

theorem volume_rot_image (t : ℝ) {P : Set ℝ²} (hP : NullMeasurableSet P) : volume (rot t '' P) = volume P := by
  rw [rot_image_eq, (mp_rot (-t)).measure_preimage hP]

theorem rot_mem_latVec {θ : ℝ} {v : ℝ²} (t : ℝ) (hv : v ∈ latVec θ) : rot t v ∈ latVec (θ + t) := by
  obtain ⟨a, b, rfl⟩ := hv
  refine ⟨a, b, ?_⟩
  rw [rot_add, rot_smul, rot_smul, rot_e, rot_e, add_right_comm θ (π / 3) t]

/- ### Tiles -/

/-- **There is a centred tile** at every direction: the closed centred unit cell. -/
theorem exists_tile (θ : ℝ) : ∃ P, Tile θ P := by
  have hIcc : volume (Set.Icc (-(1 / 2) : ℝ) (1 / 2)) = 1 := by
    rw [Real.volume_Icc]
    norm_num
  have hIoo : volume (Set.Ioo (-(1 / 2) : ℝ) (1 / 2)) = 1 := by
    rw [Real.volume_Ioo]
    norm_num
  refine ⟨LatK.box θ (Set.Icc (-(1 / 2)) (1 / 2)), ⟨LatK.measurableSet_box θ measurableSet_Icc, ?_, fun z hz => LatK.norm_le_of_mem_box hz,
    LatK.volume_box θ measurableSet_Icc hIcc, fun o z => ?_, ?_⟩⟩
  · rintro z ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [LatK.cu_neg, LatK.cv_neg] <;> linarith
  · obtain ⟨p, hp, h⟩ := LatK.tile_Ico.exists_site θ o z
    have h1 := (h p hp).2 rfl
    exact ⟨p, hp, Set.Ico_subset_Icc_self h1.1, Set.Ico_subset_Icc_self h1.2⟩
  · rintro v ⟨a, b, rfl⟩ hv
    have hsub : LatK.box θ (Set.Ioo (-(1 / 2)) (1 / 2)) ⊆ LatK.box θ (Set.Icc (-(1 / 2)) (1 / 2)) := fun z hz =>
      ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2⟩
    have h0 : volume (LatK.box θ (Set.Icc (-(1 / 2)) (1 / 2)) \ LatK.box θ (Set.Ioo (-(1 / 2)) (1 / 2))) = 0 := by
      rw [measure_sdiff hsub (LatK.measurableSet_box θ measurableSet_Ioo).nullMeasurableSet
        (by rw [LatK.volume_box θ measurableSet_Ioo hIoo]; exact ENNReal.ofReal_ne_top), LatK.volume_box θ measurableSet_Icc hIcc,
        LatK.volume_box θ measurableSet_Ioo hIoo, tsub_self]
    refine measure_mono_null ?_ h0
    rintro z ⟨hz, hz2⟩
    refine ⟨hz, fun hz3 => hv ?_⟩
    obtain ⟨h1, h2⟩ := hz2
    obtain ⟨c1, c2⟩ := LatK.coord_comb θ a b
    rw [LatK.cu_sub, c1] at h1
    rw [LatK.cv_sub, c2] at h2
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hz3
    have key : ∀ (x : ℝ) (m : ℤ), -(1 / 2) < x → x < 1 / 2 → x - m ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) → m = 0 := by
      rintro x m m1 m2 ⟨m3, m4⟩
      have n1 : (m : ℝ) < 1 := by linarith
      have n2 : (-1 : ℝ) < m := by linarith
      have n3 : m < 1 := by exact_mod_cast n1
      have n4 : -1 < m := by exact_mod_cast n2
      omega
    rw [key _ a k1 k2 h1, key _ b k3 k4 h2]
    simp

/-- **A turned tile** is a tile of the turned lattice. -/
theorem Tile.rot {θ : ℝ} {P : Set ℝ²} (h : Tile θ P) (t : ℝ) : Tile (θ + t) (E99Hoop.rot t '' P) := by
  have back : ∀ v ∈ latVec (θ + t), E99Hoop.rot (-t) v ∈ latVec θ := fun v hv => by
    have h1 := rot_mem_latVec (-t) hv
    rwa [add_neg_cancel_right] at h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rot_image_eq]
    exact (mp_rot (-t)).measurable h.meas
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨-x, h.symm x hx, ?_⟩
    have h1 := rot_smul t (-1) x
    rwa [neg_one_smul, neg_one_smul] at h1
  · rintro _ ⟨x, hx, rfl⟩
    rw [norm_rot]
    exact h.small x hx
  · rw [volume_rot_image t h.meas.nullMeasurableSet, h.vol]
  · intro o z
    obtain ⟨x, hx, hzx⟩ := h.cover (E99Hoop.rot (-t) o) (E99Hoop.rot (-t) z)
    refine ⟨E99Hoop.rot t x, ?_, ?_⟩
    · have h1 := rot_mem_unitLattice t hx
      rwa [rot_rot_neg] at h1
    · rw [mem_rot_image, rot_sub, rot_neg_rot]
      exact hzx
  · intro v hv hv0
    have h1 : E99Hoop.rot (-t) v ≠ 0 := fun h0 => hv0 (by
      rw [← norm_eq_zero, norm_rot, norm_eq_zero] at h0
      exact h0)
    have h2 := h.null _ (back v hv) h1
    have h3 : E99Hoop.rot t '' P ∩ {z | z - v ∈ E99Hoop.rot t '' P} = E99Hoop.rot (-t) ⁻¹' (P ∩ {z | z - E99Hoop.rot (-t) v ∈ P}) := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, mem_rot_image, rot_sub]
    rw [h3, (mp_rot (-t)).measure_preimage]
    · exact h2
    · have c : Measurable fun z : ℝ² => z - E99Hoop.rot (-t) v := by fun_prop
      exact (h.meas.inter (c h.meas)).nullMeasurableSet

/-- Directions of tiles count modulo 60°. -/
theorem Tile.add_int_mul {θ : ℝ} {P : Set ℝ²} (h : Tile θ P) (k : ℤ) : Tile (θ + k * (π / 3)) P :=
  ⟨h.meas, h.symm, h.small, h.vol, fun o z => by
    rw [unitLattice_add_int_mul]
    exact h.cover o z, fun v hv => by
    rw [latVec_add_int_mul] at hv
    exact h.null v hv⟩

theorem Tile.volume_ne_top {θ : ℝ} {P : Set ℝ²} (h : Tile θ P) : volume P ≠ ⊤ := by
  rw [h.vol]
  exact ENNReal.ofReal_ne_top

theorem Tile.real {θ : ℝ} {P : Set ℝ²} (h : Tile θ P) : volume.real P = √3 / 2 := by
  rw [measureReal_def, h.vol, ENNReal.toReal_ofReal (by positivity)]

end

end Exchange

end E99Hoop
