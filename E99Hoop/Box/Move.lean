module

public import E99Hoop.Box.Defs
public import E99Hoop.Interfaces.WallFacts
public import E99Hoop.Interfaces.WEven
public import E99Hoop.Price.Coords

@[expose] public section

/-!
# Rigid motions of finite sets, triangulations, lattices, slabs and boxes (Lean push HBOX, helper D)

For an affine isometry `f` of the plane: `mv f T` is the image of a finite set, `mvT f 𝒯` that of a family of vertex sets. Moved are `Sep`, `IsDelaunay`, `AdmissibleF`,
`exF`, `centroid`, `CleanOn`, `exIn`, `Fits` (`sep_mv`, …, `fits_mv`).
Three motions: `shift v` (`z ↦ v + z`), `turn β` (`z ↦ rot β z`), `mirr` (`(x, y) ↦ (-x, y)`), with their images of `unitLattice`, `slab` and (the first two) `boxPart`.

* **`goodBox_turn`**: a good box turned by `γ` is a good box of the direction `β + γ`; **`goodBox_zero`**: turned by `-β` it has the direction 0, with the same excess `exIn_box_zero`.
* `tiltDist_neg_neg`, `tiltDist_neg_pi_six`, `tiltDist_add_right`.

After `Zigzag/SupplyTurn.lean` (push HZIG, turns about 0). Used: `mir` (`Interfaces/WEven.lean`), `tiltDist_add_int` (`Interfaces/WallFacts.lean`).
Rows proposed (the registry holds the reviewed verdict): none.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Box

noncomputable section

namespace Mo

/- ### An affine isometry -/

open Classical in
/-- The image of a finite set. -/
def mv (f : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (T : Finset ℝ²) : Finset ℝ² := T.image f

open Classical in
/-- The image of a family of vertex sets. -/
def mvT (f : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (𝒯 : Finset (Finset ℝ²)) : Finset (Finset ℝ²) := 𝒯.image (mv f)

variable {f : ℝ² ≃ᵃⁱ[ℝ] ℝ²} {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)}

theorem coe_mv (f : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (T : Finset ℝ²) : ((mv f T : Finset ℝ²) : Set ℝ²) = f '' (T : Set ℝ²) := by
  classical
  unfold mv
  exact Finset.coe_image

theorem mem_mv {T : Finset ℝ²} {x : ℝ²} : x ∈ mv f T ↔ ∃ t ∈ T, f t = x := by
  classical
  unfold mv
  exact Finset.mem_image

theorem mem_mv_of {T : Finset ℝ²} {x : ℝ²} (h : x ∈ T) : f x ∈ mv f T := mem_mv.2 ⟨x, h, rfl⟩

theorem mem_mvT {T : Finset ℝ²} : T ∈ mvT f 𝒯 ↔ ∃ S ∈ 𝒯, mv f S = T := by
  classical
  unfold mvT
  exact Finset.mem_image

theorem mv_injective (f : ℝ² ≃ᵃⁱ[ℝ] ℝ²) : Function.Injective (mv f) := by
  classical
  exact Finset.image_injective f.injective

theorem card_mv (f : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (T : Finset ℝ²) : (mv f T).card = T.card := by
  classical
  exact Finset.card_image_of_injective _ f.injective

/-- `f` is its linear part plus a constant. -/
theorem apply_eq (f : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (z : ℝ²) : f z = f.linearIsometryEquiv z + f 0 := by
  have h := f.map_vadd 0 z
  rwa [vadd_eq_add, add_zero, vadd_eq_add] at h

theorem hull_mv (f : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (T : Finset ℝ²) : hull (mv f T) = f '' hull T := by
  rw [hull, coe_mv]
  exact (f.toAffineEquiv.toAffineMap.image_convexHull (T : Set ℝ²)).symm

theorem interior_image (f : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (s : Set ℝ²) : interior (f '' s) = f '' interior s := (f.toHomeomorph.image_interior s).symm

theorem volume_image (f : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (s : Set ℝ²) : volume (f '' s) = volume s := by
  have h1 : f '' s = (fun z => z + f 0) '' (f.linearIsometryEquiv '' s) := by
    rw [Set.image_image]
    exact Set.image_congr fun z _ => apply_eq f z
  rw [h1, Set.image_add_right, measure_preimage_add_right, LinearIsometryEquiv.image_eq_preimage_symm]
  exact MeasurePreserving.measure_preimage_equiv (f := f.linearIsometryEquiv.symm.toMeasurableEquiv) f.linearIsometryEquiv.symm.measurePreserving s

theorem exF_mv (f : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (T : Finset ℝ²) : exF (mv f T) = exF T := by
  have h := hull_mv f T
  unfold hull at h
  rw [exF, exF, triVol, triVol, h, volume_image]

theorem centroid_mv (f : ℝ² ≃ᵃⁱ[ℝ] ℝ²) {T : Finset ℝ²} (hT : T.card = 3) : centroid (mv f T) = f (centroid T) := by
  classical
  have h : ∑ t ∈ mv f T, t = f.linearIsometryEquiv (∑ t ∈ T, t) + (3 : ℝ) • f 0 := by
    unfold mv
    rw [Finset.sum_image fun x _ y _ h => f.injective h, map_sum, Finset.sum_congr rfl fun t _ => apply_eq f t, Finset.sum_add_distrib, Finset.sum_const, hT]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  rw [centroid, centroid, h, apply_eq f (_ • _), map_smul, smul_add, smul_smul]
  norm_num

theorem admissibleF_mv {T : Finset ℝ²} (h : AdmissibleF T) : AdmissibleF (mv f T) := by
  obtain ⟨p, q, r, h1, h2⟩ := h
  refine ⟨f p, f q, f r, ?_, h2.map f f.dist_map⟩
  rw [coe_mv, h1, Set.image_insert_eq, Set.image_pair]

theorem sep_mv (h : Sep (Y : Set ℝ²)) : Sep ((mv f Y : Finset ℝ²) : Set ℝ²) := by
  rw [coe_mv]
  exact h.image f.dist_map

theorem iUnion_mvT (f : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (𝒯 : Finset (Finset ℝ²)) : ⋃ T ∈ mvT f 𝒯, hull T = f '' ⋃ T ∈ 𝒯, hull T := by
  ext z
  simp only [Set.mem_iUnion, exists_prop, Set.mem_image]
  constructor
  · rintro ⟨T, hT, hz⟩
    obtain ⟨S, hS, rfl⟩ := mem_mvT.1 hT
    rw [hull_mv] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨x, ⟨S, hS, hx⟩, rfl⟩
  · rintro ⟨x, ⟨S, hS, hx⟩, rfl⟩
    refine ⟨_, mem_mvT.2 ⟨S, hS, rfl⟩, ?_⟩
    rw [hull_mv]
    exact ⟨x, hx, rfl⟩

/-- **A Delaunay triangulation moves with its set.** -/
theorem isDelaunay_mv (h : IsDelaunay Y 𝒯) : IsDelaunay (mv f Y) (mvT f 𝒯) where
  triple := by
    intro T hT
    obtain ⟨S, hS, rfl⟩ := mem_mvT.1 hT
    obtain ⟨h1, h2, h3⟩ := h.triple S hS
    refine ⟨fun x hx => ?_, by rw [card_mv, h2], ?_⟩
    · obtain ⟨t, ht, rfl⟩ := mem_mv.1 hx
      exact mem_mv_of (h1 ht)
    · have h4 := hull_mv f S
      unfold hull at h4
      rw [h4, interior_image]
      exact h3.image _
  cover := by
    have h1 := iUnion_mvT f 𝒯
    have h2 := hull_mv f Y
    unfold hull at h1 h2
    rw [h1, h.cover, h2]
  disj := by
    intro S hS T hT hne
    obtain ⟨S', hS', rfl⟩ := mem_mvT.1 hS
    obtain ⟨T', hT', rfl⟩ := mem_mvT.1 hT
    have h1 := hull_mv f S'
    have h2 := hull_mv f T'
    unfold hull at h1 h2
    rw [h1, h2, interior_image, interior_image]
    exact (Set.disjoint_image_iff f.injective).2 (h.disj S' hS' T' hT' fun h1 => hne (by rw [h1]))
  empty := by
    intro T hT c r hc y hy
    obtain ⟨S, hS, rfl⟩ := mem_mvT.1 hT
    obtain ⟨z, hz, rfl⟩ := mem_mv.1 hy
    have h1 : ∀ x, dist (f x) c = dist x (f.symm c) := fun x => by
      conv_lhs => rw [← f.apply_symm_apply c, f.dist_map]
    rw [h1]
    exact h.empty S hS _ r (fun t ht => by rw [← h1]; exact hc _ (mem_mv_of ht)) z hz

/-- **The excess counted by centroids moves along.** -/
theorem exIn_mv (h : IsDelaunay Y 𝒯) (U : Set ℝ²) : exIn (mvT f 𝒯) (f '' U) = exIn 𝒯 U := by
  classical
  unfold exIn
  rw [Finset.sum_filter, Finset.sum_filter]
  unfold mvT
  rw [Finset.sum_image fun x _ y _ h => mv_injective f h]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [centroid_mv f (h.triple T hT).2.1, exF_mv, if_congr f.injective.mem_set_image rfl rfl]

theorem cleanOn_mv {U : Set ℝ²} (h : CleanOn 𝒯 U) : CleanOn (mvT f 𝒯) (f '' U) := by
  constructor
  · intro T hT hne
    obtain ⟨S, hS, rfl⟩ := mem_mvT.1 hT
    rw [hull_mv, ← Set.image_inter f.injective] at hne
    exact admissibleF_mv (h.1 S hS (Set.image_nonempty.1 hne))
  · rw [iUnion_mvT]
    exact Set.image_mono h.2

theorem fits_mv {L U : Set ℝ²} {σ m : ℝ} (h : Fits L Y U σ m) : Fits (f '' L) (mv f Y : Finset ℝ²) (f '' U) σ m := by
  obtain ⟨B, B', h1, h2, h3, h4⟩ := h
  refine ⟨mv f B, mv f B', by rwa [card_mv], by rwa [card_mv], ?_, ?_⟩
  · rintro y ⟨hy, hy1⟩ hB
    obtain ⟨z, hz, rfl⟩ := mem_mv.1 (Finset.mem_coe.1 hy)
    obtain ⟨x, hx, hd⟩ := h3 z ⟨hz, f.injective.mem_set_image.1 hy1⟩ fun h5 => hB (mem_mv_of h5)
    exact ⟨f x, ⟨x, hx, rfl⟩, by rwa [f.dist_map]⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, hx1⟩ hB
    obtain ⟨y, hy, hd⟩ := h4 x ⟨hx, f.injective.mem_set_image.1 hx1⟩ fun h6 => hB (mem_mv_of h6)
    exact ⟨f y, mem_mv_of hy, by rwa [f.dist_map]⟩

/-- The image of a set given by a condition that moves along. -/
theorem image_eq_of {U V : Set ℝ²} (h : ∀ z, f z ∈ V ↔ z ∈ U) : f '' U = V := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (h z).2 hz
  · intro hw
    refine ⟨f.symm w, (h _).1 ?_, f.apply_symm_apply w⟩
    rwa [f.apply_symm_apply]

theorem cthickening_image (f : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (δ : ℝ) (U : Set ℝ²) : f '' Metric.cthickening δ U = Metric.cthickening δ (f '' U) := by
  refine image_eq_of fun z => ?_
  rw [Metric.mem_cthickening_iff, Metric.mem_cthickening_iff, Metric.infEDist_image f.isometry]

/- ### Shift, turn, mirror -/

/-- `z ↦ v + z`. -/
def shift (v : ℝ²) : ℝ² ≃ᵃⁱ[ℝ] ℝ² := AffineIsometryEquiv.constVAdd ℝ ℝ² v

@[simp] theorem shift_apply (v z : ℝ²) : shift v z = v + z := rfl

theorem rot_neg_rot' (t : ℝ) (z : ℝ²) : rot (-t) (rot t z) = z := by
  have h := Real.sin_sq_add_cos_sq t
  apply ext2
  · simp only [rot, PiLp.add_apply, PiLp.smul_apply, J_zero_coord, J_one_coord, smul_eq_mul, Real.cos_neg, Real.sin_neg]
    linear_combination z 0 * h
  · simp only [rot, PiLp.add_apply, PiLp.smul_apply, J_zero_coord, J_one_coord, smul_eq_mul, Real.cos_neg, Real.sin_neg]
    linear_combination z 1 * h

/-- The turn by `β` about 0. -/
def turnL (β : ℝ) : ℝ² ≃ₗᵢ[ℝ] ℝ² where
  toFun := rot β
  invFun := rot (-β)
  map_add' := rot_add β
  map_smul' c v := rot_smul β c v
  left_inv z := rot_neg_rot' β z
  right_inv z := by
    have h := rot_neg_rot' (-β) z
    rwa [neg_neg] at h
  norm_map' := norm_rot β

/-- The turn by `β` about 0. -/
def turn (β : ℝ) : ℝ² ≃ᵃⁱ[ℝ] ℝ² := (turnL β).toAffineIsometryEquiv

@[simp] theorem turn_apply (β : ℝ) (z : ℝ²) : turn β z = rot β z := rfl

/-- The mirror image in the vertical axis. -/
def mirrL : ℝ² ≃ₗᵢ[ℝ] ℝ² where
  toFun := mir
  invFun := mir
  map_add' v w := ext2 (by simp; ring) (by simp)
  map_smul' c v := ext2 (by simp) (by simp)
  left_inv z := mir_mir z
  right_inv z := mir_mir z
  norm_map' z := by
    change ‖mir z‖ = ‖z‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq, mir_zero_coord, mir_one_coord, neg_sq]

/-- The mirror image in the vertical axis. -/
def mirr : ℝ² ≃ᵃⁱ[ℝ] ℝ² := mirrL.toAffineIsometryEquiv

@[simp] theorem mirr_apply (z : ℝ²) : mirr z = mir z := rfl

theorem inner_rot_rot (β : ℝ) (v w : ℝ²) : (inner ℝ (rot β v) (rot β w) : ℝ) = inner ℝ v w := (turnL β).inner_map_map v w

theorem inner_rot_e (β φ : ℝ) (z z₀ : ℝ²) : (inner ℝ (rot β z - rot β z₀) (e (φ + β)) : ℝ) = inner ℝ (z - z₀) (e φ) := by
  rw [← rot_e, ← rot_sub, inner_rot_rot]

/- Lattices -/

theorem shift_lattice (v : ℝ²) (θ : ℝ) (o : ℝ²) : shift v '' unitLattice θ o = unitLattice θ (v + o) :=
  image_eq_of fun z => by rw [shift_apply, mem_unitLattice_iff_sub, mem_unitLattice_iff_sub, add_sub_add_left_eq_sub]

theorem turn_lattice (β θ : ℝ) (o : ℝ²) : turn β '' unitLattice θ o = unitLattice (θ + β) (rot β o) :=
  image_eq_of fun z => by
    rw [turn_apply]
    refine ⟨fun h => ?_, rot_mem_unitLattice β⟩
    have h1 := rot_mem_unitLattice (-β) h
    rwa [add_neg_cancel_right, rot_neg_rot', rot_neg_rot'] at h1

theorem mirr_lattice (θ : ℝ) (o : ℝ²) : mirr '' unitLattice θ o = unitLattice (-θ) (mir o) :=
  image_eq_of fun z => by
    rw [mirr_apply]
    refine ⟨fun h => ?_, mir_mem⟩
    have h1 := mir_mem h
    rwa [neg_neg, mir_mir, mir_mir] at h1

/- Slabs -/

theorem shift_slab (v z₀ : ℝ²) (φ l a c : ℝ) : shift v '' slab z₀ φ l a c = slab (v + z₀) φ l a c :=
  image_eq_of fun z => by
    unfold slab
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, shift_apply, add_sub_add_left_eq_sub]

theorem turn_slab (β : ℝ) (z₀ : ℝ²) (φ l a c : ℝ) : turn β '' slab z₀ φ l a c = slab (rot β z₀) (φ + β) l a c :=
  image_eq_of fun z => by
    unfold slab
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, turn_apply, add_right_comm φ β, inner_rot_e, inner_rot_e]

theorem mirr_slab (z₀ : ℝ²) (φ l a c : ℝ) : mirr '' slab z₀ φ l a c = slab (mir z₀) (-φ) l a c :=
  image_eq_of fun z => by
    have h1 : (inner ℝ (mir z - mir z₀) (e (-φ)) : ℝ) = -inner ℝ (z - z₀) (e φ) := by
      simp only [inner_eq, PiLp.sub_apply, mir_zero_coord, mir_one_coord, e_zero_coord, e_one_coord, Real.cos_neg, Real.sin_neg]
      ring
    have h2 : (inner ℝ (mir z - mir z₀) (e (-φ + π / 2)) : ℝ) = inner ℝ (z - z₀) (e (φ + π / 2)) := by
      simp only [inner_eq, PiLp.sub_apply, mir_zero_coord, mir_one_coord, e_zero_coord, e_one_coord, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_neg, Real.sin_neg]
      ring
    unfold slab
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, mirr_apply, h1, h2, abs_neg]

/- Boxes -/

theorem shift_boxPart (v a : ℝ²) (β ℓ y₁ y₂ : ℝ) : shift v '' boxPart a β ℓ y₁ y₂ = boxPart (v + a) β ℓ y₁ y₂ :=
  image_eq_of fun z => by
    unfold boxPart
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, shift_apply, add_sub_add_left_eq_sub]

theorem turn_boxPart (γ : ℝ) (a : ℝ²) (β ℓ y₁ y₂ : ℝ) : turn γ '' boxPart a β ℓ y₁ y₂ = boxPart (rot γ a) (β + γ) ℓ y₁ y₂ :=
  image_eq_of fun z => by
    unfold boxPart
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, turn_apply, add_right_comm β γ, inner_rot_e, inner_rot_e]

/- ### Directions -/

theorem tiltDist_neg_neg (θ θ' : ℝ) : tiltDist (-θ) (-θ') = tiltDist θ θ' := by
  rw [tiltDist, tiltDist, show -θ - -θ' = -(θ - θ') by ring, AddCircle.coe_neg, norm_neg]

theorem tiltDist_add_right (θ θ' β : ℝ) : tiltDist (θ + β) (θ' + β) = tiltDist θ θ' := by
  rw [tiltDist, tiltDist, add_sub_add_right_eq_sub]

/-- 30° and -30° are one direction. -/
theorem tiltDist_neg_pi_six (θ : ℝ) : tiltDist (-θ) (π / 6) = tiltDist θ (π / 6) := by
  rw [← tiltDist_neg_neg θ (π / 6), ← tiltDist_add_int (-θ) (π / 6) 1, tiltDist, tiltDist]
  congr 2
  push_cast
  ring

/-- Distances to 0 don't see the mirror. -/
theorem tiltDist_neg_zero (θ : ℝ) : tiltDist (-θ) 0 = tiltDist θ 0 := by
  rw [← tiltDist_neg_neg θ 0, neg_zero]

/- ### Good boxes -/

/-- **A good box turned by `γ`.** -/
theorem goodBox_turn {κ ϑ η₂ η x : ℝ} {a : ℝ²} {β ℓ H : ℝ} (γ : ℝ) (hd : IsDelaunay Y 𝒯) (h : GoodBox κ ϑ η₂ η x Y 𝒯 a β ℓ H) :
    GoodBox κ ϑ η₂ η x (mv (turn γ) Y) (mvT (turn γ) 𝒯) (rot γ a) (β + γ) ℓ H where
  low := h.low
  high := h.high
  clean := by
    rw [← turn_boxPart, ← cthickening_image]
    exact cleanOn_mv h.clean
  exTop := by
    rw [← turn_boxPart, exIn_mv hd]
    exact h.exTop
  exBot := by
    rw [← turn_boxPart, exIn_mv hd]
    exact h.exBot
  top := by
    obtain ⟨θ, o, h1, h2⟩ := h.top
    refine ⟨θ + γ, rot γ o, by rwa [tiltDist_add_right], ?_⟩
    rw [← turn_boxPart, ← turn_lattice]
    exact fits_mv h2
  bot := by
    obtain ⟨θ, o, h1, h2⟩ := h.bot
    refine ⟨θ + γ, rot γ o, by rwa [show β + γ + π / 6 + x = β + π / 6 + x + γ by ring, tiltDist_add_right], ?_⟩
    rw [← turn_boxPart, ← turn_lattice]
    exact fits_mv h2

/-- **A good box turned back to the direction 0.** -/
theorem goodBox_zero {κ ϑ η₂ η x : ℝ} {a : ℝ²} {β ℓ H : ℝ} (hd : IsDelaunay Y 𝒯) (h : GoodBox κ ϑ η₂ η x Y 𝒯 a β ℓ H) :
    GoodBox κ ϑ η₂ η x (mv (turn (-β)) Y) (mvT (turn (-β)) 𝒯) (rot (-β) a) 0 ℓ H := by
  have h1 := goodBox_turn (-β) hd h
  rwa [add_neg_cancel] at h1

/-- The parts of the turned box have the excess of the parts of the box. -/
theorem exIn_box_zero {a : ℝ²} {β ℓ y₁ y₂ : ℝ} (hd : IsDelaunay Y 𝒯) :
    exIn (mvT (turn (-β)) 𝒯) (boxPart (rot (-β) a) 0 ℓ y₁ y₂) = exIn 𝒯 (boxPart a β ℓ y₁ y₂) := by
  rw [← exIn_mv (f := turn (-β)) hd, turn_boxPart, add_neg_cancel]

end Mo

end

end E99Hoop.Box
