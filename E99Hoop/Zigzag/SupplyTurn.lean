module

public import E99Hoop.Zigzag.Supply
public import E99Hoop.Exchange.Tile
public import E99Hoop.Cut.Statement

@[expose] public section

/-!
# The price is the same after a turn by 60° (Lean push HZIG, helper C)

* `turnF β T`: the vertex set `T` turned by `β`; `isDelaunay_turn`, `cleanOn_turn`, `fits_turn`, `exF_turn`, `centroid_turn`, `exIn_turn`: how the notions of a window move.
* `isWindow_turn`: a window turned by a multiple of 60° is a window: `tiltDist` doesn't see the turn.
* **`price_turn : S.price (rot (π/3) ν) = S.price ν`**, and `price_turn_int` for `k · 60°`.

Used: `Exchange.rotLI` (`Exchange/Tile.lean`, push HEXCH), `tiltDist_add_int` (`Interfaces/WallFacts.lean`), `pos`, `lvl`, `mem_slab` (`Cut/Statement.lean`).
-/

open scoped EuclideanGeometry
open Real Filter MeasureTheory

namespace E99Hoop

namespace Zigzag

noncomputable section

namespace Rd

open Classical in
/-- `T` turned by `β`. -/
def turnF (β : ℝ) (T : Finset ℝ²) : Finset ℝ² := T.image (rot β)

theorem rot_inj (β : ℝ) : Function.Injective (rot β) := (Exchange.rotLI β).injective

theorem coe_turnF (β : ℝ) (T : Finset ℝ²) : ((turnF β T : Finset ℝ²) : Set ℝ²) = rot β '' (T : Set ℝ²) := by
  classical
  unfold turnF
  exact Finset.coe_image

theorem mem_turnF {β : ℝ} {T : Finset ℝ²} {x : ℝ²} : x ∈ turnF β T ↔ ∃ t ∈ T, rot β t = x := by
  classical
  unfold turnF
  exact Finset.mem_image

theorem rot_mem_turnF {β : ℝ} {T : Finset ℝ²} {x : ℝ²} (h : x ∈ T) : rot β x ∈ turnF β T := mem_turnF.2 ⟨x, h, rfl⟩

theorem turnF_inj (β : ℝ) : Function.Injective (turnF β) := by
  classical
  exact Finset.image_injective (rot_inj β)

theorem card_turnF (β : ℝ) (T : Finset ℝ²) : (turnF β T).card = T.card := by
  classical
  exact Finset.card_image_of_injective _ (rot_inj β)

theorem hull_turnF (β : ℝ) (T : Finset ℝ²) : convexHull ℝ ((turnF β T : Finset ℝ²) : Set ℝ²) = rot β '' convexHull ℝ (T : Set ℝ²) := by
  rw [coe_turnF]
  exact ((Exchange.rotLI β).toLinearEquiv.toLinearMap.image_convexHull (T : Set ℝ²)).symm

theorem interior_turn (β : ℝ) (s : Set ℝ²) : interior (rot β '' s) = rot β '' interior s :=
  ((Exchange.rotLI β).toHomeomorph.image_interior s).symm

theorem volume_turn (β : ℝ) (s : Set ℝ²) : volume (rot β '' s) = volume s := by
  rw [Exchange.rot_image_eq]
  exact MeasurePreserving.measure_preimage_equiv (f := (Exchange.rotLI (-β)).toMeasurableEquiv) (Exchange.rotLI (-β)).measurePreserving s

theorem exF_turn (β : ℝ) (T : Finset ℝ²) : exF (turnF β T) = exF T := by
  rw [exF, exF, triVol, triVol, hull_turnF, volume_turn]

theorem centroid_turn (β : ℝ) (T : Finset ℝ²) : centroid (turnF β T) = rot β (centroid T) := by
  classical
  have h : ∑ t ∈ turnF β T, t = rot β (∑ t ∈ T, t) := by
    unfold turnF
    rw [Finset.sum_image fun x _ y _ h => rot_inj β h]
    exact (map_sum (Exchange.rotLI β) (fun t => t) T).symm
  rw [centroid, centroid, h, rot_smul]

theorem admissibleF_turn {β : ℝ} {T : Finset ℝ²} (h : AdmissibleF T) : AdmissibleF (turnF β T) := by
  obtain ⟨p, q, r, h1, h2⟩ := h
  refine ⟨rot β p, rot β q, rot β r, ?_, h2.map (rot β) (dist_rot β)⟩
  rw [coe_turnF, h1, Set.image_insert_eq, Set.image_pair]

theorem sep_turn {β : ℝ} {Y : Finset ℝ²} (h : Sep (Y : Set ℝ²)) : Sep ((turnF β Y : Finset ℝ²) : Set ℝ²) := by
  rw [coe_turnF]
  exact h.image (dist_rot β)

open Classical in
/-- A family of vertex sets turned by `β`. -/
def turnT (β : ℝ) (𝒯 : Finset (Finset ℝ²)) : Finset (Finset ℝ²) := 𝒯.image (turnF β)

theorem mem_turnT {β : ℝ} {𝒯 : Finset (Finset ℝ²)} {T : Finset ℝ²} : T ∈ turnT β 𝒯 ↔ ∃ S ∈ 𝒯, turnF β S = T := by
  classical
  unfold turnT
  exact Finset.mem_image

theorem iUnion_turnT (β : ℝ) (𝒯 : Finset (Finset ℝ²)) :
    ⋃ T ∈ turnT β 𝒯, convexHull ℝ (T : Set ℝ²) = rot β '' ⋃ T ∈ 𝒯, convexHull ℝ (T : Set ℝ²) := by
  ext z
  simp only [Set.mem_iUnion, exists_prop, Set.mem_image]
  constructor
  · rintro ⟨T, hT, hz⟩
    obtain ⟨S, hS, rfl⟩ := mem_turnT.1 hT
    rw [hull_turnF] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨x, ⟨S, hS, hx⟩, rfl⟩
  · rintro ⟨x, ⟨S, hS, hx⟩, rfl⟩
    refine ⟨_, mem_turnT.2 ⟨S, hS, rfl⟩, ?_⟩
    rw [hull_turnF]
    exact ⟨x, hx, rfl⟩

theorem isDelaunay_turn {β : ℝ} {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} (h : IsDelaunay Y 𝒯) : IsDelaunay (turnF β Y) (turnT β 𝒯) where
  triple := by
    intro T hT
    obtain ⟨S, hS, rfl⟩ := mem_turnT.1 hT
    obtain ⟨h1, h2, h3⟩ := h.triple S hS
    refine ⟨fun x hx => ?_, by rw [card_turnF, h2], ?_⟩
    · obtain ⟨t, ht, rfl⟩ := mem_turnF.1 hx
      exact rot_mem_turnF (h1 ht)
    · rw [hull_turnF, interior_turn]
      exact h3.image _
  cover := by rw [iUnion_turnT, h.cover, hull_turnF]
  disj := by
    intro S hS T hT hne
    obtain ⟨S', hS', rfl⟩ := mem_turnT.1 hS
    obtain ⟨T', hT', rfl⟩ := mem_turnT.1 hT
    rw [hull_turnF, hull_turnF, interior_turn, interior_turn]
    exact (Set.disjoint_image_iff (rot_inj β)).2 (h.disj S' hS' T' hT' fun h1 => hne (by rw [h1]))
  empty := by
    intro T hT c r hc y hy
    obtain ⟨S, hS, rfl⟩ := mem_turnT.1 hT
    obtain ⟨z, hz, rfl⟩ := mem_turnF.1 hy
    have h1 : ∀ x, dist (rot β x) c = dist x (rot (-β) c) := fun x => by
      conv_lhs => rw [← Exchange.rot_rot_neg β c, dist_rot]
    rw [h1]
    exact h.empty S hS _ r (fun t ht => by rw [← h1]; exact hc _ (rot_mem_turnF ht)) z hz

theorem inner_rot (β : ℝ) (v w : ℝ²) : (inner ℝ (rot β v) (rot β w) : ℝ) = inner ℝ v w := (Exchange.rotLI β).inner_map_map v w

theorem mem_slab_turn {β φ l a c : ℝ} {z : ℝ²} : rot β z ∈ slab 0 (φ + β) l a c ↔ z ∈ slab 0 φ l a c := by
  have h1 : pos 0 (φ + β) (rot β z) = pos 0 φ z := by
    rw [pos, pos, sub_zero, sub_zero, ← rot_e, inner_rot]
  have h2 : lvl 0 (φ + β) (rot β z) = lvl 0 φ z := by
    rw [lvl, lvl, sub_zero, sub_zero, add_right_comm, ← rot_e, inner_rot]
  rw [mem_slab, mem_slab, h1, h2]

theorem exIn_turn {β φ l a c : ℝ} (𝒯 : Finset (Finset ℝ²)) : exIn (turnT β 𝒯) (slab 0 (φ + β) l a c) = exIn 𝒯 (slab 0 φ l a c) := by
  classical
  unfold exIn
  rw [Finset.sum_filter, Finset.sum_filter]
  unfold turnT
  rw [Finset.sum_image fun x _ y _ h => turnF_inj β h]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [centroid_turn, exF_turn, if_congr mem_slab_turn rfl rfl]

theorem cleanOn_turn {β φ l a c : ℝ} {𝒯 : Finset (Finset ℝ²)} (h : CleanOn 𝒯 (slab 0 φ l a c)) : CleanOn (turnT β 𝒯) (slab 0 (φ + β) l a c) := by
  constructor
  · intro T hT hne
    obtain ⟨S, hS, rfl⟩ := mem_turnT.1 hT
    obtain ⟨z, hz, hz1⟩ := hne
    rw [hull, hull_turnF] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact admissibleF_turn (h.1 S hS ⟨x, hx, mem_slab_turn.1 hz1⟩)
  · intro z hz
    rw [← Exchange.rot_rot_neg β z] at hz ⊢
    have h1 := h.2 (mem_slab_turn.1 hz)
    have h2 := iUnion_turnT β 𝒯
    unfold hull
    rw [h2]
    exact ⟨_, h1, rfl⟩

theorem fits_turn {β φ l a c θ σ m : ℝ} {o : ℝ²} {Y : Finset ℝ²} (h : Fits (unitLattice θ o) Y (slab 0 φ l a c) σ m) :
    Fits (unitLattice (θ + β) (rot β o)) (turnF β Y : Finset ℝ²) (slab 0 (φ + β) l a c) σ m := by
  obtain ⟨B, B', h1, h2, h3, h4⟩ := h
  refine ⟨turnF β B, turnF β B', by rwa [card_turnF], by rwa [card_turnF], ?_, ?_⟩
  · rintro y ⟨hy, hy1⟩ hB
    obtain ⟨z, hz, rfl⟩ := mem_turnF.1 (Finset.mem_coe.1 hy)
    obtain ⟨x, hx, hd⟩ := h3 z ⟨hz, mem_slab_turn.1 hy1⟩ fun h5 => hB (rot_mem_turnF h5)
    exact ⟨rot β x, rot_mem_unitLattice β hx, by rwa [dist_rot]⟩
  · rintro x ⟨hx, hx1⟩ hB
    have h5 : rot (-β) x ∈ unitLattice θ o := by
      have h6 := rot_mem_unitLattice (-β) hx
      rwa [add_neg_cancel_right, Exchange.rot_neg_rot] at h6
    rw [← Exchange.rot_rot_neg β x] at hx1 hB ⊢
    obtain ⟨y, hy, hd⟩ := h4 _ ⟨h5, mem_slab_turn.1 hx1⟩ fun h6 => hB (rot_mem_turnF h6)
    exact ⟨rot β y, rot_mem_turnF hy, by rwa [dist_rot]⟩

/-- **A window turned by a multiple of 60° is a window.** -/
theorem isWindow_turn {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} {φ ℓ h η τ : ℝ} (k : ℤ) (H : IsWindow Y 𝒯 φ ℓ h η τ) :
    IsWindow (turnF (k * (π / 3)) Y) (turnT (k * (π / 3)) 𝒯) (φ + k * (π / 3)) ℓ h η τ where
  sep := sep_turn H.sep
  del := isDelaunay_turn H.del
  clean := cleanOn_turn H.clean
  up := by
    obtain ⟨θ, o, h1, h2⟩ := H.up
    exact ⟨_, _, by rwa [tiltDist_add_int], fits_turn h2⟩
  low := by
    obtain ⟨θ, o, h1, h2⟩ := H.low
    exact ⟨_, _, by rwa [tiltDist_add_int], fits_turn h2⟩

variable {S : Para} {ν : ℝ²}

theorem win_turn {n : ℕ} {α c : ℝ} (k : ℤ) (h : S.Win n α c) : S.Win n (α + k * (π / 3)) c := by
  obtain ⟨Y, 𝒯, ℓ, h1, h2, h3, h4, h5⟩ := h
  refine ⟨_, _, ℓ, h1, h2, h3, isWindow_turn k h4, ?_⟩
  rw [windowEx, exIn_turn]
  exact h5

theorem supplied_turn {c : ℝ} (k : ℤ) (h : S.Supplied ν c) : S.Supplied (rot (k * (π / 3)) ν) c := by
  intro ε hε
  filter_upwards [h ε hε] with n ⟨α, h1, h2⟩
  refine ⟨_, ?_, win_turn k h2⟩
  rwa [add_right_comm, ← rot_e, dist_rot]

/-- The price is the same after a turn by a multiple of 60°. -/
theorem price_turn_int (S : Para) (k : ℤ) (ν : ℝ²) : S.price (rot (k * (π / 3)) ν) = S.price ν := by
  unfold Para.price
  congr 1
  ext c
  refine ⟨fun h => ?_, fun h => supplied_turn k h⟩
  have h1 := supplied_turn (-k) (show S.Supplied _ c from h)
  rw [Int.cast_neg, neg_mul, Exchange.rot_neg_rot] at h1
  exact h1

/-- **The price is the same after a turn by 60°.** -/
theorem price_turn (S : Para) (ν : ℝ²) : S.price (rot (π / 3) ν) = S.price ν := by
  have h := price_turn_int S 1 ν
  rwa [Int.cast_one, one_mul] at h

end Rd

end

end Zigzag

end E99Hoop
