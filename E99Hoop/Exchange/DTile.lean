module

public import E99Hoop.Exchange.WindowSetup
public import E99Hoop.Exchange.Tile
public import E99Hoop.Cut.Example
public import E99Hoop.Wave.Turn

@[expose] public section

/-!
# The tile of two opposite unit triangles (Lean push HEXCH, helper G)

* `tile_dT`: `dT θ d`, the cell `Cut.D` at the site 0, is a centred tile of the lattice of direction `θ`, if `d` is parallel to none of its sides. The area, the covering
  and the null overlaps come from `Cut/LowD.lean` (push HCUT), which asks for a skew `d`; `exists_skew_same` replaces `d` by a skew direction with the same cells.
* `mem_D_iff`: the cell of the site `a` is `a + dT`.
* `rot_dT`: a turned tile is the tile of the turned lattice and the turned direction. `skew_rot`: skewness turns with the lattice.
* `exists_generic`: one direction that is skew and general for `Y` after each of finitely many turns.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop.Exchange

noncomputable section

namespace DTile

/-- The cut that carries only a direction. -/
abbrev cut0 (θ : ℝ) : Cut := ⟨θ, 0, 0, 0, 0, 0, 0⟩

theorem dT_eq (θ : ℝ) (d : ℝ²) : dT θ d = (cut0 θ).D d 0 := rfl

/- ### Which triangles belong to `D` -/

theorem mid_zero {Q : Cut} {d : ℝ²} : Q.Mid d 0 ↔ cross d (e Q.θ) * cross d (e (Q.θ + π / 3)) < 0 := by
  rw [Cut.mid_iff, Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul]

theorem cross_two (θ : ℝ) (d : ℝ²) : cross d (e (θ + (2 : ℕ) * (π / 3))) = cross d (e (θ + π / 3)) - cross d (e θ) := by
  have h := e_step θ 0
  rw [Nat.cast_zero, zero_mul, add_zero, zero_add, zero_add, Nat.cast_one, one_mul] at h
  rw [h, sub_eq_add_neg, cross_add_right, cross_neg_right, ← sub_eq_add_neg]

theorem mid_one {Q : Cut} {d : ℝ²} : Q.Mid d 1 ↔ cross d (e (Q.θ + π / 3)) * (cross d (e (Q.θ + π / 3)) - cross d (e Q.θ)) < 0 := by
  rw [Cut.mid_iff, Nat.cast_one, one_mul, show 1 + 1 = 2 from rfl, cross_two]

theorem mid_two {Q : Cut} {d : ℝ²} : Q.Mid d 2 ↔ (cross d (e (Q.θ + π / 3)) - cross d (e Q.θ)) * -cross d (e Q.θ) < 0 := by
  have h := e_opp Q.θ 0
  rw [Nat.cast_zero, zero_mul, add_zero, zero_add] at h
  rw [Cut.mid_iff, show 2 + 1 = 3 from rfl, cross_two, h, cross_neg_right]

theorem mid_mod {Q : Cut} {d : ℝ²} (k : ℕ) : Q.Mid d k ↔ Q.Mid d (k % 3) := by
  have h : ∀ s m : ℕ, Q.Mid d (s + 3 * m) ↔ Q.Mid d s := by
    intro s m
    induction m with
    | zero => rfl
    | succ m ih => rw [← ih, show s + 3 * (m + 1) = s + 3 * m + 3 by ring, Cut.mid_add_three]
  rw [← h (k % 3) (k / 3), Nat.mod_add_div]

theorem skew_mid (θ : ℝ) (j : ℕ) : (cut0 θ).Skew (e (θ + π / 6 + j * (π / 3))) := by
  refine ⟨norm_e _, fun k => ?_⟩
  have hpi := Real.pi_pos
  have h1 := tiltDist_le_sin θ (θ + π / 6 + j * (π / 3)) k
  have h2 : tiltDist (θ + π / 6 + j * (π / 3)) θ = π / 6 := by
    have h3 := tiltDist_add_int (θ + π / 6) θ j
    rw [Int.cast_natCast] at h3
    rw [h3, tiltDist, add_sub_cancel_left, AddCircle.norm_coe_eq_abs_iff (π / 3) (by positivity) |>.2, abs_of_pos (by positivity)]
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    linarith
  have h5 : 2 / π * (π / 6) = 1 / 3 := by field_simp; norm_num
  rw [h2, h5] at h1
  change 1 / 10 ≤ |cross (e (θ + π / 6 + j * (π / 3))) (e (θ + k * (π / 3)))|
  linarith

/-- **A skew direction with the same cells.** -/
theorem exists_skew_same {θ : ℝ} {d : ℝ²} (h : ∀ k : ℕ, cross d (e (θ + k * (π / 3))) ≠ 0) :
    ∃ d', (cut0 θ).Skew d' ∧ ∀ k, (cut0 θ).Mid d k ↔ (cut0 θ).Mid d' k := by
  have h0 : cross d (e θ) ≠ 0 := by simpa using h 0
  have h1 : cross d (e (θ + π / 3)) ≠ 0 := by simpa using h 1
  have h2 : cross d (e (θ + π / 3)) - cross d (e θ) ≠ 0 := cross_two θ d ▸ h 2
  -- it is enough to compare the signs at 0, 1, 2
  have key : ∀ d' : ℝ², ((cut0 θ).Mid d 0 ↔ (cut0 θ).Mid d' 0) → ((cut0 θ).Mid d 1 ↔ (cut0 θ).Mid d' 1) → ((cut0 θ).Mid d 2 ↔ (cut0 θ).Mid d' 2) →
      ∀ k, (cut0 θ).Mid d k ↔ (cut0 θ).Mid d' k := by
    intro d' e0 e1 e2 k
    rw [mid_mod k, mid_mod (d := d') k]
    have hk := Nat.mod_lt k (show 0 < 3 by norm_num)
    interval_cases k % 3 <;> assumption
  have v0 : ∀ j : ℕ, cross (e (θ + π / 6 + j * (π / 3))) (e θ) = -Real.sin (π / 6 + j * (π / 3)) := by
    intro j
    rw [cross_e_e, ← Real.sin_neg]
    congr 1
    ring
  have v1 : ∀ j : ℕ, cross (e (θ + π / 6 + j * (π / 3))) (e (θ + π / 3)) = Real.sin (π / 6 - j * (π / 3)) := by
    intro j
    rw [cross_e_e]
    congr 1
    ring
  have s1 : Real.sin (π / 6 + (1 : ℕ) * (π / 3)) = 1 := by
    rw [show π / 6 + (1 : ℕ) * (π / 3) = π / 2 by push_cast; ring, Real.sin_pi_div_two]
  have s2 : Real.sin (π / 6 - (1 : ℕ) * (π / 3)) = -(1 / 2) := by
    rw [show π / 6 - (1 : ℕ) * (π / 3) = -(π / 6) by push_cast; ring, Real.sin_neg, Real.sin_pi_div_six]
  have s3 : Real.sin (π / 6 + (2 : ℕ) * (π / 3)) = 1 / 2 := by
    rw [show π / 6 + (2 : ℕ) * (π / 3) = π - π / 6 by push_cast; ring, Real.sin_pi_sub, Real.sin_pi_div_six]
  have s4 : Real.sin (π / 6 - (2 : ℕ) * (π / 3)) = -1 := by
    rw [show π / 6 - (2 : ℕ) * (π / 3) = -(π / 2) by push_cast; ring, Real.sin_neg, Real.sin_pi_div_two]
  rcases Cut.mid_cases h0 h1 h2 with hc | hc | hc
  · refine ⟨_, skew_mid θ 0, key _ ?_ ?_ ?_⟩
    · rw [mid_zero, mid_zero, v0, v1]
      simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero, Real.sin_pi_div_six]
      exact iff_of_true hc (by norm_num)
    · rw [mid_one, mid_one, v0, v1]
      simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero, Real.sin_pi_div_six]
      exact iff_of_false (by nlinarith [sq_nonneg (cross d (e (θ + π / 3)))]) (by norm_num)
    · rw [mid_two, mid_two, v0, v1]
      simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero, Real.sin_pi_div_six]
      exact iff_of_false (by nlinarith [sq_nonneg (cross d (e θ))]) (by norm_num)
  · refine ⟨_, skew_mid θ 2, key _ ?_ ?_ ?_⟩
    · rw [mid_zero, mid_zero, v0, v1, s3, s4]
      exact iff_of_false (by nlinarith [sq_nonneg (cross d (e θ))]) (by norm_num)
    · rw [mid_one, mid_one, v0, v1, s3, s4]
      exact iff_of_false (by nlinarith [sq_nonneg (cross d (e (θ + π / 3)) - cross d (e θ))]) (by norm_num)
    · rw [mid_two, mid_two, v0, v1, s3, s4]
      exact iff_of_true hc (by norm_num)
  · refine ⟨_, skew_mid θ 1, key _ ?_ ?_ ?_⟩
    · rw [mid_zero, mid_zero, v0, v1, s1, s2]
      exact iff_of_false (by nlinarith [sq_nonneg (cross d (e (θ + π / 3)))]) (by norm_num)
    · rw [mid_one, mid_one, v0, v1, s1, s2]
      exact iff_of_true (by linarith) (by norm_num)
    · rw [mid_two, mid_two, v0, v1, s1, s2]
      exact iff_of_false (by nlinarith [sq_nonneg (cross d (e (θ + π / 3)) - cross d (e θ))]) (by norm_num)

/- ### Unit triangles moved -/

theorem utri_eq_image (θ : ℝ) (a : ℝ²) (k : ℕ) : utri θ a k = (fun z => a + z) '' utri θ 0 k := by
  have h := (AffineEquiv.constVAdd ℝ ℝ² a).toAffineMap.image_convexHull ({0, nbr θ 0 k, nbr θ 0 (k + 1)} : Set ℝ²)
  have h2 : ((AffineEquiv.constVAdd ℝ ℝ² a).toAffineMap : ℝ² → ℝ²) = fun z => a + z := rfl
  rw [h2] at h
  rw [utri, utri, h]
  congr 1
  simp only [Set.image_insert_eq, Set.image_singleton, nbr, zero_add, add_zero]

theorem mem_utri_iff (θ : ℝ) (a z : ℝ²) (k : ℕ) : z ∈ utri θ a k ↔ z - a ∈ utri θ 0 k := by
  rw [utri_eq_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · exact fun h => ⟨_, h, add_sub_cancel a z⟩

theorem rot_utri (θ t : ℝ) (k : ℕ) : rot t '' utri θ 0 k = utri (θ + t) 0 k := by
  have h := (rotLI t).toLinearEquiv.toLinearMap.image_convexHull ({0, nbr θ 0 k, nbr θ 0 (k + 1)} : Set ℝ²)
  have h2 : ((rotLI t).toLinearEquiv.toLinearMap : ℝ² → ℝ²) = rot t := rfl
  rw [h2] at h
  have h0 : rot t 0 = 0 := (rotLI t).map_zero
  rw [utri, utri, h]
  congr 1
  simp only [Set.image_insert_eq, Set.image_singleton, nbr, zero_add, rot_e, h0, add_right_comm]

open scoped Pointwise in
theorem neg_mem_utri {θ : ℝ} {k : ℕ} {z : ℝ²} (h : z ∈ utri θ 0 k) : -z ∈ utri θ 0 (k + 3) := by
  have h1 : -z ∈ -convexHull ℝ ({0, nbr θ 0 k, nbr θ 0 (k + 1)} : Set ℝ²) := by
    rw [Set.mem_neg, neg_neg]
    exact h
  rw [← convexHull_neg] at h1
  rw [utri]
  convert h1 using 2
  rw [← Set.image_neg_eq_neg]
  simp only [Set.image_insert_eq, Set.image_singleton, neg_zero, nbr, zero_add]
  rw [show k + 3 + 1 = k + 1 + 3 by ring, e_opp, e_opp]

theorem cross_dir_rot (θ t : ℝ) (d : ℝ²) (k : ℕ) : cross (rot t d) (e (θ + t + k * (π / 3))) = cross d (e (θ + k * (π / 3))) := by
  rw [add_right_comm, ← rot_e, cross_rot]

theorem mid_rot (θ t : ℝ) (d : ℝ²) (k : ℕ) : (cut0 (θ + t)).Mid (rot t d) k ↔ (cut0 θ).Mid d k := by
  rw [Cut.mid_iff, Cut.mid_iff]
  change cross (rot t d) (e (θ + t + k * (π / 3))) * cross (rot t d) (e (θ + t + (k + 1 : ℕ) * (π / 3))) < 0 ↔ _
  rw [cross_dir_rot, cross_dir_rot]

end DTile

open DTile

/-- **The cell of a site is the tile laid at it.** -/
theorem mem_D_iff (Q : Cut) (d a z : ℝ²) : z ∈ Q.D d a ↔ z - a ∈ dT Q.θ d := by
  rw [dT_eq, Cut.mem_D, Cut.mem_D]
  exact exists_congr fun k => and_congr Iff.rfl (mem_utri_iff Q.θ a z k)

/-- **The two unit triangles at 0 whose middle corner across `d` is 0 are a centred tile.** -/
theorem tile_dT (θ : ℝ) (d : ℝ²) (h : ∀ k : ℕ, cross d (e (θ + k * (π / 3))) ≠ 0) : Tile θ (dT θ d) := by
  obtain ⟨d', hs, hm⟩ := exists_skew_same h
  have hd : dT θ d = dT θ d' := by
    ext z
    rw [dT_eq, dT_eq, Cut.mem_D, Cut.mem_D]
    exact exists_congr fun k => and_congr_left fun _ => hm k
  rw [hd]
  refine ⟨Cut.measurableSet_D 0, ?_, fun z hz => ?_, Cut.volume_D hs 0, fun o z => ?_, fun v hv hv0 => ?_⟩
  · intro z hz
    rw [dT_eq, Cut.mem_D] at hz ⊢
    obtain ⟨k, hk, hz⟩ := hz
    exact ⟨k + 3, (Cut.mid_add_three k).2 hk, neg_mem_utri hz⟩
  · have h1 := Cut.dist_le_of_mem_D (Q := cut0 θ) hz
    rwa [dist_zero_right] at h1
  · have h1 : z ∈ ⋃ a ∈ (⟨θ, o, 0, 0, 0, 0, 0⟩ : Cut).lat, (⟨θ, o, 0, 0, 0, 0, 0⟩ : Cut).D d' a := by
      rw [Cut.iUnion_D (Q := ⟨θ, o, 0, 0, 0, 0, 0⟩) hs]
      trivial
    obtain ⟨a, ha, hz⟩ := Set.mem_iUnion₂.1 h1
    exact ⟨a, ha, (mem_D_iff ⟨θ, o, 0, 0, 0, 0, 0⟩ d' a z).1 hz⟩
  · have hv' : v ∈ (cut0 θ).lat := mem_unitLattice_iff_sub.2 (by rwa [sub_zero])
    have h1 := Cut.aedisjoint_D (Q := cut0 θ) (d := d') (self_mem_unitLattice θ 0) hv' hv0.symm
    refine measure_mono_null ?_ h1
    rintro z ⟨hz1, hz2⟩
    exact ⟨hz1, (mem_D_iff (cut0 θ) d' v z).2 hz2⟩

/-- **A turned tile** is the tile of the turned lattice across the turned direction. -/
theorem rot_dT (θ t : ℝ) (d : ℝ²) : rot t '' dT θ d = dT (θ + t) (rot t d) := by
  ext z
  rw [mem_rot_image, dT_eq, dT_eq, Cut.mem_D, Cut.mem_D]
  refine exists_congr fun k => and_congr (mid_rot θ t d k).symm ?_
  rw [← mem_rot_image, rot_utri]

/-- Skewness depends only on the direction of the lattice. -/
theorem skew_iff (Q : Cut) (d : ℝ²) : Q.Skew d ↔ (⟨Q.θ, 0, 0, 0, 0, 0, 0⟩ : Cut).Skew d := Iff.rfl

/-- **Skewness turns with the lattice.** -/
theorem skew_rot (θ t : ℝ) (d : ℝ²) : (⟨θ + t, 0, 0, 0, 0, 0, 0⟩ : Cut).Skew (rot t d) ↔ (⟨θ, 0, 0, 0, 0, 0, 0⟩ : Cut).Skew d := by
  refine and_congr (by rw [norm_rot]) (forall_congr' fun k => ?_)
  change 1 / 10 ≤ |cross (rot t d) (e (θ + t + k * (π / 3)))| ↔ _
  rw [cross_dir_rot]

/-- A skew direction gives a tile. -/
theorem tile_of_skew {θ : ℝ} {d : ℝ²} (h : (⟨θ, 0, 0, 0, 0, 0, 0⟩ : Cut).Skew d) : Tile θ (dT θ d) := tile_dT θ d h.ne

/-- **One direction for finitely many turns**: skew to the lattice, and after each turn `t ∈ T` skew to the turned lattice and general for `Y`. -/
theorem exists_generic (Y : Finset ℝ²) (θ : ℝ) (T : Finset ℝ) :
    ∃ d : ℝ², (⟨θ, 0, 0, 0, 0, 0, 0⟩ : Cut).Skew d ∧ (∀ t ∈ T, (⟨θ + t, 0, 0, 0, 0, 0, 0⟩ : Cut).Skew (rot t d)) ∧ ∀ t ∈ T, GenDir Y (rot t d) := by
  classical
  obtain ⟨d, h1, h2⟩ := exists_skew ((T ×ˢ Y).image fun x => rot (-x.1) x.2) (cut0 θ)
  refine ⟨d, h1, fun t _ => (skew_rot θ t d).2 h1, fun t ht p hp q hq hne => ?_⟩
  have hm : ∀ p ∈ Y, rot (-t) p ∈ (T ×ˢ Y).image fun x => rot (-x.1) x.2 := fun p hp =>
    Finset.mem_image.2 ⟨(t, p), Finset.mem_product.2 ⟨ht, hp⟩, rfl⟩
  have h3 := h2 _ (hm p hp) _ (hm q hq) ((rotLI (-t)).injective.ne hne)
  rwa [← cross_rot t, rot_sub, rot_rot_neg, rot_rot_neg] at h3

end

end E99Hoop.Exchange
