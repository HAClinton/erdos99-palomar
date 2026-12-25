module

public import E99Hoop.Cut.Good
public import Erdos99Lean.Tube

@[expose] public section

/-!
# The cut: the cells `D(a)` across a direction (Lean push HCUT, helper COUNT)

Pure lattice facts about `Cut.D`, `Cut.lowD`, `Cut.lowTri`.
- `utri θ a k`: the unit triangle with the corners `a`, `a + e (θ + k 60°)`, `a + e (θ + (k + 1) 60°)`.
- `Cut.measurableSet_D`, `measurableSet_lowD`, `measurableSet_lowTri`, `measurableSet_upSet`.
- `Cut.lowTri_subset_lowD`: every unit triangle of the lattice belongs to `D` of its middle corner; that corner is low if all three are.
- `Cut.lv_le_of_mem_lowD`: `lowD` has levels at most `c + 1`.
- `Cut.volume_D`: `D(a)` has area `√3/2`. `Cut.aedisjoint_D`: for two sites they overlap in a null set. `Cut.iUnion_D`: they cover the plane.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

noncomputable section

/- ### The six directions -/

/-- `e (θ + (k+2) 60°) = e (θ + (k+1) 60°) - e (θ + k 60°)`. -/
theorem e_step (θ : ℝ) (k : ℕ) : e (θ + (k + 2 : ℕ) * (π / 3)) = e (θ + (k + 1 : ℕ) * (π / 3)) - e (θ + k * (π / 3)) := by
  have h := e_add_two_pi_div_three (θ + k * (π / 3))
  have h1 : θ + (k + 2 : ℕ) * (π / 3) = θ + k * (π / 3) + π / 3 + π / 3 := by
    push_cast
    ring
  have h2 : θ + (k + 1 : ℕ) * (π / 3) = θ + k * (π / 3) + π / 3 := by
    push_cast
    ring
  rw [h1, h2, h]

/-- `e (θ + (k+3) 60°) = - e (θ + k 60°)`. -/
theorem e_opp (θ : ℝ) (k : ℕ) : e (θ + (k + 3 : ℕ) * (π / 3)) = -e (θ + k * (π / 3)) := by
  rw [← e_add_pi]
  congr 1
  push_cast
  ring

theorem cross_dir (θ : ℝ) (k : ℕ) : cross (e (θ + k * (π / 3))) (e (θ + (k + 1 : ℕ) * (π / 3))) = √3 / 2 := by
  rw [cross_e_e, ← Real.sin_pi_div_three]
  congr 1
  push_cast
  ring

/- ### Unit triangles -/

/-- The unit triangle with the corners `a`, `a + e (θ + k 60°)`, `a + e (θ + (k + 1) 60°)`. -/
def utri (θ : ℝ) (a : ℝ²) (k : ℕ) : Set ℝ² := convexHull ℝ {a, nbr θ a k, nbr θ a (k + 1)}

/-- Its corners. -/
def utriSet (θ : ℝ) (a : ℝ²) (k : ℕ) : Set ℝ² := {a, nbr θ a k, nbr θ a (k + 1)}

theorem isCompact_utri (θ : ℝ) (a : ℝ²) (k : ℕ) : IsCompact (utri θ a k) :=
  Set.Finite.isCompact_convexHull ℝ (Set.toFinite _)

theorem measurableSet_utri (θ : ℝ) (a : ℝ²) (k : ℕ) : MeasurableSet (utri θ a k) := (isCompact_utri θ a k).isClosed.measurableSet

theorem ori_utri (θ : ℝ) (a : ℝ²) (k : ℕ) : ori a (nbr θ a k) (nbr θ a (k + 1)) = √3 / 2 := by
  rw [ori, nbr, nbr, add_sub_cancel_left, add_sub_cancel_left, cross_dir]

theorem ori_utri_pos (θ : ℝ) (a : ℝ²) (k : ℕ) : 0 < ori a (nbr θ a k) (nbr θ a (k + 1)) := by
  rw [ori_utri]
  positivity

theorem volume_utri (θ : ℝ) (a : ℝ²) (k : ℕ) : volume (utri θ a k) = ENNReal.ofReal (√3 / 4) := by
  rw [utri, volume_convexHull_tri, triArea_eq_ori, ori_utri, abs_of_pos (by positivity)]
  congr 1
  ring

/-- The same triangle seen from its second corner. -/
theorem utriSet_second (θ : ℝ) (a : ℝ²) (k : ℕ) : utriSet θ (nbr θ a k) (k + 2) = utriSet θ a k := by
  have h1 : nbr θ (nbr θ a k) (k + 2) = nbr θ a (k + 1) := by
    rw [nbr, nbr, nbr, e_step]
    abel
  have h2 : nbr θ (nbr θ a k) (k + 2 + 1) = a := by
    rw [nbr, nbr, show k + 2 + 1 = k + 3 from rfl, e_opp]
    abel
  rw [utriSet, utriSet, h1, h2]
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- The same triangle seen from its third corner. -/
theorem utriSet_third (θ : ℝ) (a : ℝ²) (k : ℕ) : utriSet θ (nbr θ a (k + 1)) (k + 4) = utriSet θ a k := by
  have h1 : nbr θ (nbr θ a (k + 1)) (k + 4) = a := by
    rw [nbr, nbr, show k + 4 = k + 1 + 3 from rfl, e_opp]
    abel
  have h2 : nbr θ (nbr θ a (k + 1)) (k + 4 + 1) = nbr θ a k := by
    rw [nbr, nbr, nbr, show k + 4 + 1 = k + 2 + 3 from rfl, e_opp, e_step]
    abel
  rw [utriSet, utriSet, h1, h2]
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

theorem utriSet_add_six (θ : ℝ) (a : ℝ²) (k : ℕ) : utriSet θ a (k + 6) = utriSet θ a k := by
  rw [utriSet, utriSet, nbr_add_six, show k + 6 + 1 = k + 1 + 6 by ring, nbr_add_six]

theorem utri_second (θ : ℝ) (a : ℝ²) (k : ℕ) : utri θ (nbr θ a k) (k + 2) = utri θ a k := congrArg (convexHull ℝ) (utriSet_second θ a k)

theorem utri_third (θ : ℝ) (a : ℝ²) (k : ℕ) : utri θ (nbr θ a (k + 1)) (k + 4) = utri θ a k := congrArg (convexHull ℝ) (utriSet_third θ a k)

theorem dist_le_of_mem_utri {θ : ℝ} {a z : ℝ²} {k : ℕ} (h : z ∈ utri θ a k) : dist z a ≤ 1 := by
  have h1 : utri θ a k ⊆ Metric.closedBall a 1 := by
    refine convexHull_min ?_ (convex_closedBall _ _)
    rintro q (rfl | rfl | rfl)
    · simp
    · exact (dist_nbr _ _ _).le
    · exact (dist_nbr _ _ _).le
  exact h1 h

/-- The lattice is countable. -/
theorem countable_unitLattice (θ : ℝ) (o : ℝ²) : (unitLattice θ o).Countable := by
  refine (Set.countable_range fun p : ℤ × ℤ => o + ((p.1 : ℝ) • e θ + (p.2 : ℝ) • e (θ + π / 3))).mono ?_
  rintro p ⟨a, b, rfl⟩
  exact ⟨(a, b), rfl⟩

namespace Cut

variable {Q : Cut} {𝒯 : Finset (Finset ℝ²)} {d : ℝ²}

/-- The sign condition in `D`. -/
def Mid (Q : Cut) (d : ℝ²) (k : ℕ) : Prop := 0 < cross (e (Q.θ + k * (π / 3))) d * cross d (e (Q.θ + (k + 1 : ℕ) * (π / 3)))

theorem mid_iff (k : ℕ) : Q.Mid d k ↔ cross d (e (Q.θ + k * (π / 3))) * cross d (e (Q.θ + (k + 1 : ℕ) * (π / 3))) < 0 := by
  rw [Mid, cross_swap d (e (Q.θ + k * (π / 3))), neg_mul, neg_pos]

theorem mem_D {a z : ℝ²} : z ∈ Q.D d a ↔ ∃ k, Q.Mid d k ∧ z ∈ utri Q.θ a k := Iff.rfl

theorem D_eq (a : ℝ²) : Q.D d a = ⋃ k, ⋃ _ : Q.Mid d k, utri Q.θ a k := by
  ext z
  rw [mem_D]
  simp only [Set.mem_iUnion, exists_prop]

theorem lat_nbr {a : ℝ²} (ha : a ∈ Q.lat) (k : ℕ) : nbr Q.θ a k ∈ Q.lat := by
  have h1 := E99Hoop.nbr_mem Q.θ a k
  rwa [unitLattice_eq_of_mem ha] at h1

/- ### Measurability -/

theorem measurableSet_D (a : ℝ²) : MeasurableSet (Q.D d a) := by
  rw [D_eq]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => measurableSet_utri _ _ _

theorem measurableSet_lowD (d : ℝ²) : MeasurableSet (Q.lowD d) :=
  MeasurableSet.biUnion ((countable_unitLattice Q.θ Q.o).mono fun _ h => h.1) fun a _ => measurableSet_D a

theorem measurableSet_lowTri : MeasurableSet Q.lowTri := by
  have h : Q.lowTri = ⋃ a ∈ Q.lat, ⋃ k : ℕ, ⋃ _ : Q.lv a ≤ Q.c ∧ Q.lv (nbr Q.θ a k) ≤ Q.c ∧ Q.lv (nbr Q.θ a (k + 1)) ≤ Q.c, utri Q.θ a k := by
    ext z
    simp only [lowTri, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, utri, and_assoc]
  rw [h]
  exact MeasurableSet.biUnion (countable_unitLattice Q.θ Q.o) fun a _ => MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
    measurableSet_utri _ _ _

theorem measurableSet_upSet : MeasurableSet (Q.upSet 𝒯) :=
  Finset.measurableSet_biUnion _ fun T _ => (T.finite_toSet.isClosed_convexHull ℝ).measurableSet

/- ### The middle corner -/

/-- A real number between two others. -/
theorem mid_cases {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : q - p ≠ 0) : p * q < 0 ∨ (q - p) * -p < 0 ∨ -q * -(q - p) < 0 := by
  rcases lt_or_gt_of_ne hp with h1 | h1 <;> rcases lt_or_gt_of_ne hq with h2 | h2 <;> rcases lt_or_gt_of_ne hpq with h3 | h3
  · exact Or.inr (Or.inl (by nlinarith))
  · exact Or.inr (Or.inr (by nlinarith))
  · exact Or.inl (by nlinarith)
  · exact Or.inl (by nlinarith)
  · exact Or.inl (by nlinarith)
  · exact Or.inl (by nlinarith)
  · exact Or.inr (Or.inr (by nlinarith))
  · exact Or.inr (Or.inl (by nlinarith))

/-- `d` is parallel to no side of the lattice. -/
theorem Skew.ne (h : Q.Skew d) (k : ℕ) : cross d (e (Q.θ + k * (π / 3))) ≠ 0 := by
  intro h0
  have := h.2 k
  rw [h0, abs_zero] at this
  norm_num at this

/-- **Every unit triangle is one of the two of `D` of its middle corner**, and that is one of its corners. -/
theorem utri_subset_D (h : Q.Skew d) (a : ℝ²) (k : ℕ) :
    utri Q.θ a k ⊆ Q.D d a ∨ utri Q.θ a k ⊆ Q.D d (nbr Q.θ a k) ∨ utri Q.θ a k ⊆ Q.D d (nbr Q.θ a (k + 1)) := by
  have e2 : cross d (e (Q.θ + (k + 2 : ℕ) * (π / 3))) = cross d (e (Q.θ + (k + 1 : ℕ) * (π / 3))) - cross d (e (Q.θ + k * (π / 3))) := by
    rw [e_step, sub_eq_add_neg, cross_add_right, cross_neg_right, ← sub_eq_add_neg]
  have e3 : ∀ j : ℕ, cross d (e (Q.θ + (j + 3 : ℕ) * (π / 3))) = -cross d (e (Q.θ + j * (π / 3))) := by
    intro j
    rw [e_opp, cross_neg_right]
  have h2 := h.ne (k + 2)
  rw [e2] at h2
  rcases mid_cases (h.ne k) (h.ne (k + 1)) h2 with h1 | h1 | h1
  · exact Or.inl fun z hz => mem_D.2 ⟨k, (mid_iff k).2 h1, hz⟩
  · refine Or.inr (Or.inl fun z hz => mem_D.2 ⟨k + 2, (mid_iff _).2 ?_, by rwa [utri_second]⟩)
    rw [show k + 2 + 1 = k + 3 from rfl, e2, e3]
    exact h1
  · refine Or.inr (Or.inr fun z hz => mem_D.2 ⟨k + 4, (mid_iff _).2 ?_, by rwa [utri_third]⟩)
    rw [show k + 4 + 1 = (k + 2) + 3 from rfl, show k + 4 = k + 1 + 3 from rfl, e3, e3, e2]
    exact h1

/-- **The triangles below the path lie in the cells of the low sites.** -/
theorem lowTri_subset_lowD (h : Q.Skew d) : Q.lowTri ⊆ Q.lowD d := by
  rintro z ⟨a, ha, k, h1, h2, h3, hz⟩
  rcases utri_subset_D h a k with k1 | k1 | k1
  · exact Set.mem_biUnion (show a ∈ {a ∈ Q.lat | Q.lv a ≤ Q.c} from ⟨ha, h1⟩) (k1 hz)
  · exact Set.mem_biUnion (show nbr Q.θ a k ∈ {a ∈ Q.lat | Q.lv a ≤ Q.c} from ⟨lat_nbr ha k, h2⟩) (k1 hz)
  · exact Set.mem_biUnion (show nbr Q.θ a (k + 1) ∈ {a ∈ Q.lat | Q.lv a ≤ Q.c} from ⟨lat_nbr ha (k + 1), h3⟩) (k1 hz)

theorem dist_le_of_mem_D {a z : ℝ²} (h : z ∈ Q.D d a) : dist z a ≤ 1 := by
  obtain ⟨k, -, hz⟩ := mem_D.1 h
  exact dist_le_of_mem_utri hz

/-- `lowD` stays below the level `c + 1`. -/
theorem lv_le_of_mem_lowD {z : ℝ²} (h : z ∈ Q.lowD d) : Q.lv z ≤ Q.c + 1 := by
  obtain ⟨a, ⟨-, ha⟩, hz⟩ := Set.mem_iUnion₂.1 h
  have h1 := (abs_le.1 (abs_lvl_sub_le Q.z₀ Q.φ z a)).2
  change Q.lv z - Q.lv a ≤ _ at h1
  linarith [dist_le_of_mem_D hz]

end Cut

/- ### Two unit triangles are equal or overlap in a null set -/

/-- Coordinates in the lattice. -/
theorem exists_coord (θ : ℝ) (o z : ℝ²) : ∃ X Y : ℝ, z = o + (X • e θ + Y • e (θ + π / 3)) := by
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hD : cross (e θ) (e (θ + π / 3)) = √3 / 2 := by rw [cross_e_e, add_sub_cancel_left, Real.sin_pi_div_three]
  have h1 : cross (e θ) (e (θ + π / 3)) • (z - o) = cross (z - o) (e (θ + π / 3)) • e θ + cross (e θ) (z - o) • e (θ + π / 3) := by
    apply ext2 <;> simp only [cross, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] <;> ring
  rw [hD] at h1
  refine ⟨(√3 / 2)⁻¹ * cross (z - o) (e (θ + π / 3)), (√3 / 2)⁻¹ * cross (e θ) (z - o), ?_⟩
  rw [mul_smul, mul_smul, ← smul_add, ← h1, inv_smul_smul₀ (by positivity)]
  abel

theorem nbr_zero (θ : ℝ) (a : ℝ²) : nbr θ a 0 = a + e θ := by
  rw [nbr, Nat.cast_zero, zero_mul, add_zero]

theorem nbr_one (θ : ℝ) (a : ℝ²) : nbr θ a 1 = a + e (θ + π / 3) := by
  rw [nbr, Nat.cast_one, one_mul]

theorem nbr_two (θ : ℝ) (a : ℝ²) : nbr θ a 2 = a + (e (θ + π / 3) - e θ) := by
  have h := e_step θ 0
  rw [Nat.cast_zero, zero_mul, add_zero, zero_add, zero_add, Nat.cast_one, one_mul] at h
  rw [nbr, h]

/-- Every unit triangle is one of the two over its lowest or its right corner. -/
theorem utriSet_type {θ : ℝ} {o a : ℝ²} (ha : a ∈ unitLattice θ o) (k : ℕ) :
    ∃ b ∈ unitLattice θ o, utriSet θ a k = utriSet θ b 0 ∨ utriSet θ a k = utriSet θ b 1 := by
  have hn : ∀ j, nbr θ a j ∈ unitLattice θ o := fun j => by
    have h1 := E99Hoop.nbr_mem θ a j
    rwa [unitLattice_eq_of_mem ha] at h1
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases lt_or_ge k 6 with hk | hk
    · interval_cases k
      · exact ⟨a, ha, Or.inl rfl⟩
      · exact ⟨a, ha, Or.inr rfl⟩
      · exact ⟨_, hn 3, Or.inl (by rw [← utriSet_third θ a 2, ← utriSet_add_six θ _ 0])⟩
      · exact ⟨_, hn 4, Or.inr (by rw [← utriSet_third θ a 3, ← utriSet_add_six θ _ 1])⟩
      · exact ⟨_, hn 4, Or.inl (by rw [← utriSet_second θ a 4, ← utriSet_add_six θ _ 0])⟩
      · exact ⟨_, hn 5, Or.inr (by rw [← utriSet_second θ a 5, ← utriSet_add_six θ _ 1])⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [show 6 + m = m + 6 by ring, utriSet_add_six]
      exact ih m (by omega)

theorem interior_type_zero {θ X Y i j : ℝ} {o : ℝ²}
    (h : o + (X • e θ + Y • e (θ + π / 3)) ∈ interior (convexHull ℝ (utriSet θ (o + (i • e θ + j • e (θ + π / 3))) 0))) :
    i < X ∧ j < Y ∧ X + Y < i + j + 1 := by
  have hD : 0 < cross (e θ) (e (θ + π / 3)) := by
    rw [cross_e_e, add_sub_cancel_left, Real.sin_pi_div_three]
    positivity
  obtain ⟨h1, h2, h3⟩ := (mem_interior_tri (ori_utri_pos θ _ 0)).1 h
  rw [zero_add, nbr_zero, nbr_one] at *
  generalize e θ = u at *
  generalize e (θ + π / 3) = v at *
  have e1 : ori (o + (i • u + j • v)) (o + (i • u + j • v) + u) (o + (X • u + Y • v)) = (Y - j) * cross u v := by
    simp only [ori, cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have e2 : ori (o + (i • u + j • v) + u) (o + (i • u + j • v) + v) (o + (X • u + Y • v)) = (i + j + 1 - (X + Y)) * cross u v := by
    simp only [ori, cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have e3 : ori (o + (i • u + j • v) + v) (o + (i • u + j • v)) (o + (X • u + Y • v)) = (X - i) * cross u v := by
    simp only [ori, cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  have k1 := pos_of_mul_pos_left h1 hD.le
  have k2 := pos_of_mul_pos_left h2 hD.le
  have k3 := pos_of_mul_pos_left h3 hD.le
  exact ⟨by linarith, by linarith, by linarith⟩

theorem interior_type_one {θ X Y i j : ℝ} {o : ℝ²}
    (h : o + (X • e θ + Y • e (θ + π / 3)) ∈ interior (convexHull ℝ (utriSet θ (o + (i • e θ + j • e (θ + π / 3))) 1))) :
    X < i ∧ Y < j + 1 ∧ i + j < X + Y := by
  have hD : 0 < cross (e θ) (e (θ + π / 3)) := by
    rw [cross_e_e, add_sub_cancel_left, Real.sin_pi_div_three]
    positivity
  obtain ⟨h1, h2, h3⟩ := (mem_interior_tri (ori_utri_pos θ _ 1)).1 h
  rw [show 1 + 1 = 2 from rfl, nbr_one, nbr_two] at *
  generalize e θ = u at *
  generalize e (θ + π / 3) = v at *
  have e1 : ori (o + (i • u + j • v)) (o + (i • u + j • v) + v) (o + (X • u + Y • v)) = (i - X) * cross u v := by
    simp only [ori, cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have e2 : ori (o + (i • u + j • v) + v) (o + (i • u + j • v) + (v - u)) (o + (X • u + Y • v)) = (j + 1 - Y) * cross u v := by
    simp only [ori, cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have e3 : ori (o + (i • u + j • v) + (v - u)) (o + (i • u + j • v)) (o + (X • u + Y • v)) = (X + Y - (i + j)) * cross u v := by
    simp only [ori, cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  have k1 := pos_of_mul_pos_left h1 hD.le
  have k2 := pos_of_mul_pos_left h2 hD.le
  have k3 := pos_of_mul_pos_left h3 hD.le
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Two unit triangles of the lattice with a common inner point have the same corners.** -/
theorem utriSet_eq_of_interior {θ : ℝ} {o a b z : ℝ²} (ha : a ∈ unitLattice θ o) (hb : b ∈ unitLattice θ o) {k l : ℕ}
    (h1 : z ∈ interior (utri θ a k)) (h2 : z ∈ interior (utri θ b l)) : utriSet θ a k = utriSet θ b l := by
  obtain ⟨X, Y, rfl⟩ := exists_coord θ o z
  obtain ⟨a', ⟨i, j, rfl⟩, ha'⟩ := utriSet_type ha k
  obtain ⟨b', ⟨m, n, rfl⟩, hb'⟩ := utriSet_type hb l
  change _ ∈ interior (convexHull ℝ (utriSet θ a k)) at h1
  change _ ∈ interior (convexHull ℝ (utriSet θ b l)) at h2
  rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;> rw [ha'] at h1 ⊢ <;> rw [hb'] at h2 ⊢
  · obtain ⟨p1, p2, p3⟩ := interior_type_zero h1
    obtain ⟨q1, q2, q3⟩ := interior_type_zero h2
    have k1 : i < m + 1 := by exact_mod_cast (show (i : ℝ) < m + 1 by linarith)
    have k2 : m < i + 1 := by exact_mod_cast (show (m : ℝ) < i + 1 by linarith)
    have k3 : j < n + 1 := by exact_mod_cast (show (j : ℝ) < n + 1 by linarith)
    have k4 : n < j + 1 := by exact_mod_cast (show (n : ℝ) < j + 1 by linarith)
    rw [show i = m by omega, show j = n by omega]
  · exfalso
    obtain ⟨p1, p2, p3⟩ := interior_type_zero h1
    obtain ⟨q1, q2, q3⟩ := interior_type_one h2
    have k1 : i < m := by exact_mod_cast (show (i : ℝ) < m by linarith)
    have k2 : m < i + 2 := by exact_mod_cast (show (m : ℝ) < i + 2 by linarith)
    have k3 : j < n + 1 := by exact_mod_cast (show (j : ℝ) < n + 1 by linarith)
    have k5 : m + n < i + j + 1 := by exact_mod_cast (show (m : ℝ) + n < i + j + 1 by linarith)
    have k4 : n < j + 1 := by exact_mod_cast (show (n : ℝ) < j + 1 by linarith)
    omega
  · exfalso
    obtain ⟨p1, p2, p3⟩ := interior_type_zero h2
    obtain ⟨q1, q2, q3⟩ := interior_type_one h1
    have k1 : m < i := by exact_mod_cast (show (m : ℝ) < i by linarith)
    have k3 : n < j + 1 := by exact_mod_cast (show (n : ℝ) < j + 1 by linarith)
    have k5 : i + j < m + n + 1 := by exact_mod_cast (show (i : ℝ) + j < m + n + 1 by linarith)
    have k4 : j < n + 1 := by exact_mod_cast (show (j : ℝ) < n + 1 by linarith)
    omega
  · obtain ⟨p1, p2, p3⟩ := interior_type_one h1
    obtain ⟨q1, q2, q3⟩ := interior_type_one h2
    have k1 : i < m + 1 := by exact_mod_cast (show (i : ℝ) < m + 1 by linarith)
    have k2 : m < i + 1 := by exact_mod_cast (show (m : ℝ) < i + 1 by linarith)
    have k3 : j < n + 1 := by exact_mod_cast (show (j : ℝ) < n + 1 by linarith)
    have k4 : n < j + 1 := by exact_mod_cast (show (n : ℝ) < j + 1 by linarith)
    rw [show i = m by omega, show j = n by omega]

/-- **Unit triangles of the lattice are equal or overlap in a null set.** -/
theorem aedisjoint_utri {θ : ℝ} {o a b : ℝ²} (ha : a ∈ unitLattice θ o) (hb : b ∈ unitLattice θ o) {k l : ℕ}
    (h : utriSet θ a k ≠ utriSet θ b l) : AEDisjoint volume (utri θ a k) (utri θ b l) := by
  have hsub : utri θ a k ∩ utri θ b l ⊆ frontier (utri θ a k) ∪ frontier (utri θ b l) := by
    rintro x ⟨hx1, hx2⟩
    by_cases h1 : x ∈ interior (utri θ a k)
    · exact Or.inr ⟨subset_closure hx2, fun h2 => h (utriSet_eq_of_interior ha hb h1 h2)⟩
    · exact Or.inl ⟨subset_closure hx1, h1⟩
  exact measure_mono_null hsub (measure_union_null ((convex_convexHull ℝ _).addHaar_frontier volume)
    ((convex_convexHull ℝ _).addHaar_frontier volume))

/-- The unit triangles cover the plane. -/
theorem exists_utri (θ : ℝ) (o z : ℝ²) : ∃ a ∈ unitLattice θ o, ∃ k, z ∈ utri θ a k := by
  obtain ⟨X, Y, rfl⟩ := exists_coord θ o z
  have hX := Int.floor_add_fract X
  have hY := Int.floor_add_fract Y
  have hα0 := Int.fract_nonneg X
  have hα1 := Int.fract_lt_one X
  have hβ0 := Int.fract_nonneg Y
  have hβ1 := Int.fract_lt_one Y
  rcases le_total (Int.fract X + Int.fract Y) 1 with h | h
  · refine ⟨o + ((⌊X⌋ : ℝ) • e θ + (⌊Y⌋ : ℝ) • e (θ + π / 3)), ⟨_, _, rfl⟩, 0, ?_⟩
    have hs := subset_convexHull ℝ (utriSet θ (o + ((⌊X⌋ : ℝ) • e θ + (⌊Y⌋ : ℝ) • e (θ + π / 3))) 0)
    have h1 := comb3_mem (convex_convexHull ℝ _) (hs (Or.inl rfl)) (hs (Or.inr (Or.inl rfl))) (hs (Or.inr (Or.inr rfl)))
      (s := 1 - Int.fract X - Int.fract Y) (t := Int.fract X) (u := Int.fract Y) (by linarith) hα0 hβ0 (by ring)
    rw [zero_add, nbr_zero, nbr_one] at h1
    change _ ∈ convexHull ℝ (utriSet θ _ 0)
    convert h1 using 1
    nth_rewrite 1 [← hX, ← hY]
    module
  · refine ⟨o + (((⌊X⌋ + 1 : ℤ) : ℝ) • e θ + (⌊Y⌋ : ℝ) • e (θ + π / 3)), ⟨_, _, rfl⟩, 1, ?_⟩
    have hs := subset_convexHull ℝ (utriSet θ (o + (((⌊X⌋ + 1 : ℤ) : ℝ) • e θ + (⌊Y⌋ : ℝ) • e (θ + π / 3))) 1)
    have h1 := comb3_mem (convex_convexHull ℝ _) (hs (Or.inl rfl)) (hs (Or.inr (Or.inl rfl))) (hs (Or.inr (Or.inr rfl)))
      (s := 1 - Int.fract Y) (t := Int.fract X + Int.fract Y - 1) (u := 1 - Int.fract X) (by linarith) (by linarith) (by linarith) (by ring)
    rw [show 1 + 1 = 2 from rfl, nbr_one, nbr_two] at h1
    change _ ∈ convexHull ℝ (utriSet θ _ 1)
    convert h1 using 1
    nth_rewrite 1 [← hX, ← hY]
    push_cast
    module

namespace Cut

variable {Q : Cut} {d : ℝ²}

/- ### The cells `D(a)` tile the plane -/

/-- **The cells cover the plane.** -/
theorem iUnion_D (h : Q.Skew d) : ⋃ a ∈ Q.lat, Q.D d a = Set.univ := by
  refine Set.eq_univ_of_forall fun z => ?_
  obtain ⟨a, ha, k, hz⟩ := exists_utri Q.θ Q.o z
  rcases utri_subset_D h a k with k1 | k1 | k1
  · exact Set.mem_biUnion ha (k1 hz)
  · exact Set.mem_biUnion (lat_nbr ha k) (k1 hz)
  · exact Set.mem_biUnion (lat_nbr ha (k + 1)) (k1 hz)

/-- **The middle corner is determined by the corners.** -/
theorem mid_unique {a b : ℝ²} {k l : ℕ} (hk : Q.Mid d k) (hl : Q.Mid d l) (h : utriSet Q.θ a k = utriSet Q.θ b l) : a = b := by
  have key : ∀ (c : ℝ²) (j : ℕ), Q.Mid d j → ∃ x ∈ utriSet Q.θ c j, ∃ y ∈ utriSet Q.θ c j, cross d x < cross d c ∧ cross d c < cross d y := by
    intro c j hj
    have h1 : cross d (nbr Q.θ c j) = cross d c + cross d (e (Q.θ + j * (π / 3))) := cross_add_right _ _ _
    have h2 : cross d (nbr Q.θ c (j + 1)) = cross d c + cross d (e (Q.θ + (j + 1 : ℕ) * (π / 3))) := cross_add_right _ _ _
    rcases mul_neg_iff.1 ((mid_iff j).1 hj) with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨_, Or.inr (Or.inr rfl), _, Or.inr (Or.inl rfl), by rw [h2]; linarith, by rw [h1]; linarith⟩
    · exact ⟨_, Or.inr (Or.inl rfl), _, Or.inr (Or.inr rfl), by rw [h1]; linarith, by rw [h2]; linarith⟩
  obtain ⟨x, hx, y, hy, h1, h2⟩ := key a k hk
  obtain ⟨x', hx', y', hy', h1', h2'⟩ := key b l hl
  rw [← h] at hx' hy'
  have hb : b ∈ utriSet Q.θ a k := h ▸ Or.inl rfl
  by_contra hne
  rw [utriSet] at hx hy hx' hy' hb
  generalize nbr Q.θ a k = p at *
  generalize nbr Q.θ a (k + 1) = q at *
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hx' hy' hb
  rcases hb with rfl | rfl | rfl
  · exact hne rfl
  all_goals
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;> linarith

/-- **The cells of two sites overlap in a null set.** -/
theorem aedisjoint_D {a b : ℝ²} (ha : a ∈ Q.lat) (hb : b ∈ Q.lat) (hab : a ≠ b) : AEDisjoint volume (Q.D d a) (Q.D d b) := by
  have hsub : Q.D d a ∩ Q.D d b ⊆ ⋃ (k : ℕ) (l : ℕ) (_ : Q.Mid d k ∧ Q.Mid d l), utri Q.θ a k ∩ utri Q.θ b l := by
    rintro z ⟨h1, h2⟩
    obtain ⟨k, hk, hz⟩ := mem_D.1 h1
    obtain ⟨l, hl, hz'⟩ := mem_D.1 h2
    simp only [Set.mem_iUnion]
    exact ⟨k, l, ⟨hk, hl⟩, hz, hz'⟩
  refine measure_mono_null hsub ?_
  simp only [measure_iUnion_null_iff]
  exact fun k l hkl => aedisjoint_utri ha hb fun h => hab (mid_unique hkl.1 hkl.2 h)

theorem mid_add_three (k : ℕ) : Q.Mid d (k + 3) ↔ Q.Mid d k := by
  rw [mid_iff, mid_iff, show k + 3 + 1 = k + 1 + 3 by ring, e_opp, e_opp, cross_neg_right, cross_neg_right, neg_mul_neg]

/-- `D(a)` consists of two unit triangles, opposite at `a`. -/
theorem exists_D_eq (h : Q.Skew d) : ∃ k : ℕ, Q.Mid d k ∧ ∀ a, Q.D d a = utri Q.θ a k ∪ utri Q.θ a (k + 3) := by
  have e2 : cross d (e (Q.θ + (0 + 2 : ℕ) * (π / 3))) = cross d (e (Q.θ + (0 + 1 : ℕ) * (π / 3))) - cross d (e (Q.θ + (0 : ℕ) * (π / 3))) := by
    rw [e_step, sub_eq_add_neg, cross_add_right, cross_neg_right, ← sub_eq_add_neg]
  have e3 : cross d (e (Q.θ + (0 + 3 : ℕ) * (π / 3))) = -cross d (e (Q.θ + (0 : ℕ) * (π / 3))) := by
    rw [e_opp, cross_neg_right]
  have n0 := h.ne 0
  have n1 := h.ne (0 + 1)
  have n2 := h.ne (0 + 2)
  have m0 := mid_iff (Q := Q) (d := d) 0
  have m1 := mid_iff (Q := Q) (d := d) 1
  have m2 := mid_iff (Q := Q) (d := d) 2
  change _ ↔ cross d (e (Q.θ + (0 + 1 : ℕ) * (π / 3))) * cross d (e (Q.θ + (0 + 2 : ℕ) * (π / 3))) < 0 at m1
  change _ ↔ cross d (e (Q.θ + (0 + 2 : ℕ) * (π / 3))) * cross d (e (Q.θ + (0 + 3 : ℕ) * (π / 3))) < 0 at m2
  rw [e2] at m1 m2 n2
  rw [e3] at m2
  have huniq : ∃ r, Q.Mid d r ∧ ∀ s < 3, Q.Mid d s → s = r := by
    generalize cross d (e (Q.θ + (0 : ℕ) * (π / 3))) = p at *
    generalize cross d (e (Q.θ + (0 + 1 : ℕ) * (π / 3))) = q at *
    have x01 : ¬ (p * q < 0 ∧ q * (q - p) < 0) := fun ⟨h1, h2⟩ => by nlinarith [sq_nonneg q]
    have x02 : ¬ (p * q < 0 ∧ (q - p) * -p < 0) := fun ⟨h1, h2⟩ => by nlinarith [sq_nonneg p]
    have x12 : ¬ (q * (q - p) < 0 ∧ (q - p) * -p < 0) := fun ⟨h1, h2⟩ => by nlinarith [sq_nonneg (q - p)]
    rcases mid_cases n0 n1 n2 with h1 | h1 | h1
    · refine ⟨0, m0.2 h1, fun s hs hm => ?_⟩
      interval_cases s
      · rfl
      · exact absurd ⟨h1, m1.1 hm⟩ x01
      · exact absurd ⟨h1, m2.1 hm⟩ x02
    · refine ⟨2, m2.2 h1, fun s hs hm => ?_⟩
      interval_cases s
      · exact absurd ⟨m0.1 hm, h1⟩ x02
      · exact absurd ⟨m1.1 hm, h1⟩ x12
      · rfl
    · have h1 : q * (q - p) < 0 := by linarith
      refine ⟨1, m1.2 h1, fun s hs hm => ?_⟩
      interval_cases s
      · exact absurd ⟨m0.1 hm, h1⟩ x01
      · rfl
      · exact absurd ⟨h1, m2.1 hm⟩ x12
  obtain ⟨r, hr, hu⟩ := huniq
  have hmod : ∀ s m : ℕ, Q.Mid d (s + 3 * m) ↔ Q.Mid d s := by
    intro s m
    induction m with
    | zero => rfl
    | succ m ih => rw [← ih, show s + 3 * (m + 1) = s + 3 * m + 3 by ring, mid_add_three]
  have htri : ∀ (a : ℝ²) (m : ℕ), utri Q.θ a (r + 3 * m) = utri Q.θ a r ∨ utri Q.θ a (r + 3 * m) = utri Q.θ a (r + 3) := by
    intro a m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases Nat.lt_or_ge m 2 with hm | hm
      · interval_cases m
        · exact Or.inl rfl
        · exact Or.inr rfl
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
        have h6 : utri Q.θ a (r + 3 * (2 + n)) = utri Q.θ a (r + 3 * n) := by
          rw [show r + 3 * (2 + n) = r + 3 * n + 6 by ring]
          exact congrArg (convexHull ℝ) (utriSet_add_six _ _ _)
        rw [h6]
        exact ih n (by omega)
  refine ⟨r, hr, fun a => ?_⟩
  ext z
  rw [mem_D]
  constructor
  · rintro ⟨k, hk, hz⟩
    have hk' : k % 3 = r := hu _ (Nat.mod_lt _ (by norm_num)) ((hmod (k % 3) (k / 3)).1 (by rwa [Nat.mod_add_div]))
    rw [← Nat.mod_add_div k 3, hk'] at hz
    rcases htri a (k / 3) with h1 | h1 <;> rw [h1] at hz
    · exact Or.inl hz
    · exact Or.inr hz
  · rintro (hz | hz)
    · exact ⟨r, hr, hz⟩
    · exact ⟨r + 3, (mid_add_three r).2 hr, hz⟩

/-- **The area of a cell.** -/
theorem volume_D (h : Q.Skew d) (a : ℝ²) : volume (Q.D d a) = ENNReal.ofReal (√3 / 2) := by
  obtain ⟨k, -, hk⟩ := exists_D_eq h
  have hne : utriSet Q.θ a k ≠ utriSet Q.θ a (k + 3) := by
    intro h1
    have h2 : nbr Q.θ a k ∈ utriSet Q.θ a (k + 3) := h1 ▸ Or.inr (Or.inl rfl)
    have hn := norm_e (Q.θ + k * (π / 3))
    rw [utriSet, nbr, nbr, nbr, show k + 3 + 1 = k + 1 + 3 by ring, e_opp, e_opp] at h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, add_eq_left, add_right_inj] at h2
    rcases h2 with h2 | h2 | h2
    · rw [h2, norm_zero] at hn
      exact zero_ne_one hn
    · have h3 := cross_dir Q.θ k
      have h4 := congrArg (fun w => cross w (e (Q.θ + (k + 1 : ℕ) * (π / 3)))) h2
      simp only [cross_neg_left, h3] at h4
      have : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
      linarith
    · have h3 := cross_dir Q.θ k
      rw [h2, cross_swap, cross_neg_right, cross_self] at h3
      have : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
      linarith
  rw [hk, measure_union₀ (measurableSet_utri _ _ _).nullMeasurableSet
    (aedisjoint_utri (self_mem_unitLattice Q.θ a) (self_mem_unitLattice Q.θ a) hne), volume_utri, volume_utri,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Cut

end

end E99Hoop
