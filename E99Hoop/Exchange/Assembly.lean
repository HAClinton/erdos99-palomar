module

public import E99Hoop.Exchange.Setup
public import E99Hoop.Poly.Triangulated

@[expose] public section

/-!
# The exchange: one new set from pieces, and its count (Lemma 5.6 and formula (5.3); Lean push HEXCH)

`assembly`: let `A` be a bare hoop that is an optimum, `W` a finite 1-separated set inside its hull (all pieces of walls, all kept points), `L₀` a unit lattice with a
centred tile. Lay `L₀` in the hull and take out the sites at distance < 1 from `W`. The new set is 1-separated and lies in the open hull, so its diameter is smaller
than that of `A`, and by the definition of an optimum it has fewer points. (No minimality is used.) Counted by areas:
`Ex(A) ≤ area(bad) - h·|W| + (h/2)(k + 2)`, where `badArea` is the part of the hull in the tiles of the sites that are missing.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop.Exchange

noncomputable section

/-- The part of the hull in the tiles of the sites that are not used: those not inside the hull and those near a point of `W`. -/
def badArea (A : Finset ℝ²) (θ : ℝ) (o : ℝ²) (P : Set ℝ²) (W : Finset ℝ²) : Set ℝ² :=
  {z ∈ convexHull ℝ (A : Set ℝ²) | ∃ x ∈ unitLattice θ o, z - x ∈ P ∧ (x ∉ interior (convexHull ℝ (A : Set ℝ²)) ∨ ∃ p ∈ W, dist x p < 1)}

/-- Two points of the open hull are nearer to each other than the diameter. -/
theorem dist_lt_of_interior {K : Set ℝ²} {D : ℝ} (hD : ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ D) (hD0 : 0 < D) {p q : ℝ²} (hp : p ∈ interior K) (hq : q ∈ interior K) :
    dist p q < D := by
  rcases eq_or_ne p q with rfl | hne
  · simpa using hD0
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
  have hn : 0 < ‖p - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set t := r / (2 * ‖p - q‖) with ht
  have ht0 : 0 < t := by positivity
  have h1 : p + t • (p - q) ∈ K := by
    refine interior_subset (hb ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le, ht, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have h2 := hD _ h1 _ (interior_subset hq)
  have h3 : p + t • (p - q) - q = (1 + t) • (p - q) := by module
  rw [dist_eq_norm, h3, norm_smul, Real.norm_of_nonneg (by linarith)] at h2
  rw [dist_eq_norm]
  nlinarith

variable {A : Finset ℝ²} {k : ℕ} {v : ZMod k → ℝ²}

/-- **Lemma 5.6, last sentence**: a 1-separated set in the open hull of an optimum has fewer points. -/
theorem card_lt_of_interior {n : ℕ} (h : Hoop A k v) (hA : Erdos99Lean.IsOptimal n A) {X : Finset ℝ²} (hs : Sep (X : Set ℝ²))
    (hi : ∀ p ∈ X, p ∈ interior (convexHull ℝ (A : Set ℝ²))) : X.card < A.card := by
  by_contra hc
  rw [not_lt, hA.1] at hc
  obtain ⟨B, hBX, hBn⟩ := Finset.exists_subset_card_eq hc
  have hD0 : 0 < Metric.diam (A : Set ℝ²) := by
    have h1 := h.side 0
    have h2 := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (Finset.mem_coe.2 (h.mem 0)) (Finset.mem_coe.2 (h.mem (0 + 1)))
    linarith
  have h1 : Metric.diam (A : Set ℝ²) ≤ Metric.diam (B : Set ℝ²) :=
    hA.diam_le_of_separated hBn fun p hp q hq hne => hs p (hBX hp) q (hBX hq) hne
  have hne : B.Nonempty := by
    rw [← Finset.card_pos, hBn, ← hA.1]
    exact Finset.card_pos.2 ⟨_, h.mem 0⟩
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (B ×ˢ B) (fun x => dist x.1 x.2) (hne.product hne)
  have h2 : Metric.diam (B : Set ℝ²) ≤ dist x.1 x.2 :=
    Metric.diam_le_of_forall_dist_le dist_nonneg fun p hp q hq => hmax (p, q) (Finset.mk_mem_product hp hq)
  have hx' := Finset.mem_product.1 hx
  have h3 := dist_lt_of_interior (fun p hp q hq => h.dist_le_diam hp hq) hD0 (hi _ (hBX hx'.1)) (hi _ (hBX hx'.2))
  linarith

/-- **The assembly** (Lemma 5.6 with the count (5.3)). -/
theorem assembly {n : ℕ} (h : Hoop A k v) (hA : Erdos99Lean.IsOptimal n A) {𝒯 : Finset (Finset ℝ²)} (h𝒯 : IsDelaunay A 𝒯) {θ : ℝ} {P : Set ℝ²} (hP : Tile θ P)
    (o : ℝ²) {W : Finset ℝ²} (hs : Sep (W : Set ℝ²)) (hi : ∀ p ∈ W, p ∈ interior (convexHull ℝ (A : Set ℝ²))) :
    Ex 𝒯 ≤ volume.real (badArea A θ o P W) - √3 / 2 * W.card + √3 / 4 * (k + 2) := by
  classical
  set F := convexHull ℝ (A : Set ℝ²) with hF
  have hFb : Bornology.IsBounded F := isBounded_convexHull.2 A.finite_toSet.isBounded
  have hfin : {x ∈ unitLattice θ o | x ∈ interior F ∧ ∀ p ∈ W, 1 ≤ dist x p}.Finite := by
    refine ((sep_unitLattice θ o).finite_inter (hFb.subset interior_subset)).subset ?_
    rintro x ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
  set Y := hfin.toFinset with hY
  have mY : ∀ {x}, x ∈ Y ↔ x ∈ unitLattice θ o ∧ x ∈ interior F ∧ ∀ p ∈ W, 1 ≤ dist x p := fun {x} => hfin.mem_toFinset
  have hdis : Disjoint Y W := by
    rw [Finset.disjoint_left]
    intro x hx hxW
    have := (mY.1 hx).2.2 x hxW
    rw [dist_self] at this
    linarith
  have hsep : Sep ((Y ∪ W : Finset ℝ²) : Set ℝ²) := by
    intro p hp q hq hne
    rw [Finset.mem_coe, Finset.mem_union] at hp hq
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · exact sep_unitLattice θ o p (mY.1 hp).1 q (mY.1 hq).1 hne
    · exact (mY.1 hp).2.2 q hq
    · rw [dist_comm]
      exact (mY.1 hq).2.2 p hp
    · exact hs p hp q hq hne
  have hcard := card_lt_of_interior h hA hsep fun p hp => by
    rcases Finset.mem_union.1 hp with hp | hp
    · exact (mY.1 hp).2.1
    · exact hi p hp
  rw [Finset.card_union_of_disjoint hdis] at hcard
  have hcard' : (Y.card : ℝ) + W.card + 1 ≤ A.card := by exact_mod_cast hcard
  -- the tiles
  have hcell : ∀ x : ℝ², volume {z | z - x ∈ P} = ENNReal.ofReal (√3 / 2) := fun x => by
    rw [← hP.vol]
    have : {z | z - x ∈ P} = (fun z => z - x) ⁻¹' P := rfl
    rw [this, (measurePreserving_sub_right volume x).measure_preimage hP.meas.nullMeasurableSet]
  have hbt : volume (badArea A θ o P W) ≠ ⊤ := ((measure_mono (show badArea A θ o P W ⊆ convexHull ℝ (A : Set ℝ²) from fun z hz => hz.1)).trans_lt hFb.measure_lt_top).ne
  have hsub : F ⊆ (⋃ x ∈ Y, {z | z - x ∈ P}) ∪ badArea A θ o P W := by
    intro z hz
    obtain ⟨x, hx, hzx⟩ := hP.cover o z
    by_cases hxY : x ∈ Y
    · exact Or.inl (Set.mem_biUnion hxY hzx)
    · refine Or.inr ⟨hz, x, hx, hzx, ?_⟩
      by_contra hc
      push Not at hc
      exact hxY (mY.2 ⟨hx, hc.1, hc.2⟩)
  have harea : (volume F).toReal ≤ √3 / 2 * Y.card + volume.real (badArea A θ o P W) := by
    have h1 : volume F ≤ ENNReal.ofReal (√3 / 2 * Y.card) + volume (badArea A θ o P W) := by
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add_left ?_ _))
      refine (measure_biUnion_finset_le _ _).trans (le_of_eq ?_)
      rw [Finset.sum_congr rfl fun x _ => hcell x, Finset.sum_const, nsmul_eq_mul, mul_comm (√3 / 2), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hbt⟩) h1
    have h3 : 0 ≤ √3 / 2 * (Y.card : ℝ) := mul_nonneg (div_nonneg (Real.sqrt_nonneg 3) two_pos.le) (Nat.cast_nonneg _)
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hbt, ENNReal.toReal_ofReal h3] at h2
    exact h2
  rw [h.Ex_eq h𝒯, ← hF]
  have h3 := mul_le_mul_of_nonneg_left hcard' (Real.sqrt_nonneg 3)
  generalize volume.real (badArea A θ o P W) = b at *
  generalize (volume F).toReal = f at *
  generalize (Y.card : ℝ) = y at *
  generalize (W.card : ℝ) = w at *
  generalize (A.card : ℝ) = a at *
  have h4 : √3 * (y + w + 1) = √3 * y + √3 * w + √3 := by ring
  have h5 : √3 / 4 * (2 * a - k - 2) = √3 * a / 2 - √3 / 4 * (k + 2) := by ring
  have h6 : √3 / 2 * y = √3 * y / 2 := by ring
  have h7 : √3 / 2 * w = √3 * w / 2 := by ring
  have h8 := Real.sqrt_nonneg 3
  rw [h5, h7]
  rw [h6] at harea
  rw [h4] at h3
  linarith

end

end E99Hoop.Exchange
