module

public import E99Hoop.Zigzag.CountTile
public import E99Hoop.Zigzag.Setup
public import E99Hoop.Wall.Packing

@[expose] public section

/-!
# The count of a wall by uncovered area (Lean push HZIG, helper D)

* `isWall_sawX`, `hasRow_sawX`: the new set is a wall over `unitLattice τ 0` with skin depth `D`, and it carries the row.
* `area_le`: under the ramp every point of the stretch is uncovered or lies in the tile of a used site.
* `stretch_le`: the cost of a stretch is at most the uncovered area over it less `√3/2` for each point of `W`, up to `28N/K + 6(D + K) + 100`.
* `wallCount : WallCount`.

The hypothesis of `WallCount` on the height of `P₀` isn't used. From other pushes: `integral_under_ramp` (HEXCH), `costLE_of_forall`, `card_rect_le`, `bddBelow_wallCosts` (HWALL).
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Zigzag

namespace Wc

open Exchange

noncomputable section

variable {τ : ℝ} {P₀ P₁ : Set ℝ²} {g : ℝ² → ℝ} {W : Set ℝ²} {D : ℝ}

/- ### The new set is a wall with the row -/

theorem useQ_low (hS : SawData g W D) {q : ℝ²} (hq : q ∈ useQ τ g W) : q 1 < -2 := by
  by_contra h
  have h1 := hS.top q (not_lt.1 h)
  have h2 := hq.2.1
  linarith

theorem useP_high (hS : SawData g W D) {p : ℝ²} (hp : p ∈ useP g W) : -D < p 1 := by
  by_contra h
  have h1 := hS.bot p (not_lt.1 h)
  have h2 := hp.2.2.1
  linarith

theorem dist_useP_useQ (hS : SawData g W D) {p q : ℝ²} (hp : p ∈ useP g W) (hq : q ∈ useQ τ g W) : 1 ≤ dist p q := by
  have h1 := (le_abs_self _).trans (hS.lip p q)
  have h2 := hp.2.2.1
  have h3 := hq.2.1
  linarith

theorem sep_sawX (hS : SawData g W D) : Sep (sawX τ g W) := by
  rintro p (hp | hp | hp) q (hq | hq | hq) hne
  · exact hS.sep p hp q hq hne
  · rw [dist_comm]
    exact hq.2.2.2 p hp
  · rw [dist_comm]
    exact hq.2.2 p hp
  · exact hp.2.2.2 q hq
  · exact sep_unitLattice 0 0 p hp.1 q hq.1 hne
  · exact dist_useP_useQ hS hp hq
  · exact hp.2.2 q hq
  · rw [dist_comm]
    exact dist_useP_useQ hS hq hp
  · exact sep_unitLattice τ 0 p hp.1 q hq.1 hne

theorem sawX_nonpos (hS : SawData g W D) {p : ℝ²} (hp : p ∈ sawX τ g W) : p 1 ≤ 0 := by
  rcases hp with hp | hp | hp
  · linarith [hS.deep p hp]
  · exact hp.2.1
  · linarith [useQ_low hS hp]

/-- A site of the lower lattice below the depth `D` is used. -/
theorem mem_useQ_of_deep (hS : SawData g W D) {q : ℝ²} (hq : q ∈ unitLattice τ 0) (h : q 1 < -D) : q ∈ useQ τ g W := by
  refine ⟨hq, hS.bot q h.le, fun w hw => ?_⟩
  have h1 := hS.high w hw
  have h2 := (LatK.abs_coord_le (q - w)).2
  rw [PiLp.sub_apply, ← dist_eq_norm] at h2
  linarith [neg_abs_le (q 1 - w 1)]

/-- **The new set is a wall** of skin depth `D` over the lower lattice. -/
theorem isWall_sawX (hS : SawData g W D) : IsWallBelow (unitLattice τ 0) (sawX τ g W) D := by
  refine ⟨sep_sawX hS, fun p hp => sawX_nonpos hS hp, fun p hp => ⟨?_, fun h => Or.inr (Or.inr (mem_useQ_of_deep hS h hp))⟩⟩
  rintro (h | h | h)
  · linarith [hS.high p h]
  · linarith [useP_high hS h]
  · exact h.1

theorem row_mem (m : ℤ) : (!₂[(m : ℝ), 0] : ℝ²) ∈ unitLattice 0 0 := by
  rw [mem_unitLattice]
  refine ⟨m, 0, ?_⟩
  refine ext2 ?_ ?_ <;> simp

theorem row_mem_useP (hS : SawData g W D) (m : ℤ) : (!₂[(m : ℝ), 0] : ℝ²) ∈ useP g W := by
  have h0 : (!₂[(m : ℝ), 0] : ℝ²) 1 = 0 := rfl
  refine ⟨row_mem m, h0.le, hS.top _ (by rw [h0]; norm_num), fun w hw => ?_⟩
  have h1 := hS.deep w hw
  have h2 := (LatK.abs_coord_le ((!₂[(m : ℝ), 0] : ℝ²) - w)).2
  rw [PiLp.sub_apply, ← dist_eq_norm, h0] at h2
  linarith [le_abs_self (0 - w 1)]

/-- **The new set carries the row.** -/
theorem hasRow_sawX (hS : SawData g W D) : HasRow (sawX τ g W) := fun m => Or.inr (Or.inl (row_mem_useP hS m))

/- ### The area -/

/-- The uncovered part of a stretch. -/
def uncS (τ : ℝ) (P₀ P₁ : Set ℝ²) (g : ℝ² → ℝ) (W : Set ℝ²) (N : ℝ) : Set ℝ² := unc τ P₀ P₁ g W ∩ {z | 0 ≤ z 0 ∧ z 0 ≤ N}

theorem uncS_ne_top (h1 : Tile τ P₁) (hS : SawData g W D) (N : ℝ) : volume (uncS τ P₀ P₁ g W N) ≠ ⊤ := by
  have hsub : uncS τ P₀ P₁ g W N ⊆ rect 0 N (-(D + 1)) 0 := by
    rintro z ⟨⟨h2, -, h3⟩, h4⟩
    refine ⟨h4, ?_, h2.le⟩
    by_contra h5
    obtain ⟨q, hq, hzq⟩ := h1.cover 0 z
    have h6 := abs_le.1 (h1.coord_le (x := q) (z := z) hzq).2
    exact h3 q (mem_useQ_of_deep hS hq (by linarith [h6.1])) hzq
  refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
  rw [volume_rect]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- **Under the ramp every point of the stretch is uncovered or in the tile of a used site.** `AP`, `AQ` hold the used sites near the stretch. -/
theorem area_le (h0 : Tile 0 P₀) (h1 : Tile τ P₁) (hS : SawData g W D) {K N : ℝ} (hK : 1 ≤ K) (hN : 0 ≤ N) {AP AQ : Finset ℝ²}
    (mP : ∀ p ∈ useP g W, p ∈ rect (-1) (N + 1) (-(D + K + 1)) 0 → p ∈ AP) (mQ : ∀ q ∈ useQ τ g W, q ∈ rect (-1) (N + 1) (-(D + K + 1)) 0 → q ∈ AQ) :
    N * (D + K / 2) ≤ volume.real (uncS τ P₀ P₁ g W N) + ∑ x ∈ AP, (∫ z in cellAt P₀ x ∩ low, rmp D K z) + ∑ x ∈ AQ, ∫ z in cellAt P₁ x ∩ low, rmp D K z := by
  have k0 : 0 < K := by linarith
  have hD := hS.D_ge
  have hUfin := uncS_ne_top (P₀ := P₀) h1 hS N
  set U := toMeasurable volume (uncS τ P₀ P₁ g W N) with hU
  have hUm : MeasurableSet U := measurableSet_toMeasurable _ _
  have hUv : volume U = volume (uncS τ P₀ P₁ g W N) := measure_toMeasurable _
  have hUi : Integrable (U.indicator fun _ => (1 : ℝ)) := (integrable_indicator_iff hUm).2 (integrableOn_const (by rw [hUv]; exact hUfin))
  have cellI : ∀ {θ : ℝ} {P : Set ℝ²}, Tile θ P → ∀ x, MeasurableSet (cellAt P x ∩ low) ∧ Integrable ((cellAt P x ∩ low).indicator (rmp D K)) := fun h x => by
    have m := (h.measurableSet_cellAt x).inter measurableSet_low
    exact ⟨m, (integrable_indicator_iff m).2 (integrableOn_rmp D K (ne_top_of_le_ne_top (cell_ne_top h x) (measure_mono Set.inter_subset_left)))⟩
  have hPi : Integrable fun z => ∑ x ∈ AP, (cellAt P₀ x ∩ low).indicator (rmp D K) z := integrable_finsetSum AP fun x _ => (cellI h0 x).2
  have hQi : Integrable fun z => ∑ x ∈ AQ, (cellAt P₁ x ∩ low).indicator (rmp D K) z := integrable_finsetSum AQ fun x _ => (cellI h1 x).2
  have hu := integral_under_ramp (T := D) (K := K) (D := D + K) (by linarith) k0 le_rfl 0 hN
  have hline : ∀ᵐ z : ℝ², z ∉ rect 0 N 0 0 := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [volume_rect, sub_self, ENNReal.ofReal_zero, mul_zero]
  have nn : ∀ (S : Set ℝ²) (z : ℝ²), 0 ≤ S.indicator (rmp D K) z := fun S z => Set.indicator_nonneg (fun z _ => rmp_nonneg D K z) z
  have key : ∀ᵐ z : ℝ², (Set.Ico 0 (0 + N)).indicator (fun _ => (1 : ℝ)) (z 0) * (Set.Icc (-(D + K)) 0).indicator (fun y => ramp D K (-y)) (z 1) ≤
      U.indicator (fun _ => (1 : ℝ)) z + ∑ x ∈ AP, (cellAt P₀ x ∩ low).indicator (rmp D K) z + ∑ x ∈ AQ, (cellAt P₁ x ∩ low).indicator (rmp D K) z := by
    filter_upwards [hline] with z hz
    have a1 : 0 ≤ U.indicator (fun _ => (1 : ℝ)) z := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have a2 : 0 ≤ ∑ x ∈ AP, (cellAt P₀ x ∩ low).indicator (rmp D K) z := Finset.sum_nonneg fun x _ => nn _ z
    have a3 : 0 ≤ ∑ x ∈ AQ, (cellAt P₁ x ∩ low).indicator (rmp D K) z := Finset.sum_nonneg fun x _ => nn _ z
    by_cases c0 : z 0 ∈ Set.Ico 0 (0 + N)
    swap
    · rw [Set.indicator_of_notMem c0, zero_mul]
      linarith
    by_cases c1 : z 1 ∈ Set.Icc (-(D + K)) 0
    swap
    · rw [Set.indicator_of_notMem c1, mul_zero]
      linarith
    rw [Set.indicator_of_mem c0, Set.indicator_of_mem c1, one_mul]
    rw [zero_add] at c0
    have hz1 : z 1 < 0 := lt_of_le_of_ne c1.2 fun h => hz ⟨⟨c0.1, c0.2.le⟩, h.ge, h.le⟩
    change rmp D K z ≤ _
    have near : ∀ {θ : ℝ} {P : Set ℝ²}, Tile θ P → ∀ x : ℝ², x 1 ≤ 0 → z - x ∈ P → x ∈ rect (-1) (N + 1) (-(D + K + 1)) 0 := fun h x hx hzx => by
      obtain ⟨d0, d1⟩ := h.coord_le (x := x) (z := z) hzx
      rw [abs_le] at d0 d1
      exact ⟨⟨by linarith [c0.1, d0.2], by linarith [c0.2, d0.1]⟩, by linarith [c1.1, d1.2], hx⟩
    by_cases hP : ∃ p ∈ useP g W, z - p ∈ P₀
    · obtain ⟨p, hp, hzp⟩ := hP
      have h2 := Finset.single_le_sum (f := fun x => (cellAt P₀ x ∩ low).indicator (rmp D K) z) (fun x _ => nn _ z) (mP p hp (near h0 p hp.2.1 hzp))
      have h3 : (cellAt P₀ p ∩ low).indicator (rmp D K) z = rmp D K z := Set.indicator_of_mem (show z ∈ cellAt P₀ p ∩ low from ⟨hzp, hz1⟩) _
      simp only [h3] at h2
      linarith
    · by_cases hQ : ∃ q ∈ useQ τ g W, z - q ∈ P₁
      · obtain ⟨q, hq, hzq⟩ := hQ
        have h2 := Finset.single_le_sum (f := fun x => (cellAt P₁ x ∩ low).indicator (rmp D K) z) (fun x _ => nn _ z)
          (mQ q hq (near h1 q (by linarith [useQ_low hS hq]) hzq))
        have h3 : (cellAt P₁ q ∩ low).indicator (rmp D K) z = rmp D K z := Set.indicator_of_mem (show z ∈ cellAt P₁ q ∩ low from ⟨hzq, hz1⟩) _
        simp only [h3] at h2
        linarith
      · push Not at hP hQ
        have h2 : z ∈ U := subset_toMeasurable _ _ ⟨⟨hz1, hP, hQ⟩, c0.1, c0.2.le⟩
        rw [Set.indicator_of_mem h2]
        linarith [rmp_le_one D K z]
  have hHi : Integrable fun z : ℝ² => (Set.Ico 0 (0 + N)).indicator (fun _ => (1 : ℝ)) (z 0) * (Set.Icc (-(D + K)) 0).indicator (fun y => ramp D K (-y)) (z 1) := by
    have c0 : Measurable fun z : ℝ² => z 0 := by fun_prop
    have c1 : Measurable fun z : ℝ² => z 1 := by fun_prop
    have c : Continuous fun y => ramp D K (-y) := (continuous_ramp D K).comp continuous_neg
    have m := ((measurable_const.indicator measurableSet_Ico : Measurable ((Set.Ico 0 (0 + N)).indicator fun _ => (1 : ℝ))).comp c0).mul
      ((c.measurable.indicator (measurableSet_Icc (a := -(D + K)) (b := 0))).comp c1)
    refine ((hUi.add hPi).add hQi).mono' m.aestronglyMeasurable ?_
    filter_upwards [key] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Set.indicator_nonneg (fun _ _ => ramp_nonneg _ _ _) _))]
    exact hz
  have hint := integral_mono_ae hHi ((hUi.add hPi).add hQi) key
  rw [hu] at hint
  refine hint.trans (le_of_eq ?_)
  refine (integral_add (hUi.add hPi) hQi).trans ?_
  congr 1
  · refine (integral_add hUi hPi).trans ?_
    congr 1
    · rw [integral_indicator hUm, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, hUv, measureReal_def]
    · rw [integral_finsetSum _ fun x _ => (cellI h0 x).2]
      exact Finset.sum_congr rfl fun x _ => integral_indicator (cellI h0 x).1
  · rw [integral_finsetSum _ fun x _ => (cellI h1 x).2]
    exact Finset.sum_congr rfl fun x _ => integral_indicator (cellI h1 x).1

/- ### The cost of a stretch -/

/-- The row has at least `N` sites over a stretch of length `N`. -/
theorem row_count (hS : SawData g W D) {N H : ℝ} (hH : 0 ≤ H) {AP : Finset ℝ²} (mP : ∀ p ∈ useP g W, p ∈ rect (-1) (N + 1) (-H) 0 → p ∈ AP) :
    N ≤ ∑ x ∈ AP, onRow x := by
  classical
  set f : ℕ → ℝ² := fun m => !₂[(m : ℝ), 0] with hf
  have hinj : Function.Injective f := fun a b h => by
    have h1 := congrArg (fun v : ℝ² => v 0) h
    have h2 : (a : ℝ) = b := h1
    exact_mod_cast h2
  have hsub : (Finset.range ⌈N⌉₊).image f ⊆ AP.filter fun x => x 1 = 0 := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hx
    have h1 : (m : ℝ) < N := Nat.lt_ceil.1 (Finset.mem_range.1 hm)
    have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h3 : f m 0 = m := rfl
    have h4 : f m 1 = 0 := rfl
    have h5 : f m ∈ useP g W := by
      have := row_mem_useP hS (m : ℤ)
      rwa [Int.cast_natCast] at this
    refine Finset.mem_filter.2 ⟨mP _ h5 ⟨⟨?_, ?_⟩, ?_, ?_⟩, h4⟩
    · rw [h3]; linarith
    · rw [h3]; linarith
    · rw [h4]; linarith
    · exact h4.le
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at h1
  have h2 : ∑ x ∈ AP, onRow x = ((AP.filter fun x => x 1 = 0).card : ℝ) := by
    unfold onRow
    rw [Finset.sum_boole]
  rw [h2]
  exact (Nat.le_ceil N).trans (by exact_mod_cast h1)

/-- **The cost of a stretch**: at most the uncovered area less `√3/2` for each point of `W`, up to an error that is small against long stretches. -/
theorem stretch_le (h0 : Tile 0 P₀) (h1 : Tile τ P₁) (hS : SawData g W D) {K N : ℝ} (hK : 1 ≤ K) (hN : 0 ≤ N) :
    stretchCost (sawX τ g W) D K 0 N ≤
      volume.real (uncS τ P₀ P₁ g W N) - √3 / 2 * ({p ∈ W | 0 ≤ p 0 ∧ p 0 < N}.ncard : ℝ) + (28 * (N / K) + 6 * (D + K) + 100) := by
  classical
  have k0 : 0 < K := by linarith
  have hD := hS.D_ge
  have hsep := sep_sawX (τ := τ) hS
  have sP : useP g W ⊆ sawX τ g W := fun p hp => Or.inr (Or.inl hp)
  have sQ : useQ τ g W ⊆ sawX τ g W := fun p hp => Or.inr (Or.inr hp)
  have fP := rect_finite (hsep.mono sP) (-1) (N + 1) (-(D + K + 1)) 0
  have fQ := rect_finite (hsep.mono sQ) (-1) (N + 1) (-(D + K + 1)) 0
  have fW : {p ∈ W | 0 ≤ p 0 ∧ p 0 < N}.Finite := by
    refine (rect_finite hS.sep 0 N (-D) 0).subset ?_
    rintro p ⟨hp, h2, h3⟩
    exact ⟨hp, ⟨h2, h3.le⟩, by linarith [hS.high p hp], by linarith [hS.deep p hp]⟩
  have fB := strip_finite hsep (fun p hp => sawX_nonpos hS hp) 0 N (D + K)
  set AP := fP.toFinset with hAP
  set AQ := fQ.toFinset with hAQ
  set WN := fW.toFinset with hWN
  set B := fB.toFinset with hB
  have mP : ∀ p, p ∈ AP ↔ p ∈ useP g W ∧ p ∈ rect (-1) (N + 1) (-(D + K + 1)) 0 := fun p => by rw [hAP, Set.Finite.mem_toFinset]; rfl
  have mQ : ∀ p, p ∈ AQ ↔ p ∈ useQ τ g W ∧ p ∈ rect (-1) (N + 1) (-(D + K + 1)) 0 := fun p => by rw [hAQ, Set.Finite.mem_toFinset]; rfl
  have mW : ∀ p, p ∈ WN ↔ p ∈ W ∧ 0 ≤ p 0 ∧ p 0 < N := fun p => by rw [hWN, Set.Finite.mem_toFinset]; rfl
  have mB : ∀ p, p ∈ B ↔ p ∈ sawX τ g W ∧ 0 ≤ p 0 ∧ p 0 < 0 + N ∧ -(D + K) ≤ p 1 := fun p => by rw [hB, Set.Finite.mem_toFinset]; rfl
  -- the area
  have area := area_le h0 h1 hS hK hN (fun p hp h => (mP p).2 ⟨hp, h⟩) fun q hq h => (mQ q).2 ⟨hq, h⟩
  have sumP := sites_sum h0 (T := D) (by linarith) hK hN (hsep.mono fun x hx => sP ((mP x).1 hx).1) fun x hx => ((mP x).1 hx).2.1
  have sumQ := sites_sum h1 (T := D) (by linarith) hK hN (hsep.mono fun x hx => sQ ((mQ x).1 hx).1) fun x hx => ((mQ x).1 hx).2.1
  have row := row_count hS (H := D + K + 1) (by linarith) fun p hp h => (mP p).2 ⟨hp, h⟩
  have rowQ : 0 ≤ ∑ x ∈ AQ, onRow x := Finset.sum_nonneg fun x _ => by
    unfold onRow
    split_ifs <;> norm_num
  -- the points
  have dPQ : Disjoint AP AQ := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have h2 := dist_useP_useQ hS ((mP p).1 hp).1 ((mQ p).1 hq).1
    rw [dist_self] at h2
    linarith
  have dW : Disjoint WN (AP ∪ AQ) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have hw := ((mW p).1 hp).1
    rcases Finset.mem_union.1 hq with hq | hq
    · have h2 := ((mP p).1 hq).1.2.2.2 p hw
      rw [dist_self] at h2
      linarith
    · have h2 := ((mQ p).1 hq).1.2.2 p hw
      rw [dist_self] at h2
      linarith
  have hWr : ∑ x ∈ WN, ramp D K (-x 1) = ({p ∈ W | 0 ≤ p 0 ∧ p 0 < N}.ncard : ℝ) := by
    rw [Set.ncard_eq_toFinset_card _ fW, Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun p hp => ?_]
    · simp [hWN]
    · exact ramp_eq_one k0 (by linarith [hS.high p ((mW p).1 hp).1])
  set A := WN ∪ (AP ∪ AQ) with hA
  have hAs : ∑ x ∈ A, ramp D K (-x 1) = ({p ∈ W | 0 ≤ p 0 ∧ p 0 < N}.ncard : ℝ) + (∑ x ∈ AP, ramp D K (-x 1) + ∑ x ∈ AQ, ramp D K (-x 1)) := by
    rw [hA, Finset.sum_union dW, Finset.sum_union dPQ, hWr]
  have hAin : ∀ x ∈ A, x ∈ sawX τ g W ∧ x ∈ rect (-1) (N + 1) (-(D + K + 1)) 0 := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨hw, h2, h3⟩ := (mW x).1 hx
      exact ⟨Or.inl hw, ⟨by linarith, by linarith⟩, by linarith [hS.high x hw], by linarith [hS.deep x hw]⟩
    · rcases Finset.mem_union.1 hx with hx | hx
      · exact ⟨sP ((mP x).1 hx).1, ((mP x).1 hx).2⟩
      · exact ⟨sQ ((mQ x).1 hx).1, ((mQ x).1 hx).2⟩
  -- the sites near the ends
  have ends : ∀ (x₀ : ℝ) (E : Finset ℝ²), E ⊆ A → (∀ x ∈ E, x₀ ≤ x 0 ∧ x 0 ≤ x₀ + 1) → (E.card : ℝ) ≤ 4 / 3 * ((1 + 1) * (D + K + 1 + 1)) := fun x₀ E hE h => by
    refine card_rect_le (x₀ := x₀) (y₀ := -(D + K + 1)) (hsep.mono fun x hx => (hAin x (hE hx)).1) (by norm_num) (by linarith) fun x hx => ?_
    obtain ⟨-, -, h2, h3⟩ := hAin x (hE hx)
    exact ⟨h x hx, h2, by linarith⟩
  have hpt : ∑ x ∈ A, ramp D K (-x 1) ≤ ∑ x ∈ B, ramp D K (-x 1) + 16 / 3 * (D + K + 2) := by
    set E₁ := A.filter fun x => x 0 < 0 with hE₁
    set E₂ := A.filter fun x => N ≤ x 0 with hE₂
    have e1 := ends (-1) E₁ (Finset.filter_subset _ _) fun x hx => by
      obtain ⟨hx, h2⟩ := Finset.mem_filter.1 hx
      exact ⟨(hAin x hx).2.1.1, by linarith⟩
    have e2 := ends N E₂ (Finset.filter_subset _ _) fun x hx => by
      obtain ⟨hx, h2⟩ := Finset.mem_filter.1 hx
      exact ⟨h2, (hAin x hx).2.1.2⟩
    have hle : ∑ x ∈ A, ramp D K (-x 1) ≤ ∑ x ∈ B ∪ (E₁ ∪ E₂), ramp D K (-x 1) := by
      rw [← Finset.sum_filter_ne_zero A]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => ramp_nonneg _ _ _
      obtain ⟨hx, hne⟩ := Finset.mem_filter.1 hx
      by_cases c1 : x 0 < 0
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, c1⟩))
      by_cases c2 : N ≤ x 0
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, c2⟩))
      refine Finset.mem_union_left _ ((mB x).2 ⟨(hAin x hx).1, not_lt.1 c1, by linarith [not_le.1 c2], ?_⟩)
      by_contra c3
      exact hne (ramp_eq_zero k0 (by linarith [not_le.1 c3]))
    have hu : ∑ x ∈ B ∪ (E₁ ∪ E₂), ramp D K (-x 1) ≤ ∑ x ∈ B, ramp D K (-x 1) + ∑ x ∈ E₁ ∪ E₂, ramp D K (-x 1) := by
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => ramp_nonneg _ _ _)
    have hc : ∑ x ∈ E₁ ∪ E₂, ramp D K (-x 1) ≤ ((E₁ ∪ E₂).card : ℝ) := by
      refine (Finset.sum_le_card_nsmul _ _ 1 fun x _ => ramp_le_one _ _ _).trans ?_
      rw [nsmul_eq_mul, mul_one]
    have hc2 : ((E₁ ∪ E₂).card : ℝ) ≤ E₁.card + E₂.card := by exact_mod_cast Finset.card_union_le _ _
    linarith
  rw [hAs] at hpt
  have h30 : 0 ≤ √3 / 2 := by positivity
  have hpt2 := mul_le_mul_of_nonneg_left hpt h30
  have hend : √3 / 2 * (16 / 3 * (D + K + 2)) ≤ 16 / 3 * (D + K + 2) := mul_le_of_le_one_left (by linarith) half_sqrt3_le
  have hrow := mul_le_mul_of_nonneg_left row (show 0 ≤ √3 / 4 by positivity)
  have hrowQ := mul_nonneg (show 0 ≤ √3 / 4 by positivity) rowQ
  rw [stretchCost, finsum_mem_eq_finite_toFinset_sum _ fB, ← hB]
  rw [mul_add, mul_add, mul_add] at hpt2
  have e : N * (√3 / 4 + D + K / 2) = √3 / 4 * N + N * (D + K / 2) := by ring
  rw [e]
  linarith

end

end Wc

noncomputable section

/-- **The count of a wall by uncovered area**: if over all long stretches from 0 the area in no tile of a used site, less `√3/2` for each point of the copies, is at most
`c·N + C`, then the least cost of a wall with the row at the tilt `τ` is at most `c`. -/
theorem wallCount : WallCount := by
  intro τ P₀ P₁ g W D c C h0 _ h1 hS hunc
  have hD := hS.D_ge
  have hbdd : BddBelow (rimCosts τ) := (bddBelow_wallCosts τ).mono (rimCosts_subset τ)
  refine csInf_le hbdd ⟨0, sawX τ g W, Wc.hasRow_sawX hS, ?_⟩
  refine costLE_of_forall (Wc.isWall_sawX hS) (by linarith) fun ε hε => ?_
  set K := max 1 (56 / ε) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK2 : 56 / ε ≤ K := le_max_right _ _
  have k0 : 0 < K := by linarith
  refine ⟨D, K, le_rfl, hK1, le_trans (div_le_div_of_nonneg_right (by norm_num) hε.le) hK2, fun M => ?_⟩
  set Q := C + (6 * (D + K) + 100) with hQ
  set N := max (max M 1) (2 * Q / ε) with hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have hN2 : 2 * Q / ε ≤ N := le_max_right _ _
  refine ⟨0, N, (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  have a1 := Wc.stretch_le h0 h1 hS hK1 (by linarith : 0 ≤ N)
  have a2 := hunc N hN1
  have a3 : 28 * (N / K) ≤ ε / 2 * N := by
    rw [div_le_iff₀ hε] at hK2
    rw [← mul_div_assoc, div_le_iff₀ k0]
    have := mul_le_mul_of_nonneg_right hK2 (show 0 ≤ N by linarith)
    linarith
  have a4 : Q ≤ ε / 2 * N := by
    rw [div_le_iff₀ hε] at hN2
    linarith
  change volume.real (Wc.uncS τ P₀ P₁ g W N) - _ ≤ _ at a2
  linarith

end

end Zigzag

end E99Hoop
