module

public import E99Hoop.Exchange.WindowJoin
public import E99Hoop.Exchange.CollarSmall
public import E99Hoop.Exchange.KeptCount
public import E99Hoop.Exchange.Move
public import E99Hoop.Wall.Measurable

@[expose] public section

/-!
# The exchange: kept windows exist (Lemmas 2.3, 5.4, 5.5 of the text joined; helper K of Lean push HEXCH)

**`windowAt : WindowAt`**, the join of `collarSmall` (`CollarSmall.lean`), `keptCount` (`KeptCount.lean`) and `windowMove` (`Move.lean`).

* `WinAt.ae_goodTilt`: at almost every angle the lattices of a fixed direction have a good tilt against the rim (`countable_not_goodTilt`, `Wall/Measurable.lean`).
* `WinAt.exIn_le`: the excess counted by centroids is at most that of the triangles that meet the set.
* `WinAt.step`: the statement at one `n`, all numbers given; the direction of the lattice of the collar is first moved by a multiple of 60° next to `θ`.
* The mass bound for large `n` is `LimData.exMeet_lt` (`Limit/Local.lean`).
-/

open scoped EuclideanGeometry Topology
open Real MeasureTheory Filter

namespace E99Hoop.Exchange

noncomputable section

namespace WinAt

/-- At almost every angle `x` the lattices of the direction `β` have a good tilt against the rim at `e x`. -/
theorem ae_goodTilt (β : ℝ) : ∀ᵐ x : ℝ, GoodTilt (β - (x - π / 2)) := by
  have h : ((fun x : ℝ => β - (x - π / 2)) ⁻¹' {τ | ¬ GoodTilt τ}).Countable :=
    countable_not_goodTilt.preimage fun x y hxy => by
      linarith
  filter_upwards [h.ae_notMem volume] with x hx
  by_contra hn
  exact hx hn

/-- The excess counted by centroids is at most that of the triangles that meet the set. -/
theorem exIn_le {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} (hdel : IsDelaunay Y 𝒯) (hadm : ∀ T ∈ 𝒯, AdmissibleF T) (U : Set ℝ²) :
    exIn 𝒯 U ≤ exMeet 𝒯 U := by
  classical
  unfold exIn exMeet
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T hT _ => (hadm T (Finset.mem_filter.1 hT).1).exF_nonneg
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hT
  exact Finset.mem_filter.2 ⟨h1, _, Limit.centroid_mem (hdel.triple T h1).2.1, h2⟩

/-- `Skew` speaks of the direction of the lattice only. -/
theorem skew_congr {Q Q' : Cut} {d : ℝ²} (h : Q.θ = Q'.θ) (hd : Q.Skew d) : Q'.Skew d :=
  ⟨hd.1, fun k => h ▸ hd.2 k⟩

/-- **The step at one hoop.** `hkept` and `hmove` are what `KeptCount` and `WindowMove` give for `A`; `m` bounds the excess near the window. -/
theorem step {A : Finset ℝ²} {o : ℝ²} {𝒯 : Finset (Finset ℝ²)} {x ρ h κ κ₀ S C₁ C₂ θ β m : ℝ} (hκ : κ ≤ κ₀ / 2)
    (hL1 : 1 ≤ radius A * ρ) (hL2 : 12 < h * (radius A * ρ)) (hθ : |θ - β| ≤ κ₀ / 2)
    {θl : ℝ} {ol : ℝ²} (hfit : Fits (unitLattice θl ol) (A : Set ℝ²) (slab (o + radius A • e x) (x - π / 2) (3 / 5 * (radius A * ρ))
        (-(3 * h * (radius A * ρ))) (-(h / 2 * (radius A * ρ)))) κ (κ * (radius A * ρ) ^ 2))
    (htl : radius A * ρ * tiltDist θl θ ≤ κ)
    (hkept : ∀ (θl : ℝ) (ol : ℝ²),
      Fits (unitLattice θl ol) (A : Set ℝ²) (slab (o + radius A • e x) (x - π / 2) (3 / 5 * (radius A * ρ))
        (-(3 * h * (radius A * ρ))) (-(h / 2 * (radius A * ρ)))) κ (κ * (radius A * ρ) ^ 2) →
      ∃ Q : Cut, InWindow A o x ρ h κ Q ∧ Q.θ = θl ∧ ∀ d : ℝ², Q.Skew d → GenDir A d →
        volume.real (topPart A Q \ Q.lowD d) - √3 / 2 * ((kept A Q).card : ℝ) + √3 / 4 * ((keptRim A Q).card : ℝ) ≤
          exIn 𝒯 (Metric.closedBall (o + radius A • e x) (radius A * ((1 / 2 + 8 * h) * ρ))) + C₁ * h * (radius A * ρ))
    (hmove : ∀ (x' : ℝ) (Q : Cut), InWindow A o x' ρ h κ Q → tiltDist Q.θ (x' - π / 2 + (β - (x - π / 2))) ≤ κ₀ → ∀ (θ : ℝ) (o₀ d : ℝ²),
      |θ - Q.θ| * (radius A * ρ) ≤ κ₀ → Q.Skew (rot (Q.θ - θ) d) →
        ∃ (K : Finset ℝ²) (Kb : Set ℝ²), Sep (K : Set ℝ²) ∧ K.card = (kept A Q).card ∧ (∀ p ∈ K, p ∈ interior (hull A)) ∧
          (∀ p ∈ K, |wpos A o x' p| ≤ radius A * ρ * (1 / 2 - h) + S + 1 ∧ -(4 * h * (radius A * ρ)) ≤ wlvl A o x' p) ∧ volume Kb ≠ ⊤ ∧
          (∀ z ∈ hull A, ∀ y ∈ unitLattice θ o₀, z - y ∈ dT θ d → (∃ p ∈ K, dist y p < 1) → z ∈ Kb) ∧
          (∀ z ∈ hull A, ∀ y ∈ unitLattice θ o₀, z - y ∈ dT θ d → y ∉ interior (hull A) → |wpos A o x' z| ≤ radius A * ρ * (1 / 2 - h) →
            -(h / 4 * (radius A * ρ)) ≤ wlvl A o x' z → z ∈ Kb) ∧
          volume.real Kb ≤ volume.real (topPart A Q \ Q.lowD (rot (Q.θ - θ) d)) + C₂ * (h + h) * (radius A * ρ))
    (hm : exIn 𝒯 (Metric.closedBall (o + radius A • e x) (radius A * ((1 / 2 + 8 * h) * ρ))) ≤ (m + h * ρ) * radius A) :
    WindowStep A o x ρ h S θ (m + (C₁ + 2 * C₂ + 1) * h * ρ) := by
  classical
  -- the direction of the lattice of the collar, next to `θ`
  obtain ⟨y, j, hy1, hy2⟩ := exists_offset θl θ
  rw [hy1, unitLattice_add_int_mul] at hfit
  rw [hy2] at htl
  obtain ⟨Q, hQ, hQθ, hcount⟩ := hkept (θ + y) ol hfit
  have hyκ : |y| ≤ κ := by
    have := mul_le_mul_of_nonneg_right hL1 (abs_nonneg y)
    linarith
  have hκ0 : 0 ≤ κ := (abs_nonneg y).trans hyκ
  have htilt : tiltDist Q.θ (x - π / 2 + (β - (x - π / 2))) ≤ κ₀ := by
    rw [hQθ, add_sub_cancel]
    refine (tiltDist_le_abs _ _).trans ?_
    rw [show θ + y - β = y + (θ - β) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hturn : |θ - Q.θ| * (radius A * ρ) ≤ κ₀ := by
    rw [hQθ, sub_add_cancel_left, abs_neg, mul_comm]
    linarith
  refine ⟨Q.θ - θ, fun o₀ d hsk hgen => ?_⟩
  have hskQ : Q.Skew (rot (Q.θ - θ) d) := skew_congr (Q' := Q) (add_sub_cancel θ Q.θ) hsk
  obtain ⟨K, Kb, k1, k2, k3, k4, k5, k6, k7, k8⟩ := hmove x Q hQ htilt θ o₀ d hturn hskQ
  refine ⟨K, Kb, keptRim A Q, k1, k3, k4, k5, k6, k7, fun p hp hpf hp1 hp2 => ?_, ?_⟩
  · rw [Mv.wpos_eq hQ, ← Mv.half_eq hQ] at hp1
    rw [Mv.wlvl_eq hQ] at hp2
    refine Finset.mem_filter.2 ⟨hp, ⟨hp1, Or.inl ?_⟩, hpf⟩
    have := hQ.hi
    linarith
  · have h1 := hcount _ hskQ hgen
    rw [k2]
    have h2 : (m + (C₁ + 2 * C₂ + 1) * h * ρ) * radius A =
        (m + h * ρ) * radius A + C₁ * h * (radius A * ρ) + C₂ * (h + h) * (radius A * ρ) := by ring
    rw [h2]
    linarith

end WinAt

/-- **Kept windows exist** (Lemmas 2.3, 5.4 and 5.5 together): at almost every angle at which the class has the trace, for every small width and large `n`. -/
theorem windowAt : WindowAt := by
  obtain ⟨C₁, hC₁, H₁⟩ := keptCount
  obtain ⟨C₂, hC₂, H₂⟩ := windowMove
  refine ⟨C₁ + 2 * C₂ + 1, by positivity, fun h hh hh8 A hA L hround i θ hθ hθd => ?_⟩
  obtain ⟨κ₁, hκ₁, H₁⟩ := H₁ h hh hh8
  filter_upwards [collarSmall h hh hh8 A hA L i, WinAt.ae_goodTilt (L.θ i)] with x hcol hgood hx
  obtain ⟨κ₀, hκ₀, S, hS, ρ₀, hρ₀, H₂⟩ := H₂ _ h h hgood hh hh8 hh hh8
  obtain ⟨κ, hκd⟩ : ∃ κ, κ = min κ₁ (κ₀ / 2) := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκd]; exact lt_min hκ₁ (by positivity)
  have hκ1 : κ ≤ κ₁ := by rw [hκd]; exact min_le_left _ _
  have hκ2 : κ ≤ κ₀ / 2 := by rw [hκd]; exact min_le_right _ _
  filter_upwards [hcol hx κ hκ, Ioc_mem_nhdsGT (lt_min hρ₀ (show 0 < h / 10 by positivity))] with ρ hfit hρ
  have hρ1 : 0 < ρ := hρ.1
  obtain ⟨D₁, H₁⟩ := H₁ κ ρ hκ hκ1 hρ1 (hρ.2.trans (min_le_right _ _))
  obtain ⟨D₂, H₂⟩ := H₂ κ ρ hκ (hκ2.trans (by linarith)) hρ1 (hρ.2.trans (min_le_left _ _))
  have hlim := hA.limData L
  refine ⟨S, hS, ?_⟩
  filter_upwards [hfit, hround, hA.diam.eventually_ge_atTop D₁, hA.diam.eventually_ge_atTop D₂, hA.radius_top.eventually_ge_atTop (1 / ρ),
    hA.radius_top.eventually_gt_atTop (12 / (h * ρ)), Metric.tendsto_nhds.1 hθ (κ₀ / 2) (by positivity),
    hlim.exMeet_lt (y := e x) (s := (1 / 2 + 8 * h) * ρ) (η := h * ρ) (by positivity) (by positivity)]
    with n ⟨θl, ol, hf, htl⟩ hr hD1 hD2 hR1 hR2 hθn hm
  obtain ⟨k, v, hH⟩ := isBareHoop_iff.1 (hA.bare n)
  rw [div_le_iff₀ hρ1] at hR1
  rw [div_lt_iff₀ (by positivity)] at hR2
  rw [Real.dist_eq] at hθn
  refine WinAt.step (κ := κ) (κ₀ := κ₀) (𝒯 := L.tri n) (β := L.θ i) hκ2 hR1 (by linarith) hθn.le hf (le_trans ?_ htl)
    (H₁ (A n) k v (L.o n) (L.tri n) hH (hA.opt n) hr (L.del n) hD1 x) (H₂ (A n) k v (L.o n) hH hr hD2)
    ((WinAt.exIn_le (L.del n) (hlim.adm n) _).trans hm.le)
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have h1 := tiltDist_triangle θl (L.dir i n) (θ n)
  rw [tiltDist_comm (L.dir i n) (θ n), hθd n, add_zero] at h1
  exact h1

end

end E99Hoop.Exchange
