module

public import E99Hoop.Limit.Weak
public import E99Hoop.Limit.Local
public import E99Hoop.Limit.RimDens
public import E99Hoop.Dens.RealLabels

@[expose] public section

/-!
# Sections 2.1, 2.2, 2.5: the limit object exists (Lean push HLIM)

`limitExists`: **`LimitExists` from Theorems D2 (`Lat.OneLatticeDiskLarge`) and D5 (`LatticeUnique`)**: every sequence of bare hoops that are minimal optima,
with diameters → ∞, has a subsequence with a limit object.

* `HoopSeq.exists_limData`: a subsequence whose scaled excess converges weakly.
* `LimData.exists_limit`: a further subsequence with classes, directions and the density on the circle. The labels live on a countable dense family of
  disks: two disks have one label iff the directions of their lattices stay within `O(1/R)`. Push HDENS's `exists_real_labels` and `classOf` make
  the classes from them.

Corollary D3′ (`OneLatticeChain`) isn't needed here.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Limit

noncomputable section

theorem _root_.E99Hoop.HoopSeq.half_le_radius {A : ℕ → Finset ℝ²} (hA : HoopSeq A) (n : ℕ) : 1 / 2 ≤ radius (A n) := by
  obtain ⟨k, v, h⟩ := isBareHoop_iff.1 (hA.bare n)
  have := h.one_le_diam
  rw [radius]
  linarith

theorem LimData.comp {A : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {μ : Measure ℝ²} (h : LimData A o tri μ) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : LimData (A ∘ φ) (o ∘ φ) (tri ∘ φ) μ where
  sep := fun n => h.sep (φ n)
  del := fun n => h.del (φ n)
  adm := fun n => h.adm (φ n)
  round := fun ε hε => hφ.tendsto_atTop.eventually (h.round ε hε)
  top := h.top.comp hφ.tendsto_atTop
  weak := fun f hf hfc => (h.weak f hf hfc).comp hφ.tendsto_atTop

theorem FitsAt.comp {A : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {σ ε : ℝ} {d : ℕ → ℝ} {y : ℝ²} {s : ℝ} (h : FitsAt A o σ ε d y s) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : FitsAt (A ∘ φ) (o ∘ φ) σ ε (d ∘ φ) y s := hφ.tendsto_atTop.eventually h

/-- **(2.6)**: a subsequence whose scaled excess converges weakly. -/
theorem _root_.E99Hoop.HoopSeq.exists_limData {A : ℕ → Finset ℝ²} (hA : HoopSeq A) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ (o : ℕ → ℝ²) (tri : ℕ → Finset (Finset ℝ²)) (μ : Measure ℝ²), IsFiniteMeasure μ ∧ LimData (A ∘ φ) o tri μ := by
  obtain ⟨o, tri, hdel, hadm, hEx, -, hround⟩ := hA.exists_round_tri
  have hR : ∀ n, 0 < radius (A n) := fun n => by linarith [hA.half_le_radius n]
  obtain ⟨φ, hφ, μ, hμ, hlim⟩ := exists_weak_limit tri (fun n T => (radius (A n))⁻¹ * exF T)
    (fun n T => (radius (A n))⁻¹ • (centroid T - o n)) (K := √3 / 4 * (2 * π + 4))
    (fun n T hT => mul_nonneg (inv_pos.2 (hR n)).le (hadm n T hT).exF_nonneg)
    (fun n => by
      rw [← Finset.mul_sum, inv_mul_le_iff₀ (hR n)]
      refine (hEx n).2.trans ?_
      have h1 := hA.half_le_radius n
      have h2 : (0 : ℝ) ≤ √3 / 4 := by positivity
      have h3 := mul_le_mul_of_nonneg_left (show 2 * π * radius (A n) + 2 ≤ radius (A n) * (2 * π + 4) by linarith) h2
      linarith)
    (by
      filter_upwards [hround 1 one_pos] with n hn T hT
      have h1 : convexHull ℝ (T : Set ℝ²) ⊆ convexHull ℝ (A n : Set ℝ²) := convexHull_mono (Finset.coe_subset.2 ((hdel n).triple T hT).1)
      have h2 := hn.2 (h1 (centroid_mem ((hdel n).triple T hT).2.1))
      rw [Metric.mem_closedBall, dist_eq_norm] at h2
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (hR n).le, inv_mul_le_iff₀ (hR n)]
      linarith [hR n])
  refine ⟨φ, hφ, o ∘ φ, tri ∘ φ, μ, hμ, ?_⟩
  exact {
    sep := fun n => (hA.bare (φ n)).1
    del := fun n => hdel (φ n)
    adm := fun n => hadm (φ n)
    round := fun ε hε => hφ.tendsto_atTop.eventually (hround ε hε)
    top := hA.radius_top.comp hφ.tendsto_atTop
    weak := fun f hf hfc => (hlim f hf hfc).congr fun n => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      simp only [Function.comp_apply, mul_assoc] }

/-- **Proposition 2.1 with the density on the circle.** -/
theorem LimData.exists_limit {A : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {μ : Measure ℝ²} [IsFiniteMeasure μ]
    (h : LimData A o tri μ) (D2 : Lat.OneLatticeDiskLarge) (D5 : LatticeUnique) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (HoopLimit (A ∘ φ)) := by
  classical
  obtain ⟨σa, hσa, hnear⟩ := exists_near D5
  obtain ⟨ϑ₀, hϑ₀, hfit⟩ := h.exists_fitsAt D2 hσa (show (0 : ℝ) < 1 / 1000 by norm_num)
  -- a countable dense family of disks and directions on them
  obtain ⟨Q, hQc, hQ⟩ := TopologicalSpace.exists_countable_dense (ℝ² × ℝ)
  have : Countable Q := hQc.to_subtype
  let d : Q → ℕ → ℝ := fun q => if hq : ∃ d, FitsAt A o σa (1 / 1000) d q.1.1 q.1.2 then hq.choose else 0
  have hd : ∀ q : Q, Dens.Clean (Metric.ball (0 : ℝ²) 1) μ (ϑ₀ / 2) q.1.1 q.1.2 → FitsAt A o σa (1 / 1000) (d q) q.1.1 q.1.2 := by
    intro q hq
    have h1 : ∃ d, FitsAt A o σa (1 / 1000) d q.1.1 q.1.2 :=
      hfit _ _ hq.1 hq.2.1 (hq.2.2.trans_lt (by have := mul_pos hϑ₀ hq.1; linarith))
    simp only [d, dif_pos h1]
    exact h1.choose_spec
  obtain ⟨φ, hφ, hθ, hdich⟩ := exists_extraction (fun n => radius (A n)) d
  have h' := h.comp hφ
  have hR0 : ∀ᶠ n in atTop, 0 ≤ (fun n => radius ((A ∘ φ) n)) n := h'.top.eventually_ge_atTop 0
  -- the labels
  let S : Setoid Q := {
    r := fun q q' => Near (fun n => radius ((A ∘ φ) n)) (d q ∘ φ) (d q' ∘ φ)
    iseqv := ⟨fun q => Near.refl _ _, fun h => h.symm, fun h1 h2 => h1.trans hR0 h2⟩ }
  obtain ⟨q₀, hq₀⟩ := hQ.nonempty
  let labQ : ℝ² → ℝ → Quotient S := fun y s => if hq : (y, s) ∈ Q then Quotient.mk S ⟨(y, s), hq⟩ else Quotient.mk S ⟨q₀, hq₀⟩
  have hlabQ : ∀ q : Q, labQ q.1.1 q.1.2 = Quotient.mk S q := fun q => by
    have h1 : (q.1.1, q.1.2) ∈ Q := q.2
    simp only [labQ, dif_pos h1]
  obtain ⟨lab, hcomp, hlab⟩ := Dens.exists_real_labels (G := Metric.ball (0 : ℝ²) 1) (m := μ) hϑ₀ Q hQ labQ (by
    rintro p hp p' hp' hc hc' h1 h2 ⟨w, hw⟩
    rw [hlabQ ⟨p, hp⟩, hlabQ ⟨p', hp'⟩]
    refine Quotient.sound (s := S) ?_
    have h0 := hc.1
    have h0' := hc'.1
    have h3 : p.2 ^ 2 ≤ (201 / 100 * p'.2) ^ 2 := pow_le_pow_left₀ h0.le h1 2
    exact hnear h' ((hd ⟨p, hp⟩ hc).comp hφ) ((hd ⟨p', hp'⟩ hc').comp hφ) (by positivity)
      (hw.trans Set.inter_subset_left) (hw.trans Set.inter_subset_right) (by nlinarith) (by nlinarith))
  have hϑ : 0 < 49 / 100 * ϑ₀ := by positivity
  have hpart := Dens.classOf_isPartition (m := μ) Metric.isOpen_ball hϑ hcomp
  choose θ hθ using hθ
  obtain ⟨a, ha⟩ := exists_rim_density μ
  refine ⟨φ, hφ, ⟨{
    o := o ∘ φ
    tri := tri ∘ φ
    del := h'.del
    round := h'.round
    μ := μ
    fin := inferInstance
    weak := h'.weak
    ι := Quotient S
    countable := inferInstance
    E := Dens.classOf (Metric.ball (0 : ℝ²) 1) μ (49 / 100 * ϑ₀) lab
    meas := hpart.meas
    disj := hpart.disj
    sub := hpart.sub
    cover := hpart.cover
    dir := fun i => d i.out ∘ φ
    θ := fun i => θ i.out
    dir_lim := fun i => hθ i.out
    far := fun i j hij => (hdich i.out j.out).resolve_left fun hn => hij ?_
    fits := fun i => ?_
    a := a
    a_lim := ha }⟩⟩
  · rw [← Quotient.out_eq i, ← Quotient.out_eq j]
    exact Quotient.sound (s := S) hn
  · filter_upwards [Dens.ae_mass_div_tendsto_zero μ] with x hx hxi σ hσ ε hε
    obtain ⟨δ, hδ, hxi⟩ := hxi
    obtain ⟨ϑ', hϑ', hfit'⟩ := h'.exists_fitsAt D2 (lt_min hσ hσa) (lt_min hε (show (0 : ℝ) < 1 / 1000 by norm_num))
    obtain ⟨ρ, hρ, hsmall⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (hx.eventually_lt_const (show 0 < ϑ' / 2 by linarith))
    have hρ : 0 < ρ := hρ
    have hm := lt_min hδ hρ
    refine ⟨min δ ρ / 2, by linarith, fun y s hs hs0 hxy => ?_⟩
    have hsδ : 5 / 4 * s < δ := by linarith [min_le_left δ ρ]
    have hsρ : 5 / 4 * s < ρ := by linarith [min_le_right δ ρ]
    have hsub : Metric.closedBall y s ⊆ Metric.closedBall x (5 / 4 * s) :=
      Metric.closedBall_subset_closedBall' (by rw [dist_comm]; linarith)
    have hmass : μ.real (Metric.closedBall y s) < ϑ' * s := by
      have h1 : μ.real (Metric.closedBall x (5 / 4 * s)) / (5 / 4 * s) < ϑ' / 2 := hsmall ⟨by linarith, hsρ⟩
      rw [div_lt_iff₀ (by linarith)] at h1
      have h2 := measureReal_mono (μ := μ) hsub
      have h3 := mul_pos hϑ' hs
      linarith
    obtain ⟨d', hd'⟩ := hfit' y s hs (hsub.trans (hxi _ (by linarith) hsδ).1.2.1) hmass
    obtain ⟨hcl, hli⟩ := hxi s hs (by linarith)
    obtain ⟨p, hpQ, hp1, hp2, hp3, hp4, hp5⟩ := hlab x s (hcl.weaken hϑ)
    have hdist : dist p.1 x ≤ s - p.2 := Dens.dist_le_of_closedBall_subset hp4.1.le hp3 hp1
    have hn1 : Near (fun n => radius ((A ∘ φ) n)) d' (d ⟨p, hpQ⟩ ∘ φ) := by
      refine hnear h' (w := x) (t := 3 / 4 * s) (hd'.weaken (min_le_right _ _) (min_le_right _ _)) ((hd ⟨p, hpQ⟩ hp4).comp hφ) (by linarith)
        (Metric.closedBall_subset_closedBall' (by linarith))
        (Metric.closedBall_subset_closedBall' (by rw [dist_comm]; linarith)) (by nlinarith) ?_
      have := pow_le_pow_left₀ hp4.1.le hp3 2
      change 1 / 1000 * p.2 ^ 2 ≤ _
      nlinarith
    have hn2 : Near (fun n => radius ((A ∘ φ) n)) (d ⟨p, hpQ⟩ ∘ φ) (d i.out ∘ φ) := by
      refine Quotient.exact (s := S) ?_
      rw [Quotient.out_eq, ← hlabQ ⟨p, hpQ⟩, ← hp5, hli]
    obtain ⟨C, hC⟩ := hn1.trans hR0 hn2
    refine ⟨C, ?_⟩
    filter_upwards [hd'.weaken (min_le_left _ _) (min_le_left _ _), hC] with n h1 h2
    obtain ⟨oL, h1⟩ := h1
    exact ⟨d' n, oL, h1, h2⟩

/-- **`LimitExists`** from Theorems D2 and D5. -/
theorem _root_.E99Hoop.limitExists (D2 : Lat.OneLatticeDiskLarge) (D5 : LatticeUnique) : LimitExists := by
  intro A hA
  obtain ⟨φ, hφ, o, tri, μ, hμ, h⟩ := hA.exists_limData
  obtain ⟨ψ, hψ, hL⟩ := h.exists_limit D2 D5
  exact ⟨φ ∘ ψ, hφ.comp hψ, hL⟩

end

end E99Hoop.Limit
