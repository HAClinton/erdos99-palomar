module

public import E99Hoop.Box.SideFits
public import E99Hoop.Price.Main

@[expose] public section

/-!
# Boxes: the price b where two classes meet (helper B of Lean push HBOX)

**`pairFloor : 0 < b → ExistsWave b → PairFloor b`**, Proposition 3.10 for `Lim` at a flat point: the density of the limit measure along the line is at least `b`. After push HPRICE's
`Price/Pair.lean` (`pair_scale`, `pairPrice_of`), with `SideFits` above and `sideFits_below` below in place of the two collars; `far_of_near`, `mass_ge`, `density_ge` and
the finite price `windowPrice` are theirs.

Rows proposed (the registry holds the reviewed verdict): none of its own; it serves `GAINR:BOX`.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Box

noncomputable section

open Price

namespace Co

/-- A slab round `o + R x` lies in the scaled disk. -/
theorem slab_subset_disk {R : ℝ} {o x : ℝ²} {φ l a c k s : ℝ} (ha : -k ≤ a) (hc : c ≤ k) (hs : l + k ≤ R * s) : slab (o + R • x) φ l a c ⊆ disk R o x s :=
  fun _ hz => mem_ball_of_slab hz ha hc hs

/-- Directions within `η/(Rρ)` are `Near`. -/
theorem near_of_scaled {R : ℕ → ℝ} {d d' : ℕ → ℝ} {ρ η : ℝ} (hρ : 0 < ρ) (h : ∀ᶠ n in atTop, R n * ρ * tiltDist (d n) (d' n) ≤ η) : Limit.Near R d d' := by
  refine ⟨η / ρ, h.mono fun n hn => ?_⟩
  rw [le_div_iff₀ hρ]
  linarith

/-- **Proposition 3.10 at one scale**, for `Lim`. -/
theorem pair_scale (hside : SideFits) {b σ₀ C : ℝ} (hσ₀ : 0 < σ₀)
    (hW : ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)), Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 →
      ∀ (z₀ : ℝ²) (φ ℓ h σ m θ θ' : ℝ) (o o' : ℝ²), 1 ≤ ℓ → 0 < h → h ≤ 1 / 8 → 100 ≤ h * ℓ → 0 ≤ σ → σ ≤ σ₀ → 0 ≤ m → 0 < tiltDist θ θ' →
        CleanOn 𝒯 (slab z₀ φ (ℓ / 2 + 10) (-(5 * h * ℓ) - 10) (5 * h * ℓ + 10)) →
        Fits (unitLattice θ o) Y (slab z₀ φ (ℓ / 2 + 10) (h * ℓ) (5 * h * ℓ)) σ m →
        Fits (unitLattice θ' o') Y (slab z₀ φ (ℓ / 2 + 10) (-(5 * h * ℓ)) (-(h * ℓ))) σ m →
        b * ℓ - C * (1 / tiltDist θ θ' + σ * ℓ + m / (h * ℓ) + h * ℓ + 1) ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(5 * h * ℓ)) (5 * h * ℓ)))
    {G : Set ℝ²} {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {μ : Measure ℝ²} [IsFiniteMeasure μ]
    (hD : Lim G R Y o tri μ) (K : Classes G R Y o μ) {x c : ℝ²} (hx : x ∈ G) {i j : K.ι} (hij : i ≠ j) (hc : c ≠ 0)
    (hflat : Dens.FlatAt μ x c) (hi : Dens.FillsHalf (K.E i) x (-c)) (hj : Dens.FillsHalf (K.E j) x c) {φ : ℝ}
    (hν : ‖c‖⁻¹ • c = e (φ + π / 2)) {h : ℝ} (hh : 0 < h) (hh8 : h ≤ 1 / 8) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (b - 3 * |C| * h) * ρ ≤ μ.real (Metric.closedBall x ((1 / 2 + 5 * h) * ρ)) := by
  have hR := hD.top
  set σ := min σ₀ h with hσ
  have hσ0 : 0 < σ := lt_min hσ₀ hh
  have s1 := hside hD K j x c φ hx hc hν hflat hj (3 / 5) h (5 * h) σ (h ^ 2) 1 (by norm_num) hh (by linarith) hσ0 (by positivity) one_pos
  have s2 := sideFits_below hside hD K i hx hc hν hflat hi (l := 3 / 5) (a := h) (c' := 5 * h) (σ := σ) (ε := h ^ 2) (η := 1) (by norm_num) hh (by linarith) hσ0
    (by positivity) one_pos
  obtain ⟨s, hs, hsG⟩ := Metric.isOpen_iff.1 hD.isOpen x hx
  have s3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < s / 2 := nhdsWithin_le_nhds (eventually_lt_nhds (by positivity))
  filter_upwards [s1, s2, s3, self_mem_nhdsWithin] with ρ s1 s2 s3 hρ
  have hρ : 0 < ρ := hρ
  have hball : Metric.closedBall x (2 * ρ) ⊆ G := (Metric.closedBall_subset_ball (by linarith)).trans hsG
  obtain ⟨d₁, n1, f1⟩ := s1
  obtain ⟨d₂, n2, f2⟩ := s2
  have hfar := far_of_near hR (near_of_scaled hρ n1) (near_of_scaled hρ n2) (K.far j i hij.symm)
  refine mass_ge hR hh hρ hσ0.le (min_le_right _ _) fun η hη => ?_
  have hsub : Metric.closedBall x ((1 / 2 + 5 * h) * ρ) ⊆ G :=
    (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (by linarith) hρ.le)).trans hball
  have hex := hD.exIn_lt (y := x) (s := (1 / 2 + 5 * h) * ρ) (by positivity) hη hsub
    (U := fun n => slab (o n + R n • x) φ (R n * ρ / 2) (-(5 * h * (R n * ρ))) (5 * h * (R n * ρ)))
    (Eventually.of_forall fun n => slab_subset_disk le_rfl le_rfl (le_of_eq (by ring)))
  filter_upwards [f1, f2, hfar.eventually_ge_atTop (1 / η), hfar.eventually_gt_atTop 0, hex, hD.clean x (2 * ρ) (by positivity) hball,
    hR.eventually_gt_atTop 0, hR.eventually_ge_atTop (100 / (h * ρ))] with n f1 f2 g1 g2 g3 g4 g5 g6
  obtain ⟨o₁, f1⟩ := f1
  obtain ⟨o₂, f2⟩ := f2
  have hω : 0 < tiltDist (d₁ n) (d₂ n) := pos_of_mul_pos_right g2 g5.le
  rw [div_le_iff₀ (by positivity)] at g6
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = R n * ρ := ⟨_, rfl⟩
  have hℓ0 : 0 < ℓ := by rw [hℓ]; positivity
  have hhℓ : 100 ≤ h * ℓ := by rw [hℓ]; linarith
  have hh8ℓ : h * ℓ ≤ 1 / 8 * ℓ := mul_le_mul_of_nonneg_right hh8 hℓ0.le
  have r1 : R n * (3 / 5 * ρ) = 3 / 5 * ℓ := by rw [hℓ]; ring
  have r2 : R n * (h * ρ) = h * ℓ := by rw [hℓ]; ring
  have r3 : R n * (5 * h * ρ) = 5 * h * ℓ := by rw [hℓ]; ring
  have r4 : R n * (-(5 * h) * ρ) = -(5 * h * ℓ) := by rw [hℓ]; ring
  have r5 : R n * (-h * ρ) = -(h * ℓ) := by rw [hℓ]; ring
  have r6 : R n * (2 * ρ) = 2 * ℓ := by rw [hℓ]; ring
  rw [r1, r2, r3, ← hℓ] at f1
  rw [r1, r4, r5, ← hℓ] at f2
  rw [← hℓ] at g3 ⊢
  refine ⟨1 / tiltDist (d₁ n) (d₂ n), by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ hη] at g1
    rw [div_le_iff₀ hω]
    linarith
  · refine (hW (Y n) (tri n) (hD.sep n) (hD.del n) (o n + R n • x) φ ℓ h σ (h ^ 2 * ℓ ^ 2) (d₁ n) (d₂ n) o₁ o₂ (by linarith) hh hh8 hhℓ
      hσ0.le (min_le_left _ _) (by positivity) hω (cleanOn_mono g4 (slab_subset_disk (k := 5 * h * ℓ + 10) (by linarith) le_rfl (by rw [r6]; linarith)))
      (f1.mono (slab_mono (by linarith) le_rfl le_rfl) le_rfl le_rfl) (f2.mono (slab_mono (by linarith) le_rfl le_rfl) le_rfl le_rfl)).trans g3.le

end Co

/-- `PairFloor` from `SideFits` and the finite price. -/
theorem pairFloor_of (hside : SideFits) {b : ℝ} (hwin : WindowPrice b) : PairFloor b := by
  obtain ⟨σ₀, hσ₀, C, hW⟩ := hwin
  intro G R Y o tri μ _ hD K i j x c hx hij hc hflat hi hj
  have hc0 := norm_pos_iff.2 hc
  obtain ⟨γ, -, hγ⟩ := exists_e_eq (v := ‖c‖⁻¹ • c) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc0.ne'])
  have hν : ‖c‖⁻¹ • c = e (γ - π / 2 + π / 2) := by rw [hγ, sub_add_cancel]
  have h1 := density_ge (by norm_num) hflat.dens fun h hh hh8 => Co.pair_scale hside hσ₀ hW hD K hx hij hc hflat hi hj hν hh hh8
  rwa [le_div_iff₀ hc0] at h1

/-- **Proposition 3.10** at a flat point of a general limit: where two classes meet along a line the density of `μ` is at least `b`. -/
theorem pairFloor {b : ℝ} (_hb : 0 < b) (hw : ExistsWave b) : PairFloor b := pairFloor_of sideFits (windowPrice hw)

end

end E99Hoop.Box
