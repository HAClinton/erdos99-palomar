module

public import E99Hoop.Price.ToLimit
public import E99Hoop.Price.Collar
public import E99Hoop.Interfaces.PairStructure

@[expose] public section

/-!
# Proposition 3.10 at the hoops (Lean push HPRICE)

`pairPrice_of : Collar → WindowPrice b → PairPrice b`: where two classes meet along a line, the limit measure is at least `b` per unit of length. At the scale `ρ` the
two collars at the distances `hρ` to `5hρ` from the line carry one lattice each (`Collar`), whose directions stay near those of the two classes, so `R · ω → ∞`; the finite price
gives `μ(B̄(x, (1/2 + 5h)ρ)) ≥ (b - 3|C|h) ρ`.

Rows proposed (the registry holds the reviewed verdict): none of its own; see `Price/Main.lean`.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Price

noncomputable section

/-- Directions near those of two different classes are far apart at the scale `1/R`. -/
theorem far_of_near {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {d₁ d₂ e₁ e₂ : ℕ → ℝ} (h1 : Limit.Near R d₁ e₁) (h2 : Limit.Near R d₂ e₂)
    (hf : Tendsto (fun n => R n * tiltDist (e₁ n) (e₂ n)) atTop atTop) : Tendsto (fun n => R n * tiltDist (d₁ n) (d₂ n)) atTop atTop := by
  obtain ⟨C₁, h1⟩ := h1
  obtain ⟨C₂, h2⟩ := h2
  refine tendsto_atTop.2 fun K => ?_
  filter_upwards [h1, h2, hf.eventually_ge_atTop (K + C₁ + C₂), hR.eventually_ge_atTop 0] with n a1 a2 a3 a4
  have t1 := tiltDist_triangle (e₁ n) (d₁ n) (e₂ n)
  have t2 := tiltDist_triangle (d₁ n) (d₂ n) (e₂ n)
  rw [tiltDist_comm (e₁ n) (d₁ n)] at t1
  have t3 := mul_le_mul_of_nonneg_left (t1.trans (add_le_add_right t2 _)) a4
  rw [mul_add, mul_add] at t3
  linarith

/-- The mass and the class in one collar of a flat point. `s = 1` or `-1` is the side. -/
theorem collar_small {m : Measure ℝ²} [IsFiniteMeasure m] {E : Set ℝ²} {x c : ℝ²} {φ h : ℝ} (hc : c ≠ 0) (hν : ‖c‖⁻¹ • c = e (φ + π / 2)) (hh : 0 < h)
    (hh8 : h ≤ 1 / 8) (hflat : Dens.FlatAt m x c) {s : ℝ} (hs : s = 1 ∨ s = -1) (hE : Dens.FillsHalf E x (s • c)) {ϑ : ℝ} (hϑ : 0 < ϑ) {a c' : ℝ}
    (hac : a = h ∧ c' = 5 * h ∧ s = 1 ∨ a = -(5 * h) ∧ c' = -h ∧ s = -1) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), slab x φ ((3 / 5 + h / 2) * ρ) ((a - h / 2) * ρ) ((c' + h / 2) * ρ) ⊆ Metric.closedBall x (2 * ρ) ∧
      m.real (slab x φ ((3 / 5 + h / 2) * ρ) ((a - h / 2) * ρ) ((c' + h / 2) * ρ)) < ϑ * ρ ∧
      volume.real (slab x φ (3 / 5 * ρ) (a * ρ) (c' * ρ) \ E) ≤ 3 / 5 * (c' - a) * ρ ^ 2 := by
  have hc0 := norm_pos_iff.2 hc
  have h2 := tendsto_mul_nhdsGT (k := 2) two_pos
  have e1 := ((hflat.off (h / 4) (by positivity)).comp h2).eventually_lt_const (show 0 < ϑ / 2 by positivity)
  have e2 := (hE.comp h2).eventually_lt_const (show 0 < 3 / 5 * (4 * h) / 4 by positivity)
  have hinner : ∀ z, (inner ℝ (z - x) (s • c) : ℝ) = ‖c‖ * (s * lvl x φ z) := by
    intro z
    have h3 : s • c = (‖c‖ * s) • e (φ + π / 2) := by
      rw [← hν, smul_smul]
      congr 1
      field_simp
    rw [h3, inner_smul_right, lvl]
    ring
  filter_upwards [e1, e2, self_mem_nhdsWithin] with ρ h3 h4 hρ
  have hρ : 0 < ρ := hρ
  have hhρ : 0 < h * ρ := mul_pos hh hρ
  have hhρ8 : h * ρ ≤ 1 / 8 * ρ := mul_le_mul_of_nonneg_right hh8 hρ.le
  have hda : c' - a = 4 * h := by rcases hac with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> ring
  have hba : -(11 / 2 * (h * ρ)) ≤ (a - h / 2) * ρ ∧ (c' + h / 2) * ρ ≤ 11 / 2 * (h * ρ) := by
    rcases hac with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> constructor <;> linarith
  have hba' : -(5 * (h * ρ)) ≤ a * ρ ∧ c' * ρ ≤ 5 * (h * ρ) := by
    rcases hac with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> constructor <;> linarith
  have hsub : slab x φ ((3 / 5 + h / 2) * ρ) ((a - h / 2) * ρ) ((c' + h / 2) * ρ) ⊆ Metric.closedBall x (2 * ρ) := fun z hz =>
    mem_ball_of_slab hz hba.1 hba.2 (by linarith)
  refine ⟨hsub, ?_, ?_⟩
  · rw [Function.comp_apply, div_lt_iff₀ (by positivity)] at h3
    suffices h5 : slab x φ ((3 / 5 + h / 2) * ρ) ((a - h / 2) * ρ) ((c' + h / 2) * ρ) ⊆
        {z ∈ Metric.closedBall x (2 * ρ) | h / 4 * (2 * ρ) ≤ |(inner ℝ (z - x) (‖c‖⁻¹ • c) : ℝ)|} from
      lt_of_le_of_lt (measureReal_mono h5) (h3.trans_le (le_of_eq (by ring)))
    intro z hz
    refine ⟨hsub hz, ?_⟩
    rw [hν]
    change _ ≤ |lvl x φ z|
    rw [mem_slab] at hz
    rcases hac with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · exact le_abs.2 (Or.inl (by linarith [hz.2.1]))
    · exact le_abs.2 (Or.inr (by linarith [hz.2.2]))
  · rw [Function.comp_apply, div_lt_iff₀ (by positivity)] at h4
    rw [hda]
    suffices h5 : slab x φ (3 / 5 * ρ) (a * ρ) (c' * ρ) ⊆ {z | z ∈ Metric.ball x (2 * ρ) ∧ 0 < (inner ℝ (z - x) (s • c) : ℝ)} from
      (measureReal_mono (Set.sdiff_subset_sdiff_left h5)
        ((measure_mono (Set.sdiff_subset.trans (show {z | z ∈ Metric.ball x (2 * ρ) ∧ 0 < (inner ℝ (z - x) (s • c) : ℝ)} ⊆ Metric.ball x (2 * ρ) from fun z hz => hz.1))).trans_lt (measure_ball_lt_top (x := x) (r := 2 * ρ))).ne).trans
          (h4.le.trans (le_of_eq (by ring)))
    intro z hz
    refine ⟨?_, ?_⟩
    · exact Metric.closedBall_subset_ball (show 3 / 2 * ρ < 2 * ρ by linarith) (mem_ball_of_slab hz hba'.1 hba'.2 (by linarith))
    · rw [hinner]
      rw [mem_slab] at hz
      refine mul_pos hc0 ?_
      rcases hac with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · linarith [hz.2.1]
      · linarith [hz.2.2]

/-- **Proposition 3.10 at one scale.** -/
theorem pair_scale (hcol : Collar) {b σ₀ C : ℝ} (hσ₀ : 0 < σ₀)
    (hW : ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)), Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 →
      ∀ (z₀ : ℝ²) (φ ℓ h σ m θ θ' : ℝ) (o o' : ℝ²), 1 ≤ ℓ → 0 < h → h ≤ 1 / 8 → 100 ≤ h * ℓ → 0 ≤ σ → σ ≤ σ₀ → 0 ≤ m → 0 < tiltDist θ θ' →
        CleanOn 𝒯 (slab z₀ φ (ℓ / 2 + 10) (-(5 * h * ℓ) - 10) (5 * h * ℓ + 10)) →
        Fits (unitLattice θ o) Y (slab z₀ φ (ℓ / 2 + 10) (h * ℓ) (5 * h * ℓ)) σ m →
        Fits (unitLattice θ' o') Y (slab z₀ φ (ℓ / 2 + 10) (-(5 * h * ℓ)) (-(h * ℓ))) σ m →
        b * ℓ - C * (1 / tiltDist θ θ' + σ * ℓ + m / (h * ℓ) + h * ℓ + 1) ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(5 * h * ℓ)) (5 * h * ℓ)))
    {A : ℕ → Finset ℝ²} (hA : HoopSeq A) (L : HoopLimit A) {x c : ℝ²} (hx : x ∈ Metric.ball (0 : ℝ²) 1) {i j : L.ι} (hij : i ≠ j) (hc : c ≠ 0)
    (hflat : Dens.FlatAt (L.μ.restrict (Metric.ball 0 1)) x c) (hi : Dens.FillsHalf (L.E i) x (-c)) (hj : Dens.FillsHalf (L.E j) x c) {φ : ℝ}
    (hν : ‖c‖⁻¹ • c = e (φ + π / 2)) {h : ℝ} (hh : 0 < h) (hh8 : h ≤ 1 / 8) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (b - 3 * |C| * h) * ρ ≤ L.μ.real (Metric.closedBall x ((1 / 2 + 5 * h) * ρ)) := by
  have hR := hA.radius_top
  have hD := hA.limData L
  set σ := min σ₀ h with hσ
  have hσ0 : 0 < σ := lt_min hσ₀ hh
  obtain ⟨ϑ₁, hϑ₁, hc1⟩ := hcol (3 / 5) h (5 * h) (h / 2) (by norm_num) (by linarith) (by positivity) σ hσ0 (h ^ 2) (by positivity)
  obtain ⟨ϑ₂, hϑ₂, hc2⟩ := hcol (3 / 5) (-(5 * h)) (-h) (h / 2) (by norm_num) (by linarith) (by positivity) σ hσ0 (h ^ 2) (by positivity)
  have s1 := collar_small hc hν hh hh8 hflat (s := 1) (Or.inl rfl) (by rw [one_smul]; exact hj) hϑ₁ (Or.inl ⟨rfl, rfl, rfl⟩)
  have s2 := collar_small hc hν hh hh8 hflat (s := -1) (Or.inr rfl) (by rw [neg_one_smul]; exact hi) hϑ₂ (Or.inr ⟨rfl, rfl, rfl⟩)
  have s3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < (1 - ‖x‖) / 2 := by
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact nhdsWithin_le_nhds (eventually_lt_nhds (by linarith))
  filter_upwards [s1, s2, s3, self_mem_nhdsWithin] with ρ s1 s2 s3 hρ
  have hρ : 0 < ρ := hρ
  have hball : Metric.closedBall x (2 * ρ) ⊆ Metric.ball 0 1 := by
    intro z hz
    rw [Metric.mem_closedBall] at hz
    have := dist_triangle z x 0
    rw [dist_zero_right x] at this
    rw [Metric.mem_ball]
    linarith
  have hres : ∀ {S : Set ℝ²}, S ⊆ Metric.closedBall x (2 * ρ) → (L.μ.restrict (Metric.ball 0 1)).real S = L.μ.real S := fun hS => by
    rw [measureReal_def, measureReal_def, Measure.restrict_eq_self _ (hS.trans hball)]
  obtain ⟨d₁, n1, f1⟩ := hc1 A hA L j x φ ρ hρ (s1.1.trans hball) (by rw [← hres s1.1]; exact s1.2.1) s1.2.2
  obtain ⟨d₂, n2, f2⟩ := hc2 A hA L i x φ ρ hρ (s2.1.trans hball) (by rw [← hres s2.1]; exact s2.2.1) s2.2.2
  have hfar := far_of_near hR n1 n2 (L.far j i hij.symm)
  refine mass_ge hR hh hρ hσ0.le (min_le_right _ _) fun η hη => ?_
  have hex := exIn_lt hD (x := x) (φ := φ) (s := (1 / 2 + 5 * h) * ρ) (by positivity) (l := fun n => radius (A n) * ρ / 2)
    (a := fun n => -(5 * h * (radius (A n) * ρ))) (c := fun n => 5 * h * (radius (A n) * ρ)) hη
    (Eventually.of_forall fun n => scaled_subset le_rfl le_rfl (le_of_eq (by ring)))
  filter_upwards [f1, f2, hfar.eventually_ge_atTop (1 / η), hfar.eventually_gt_atTop 0, hex, hD.cleanOn (by positivity) hball,
    hR.eventually_gt_atTop 0, hR.eventually_ge_atTop (100 / (h * ρ))] with n f1 f2 g1 g2 g3 g4 g5 g6
  obtain ⟨o₁, f1⟩ := f1
  obtain ⟨o₂, f2⟩ := f2
  have hω : 0 < tiltDist (d₁ n) (d₂ n) := pos_of_mul_pos_right g2 g5.le
  rw [div_le_iff₀ (by positivity)] at g6
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = radius (A n) * ρ := ⟨_, rfl⟩
  have hℓ0 : 0 < ℓ := by rw [hℓ]; positivity
  have hhℓ : 100 ≤ h * ℓ := by rw [hℓ]; linarith
  have hh8ℓ : h * ℓ ≤ 1 / 8 * ℓ := mul_le_mul_of_nonneg_right hh8 hℓ0.le
  have r1 : radius (A n) * (3 / 5 * ρ) = 3 / 5 * ℓ := by rw [hℓ]; ring
  have r2 : radius (A n) * (h * ρ) = h * ℓ := by rw [hℓ]; ring
  have r3 : radius (A n) * (5 * h * ρ) = 5 * h * ℓ := by rw [hℓ]; ring
  have r4 : radius (A n) * (-(5 * h) * ρ) = -(5 * h * ℓ) := by rw [hℓ]; ring
  have r5 : radius (A n) * (-h * ρ) = -(h * ℓ) := by rw [hℓ]; ring
  have r6 : radius (A n) * (2 * ρ) = 2 * ℓ := by rw [hℓ]; ring
  rw [r1, r2, r3, ← hℓ] at f1
  rw [r1, r4, r5, ← hℓ] at f2
  rw [← hℓ] at g3 ⊢
  refine ⟨1 / tiltDist (d₁ n) (d₂ n), by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ hη] at g1
    rw [div_le_iff₀ hω]
    linarith
  · refine (hW (A n) (L.tri n) (hD.sep n) (hD.del n) (L.o n + radius (A n) • x) φ ℓ h σ (h ^ 2 * ℓ ^ 2) (d₁ n) (d₂ n) o₁ o₂ (by linarith) hh hh8 hhℓ
      hσ0.le (min_le_left _ _) (by positivity) hω (g4.hp_mono (scaled_subset (k := 5 * h * ℓ + 10) (by linarith) le_rfl (by rw [r6]; linarith)))
      (f1.mono (slab_mono (by linarith) le_rfl le_rfl) le_rfl le_rfl) (f2.mono (slab_mono (by linarith) le_rfl le_rfl) le_rfl le_rfl)).trans g3

/-- **Proposition 3.10 at the scale of the hoop.** -/
theorem _root_.E99Hoop.pairPrice_of (hcol : Collar) {b : ℝ} (hb : 0 < b) (hwin : WindowPrice b) : PairPrice b := by
  obtain ⟨σ₀, hσ₀, C, hW⟩ := hwin
  intro A hA L
  unfold Priced
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx i j c hij hc hflat hi hj
  obtain ⟨γ, -, hγ⟩ := exists_e_eq (v := ‖c‖⁻¹ • c) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hc)])
  have hν : ‖c‖⁻¹ • c = e (γ - π / 2 + π / 2) := by rw [hγ, sub_add_cancel]
  have hdens : Tendsto (fun r : ℝ => L.μ.real (Metric.closedBall x r) / (2 * r)) (𝓝[>] 0) (𝓝 (1 / ‖c‖)) := by
    refine hflat.dens.congr' ?_
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 - ‖x‖ := by
      rw [Metric.mem_ball, dist_zero_right] at hx
      exact nhdsWithin_le_nhds (eventually_lt_nhds (by linarith))
    filter_upwards [h1] with r hr
    rw [measureReal_def, measureReal_def, Measure.restrict_eq_self _ fun z hz => ?_]
    rw [Metric.mem_closedBall] at hz
    have := dist_triangle z x 0
    rw [dist_zero_right x] at this
    rw [Metric.mem_ball]
    linarith
  have h1 := density_ge (by norm_num) hdens fun h hh hh8 => pair_scale hcol hσ₀ hW hA L hx hij hc hflat hi hj hν hh hh8
  have hc0 := norm_pos_iff.2 hc
  rw [le_div_iff₀ hc0] at h1
  rw [le_div_iff₀ hb]
  linarith

end

end E99Hoop.Price
