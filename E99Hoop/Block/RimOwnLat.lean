module

public import E99Hoop.Block.GeoFlat
public import E99Hoop.Box.SideFits
public import E99Hoop.Rim.FlatRun

@[expose] public section

/-!
# The rim over the class of the strips: the lattice under the rim, and one frame against another (Lean push HBLK, helper F)

`Rw.lattice_below`: if at all small sizes `ρ` the slab under a point is light and half filled by the class `j`, then at every small size a lattice fits it whose direction is within
`η/(Rρ)` of that of `j` (Lemma 2.3 (ii) at the rim; the proof is `sideFits_of` of `Box/SideFits.lean`, with `Co.step` and `Co.halving` of push HBOX, on the slab turned by 180°).
`Rw.frame_near`, `Rw.slab_sub`, `Rw.slab_disk`: the rectangle of `FlatSlab` in the frame of `flatRim` lies in that slab, and in the scaled disk. `Rw.tilt_frame`: the angles.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Block

noncomputable section

namespace Rw

open Box Price

/-- **The lattice under a point at every small size**, with the direction of the class `j` up to `η/(Rρ)`. -/
theorem lattice_below (hcol : CollarFits) (D5 : LatticeUnique) {G : Set ℝ²} {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {tri : ℕ → Finset (Finset ℝ²)}
    {μ : Measure ℝ²} [IsFiniteMeasure μ] (h : Lim G R Y o tri μ) (K : Classes G R Y o μ) (j : K.ι) {x : ℝ²} {φ l a c σ ε η : ℝ} (hl : 0 < l) (ha : 0 < a)
    (hac : 2 * a < c) (hσ : 0 < σ) (hε : 0 < ε) (hη : 0 < η)
    (hsmall : ∀ ϑ : ℝ, 0 < ϑ → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), slab x φ ((l + a / 2) * ρ) ((-c - a / 2) * ρ) ((-a + a / 2) * ρ) ⊆ G ∧
      μ.real (slab x φ ((l + a / 2) * ρ) ((-c - a / 2) * ρ) ((-a + a / 2) * ρ)) < ϑ * ρ ∧
      volume.real (slab x φ (l * ρ) (-c * ρ) (-a * ρ) \ K.E j) ≤ l * (-a - -c) * ρ ^ 2) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ d : ℕ → ℝ, (∀ᶠ n in atTop, R n * ρ * tiltDist (d n) (K.dir j n) ≤ η) ∧ FitsSlab R Y o σ ε d x φ l (-c) (-a) ρ := by
  obtain ⟨σa, hσa, C, hC, ε₁, hε₁, hstep⟩ := Co.step D5 hl ha hac
  obtain ⟨σ₁, hσ₁, hs1, hs2, hs3⟩ : ∃ σ₁ > 0, σ₁ ≤ σ ∧ σ₁ ≤ σa ∧ C * σ₁ ≤ η / 2 := by
    refine ⟨min (min σ σa) (η / (2 * (C + 1))), lt_min (lt_min hσ hσa) (by positivity), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    have h1 : min (min σ σa) (η / (2 * (C + 1))) ≤ η / (2 * (C + 1)) := min_le_right _ _
    calc C * min (min σ σa) (η / (2 * (C + 1))) ≤ (C + 1) * (η / (2 * (C + 1))) := by gcongr; linarith
      _ = η / 2 := by field_simp
  have hε₂ : 0 < min ε ε₁ := lt_min hε hε₁
  obtain ⟨ϑ, hϑ, hfit⟩ := hcol l (-c) (-a) (a / 2) hl (by linarith) (by positivity) σ₁ hσ₁ (min ε ε₁) hε₂
  obtain ⟨ρ₀, hρ₀, hsm⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hsmall ϑ hϑ)
  have hρ₀ : 0 < ρ₀ := hρ₀
  let Q : ℝ → (ℕ → ℝ) → Prop := fun ρ d => FitsSlab R Y o σ₁ (min ε ε₁) d x φ l (-c) (-a) ρ
  have flip : ∀ {ρ : ℝ} {d : ℕ → ℝ}, 0 ≤ ρ → Q ρ d → FitsSlab R Y o σ₁ ε₁ d x (φ + π) l a c ρ := by
    intro ρ d hρ hq
    refine fitsSlab_flip.1 ?_
    rw [show φ + π + π = φ + 2 * π by ring]
    have h2 : ∀ n, slab (o n + R n • x) (φ + 2 * π) (R n * (l * ρ)) (R n * (-c * ρ)) (R n * (-a * ρ)) =
        slab (o n + R n • x) φ (R n * (l * ρ)) (R n * (-c * ρ)) (R n * (-a * ρ)) := fun n => by
      ext z
      rw [mem_slab, mem_slab, pos, pos, lvl, lvl, show φ + 2 * π + π / 2 = φ + π / 2 + 2 * π by ring, e_add_two_pi, e_add_two_pi]
    have h3 := FitsSlab.weaken h.top hq hρ le_rfl (min_le_right _ _) le_rfl
    unfold FitsSlab at h3 ⊢
    simpa only [h2] using h3
  have hQ : ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∃ d, Q ρ d ∧ Limit.Near R d (K.dir j) := by
    intro ρ hρ h1
    obtain ⟨g1, g2, g3⟩ := hsm ⟨hρ, h1⟩
    obtain ⟨d, hd, hn⟩ := hfit h K x φ ρ hρ g1 g2
    exact ⟨d, hd, hn j g3⟩
  obtain ⟨d₀, h0, K₀, hK₀⟩ := hQ ρ₀ hρ₀ le_rfl
  have hhalf := fun {ρ : ℝ} => Co.halving (ρ := ρ) h.top (Q := Q) (D := K.dir j) (ρ₀ := ρ₀) (B := C * σ₁) (K₀ := K₀) (by positivity)
    (fun ρ hρ h1 => (hQ ρ hρ h1).imp fun d hd => hd.1)
    (fun ρ₁ ρ₂ d₁ d₂ g1 _ g3 g4 q1 q2 => hstep h.top h.sep hσ₁.le hs2 g1 g3 g4 (flip g1.le q1) (flip (by linarith) q2)) h0 hK₀
  have e1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < η / (2 * (|K₀| + 1)) := nhdsWithin_le_nhds (eventually_lt_nhds (by positivity))
  filter_upwards [Ioc_mem_nhdsGT hρ₀, e1] with ρ hρ h2
  obtain ⟨d, hd, hd'⟩ := hhalf hρ.1 hρ.2
  have hρ0 : 0 < ρ := hρ.1
  refine ⟨d, hd'.mono fun n hn => ?_, FitsSlab.weaken h.top hd hρ0.le hs1 (min_le_left _ _) le_rfl⟩
  have h3 := mul_le_mul_of_nonneg_left hn hρ0.le
  have h4 : ρ * (K₀ + C * σ₁ / ρ) = ρ * K₀ + C * σ₁ := by field_simp
  rw [lt_div_iff₀ (by positivity)] at h2
  have h5 : ρ * K₀ ≤ ρ * |K₀| := mul_le_mul_of_nonneg_left (le_abs_self _) hρ0.le
  rw [h4] at h3
  calc R n * ρ * tiltDist (d n) (K.dir j n) = ρ * (R n * tiltDist (d n) (K.dir j n)) := by ring
    _ ≤ η := by linarith

/- ### Two frames -/

theorem norm_e_quarter (a b : ℝ) : ‖e (a + π / 2) - e (b + π / 2)‖ = ‖e a - e b‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real, inner_e_e, inner_e_e, norm_e, norm_e, norm_e, norm_e, add_sub_add_right_eq_sub]

theorem inner_near' {u v p q : ℝ²} {A B C : ℝ} (h1 : ‖v - u‖ ≤ A) (h2 : ‖p - q‖ ≤ B) (h3 : ‖u‖ ≤ C) (hq : ‖q‖ = 1) :
    |(inner ℝ u p : ℝ) - inner ℝ v q| ≤ A + B * C := by
  have h4 : (inner ℝ u p : ℝ) - inner ℝ v q = inner ℝ u (p - q) - inner ℝ (v - u) q := by
    rw [inner_sub_right, inner_sub_left]
    ring
  have h5 := abs_real_inner_le_norm u (p - q)
  have h6 := abs_real_inner_le_norm (v - u) q
  rw [hq, mul_one] at h6
  have h7 : ‖u‖ * ‖p - q‖ ≤ C * B := mul_le_mul h3 h2 (norm_nonneg _) ((norm_nonneg _).trans h3)
  rw [h4]
  refine (abs_sub _ _).trans ?_
  linarith

/-- **Positions and levels in two frames** near each other. -/
theorem frame_near {z₀ z₁ z : ℝ²} {φ φ' A B C : ℝ} (h1 : dist z₀ z₁ ≤ A) (h2 : dist (e φ') (e φ) ≤ B) (h3 : dist z z₀ ≤ C) :
    |pos z₀ φ' z - pos z₁ φ z| ≤ A + B * C ∧ |lvl z₀ φ' z - lvl z₁ φ z| ≤ A + B * C := by
  rw [dist_eq_norm] at h1 h2 h3
  have h4 : ‖(z - z₁) - (z - z₀)‖ ≤ A := by rwa [sub_sub_sub_cancel_left]
  exact ⟨inner_near' h4 h2 h3 (norm_e _), inner_near' h4 (by rwa [norm_e_quarter]) h3 (norm_e _)⟩

/-- The rectangle in the frame `(z₀, φ')` lies in the slab in the frame `(z₁, φ)`. -/
theorem slab_sub {z₀ z₁ : ℝ²} {φ φ' ℓ η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100) (hℓ : 1000 ≤ ℓ) (hδ : δ ≤ η / 100) (h1 : dist z₀ z₁ ≤ δ * ℓ)
    (h2 : dist (e φ') (e φ) ≤ δ) :
    slab z₀ φ' (ℓ / 2 + 10) (-(3 * η * ℓ)) (-(η * ℓ)) ⊆ slab z₁ φ (3 / 5 * ℓ) (-(4 * η) * ℓ) (-(η / 2) * ℓ) := by
  intro z hz
  have hℓ0 : 0 < ℓ := by linarith
  have hηℓ : 0 < η * ℓ := by positivity
  have hηℓ1 : η * ℓ ≤ ℓ / 100 := by
    have := mul_le_mul_of_nonneg_right hη1 hℓ0.le
    linarith
  have hδℓ : δ * ℓ ≤ η * ℓ / 100 := by
    have := mul_le_mul_of_nonneg_right hδ hℓ0.le
    linarith
  have h3 : dist z z₀ ≤ ℓ := mem_ball_of_slab hz (k := 3 * η * ℓ) le_rfl (by linarith) (by linarith)
  obtain ⟨z1, z2, z3⟩ := mem_slab.1 hz
  obtain ⟨p, q⟩ := frame_near h1 h2 h3
  have p := abs_le.1 p
  have q := abs_le.1 q
  have z1 := abs_le.1 z1
  exact mem_slab.2 ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The rectangle of the count lies in the disk. -/
theorem slab_disk {z₀ z₁ : ℝ²} {φ' ℓ η δ : ℝ} (hη : 0 < η) (hℓ : 1000 ≤ ℓ) (hδ : δ ≤ η / 100) (h1 : dist z₀ z₁ ≤ δ * ℓ) :
    slab z₀ φ' (ℓ / 2) (-(3 * η * ℓ)) η ⊆ Metric.closedBall z₁ ((1 / 2 + 4 * η) * ℓ) := by
  intro z hz
  have hℓ0 : 0 < ℓ := by linarith
  have hηℓ : η * 1000 ≤ η * ℓ := mul_le_mul_of_nonneg_left hℓ hη.le
  have hδℓ : δ * ℓ ≤ η * ℓ / 100 := by
    have := mul_le_mul_of_nonneg_right hδ hℓ0.le
    linarith
  have h3 : dist z z₀ ≤ ℓ / 2 + 3 * η * ℓ := mem_ball_of_slab hz (k := 3 * η * ℓ) le_rfl (by linarith) le_rfl
  rw [Metric.mem_closedBall]
  have := dist_triangle z z₀ z₁
  linarith

/-- The direction of the lattice against the frame of the rim, from the tilt of the run. -/
theorem tilt_frame (d θ β φ' τ : ℝ) : tiltDist d (φ' + π - τ) ≤ tiltDist d θ + (tiltDist φ' β + tiltDist τ (β - θ)) := by
  refine (tiltDist_triangle d θ _).trans (add_le_add_right ?_ _)
  rw [← tiltDist_add_int θ _ 3, tiltDist, tiltDist, tiltDist, show θ + ((3 : ℤ) : ℝ) * (π / 3) - (φ' + π - τ) = (τ - (β - θ)) - (φ' - β) by push_cast; ring,
    AddCircle.coe_sub, add_comm]
  exact norm_sub_le _ _

/-- A point on the line `lvl = 0`. -/
theorem eq_smul_of_lvl {φ : ℝ} {x : ℝ²} (h : lvl 0 φ x = 0) : x = pos 0 φ x • e φ := by
  have h1 := dist_sq_pos_lvl 0 φ x (pt 0 φ (pos 0 φ x) 0)
  rw [pos_pt, lvl_pt, h, sub_self, sub_self] at h1
  have h2 : dist x (pt 0 φ (pos 0 φ x) 0) = 0 := by
    have : dist x (pt 0 φ (pos 0 φ x) 0) ^ 2 = 0 := by rw [h1]; ring
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have h3 := dist_eq_zero.1 h2
  conv_lhs => rw [h3]
  rw [pt, zero_smul, add_zero, zero_add]

end Rw

end

end E99Hoop.Block
