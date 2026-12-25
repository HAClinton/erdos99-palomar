module

public import E99Hoop.Box.Move
public import E99Hoop.Box.Local
public import E99Hoop.Price.ToLimit
public import E99Hoop.Wall.Main

@[expose] public section

/-!
# Lemma A: a boundary between 30° below and 0° above costs `c_* ν_y` (Lean push HBOX, helper D)

**`lemmaA_of : ZigzagWall → ExistsWave 0.2044 → SideFits → PairFloor 0.2044 → LemmaA`.** `ν = c/‖c‖ = e(φ + 90°)`, `ν_y = cos φ`.
* `ν_y ≤ 1/2`: `PairFloor`, as `c_* / 2 ≤ .16 < .2044` (`cStarUpper_holds`).
* `ν_y > 1/2`: at a small scale `ρ` and for large `n` the slab of length `ℓ = R n · ρ` round `x`, moved to the origin, is a window for `φ` (`isWindow_shift`), its mirror image one for
  `-φ` (`isWindow_mirr`) with the same excess; the two normals add up to `2ν_y e_y`, so `ZigzagWall` gives `ν_y (c_* - C√η) ℓ ≤` the excess (`zigzag_price`). In the limit
  `μ(B̄(x, (1/2 + 4η)ρ)) ≥ ν_y (c_* - C√η) ρ` (`scale_price`), and the density is `1/‖c‖`.

`noCoincidence_pi_six`: 30° is no coincidence angle. `flatAt_neg`: a flat point is flat for `-c`.

Used: `cStarFloor_of_wave`, `cStarUpper_holds` (push HWALL), `density_ge`, `mem_ball_of_slab` (`Price/ToLimit.lean`, push HPRICE), `Lim.exIn_lt` (`Box/Local.lean`).
Rows proposed (the registry holds the reviewed verdict): none of its own.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Box

noncomputable section

namespace Mo

/- ### 30° is no coincidence angle -/

theorem eq_zero_of_sqrt_three {k m : ℤ} (h : √3 * k = m) : k = 0 := by
  by_contra hk
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  refine (Nat.prime_three.irrational_sqrt) ⟨(m : ℚ) / k, ?_⟩
  push_cast
  rw [← h]
  field_simp

/-- **30° is no coincidence angle.** -/
theorem noCoincidence_pi_six : NoCoincidence (π / 6) := by
  intro q h0 h1
  obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_dualLat_iff.1 h0
  obtain ⟨⟨p, hp⟩, k, hk⟩ := mem_dualLat_iff.1 h1
  rw [zero_add] at hn
  rw [show π / 6 + π / 3 = π / 2 by ring] at hk
  simp only [inner_eq, e_zero_coord, e_one_coord, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.cos_pi_div_six, Real.sin_pi_div_six,
    Real.cos_pi_div_two, Real.sin_pi_div_two, mul_one, mul_zero, add_zero, zero_add] at hm hn hp hk
  have hk0 : k = 0 := eq_zero_of_sqrt_three (m := 2 * n - m) (by
    push_cast
    rw [← hk, ← hn, ← hm]
    ring)
  have hm0 : m = 0 := eq_zero_of_sqrt_three (m := 2 * p - k) (by
    push_cast
    rw [← hk, ← hp, ← hm]
    ring)
  refine ext2 ?_ ?_
  · rw [hm, hm0]
    simp
  · rw [hk, hk0]
    simp

/- ### Windows -/

/-- A window round `z₀`, moved to the origin. -/
theorem isWindow_shift {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} {z₀ : ℝ²} {φ ℓ h η τ : ℝ} (hY : Sep (Y : Set ℝ²)) (hd : IsDelaunay Y 𝒯)
    (hc : CleanOn 𝒯 (slab z₀ φ (ℓ / 2 + 10) (-(4 * h * ℓ) - 10) (4 * h * ℓ + 10)))
    (hu : ∃ (θ : ℝ) (o : ℝ²), tiltDist θ 0 ≤ η / ℓ ∧ Fits (unitLattice θ o) Y (slab z₀ φ (ℓ / 2 + 10) (h * ℓ) (4 * h * ℓ)) η (η * h * ℓ ^ 2))
    (hl : ∃ (θ : ℝ) (o : ℝ²), tiltDist θ τ ≤ η / ℓ ∧ Fits (unitLattice θ o) Y (slab z₀ φ (ℓ / 2 + 10) (-(4 * h * ℓ)) (-(h * ℓ))) η (η * h * ℓ ^ 2)) :
    IsWindow (mv (shift (-z₀)) Y) (mvT (shift (-z₀)) 𝒯) φ ℓ h η τ := by
  have hs : ∀ l a c, slab 0 φ l a c = shift (-z₀) '' slab z₀ φ l a c := fun l a c => by rw [shift_slab, neg_add_cancel]
  refine ⟨sep_mv hY, isDelaunay_mv hd, ?_, ?_, ?_⟩
  · rw [hs]
    exact cleanOn_mv hc
  · obtain ⟨θ, o, h1, h2⟩ := hu
    refine ⟨θ, -z₀ + o, h1, ?_⟩
    rw [hs, ← shift_lattice]
    exact fits_mv h2
  · obtain ⟨θ, o, h1, h2⟩ := hl
    refine ⟨θ, -z₀ + o, h1, ?_⟩
    rw [hs, ← shift_lattice]
    exact fits_mv h2

theorem windowEx_shift {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} (hd : IsDelaunay Y 𝒯) (z₀ : ℝ²) (φ ℓ h : ℝ) :
    windowEx (mvT (shift (-z₀)) 𝒯) φ ℓ h = exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(4 * h * ℓ)) (4 * h * ℓ)) := by
  rw [← exIn_mv (f := shift (-z₀)) hd, shift_slab, neg_add_cancel, windowEx]

theorem mir_zero : mir 0 = 0 := ext2 (by simp) (by simp)

theorem mirr_slab_zero (φ l a c : ℝ) : mirr '' slab 0 φ l a c = slab 0 (-φ) l a c := by rw [mirr_slab, mir_zero]

/-- **The mirror image of a window** at 30° is a window at 30°, for the mirrored normal. -/
theorem isWindow_mirr {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} {φ ℓ h η : ℝ} (H : IsWindow Y 𝒯 φ ℓ h η (π / 6)) :
    IsWindow (mv mirr Y) (mvT mirr 𝒯) (-φ) ℓ h η (π / 6) where
  sep := sep_mv H.sep
  del := isDelaunay_mv H.del
  clean := by
    rw [← mirr_slab_zero]
    exact cleanOn_mv H.clean
  up := by
    obtain ⟨θ, o, h1, h2⟩ := H.up
    refine ⟨-θ, mir o, by rwa [tiltDist_neg_zero], ?_⟩
    rw [← mirr_slab_zero, ← mirr_lattice]
    exact fits_mv h2
  low := by
    obtain ⟨θ, o, h1, h2⟩ := H.low
    refine ⟨-θ, mir o, by rwa [tiltDist_neg_pi_six], ?_⟩
    rw [← mirr_slab_zero, ← mirr_lattice]
    exact fits_mv h2

theorem windowEx_mirr {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} (hd : IsDelaunay Y 𝒯) (φ ℓ h : ℝ) : windowEx (mvT mirr 𝒯) (-φ) ℓ h = windowEx 𝒯 φ ℓ h := by
  rw [windowEx, windowEx, ← mirr_slab_zero, exIn_mv hd]

/-- **A window and its mirror image make a wall**: the excess of a window whose normal has the height `cos φ ≥ 1/2`. -/
theorem zigzag_price (hz : ZigzagWall) : ∃ η₁ > 0, ∃ C : ℝ, ∀ η : ℝ, 0 < η → η ≤ η₁ → ∃ ℓ₀ : ℝ, ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (φ ℓ : ℝ), 1 ≤ ℓ → ℓ₀ ≤ ℓ →
    1 / 2 ≤ Real.cos φ → IsWindow Y 𝒯 φ ℓ η η (π / 6) → Real.cos φ * (cStar - C * √η) * ℓ ≤ windowEx 𝒯 φ ℓ η := by
  obtain ⟨η₁, h1, C, hC⟩ := hz 2
  refine ⟨η₁, h1, C, fun η hη hη1 => ?_⟩
  obtain ⟨L₀, r, hr, h2⟩ := hC (π / 6) noCoincidence_pi_six η hη hη1
  refine ⟨L₀ / η, fun Y 𝒯 φ ℓ hℓ hℓ0 hφ H => ?_⟩
  have hL : L₀ ≤ η * ℓ := by
    rw [div_le_iff₀ hη] at hℓ0
    linarith
  have hc : 0 < Real.cos φ := by linarith
  have hℓp : 0 < ℓ := by linarith
  have hlam : 0 ≤ 1 / (2 * Real.cos φ) := by positivity
  have hsum : 1 / (2 * Real.cos φ) + 1 / (2 * Real.cos φ) = 1 / Real.cos φ := by
    field_simp
    norm_num
  have h3 := h2 (π / 6) η Y (mv mirr Y) 𝒯 (mvT mirr 𝒯) φ (-φ) ℓ ℓ (1 / (2 * Real.cos φ)) (1 / (2 * Real.cos φ)) (by rw [sub_self, abs_zero]; exact hr.le) hη le_rfl
    (by linarith) hℓ hℓ hL hL H (isWindow_mirr H) hlam hlam
    (by
      rw [hsum, div_le_iff₀ hc]
      linarith)
    (by
      apply ext2
      · simp only [PiLp.add_apply, PiLp.smul_apply, e_zero_coord, Real.cos_add_pi_div_two, Real.sin_neg, Real.cos_pi_div_two, smul_eq_mul]
        ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, e_one_coord, Real.sin_add_pi_div_two, Real.cos_neg, Real.sin_pi_div_two, smul_eq_mul]
        rw [← add_mul, hsum, one_div, inv_mul_cancel₀ hc.ne'])
  rw [windowEx_mirr H.del, ← add_mul, hsum] at h3
  have h4 : cStar - C * √η ≤ windowEx 𝒯 φ ℓ η / (Real.cos φ * ℓ) := by
    have h5 : 1 / Real.cos φ * (windowEx 𝒯 φ ℓ η / ℓ) = windowEx 𝒯 φ ℓ η / (Real.cos φ * ℓ) := by field_simp
    rw [h5] at h3
    unfold cStar
    linarith
  rw [le_div_iff₀ (by positivity)] at h4
  linarith

/- ### Flat points -/

/-- A flat point is flat for the opposite normal. -/
theorem flatAt_neg {m : Measure ℝ²} {x c : ℝ²} (h : Dens.FlatAt m x c) : Dens.FlatAt m x (-c) := by
  refine ⟨by rw [norm_neg]; exact h.dens, fun t ht => ?_⟩
  have h1 := h.off t ht
  simpa only [norm_neg, smul_neg, inner_neg_right, abs_neg] using h1

/-- From the direction of the class to a fixed direction. -/
theorem tilt_le {r ρ t₁ t₂ t C η : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (h : t ≤ t₁ + t₂) (h1 : r * ρ * t₁ ≤ η / 2) (h2 : r * t₂ ≤ C) (hC : C * ρ ≤ η / 2) :
    t ≤ η / (r * ρ) := by
  have h3 : 0 < r * ρ := mul_pos hr hρ
  rw [le_div_iff₀ h3]
  have h4 := mul_le_mul_of_nonneg_right h h3.le
  have h5 := mul_le_mul_of_nonneg_right h2 hρ.le
  linarith

/-- **Lemma A at one scale.** `hW` is `zigzag_price` for one `η`. -/
theorem scale_price (hs : SideFits) {G : Set ℝ²} {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {μ : Measure ℝ²} [IsFiniteMeasure μ]
    (hL : Lim G R Y o tri μ) (K : Classes G R Y o μ) {P L : K.ι} {x c : ℝ²} (hx : x ∈ G) (hc : c ≠ 0) (hdP : Limit.Near R (K.dir P) fun _ => 0)
    (hdL : Limit.Near R (K.dir L) fun _ => π / 6) (hflat : Dens.FlatAt μ x c) (hfL : Dens.FillsHalf (K.E L) x (-c)) (hfP : Dens.FillsHalf (K.E P) x c) {φ : ℝ}
    (hν : ‖c‖⁻¹ • c = e (φ + π / 2)) (hφ : 1 / 2 ≤ Real.cos φ) {η B ℓ₀ : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 8)
    (hW : ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (φ ℓ : ℝ), 1 ≤ ℓ → ℓ₀ ≤ ℓ → 1 / 2 ≤ Real.cos φ → IsWindow Y 𝒯 φ ℓ η η (π / 6) →
      Real.cos φ * B * ℓ ≤ windowEx 𝒯 φ ℓ η) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Real.cos φ * B * ρ ≤ μ.real (Metric.closedBall x ((1 / 2 + 4 * η) * ρ)) := by
  obtain ⟨CP, hCP⟩ := hdP
  obtain ⟨CL, hCL⟩ := hdL
  have hν' : ‖-c‖⁻¹ • (-c) = e (φ + π + π / 2) := by rw [norm_neg, smul_neg, hν, add_right_comm, e_add_pi]
  have s1 := hs hL K P x c φ hx hc hν hflat hfP (3 / 5) η (4 * η) η (η ^ 2) (η / 2) (by norm_num) hη (by linarith) hη (by positivity) (by positivity)
  have s2 := hs hL K L x (-c) (φ + π) hx (neg_ne_zero.2 hc) hν' (flatAt_neg hflat) hfL (3 / 5) η (4 * η) η (η ^ 2) (η / 2) (by norm_num) hη (by linarith) hη (by positivity)
    (by positivity)
  have small : ∀ C : ℝ, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), C * ρ ≤ η / 2 := fun C => by
    have h1 : Tendsto (fun ρ : ℝ => C * ρ) (𝓝 0) (𝓝 (C * 0)) := tendsto_id.const_mul C
    rw [mul_zero] at h1
    exact nhdsWithin_le_nhds (h1.eventually_le_const (by positivity))
  have s3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Metric.closedBall x (2 * ρ) ⊆ G := by
    obtain ⟨t, ht, h1⟩ := Metric.isOpen_iff.1 hL.isOpen x hx
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < t / 2 by positivity)] with ρ hρ
    exact (Metric.closedBall_subset_ball (by linarith [hρ.2])).trans h1
  filter_upwards [s1, s2, small CP, small CL, s3, self_mem_nhdsWithin] with ρ s1 s2 s4 s5 s3 hρ
  have hρ : 0 < ρ := hρ
  obtain ⟨d₁, t₁, f₁⟩ := s1
  obtain ⟨d₂, t₂, f₂⟩ := s2
  have hsub : Metric.closedBall x ((1 / 2 + 4 * η) * ρ) ⊆ Metric.closedBall x (2 * ρ) := Metric.closedBall_subset_closedBall (by nlinarith)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hex := hL.exIn_lt (y := x) (s := (1 / 2 + 4 * η) * ρ) (by positivity) hδ (hsub.trans s3)
    (U := fun n => slab (o n + R n • x) φ (R n * ρ / 2) (-(4 * η * (R n * ρ))) (4 * η * (R n * ρ)))
    (Eventually.of_forall fun n _ hz => Price.mem_ball_of_slab hz le_rfl le_rfl (le_of_eq (by ring)))
  obtain ⟨n, t₁, f₁, t₂, f₂, hP, hQ, hex, hcl, hR, hbig⟩ := (t₁.and (f₁.and (t₂.and (f₂.and (hCP.and (hCL.and (hex.and ((hL.clean x (2 * ρ) (by positivity) s3).and
    (hL.pos.and (hL.top.eventually_ge_atTop (max 100 ℓ₀ / ρ))))))))))).exists
  obtain ⟨o₁, f₁⟩ := f₁
  obtain ⟨o₂, f₂⟩ := f₂
  rw [div_le_iff₀ hρ] at hbig
  have hb1 := (le_max_left _ _).trans hbig
  have hb2 := (le_max_right _ _).trans hbig
  have g1 := tilt_le hR hρ (tiltDist_triangle (d₁ n) (K.dir P n) 0) t₁ hP s4
  have g2 := tilt_le hR hρ (tiltDist_triangle (d₂ n) (K.dir L n) (π / 6)) t₂ hQ s5
  have f₂' : Fits (unitLattice (d₂ n) o₂) (Y n : Set ℝ²) (slab (o n + R n • x) φ (R n * (3 / 5 * ρ)) (-(R n * (4 * η * ρ))) (-(R n * (η * ρ)))) η (η ^ 2 * (R n * ρ) ^ 2) := by
    rw [← Price.slab_flip, neg_neg, neg_neg]
    exact f₂
  have r0 : R n * (2 * ρ) = 2 * (R n * ρ) := by ring
  have r1 : R n * (3 / 5 * ρ) = 3 / 5 * (R n * ρ) := by ring
  have r2 : R n * (η * ρ) = η * (R n * ρ) := by ring
  have r3 : R n * (4 * η * ρ) = 4 * η * (R n * ρ) := by ring
  have r4 : η ^ 2 * (R n * ρ) ^ 2 = η * η * (R n * ρ) ^ 2 := by ring
  rw [r1, r2, r3, r4] at f₁ f₂'
  unfold disk at hcl
  rw [r0] at hcl
  have fin : Real.cos φ * B * (R n * ρ) ≤ exIn (tri n) (slab (o n + R n • x) φ (R n * ρ / 2) (-(4 * η * (R n * ρ))) (4 * η * (R n * ρ))) := by
    generalize R n * ρ = ℓ at *
    have hηℓ : η * ℓ ≤ 1 / 8 * ℓ := mul_le_mul_of_nonneg_right hη8 (by linarith)
    have hw := isWindow_shift (z₀ := o n + R n • x) (φ := φ) (h := η) (hL.sep n) (hL.del n)
      (cleanOn_mono hcl fun _ hz => Price.mem_ball_of_slab (k := 4 * η * ℓ + 10) hz (by linarith) le_rfl (by linarith))
      ⟨d₁ n, o₁, g1, f₁.mono (Price.slab_mono (by linarith) le_rfl le_rfl) le_rfl le_rfl⟩
      ⟨d₂ n, o₂, g2, f₂'.mono (Price.slab_mono (by linarith) le_rfl le_rfl) le_rfl le_rfl⟩
    have h1 := hW _ _ φ ℓ (by linarith) hb2 hφ hw
    rwa [windowEx_shift (hL.del n)] at h1
  have h2 : Real.cos φ * B * ρ * R n ≤ (μ.real (Metric.closedBall x ((1 / 2 + 4 * η) * ρ)) + δ) * R n := by
    have := fin.trans hex.le
    linarith
  exact le_of_mul_le_mul_right h2 hR

end Mo

open Mo in
/-- **Lemma A** (9.6), from Lemma 6.4 (`ZigzagWall`), the wave, Lemma 2.3 (ii) (`SideFits`) and Proposition 3.10 at flat points (`PairFloor`). -/
theorem lemmaA_of (hz : ZigzagWall) (hw : ExistsWave 0.2044) (hs : SideFits) (hb : PairFloor 0.2044) : LemmaA := by
  intro G R Y o tri μ _ hL K P L x c hx hPL hc hdP hdL hflat hfL hfP
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hlow : 0.2044 ≤ cStar := cStarFloor_of_wave hw
  have hup : cStar ≤ (3 - √3) / 4 := cStarUpper_holds
  obtain ⟨γ, -, hγ⟩ := exists_e_eq (v := ‖c‖⁻¹ • c) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc0.ne'])
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = γ - π / 2 := ⟨_, rfl⟩
  have hν : ‖c‖⁻¹ • c = e (φ + π / 2) := by rw [hγ, hφ, sub_add_cancel]
  have hc1 : c 1 = ‖c‖ * Real.cos φ := by
    have h1 := congrArg (fun v : ℝ² => v 1) hν
    simp only [PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add_pi_div_two] at h1
    rw [← h1, mul_inv_cancel_left₀ hc0.ne']
  rcases le_total (Real.cos φ) (1 / 2) with hsmall | hbig
  · have h1 := hb hL K L P x c hx hPL.symm hc hflat hfL hfP
    have h2 : (1.7 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    have h3 : cStar * Real.cos φ ≤ 0.2044 := by nlinarith
    rw [hc1]
    nlinarith
  · obtain ⟨η₁, hη₁, C, hC⟩ := zigzag_price hz
    have hcos := Real.cos_le_one φ
    have key : Real.cos φ * cStar ≤ 1 / ‖c‖ := by
      refine Price.density_ge (K := |C|) (k := 4) (by norm_num) hflat.dens fun h hh hh8 => ?_
      set η := min 1 η₁ * h ^ 2 with hηdef
      have hm : 0 < min 1 η₁ := lt_min one_pos hη₁
      have hh1 : h ^ 2 ≤ h := by nlinarith
      have hη : 0 < η := by positivity
      have hηh2 : η ≤ h ^ 2 := by
        have := mul_le_mul_of_nonneg_right (min_le_left 1 η₁) (sq_nonneg h)
        linarith
      have hηη : η ≤ η₁ := by
        have h1 := mul_le_mul_of_nonneg_right (min_le_right 1 η₁) (sq_nonneg h)
        nlinarith
      have hsq : √η ≤ h := by
        rw [← Real.sqrt_sq hh.le]
        exact Real.sqrt_le_sqrt hηh2
      obtain ⟨ℓ₀, hW⟩ := hC η hη hηη
      filter_upwards [scale_price hs hL K hx hc hdP hdL hflat hfL hfP hν hbig hη (by linarith) hW, self_mem_nhdsWithin] with ρ h1 hρ
      have hρ : 0 < ρ := hρ
      have h2 : C * √η ≤ |C| * h := (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)).trans (mul_le_mul_of_nonneg_left hsq (abs_nonneg C))
      have h3 : Real.cos φ * (C * √η) ≤ |C| * h := by
        have h4 : 0 ≤ |C| * h := by positivity
        nlinarith
      calc (Real.cos φ * cStar - |C| * h) * ρ ≤ Real.cos φ * (cStar - C * √η) * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
        _ ≤ _ := h1
        _ ≤ _ := measureReal_mono (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (by linarith) hρ.le)) (measure_ne_top _ _)
    rw [le_div_iff₀ hc0] at key
    rw [hc1]
    linarith

end

end E99Hoop.Box
