module

public import E99Hoop.Block.Defs
public import E99Hoop.Box.Local
public import E99Hoop.Box.Move
public import E99Hoop.Box.SideFits

@[expose] public section

/-!
# The hoops supply windows, (6.5) (Lean push HBLK, helper D)

**`pairSupply_of : Box.SideFits → PairSupply`**, and `pairSupply : PairSupply` with push HBOX's `Box.sideFits`.

At a flat point `x` between the class `p` of the strips (below) and a class `j` along the sides (above), `SideFits` gives at one small size `ρ` a lattice on each side, off the tangent,
with a direction within `Z.η / (2 R ρ)` of that of the class. The part of `S.A n` round `o n + R n • x`, moved to 0 and turned by `-(β n + 180°)` (`Su.move`), is a window of length
`ℓ = R n · ρ`: the class `j` has the direction of the sides up to `O(1/R)`, the class `p` that of `θ n` (`Su.isWindow_move`, `Su.tilt_move`). Its excess is at most the mass of the disk of
radius `(1/2 + 4h) ρ`, which is about `(1 + 8h) ρ / ‖c‖` by the density at the flat point.

Used from push HBOX: `Lim.exIn_lt` (`Box/Local.lean`), the rigid motions `Mo.*` (`Box/Move.lean`), `sideFits_below` (`Box/SideFits.lean`).
Rows proposed (the registry holds the reviewed verdict): none of its own.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Block

noncomputable section

namespace Su

open Box Box.Mo

/- ### The motion `z ↦ rot δ (z - z₀)` -/

/-- `z ↦ rot δ (z - z₀)`. -/
def move (z₀ : ℝ²) (δ : ℝ) : ℝ² ≃ᵃⁱ[ℝ] ℝ² := (shift (-z₀)).trans (Mo.turn δ)

theorem image_move (z₀ : ℝ²) (δ : ℝ) (U : Set ℝ²) : move z₀ δ '' U = Mo.turn δ '' (shift (-z₀) '' U) := by
  rw [move, AffineIsometryEquiv.coe_trans, Set.image_comp]

theorem move_slab (z₀ : ℝ²) (δ φ l a c : ℝ) : move z₀ δ '' slab z₀ φ l a c = slab 0 (φ + δ) l a c := by
  have h : rot δ 0 = 0 := by simp [rot]
  rw [image_move, shift_slab, turn_slab, neg_add_cancel, h]

theorem move_lattice (z₀ : ℝ²) (δ θ : ℝ) (o : ℝ²) : move z₀ δ '' unitLattice θ o = unitLattice (θ + δ) (rot δ (-z₀ + o)) := by
  rw [image_move, shift_lattice, turn_lattice]

/-- **A window anywhere, in any direction, moved to 0.** -/
theorem isWindow_move {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} (hs : Sep (Y : Set ℝ²)) (hd : IsDelaunay Y 𝒯) {z₀ : ℝ²} {γ δ ℓ h η τ θ θ' : ℝ} {o o' : ℝ²}
    (hcl : CleanOn 𝒯 (slab z₀ γ (ℓ / 2 + 10) (-(4 * h * ℓ) - 10) (4 * h * ℓ + 10))) (h1 : tiltDist (θ + δ) 0 ≤ η / ℓ)
    (h2 : Fits (unitLattice θ o) Y (slab z₀ γ (ℓ / 2 + 10) (h * ℓ) (4 * h * ℓ)) η (η * h * ℓ ^ 2)) (h3 : tiltDist (θ' + δ) τ ≤ η / ℓ)
    (h4 : Fits (unitLattice θ' o') Y (slab z₀ γ (ℓ / 2 + 10) (-(4 * h * ℓ)) (-(h * ℓ))) η (η * h * ℓ ^ 2)) :
    IsWindow (mv (move z₀ δ) Y) (mvT (move z₀ δ) 𝒯) (γ + δ) ℓ h η τ where
  sep := sep_mv hs
  del := isDelaunay_mv hd
  clean := by
    rw [← move_slab z₀]
    exact cleanOn_mv hcl
  up := by
    refine ⟨_, rot δ (-z₀ + o), h1, ?_⟩
    rw [← move_slab z₀, ← move_lattice z₀ δ θ o]
    exact fits_mv h2
  low := by
    refine ⟨_, rot δ (-z₀ + o'), h3, ?_⟩
    rw [← move_slab z₀, ← move_lattice z₀ δ θ' o']
    exact fits_mv h4

/-- The excess of the moved window. -/
theorem windowEx_move {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} (hd : IsDelaunay Y 𝒯) (z₀ : ℝ²) (γ δ ℓ h : ℝ) :
    windowEx (mvT (move z₀ δ) 𝒯) (γ + δ) ℓ h = exIn 𝒯 (slab z₀ γ (ℓ / 2) (-(4 * h * ℓ)) (4 * h * ℓ)) := by
  rw [windowEx, ← move_slab z₀, exIn_mv hd]

/- ### Directions -/

/-- Directions seen from a side of direction `β + 180°`. -/
theorem tilt_move (a b β : ℝ) : tiltDist (a + -(β + π)) b = tiltDist a (b + β) := by
  rw [← tiltDist_add_int _ b 3, ← tiltDist_add_right a (b + β) (-β)]
  congr 1 <;> (push_cast; ring)

theorem dist_e_sub (a x y : ℝ) : dist (e (a - x)) (e (a - y)) = dist (e x) (e y) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, inner_e_e, inner_e_e, norm_e, norm_e, norm_e, norm_e,
    show a - x - (a - y) = -(x - y) by ring, Real.cos_neg]

/-- Two errors `u / ℓ`, one from the fit and one from the class, in the scale `ℓ = R ρ`. -/
theorem tilt_le {R ρ η C a b d : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (h1 : R * ρ * tiltDist d a ≤ η / 2) (h2 : R * tiltDist a b ≤ C) (hC : ρ * (|C| + 1) ≤ η / 2) :
    tiltDist d b ≤ η / (R * ρ) := by
  rw [le_div_iff₀ (mul_pos hR hρ)]
  have h3 := mul_le_mul_of_nonneg_left (tiltDist_triangle d a b) (mul_pos hR hρ).le
  have h4 := mul_le_mul_of_nonneg_left (h2.trans (le_abs_self C)) hρ.le
  have h5 : R * ρ * (tiltDist d a + tiltDist a b) = R * ρ * tiltDist d a + ρ * (R * tiltDist a b) := by ring
  linarith

/-- The mass of small disks at a flat point. -/
theorem flat_mass {m : Measure ℝ²} {x c : ℝ²} (h : Dens.FlatAt m x c) {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), m.real (Metric.closedBall x (k * ρ)) ≤ (1 / ‖c‖ + ε) * (2 * k * ρ) := by
  filter_upwards [(h.dens.comp (Price.tendsto_mul_nhdsGT (k := k) hk)).eventually_lt_const (lt_add_of_pos_right (1 / ‖c‖) hε), self_mem_nhdsWithin] with ρ h1 hρ
  have hρ : 0 < ρ := hρ
  rw [Function.comp_apply, div_lt_iff₀ (by positivity)] at h1
  linarith

end Su

open Su Box Box.Mo

/-- **The hoops supply windows**, (6.5), from Lemma 2.3 (ii). -/
theorem pairSupply_of (h : Box.SideFits) : PairSupply := by
  intro S ι θ B Z j x c γ hι hj hx hpj hc hν hflat hfp hfj hη hh hh8 hB hU hH ht ε hε
  have hlim := B.lim
  obtain ⟨C₁, hC₁⟩ := hj
  obtain ⟨C₂, hC₂⟩ := B.near
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hlim.isOpen x hx
  have hk : 0 < 1 / 2 + 4 * Z.h := by linarith
  -- one small size
  have small : ∀ u v : ℝ, 0 < u → 0 < v → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ * u ≤ v := fun u v hu hv =>
    nhdsWithin_le_nhds ((eventually_lt_nhds (show (0 : ℝ) < v / u by positivity)).mono fun ρ h1 => ((lt_div_iff₀ hu).1 h1).le)
  have E1 := h hlim B.K j x c γ hx hc hν hflat hfj (3 / 5) Z.h (4 * Z.h) Z.η (Z.η * Z.h) (Z.η / 2) (by norm_num) hh (by linarith) hη (by positivity) (by positivity)
  have E2 := sideFits_below h hlim B.K B.p hx hc hν hflat hfp (l := 3 / 5) (a := Z.h) (c' := 4 * Z.h) (σ := Z.η) (ε := Z.η * Z.h) (η := Z.η / 2) (by norm_num) hh
    (by linarith) hη (by positivity) (by positivity)
  obtain ⟨ρ, ⟨d, hd, hfit⟩, ⟨d', hd', hfit'⟩, hmass, s1, s2, s3, s4, hρ⟩ := (E1.and (E2.and ((flat_mass hflat hk (show 0 < ε / 4 by positivity)).and
    ((small (1 + Z.B) Z.η (by linarith) hη).and ((small (|C₁| + 1) (Z.η / 2) (by positivity) (by positivity)).and
      ((small (|C₂| + 1) (Z.η / 2) (by positivity) (by positivity)).and ((small 4 r₀ (by norm_num) hr₀).and self_mem_nhdsWithin))))))).exists
  have hρ : 0 < ρ := hρ
  have hG : Metric.closedBall x (2 * ρ) ⊆ S.G ι := (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hhρ : Z.h * ρ ≤ 1 / 8 * ρ := mul_le_mul_of_nonneg_right hh8 hρ.le
  have hG' : Metric.closedBall x ((1 / 2 + 4 * Z.h) * ρ) ⊆ S.G ι := (Metric.closedBall_subset_closedBall (by linarith)).trans hG
  -- the excess
  have hex := hlim.exIn_lt (y := x) (s := (1 / 2 + 4 * Z.h) * ρ) (η := ε / 2 * ρ) (by positivity) (by positivity) hG'
    (U := fun n => slab (S.o n + S.R n • x) γ (S.R n * ρ / 2) (-(4 * Z.h * (S.R n * ρ))) (4 * Z.h * (S.R n * ρ)))
    (Eventually.of_forall fun n z hz => Price.mem_ball_of_slab hz (k := 4 * Z.h * (S.R n * ρ)) le_rfl le_rfl (le_of_eq (by ring)))
  -- all large indices
  refine Filter.Eventually.filter_mono hU ?_
  filter_upwards [hd, hd', hfit, hfit', hC₁, hC₂, hex, hlim.clean x (2 * ρ) (by positivity) hG, hlim.top.eventually_gt_atTop 0,
    hlim.top.eventually_ge_atTop (100 / ρ), hlim.top.eventually_ge_atTop (Z.L / Z.h / ρ), Metric.tendsto_nhds.1 S.dir ε hε]
    with n h1 h2 ⟨oL, h3⟩ ⟨oL', h4⟩ h5 h6 h7 h8 hR h9 h10 h11
  rw [div_le_iff₀ hρ] at h9 h10
  rw [div_le_iff₀ hh] at h10
  have hℓ : 0 < S.R n * ρ := mul_pos hR hρ
  have hhℓ : Z.h * (S.R n * ρ) ≤ 1 / 8 * (S.R n * ρ) := mul_le_mul_of_nonneg_right hh8 hℓ.le
  have hT : tiltDist (θ n) (Z.t n + S.β n) = 0 := by
    rw [← ht n, tiltDist_comm (Z.t n), ← tiltDist_add_right (θ n - S.β n) (Z.t n) (S.β n), sub_add_cancel]
  refine ⟨γ + -(S.β n + π), ?_, mv (move (S.o n + S.R n • x) (-(S.β n + π))) (S.A n), mvT (move (S.o n + S.R n • x) (-(S.β n + π))) (S.tri n), S.R n * ρ,
    by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [show γ + -(S.β n + π) + π / 2 = γ + π / 2 - (S.β n + π) by ring, show γ - S.φ + π / 2 = γ + π / 2 - S.φ by ring, dist_e_sub]
    exact h11.le
  · rw [hH n]
    calc S.R n * ρ * (1 + Z.B) = S.R n * (ρ * (1 + Z.B)) := by ring
      _ ≤ S.R n * Z.η := mul_le_mul_of_nonneg_left s1 hR.le
      _ = Z.η * S.R n := mul_comm _ _
  · refine isWindow_move (hlim.sep n) (hlim.del n) (θ := d n) (θ' := d' n) (o := oL) (o' := oL') ?_ ?_ ?_ ?_ ?_
    · refine h8.hp_mono fun z hz => Price.mem_ball_of_slab hz (k := 4 * Z.h * (S.R n * ρ) + 10) (by linarith) le_rfl ?_
      linarith
    · rw [tilt_move, zero_add]
      exact tilt_le hR hρ h1 h5 s2
    · exact h3.mono (Price.slab_mono (by linarith) (le_of_eq (by ring)) (le_of_eq (by ring))) le_rfl le_rfl
    · rw [tilt_move]
      have h12 := tiltDist_triangle (d' n) (θ n) (Z.t n + S.β n)
      rw [hT, add_zero] at h12
      exact h12.trans (tilt_le hR hρ h2 h6 s3)
    · exact h4.mono (Price.slab_mono (by linarith) (le_of_eq (by ring)) (le_of_eq (by ring))) le_rfl le_rfl
  · rw [windowEx_move (hlim.del n)]
    refine h7.le.trans ?_
    have h13 : (B.μ.restrict (S.G ι)).real (Metric.closedBall x ((1 / 2 + 4 * Z.h) * ρ)) + ε / 2 * ρ ≤ ((1 + 8 * Z.h) / ‖c‖ + ε) * ρ := by
      have h14 : (1 / ‖c‖ + ε / 4) * (2 * (1 / 2 + 4 * Z.h) * ρ) = (1 + 8 * Z.h) / ‖c‖ * ρ + ε / 4 * ρ + 2 * ε * (Z.h * ρ) := by ring
      have h15 := mul_le_mul_of_nonneg_left hhρ (show 0 ≤ 2 * ε by positivity)
      rw [h14] at hmass
      linarith
    calc _ ≤ ((1 + 8 * Z.h) / ‖c‖ + ε) * ρ * S.R n := mul_le_mul_of_nonneg_right h13 hR.le
      _ = _ := by ring

/-- **The hoops supply windows**, (6.5), without a hypothesis: `Box.sideFits` is push HBOX's Lemma 2.3 (ii). -/
theorem pairSupply : PairSupply := pairSupply_of Box.sideFits

end

end E99Hoop.Block
