module

public import E99Hoop.Block.Geo
public import E99Hoop.Box.Collar
public import E99Hoop.Price.ToLimit

@[expose] public section

/-!
# The rim over a class that isn't along the sides, at one scale (Lean push HBLK, helper E)

The model is `rim_scale` in `Price/RimLimit.lean` (push HPRICE), with `mass_ge` of `Price/ToLimit.lean`: there the hoop is scaled by its radius and the rim is a circle, here the
scale is `√D` and the rim is the line `lvl = 0`.

* `Ro.exists_zeta`: the directions of the class `j` get far from those of the sides at the scale `1/√D`, so a lattice direction near the class keeps a distance `ζ n` from
  the directions of the sides, with `1/ζ n ≤ η √D` for large `n`.
* `Ro.hull_slab`, `Ro.side_far`: what `RimWindowPrice` asks of the hull and of the sides, from `hullLocal` and `sideDir`.
* `Ro.rim_scale`: the finite price at one scale `ρ` gives `(b - 3|C|h) ρ ≤ M`, if the collar carries a lattice near the class `j` and the excess of the window is at most `(M + η)√D`.

Rows proposed (the registry holds the reviewed verdict): none of its own.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Block

noncomputable section

namespace Ro

open Price

theorem pos_shift (o x z : ℝ²) (R φ : ℝ) : pos o φ z = pos (o + R • x) φ z + R * pos 0 φ x := by
  have h : z - o = (z - (o + R • x)) + R • (x - 0) := by
    rw [sub_zero]
    abel
  rw [pos, pos, pos, h, inner_add_left, real_inner_smul_left]

theorem lvl_shift (o x z : ℝ²) (R φ : ℝ) : lvl o φ z = lvl (o + R • x) φ z + R * lvl 0 φ x := by
  have h : z - o = (z - (o + R • x)) + R • (x - 0) := by
    rw [sub_zero]
    abel
  rw [lvl, lvl, lvl, h, inner_add_left, real_inner_smul_left]

/-- **The distance of the lattice from the sides.** If `R · tiltDist (dir) (β) → ∞` and `d` is near `dir`, then all directions within `K/R` of `β` keep a distance `ζ` from `d` with
`1/ζ ≤ η R`. -/
theorem exists_zeta {R d dir β : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hfar : Tendsto (fun n => R n * tiltDist (dir n) (β n)) atTop atTop)
    (hd : Limit.Near R d dir) (K : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∃ ζ : ℝ, 0 < ζ ∧ 1 / ζ ≤ η * R n ∧ ∀ γ : ℝ, R n * tiltDist γ (β n) ≤ K → ζ ≤ tiltDist γ (d n) := by
  obtain ⟨C, hC⟩ := hd
  filter_upwards [hC, hR.eventually_gt_atTop 0, hfar.eventually_ge_atTop (K + C + 1 / η)] with n h1 h2 h3
  have h4 : 0 < 1 / η := by positivity
  refine ⟨1 / η / R n, by positivity, le_of_eq (by field_simp), fun γ hγ => ?_⟩
  rw [div_le_iff₀ h2]
  have t1 := mul_le_mul_of_nonneg_left (tiltDist_triangle (dir n) (d n) (β n)) h2.le
  have t2 := mul_le_mul_of_nonneg_left (tiltDist_triangle (d n) γ (β n)) h2.le
  rw [tiltDist_comm (dir n) (d n)] at t1
  rw [tiltDist_comm (d n) γ] at t2
  linarith

variable {S : Runs} {x : ℝ²}

/-- **The hull over a window at the rim.** -/
theorem hull_slab (hx0 : 0 < pos 0 S.φ x) (hx1 : pos 0 S.φ x < S.lam) (hx : lvl 0 S.φ x = 0) (hR : Tendsto S.R atTop atTop) {h ρ : ℝ} (hh : 0 < h) (hh8 : h ≤ 1 / 8)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∀ᶠ n in atTop, slab (S.o n + S.R n • x) S.φ (S.R n * ρ / 2 + 10) (-(3 * h * (S.R n * ρ)) - 10) (-(h * (S.R n * ρ) / 8)) ⊆ hull (S.A n) ∧
      ∀ z ∈ hull (S.A n), |(inner ℝ (z - (S.o n + S.R n • x)) (e S.φ) : ℝ)| ≤ S.R n * ρ / 2 + 10 →
        (inner ℝ (z - (S.o n + S.R n • x)) (e (S.φ + π / 2)) : ℝ) ≤ h * (S.R n * ρ) / 8 := by
  have hM : 0 < S.lam + 1 := by linarith [S.lam_pos]
  filter_upwards [hullLocal S (S.lam + 1) (h * ρ / 8) hM (by positivity), hR.eventually_gt_atTop 0, hR.eventually_ge_atTop (100 / ρ)] with n h1 h2 h3
  rw [div_le_iff₀ hρ] at h3
  have h4 : S.R n * ρ ≤ S.R n * 1 := mul_le_mul_of_nonneg_left hρ1 h2.le
  have h5 : h * (S.R n * ρ) ≤ 1 / 8 * (S.R n * ρ) := mul_le_mul_of_nonneg_right hh8 (by positivity)
  have h6 : S.R n * pos 0 S.φ x ≤ S.R n * S.lam := mul_le_mul_of_nonneg_left hx1.le h2.le
  have h7 : 0 ≤ S.R n * pos 0 S.φ x := by positivity
  have h8 : 0 ≤ S.R n * S.lam := mul_nonneg h2.le S.lam_pos.le
  have hp : ∀ z, |pos (S.o n + S.R n • x) S.φ z| ≤ S.R n * ρ / 2 + 10 → |pos (S.o n) S.φ z| ≤ (S.lam + 1) * S.R n := by
    intro z hz
    rw [pos_shift (S.o n) x z (S.R n) S.φ]
    obtain ⟨h9, h10⟩ := abs_le.1 hz
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hl : ∀ z, lvl (S.o n) S.φ z = lvl (S.o n + S.R n • x) S.φ z := by
    intro z
    rw [lvl_shift (S.o n) x z (S.R n) S.φ, hx, mul_zero, add_zero]
  refine ⟨fun z hz => ?_, fun z hz hz1 => ?_⟩
  · obtain ⟨g1, g2, g3⟩ := mem_slab.1 hz
    refine (h1 z (hp z g1)).1 ?_ ?_
    · rw [hl]
      linarith
    · rw [hl]
      linarith
  · have g1 := (h1 z (hp z hz1)).2 hz
    rw [hl] at g1
    exact g1.trans (le_of_eq (by ring))

/-- **The sides of the hull in a window at the rim** have directions within `K/√D` of those of the run. -/
theorem side_far (hx0 : 0 < pos 0 S.φ x) (hx1 : pos 0 S.φ x < S.lam) (hx : lvl 0 S.φ x = 0) (hR : Tendsto S.R atTop atTop) : ∃ K : ℝ, ∀ (h ρ : ℝ), 0 < h → h ≤ 1 / 8 →
    0 < ρ → ρ ≤ 1 → ρ ≤ pos 0 S.φ x / 2 → ρ ≤ (S.lam - pos 0 S.φ x) / 2 →
    ∀ᶠ n in atTop, ∀ q ∈ S.A n, ∀ γ : ℝ, q + e γ ∈ S.A n →
      q ∈ slab (S.o n + S.R n • x) S.φ (S.R n * ρ / 2 + 10) (-(h * (S.R n * ρ) / 8)) (h * (S.R n * ρ) / 8) → S.R n * tiltDist γ (S.β n) ≤ K := by
  obtain ⟨K, _, hK⟩ := sideDir S
  refine ⟨K, fun h ρ hh hh8 hρ hρ1 hρ2 hρ3 => ?_⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (pos 0 S.φ x) (S.lam - pos 0 S.φ x) / 2 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact half_pos (lt_min hx0 (sub_pos.2 hx1))
  have hε1 : ε ≤ pos 0 S.φ x / 2 := by
    rw [hε]
    linarith [min_le_left (pos 0 S.φ x) (S.lam - pos 0 S.φ x)]
  have hε2 : ε ≤ (S.lam - pos 0 S.φ x) / 2 := by
    rw [hε]
    linarith [min_le_right (pos 0 S.φ x) (S.lam - pos 0 S.φ x)]
  filter_upwards [hK 1 ε one_pos hε0, hR.eventually_gt_atTop 0, hR.eventually_ge_atTop (100 / ρ)] with n h1 h2 h3 q hq γ hγ hs
  rw [div_le_iff₀ hρ] at h3
  obtain ⟨g1, g2, g3⟩ := mem_slab.1 hs
  obtain ⟨g4, g5⟩ := abs_le.1 g1
  have h4 : S.R n * ρ ≤ S.R n * 1 := mul_le_mul_of_nonneg_left hρ1 h2.le
  have h5 : h * (S.R n * ρ) ≤ 1 / 8 * (S.R n * ρ) := mul_le_mul_of_nonneg_right hh8 (by positivity)
  have h6 : S.R n * ρ ≤ S.R n * (pos 0 S.φ x / 2) := mul_le_mul_of_nonneg_left hρ2 h2.le
  have h7 : S.R n * ρ ≤ S.R n * ((S.lam - pos 0 S.φ x) / 2) := mul_le_mul_of_nonneg_left hρ3 h2.le
  have h8 : S.R n * ε ≤ S.R n * (pos 0 S.φ x / 2) := mul_le_mul_of_nonneg_left hε1 h2.le
  have h9 : S.R n * ε ≤ S.R n * ((S.lam - pos 0 S.φ x) / 2) := mul_le_mul_of_nonneg_left hε2 h2.le
  refine h1 q hq γ hγ ?_ ?_ ?_
  · rw [pos_shift (S.o n) x q (S.R n) S.φ]
    linarith
  · rw [pos_shift (S.o n) x q (S.R n) S.φ]
    linarith
  · rw [lvl_shift (S.o n) x q (S.R n) S.φ, hx]
    linarith

/-- The finite price of Proposition 3.11 with its two constants. -/
def PriceAt (b σ₀ C : ℝ) : Prop :=
  ∀ (A : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)), Erdos99Lean.IsBareHoop A → IsDelaunay A 𝒯 → (∀ T ∈ 𝒯, AdmissibleF T) →
    ∀ (z₀ : ℝ²) (φ ℓ h σ m ζ θ : ℝ) (o : ℝ²), 1 ≤ ℓ → 0 < h → h ≤ 1 / 8 → 100 ≤ h * ℓ → 0 ≤ σ → σ ≤ σ₀ → 0 ≤ m → 0 < ζ →
      slab z₀ φ (ℓ / 2 + 10) (-(3 * h * ℓ) - 10) (-(h * ℓ / 8)) ⊆ hull A →
      (∀ z ∈ hull A, |(inner ℝ (z - z₀) (e φ) : ℝ)| ≤ ℓ / 2 + 10 → (inner ℝ (z - z₀) (e (φ + π / 2)) : ℝ) ≤ h * ℓ / 8) →
      Fits (unitLattice θ o) A (slab z₀ φ (ℓ / 2 + 10) (-(3 * h * ℓ)) (-(h * ℓ / 2))) σ m →
      (∀ p ∈ A, ∀ β : ℝ, p + e β ∈ A → segment ℝ p (p + e β) ⊆ frontier (hull A) →
        p ∈ slab z₀ φ (ℓ / 2 + 10) (-(h * ℓ / 8)) (h * ℓ / 8) → ζ ≤ tiltDist β θ) →
      b * ℓ - C * (1 / ζ + σ * ℓ + m / (h * ℓ) + h * ℓ + 1) ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(3 * h * ℓ)) (h * ℓ / 8))

/-- **Proposition 3.11 at one scale.** `dir` stands for the directions of the class, `d` for those of the lattice in the collar, `M` for the mass of the disk. -/
theorem rim_scale {b σ₀ C : ℝ} (hW : PriceAt b σ₀ C) (hx0 : 0 < pos 0 S.φ x) (hx1 : pos 0 S.φ x < S.lam) (hx : lvl 0 S.φ x = 0) (hR : Tendsto S.R atTop atTop)
    {dir d : ℕ → ℝ} (hfar : Tendsto (fun n => S.R n * tiltDist (dir n) (S.β n)) atTop atTop) (hd : Limit.Near S.R d dir)
    {h ρ σ M : ℝ} (hh : 0 < h) (hh8 : h ≤ 1 / 8) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ σ₀) (hσ2 : σ ≤ h)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hρ2 : ρ ≤ pos 0 S.φ x / 2) (hρ3 : ρ ≤ (S.lam - pos 0 S.φ x) / 2)
    (hfit : Box.FitsSlab S.R S.A S.o σ (h ^ 2) d x S.φ (3 / 5) (-(3 * h)) (-(h / 2)) ρ)
    (hM : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      exIn (S.tri n) (slab (S.o n + S.R n • x) S.φ (S.R n * ρ / 2) (-(3 * h * (S.R n * ρ))) (h * (S.R n * ρ) / 8)) ≤ (M + η) * S.R n) :
    (b - 3 * |C| * h) * ρ ≤ M := by
  obtain ⟨K, hK⟩ := side_far hx0 hx1 hx hR
  refine mass_ge hR hh hρ hσ0 hσ2 fun η hη => ?_
  filter_upwards [hfit, hM η hη, hull_slab hx0 hx1 hx hR hh hh8 hρ hρ1, hK h ρ hh hh8 hρ hρ1 hρ2 hρ3, exists_zeta hR hfar hd K hη, hR.eventually_gt_atTop 0,
    hR.eventually_ge_atTop (100 / (h * ρ))] with n f1 g3 g4 g7 g9 g5 g6
  obtain ⟨o₁, f1⟩ := f1
  obtain ⟨ζ, hζ, hζ1, hζ2⟩ := g9
  rw [div_le_iff₀ (by positivity)] at g6
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = S.R n * ρ := ⟨_, rfl⟩
  have hℓ0 : 0 < ℓ := by rw [hℓ]; positivity
  have hhℓ : 100 ≤ h * ℓ := by rw [hℓ]; linarith
  have hh8ℓ : h * ℓ ≤ 1 / 8 * ℓ := mul_le_mul_of_nonneg_right hh8 hℓ0.le
  have r1 : S.R n * (3 / 5 * ρ) = 3 / 5 * ℓ := by rw [hℓ]; ring
  have r2 : S.R n * (-(3 * h) * ρ) = -(3 * h * ℓ) := by rw [hℓ]; ring
  have r3 : S.R n * (-(h / 2) * ρ) = -(h * ℓ / 2) := by rw [hℓ]; ring
  rw [r1, r2, r3, ← hℓ] at f1
  rw [← hℓ] at g3 g4 g7 ⊢
  exact ⟨1 / ζ, by positivity, hζ1, (hW (S.A n) (S.tri n) (isBareHoop_iff.2 ⟨_, _, (S.H n).hoop⟩) (S.H n).del (S.H n).adm (S.o n + S.R n • x) S.φ ℓ h σ (h ^ 2 * ℓ ^ 2) ζ (d n) o₁
    (by linarith) hh hh8 hhℓ hσ0 hσ1 (by positivity) hζ g4.1 g4.2 (f1.mono (slab_mono (by linarith) le_rfl le_rfl) le_rfl le_rfl)
    fun p hp γ hγ _ hs => hζ2 γ (g7 p hp γ hγ hs)).trans g3⟩

end Ro

end

end E99Hoop.Block
