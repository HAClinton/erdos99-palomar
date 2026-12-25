module

public import E99Hoop.Block.RimOwnLat

@[expose] public section

/-!
# The rim over the class of the strips: one scale, and the limit of the scales (Lean push HBLK, helper F)

`Rw.one_scale`: at one index `n` and one size `ρ`, the lattice of `Rw.lattice_below` and the flat stretch of `flatRim` give what `Rim.FlatSlab` (push HFLAT) asks, in the frame of the
stretch, at the tilt `-τ` up to 60°. `Rw.scale_ge`: for all small `ρ` the disk of radius `(1/2 + 4η)ρ` round a rim point has mass at least `(W - C√η)ρ`.
`Rw.density_from`: from there to the density.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Block

noncomputable section

namespace Rw

open Box Price

open Classical in
/-- What `Rim.FlatSlab` gives for one tilt `τ₀` and one accuracy `η`. -/
def SlabAt (C τ₀ η r R₁ : ℝ) : Prop :=
    ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (z₀ : ℝ²) (φ ℓ ca cb m θ τ : ℝ) (o : ℝ²) (n : ℕ), Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 → (∀ T ∈ 𝒯, AdmissibleF T) →
      R₁ ≤ ℓ → 1 ≤ ℓ → ca + 100 ≤ cb → cb ≤ -1 → -ca ≤ ℓ / 4 → 0 ≤ m →
      (∀ z ∈ hull Y, |pos z₀ φ z| ≤ ℓ / 2 + 10 → lvl z₀ φ z ≤ η) →
      slab z₀ φ (ℓ / 2 + 10) ca (-η) ⊆ hull Y →
      Fits (unitLattice θ o) (Y : Set ℝ²) (slab z₀ φ (ℓ / 2 + 10) ca cb) η m →
      n ≤ (Y.filter fun p => |pos z₀ φ p| ≤ ℓ / 2 ∧ p ∈ frontier (hull Y) ∧ -η ≤ lvl z₀ φ p).card →
      GoodTilt τ → |τ - τ₀| ≤ r → tiltDist (θ - φ) τ ≤ 10 * η / ℓ →
      w τ * ℓ ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) ca η) + C * (√η * ℓ + m / (cb - ca) + -ca + |ℓ - n| + 1)

/-- The errors of one scale. -/
theorem sum_errors {W E Cs s η ℓ Q L M R ρ : ℝ} (hCs : 0 ≤ Cs) (hR : 0 < R) (hℓ : ℓ = R * ρ) (hℓ0 : 0 < ℓ) (hηs : η ≤ s) (h1 : 1 ≤ s * ℓ) (hQ : Q ≤ s * ℓ)
    (hL : L ≤ s * ℓ) (hE : E ≤ (M + s * ρ) * R) (h : W * ℓ ≤ E + Cs * (s * ℓ + Q + 3 * η * ℓ + L + 1)) : (W - (1 + 7 * Cs) * s) * ρ ≤ M := by
  have h2 : η * ℓ ≤ s * ℓ := mul_le_mul_of_nonneg_right hηs hℓ0.le
  have h3 : Cs * (s * ℓ + Q + 3 * η * ℓ + L + 1) ≤ Cs * (7 * (s * ℓ)) := mul_le_mul_of_nonneg_left (by linarith) hCs
  refine le_of_mul_le_mul_right ?_ hR
  have h4 : (W - (1 + 7 * Cs) * s) * ρ * R = W * ℓ - s * ℓ - Cs * (7 * (s * ℓ)) := by rw [hℓ]; ring
  have h5 : (M + s * ρ) * R = M * R + s * ℓ := by rw [hℓ]; ring
  rw [h4]
  linarith

/-- **One index, one size.** -/
theorem one_scale {A : Finset ℝ²} (H : Rim.RimData A) {Cs τ₀ η r₁ R₁ R ρ δ K Kp B₀ M φ φ' β θ τ d p : ℝ} {o x z₀ oL : ℝ²} {m : ℕ} (hS : SlabAt Cs (-τ₀) η r₁ R₁)
    (hCs : 0 ≤ Cs) (hη : 0 < η) (hη1 : η ≤ 1 / 100) (hR : 0 < R) (hρ : 0 < ρ) (g1 : 1000 ≤ R * ρ) (g2 : R₁ ≤ R * ρ) (g3 : 100 ≤ η * (R * ρ)) (hδ : δ ≤ η / 100)
    (f1 : dist z₀ (o + R • x) ≤ δ * (R * ρ)) (f2 : dist (e φ') (e φ) ≤ δ) (f3 : R * tiltDist φ' β ≤ K)
    (f4 : ∀ z ∈ hull A, |pos z₀ φ' z| ≤ R * ρ / 2 + 10 → lvl z₀ φ' z ≤ K * ρ) (f5 : slab z₀ φ' (R * ρ / 2 + 10) (-(R * ρ)) (-(K * ρ)) ⊆ hull A)
    (f6 : |R * ρ - m| ≤ δ * (R * ρ))
    (f7 : (m : ℝ) ≤ {q ∈ (A : Set ℝ²) | |pos z₀ φ' q| ≤ R * ρ / 2 ∧ q ∈ frontier (hull A) ∧ -(K * ρ) ≤ lvl z₀ φ' q}.ncard)
    (hKρ : K * ρ ≤ η) (fit : Fits (unitLattice d oL) (A : Set ℝ²) (slab (o + R • x) φ (R * (3 / 5 * ρ)) (R * (-(4 * η) * ρ)) (R * (-(η / 2) * ρ))) η (2 * η * √η * (R * ρ) ^ 2))
    (d1 : R * ρ * tiltDist d p ≤ η) (d2 : R * tiltDist p θ ≤ Kp) (d3 : R * tiltDist τ (β - θ) ≤ B₀) (hsum : ρ * (Kp + K + B₀) ≤ η)
    (hτ : GoodTilt τ) (hττ : tiltDist τ τ₀ ≤ r₁) (hex : exIn H.tri (Box.disk R o x ((1 / 2 + 4 * η) * ρ)) < (M + √η * ρ) * R) :
    (w τ - (1 + 7 * Cs) * √η) * ρ ≤ M := by
  classical
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = R * ρ := ⟨_, rfl⟩
  rw [← hℓ] at g1 g2 g3 f1 f4 f5 f6 f7 fit d1
  have hℓ0 : 0 < ℓ := by linarith
  have hηs : η ≤ √η := Real.le_sqrt_of_sq_le (by nlinarith)
  have hs0 : 0 < √η := Real.sqrt_pos.2 hη
  have hηℓ : η * ℓ ≤ √η * ℓ := mul_le_mul_of_nonneg_right hηs hℓ0.le
  have hηℓ1 : η * ℓ ≤ ℓ / 100 := by
    have := mul_le_mul_of_nonneg_right hη1 hℓ0.le
    linarith
  obtain ⟨τ', t1, t2, t3, k, t4⟩ := Rim.Fr.exists_frame_tilt hτ hττ
  -- the angle
  have hang : tiltDist (d - φ') τ' ≤ 10 * η / ℓ := by
    have h1 := Rim.Fr.frame_dist (β := φ' + π) (θ := d) 0 k t4
    rw [show φ' + π + ((0 : ℤ) : ℝ) * (2 * π) - π = φ' by push_cast; ring] at h1
    rw [h1, le_div_iff₀ hℓ0]
    have h2 := tilt_frame d θ β φ' τ
    have h3 := tiltDist_triangle d p θ
    have h4 : tiltDist d (φ' + π - τ) * ℓ ≤ (tiltDist d p + tiltDist p θ + (tiltDist φ' β + tiltDist τ (β - θ))) * ℓ :=
      mul_le_mul_of_nonneg_right (by linarith) hℓ0.le
    have h5 : (tiltDist d p + tiltDist p θ + (tiltDist φ' β + tiltDist τ (β - θ))) * ℓ =
        ℓ * tiltDist d p + ρ * (R * tiltDist p θ + R * tiltDist φ' β + R * tiltDist τ (β - θ)) := by rw [hℓ]; ring
    have h6 : ρ * (R * tiltDist p θ + R * tiltDist φ' β + R * tiltDist τ (β - θ)) ≤ ρ * (Kp + K + B₀) := mul_le_mul_of_nonneg_left (by linarith) hρ.le
    linarith
  -- the lattice in the frame of the rim
  have hfit : Fits (unitLattice d oL) (A : Set ℝ²) (slab z₀ φ' (ℓ / 2 + 10) (-(3 * η * ℓ)) (-(η * ℓ))) η (2 * η * √η * ℓ ^ 2) := by
    refine fit.mono ((slab_sub hη hη1 g1 hδ f1 f2).trans (slab_mono (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_))) le_rfl le_rfl <;> (rw [hℓ]; ring)
  -- the corners
  have hcard : m ≤ (A.filter fun q => |pos z₀ φ' q| ≤ ℓ / 2 ∧ q ∈ frontier (hull A) ∧ -η ≤ lvl z₀ φ' q).card := by
    have h1 : {q ∈ (A : Set ℝ²) | |pos z₀ φ' q| ≤ ℓ / 2 ∧ q ∈ frontier (hull A) ∧ -(K * ρ) ≤ lvl z₀ φ' q} ⊆
        ((A.filter fun q => |pos z₀ φ' q| ≤ ℓ / 2 ∧ q ∈ frontier (hull A) ∧ -η ≤ lvl z₀ φ' q : Finset ℝ²) : Set ℝ²) := by
      rintro q ⟨q1, q2, q3, q4⟩
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨q1, q2, q3, by linarith⟩)
    have h2 := Set.ncard_le_ncard h1 (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h2
    exact (by exact_mod_cast f7 : m ≤ _).trans h2
  have key := hS A H.tri z₀ φ' ℓ (-(3 * η * ℓ)) (-(η * ℓ)) (2 * η * √η * ℓ ^ 2) d τ' oL m H.hoop.sep H.del H.adm g2 (by linarith) (by linarith) (by linarith)
    (by linarith) (by positivity) (fun z hz h => (f4 z hz h).trans hKρ) ((slab_mono le_rfl (by linarith) (by linarith)).trans f5) hfit hcard t1 t2 hang
  rw [t3, neg_neg] at key
  have hsub : exIn H.tri (slab z₀ φ' (ℓ / 2) (-(3 * η * ℓ)) η) ≤ exIn H.tri (Box.disk R o x ((1 / 2 + 4 * η) * ρ)) := by
    refine Rim.exIn_mono' H.del H.adm fun z _ hz => ?_
    have h1 := slab_disk hη g1 hδ f1 hz
    rwa [Box.disk, show R * ((1 / 2 + 4 * η) * ρ) = (1 / 2 + 4 * η) * ℓ by rw [hℓ]; ring]
  refine sum_errors (E := exIn H.tri (slab z₀ φ' (ℓ / 2) (-(3 * η * ℓ)) η)) (η := η) (Q := 2 * η * √η * ℓ ^ 2 / (-(η * ℓ) - -(3 * η * ℓ))) (L := |ℓ - m|) hCs hR hℓ hℓ0 hηs
    (by linarith) (le_of_eq ?_) (f6.trans ?_) (hsub.trans hex.le) key
  · have : -(η * ℓ) - -(3 * η * ℓ) = 2 * (η * ℓ) := by ring
    rw [this]
    field_simp
  · exact mul_le_mul_of_nonneg_right (by linarith) hℓ0.le

/-- **All small sizes.** The two hypotheses on `ρ → 0` are the lattice under the rim point and the excess in the disks that cross the rim. -/
theorem scale_ge {S : Runs} {ι : ℝ} {θ τ : ℕ → ℝ} (B : Blk S ι θ) {x : ℝ²} {Cs τ₀ η r₁ R₁ W B₀ : ℝ} (hS : SlabAt Cs (-τ₀) η r₁ R₁) (hCs : 0 ≤ Cs) (hr : 0 < r₁) (hη : 0 < η)
    (hη1 : η ≤ 1 / 100) (hx : x ∈ S.G' ι) (hrim : lvl 0 S.φ x = 0)
    (hlat : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ d : ℕ → ℝ, (∀ᶠ n in atTop, S.R n * ρ * tiltDist (d n) (B.K.dir B.p n) ≤ η) ∧
      FitsSlab S.R S.A S.o η (2 * η * √η) d x S.φ (3 / 5) (-(4 * η)) (-(η / 2)) ρ)
    (hexc : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, exIn (S.tri n) (Box.disk (S.R n) (S.o n) x ((1 / 2 + 4 * η) * ρ)) <
      (B.μ.real (Metric.closedBall x ((1 / 2 + 4 * η) * ρ)) + √η * ρ) * S.R n)
    (hθ : ∀ n, tiltDist (S.β n - θ n) τ₀ ≤ r₁ / 2) (hτ : ∀ n, GoodTilt (τ n)) (hB : ∀ n, S.R n * tiltDist (τ n) (S.β n - θ n) ≤ B₀) (hW : ∀ᶠ n in atTop, W ≤ w (τ n)) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (W - (1 + 7 * Cs) * √η) * ρ ≤ B.μ.real (Metric.closedBall x ((1 / 2 + 4 * η) * ρ)) := by
  obtain ⟨K, hK, hflat⟩ := flatRim S
  obtain ⟨Kp, hKp⟩ := B.near
  obtain ⟨x1, x2, -, -⟩ := hx
  have hxe := eq_smul_of_lvl hrim
  have small : ∀ u : ℝ, 0 < u → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < u := fun u hu => nhdsWithin_le_nhds (eventually_lt_nhds hu)
  filter_upwards [hlat, hexc, self_mem_nhdsWithin, small 1 one_pos, small (pos 0 S.φ x / 2) (by linarith), small ((S.lam - pos 0 S.φ x) / 2) (by linarith),
    small (η / (|Kp| + K + |B₀|)) (by positivity)] with ρ ⟨d, h1, h2⟩ h3 hρ h4 h5 h6 h7
  have hρ : 0 < ρ := hρ
  rw [lt_div_iff₀ (by positivity)] at h7
  have hK1 : K * ρ ≤ η := by
    have : 0 ≤ ρ * (|Kp| + |B₀|) := by positivity
    linarith
  have hsum : ρ * (Kp + K + B₀) ≤ η := (mul_le_mul_of_nonneg_left (by linarith [le_abs_self Kp, le_abs_self B₀]) hρ.le).trans h7.le
  have big : ∀ u : ℝ, ∀ᶠ n in atTop, u ≤ S.R n * ρ := fun u => (Ge.ev_R S (u / ρ)).mono fun n hn => (div_le_iff₀ hρ).1 hn
  obtain ⟨n, a1, ⟨oL, a2⟩, a3, a4, a5, a6, a7, a8, a9, z₀, φ', m, f1, f2, f3, f4, f5, f6, f7⟩ := (h1.and (h2.and (h3.and (hKp.and (hW.and ((big 1000).and ((big R₁).and
    ((big (100 / η)).and ((Ge.ev_R S (2 * |B₀| / r₁)).and
      (hflat (pos 0 S.φ x) ρ (η / 100 * ρ) x1 x2 hρ (by linarith) (by linarith) (by positivity))))))))))).exists
  have hR := Ge.R_pos S n
  have hRρ : 0 < S.R n * ρ := mul_pos hR hρ
  have hηρ : η / 100 * ρ ≤ η / 100 := by
    have := mul_le_mul_of_nonneg_left h4.le (show 0 ≤ η / 100 by positivity)
    linarith
  have hττ : tiltDist (τ n) τ₀ ≤ r₁ := by
    have b1 := tiltDist_triangle (τ n) (S.β n - θ n) τ₀
    have b2 : tiltDist (τ n) (S.β n - θ n) ≤ r₁ / 2 := by
      refine le_of_mul_le_mul_left ((hB n).trans ?_) hR
      rw [div_le_iff₀ hr] at a9
      linarith [le_abs_self B₀]
    linarith [hθ n]
  refine le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_right a5 _) hρ.le) ?_
  refine one_scale (S.H n) (δ := η / 100) (o := S.o n) (x := x) hS hCs hη hη1 hR hρ a6 a7 ?_ le_rfl ?_ (f2.trans hηρ) f3 f4 f5 ?_ f7 hK1 a2 a1 a4 (hB n) hsum (hτ n) hττ a3
  · rw [div_le_iff₀ hη] at a8
    linarith
  · have b3 : S.R n • x = (S.R n * pos 0 S.φ x) • e S.φ := by
      conv_lhs => rw [hxe]
      rw [smul_smul]
    rw [b3]
    exact f1.trans (le_of_eq (by ring))
  · refine f6.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hηρ hRρ.le

/-- **From the masses to the density**, at one `η`. -/
theorem density_from {g : ℝ → ℝ} {D W c η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hc : 0 ≤ c) (hW : W ≤ 1 / 2)
    (hlim : Tendsto (fun r => g r / (2 * r)) (𝓝[>] 0) (𝓝 D)) (h : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (W - c * √η) * ρ ≤ g ((1 / 2 + 4 * η) * ρ)) : W - (c + 8) * √η ≤ D := by
  have hs : 0 < 1 / 2 + 4 * η := by positivity
  have h2 := hlim.comp (tendsto_mul_nhdsGT hs)
  have h3 : (W - c * √η) / (1 + 8 * η) ≤ D := by
    refine ge_of_tendsto h2 ?_
    filter_upwards [h, self_mem_nhdsWithin] with ρ h4 hρ
    have hρ : 0 < ρ := hρ
    rw [Function.comp_apply, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h4 (show 0 ≤ 1 + 8 * η by positivity)]
  rw [div_le_iff₀ (by positivity)] at h3
  have hηs : η ≤ √η := Real.le_sqrt_of_sq_le (by nlinarith)
  have hs0 := Real.sqrt_nonneg η
  rcases le_total 1 D with h4 | h4
  · have : 0 ≤ (c + 8) * √η := by positivity
    linarith
  · have h5 : D * η ≤ 1 * η := mul_le_mul_of_nonneg_right h4 hη.le
    linarith

end Rw

end

end E99Hoop.Block
