module

public import E99Hoop.Block.RimOwnScale
public import E99Hoop.Block.RimOtherNear
public import E99Hoop.Box.Collar
public import E99Hoop.Lattice.Main

@[expose] public section

/-!
# The rim over the class of the strips, (6.8) (Lean push HBLK, helper F)

**`rimOwn : RimOwn`**, with nothing assumed. `rimOwn_of`: `RimOwn` from `Rim.flatSlab` (push HFLAT), `flatRim` (helper A), `Box.collarFits` (push HBOX), `latticeUnique` (D5) and three
lemmas on small disks and collars at a rim point as hypotheses; helper E proved these (`Block/RimOtherNear.lean`). The constants: `r = r₁/2`, `C = 9 + 7 C₁`, `η₀ = min η₁ (1/100)`, with `C₁`, `η₁`, `r₁` those of `FlatSlab`.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Block

noncomputable section

open Rw in
/-- **The rim over the class of the strips**, from the shared lemmas `Nr.exIn_lt`, `Nr.ball_sub`, `Nr.collar_small`. -/
theorem rimOwn_of
    (hex : ∀ {S : Runs} {ι : ℝ} {θ : ℕ → ℝ} (B : Blk S ι θ) {y : ℝ²} {s η : ℝ}, 0 ≤ s → 0 < η → Metric.closedBall y s ⊆ S.G' ι → ∀ {U : ℕ → Set ℝ²},
      (∀ᶠ n in atTop, U n ⊆ Box.disk (S.R n) (S.o n) y s) → ∀ᶠ n in atTop, exIn (S.tri n) (U n) < (B.μ.real (Metric.closedBall y s) + η) * S.R n)
    (hball : ∀ {S : Runs} {ι : ℝ} {m : Measure ℝ²} {E : Set ℝ²} {x : ℝ²}, RimPoint S ι m E x → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Metric.closedBall x ρ ⊆ S.G' ι)
    (hcol : ∀ {S : Runs} {ι : ℝ} {m : Measure ℝ²} {E : Set ℝ²} {x : ℝ²}, 0 < ι → IsFiniteMeasure m → RimPoint S ι m E x → ∀ {l a c ϑ : ℝ}, 0 < l → 0 < a → a < c → 0 < ϑ →
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), slab x S.φ ((l + a / 2) * ρ) ((-c - a / 2) * ρ) ((-a + a / 2) * ρ) ⊆ S.G ι ∧
        (m.restrict (S.G ι)).real (slab x S.φ ((l + a / 2) * ρ) ((-c - a / 2) * ρ) ((-a + a / 2) * ρ)) < ϑ * ρ ∧
        volume.real (slab x S.φ (l * ρ) (-c * ρ) (-a * ρ) \ E) ≤ l * (-a - -c) * ρ ^ 2) : RimOwn := by
  obtain ⟨Cs, hCs, ηs, hηs, hS⟩ := Rim.flatSlab
  refine ⟨1 + 7 * Cs + 8, by positivity, min ηs (1 / 100), lt_min hηs (by norm_num), fun τ₀ hτ₀ η hη hη0 => ?_⟩
  have hη1 : η ≤ 1 / 100 := hη0.trans (min_le_right _ _)
  obtain ⟨r₁, hr₁, R₁, hR₁⟩ := hS (-τ₀) hτ₀.neg η hη (hη0.trans (min_le_left _ _))
  refine ⟨r₁ / 2, by positivity, ?_⟩
  intro S ι θ τ B x D W B₀ hι hx hD hθ hτ hB hW
  have hs0 : 0 < √η := Real.sqrt_pos.2 hη
  have hlat := lattice_below Box.collarFits latticeUnique B.lim B.K B.p (x := x) (φ := S.φ) (l := 3 / 5) (a := η / 2) (c := 4 * η) (σ := η) (ε := 2 * η * √η) (η := η)
    (by norm_num) (by positivity) (by linarith) hη (by positivity) hη
    (fun ϑ hϑ => hcol hι B.fin hx (by norm_num) (by positivity) (by linarith) hϑ)
  have hexc : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, exIn (S.tri n) (Box.disk (S.R n) (S.o n) x ((1 / 2 + 4 * η) * ρ)) <
      (B.μ.real (Metric.closedBall x ((1 / 2 + 4 * η) * ρ)) + √η * ρ) * S.R n := by
    filter_upwards [(Price.tendsto_mul_nhdsGT (show 0 < 1 / 2 + 4 * η by positivity)).eventually (hball hx), self_mem_nhdsWithin] with ρ h1 hρ
    have hρ : 0 < ρ := hρ
    exact hex B (by positivity) (by positivity) h1 (Eventually.of_forall fun n => subset_rfl)
  have hW2 : W ≤ 1 / 2 := by
    obtain ⟨n, hn⟩ := hW.exists
    exact hn.trans (Rim.Fr.w_le_half _)
  exact density_from (g := fun r => B.μ.real (Metric.closedBall x r)) hη (by linarith) (by positivity) hW2 hD
    (scale_ge B hR₁ hCs hr₁ hη hη1 hx.mem hx.rim hlat hexc hθ hτ hB hW)

/-- **The rim over the class of the strips**, (6.8): it costs at least `W - C√η`, `W` a lower bound of `w` at good tilts near that of the run. -/
theorem rimOwn : RimOwn :=
  rimOwn_of (fun B _ _ _ hs hη hG _ hU => Ro.exIn_lt B hs hη hG hU) (fun hx => Ro.ball_sub hx) fun _ hm hx _ _ _ _ hl ha hac hϑ =>
    haveI := hm
    Ro.collar_small hx hl ha hac hϑ

end

end E99Hoop.Block
