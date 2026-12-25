module

public import E99Hoop.Block.RimOtherNear
public import E99Hoop.Block.RimOtherScale
public import E99Hoop.Price.Main

@[expose] public section

/-!
# The rim over a class that isn't along the sides (Lean push HBLK, helper E)

**`rimOther_of : RimWindowPrice b → RimOther b`** (Proposition 3.11 at the scale of the block), and `rimOther : ExistsWave b → RimOther b` with push HPRICE's `rimWindowPrice`.

At a rim point `x` with the trace of the class `j` the collar at the depths `hρ/2` to `3hρ` carries at every small size `ρ` one lattice with directions near those of the class
(`Box.collarFits`, push HBOX, and `Ro.collar_small`). These get far from the directions of the sides at the scale `1/√D` (`Blk.along`), so the finite price applies with `1/ζ = o(√D)`
(`Ro.rim_scale`) and gives `μ(B̄(x, (1/2 + 3h)ρ)) ≥ (b - 3|C|h) ρ`; `Price.density_ge` ends the proof.

Rows proposed (the registry holds the reviewed verdict): none of its own.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Block

noncomputable section

open Price Ro

/-- **The rim over a class that isn't along the sides costs at least `b`**, from the finite price of Proposition 3.11. -/
theorem rimOther_of {b : ℝ} (h : RimWindowPrice b) : RimOther b := by
  obtain ⟨σ₀, hσ₀, C, hW⟩ := h
  intro S ι θ B j x D hι hj hx hD
  have hR : Tendsto S.R atTop atTop := B.lim.top
  have hfar := (B.along j).resolve_left hj
  obtain ⟨hx0, hx1, _, _⟩ := hx.mem
  refine density_ge (g := fun r => B.μ.real (Metric.closedBall x r)) (k := 3) (K := 3 * |C|) (by norm_num) hD fun h hh hh8 => ?_
  have hσ0 : 0 < min σ₀ h := lt_min hσ₀ hh
  obtain ⟨ϑ, hϑ, hc⟩ := Box.collarFits (3 / 5) (-(3 * h)) (-(h / 2)) (h / 2 / 2) (by norm_num) (by linarith) (by positivity) (min σ₀ h) hσ0 (h ^ 2) (by positivity)
  have s3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < min 1 (min (pos 0 S.φ x / 2) ((S.lam - pos 0 S.φ x) / 2)) :=
    nhdsWithin_le_nhds (eventually_lt_nhds (lt_min one_pos (lt_min (half_pos hx0) (half_pos (sub_pos.2 hx1)))))
  filter_upwards [Ro.ball_sub hx, Ro.collar_small (l := 3 / 5) (a := h / 2) (c := 3 * h) hx (by norm_num) (by positivity) (by linarith) hϑ, s3,
    self_mem_nhdsWithin] with ρ s1 s2 s3 hρ
  have hρ : 0 < ρ := hρ
  obtain ⟨d, hfit, hd⟩ := hc B.lim B.K x S.φ ρ hρ s2.1 s2.2.1
  have hhρ : h * ρ ≤ 1 / 8 * ρ := mul_le_mul_of_nonneg_right hh8 hρ.le
  have hs : (1 / 2 + 3 * h) * ρ ≤ ρ := by linarith
  refine rim_scale hW hx0 hx1 hx.rim hR hfar (hd j s2.2.2) hh hh8 hσ0.le (min_le_left _ _) (min_le_right _ _) hρ (s3.le.trans (min_le_left _ _))
    (s3.le.trans ((min_le_right _ _).trans (min_le_left _ _))) (s3.le.trans ((min_le_right _ _).trans (min_le_right _ _))) hfit fun η hη => ?_
  refine (Ro.exIn_lt B (y := x) (s := (1 / 2 + 3 * h) * ρ) (by positivity) hη ((Metric.closedBall_subset_closedBall hs).trans s1) ?_).mono fun n hn => hn.le
  filter_upwards [hR.eventually_gt_atTop 0] with n hn z hz
  have h1 : 0 < h * (S.R n * ρ) := by positivity
  exact mem_ball_of_slab hz (k := 3 * h * (S.R n * ρ)) le_rfl (by linarith) (le_of_eq (by ring))

/-- **The rim over a class that isn't along the sides**, from the wave function alone. -/
theorem rimOther {b : ℝ} (hw : ExistsWave b) : RimOther b := rimOther_of (rimWindowPrice hw)

end

end E99Hoop.Block
