module

public import E99Hoop.Rim.Slab
public import E99Hoop.Rim.FlatGeom
public import E99Hoop.Wall.Main
public import E99Hoop.Wall.CertAssembly
public import E99Hoop.Interfaces.WEven

@[expose] public section

/-!
# Lemma 6.2 for a flat run of the rim (Lean push HFLAT, helper C)

**`flatRun : FlatRun`**, with nothing assumed: a run of the rim that stays within `η` of its chord, over a lattice of direction `β - τ`, costs at least `w(τ)` a side, up to
`C (h + √η)`. The rectangle of `flatSlab : FlatSlab` (`Rim/Slab.lean`) is laid under the chord, shorter than it by `18 hN + 86`; `Rim/FlatGeom.lean` shows that it lies in the column of
the run at the right depths. The tilt in the frame of the chord is `-τ`, and `w` is even (`w_neg`).

Used: `flatSlab` (helpers A, B), `Rim/FlatGeom.lean`, `wallBasics_holds` (push HWALL), `GoodTilt.neg`, `GoodTilt.add_int` (`Wall/CertAssembly.lean`), `w_neg` (`Interfaces/WEven.lean`),
`w_add_int`, `exists_offset` (`Interfaces/WallFacts.lean`), `Exchange.RimBlock.exists_diam` (push HEXCH).
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Rim

namespace Fr

noncomputable section

theorem w_le_half (τ : ℝ) : w τ ≤ 1 / 2 := by
  have h2 := (wallBasics_holds.2 τ).2
  have h3 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  linarith

/-- The errors of the rectangle against those of the run. -/
theorem final_sum {W N ℓ E Cs s h M X L : ℝ} (hW1 : W ≤ 1 / 2) (hCs : 0 ≤ Cs) (hs : 0 ≤ s) (hN : 0 ≤ N) (hhN : 110 ≤ h * N)
    (hℓ : ℓ ≤ N) (hNℓ : N - ℓ ≤ 8 * (s * N) + 18 * (h * N) + 86) (hM : M ≤ 2 * (s * N)) (hX : X ≤ 2 * (h * N)) (hL : L ≤ 2)
    (hE : W * ℓ ≤ E + Cs * (s * ℓ + M + X + L + 1)) : (W - (3 * Cs + 50) * (h + s)) * N ≤ E := by
  have h1 : s * ℓ ≤ s * N := mul_le_mul_of_nonneg_left hℓ hs
  have h2 : Cs * (s * ℓ + M + X + L + 1) ≤ Cs * (3 * (s * N) + 3 * (h * N)) := mul_le_mul_of_nonneg_left (by linarith) hCs
  have h3 : W * (N - ℓ) ≤ 1 / 2 * (8 * (s * N) + 18 * (h * N) + 86) := mul_le_mul hW1 hNℓ (by linarith) (by norm_num)
  have h4 : 0 ≤ s * N := mul_nonneg hs hN
  have h5 : (W - (3 * Cs + 50) * (h + s)) * N = W * ℓ + W * (N - ℓ) - Cs * (3 * (s * N) + 3 * (h * N)) - 50 * (h * N) - 50 * (s * N) := by ring
  rw [h5]
  linarith

/-- The tilt in the frame of the chord. -/
theorem exists_frame_tilt {τ τ₀ r : ℝ} (hτ : GoodTilt τ) (h : tiltDist τ τ₀ ≤ r) :
    ∃ τ' : ℝ, GoodTilt τ' ∧ |τ' - -τ₀| ≤ r ∧ w τ' = w τ ∧ ∃ k : ℤ, τ' = -τ + k * (π / 3) := by
  obtain ⟨x, k, h1, h2⟩ := exists_offset τ τ₀
  refine ⟨-τ + k * (π / 3), hτ.neg.add_int k, ?_, by rw [w_add_int, w_neg], k, rfl⟩
  rw [show -τ + k * (π / 3) - -τ₀ = -x by rw [h1]; ring, abs_neg, ← h2]
  exact h

theorem frame_dist {τ β θ τ' : ℝ} (m k : ℤ) (hk : τ' = -τ + k * (π / 3)) : tiltDist (θ - (β + m * (2 * π) - π)) τ' = tiltDist θ (β - τ) := by
  have h1 : θ - (β + m * (2 * π) - π) = (θ - β) + ((3 - 6 * m : ℤ) : ℝ) * (π / 3) := by
    push_cast
    ring
  rw [h1, tiltDist_add_int, hk, tiltDist_comm, tiltDist_add_int]
  rw [tiltDist, tiltDist, ← norm_neg, ← AddCircle.coe_neg]
  congr 2
  ring

variable {A : Finset ℝ²} {H : RimData A} {a : ℤ} {N : ℕ} {β d η : ℝ}

/-- The cost of a run is nonnegative. -/
theorem cost_nonneg (H : RimData A) (h : ℝ) (a : ℤ) (N : ℕ) : 0 ≤ H.cost h a N := exIn_nonneg' H.adm _

/-- **Lemma 6.2 for one flat run**, from the rectangle under its chord. -/
theorem cost_of_slab (F : Flat H a N β d η) {h Cs τ' θ w₀ : ℝ} {p : ℝ²} (hCs : 0 ≤ Cs) (hh0 : 0 < h) (hh : h ≤ 1 / 100) (hhN : 110 ≤ h * N)
    (hw1 : w₀ ≤ 1 / 2)
    (hfit : Fits (unitLattice θ p) (A : Set ℝ²) (H.band a N (h * N) (2 * h * N) ∩ H.ends a N) η (η * h * (N : ℝ) ^ 2))
    (hang : tiltDist (θ - (β - π)) τ' ≤ 10 * η / N)
    (hS : ∀ (ℓ ca cb m : ℝ) (n : ℕ), (N : ℝ) / 2 ≤ ℓ → 1 ≤ ℓ → ca + 100 ≤ cb → cb ≤ -1 → -ca ≤ ℓ / 4 → 0 ≤ m →
      (∀ z ∈ hull A, |pos (mid H a β d) (β - π) z| ≤ ℓ / 2 + 10 → lvl (mid H a β d) (β - π) z ≤ η) →
      slab (mid H a β d) (β - π) (ℓ / 2 + 10) ca (-η) ⊆ hull A →
      Fits (unitLattice θ p) (A : Set ℝ²) (slab (mid H a β d) (β - π) (ℓ / 2 + 10) ca cb) η m →
      (n : ℝ) ≤ ℓ - 1 → ℓ < d → tiltDist (θ - (β - π)) τ' ≤ 10 * η / ℓ →
      w₀ * ℓ ≤ exIn H.tri (slab (mid H a β d) (β - π) (ℓ / 2) ca η) + Cs * (√η * ℓ + m / (cb - ca) + -ca + |ℓ - n| + 1)) :
    (w₀ - (3 * Cs + 50) * (h + √η)) * N ≤ H.cost h a N := by
  have hη0 := F.η0
  have hη1 := F.η1
  obtain ⟨d1, d2⟩ := F.d_bounds
  have hN0 : (0 : ℝ) < N := by exact_mod_cast F.N1
  have hhN2 : h * N ≤ N / 100 := by
    have := mul_le_mul_of_nonneg_right hh hN0.le
    linarith
  have hsq : η ≤ √η := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hs0 : 0 ≤ √η := Real.sqrt_nonneg _
  have hη2 : η ^ 2 ≤ η := by nlinarith
  have hηN : η * N ≤ √η * N := mul_le_mul_of_nonneg_right hsq hN0.le
  have hηN2 : η ^ 2 * N ≤ √η * N := mul_le_mul_of_nonneg_right (hη2.trans hsq) hN0.le
  have hηN3 : η ^ 2 * N ≤ 1 / 1000 * N := mul_le_mul_of_nonneg_right (hη2.trans hη1) hN0.le
  set G := 3 * (h * N) + 1 with hG
  have hG0 : 0 ≤ G := by linarith
  set ℓ := d - 6 * G - 80 with hℓ
  have hℓ1 : N - ℓ ≤ 8 * (√η * N) + 18 * (h * N) + 86 := by linarith
  have hℓ2 : (N : ℝ) / 2 ≤ ℓ := by linarith
  set ca := -(2 * (h * N) - 1) with hca
  set cb := -(h * N + 1) with hcb
  have hm : 0 ≤ η * h * (N : ℝ) ^ 2 := by positivity
  -- the rectangle lies in the column, at the depths of the strip
  have hsub : slab (mid H a β d) (β - π) (ℓ / 2 + 10) ca cb ⊆ H.band a N (h * N) (2 * h * N) ∩ H.ends a N := by
    intro z hz
    obtain ⟨z1, z2, z3⟩ := mem_slab.1 hz
    have hz1 : |pos (mid H a β d) (β - π) z| ≤ d / 2 - G - 30 := by linarith
    have hz2 : z ∈ hull A := F.mem_hull hG0 (by linarith) (by linarith) (by linarith)
    have hz3 := F.depth_le hz2 (by linarith)
    have hz4 := F.le_depth hG0 (by linarith) (by linarith)
    exact ⟨⟨hz2, F.sector hG0 (by linarith) (by linarith) hz1, by linarith, by linarith⟩, F.ends hG0 (by linarith) (by linarith) hz1⟩
  have hn1 : ((⌊ℓ - 1⌋₊ : ℕ) : ℝ) ≤ ℓ - 1 := Nat.floor_le (by linarith)
  have hn2 : ℓ - 1 < (⌊ℓ - 1⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one _
  have key := hS ℓ ca cb (η * h * (N : ℝ) ^ 2) ⌊ℓ - 1⌋₊ hℓ2 (by linarith) (by linarith) (by linarith) (by linarith) hm
    (fun z hz h1 => F.lvl_le hz (by linarith))
    (fun z hz => by
      obtain ⟨z1, z2, z3⟩ := mem_slab.1 hz
      exact F.mem_hull hG0 (by linarith) (by linarith) (by linarith))
    (hfit.mono hsub le_rfl le_rfl) hn1 (by linarith) (hang.trans (div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)))
  have hcost : exIn H.tri (slab (mid H a β d) (β - π) (ℓ / 2) ca η) ≤ H.cost h a N := by
    refine exIn_mono' H.del H.adm fun z hz hzs => ?_
    obtain ⟨z1, z2, z3⟩ := mem_slab.1 hzs
    have hz3 := F.depth_le hz (by linarith)
    exact ⟨hz, F.sector hG0 (by linarith) z3 (by linarith), depth_nonneg z, by linarith⟩
  refine final_sum (M := η * h * (N : ℝ) ^ 2 / (cb - ca)) (X := -ca) (L := |ℓ - (⌊ℓ - 1⌋₊ : ℕ)|) hw1 hCs hs0 hN0.le hhN (by linarith) hℓ1 ?_ (by linarith) ?_
    (key.trans (by linarith))
  · rw [div_le_iff₀ (by linarith)]
    have h1 : 0 ≤ η * N * (h * N - 4) := mul_nonneg (by positivity) (by linarith)
    have h2 : 2 * (η * N) * (cb - ca) ≤ 2 * (√η * N) * (cb - ca) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    refine le_trans ?_ h2
    rw [hca, hcb]
    nlinarith
  · rw [abs_le]
    constructor <;> linarith

end

end Fr

open Fr in
/-- **Lemma 6.2**: a flat run of the rim costs at least `w(τ)` a side, up to `C (h + √η)`. -/
theorem flatRun : FlatRun := by
  classical
  obtain ⟨Cs, hCs, ηs, hηs, hS⟩ := flatSlab
  obtain ⟨D₀, -, hD₀⟩ := Exchange.RimBlock.exists_diam (κ := 1 / 100) (by norm_num)
  refine ⟨3 * Cs + 50, min ηs (1 / 1000), lt_min hηs (by norm_num), fun τ₀ hτ₀ η hη0 hη => ?_⟩
  obtain ⟨r, hr, Rs, hR⟩ := hS (-τ₀) hτ₀.neg η hη0 (hη.trans (min_le_left _ _))
  refine ⟨r / 2, by linarith, max (max 1 D₀) (2 * Rs), ?_⟩
  intro A H a N h β d τ θ p hN hND hh0 hh hhN hd hchord hlev hfit hτ hττ₀ hθ
  have hN1 : (1 : ℝ) ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2 : D₀ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN3 : 2 * Rs ≤ N := (le_max_right _ _).trans hN
  have hη1 : η ≤ 1 / 1000 := hη.trans (min_le_right _ _)
  have w1 := w_le_half τ
  rcases le_or_gt h (1 / 100) with hh1 | hh1
  · obtain ⟨m, F⟩ := exists_dir H hη0 hη1 hd (by exact_mod_cast hN1) hND hchord hlev (hD₀ _ (by linarith))
    obtain ⟨τ', t1, t2, t3, k, t4⟩ := exists_frame_tilt hτ (hττ₀.trans (by linarith : 2 * (r / 2) ≤ r))
    refine cost_of_slab F (τ' := τ') hCs hh0 hh1 hhN w1 hfit (by rw [frame_dist m k t4]; exact hθ) ?_
    intro ℓ ca cb M n l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12
    rw [← t3]
    exact hR A H.tri _ _ ℓ ca cb M θ τ' p n H.hoop.sep H.del H.adm (by linarith) l2 l3 l4 l5 l6 l7 l8 l9 (F.count l11 l10) t1 t2 l12
  · refine le_trans ?_ (cost_nonneg H h a N)
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (by linarith)
    have h1 : (3 * Cs + 50) * (1 / 100) ≤ (3 * Cs + 50) * (h + √η) := mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg η]) (by linarith)
    linarith

end Rim

end E99Hoop
