module

public import E99Hoop.Zigzag.CopySite
public import E99Hoop.Cut.CountTwo

@[expose] public section

/-!
# One copy of a window 2: the count (Lemma 6.4; Lean push HZIG)

`copyCount : CopyCount`. The piece `V` is the set of the points of the window in the column between two cuts, one in each collar. The motion of the lower side takes the lower half of the bad set, the
motion of the upper side the upper half, into the region `M` that `IsCut.count_two` counts, but for a strip of height `2(δ + ρ)` in the middle, which is counted twice, and two strips of width `ρ` at the
ends. So no tile is compared with a moved tile. `δ = 8√η`, `ρ = 4η`.

Used: `cutLemma`, `IsCut.count_two` (push HCUT), `Exchange.Mv.volume_highD` (push HEXCH), `Price.Ex_le_exIn` (push HPRICE).
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Zigzag

namespace Cp

noncomputable section

/-- Directions of lattices count modulo 60°, and any site may be the origin. -/
theorem recenter {θ β ε : ℝ} (o : ℝ²) (h : tiltDist θ β ≤ ε) : ∃ (x : ℝ) (o' : ℝ²), |x| ≤ ε ∧ ‖o'‖ ≤ 1 ∧ unitLattice θ o = unitLattice (β + x) o' := by
  obtain ⟨x, j, h1, h2⟩ := exists_offset θ β
  obtain ⟨s, hs, hd⟩ := unitLattice_cover θ o 0
  refine ⟨x, s, h2 ▸ h, by rwa [dist_comm, dist_zero_right] at hd, ?_⟩
  rw [← unitLattice_eq_of_mem hs, h1, unitLattice_add_int_mul]

theorem norm_le_frame (φ : ℝ) (u : ℝ²) : ‖u‖ ≤ |pos 0 φ u| + |lvl 0 φ u| := by
  have h1 := dist_sq_pos_lvl 0 φ u 0
  have e1 : pos 0 φ (0 : ℝ²) = 0 := by rw [pos, sub_self, inner_zero_left]
  have e2 : lvl 0 φ (0 : ℝ²) = 0 := by rw [lvl, sub_self, inner_zero_left]
  rw [e1, e2, sub_zero, sub_zero, dist_zero_right] at h1
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [h1, ← sq_abs (pos 0 φ u), ← sq_abs (lvl 0 φ u)]
  nlinarith [mul_nonneg (abs_nonneg (pos 0 φ u)) (abs_nonneg (lvl 0 φ u))]

/-- The region of the count: the column between the cuts, without the cells of the low sites of both. -/
def reg (Q Q' : Cut) (d : ℝ²) : Set ℝ² := {z | |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z ∧ Q.lv z ≤ -Q'.c + 10} \ (Q.lowD d ∪ Q'.lowD d)

theorem reg_swap {Q Q' : Cut} (h : Q.Faces Q') (d : ℝ²) : reg Q' Q d = reg Q Q' d := by
  ext z
  have h1 : |Q'.ps z| ≤ Q'.ℓ / 2 ↔ |Q.ps z| ≤ Q.ℓ / 2 := by rw [h.symm, h.ℓ]
  have h2 := h.lv z
  constructor
  · rintro ⟨⟨a, b, c⟩, hl⟩
    exact ⟨⟨h1.1 a, by linarith, by linarith⟩, fun h => hl (Or.symm h)⟩
  · rintro ⟨⟨a, b, c⟩, hl⟩
    exact ⟨⟨h1.2 a, by linarith, by linarith⟩, fun h => hl (Or.symm h)⟩

/-- The strips at the ends of the column. -/
def ends (Q : Cut) (ρ k : ℝ) : Set ℝ² := {z | (Q.ℓ / 2 ≤ |Q.ps z| ∧ |Q.ps z| ≤ Q.ℓ / 2 + ρ) ∧ |Q.lv z| ≤ 4 * k + 1}

theorem volume_ends (Q : Cut) {ρ k : ℝ} (hρ : 0 ≤ ρ) (hk : 0 ≤ k) : volume (ends Q ρ k) ≤ ENNReal.ofReal (2 * (ρ * (8 * k + 2))) := by
  have hsub : ends Q ρ k ⊆ {z | (Q.ℓ / 2 ≤ pos Q.z₀ Q.φ z ∧ pos Q.z₀ Q.φ z ≤ Q.ℓ / 2 + ρ) ∧ -(4 * k + 1) ≤ lvl Q.z₀ Q.φ z ∧ lvl Q.z₀ Q.φ z ≤ 4 * k + 1} ∪
      {z | (-(Q.ℓ / 2 + ρ) ≤ pos Q.z₀ Q.φ z ∧ pos Q.z₀ Q.φ z ≤ -(Q.ℓ / 2)) ∧ -(4 * k + 1) ≤ lvl Q.z₀ Q.φ z ∧ lvl Q.z₀ Q.φ z ≤ 4 * k + 1} := by
    rintro z ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨h5, h6⟩ := abs_le.1 h2
    rcases le_abs.1 h1 with h | h
    · exact Or.inl ⟨⟨h, h6⟩, abs_le.1 h3⟩
    · exact Or.inr ⟨⟨h5, by linarith⟩, abs_le.1 h3⟩
  have h0 : 0 ≤ ρ * (8 * k + 2) := by positivity
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [rect_area _ _ (by linarith) (by linarith), rect_area _ _ (by linarith) (by linarith), ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- **One half of the bad set**, moved into the region of the count. -/
theorem Side.half {Q Q' : Cut} {θ : ℝ} {q v : ℝ²} {V : Finset ℝ²} {δ ρ r : ℝ} (h : Side Q θ q v V δ ρ r) (hf : ∀ z, Q'.lv z = -Q.lv z) {d : ℝ²}
    (hd : Far θ d) {z : ℝ²} {k : ℝ} (hk0 : 0 ≤ k) (hr : Q.ℓ / 2 + 4 * k + 1 ≤ r) (hk : Q.c + 20 ≤ -k) (hk' : Q'.c + 20 ≤ -k) (ht : δ + ρ ≤ 1 / 2)
    (hz0 : |Q.ps (z - v)| ≤ Q.ℓ / 2) (hz1 : -(4 * k) ≤ Q.lv (z - v)) (hz2 : Q.lv (z - v) ≤ 0)
    (hbad : ∀ s ∈ unitLattice θ 0, Q.lv (s - v) ≤ -k → (∀ w ∈ V, 1 ≤ dist s (w + v)) → z - s ∉ cellD θ d) :
    Exchange.Blk.mo Q.o (Q.θ - θ) q z ∈ (reg Q Q' d ∩ {x | Q.lv x ≤ δ + ρ}) ∪ (ends Q ρ k ∪ Exchange.Mv.highD Q d) := by
  have hz : ‖z - v‖ ≤ Q.ℓ / 2 + 4 * k := by
    have h1 := norm_le_frame Q.φ (z - v)
    have h2 : |lvl 0 Q.φ (z - v)| ≤ 4 * k := by
      rw [← h.z₀]
      exact abs_le.2 ⟨hz1, hz2.trans (by linarith)⟩
    have h3 : |pos 0 Q.φ (z - v)| ≤ Q.ℓ / 2 := by
      rw [← h.z₀]
      exact hz0
    linarith
  obtain ⟨a, ha, hac, hga⟩ := h.key hd (z := z) (by linarith) (k := k) (by linarith [h.δ0]) hbad
  have hn := h.near z (by linarith)
  set g := Exchange.Blk.mo Q.o (Q.θ - θ) q z with hg
  set f := g - z - (δ • e (Q.φ + π / 2) - v) with hfd
  have hn1 : ‖e (Q.φ + π / 2)‖ = 1 := norm_e _
  have e1 : Q.lv g = Q.lv (z - v) + δ + inner ℝ f (e (Q.φ + π / 2)) := by
    have h1 : Q.lv g - Q.lv (z - v) = δ + inner ℝ f (e (Q.φ + π / 2)) := by
      change lvl Q.z₀ Q.φ _ - lvl Q.z₀ Q.φ _ = _
      rw [lvl_sub, show g - (z - v) = δ • e (Q.φ + π / 2) + f by rw [hfd]; abel, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn1]
      ring
    linarith
  have e2 : Q.ps g = Q.ps (z - v) + inner ℝ f (e Q.φ) := by
    have h1 : Q.ps g - Q.ps (z - v) = inner ℝ f (e Q.φ) := by
      change pos Q.z₀ Q.φ _ - pos Q.z₀ Q.φ _ = _
      have h3 : (inner ℝ (e (Q.φ + π / 2)) (e Q.φ) : ℝ) = 0 := by
        rw [inner_e_e, add_sub_cancel_left, Real.cos_pi_div_two]
      rw [pos_sub, show g - (z - v) = δ • e (Q.φ + π / 2) + f by rw [hfd]; abel, inner_add_left, real_inner_smul_left, h3, mul_zero, zero_add]
    linarith
  have h1 := abs_real_inner_le_norm f (e (Q.φ + π / 2))
  have h2 := abs_real_inner_le_norm f (e Q.φ)
  rw [norm_e, mul_one] at h1 h2
  have h1 := abs_le.1 (h1.trans hn)
  have h2 := h2.trans hn
  have hδ := h.δ0
  by_cases hlow : g ∈ Q.lowD d
  · exact Or.inr (Or.inr (Set.mem_biUnion (show a ∈ {a ∈ Q.lat | Q.c < Q.lv a} from ⟨ha, hac⟩) ⟨hga, hlow⟩))
  by_cases hp : |Q.ps g| ≤ Q.ℓ / 2
  · refine Or.inl ⟨⟨⟨hp, ?_, by linarith⟩, ?_⟩, show Q.lv g ≤ δ + ρ by linarith⟩
    · have h3 := Cut.dist_le_of_mem_D hga
      have h4 := Cut.lv_sub_le (Q := Q) a g
      rw [dist_comm] at h4
      linarith
    · rintro (h3 | h3)
      · exact hlow h3
      · have h4 := Cut.lv_le_of_mem_lowD h3
        rw [hf] at h4
        linarith
  · refine Or.inr (Or.inl ⟨⟨(not_le.1 hp).le, ?_⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩)
    rw [e2]
    exact (abs_add_le _ _).trans (by linarith)

/-- The side of a copy from the numbers of a window. -/
theorem mkSide {Q : Cut} {β x η ℓ δ : ℝ} {q v : ℝ²} {V : Finset ℝ²} (hz₀ : Q.z₀ = 0) (hθ : Q.θ = β + x) (hσ : Q.σ = η) (ho : ‖Q.o‖ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1 / 4096)
    (hℓ : 10 ≤ ℓ) (hx : |x| ≤ η / ℓ) (hδ : 0 ≤ δ) (hδ2 : δ ^ 2 = 64 * η) (hδ1 : δ ≤ 1 / 4) (hq : q ∈ latVec β)
    (hv : ‖v - (δ • e (Q.φ + π / 2) - Q.o) - q‖ ≤ η) (hV : ∀ w ∈ V, Q.Above w) : Side Q β q v V δ (4 * η) (2 * ℓ) := by
  have hxe : Q.θ - β = x := by rw [hθ]; ring
  have hℓ0 : 0 < ℓ := by linarith
  have h1 : η / ℓ ≤ η := div_le_self hη.le (by linarith)
  refine ⟨hz₀, by rw [hxe]; linarith, hq, fun z hz => ?_, hV, hδ, by linarith, ?_⟩
  · rw [hxe]
    refine (Exchange.Mv.norm_mo_sub_le _ _ _ _ _).trans ?_
    have h2 : Q.o - q - (δ • e (Q.φ + π / 2) - v) = v - (δ • e (Q.φ + π / 2) - Q.o) - q := by abel
    have h3 : ‖z - q‖ ≤ 3 * ℓ := by
      have h4 : z - q = (z - v) + ((v - (δ • e (Q.φ + π / 2) - Q.o) - q) + (δ • e (Q.φ + π / 2) - Q.o)) := by abel
      have h5 : ‖δ • e (Q.φ + π / 2) - Q.o‖ ≤ δ + 1 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_e, mul_one, Real.norm_of_nonneg hδ]
        linarith
      rw [h4]
      refine (norm_add_le _ _).trans ?_
      have h6 := norm_add_le (v - (δ • e (Q.φ + π / 2) - Q.o) - q) (δ • e (Q.φ + π / 2) - Q.o)
      linarith
    have h7 : |x| * ‖z - q‖ ≤ η / ℓ * (3 * ℓ) := mul_le_mul hx h3 (norm_nonneg _) (by positivity)
    have h8 : η / ℓ * (3 * ℓ) = 3 * η := by field_simp
    rw [h2]
    linarith
  · refine le_trans (pow_le_pow_left₀ (by rw [hσ]; linarith) ?_ 2) (room_six hη.le le_rfl (by linarith) hδ2)
    rw [hσ]
    linarith

end

end Cp

end Zigzag

end E99Hoop
