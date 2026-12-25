module

public import E99Hoop.Slim.S12.Statements
public import E99Hoop.Zigzag.Lower
public import E99Hoop.Box.BoxLimitMain

@[expose] public section

/-!
# `cStar ≥ b` and `EAt30` from finite windows
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Slim.S12

namespace St

theorem fits {L U V : Set ℝ²} {Y : Finset ℝ²} (h : ∀ y ∈ V, y ∈ Y ↔ y ∈ L) (hU : U ⊆ V) {σ m : ℝ} (hσ : 0 ≤ σ) (hm : 0 ≤ m) : Fits L Y U σ m :=
  ⟨∅, ∅, by simpa, by simpa, fun y hy _ => ⟨y, (h y (hU hy.2)).1 hy.1, by simpa⟩, fun y hy _ => ⟨y, (h y (hU hy.2)).2 hy.1, by simpa⟩⟩

end St

/-- **`cStar ≥ b`** from the wave bound: a wall that carries the row gives windows between two lattices at 30°. -/
theorem cStarFloor_of (h : WallWindow) {b : ℝ} (_ : 0 < b) (hw : ExistsWave b) : CStarFloor b := by
  obtain ⟨σ₀, hσ₀, C, hW⟩ := Zigzag.windowLower hw
  refine le_csInf (rimCosts_nonempty _) ?_
  rintro c ⟨o, X, hr, hX⟩
  by_contra hlt
  obtain ⟨d, hd, rfl⟩ : ∃ d > 0, b = c + d := ⟨b - c, by linarith, by ring⟩
  have hC := abs_nonneg C
  have ht : 0 < tiltDist 0 (π / 6) := by linarith [add_zero (π / 6) ▸ Box.Cl.tiltDist_thirty (x := 0) (by norm_num)]
  set A := 1 / tiltDist 0 (π / 6) with hA
  have hA0 : 0 < A := by positivity
  set κ := min (1 / 8) (d / (4 * (|C| + 1))) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκC : |C| * κ ≤ d / 4 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (1 / 8) (d / (4 * (|C| + 1)))) (by linarith : 0 ≤ |C| + 1)
    rw [show (|C| + 1) * (d / (4 * (|C| + 1))) = d / 4 by field_simp] at h1
    linarith
  obtain ⟨Y, 𝒯, z₀, ℓ, hM, hℓ, hs, hD, hcl, hup, hlow, -, hex⟩ :=
    h (π / 6) c o X hr hX (d / 4) κ (4 * κ) (100 / κ + 2 * (|C| * (A + 1) + 1) / d) (by linarith) hκ0 (by linarith)
  have hM1 : 100 ≤ κ * ℓ := by
    rw [← div_le_iff₀' hκ0]
    exact (le_add_of_nonneg_right (by positivity)).trans hM
  have hM2 : 2 * (|C| * (A + 1) + 1) ≤ d * ℓ := by
    rw [← div_le_iff₀' hd]
    exact (le_add_of_nonneg_left (by positivity)).trans hM
  have key := hW Y 𝒯 hs hD z₀ 0 ℓ κ 0 0 0 (π / 6) 0 o hℓ hκ0 (min_le_left _ _) hM1 le_rfl hσ₀.le le_rfl ht hcl
    (St.fits hup (Price.slab_mono le_rfl le_rfl (by linarith)) le_rfl le_rfl) (St.fits hlow (Price.slab_mono le_rfl (by linarith) le_rfl) le_rfl le_rfl)
  rw [← hA, zero_mul, zero_div] at key
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : 0 ≤ A + 0 + 0 + κ * ℓ + 1)
  have h2 := mul_le_mul_of_nonneg_right hκC (by linarith : 0 ≤ ℓ)
  nlinarith

/-- **Near 30° the rim structures cost nearly `cStar`**: the window of a wall is a good box. -/
theorem eAt30_of (h : WallWindow) {b : ℝ} (hb : 0 < b) (hB : BoxPrice b) : EAt30 := by
  classical
  intro ε hε
  obtain ⟨c₁, hc₁, hB⟩ := hB
  obtain ⟨η, hη, hB⟩ := hB (1 / 100) (by norm_num) le_rfl (min ε (1 / 200)) (by positivity) ((min_le_right _ _).trans_lt (by norm_num))
  obtain ⟨N₀, x₀, hx₀, hB⟩ := hB η hη le_rfl
  refine ⟨x₀, hx₀, fun x hx => le_csInf (rimCosts_nonempty _) ?_⟩
  rintro c ⟨o, X, hr, hX⟩
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨Y, 𝒯, z₀, ℓ, hM, hℓ, hs, hD, hcl, hup, hlow, h0, hex⟩ := h (π / 6 + x) c o X hr hX δ (1 / 100) (1 / 50) N₀ hδ (by norm_num) (by norm_num)
  obtain ⟨a, ha⟩ : ∃ a, a = z₀ + !₂[-(ℓ / 2), -(ℓ / 50)] := ⟨_, rfl⟩
  have mem : ∀ {z : ℝ²} {y₁ y₂ : ℝ}, z ∈ boxPart a 0 ℓ y₁ y₂ ↔
      (-(ℓ / 2) ≤ pos z₀ 0 z ∧ pos z₀ 0 z < ℓ / 2) ∧ y₁ ≤ lvl z₀ 0 z + ℓ / 50 ∧ lvl z₀ 0 z + ℓ / 50 < y₂ := by
    intro z y₁ y₂
    have e1 : (inner ℝ (z - a) (e 0) : ℝ) = pos z₀ 0 z + ℓ / 2 := by simp [ha, Price.pos_eq, inner_eq]; ring
    have e2 : (inner ℝ (z - a) (e (0 + π / 2)) : ℝ) = lvl z₀ 0 z + ℓ / 50 := by simp [ha, Price.lvl_eq, inner_eq]; ring
    simp only [boxPart, Set.mem_ofPred_eq, e1, e2, ← and_assoc, neg_le_iff_add_nonneg, ← lt_sub_iff_add_lt, sub_half]
  have sub : ∀ {l d c y₁ y₂ : ℝ}, ℓ / 2 ≤ l → d ≤ y₁ - ℓ / 50 → y₂ - ℓ / 50 ≤ c → boxPart a 0 ℓ y₁ y₂ ⊆ slab z₀ 0 l d c := fun h1 h2 h3 z hz => by
    obtain ⟨⟨h4, h5⟩, h6, h7⟩ := mem.1 hz
    exact mem_slab.2 ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have zero : ∀ y₁ y₂ : ℝ, 0 ≤ y₁ → y₂ ≤ ℓ / 25 → (y₂ ≤ ℓ / 100 ∨ 3 * ℓ / 100 ≤ y₁) → exIn 𝒯 (boxPart a 0 ℓ y₁ y₂) ≤ 1 / 100 * b / 16 * ℓ := fun y₁ y₂ h1 h2 h3 => by
    refine (Finset.sum_eq_zero fun T hT => ?_).trans_le (by positivity)
    obtain ⟨hT, hc⟩ := Finset.mem_filter.1 hT
    obtain ⟨-, h6, h7⟩ := mem.1 hc
    refine h0 T hT (sub le_rfl (by linarith) (by linarith) hc) (le_abs'.2 (h3.imp (fun h => ?_) fun h => ?_)) <;> linarith
  have thick : Metric.cthickening 10 (boxPart a 0 ℓ 0 (ℓ / 25)) ⊆ slab z₀ 0 (ℓ / 2 + 10) (-(1 / 50 * ℓ) - 10) (1 / 50 * ℓ + 10) := by
    intro z hz
    have near : ∀ r > 0, |pos z₀ 0 z| ≤ ℓ / 2 + 10 + r ∧ |lvl z₀ 0 z| ≤ 1 / 50 * ℓ + 10 + r := fun r hr => by
      obtain ⟨y, hy, hd⟩ := Set.mem_iUnion₂.1 (Metric.cthickening_subset_iUnion_closedBall_of_lt _ (by linarith : 0 < 10 + r) (by linarith) hz)
      obtain ⟨⟨h4, h5⟩, h6, h7⟩ := mem.1 hy
      have h8 := abs_le.1 ((abs_pos_sub_le z₀ 0 z y).trans (Metric.mem_closedBall.1 hd))
      have h9 := abs_le.1 ((abs_lvl_sub_le z₀ 0 z y).trans (Metric.mem_closedBall.1 hd))
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    have h2 := abs_le.1 (le_of_forall_pos_le_add fun r hr => (near r hr).2)
    exact mem_slab.2 ⟨le_of_forall_pos_le_add fun r hr => (near r hr).1, by linarith, h2.2⟩
  have hm : 0 ≤ c₁ * (1 / 100) * η * (1 / 100) ^ 2 * ℓ ^ 2 := by positivity
  have key := hB Y 𝒯 a 0 ℓ (ℓ / 25) x hs hD hℓ hM hx
    { low := by linarith
      high := by linarith
      clean := hcl.hp_mono thick
      exTop := zero _ _ (by linarith) le_rfl (Or.inr (by linarith))
      exBot := zero _ _ le_rfl (by linarith) (Or.inl (by linarith))
      top := ⟨0, 0, by rw [tiltDist_self]; positivity, St.fits hup (sub (by linarith) (by linarith) (by linarith)) (by positivity) hm⟩
      bot := ⟨π / 6 + x, o, by rw [zero_add, tiltDist_self]; positivity, St.fits hlow (sub (by linarith) (by linarith) (by linarith)) (by positivity) hm⟩ }
  have h1 := exIn_mono (𝒯 := 𝒯) (sub (l := ℓ / 2) (d := -(1 / 50 * ℓ)) (c := 1 / 50 * ℓ) (y₁ := 0) (y₂ := ℓ / 25) le_rfl (by linarith) (by linarith))
    fun T hT hc => (hcl.1 T hT ⟨_, Price.centroid_mem_hull (hD.triple T hT).2.1, Price.slab_mono (by linarith) (by linarith) (by linarith) hc⟩).exF_nonneg
  have h2 := lt_of_mul_lt_mul_right (key.trans_le (h1.trans hex)) (by linarith)
  linarith [min_le_left ε (1 / 200)]

end E99Hoop.Slim.S12
