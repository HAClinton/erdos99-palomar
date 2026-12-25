module

public import E99Hoop.Zigzag.CopyMain
public import E99Hoop.Zigzag.Geom
public import E99Hoop.Zigzag.Moves
public import E99Hoop.Zigzag.Cheap
public import E99Hoop.Zigzag.Reduce
public import E99Hoop.Zigzag.SupplyTurn

@[expose] public section

/-!
# Sections 6.4 and 6.5, put together (Lean push HZIG)

Rows proposed (the registry holds the reviewed verdict): none of its own; (6.4), (6.5), (6.6) and Lemma 6.4 of the text.

* `zigzagWall' : ZigzagWall'`, `zigzagWall : ZigzagWall`: two windows whose normals, with weights, add up to `e_y` make a wall that carries the unit row. No hypothesis.
* `priceBounds`: (6.4), `b/2 ≤ φ ≤ C`, from `ExistsWave b`, `b > 0`.
* `sawtoothWall`: **Lemma 6.4** from `ExistsWave b`, `b > 0`.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Zigzag

noncomputable section

namespace Mn

/-- A direction far from the rows of two lattices and general for `Y`. -/
theorem exists_far (Y : Finset ℝ²) (θ θ' : ℝ) : ∃ d, Far θ d ∧ Far θ' d ∧ GenDir Y d := by
  have hpi := Real.pi_pos
  obtain ⟨α, h1, h2⟩ := exists_far_angle θ θ'
  have hc : ∀ v : ℝ², Continuous fun d : ℝ² => |cross d v| := fun v => by
    unfold cross
    fun_prop
  have hopen : ∀ θ : ℝ, IsOpen (⋂ k ∈ Finset.range 6, {d : ℝ² | ‖d‖ / 8 < |cross d (e (θ + (k : ℕ) * (π / 3)))|}) := fun θ =>
    isOpen_biInter_finset fun k _ => isOpen_lt (by fun_prop) (hc _)
  have hmem : ∀ θ : ℝ, π / 12 ≤ tiltDist α θ → e α ∈ ⋂ k ∈ Finset.range 6, {d : ℝ² | ‖d‖ / 8 < |cross d (e (θ + (k : ℕ) * (π / 3)))|} := by
    intro θ hθ
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro k _
    have h3 := tiltDist_le_sin θ α k
    have h4 : 2 / π * (π / 12) ≤ 2 / π * tiltDist α θ := by gcongr
    have h5 : 2 / π * (π / 12) = 1 / 6 := by field_simp; norm_num
    rw [norm_e]
    linarith
  obtain ⟨d, ⟨hd1, hd2⟩, hgen⟩ := exists_genDir Y ((hopen θ).inter (hopen θ')) ⟨e α, hmem _ h1, hmem _ h2⟩
  have hn : 0 < ‖d‖ := by
    have h3 := Set.mem_iInter₂.1 hd1 0 (by simp)
    rw [Set.mem_ofPred_eq] at h3
    by_contra h4
    have h5 : d = 0 := norm_le_zero_iff.1 (not_lt.1 h4)
    rw [h5] at h3
    simp [cross] at h3
  have far : ∀ θ : ℝ, d ∈ ⋂ k ∈ Finset.range 6, {d : ℝ² | ‖d‖ / 8 < |cross d (e (θ + (k : ℕ) * (π / 3)))|} → Far θ (‖d‖⁻¹ • d) := by
    intro θ hP
    refine ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'], fun k => ?_⟩
    have h3 := Set.mem_iInter₂.1 hP (k % 6) (Finset.mem_range.2 (Nat.mod_lt _ (by norm_num)))
    rw [Set.mem_ofPred_eq] at h3
    have h4 : e (θ + ((k % 6 : ℕ) : ℝ) * (π / 3)) = e (θ + k * (π / 3)) := by
      rw [← e_add_int_two_pi (θ + ((k % 6 : ℕ) : ℝ) * (π / 3)) ((k / 6 : ℕ) : ℤ)]
      congr 1
      have h5 : ((k % 6 : ℕ) : ℝ) + 6 * ((k / 6 : ℕ) : ℝ) = k := by exact_mod_cast Nat.mod_add_div k 6
      rw [← h5, Int.cast_natCast]
      ring
    rw [h4] at h3
    rw [cross_smul_left, abs_mul, abs_of_pos (inv_pos.2 hn), ← div_eq_inv_mul, le_div_iff₀ hn]
    linarith
  refine ⟨‖d‖⁻¹ • d, far θ hd1, far θ' hd2, fun p hp q hq hne h0 => hgen p hp q hq hne ?_⟩
  rw [cross_smul_left] at h0
  exact (mul_eq_zero.1 h0).resolve_left (inv_pos.2 hn).ne'

/-- The two triangles of the cell of direction 0 are no higher than `√3/2`. -/
theorem cellD_low (d : ℝ²) : ∀ z ∈ cellD 0 d, |z 1| ≤ √3 / 2 := by
  have h3 : 0 ≤ √3 / 2 := by positivity
  have hv : ∀ k : ℕ, |e (0 + k * (π / 3)) 1| ≤ √3 / 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases Nat.lt_or_ge k 3 with hk | hk
      · interval_cases k
        · simpa using h3
        · simp [abs_of_nonneg h3]
        · have h1 := e_step 0 0
          simp only [zero_add, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul] at h1
          rw [zero_add, h1]
          simp [abs_of_nonneg h3]
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [add_comm 3 n, e_opp, PiLp.neg_apply, abs_neg]
        exact ih n (by omega)
  intro z hz
  obtain ⟨k, -, hz⟩ := Cut.mem_D.1 hz
  have hc : Convex ℝ {z : ℝ² | |z 1| ≤ √3 / 2} := by
    intro x hx y hy s t hs ht hst
    rw [Set.mem_ofPred_eq, abs_le] at hx hy ⊢
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
  refine convexHull_min ?_ hc hz
  rintro x (rfl | rfl | rfl)
  · simpa using h3
  · simpa [nbr] using hv k
  · have := hv (k + 1)
    simpa [nbr] using this

/-- What one window contributes. -/
theorem side_cost {C C' w ℓ k s : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') (hℓ : 0 < ℓ) (h1 : 1 ≤ s * ℓ) (hk : k ≤ s * ℓ) :
    (w + C * (s * ℓ + 1) + C' * k) / ℓ ≤ w / ℓ + (2 * C + C') * s := by
  rw [div_le_iff₀ hℓ, add_mul, div_mul_cancel₀ _ hℓ.ne']
  nlinarith [mul_le_mul_of_nonneg_left h1 hC, mul_le_mul_of_nonneg_left hk hC']

end Mn

/-- **Lemma 6.4 in its finite form**: two windows whose normals, with weights, add up to `e_y` make a wall that carries the unit row and costs at most the weighted sum of their excesses per unit of
length, up to `C√η`. -/
theorem zigzagWall' : ZigzagWall' := by
  classical
  intro M
  obtain ⟨η₁, hη₁, L, C, hC, hcopy⟩ := copyCount
  obtain ⟨C', hC', hgeom⟩ := sawGeom'
  refine ⟨min η₁ 1, lt_min hη₁ one_pos, (2 * C + C') * M, fun τ₀ hτ₀ η hη hη1 => ?_⟩
  obtain ⟨R, hR, r, hr, hmov⟩ := moves τ₀ hτ₀ η hη
  have hsη : 0 < √η := Real.sqrt_pos.2 hη
  refine ⟨max (max L (R + 10)) (1 / √η), r, hr, ?_⟩
  intro τ h Y Y' 𝒯 𝒯' φ φ' ℓ ℓ' lam lam' hτ hh hhη hℓ hℓ' hL hL' hW hW' hl hl' hM hsum
  have hη2 : η ≤ η₁ := hη1.trans (min_le_left _ _)
  have hη3 : η ≤ 1 := hη1.trans (min_le_right _ _)
  have hs1 : √η ≤ 1 := Real.sqrt_le_one.2 hη3
  have hηs : η ≤ √η := by nlinarith [Real.sq_sqrt hη.le]
  obtain ⟨V, x, y, hV, hVm, hVb⟩ := hcopy Y 𝒯 φ ℓ h η τ hh hhη hη2 hℓ (((le_max_left _ _).trans (le_max_left _ _)).trans hL) hW
  obtain ⟨V', x', y', hV', hVm', hVb'⟩ := hcopy Y' 𝒯' φ' ℓ' h η τ hh hhη hη2 hℓ' (((le_max_left _ _).trans (le_max_left _ _)).trans hL') hW'
  obtain ⟨d, hd0, hdτ, hgen⟩ := Mn.exists_far (Y ∪ Y') 0 τ
  have hgY : GenDir Y d := fun p hp q hq => hgen p (Finset.mem_union_left _ hp) q (Finset.mem_union_left _ hq)
  have hgY' : GenDir Y' d := fun p hp q hq => hgen p (Finset.mem_union_right _ hp) q (Finset.mem_union_right _ hq)
  -- a move near every place
  have hnear : ∀ x y c : ℝ², ∃ v, dist v c ≤ R ∧ ((∃ p ∈ latVec 0, ‖v - x - p‖ ≤ η) ∧ ∃ q ∈ latVec τ, ‖v - y - q‖ ≤ η) := by
    intro x y c
    obtain ⟨v, hv, ⟨p, hp, h1⟩, q, hq, h2⟩ := hmov τ hτ (x - c) (y - c)
    refine ⟨v + c, by rwa [dist_eq_norm, add_sub_cancel_right], ⟨p, hp, ?_⟩, q, hq, ?_⟩
    · rwa [show v + c - x - p = v - (x - c) - p by abel]
    · rwa [show v + c - y - q = v - (y - c) - q by abel]
  have hex : ∀ {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} {φ ℓ : ℝ}, 0 ≤ ℓ → IsWindow Y 𝒯 φ ℓ h η τ → 0 ≤ windowEx 𝒯 φ ℓ h := by
    intro Y 𝒯 φ ℓ hℓ hW
    refine Finset.sum_nonneg fun T hT => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hT
    exact (hW.clean.1 T h1 ⟨_, Cut.centroid_mem (hW.del.triple T h1).2.1, Price.slab_mono (by linarith) (by linarith) (by linarith) h2⟩).exF_nonneg
  have hP : Piece τ (cellD 0 d) (cellD τ d) φ ℓ (h * ℓ) R (windowEx 𝒯 φ ℓ h + C * (√η * ℓ + 1)) V
      fun v => (∃ p ∈ latVec 0, ‖v - x - p‖ ≤ η) ∧ ∃ q ∈ latVec τ, ‖v - y - q‖ ≤ η :=
    ⟨hW.sep.mono (by exact_mod_cast hV), fun p hp => ⟨(hVm p hp).1, by linarith [(hVm p hp).2]⟩, hnear x y, fun v hv => hVb d hd0 hdτ hgY v hv.1 hv.2⟩
  have hP' : Piece τ (cellD 0 d) (cellD τ d) φ' ℓ' (h * ℓ') R (windowEx 𝒯' φ' ℓ' h + C * (√η * ℓ' + 1)) V'
      fun v => (∃ p ∈ latVec 0, ‖v - x' - p‖ ≤ η) ∧ ∃ q ∈ latVec τ, ‖v - y' - q‖ ≤ η :=
    ⟨hW'.sep.mono (by exact_mod_cast hV'), fun p hp => ⟨(hVm' p hp).1, by linarith [(hVm' p hp).2]⟩, hnear x' y', fun v hv => hVb' d hd0 hdτ hgY' v hv.1 hv.2⟩
  have hA : 0 ≤ windowEx 𝒯 φ ℓ h + C * (√η * ℓ + 1) := add_nonneg (hex (by linarith) hW) (by positivity)
  have hA' : 0 ≤ windowEx 𝒯' φ' ℓ' h + C * (√η * ℓ' + 1) := add_nonneg (hex (by linarith) hW') (by positivity)
  have hfin := hgeom τ (cellD 0 d) (cellD τ d) φ φ' ℓ ℓ' (h * ℓ) (h * ℓ') R _ _ lam lam' V V' _ _ (Cp.far_tile hd0) (Mn.cellD_low d) (Cp.far_tile hdτ) hℓ hℓ' hR
    (((le_max_right _ _).trans (le_max_left _ _)).trans hL) (((le_max_right _ _).trans (le_max_left _ _)).trans hL') hA hA' hP hP'
    (fun p hp => (hVm p hp).2) (fun p hp => (hVm' p hp).2) hl hl' hsum
  -- the numbers
  have hnum : ∀ {ℓ : ℝ}, 1 ≤ ℓ → max (max L (R + 10)) (1 / √η) ≤ h * ℓ → 1 ≤ √η * ℓ ∧ h * ℓ ≤ √η * ℓ := by
    intro ℓ hℓ hL
    have h1 : 1 / √η ≤ h * ℓ := (le_max_right _ _).trans hL
    have h2 : h * ℓ ≤ ℓ := by nlinarith
    refine ⟨?_, mul_le_mul_of_nonneg_right (hhη.trans hηs) (by linarith)⟩
    have h3 := (div_le_iff₀ hsη).1 (h1.trans h2)
    linarith
  obtain ⟨n1, n2⟩ := hnum hℓ hL
  obtain ⟨n1', n2'⟩ := hnum hℓ' hL'
  have g1 := mul_le_mul_of_nonneg_left (Mn.side_cost (w := windowEx 𝒯 φ ℓ h) hC hC' (by linarith) n1 n2) hl
  have g2 := mul_le_mul_of_nonneg_left (Mn.side_cost (w := windowEx 𝒯' φ' ℓ' h) hC hC' (by linarith) n1' n2') hl'
  have g3 : (lam + lam') * ((2 * C + C') * √η) ≤ M * ((2 * C + C') * √η) := mul_le_mul_of_nonneg_right hM (by positivity)
  linarith

/-- `ZigzagWall` of `Interfaces/Prices`. -/
theorem zigzagWall : ZigzagWall := zigzagWall'.zigzagWall

/-- **(6.4)**: `b/2 ≤ φ ≤ C`. -/
theorem priceBounds {b : ℝ} (hb : 0 < b) (hw : ExistsWave b) : PriceBounds b := by
  refine priceBounds_of hb (windowLower hw) ?_
  obtain ⟨C, L, hC, h⟩ := cheapWindow
  exact ⟨C, L, hC, fun α ℓ h' η t h0 _ => h α ℓ h' η t h0⟩

/-- **Lemma 6.4.** -/
theorem sawtoothWall {b : ℝ} (hb : 0 < b) (hw : ExistsWave b) : SawtoothWall := sawtoothWall_of hb zigzagWall' (priceBounds hb hw)

end

end Zigzag

end E99Hoop
