module

public import E99Hoop.Cut.Main
public import E99Hoop.Cut.CountTwo
public import E99Hoop.Interfaces.WallFacts

@[expose] public section

/-!
# The cut 9: skew directions, and an example (Lean push HCUT)

- **`exists_skew_two`**: for two unit lattices, and any finite set `Y`, there is a direction that is skew to both (all twelve unit vectors have cross products of modulus
  at least 1/10 with it) and general for `Y`. So the counts `IsCut.count_above`, `IsCut.count_two` can be used. This is fix N2 of referee sk294, for two lattices at once.
- **`cut_example`**: the hypotheses of `CutLemma` hold together, for every direction of the lattice and of the line and every length: a large finite part of a unit lattice,
  with `σ = m = 0`. The conclusion isn't empty there: `𝒯⁺` has at least `ℓ - 2 - 2 C` lower edges, `C` absolute.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

noncomputable section

/- ### Skew directions -/

/-- The sine is at least `2/π` times the distance from the multiples of 60°. -/
theorem tiltDist_le_sin (θ α : ℝ) (k : ℕ) : 2 / π * tiltDist α θ ≤ |cross (e α) (e (θ + k * (π / 3)))| := by
  rw [cross_e_e]
  set x := θ + k * (π / 3) - α with hx
  set n := round (x / π) with hn
  have hpi := Real.pi_pos
  have h1 : |x - n * π| ≤ π / 2 := by
    have h2 := abs_sub_round (x / π)
    have h3 : x - n * π = (x / π - n) * π := by field_simp
    rw [h3, abs_mul, abs_of_pos hpi]
    calc |x / π - n| * π ≤ 1 / 2 * π := by gcongr
      _ = π / 2 := by ring
  have h4 := Real.mul_abs_le_abs_sin h1
  have h5 : |Real.sin (x - n * π)| = |Real.sin x| := by
    rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [h5] at h4
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h4
  have h6 := tiltDist_add_int α θ (3 * n - k)
  rw [← h6]
  refine (tiltDist_le_abs _ _).trans (le_of_eq ?_)
  rw [abs_sub_comm, hx]
  congr 1
  push_cast
  ring

/-- A direction at 15° at least from the rows of both lattices. -/
theorem exists_far_angle (θ θ' : ℝ) : ∃ α, π / 12 ≤ tiltDist α θ ∧ π / 12 ≤ tiltDist α θ' := by
  have hpi := Real.pi_pos
  have val : ∀ {t : ℝ}, 0 ≤ t → t ≤ π / 6 → ∀ β, tiltDist (β + t) β = t := by
    intro t h0 h1 β
    rw [tiltDist, add_sub_cancel_left, AddCircle.norm_coe_eq_abs_iff (π / 3) (by positivity) |>.2, abs_of_nonneg h0]
    rw [abs_of_nonneg h0, abs_of_pos (by positivity)]
    linarith
  have h1 := val (t := π / 12) (by positivity) (by linarith) θ
  have h2 : tiltDist (θ + π / 4) θ = π / 12 := by
    have h3 := val (t := π / 12) (by positivity) (by linarith) (θ + π / 4)
    rw [show θ + π / 4 + π / 12 = θ + (1 : ℤ) * (π / 3) by push_cast; ring, tiltDist_add_int, tiltDist_comm] at h3
    exact h3
  have h3 : tiltDist (θ + π / 4) (θ + π / 12) = π / 6 := by
    have h4 := val (t := π / 6) (by positivity) le_rfl (θ + π / 12)
    rwa [show θ + π / 12 + π / 6 = θ + π / 4 by ring] at h4
  by_cases h : π / 12 ≤ tiltDist (θ + π / 12) θ'
  · exact ⟨θ + π / 12, h1.ge, h⟩
  · refine ⟨θ + π / 4, h2.ge, ?_⟩
    have h4 := tiltDist_triangle (θ + π / 4) θ' (θ + π / 12)
    rw [h3, tiltDist_comm θ'] at h4
    linarith [not_le.1 h]

/-- **A direction that is skew to two lattices and general for `Y`.** -/
theorem exists_skew_two (Y : Finset ℝ²) (Q Q' : Cut) : ∃ d, Q.Skew d ∧ Q'.Skew d ∧ GenDir Y d := by
  have hpi := Real.pi_pos
  obtain ⟨α, h1, h2⟩ := exists_far_angle Q.θ Q'.θ
  have hc : ∀ v : ℝ², Continuous fun d : ℝ² => |cross d v| := fun v => by
    unfold cross
    fun_prop
  -- an open cone of directions
  have hopen : ∀ θ : ℝ, IsOpen (⋂ k ∈ Finset.range 6, {d : ℝ² | ‖d‖ / 10 < |cross d (e (θ + (k : ℕ) * (π / 3)))|}) := fun θ =>
    isOpen_biInter_finset fun k _ => isOpen_lt (by fun_prop) (hc _)
  have hmem : ∀ θ : ℝ, π / 12 ≤ tiltDist α θ → e α ∈ ⋂ k ∈ Finset.range 6, {d : ℝ² | ‖d‖ / 10 < |cross d (e (θ + (k : ℕ) * (π / 3)))|} := by
    intro θ hθ
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro k _
    have h3 := tiltDist_le_sin θ α k
    have h4 : 2 / π * (π / 12) ≤ 2 / π * tiltDist α θ := by gcongr
    have h5 : 2 / π * (π / 12) = 1 / 6 := by field_simp; norm_num
    rw [norm_e]
    linarith
  obtain ⟨d, ⟨hd1, hd2⟩, hgen⟩ := exists_genDir Y ((hopen Q.θ).inter (hopen Q'.θ)) ⟨e α, hmem _ h1, hmem _ h2⟩
  have hn : 0 < ‖d‖ := by
    have h3 := Set.mem_iInter₂.1 hd1 0 (by simp)
    rw [Set.mem_ofPred_eq] at h3
    by_contra h4
    have h5 : d = 0 := norm_le_zero_iff.1 (not_lt.1 h4)
    rw [h5] at h3
    simp [cross] at h3
  have skew : ∀ P : Cut, d ∈ ⋂ k ∈ Finset.range 6, {d : ℝ² | ‖d‖ / 10 < |cross d (e (P.θ + (k : ℕ) * (π / 3)))|} → P.Skew (‖d‖⁻¹ • d) := by
    intro P hP
    refine ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'], fun k => ?_⟩
    have h3 := Set.mem_iInter₂.1 hP (k % 6) (Finset.mem_range.2 (Nat.mod_lt _ (by norm_num)))
    rw [Set.mem_ofPred_eq] at h3
    have h4 : e (P.θ + ((k % 6 : ℕ) : ℝ) * (π / 3)) = e (P.θ + k * (π / 3)) := by
      rw [← e_add_int_two_pi (P.θ + ((k % 6 : ℕ) : ℝ) * (π / 3)) ((k / 6 : ℕ) : ℤ)]
      congr 1
      have h5 : ((k % 6 : ℕ) : ℝ) + 6 * ((k / 6 : ℕ) : ℝ) = k := by exact_mod_cast Nat.mod_add_div k 6
      rw [← h5, Int.cast_natCast]
      ring
    rw [h4] at h3
    rw [cross_smul_left, abs_mul, abs_of_pos (inv_pos.2 hn), ← div_eq_inv_mul, le_div_iff₀ hn]
    linarith
  refine ⟨‖d‖⁻¹ • d, skew Q hd1, skew Q' hd2, fun p hp q hq hne h0 => hgen p hp q hq hne ?_⟩
  rw [cross_smul_left] at h0
  exact (mul_eq_zero.1 h0).resolve_left (inv_pos.2 hn).ne'

/-- One lattice. -/
theorem exists_skew (Y : Finset ℝ²) (Q : Cut) : ∃ d, Q.Skew d ∧ GenDir Y d := by
  obtain ⟨d, h1, -, h2⟩ := exists_skew_two Y Q Q
  exact ⟨d, h1, h2⟩

/- ### An example -/

/-- A path in a column of length `ℓ` has at least `ℓ - 2` steps. -/
theorem Cut.TopPath.le_length {Q : Cut} {z : ℕ → ℝ²} {m : ℕ} (h : Q.TopPath z m) : Q.ℓ - 2 ≤ m := by
  have key : ∀ j ≤ m, Q.ps (z j) - Q.ps (z 0) ≤ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := (abs_le.1 (abs_pos_sub_le Q.z₀ Q.φ (z (j + 1)) (z j))).2
      rw [dist_comm, h.step j (by omega)] at h2
      change Q.ps (z (j + 1)) - Q.ps (z j) ≤ 1 at h2
      push_cast
      linarith
  linarith [key m le_rfl, h.first.2, h.last.1]

/-- **The hypotheses of the cut lemma hold together**, and what it gives isn't empty. -/
theorem cut_example : ∃ C : ℝ, ∀ θ φ ℓ : ℝ, 1 ≤ ℓ → ∃ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (c : ℝ),
    (Y : Set ℝ²) ⊆ unitLattice θ 0 ∧ Sep (Y : Set ℝ²) ∧ IsDelaunay Y 𝒯 ∧ CleanOn 𝒯 (slab 0 φ (ℓ / 2 + 10) (-50) 50) ∧
      Fits (unitLattice θ 0) Y (slab 0 φ (ℓ / 2 + 10) (-50) 50) 0 0 ∧ IsCut Y 𝒯 ⟨θ, 0, 0, φ, ℓ, 0, c⟩ C ∧
      ℓ - 2 - 2 * C ≤ ((Cut.lowEdges ⟨θ, 0, 0, φ, ℓ, 0, c⟩ 𝒯).card : ℝ) := by
  obtain ⟨C, hC⟩ := cutLemma
  refine ⟨C, fun θ φ ℓ hℓ => ?_⟩
  set U := slab 0 φ (ℓ / 2 + 10) (-50) 50 with hU
  have hcov : ∀ z ∈ U, ∀ x : ℝ², dist x z ≤ 11 / 10 → ∃ y ∈ unitLattice θ 0, dist x y ≤ 1 := fun _ _ x _ => unitLattice_cover θ 0 x
  have hUb : U ⊆ Metric.closedBall 0 (ℓ / 2 + 60) := by
    rintro z ⟨h1, h2, h3⟩
    have h4 := dist_sq_pos_lvl 0 φ z 0
    have e1 : pos 0 φ (0 : ℝ²) = 0 := by rw [pos, sub_self, inner_zero_left]
    have e2 : lvl 0 φ (0 : ℝ²) = 0 := by rw [lvl, sub_self, inner_zero_left]
    rw [e1, e2, sub_zero, sub_zero] at h4
    have h5 : pos 0 φ z ^ 2 ≤ (ℓ / 2 + 10) ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    have h6 : lvl 0 φ z ^ 2 ≤ 50 ^ 2 := sq_le_sq' h2 h3
    rw [Metric.mem_closedBall]
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [h4]
    nlinarith
  have h0U : (0 : ℝ²) ∈ U := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [sub_self, inner_zero_left] <;> [rw [abs_zero]; skip; skip] <;> linarith
  obtain ⟨Y, 𝒯, hY, hd⟩ := exists_region (sep_unitLattice θ 0) ⟨0, h0U⟩ hUb (le_refl (ℓ / 2 + 60 + 3)) hcov
  have hreg := hd.region (sep_unitLattice θ 0) hUb (le_refl _) hcov hY
  have hsub : (Y : Set ℝ²) ⊆ unitLattice θ 0 := fun y hy => ((hY y).1 (Finset.mem_coe.1 hy)).1
  have hsep := (sep_unitLattice θ 0).mono hsub
  have hclean : CleanOn 𝒯 U := by
    refine ⟨fun T hT hne => (hreg.2 T hT hne).1, fun z hz => ?_⟩
    obtain ⟨T, hT, hzT⟩ := hreg.1 z hz
    exact Set.mem_iUnion₂.2 ⟨T, hT, hzT⟩
  have hfit : Fits (unitLattice θ 0) Y U 0 0 := by
    refine ⟨∅, ∅, by simp, by simp, fun y hy _ => ⟨y, hsub hy.1, by simp⟩, fun x hx _ => ⟨x, ?_, by simp⟩⟩
    refine Finset.mem_coe.2 ((hY x).2 ⟨hx.1, ?_⟩)
    linarith [Metric.mem_closedBall.1 (hUb hx.2)]
  obtain ⟨c, -, -, hcut⟩ := hC Y 𝒯 hsep hd 0 φ ℓ (-50) 50 0 0 θ 0 hℓ (by norm_num) le_rfl (by norm_num) le_rfl hclean hfit
  rw [zero_mul, zero_div, zero_add, zero_add, mul_one] at hcut
  refine ⟨Y, 𝒯, c, hsub, hsep, hd, hclean, hfit, hcut, ?_⟩
  obtain ⟨z, m, hz, I, g, hI, hg, hIg, hm, -⟩ := hcut.edges
  have h1 := hz.le_length
  have h2 : (I.card : ℝ) ≤ ((Cut.lowEdges ⟨θ, 0, 0, φ, ℓ, 0, c⟩ 𝒯).card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn g (fun j hj => Finset.mem_coe.2 (hIg j (Finset.mem_coe.1 hj)).1) hg
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg.trans hcut.below
  change ℓ - 2 ≤ m at h1
  linarith

end

end E99Hoop
