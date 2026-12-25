module

public import E99Hoop.Price.Coords
public import E99Hoop.Wave.Boundary

@[expose] public section

/-!
# Lemma 3.9 (b), and the two path sums of Section 3.3 (Lean push HPRICE)

* `Wave.hp_norm_P_le`: the vector of a wave function is at most twice its constant.
* `Cut.TopPath.hp_frame_le`: over the frame lattice the sum along the path of a cut is at least `bℓ - 2|b| - 2C` if `⟨P, normal⟩ ≥ b`.
* `Cut.TopPath.hp_turned_le`: over a lattice turned against the frame it is at most `2C/ω` in modulus.
* `IsCut.hp_low_sum`: the sum over the lower edges of `𝒯⁺` differs from the sum along the path by at most `C(4σℓ + 2E)`.

Rows proposed (the registry holds the reviewed verdict): none of its own; see `Price/Main.lean`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Price

noncomputable section

variable {θ : ℝ} {o : ℝ²} {Φ : ℝ² → ℝ² → ℝ} {P : ℝ²} {C : ℝ}

theorem _root_.E99Hoop.Wave.hp_C_nonneg (h : Wave θ o Φ P C) : 0 ≤ C := (abs_nonneg _).trans (h.bdd 0 0 (by simp))

theorem _root_.E99Hoop.Wave.hp_norm_P_le (h : Wave θ o Φ P C) : ‖P‖ ≤ 2 * C := by
  have hC := h.hp_C_nonneg
  have key : ∀ v ∈ latVec θ, ‖v‖ = 1 → |(inner ℝ P (J v) : ℝ)| ≤ C := by
    intro v hv h1
    have h2 := h.frame o (self_mem_unitLattice θ o) (o + v) (add_mem_unitLattice (self_mem_unitLattice θ o) hv)
      (by rw [dist_eq_norm, sub_add_cancel_left, norm_neg, h1])
    rw [add_sub_cancel_left] at h2
    rw [← h2]
    exact h.bdd _ _ (by rw [dist_eq_norm, sub_add_cancel_left, norm_neg, h1]; norm_num)
  have h1 := key (e θ) (by simpa using e_mem_latVec θ 0) (norm_e _)
  have h2 := key (e (θ + π / 3)) (by simpa using e_mem_latVec θ 1) (norm_e _)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  set x : ℝ := inner ℝ P (J (e θ)) with hx
  set y : ℝ := inner ℝ P (J (e (θ + π / 3))) with hy
  have h3 : 3 / 4 * ‖P‖ ^ 2 = x ^ 2 - x * y + y ^ 2 := by
    have h4 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h5 := Real.sin_sq_add_cos_sq θ
    have h6 : x = -P 0 * Real.sin θ + P 1 * Real.cos θ := by
      simp only [hx, inner_eq, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord]
      ring
    have h7 : y = x / 2 - √3 / 2 * (P 0 * Real.cos θ + P 1 * Real.sin θ) := by
      rw [h6]
      simp only [hy, inner_eq, J_zero_coord, J_one_coord, e_zero_coord, e_one_coord, Real.sin_add, Real.cos_add, Real.cos_pi_div_three,
        Real.sin_pi_div_three]
      ring
    have h8 : ‖P‖ ^ 2 = x ^ 2 + (P 0 * Real.cos θ + P 1 * Real.sin θ) ^ 2 := by
      rw [norm_sq_eq, h6]
      linear_combination (-(P 0 ^ 2) - P 1 ^ 2) * h5
    rw [h8, h7]
    linear_combination (-(P 0 * Real.cos θ + P 1 * Real.sin θ) ^ 2 / 4) * h4
  have h9 : -(x * y) ≤ C * C := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) hC
  have h10 : x ^ 2 ≤ C ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have h11 : y ^ 2 ≤ C ^ 2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  nlinarith

variable {Q : Cut} {z : ℕ → ℝ²} {m : ℕ}

theorem _root_.E99Hoop.Cut.TopPath.hp_half_le (h : Q.TopPath z m) : ∀ j ≤ m, (j : ℝ) / 2 ≤ Q.ps (z j) - Q.ps (z 0) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := h.forth j (by omega)
    push_cast
    linarith

theorem _root_.E99Hoop.Cut.TopPath.hp_card_le (h : Q.TopPath z m) : (m : ℝ) ≤ 2 * Q.ℓ := by
  have h1 := h.hp_half_le m le_rfl
  linarith [h.first.1, h.last.2]

/-- The path over the frame lattice. -/
theorem _root_.E99Hoop.Cut.TopPath.hp_frame_le (h : Q.TopPath z m) (hw : Wave Q.θ Q.o Φ P C) {b : ℝ} (hb : b ≤ inner ℝ P (e (Q.φ + π / 2))) :
    b * Q.ℓ - 2 * |b| - 2 * C ≤ ∑ j ∈ Finset.range m, Φ (z j) (z (j + 1)) := by
  rw [hw.path z m h.site h.step, inner_J_sub Q.z₀ Q.φ]
  have h1 : |(inner ℝ P (e Q.φ) : ℝ)| ≤ 2 * C := by
    have := abs_real_inner_le_norm P (e Q.φ)
    rw [norm_e, mul_one] at this
    exact this.trans hw.hp_norm_P_le
  have h2 := h.level m le_rfl
  have h3 := h.level 0 (Nat.zero_le _)
  have h4 := h.hp_half_le m le_rfl
  have h5 := h.first
  have h6 := h.last
  have h7 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  simp only [Cut.lv, Cut.ps] at h2 h3 h4 h5 h6
  set a := pos Q.z₀ Q.φ (z m) - pos Q.z₀ Q.φ (z 0) with ha
  set d := lvl Q.z₀ Q.φ (z m) - lvl Q.z₀ Q.φ (z 0) with hd
  have h8 : |d * inner ℝ P (e Q.φ)| ≤ 1 * (2 * C) := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) h1 (abs_nonneg _) zero_le_one
  have h9 : a * b ≤ a * inner ℝ P (e (Q.φ + π / 2)) := mul_le_mul_of_nonneg_left hb (by linarith)
  have h10 : |(Q.ℓ - a) * b| ≤ 2 * |b| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
  have h11 := (abs_le.1 h8).2
  have h12 := (abs_le.1 h10).2
  linarith

/-- The path over a lattice turned against the frame. -/
theorem _root_.E99Hoop.Cut.TopPath.hp_turned_le (h : Q.TopPath z m) (hw : Wave θ o Φ P C) (hω : 0 < tiltDist Q.θ θ) :
    |∑ j ∈ Finset.range m, Φ (z j) (z (j + 1))| ≤ 2 * (C / tiltDist Q.θ θ) :=
  hw.turned_path Q.θ Q.o hω z m h.site h.step

/-- **Lemma 3.9 (b).** -/
theorem _root_.E99Hoop.IsCut.hp_low_sum {Y : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)} {Q : Cut} {E : ℝ} (h : IsCut Y 𝒯 Q E) (hd : IsDelaunay Y 𝒯)
    (hw : Wave θ o Φ P C) (hσ0 : 0 ≤ Q.σ) (hσ : Q.σ ≤ 1 / 100) :
    ∃ (z : ℕ → ℝ²) (m : ℕ), Q.TopPath z m ∧
      |∑ e ∈ Q.lowEdges 𝒯, Φ e.1 e.2 - ∑ j ∈ Finset.range m, Φ (z j) (z (j + 1))| ≤ C * (4 * Q.σ * Q.ℓ + 2 * E) := by
  classical
  obtain ⟨z, m, hz, I, g, hI, hinj, hg, h1, h2⟩ := h.edges
  refine ⟨z, m, hz, ?_⟩
  have hC := hw.hp_C_nonneg
  have hup : Q.up 𝒯 ⊆ 𝒯 := Finset.filter_subset _ _
  have hlen : ∀ e ∈ Q.lowEdges 𝒯, |Φ e.1 e.2| ≤ C := by
    intro e he
    obtain ⟨⟨T, hT, d, hTd⟩, -⟩ := (hd.mem_bdry hup).1 (Finset.mem_filter.1 he).1
    exact hw.bdd _ _ ((Finset.mem_filter.1 hT).2.1.dist_le_two hTd.ha hTd.hb)
  have himg : I.image g ⊆ Q.lowEdges 𝒯 := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 he
    exact (hg j hj).1
  have e1 : ∑ e ∈ Q.lowEdges 𝒯, Φ e.1 e.2 = ∑ e ∈ Q.lowEdges 𝒯 \ I.image g, Φ e.1 e.2 + ∑ j ∈ I, Φ (g j).1 (g j).2 := by
    rw [← Finset.sum_sdiff himg, Finset.sum_image hinj]
  have e2 : ∑ j ∈ Finset.range m, Φ (z j) (z (j + 1)) =
      ∑ j ∈ Finset.range m \ I, Φ (z j) (z (j + 1)) + ∑ j ∈ I, Φ (z j) (z (j + 1)) := (Finset.sum_sdiff hI).symm
  have b1 : |∑ e ∈ Q.lowEdges 𝒯 \ I.image g, Φ e.1 e.2| ≤ C * E := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ C fun e he => hlen e (Finset.mem_sdiff.1 he).1).trans ?_)
    rw [nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have h3 := Finset.card_sdiff_add_card_eq_card himg
    rw [Finset.card_image_of_injOn hinj] at h3
    have h4 : ((Q.lowEdges 𝒯 \ I.image g).card : ℝ) + I.card = (Q.lowEdges 𝒯).card := by exact_mod_cast h3
    linarith
  have b2 : |∑ j ∈ Finset.range m \ I, Φ (z j) (z (j + 1))| ≤ C * E := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ C fun j hj => ?_).trans ?_)
    · exact hw.bdd _ _ (by rw [hz.step j (Finset.mem_range.1 (Finset.mem_sdiff.1 hj).1)]; norm_num)
    rw [nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have h3 := Finset.card_sdiff_add_card_eq_card hI
    rw [Finset.card_range] at h3
    have h4 : ((Finset.range m \ I).card : ℝ) + I.card = m := by exact_mod_cast h3
    linarith
  have b3 : |∑ j ∈ I, (Φ (g j).1 (g j).2 - Φ (z j) (z (j + 1)))| ≤ C * (4 * Q.σ * Q.ℓ) := by
    have h5 : ∀ j ∈ I, |Φ (g j).1 (g j).2 - Φ (z j) (z (j + 1))| ≤ C * (2 * Q.σ) := by
      intro j hj
      obtain ⟨-, h6, h7⟩ := hg j hj
      have h8 := hz.step j (Finset.mem_range.1 (hI hj))
      have h9 : |dist (g j).1 (g j).2 - dist (z j) (z (j + 1))| ≤ dist (g j).1 (z j) + dist (g j).2 (z (j + 1)) := dist_dist_dist_le _ _ _ _
      rw [h8] at h9
      have h10 := abs_le.1 h9
      refine (hw.lip _ _ _ _ ⟨by linarith, by linarith⟩ (by rw [h8]; norm_num)).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h5).trans ?_)
    rw [nsmul_eq_mul]
    have h6 : (I.card : ℝ) ≤ 2 * Q.ℓ := by
      have : I.card ≤ m := by simpa using Finset.card_le_card hI
      exact (Nat.cast_le.2 this).trans hz.hp_card_le
    calc (I.card : ℝ) * (C * (2 * Q.σ)) ≤ 2 * Q.ℓ * (C * (2 * Q.σ)) := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = C * (4 * Q.σ * Q.ℓ) := by ring
  rw [Finset.sum_sub_distrib] at b3
  rw [e1, e2, abs_le]
  have c1 := abs_le.1 b1
  have c2 := abs_le.1 b2
  have c3 := abs_le.1 b3
  constructor <;> linarith

end

end E99Hoop.Price
