module

public import E99Hoop.Dens.Defs

@[expose] public section

/-! # `Iso` with the ratio 4 gives `Iso` with the ratio 2

If every disk `B(x, r)` with `B̄(x, 4 r) ⊆ G` is filled by one class up to `C m(B̄(x, 4 r))²`, the same holds with `2` for `4` and another
constant: small disks round neighbouring points have one class unless the mass is large, and boundedly many cover `B(x, r)`.
Needed for the rim (`Rim.lean`).

Lean push HDENS, 2026-12-22. -/

open MeasureTheory Metric Set Filter Topology

namespace E99Hoop.Dens

/-- `Iso` with the ratio 4. -/
def IsoFour {ι : Type*} (G : Set Pl) (m : Measure Pl) (E : ι → Set Pl) (C : ℝ) : Prop :=
  ∀ x : Pl, ∀ r : ℝ, 0 < r → closedBall x (4 * r) ⊆ G →
    ∃ i, volume.real (ball x r \ E i) ≤ C * m.real (closedBall x (4 * r)) ^ 2

universe u

theorem iso_of_isoFour (C : ℝ) (hC : 0 ≤ C) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ {ι : Type u} {G : Set Pl} {m : Measure Pl} [IsFiniteMeasure m]
    {E : ι → Set Pl}, IsPartition G E → IsoFour G m E C → Iso G m E C' := by
  obtain ⟨T, hT, hTf, hTc⟩ := (isCompact_closedBall (0 : Pl) 1).finite_cover_balls (e := 1 / 4) (by norm_num)
  have hpi := Real.pi_pos
  have hpi1 : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
  let Tf := hTf.toFinset
  set K := 128 * C + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨Tf.card * C + Real.pi * K, by positivity, ?_⟩
  intro ι G m _ E hE hiso x r hr hG
  set M := m.real (closedBall x (2 * r)) with hM
  have hM0 : 0 ≤ M := measureReal_nonneg
  -- the class of each small disk
  have hsmall : ∀ y ∈ closedBall x r, ∃ i, volume.real (ball y (r / 4) \ E i) ≤ C * M ^ 2 := by
    intro y hy
    have h1 : closedBall y (4 * (r / 4)) ⊆ closedBall x (2 * r) :=
      closedBall_subset_closedBall' (by have := mem_closedBall.1 hy; linarith)
    obtain ⟨i, hi⟩ := hiso y (r / 4) (by positivity) (h1.trans hG)
    refine ⟨i, hi.trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
    exact pow_le_pow_left₀ measureReal_nonneg (measureReal_mono h1) 2
  by_cases hbig : r ^ 2 ≤ K * M ^ 2
  · obtain ⟨i, -⟩ := hsmall x (mem_closedBall_self hr.le)
    refine ⟨i, ?_⟩
    have h1 : volume.real (ball x r \ E i) ≤ Real.pi * r ^ 2 := by
      rw [← volume_real_ball x hr.le]
      exact measureReal_mono sdiff_subset measure_ball_lt_top.ne
    have h2 : 0 ≤ (Tf.card : ℝ) * C * M ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hbig hpi.le]
  push Not at hbig
  have : Nonempty ι := (hsmall x (mem_closedBall_self hr.le)).nonempty
  choose! i hi using hsmall
  have hstep : ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r, dist y z ≤ r / 8 → i y = i z := by
    intro y hy z hz hyz
    by_contra hne
    have h1 : ball y (r / 8) ⊆ (ball y (r / 4) \ E (i y)) ∪ (ball z (r / 4) \ E (i z)) := by
      intro w hw
      have hw1 := mem_ball.1 hw
      by_cases hwE : w ∈ E (i y)
      · refine Or.inr ⟨?_, fun h => Set.disjoint_left.1 (hE.disj hne) hwE h⟩
        have := dist_triangle w y z
        exact mem_ball.2 (by linarith)
      · exact Or.inl ⟨mem_ball.2 (by linarith), hwE⟩
    have hfin : volume ((ball y (r / 4) \ E (i y)) ∪ (ball z (r / 4) \ E (i z))) ≠ ⊤ :=
      ((measure_mono (union_subset_union sdiff_subset sdiff_subset)).trans_lt
        ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨measure_ball_lt_top, measure_ball_lt_top⟩))).ne
    have h2 := (measureReal_mono h1 hfin).trans (measureReal_union_le _ _)
    rw [volume_real_ball _ (by positivity)] at h2
    have h3 := hi y hy
    have h4 := hi z hz
    have h5 : r ^ 2 ≤ Real.pi * r ^ 2 := le_mul_of_one_le_left (sq_nonneg r) hpi1
    nlinarith [sq_nonneg M]
  have hall : ∀ y ∈ closedBall x r, i y = i x := by
    intro y hy
    have hy' : ‖y - x‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hy
    let p : ℕ → Pl := fun k => x + ((k : ℝ) / 8) • (y - x)
    have hp : ∀ k ≤ 8, p k ∈ closedBall x r := by
      intro k hk
      have hk' : (k : ℝ) ≤ 8 := by exact_mod_cast hk
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
      have : (k : ℝ) / 8 ≤ 1 := by linarith
      nlinarith [norm_nonneg (y - x), show (0 : ℝ) ≤ (k : ℝ) / 8 by positivity]
    have hk : ∀ k ≤ 8, i (p k) = i x := by
      intro k
      induction k with
      | zero =>
        intro _
        simp [p]
      | succ k ih =>
        intro hk
        rw [← ih (by omega)]
        refine hstep _ (hp _ hk) _ (hp _ (by omega)) ?_
        have e1 : p (k + 1) - p k = (1 / 8 : ℝ) • (y - x) := by
          simp only [p]
          rw [add_sub_add_left_eq_sub, ← sub_smul]
          congr 1
          push_cast
          ring
        rw [dist_eq_norm, e1, norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
    have := hk 8 le_rfl
    simpa [p] using this
  refine ⟨i x, ?_⟩
  have hcov : ball x r \ E (i x) ⊆ ⋃ w ∈ Tf, ball (x + r • w) (r / 4) \ E (i x) := by
    rintro z ⟨hz, hzE⟩
    have h1 : r⁻¹ • (z - x) ∈ closedBall (0 : Pl) 1 := by
      rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div, div_le_one hr,
        ← dist_eq_norm]
      exact (mem_ball.1 hz).le
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (hTc h1)
    refine mem_iUnion₂.2 ⟨w, hTf.mem_toFinset.2 hw, ?_, hzE⟩
    have e1 : z - (x + r • w) = r • (r⁻¹ • (z - x) - w) := by
      rw [smul_sub, smul_inv_smul₀ hr.ne']
      abel
    rw [mem_ball, dist_eq_norm] at hzw ⊢
    rw [e1, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  have hfin : volume (⋃ w ∈ Tf, ball (x + r • w) (r / 4) \ E (i x)) ≠ ⊤ :=
    ((measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun w _ =>
      (measure_mono sdiff_subset).trans_lt measure_ball_lt_top)).ne
  have hw : ∀ w ∈ Tf, volume.real (ball (x + r • w) (r / 4) \ E (i x)) ≤ C * M ^ 2 := by
    intro w hw
    have h1 : x + r • w ∈ closedBall x r := by
      have h2 := hT (hTf.mem_toFinset.1 hw)
      rw [mem_closedBall, dist_zero_right] at h2
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith
    rw [← hall _ h1]
    exact hi _ h1
  calc volume.real (ball x r \ E (i x)) ≤ volume.real (⋃ w ∈ Tf, ball (x + r • w) (r / 4) \ E (i x)) := measureReal_mono hcov hfin
    _ ≤ ∑ w ∈ Tf, volume.real (ball (x + r • w) (r / 4) \ E (i x)) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ w ∈ Tf, C * M ^ 2 := Finset.sum_le_sum hw
    _ = Tf.card * C * M ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (Tf.card * C + Real.pi * K) * M ^ 2 := by
        have : 0 ≤ Real.pi * K * M ^ 2 := by positivity
        linarith

end E99Hoop.Dens
