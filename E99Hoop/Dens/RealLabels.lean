module

public import E99Hoop.Dens.Labels

@[expose] public section

/-! # From labels of rational disks to labels of all disks

Section 2.2 of the text labels countably many disks only (rational data). `exists_real_labels` extends such labels to all disks:
a disk clean with `49/100 ϑ₀` gets the label of a disk of the family inside it, with a radius at least `999/1000` as large; that disk
is clean with `ϑ₀ / 2`, the text's sense. The compatibility asked of the family is the text's (2.3) with slightly worse numbers
(radii with ratio up to `2.01`, a common disk of radius `74/100 s'`). The bridge is referee sk294's (REVIEW_SK294.md, section 1, 4).

Lean push HDENS, 2026-12-22. -/

open MeasureTheory Metric Set Filter Topology

namespace E99Hoop.Dens

variable {ι : Type*} {G : Set Pl} {m : Measure Pl}

lemma dist_le_of_closedBall_subset {w y : Pl} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : ρ ≤ s) (h : closedBall w ρ ⊆ closedBall y s) :
    dist w y ≤ s - ρ := by
  by_cases hw : w = y
  · rw [hw, dist_self]
    linarith
  have h0 : 0 < ‖w - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hw)
  have h1 : w + (ρ / ‖w - y‖) • (w - y) ∈ closedBall w ρ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (div_mul_cancel₀ _ h0.ne').le
  have h2 := h h1
  rw [mem_closedBall, dist_eq_norm, show w + (ρ / ‖w - y‖) • (w - y) - y = (1 + ρ / ‖w - y‖) • (w - y) by
    rw [add_smul, one_smul]; abel, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul, div_mul_cancel₀ _ h0.ne'] at h2
  rw [dist_eq_norm]
  linarith

/-- Labels on a dense family of disks, compatible there, give compatible labels on all disks. -/
theorem exists_real_labels [IsFiniteMeasure m] {ϑ₀ : ℝ} (hϑ : 0 < ϑ₀) (Q : Set (Pl × ℝ)) (hQ : Dense Q) (labQ : Pl → ℝ → ι)
    (hc : ∀ p ∈ Q, ∀ p' ∈ Q, Clean G m (ϑ₀ / 2) p.1 p.2 → Clean G m (ϑ₀ / 2) p'.1 p'.2 →
      p.2 ≤ 201 / 100 * p'.2 → p'.2 ≤ 101 / 100 * p.2 →
      (∃ w, closedBall w (74 / 100 * p'.2) ⊆ closedBall p.1 p.2 ∩ closedBall p'.1 p'.2) → labQ p.1 p.2 = labQ p'.1 p'.2) :
    ∃ lab : Pl → ℝ → ι, Compat G m (49 / 100 * ϑ₀) lab ∧
      ∀ y s, Clean G m (49 / 100 * ϑ₀) y s → ∃ p ∈ Q, closedBall p.1 p.2 ⊆ closedBall y s ∧ 999 / 1000 * s ≤ p.2 ∧ p.2 ≤ s ∧
        Clean G m (ϑ₀ / 2) p.1 p.2 ∧ lab y s = labQ p.1 p.2 := by
  have hex : ∀ y s, 0 < s → ∃ p ∈ Q, dist p.1 y < s - p.2 ∧ 999 / 1000 * s < p.2 := by
    intro y s hs
    have ho : IsOpen {p : Pl × ℝ | dist p.1 y < s - p.2 ∧ 999 / 1000 * s < p.2} :=
      (isOpen_lt (continuous_fst.dist continuous_const) (continuous_const.sub continuous_snd)).inter
        (isOpen_lt continuous_const continuous_snd)
    obtain ⟨p, hp, hpQ⟩ := hQ.inter_open_nonempty _ ho
      ⟨(y, 9995 / 10000 * s), by constructor <;> simp only [dist_self] <;> linarith⟩
    exact ⟨p, hpQ, hp⟩
  choose! p hpQ hp1 hp2 using hex
  have hps : ∀ y s, 0 < s → (p y s).2 ≤ s := fun y s hs => by
    have := hp1 y s hs
    have := dist_nonneg (x := (p y s).1) (y := y)
    linarith
  have hsub : ∀ y s, 0 < s → closedBall (p y s).1 (p y s).2 ⊆ closedBall y s := fun y s hs =>
    closedBall_subset_closedBall' (by have := hp1 y s hs; linarith)
  have hcl : ∀ y s, Clean G m (49 / 100 * ϑ₀) y s → Clean G m (ϑ₀ / 2) (p y s).1 (p y s).2 := by
    intro y s h
    have h1 := hp2 y s h.1
    have h0 := h.1
    refine ⟨by linarith, (hsub y s h.1).trans h.2.1, ?_⟩
    calc m.real (closedBall (p y s).1 (p y s).2) ≤ m.real (closedBall y s) := measureReal_mono (hsub y s h.1)
      _ ≤ 49 / 100 * ϑ₀ * s := h.2.2
      _ ≤ ϑ₀ / 2 * (p y s).2 := by nlinarith [mul_pos hϑ h0, mul_lt_mul_of_pos_left h1 hϑ]
  refine ⟨fun y s => labQ (p y s).1 (p y s).2, ?_, fun y s h =>
    ⟨p y s, hpQ y s h.1, hsub y s h.1, (hp2 y s h.1).le, hps y s h.1, hcl y s h, rfl⟩⟩
  rintro y s y' s' h h' h1 h2 ⟨w, hw⟩
  have hs := h.1
  have hs' := h'.1
  have a1 := hp1 y s hs
  have a2 := hp2 y s hs
  have a3 := hps y s hs
  have b1 := hp1 y' s' hs'
  have b2 := hp2 y' s' hs'
  have b3 := hps y' s' hs'
  have d1 := dist_le_of_closedBall_subset (by linarith) (by linarith) (hw.trans inter_subset_left)
  have d2 := dist_le_of_closedBall_subset (by linarith) (by linarith) (hw.trans inter_subset_right)
  refine hc _ (hpQ y s hs) _ (hpQ y' s' hs') (hcl y s h) (hcl y' s' h') (by linarith) (by linarith) ⟨w, subset_inter ?_ ?_⟩
  · refine closedBall_subset_closedBall' ?_
    have := dist_triangle_right w (p y s).1 y
    linarith
  · refine closedBall_subset_closedBall' ?_
    have := dist_triangle_right w (p y' s').1 y'
    linarith

end E99Hoop.Dens
