module

public import E99Hoop.Wall.CertData
public import E99Hoop.Wall.Mirror
public import E99Hoop.Wall.Measurable

@[expose] public section

/-!
# `WallCert` (Lemma 4.8 (c), Theorem 4.9; Lean push HWALL, helper G)

`f° τ` is the step function of `CertNumbers.lean` at the distance of `τ` from the multiples of 60°. `wallCert` takes three hypotheses: `WallPacking` (helper D; only
that the costs are bounded below), the walls of the 437 list cells (helper E) and the walls of the eight families (helper F).
-/

open Real MeasureTheory

namespace E99Hoop

noncomputable section

open WallMir

theorem GoodTilt.neg {τ : ℝ} (h : GoodTilt τ) : GoodTilt (-τ) := by
  intro v hv h0
  have h1 : mir v ∈ latVec τ := by simpa using mir_mem_latVec hv
  have h2 := h _ h1 h0
  rw [← mir_mir v, h2]
  exact ext2 (by simp) (by simp)

theorem GoodTilt.add_int {τ : ℝ} (h : GoodTilt τ) (k : ℤ) : GoodTilt (τ + k * (π / 3)) := by
  intro v hv h0
  rw [latVec_add_int_mul] at hv
  exact h v hv h0

namespace Cert

/-- The function `f°` of Lemma 4.8 (c), at all tilts. -/
def fCirc (τ : ℝ) : ℝ := stepA pieces (tiltDist τ 0)

theorem measurable_fCirc : Measurable fCirc := (measurable_stepA pieces).comp (continuous_tiltDist 0).measurable

theorem fCirc_periodic : Function.Periodic fCirc (π / 3) := by
  intro τ
  have h := tiltDist_add_int τ 0 1
  rw [Int.cast_one, one_mul] at h
  rw [fCirc, fCirc, h]

theorem tiltDist_le (τ : ℝ) : tiltDist τ 0 ≤ π / 6 := by
  have h := AddCircle.norm_le_half_period (π / 3) (x := ((τ - 0 : ℝ) : AddCircle (π / 3))) (by positivity)
  rw [abs_of_pos (by positivity)] at h
  rw [tiltDist]
  linarith

theorem tiltDist_of_mem {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ π / 6) : tiltDist τ 0 = τ := by
  have h := (AddCircle.norm_coe_eq_abs_iff (p := π / 3) (x := τ) (by positivity)).2 (by
    rw [abs_of_nonneg h0, abs_of_pos (by positivity)]
    linarith)
  rw [tiltDist, sub_zero, h, abs_of_nonneg h0]

theorem tiltDist_reflect (τ : ℝ) : tiltDist (π / 3 - τ) 0 = tiltDist τ 0 := by
  have h := tiltDist_add_int (-τ) 0 1
  rw [Int.cast_one, one_mul] at h
  rw [show π / 3 - τ = -τ + π / 3 by ring, h, tiltDist, tiltDist, sub_zero, sub_zero, AddCircle.coe_neg, norm_neg]

/-- The tilts whose distance from the multiples of 60° is a given number are countably many. -/
theorem countable_tiltDist_eq (s : ℝ) : {τ | tiltDist τ 0 = s}.Countable := by
  refine ((Set.countable_range fun k : ℤ => 0 + s + k * (π / 3)).union (Set.countable_range fun k : ℤ => 0 + -s + k * (π / 3))).mono ?_
  intro τ hτ
  obtain ⟨x, k, h1, h2⟩ := exists_offset τ 0
  rw [Set.mem_ofPred_eq, h2] at hτ
  rcases abs_choice x with h | h
  · exact Or.inl ⟨k, by rw [h1, ← hτ, h]⟩
  · exact Or.inr ⟨k, by rw [h1, ← hτ, h, neg_neg]⟩

/-- **Theorem 4.9**: at almost every tilt `w ≤ f°`. -/
theorem ae_w_le (hb : WallPacking) (hE : ∀ c ∈ cellsOf 0 pieces, CellCost 16384 49152 c.1 c.2.1 c.2.2) (hF : ∀ i, FamOK i) :
    ∀ᵐ τ, w τ ≤ fCirc τ := by
  have h1 := countable_not_goodTilt.ae_notMem volume
  have h2 := (countable_tiltDist_eq 0).ae_notMem volume
  have h3 := (countable_tiltDist_eq (π / 6)).ae_notMem volume
  have h4 : ∀ᵐ τ, ∀ i : ℕ, τ ∉ {τ | tiltDist τ 0 = vecAngle (fam i).1 (fam i).2.1} :=
    ae_all_iff.2 fun i => (countable_tiltDist_eq _).ae_notMem volume
  filter_upwards [h1, h2, h3, h4] with τ g1 g2 g3 g4
  have hG : GoodTilt τ := by
    by_contra h
    exact g1 h
  obtain ⟨x, k, e1, e2⟩ := exists_offset τ 0
  -- the reduced tilt `|x|` is good and has the same `w`
  have hx : x = τ + (-k : ℤ) * (π / 3) := by
    rw [e1]
    push_cast
    ring
  have hGx : GoodTilt x := by
    rw [hx]
    exact hG.add_int _
  have hwx : w τ = w x := by rw [hx, w_add_int]
  have hGa : GoodTilt |x| := by
    rcases abs_choice x with h | h <;> rw [h]
    · exact hGx
    · exact hGx.neg
  have hwa : w |x| = w x := by
    rcases abs_choice x with h | h <;> rw [h]
    exact w_neg x
  have h0 : 0 < |x| := lt_of_le_of_ne (abs_nonneg x) fun h => g2 (e2.trans h.symm)
  have h6 : |x| < π / 6 := lt_of_le_of_ne (e2 ▸ tiltDist_le τ) fun h => g3 (e2.trans h)
  obtain ⟨c, hc, hle⟩ := certGood_sound hF hGa h0 h6 (fun i h => g4 i (e2.trans h)) pieces 0 pieces_good hE
    (by rw [ang_zero]; exact h0) (by rw [pieces_end, ang_end]; exact h6.le)
  rw [hwx, ← hwa, fCirc, e2]
  exact (w_le_of_mem hb hc).trans hle

/-- The integral over all tilts of the part of `f°` above a level. -/
theorem integral_fCirc (c : ℕ) :
    ∫ τ in Set.Ioc 0 (π / 3), max (fCirc τ - (c : ℝ) / 10 ^ 7) 0 ≤ 2 * ((tot c 0 pieces : ℝ) / 10 ^ 19) := by
  obtain ⟨i1, i2⟩ := int_step c pieces 0 pieces_good
  rw [pieces_end, ang_end, ang_zero] at i1 i2
  have hp : 0 < π / 6 := by positivity
  set g : ℝ → ℝ := fun x => max (stepA pieces x - (c : ℝ) / 10 ^ 7) 0 with hg
  set f : ℝ → ℝ := fun τ => max (fCirc τ - (c : ℝ) / 10 ^ 7) 0 with hf
  have e1 : Set.EqOn g f (Set.uIoc 0 (π / 6)) := by
    intro x hx
    rw [Set.uIoc_of_le hp.le] at hx
    simp only [hg, hf, fCirc, tiltDist_of_mem hx.1.le hx.2]
  have hsym : ∀ x, f (π / 3 - x) = f x := by
    intro x
    simp only [hf, fCirc, tiltDist_reflect]
  have j1 : IntervalIntegrable f volume 0 (π / 6) := i1.congr e1
  have a1 : ∫ x in (0 : ℝ)..(π / 6), f x = ∫ x in (0 : ℝ)..(π / 6), g x :=
    (intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall e1)).symm
  have a2 : ∫ x in (π / 6)..(π / 3), f x = ∫ x in (0 : ℝ)..(π / 6), f x := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 6) f (π / 3)
    simp only [hsym] at h
    rw [h]
    congr 1 <;> ring
  have j2 : IntervalIntegrable f volume (π / 6) (π / 3) := by
    have h := j1.comp_sub_left (π / 3)
    simp only [hsym] at h
    rw [show π / 3 - 0 = π / 3 by ring, show π / 3 - π / 6 = π / 6 by ring] at h
    exact h.symm
  rw [← intervalIntegral.integral_of_le (by positivity), ← intervalIntegral.integral_add_adjacent_intervals j1 j2, a2, a1]
  linarith

end Cert

open Cert in
/-- **`WallCert`** (Lemma 4.8 (c) and Theorem 4.9), from the walls of the lists and of the families. -/
theorem wallCert (hb : WallPacking) (hE : ∀ c ∈ cellsOf 0 pieces, CellCost 16384 49152 c.1 c.2.1 c.2.2) (hF : ∀ i, FamOK i) : WallCert := by
  have hpi := Real.pi_gt_d4
  refine ⟨fCirc, measurable_fCirc, fCirc_periodic, ae_w_le hb hE hF, fun τ => ⟨stepA_nonneg _ _, ?_⟩, ?_, ?_⟩
  · refine (stepA_le (V := 3930590) pieces_top _).trans ?_
    norm_num
  · have h := integral_fCirc 3540000
    have h1 : (tot 3540000 0 pieces : ℝ) ≤ 66599800000000000 := by exact_mod_cast pieces_tot1
    have e : ((3540000 : ℕ) : ℝ) / 10 ^ 7 = 0.3540 := by norm_num
    rw [e] at h
    refine h.trans ?_
    generalize (tot 3540000 0 pieces : ℝ) = t at h1
    norm_num at h1 hpi ⊢
    linarith
  · have h := integral_fCirc 3750000
    have h1 : (tot 3750000 0 pieces : ℝ) ≤ 11047600000000000 := by exact_mod_cast pieces_tot2
    have e : ((3750000 : ℕ) : ℝ) / 10 ^ 7 = 0.3750 := by norm_num
    rw [e] at h
    refine h.trans ?_
    generalize (tot 3750000 0 pieces : ℝ) = t at h1
    norm_num at h1 hpi ⊢
    linarith

end

end E99Hoop
