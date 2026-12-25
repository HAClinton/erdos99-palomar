module

public import E99Hoop.Dens.DiskRim

@[expose] public section

/-! # The unit disk: traces of the classes on the circle

For classes `E i` in the open unit disk with `Iso`: the sets of angles at which `E i` has the trace are measurable, at almost every angle some
class has it (Lemma 2.2 (b) of the text), and one class has it everywhere if the disk has no mass (end of 8.1). `DiskTrace` is the `HasTrace` of
`Interfaces/HoopLimit.lean`, word for word.

Lean push HDENS, 2026-12-22. -/

open MeasureTheory Metric Set Filter Topology

namespace E99Hoop.Dens

universe u

/-- `A` fills the unit disk near `e α` up to `o(r²)`. -/
def DiskTrace (A : Set Pl) (α : ℝ) : Prop :=
  Tendsto (fun r : ℝ => volume.real ((ball (0 : Pl) 1 ∩ ball (e α) r) \ A) / r ^ 2) (𝓝[>] 0) (𝓝 0)

/-- Arc length on the unit circle. -/
noncomputable def arc : Measure Pl := arcMeasure 0 1 (ball 0 2)

instance : IsFiniteMeasure arc := arcMeasure_finite _ _ _

lemma circ_unit : circ 0 1 = e := by
  funext α
  rw [circ, zero_add, one_smul]

lemma arc_eq : arc = Measure.map e (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
  rw [arc, arcMeasure, circ_unit, ENNReal.ofReal_one, one_smul]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  refine (ae_map_iff (p := fun x => x ∈ ball (0 : Pl) 2) continuous_e.measurable.aemeasurable isOpen_ball.measurableSet).2 ?_
  refine ae_of_all _ fun α => ?_
  rw [mem_ball, dist_zero_right, norm_e]
  norm_num

/-- The unit circle is a rim. -/
lemma isRim_unit : IsRim (ball (0 : Pl) 1) (ball 0 2) arc (fun z => z) 1 := by
  have h := isRim_disk (0 : Pl) one_pos (isOpen_ball (x := (0 : Pl)) (ε := 2)) (by rw [mul_one])
  have h1 : (fun z : Pl => (1 : ℝ)⁻¹ • (z - 0)) = fun z => z := by
    funext z
    simp
  rw [h1, inter_eq_self_of_subset_left (ball_subset_ball (by norm_num))] at h
  exact h

lemma ae_of_periodic {q : ℝ → Prop} (hq : Function.Periodic q (2 * Real.pi))
    (h : ∀ᵐ α ∂(volume.restrict (Ioc (-Real.pi) Real.pi)), q α) : ∀ᵐ α, q α := by
  have h1 : ∀ᵐ α, α ∈ Ioc (-Real.pi) Real.pi → q α := (ae_restrict_iff' measurableSet_Ioc).1 h
  have h2 : ∀ᵐ α : ℝ, ∀ k : ℤ, α + k • (2 * Real.pi) ∈ Ioc (-Real.pi) Real.pi → q (α + k • (2 * Real.pi)) :=
    ae_all_iff.2 fun k => (measurePreserving_add_right (volume : Measure ℝ) (k • (2 * Real.pi))).quasiMeasurePreserving.ae h1
  filter_upwards [h2] with α hα
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos α (-Real.pi)
  have h3 := hα k (by rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hk)
  rwa [hq.zsmul k α] at h3

/-- What holds almost everywhere for arc length holds at almost every angle. -/
lemma ae_angle {p : Pl → Prop} (h : ∀ᵐ x ∂arc, p x) : ∀ᵐ α, p (e α) := by
  refine ae_of_periodic (q := fun α => p (e α)) (fun α => by simp only [e_add_two_pi]) ?_
  rw [arc_eq] at h
  exact ae_of_ae_map continuous_e.measurable.aemeasurable h

variable {ι : Type u} {m : Measure Pl} {E : ι → Set Pl} {C : ℝ}

/-- For a nonnegative monotone `V` the condition `V r = o(r²)` needs rational radii only. -/
lemma tendsto_sq_iff {V : ℝ → ℝ} (h0 : ∀ r, 0 ≤ V r) (hV : Monotone V) : Tendsto (fun r => V r / r ^ 2) (𝓝[>] 0) (𝓝 0) ↔
    ∀ k : ℕ, ∃ n : ℕ, ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < 1 / ((n : ℝ) + 1) → V q ≤ 1 / ((k : ℝ) + 1) * (q : ℝ) ^ 2 := by
  constructor
  · intro h k
    obtain ⟨r₀, hr₀, h1⟩ := ev_iff.1 (h.eventually_lt_const (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr₀
    refine ⟨n, fun q hq hqn => ?_⟩
    exact ((div_lt_iff₀ (by positivity)).1 (h1 q hq (hqn.trans hn).le)).le
  · intro h
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
    obtain ⟨n, hn⟩ := h k
    refine ev_iff.2 ⟨1 / ((n : ℝ) + 1) / 2, by positivity, fun r hr hrn => ?_⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r < 2 * r by linarith)
    have h1 := (hV hq1.le).trans (hn q (hr.trans hq1) (by linarith))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (h0 r) (sq_nonneg r)), div_lt_iff₀ (by positivity)]
    have h2 : (q : ℝ) ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (hr.trans hq1).le hq2.le 2
    have h3 : 1 / ((k : ℝ) + 1) * (q : ℝ) ^ 2 ≤ 1 / ((k : ℝ) + 1) * (2 * r) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 1 / ((k : ℝ) + 1) * (2 * r) ^ 2 < ε / 4 * (2 * r) ^ 2 := mul_lt_mul_of_pos_right hk (by positivity)
    calc V r ≤ _ := h1
      _ ≤ _ := h3
      _ < _ := h4
      _ = _ := by ring

/-- The trace sets are measurable. -/
theorem measurableSet_diskTrace {A : Set Pl} (hA : MeasurableSet A) : MeasurableSet {α | DiskTrace A α} := by
  have hfin : ∀ α r, volume ((ball (0 : Pl) 1 ∩ ball (e α) r) \ A) ≠ ⊤ := fun α r =>
    ((measure_mono (sdiff_subset.trans inter_subset_left)).trans_lt measure_ball_lt_top).ne
  have h1 : ∀ α, DiskTrace A α ↔ ∀ k : ℕ, ∃ n : ℕ, ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < 1 / ((n : ℝ) + 1) →
      volume.real ((ball (0 : Pl) 1 ∩ ball (e α) q) \ A) ≤ 1 / ((k : ℝ) + 1) * (q : ℝ) ^ 2 := fun α =>
    tendsto_sq_iff (V := fun r => volume.real ((ball (0 : Pl) 1 ∩ ball (e α) r) \ A)) (fun _ => measureReal_nonneg) fun r s hrs =>
      measureReal_mono (sdiff_subset_sdiff_left (inter_subset_inter_right _ (ball_subset_ball hrs))) (hfin α s)
  have h2 : ∀ r : ℝ, Measurable fun α : ℝ => volume.real ((ball (0 : Pl) 1 ∩ ball (e α) r) \ A) := by
    intro r
    have hS : MeasurableSet {p : ℝ × Pl | p.2 ∈ ball (0 : Pl) 1 \ A ∧ dist p.2 (e p.1) < r} :=
      (measurable_snd (isOpen_ball.measurableSet.diff hA)).inter
        (isOpen_lt (continuous_snd.dist (continuous_e.comp continuous_fst)) continuous_const).measurableSet
    have h3 := (measurable_measure_prodMk_left (ν := (volume : Measure Pl)) hS).ennreal_toReal
    convert h3 using 2 with α
    rw [measureReal_def]
    congr 2
    ext z
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  have h4 : {α | DiskTrace A α} = ⋂ k : ℕ, ⋃ n : ℕ, ⋂ q : ℚ, {α | 0 < (q : ℝ) → (q : ℝ) < 1 / ((n : ℝ) + 1) →
      volume.real ((ball (0 : Pl) 1 ∩ ball (e α) q) \ A) ≤ 1 / ((k : ℝ) + 1) * (q : ℝ) ^ 2} := by
    ext α
    simp only [mem_ofPred_eq, h1, mem_iInter, mem_iUnion]
  rw [h4]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q => ?_
  by_cases hq : 0 < (q : ℝ) ∧ (q : ℝ) < 1 / ((n : ℝ) + 1)
  · simp only [hq.1, hq.2, forall_const]
    exact measurableSet_le (h2 q) measurable_const
  · refine (congrArg MeasurableSet (eq_univ_of_forall fun x => ?_)).mpr MeasurableSet.univ
    rw [mem_ofPred_eq]
    exact fun h2 h3 => absurd ⟨h2, h3⟩ hq

/-- Two disjoint sets can't both have the trace. -/
lemma not_both_trace {A B : Set Pl} (hAB : Disjoint A B) {α : ℝ} (hA : DiskTrace A α) (hB : DiskTrace B α) : False := by
  have h1 := hA.add hB
  rw [add_zero] at h1
  have hpi := Real.pi_pos
  obtain ⟨r, hr1, hr0, hr2⟩ := ((h1.eventually_lt_const (show (0 : ℝ) < Real.pi / 4 by positivity)).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  have hsub : ball ((1 - r / 2) • e α) (r / 2) ⊆ ((ball (0 : Pl) 1 ∩ ball (e α) r) \ A) ∪ ((ball (0 : Pl) 1 ∩ ball (e α) r) \ B) := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have h2 : z ∈ ball (0 : Pl) 1 := by
      rw [mem_ball, dist_zero_right]
      have h3 : ‖(1 - r / 2) • e α‖ = 1 - r / 2 := by rw [norm_smul, norm_e, mul_one, Real.norm_of_nonneg (by linarith)]
      have h4 := norm_le_norm_sub_add z ((1 - r / 2) • e α)
      linarith
    have h5 : z ∈ ball (e α) r := by
      rw [mem_ball, dist_eq_norm]
      have h3 : ‖(1 - r / 2) • e α - e α‖ = r / 2 := by
        rw [show (1 - r / 2) • e α - e α = (-(r / 2)) • e α by rw [sub_smul, one_smul, neg_smul]; abel, norm_smul, norm_e, mul_one,
          norm_neg, Real.norm_of_nonneg (by linarith)]
      have h4 := norm_sub_le_norm_sub_add_norm_sub z ((1 - r / 2) • e α) (e α)
      linarith
    by_cases hzA : z ∈ A
    · exact Or.inr ⟨⟨h2, h5⟩, fun hzB => Set.disjoint_left.1 hAB hzA hzB⟩
    · exact Or.inl ⟨⟨h2, h5⟩, hzA⟩
  have hfin : volume (((ball (0 : Pl) 1 ∩ ball (e α) r) \ A) ∪ ((ball (0 : Pl) 1 ∩ ball (e α) r) \ B)) ≠ ⊤ :=
    ((measure_mono (union_subset (sdiff_subset.trans inter_subset_left) (sdiff_subset.trans inter_subset_left))).trans_lt
      (measure_ball_lt_top (μ := (volume : Measure Pl)))).ne
  have h6 := (measureReal_mono hsub hfin).trans (measureReal_union_le _ _)
  rw [volume_real_ball _ (by linarith)] at h6
  rw [← add_div, div_lt_iff₀ (by positivity)] at hr1
  nlinarith

/-- At almost every angle some class has the trace. -/
theorem ae_exists_trace [Countable ι] [IsFiniteMeasure m] (hE : IsPartition (ball (0 : Pl) 1) E) (hC : 0 ≤ C)
    (hiso : Iso (ball (0 : Pl) 1) m E C) : ∀ᵐ α, ∃ i, DiskTrace (E i) α := by
  obtain ⟨C₁, -, h⟩ := rim_structure.{u} C hC one_pos
  obtain ⟨g, hg⟩ := h (m := m) isRim_unit hE hiso
  filter_upwards [ae_angle hg.trace] with α hα
  obtain ⟨i, hi⟩ := hα
  exact ⟨i, hi.fills⟩

/-- If the open disk has no mass, one class fills it. -/
theorem one_class (hE : IsPartition (ball (0 : Pl) 1) E) (hiso : Iso (ball (0 : Pl) 1) m E C) (h0 : m (ball (0 : Pl) 1) = 0) :
    ∃ i, volume (ball (0 : Pl) 1 \ E i) = 0 := by
  let U : ι → Set Pl := fun i => {x | ∃ r > 0, volume (ball x r \ E i) = 0}
  have hU : ∀ i, IsOpen (U i) := by
    intro i
    rw [Metric.isOpen_iff]
    rintro x ⟨r, hr, h⟩
    refine ⟨r / 2, by positivity, fun y hy => ⟨r / 2, by positivity, measure_mono_null (sdiff_subset_sdiff_left ?_) h⟩⟩
    exact ball_subset_ball' (by have := mem_ball.1 hy; linarith)
  have hcov : ∀ x ∈ ball (0 : Pl) 1, ∃ i, x ∈ U i := by
    intro x hx
    obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 isOpen_ball x hx
    have h2 : closedBall x (2 * (ε / 4)) ⊆ ball (0 : Pl) 1 := (closedBall_subset_ball (by linarith)).trans h1
    obtain ⟨i, hi⟩ := hiso x (ε / 4) (by positivity) h2
    refine ⟨i, ε / 4, by positivity, ?_⟩
    have h3 : m.real (closedBall x (2 * (ε / 4))) = 0 := by
      rw [measureReal_def, measure_mono_null h2 h0, ENNReal.toReal_zero]
    rw [h3, zero_pow two_ne_zero, mul_zero] at hi
    exact (measureReal_eq_zero_iff ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne).1 (le_antisymm hi measureReal_nonneg)
  have hdisj : ∀ i j x, x ∈ U i → x ∈ U j → i = j := by
    rintro i j x ⟨r, hr, h1⟩ ⟨s, hs, h2⟩
    by_contra hij
    have h3 : ball x (min r s) ⊆ (ball x r \ E i) ∪ (ball x s \ E j) := by
      intro z hz
      by_cases hzi : z ∈ E i
      · exact Or.inr ⟨ball_subset_ball (min_le_right _ _) hz, fun h => Set.disjoint_left.1 (hE.disj hij) hzi h⟩
      · exact Or.inl ⟨ball_subset_ball (min_le_left _ _) hz, hzi⟩
    have h4 := measure_mono_null h3 (measure_union_null h1 h2)
    exact (measure_ball_pos volume x (lt_min hr hs)).ne' h4
  obtain ⟨i, hi⟩ := hcov 0 (mem_ball_self one_pos)
  refine ⟨i, ?_⟩
  have hall : ball (0 : Pl) 1 ⊆ U i := by
    intro x hx
    by_contra hxi
    have hconn : IsPreconnected (ball (0 : Pl) 1) := (convex_ball _ _).isPreconnected
    obtain ⟨j, hj⟩ := hcov x hx
    have hji : j ≠ i := fun h => hxi (h ▸ hj)
    let V : Set Pl := {y | ∃ k, k ≠ i ∧ y ∈ U k}
    have hV : IsOpen V := by
      rw [isOpen_iff_mem_nhds]
      rintro y ⟨k, hk, hyk⟩
      exact mem_of_superset ((hU k).mem_nhds hyk) fun w hw => ⟨k, hk, hw⟩
    have hsub : ball (0 : Pl) 1 ⊆ U i ∪ V := by
      intro y hy
      obtain ⟨k, hk⟩ := hcov y hy
      by_cases hki : k = i
      · exact Or.inl (hki ▸ hk)
      · exact Or.inr ⟨k, hki, hk⟩
    have hne1 : (ball (0 : Pl) 1 ∩ U i).Nonempty := ⟨0, mem_ball_self one_pos, hi⟩
    have hne2 : (ball (0 : Pl) 1 ∩ V).Nonempty := ⟨x, hx, j, hji, hj⟩
    obtain ⟨y, -, hy1, k, hk, hyk⟩ := hconn (U i) V (hU i) hV hsub hne1 hne2
    exact hk (hdisj k i y hyk hy1)
  refine measure_null_of_locally_null _ fun x hx => ?_
  obtain ⟨r, hr, h1⟩ := hall hx.1
  refine ⟨ball x r ∩ (ball (0 : Pl) 1 \ E i), ?_, measure_mono_null (t := ball x r \ E i) (fun z hz => ⟨hz.1, hz.2.2⟩) h1⟩
  rw [inter_comm]
  exact inter_mem_nhdsWithin _ (ball_mem_nhds x hr)

/-- If the open disk has no mass, one class has the trace at every angle. -/
theorem one_class_trace (hE : IsPartition (ball (0 : Pl) 1) E) (hiso : Iso (ball (0 : Pl) 1) m E C) (h0 : m (ball (0 : Pl) 1) = 0) :
    ∃ i, ∀ α, DiskTrace (E i) α := by
  obtain ⟨i, hi⟩ := one_class hE hiso h0
  refine ⟨i, fun α => ?_⟩
  have h1 : ∀ r, volume.real ((ball (0 : Pl) 1 ∩ ball (e α) r) \ E i) = 0 := fun r => by
    rw [measureReal_def, measure_mono_null (sdiff_subset_sdiff_left inter_subset_left) hi, ENNReal.toReal_zero]
  simp only [DiskTrace, h1, zero_div]
  exact tendsto_const_nhds

end E99Hoop.Dens
