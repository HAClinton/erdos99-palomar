module

public import E99Hoop.Dens.Defs
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

/-! # P0: labelled clean disks give a partition with `Iso`

A disk is clean when it lies in `G` and carries mass at most `ϑ` times its radius. Clean disks carry labels, and two clean disks
of comparable size with a large common disk have one label. The class `i` is the set of the points all of whose small concentric
disks are clean (with `ϑ / 8`) and labelled `i`. Then the classes are Borel, disjoint, cover `G` up to area 0, and satisfy `Iso`
with the constant `1600 π / ϑ²`.

Lean push HDENS, 2026-12-22. -/

open MeasureTheory Metric Set Filter Topology

namespace E99Hoop.Dens

variable {ι : Type*} {G : Set Pl} {m : Measure Pl} {ϑ : ℝ} {lab : Pl → ℝ → ι}

/-- The disk `B̄(y, s)` lies in `G` and has mass at most `ϑ s`. -/
def Clean (G : Set Pl) (m : Measure Pl) (ϑ : ℝ) (y : Pl) (s : ℝ) : Prop :=
  0 < s ∧ closedBall y s ⊆ G ∧ m.real (closedBall y s) ≤ ϑ * s

/-- Two clean disks of comparable size with a large common disk have one label. -/
def Compat (G : Set Pl) (m : Measure Pl) (ϑ : ℝ) (lab : Pl → ℝ → ι) : Prop :=
  ∀ y s y' s', Clean G m ϑ y s → Clean G m ϑ y' s' → s / 2 ≤ s' → s' ≤ s →
    (∃ w, closedBall w (3 * s' / 4) ⊆ closedBall y s ∩ closedBall y' s') → lab y s = lab y' s'

/-- The points all of whose disks of radius less than `δ` are clean with the constant `ϑ / 8`. -/
def goodSet (G : Set Pl) (m : Measure Pl) (ϑ δ : ℝ) : Set Pl :=
  {x | ∀ s, 0 < s → s < δ → Clean G m (ϑ / 8) x s}

/-- The class `i`: all small concentric disks are clean (with `ϑ / 8`) and have the label `i`. -/
def classOf (G : Set Pl) (m : Measure Pl) (ϑ : ℝ) (lab : Pl → ℝ → ι) (i : ι) : Set Pl :=
  {x | ∃ δ > 0, ∀ s, 0 < s → s < δ → Clean G m (ϑ / 8) x s ∧ lab x s = i}

lemma Clean.weaken (hϑ : 0 < ϑ) {y : Pl} {s : ℝ} (h : Clean G m (ϑ / 8) y s) : Clean G m ϑ y s := by
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  have := h.1
  nlinarith [mul_pos hϑ this]

/-- On a good point the label doesn't depend on the radius. -/
lemma lab_eq_of_good (hϑ : 0 < ϑ) (hc : Compat G m ϑ lab) {x : Pl} {δ : ℝ} (hx : x ∈ goodSet G m ϑ δ)
    {s s' : ℝ} (hs' : 0 < s') (hss : s' ≤ s) (hs : s < δ) : lab x s = lab x s' := by
  have key : ∀ n : ℕ, ∀ t, s / 2 ^ n ≤ t → 0 < t → t ≤ s → lab x s = lab x t := by
    intro n
    induction n with
    | zero =>
      intro t h1 _ h3
      have : t = s := le_antisymm h3 (by simpa using h1)
      rw [this]
    | succ n ih =>
      intro t h1 h2 h3
      by_cases h : s / 2 ^ n ≤ t
      · exact ih t h h2 h3
      push Not at h
      have h4 : t ≤ min (2 * t) s := le_min (by linarith) h3
      have h5 : 0 < min (2 * t) s := lt_of_lt_of_le h2 h4
      have h6 : s / 2 ^ n ≤ min (2 * t) s := by
        refine le_min ?_ ?_
        · have : s / 2 ^ (n + 1) = s / 2 ^ n / 2 := by rw [pow_succ]; field_simp
          linarith
        · exact div_le_self (by linarith) (one_le_pow₀ (by norm_num))
      rw [ih _ h6 h5 (min_le_right _ _)]
      refine hc _ _ _ _ ((hx _ h5 (lt_of_le_of_lt (min_le_right _ _) hs)).weaken hϑ)
        ((hx _ h2 (lt_of_le_of_lt h3 hs)).weaken hϑ) ?_ h4 ⟨x, ?_⟩
      · have := min_le_left (2 * t) s
        linarith
      · exact subset_inter (closedBall_subset_closedBall (by linarith)) (closedBall_subset_closedBall (by linarith))
  obtain ⟨n, hn⟩ := exists_nat_gt (s / s')
  refine key n s' ?_ hs' hss
  have h2 : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  rw [div_le_iff₀ (by positivity)]
  have h3 := (div_lt_iff₀ hs').1 (hn.trans h2)
  linarith [mul_comm s' ((2 : ℝ) ^ n)]

/-- A good point belongs to the class of any one of its small disks. -/
lemma mem_classOf_of_good (hϑ : 0 < ϑ) (hc : Compat G m ϑ lab) {x : Pl} {δ s : ℝ} (hx : x ∈ goodSet G m ϑ δ)
    (hs : 0 < s) (hsδ : s < δ) : x ∈ classOf G m ϑ lab (lab x s) :=
  ⟨s, hs, fun t ht hts => ⟨hx t ht (hts.trans hsδ), (lab_eq_of_good hϑ hc hx ht hts.le hsδ).symm⟩⟩

lemma lab_of_mem_classOf (hϑ : 0 < ϑ) (hc : Compat G m ϑ lab) {x : Pl} {δ s : ℝ} (hx : x ∈ goodSet G m ϑ δ)
    (hs : 0 < s) (hsδ : s < δ) {i : ι} (hi : x ∈ classOf G m ϑ lab i) : lab x s = i := by
  obtain ⟨η, hη, h⟩ := hi
  have h1 : 0 < min (η / 2) s := lt_min (by linarith) hs
  rw [lab_eq_of_good hϑ hc hx h1 (min_le_right _ _) hsδ]
  exact (h _ h1 (lt_of_le_of_lt (min_le_left _ _) (by linarith))).2

lemma classOf_disjoint : Pairwise (Function.onFun Disjoint (classOf G m ϑ lab)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  rintro x ⟨δ, hδ, h⟩ ⟨δ', hδ', h'⟩
  have h1 : 0 < min δ δ' / 2 := by have := lt_min hδ hδ'; linarith
  have h2 : min δ δ' / 2 < min δ δ' := by linarith
  exact hij ((h _ h1 (h2.trans_le (min_le_left _ _))).2.symm.trans (h' _ h1 (h2.trans_le (min_le_right _ _))).2)

lemma classOf_subset (i : ι) : classOf G m ϑ lab i ⊆ G := by
  rintro x ⟨δ, hδ, h⟩
  exact (h (δ / 2) (by linarith) (by linarith)).1.2.1 (mem_closedBall_self (by linarith))

/-- Almost every point of `G` is good at a small scale. -/
lemma ae_good [IsFiniteMeasure m] (hG : IsOpen G) (hϑ : 0 < ϑ) :
    ∀ᵐ x ∂(volume : Measure Pl), x ∈ G → ∃ δ > 0, x ∈ goodSet G m ϑ δ := by
  filter_upwards [ae_mass_div_tendsto_zero m] with x hx hxG
  obtain ⟨ε, hε, hεG⟩ := Metric.isOpen_iff.1 hG x hxG
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, m.real (closedBall x r) / r < ϑ / 8 := hx.eventually_lt_const (by linarith)
  obtain ⟨η, hη, h⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h1
  have hη : 0 < η := hη
  refine ⟨min ε η, lt_min hε hη, fun s hs hs' => ⟨hs, ?_, ?_⟩⟩
  · exact (closedBall_subset_ball (hs'.trans_le (min_le_left _ _))).trans hεG
  · have h2 : m.real (closedBall x s) / s < ϑ / 8 := h ⟨hs, hs'.trans_le (min_le_right _ _)⟩
    exact ((div_lt_iff₀ hs).1 h2).le

lemma isOpen_setOf_closedBall_subset (hG : IsOpen G) (q : ℝ) : IsOpen {x : Pl | closedBall x q ⊆ G} := by
  rw [Metric.isOpen_iff]
  intro x hx
  obtain ⟨δ, hδ, h⟩ := (isCompact_closedBall x q).exists_cthickening_subset_open hG hx
  refine ⟨δ, hδ, fun y hy z hz => h ?_⟩
  refine mem_cthickening_of_dist_le z (z + (x - y)) δ _ ?_ ?_
  · rw [mem_closedBall, dist_eq_norm] at hz ⊢
    rwa [show z + (x - y) - x = z - y by abel]
  · rw [mem_ball, dist_eq_norm] at hy
    rw [dist_eq_norm, show z - (z + (x - y)) = y - x by abel]
    exact hy.le

lemma goodSet_measurable [IsFiniteMeasure m] (hG : IsOpen G) (hϑ : 0 < ϑ) (δ : ℝ) : MeasurableSet (goodSet G m ϑ δ) := by
  have h : goodSet G m ϑ δ = ⋂ q : ℚ, {x : Pl | 0 < (q : ℝ) → (q : ℝ) < δ →
      closedBall x q ⊆ G ∧ m.real (closedBall x q) ≤ ϑ / 8 * q} := by
    ext x
    simp only [goodSet, mem_ofPred_eq, mem_iInter]
    constructor
    · intro h q h1 h2
      exact (h q h1 h2).2
    · intro h s h1 h2
      refine ⟨h1, ?_, ?_⟩
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h2
        exact (closedBall_subset_closedBall hq1.le).trans (h q (h1.trans hq1) hq2).1
      · refine le_of_forall_pos_le_add fun ε hε => ?_
        have h0 : 0 < 8 * ε / ϑ := by positivity
        have h3 : s < min δ (s + 8 * ε / ϑ) := lt_min h2 (by linarith)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h3
        have h4 := (h q (h1.trans hq1) (hq2.trans_le (min_le_left _ _))).2
        have h5 : (q : ℝ) ≤ s + 8 * ε / ϑ := (hq2.trans_le (min_le_right _ _)).le
        calc m.real (closedBall x s) ≤ m.real (closedBall x q) := measureReal_mono (closedBall_subset_closedBall hq1.le)
          _ ≤ ϑ / 8 * q := h4
          _ ≤ ϑ / 8 * (s + 8 * ε / ϑ) := by gcongr
          _ = ϑ / 8 * s + ε := by field_simp
  rw [h]
  refine MeasurableSet.iInter fun q => ?_
  by_cases h1 : 0 < (q : ℝ) ∧ (q : ℝ) < δ
  · simp only [h1.1, h1.2, forall_const]
    exact (isOpen_setOf_closedBall_subset hG q).measurableSet.inter
      (measurableSet_le (measurable_mass m q).ennreal_toReal measurable_const)
  · refine (congrArg MeasurableSet (eq_univ_of_forall fun x => ?_)).mpr MeasurableSet.univ
    rw [mem_ofPred_eq]
    exact fun h2 h3 => absurd ⟨h2, h3⟩ h1

lemma classOf_measurable [IsFiniteMeasure m] (hG : IsOpen G) (hϑ : 0 < ϑ) (hc : Compat G m ϑ lab) (i : ι) :
    MeasurableSet (classOf G m ϑ lab i) := by
  let d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hd : ∀ n, 0 < d n := fun n => by positivity
  have h : classOf G m ϑ lab i = ⋃ n : ℕ, (goodSet G m ϑ (d n) ∩
      ⋃ x ∈ classOf G m ϑ lab i ∩ goodSet G m ϑ (d n), ball x (d n / 8)) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨δ, hδ, hx'⟩ := id hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      have h1 : x ∈ goodSet G m ϑ (d n) := fun s h1 h2 => (hx' s h1 (h2.trans hn)).1
      exact ⟨n, h1, x, ⟨hx, h1⟩, mem_ball_self (by have := hd n; linarith)⟩
    · rintro ⟨n, h1, y, ⟨h2, h3⟩, h4⟩
      have hdn := hd n
      have e1 : lab y (d n / 2) = i := lab_of_mem_classOf hϑ hc h3 (by linarith) (by linarith) h2
      have e2 : lab x (d n / 2) = lab y (d n / 2) := by
        refine hc _ _ _ _ ((h1 _ (by linarith) (by linarith)).weaken hϑ) ((h3 _ (by linarith) (by linarith)).weaken hϑ)
          (by linarith) le_rfl ⟨x, subset_inter (closedBall_subset_closedBall (by linarith)) ?_⟩
        refine closedBall_subset_closedBall' ?_
        have := mem_ball.1 h4
        linarith
      have := mem_classOf_of_good hϑ hc h1 (s := d n / 2) (by linarith) (by linarith)
      rwa [e2, e1] at this
  rw [h]
  exact MeasurableSet.iUnion fun n => (goodSet_measurable hG hϑ _).inter
    (isOpen_biUnion fun _ _ => isOpen_ball).measurableSet

/-- The classes of a compatible labelling are a partition of `G` up to area 0. -/
theorem classOf_isPartition [IsFiniteMeasure m] (hG : IsOpen G) (hϑ : 0 < ϑ) (hc : Compat G m ϑ lab) :
    IsPartition G (classOf G m ϑ lab) where
  meas := classOf_measurable hG hϑ hc
  disj := classOf_disjoint
  sub := classOf_subset
  cover := by
    have h := ae_good (m := m) hG hϑ
    rw [ae_iff] at h
    refine measure_mono_null ?_ h
    rintro x ⟨hxG, hx⟩ h1
    obtain ⟨δ, hδ, h2⟩ := h1 hxG
    exact hx (mem_iUnion.2 ⟨_, mem_classOf_of_good hϑ hc h2 (s := δ / 2) (by linarith) (by linarith)⟩)

/-- A set of centres of disks heavier than `k` times their radius, all inside one set of mass `M`, has area at most `25 π (M/k)²`. -/
lemma area_heavy_le [IsFiniteMeasure m] {T B : Set Pl} {R k : ℝ} (hk : 0 < k)
    (h : ∀ z ∈ T, ∃ t, 0 < t ∧ t ≤ R ∧ closedBall z t ⊆ B ∧ k * t ≤ m.real (closedBall z t)) :
    volume T ≤ ENNReal.ofReal (25 * Real.pi / k ^ 2 * m.real B ^ 2) := by
  choose! t ht0 htR htB htm using h
  obtain ⟨u, huT, hud, hu⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall T (fun z => z) t R htR 5 (by norm_num)
  have hcount : u.Countable := by
    refine hud.countable_of_nonempty_interior fun z hz => ?_
    exact ⟨z, ball_subset_interior_closedBall (mem_ball_self (ht0 z (huT hz)))⟩
  have h1 : T ⊆ ⋃ z ∈ u, closedBall z (5 * t z) := by
    intro z hz
    obtain ⟨b, hb, hzb⟩ := hu z hz
    exact mem_biUnion hb (hzb (mem_closedBall_self (ht0 z hz).le))
  have : Countable u := hcount.to_subtype
  set S : ENNReal := ∑' z : u, ENNReal.ofReal (t z) with hS
  have hSM : S ≤ ENNReal.ofReal (m.real B / k) := by
    have h2 : ∀ z : u, ENNReal.ofReal (t z) ≤ ENNReal.ofReal (1 / k) * m (closedBall (z : Pl) (t z)) := by
      intro z
      have h3 := htm z (huT z.2)
      rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hk]
      linarith
    calc S ≤ ∑' z : u, ENNReal.ofReal (1 / k) * m (closedBall (z : Pl) (t z)) := ENNReal.tsum_le_tsum h2
      _ = ENNReal.ofReal (1 / k) * ∑' z : u, m (closedBall (z : Pl) (t z)) := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (1 / k) * m (⋃ z ∈ u, closedBall z (t z)) := by
          rw [measure_biUnion hcount hud fun z _ => isClosed_closedBall.measurableSet]
      _ ≤ ENNReal.ofReal (1 / k) * m B := by
          gcongr
          exact iUnion₂_subset fun z hz => htB z (huT hz)
      _ = ENNReal.ofReal (m.real B / k) := by
          rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  calc volume T ≤ volume (⋃ z ∈ u, closedBall z (5 * t z)) := measure_mono h1
    _ ≤ ∑' z : u, volume (closedBall (z : Pl) (5 * t z)) := measure_biUnion_le _ hcount _
    _ ≤ ∑' z : u, ENNReal.ofReal (25 * Real.pi) * (ENNReal.ofReal (t z) * S) := by
        refine ENNReal.tsum_le_tsum fun z => ?_
        have h0 := (ht0 z (huT z.2)).le
        have h3 : volume (closedBall (z : Pl) (5 * t z)) =
            ENNReal.ofReal (25 * Real.pi) * (ENNReal.ofReal (t z) * ENNReal.ofReal (t z)) := by
          rw [← ofReal_measureReal measure_closedBall_lt_top.ne, volume_real_closedBall _ (by linarith), ← ENNReal.ofReal_mul h0,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
        rw [h3]
        gcongr
        rw [hS]
        exact ENNReal.le_tsum (f := fun z : u => ENNReal.ofReal (t z)) z
    _ = ENNReal.ofReal (25 * Real.pi) * (S * S) := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ ≤ ENNReal.ofReal (25 * Real.pi) * (ENNReal.ofReal (m.real B / k) * ENNReal.ofReal (m.real B / k)) := by gcongr
    _ = ENNReal.ofReal (25 * Real.pi / k ^ 2 * m.real B ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

/-- **P0.** The classes of a compatible labelling satisfy `Iso`. -/
theorem iso_of_labels [IsFiniteMeasure m] (hϑ : 0 < ϑ) (hc : Compat G m ϑ lab) :
    Iso G m (classOf G m ϑ lab) (1600 * Real.pi / ϑ ^ 2) := by
  intro x r hr hG
  have hpi := Real.pi_pos
  by_cases hcl : m.real (closedBall x (2 * r)) ≤ ϑ * (2 * r)
  · refine ⟨lab x (2 * r), ?_⟩
    have hx : Clean G m ϑ x (2 * r) := ⟨by linarith, hG, hcl⟩
    have h1 : volume (ball x r \ classOf G m ϑ lab (lab x (2 * r))) ≤
        ENNReal.ofReal (25 * Real.pi / (ϑ / 8) ^ 2 * m.real (closedBall x (2 * r)) ^ 2) := by
      refine area_heavy_le (R := r) (by linarith) ?_
      rintro z ⟨hz, hzc⟩
      have hzr : dist z x < r := mem_ball.1 hz
      by_contra! hcon
      have hsub : ∀ t ≤ r, closedBall z t ⊆ closedBall x (2 * r) := fun t ht =>
        closedBall_subset_closedBall' (by linarith)
      have hz1 : ∀ t, 0 < t → t ≤ r → Clean G m (ϑ / 8) z t := fun t ht0 htr =>
        ⟨ht0, (hsub t htr).trans hG, (hcon t ht0 htr (hsub t htr)).le⟩
      have hz2 : z ∈ goodSet G m ϑ r := fun s h1 h2 => hz1 s h1 h2.le
      have e1 : lab x (2 * r) = lab z r := by
        refine hc _ _ _ _ hx ((hz1 r hr le_rfl).weaken hϑ) (by linarith) (by linarith) ⟨z, ?_⟩
        exact subset_inter (hsub _ (by linarith)) (closedBall_subset_closedBall (by linarith))
      have e2 : lab z r = lab z (r / 2) := by
        refine hc _ _ _ _ ((hz1 r hr le_rfl).weaken hϑ) ((hz1 (r / 2) (by linarith) (by linarith)).weaken hϑ)
          le_rfl (by linarith) ⟨z, ?_⟩
        exact subset_inter (closedBall_subset_closedBall (by linarith)) (closedBall_subset_closedBall (by linarith))
      have := mem_classOf_of_good hϑ hc hz2 (s := r / 2) (by linarith) (by linarith)
      rw [← e2, ← e1] at this
      exact hzc this
    rw [measureReal_def]
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h1).trans (le_of_eq ?_)
    field_simp
    ring
  · push Not at hcl
    refine ⟨lab x (2 * r), ?_⟩
    have h1 : volume.real (ball x r \ classOf G m ϑ lab (lab x (2 * r))) ≤ Real.pi * r ^ 2 := by
      rw [← volume_real_ball x hr.le]
      exact measureReal_mono sdiff_subset measure_ball_lt_top.ne
    refine h1.trans ?_
    have h2 : r ^ 2 * ϑ ^ 2 ≤ m.real (closedBall x (2 * r)) ^ 2 := by
      rw [← mul_pow]
      have : 0 < r * ϑ := by positivity
      exact pow_le_pow_left₀ this.le (by nlinarith) 2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hpi.le, sq_nonneg (m.real (closedBall x (2 * r)))]

end E99Hoop.Dens
