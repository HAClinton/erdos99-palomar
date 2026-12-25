module

public import E99Hoop.Block.CalibCut
public import E99Hoop.Dens.RimCount

@[expose] public section

/-!
# The calibration of 6.6 (helper C of Lean push HBLK)

`calibration : Calibration`. With `d = ι lam` and `f = cut`: `Dens.rim_count` for the constant fields `co i • v` bounds
`Σ_i (∫_{E i} div (f co_i v) - rimTerm_i)` by `q ∫_G f dμ ≤ q μ(G)`.

* `sum_inside`: every finite partial sum of the first terms that contains `p` is at least `m₀ ∫_{E p} rise - ∫_G ends`: `co i` times the rise of the test function in
  the strip is not negative for `i ≠ p`, and the ends cost at most `6 d` together.
* `class_main`: `∫_{E p} rise ≥ lam - 2 d - C₀ η lam`, as `E p` fills the strip up to the area `η ι lam²` and the slope is at most `C₀ / d`.
* `sum_rim`: the rim terms add up to at most `∫ D dσ + err lam`, `D` the density along the rim, by the hypothesis at `RimPoint`s.
* `density_mass`: `∫ D dσ + μ(G) ≤ μ(ℝ²)`. Together: the claim with the constant `C₀ + 8`.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Block

noncomputable section

namespace Ca

/-- The part of the derivative of the test function across the rim. -/
def rise (S : Runs) (ι : ℝ) (z : ℝ²) : ℝ := chi (ι * S.lam) S.lam (pos 0 S.φ z) * deriv (psi (ι * S.lam)) (lvl 0 S.φ z)

/-- The size of the part along the rim. -/
def ends (S : Runs) (ι : ℝ) (z : ℝ²) : ℝ := |deriv (chi (ι * S.lam) S.lam) (pos 0 S.φ z)| * psi (ι * S.lam) (lvl 0 S.φ z)

variable (S : Runs) {ι : ℝ}

theorem G_eq' (ι : ℝ) : S.G ι = rect S.φ 0 S.lam (-(3 * (ι * S.lam))) 0 := by rw [G_eq, mul_assoc]

theorem rise_continuous (ι : ℝ) : Continuous (rise S ι) :=
  ((chi_contDiff _ _).continuous.comp (continuous_pos _)).mul (((psi_contDiff _).continuous_deriv le_rfl).comp (continuous_lvl _))

theorem ends_continuous (ι : ℝ) : Continuous (ends S ι) :=
  (((chi_contDiff _ _).continuous_deriv le_rfl).abs.comp (continuous_pos _)).mul ((psi_contDiff _).continuous.comp (continuous_lvl _))

theorem integrableOn_G {f : ℝ² → ℝ} (hf : Continuous f) (ι : ℝ) : IntegrableOn f (S.G ι) := by
  obtain ⟨R, hR⟩ := (bounded_G' S ι).subset_closedBall 0
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℝ²) R)).mono_set (Set.inter_subset_right.trans hR)

theorem volume_G_lt_top (ι : ℝ) : volume (S.G ι) < ⊤ := by
  obtain ⟨R, hR⟩ := (bounded_G' S ι).subset_closedBall 0
  exact (measure_mono (Set.inter_subset_right.trans hR)).trans_lt measure_closedBall_lt_top

theorem strip_subset (hι : 0 < ι) : S.strip ι ⊆ S.G ι := by
  have hd : 0 < ι * S.lam := mul_pos hι S.lam_pos
  rintro z ⟨h1, h2, h3, h4⟩
  rw [G_eq']
  exact ⟨⟨h1, h2⟩, by linarith, by linarith⟩

theorem measurableSet_strip (ι : ℝ) : MeasurableSet (S.strip ι) := by
  have h : S.strip ι = rect S.φ 0 S.lam (-(2 * ι * S.lam)) (-(ι * S.lam)) := by
    ext z
    simp only [Runs.strip, rect, Set.mem_ofPred_eq, Set.mem_Ioo]
    tauto
  rw [h]
  exact (isOpen_rect _ _ _ _ _).measurableSet

theorem rise_nonneg (hι : 0 < ι) {z : ℝ²} (hz : z ∈ S.G ι) : 0 ≤ rise S ι z := by
  have hd : 0 < ι * S.lam := mul_pos hι S.lam_pos
  rw [G_eq'] at hz
  rw [rise, deriv_psi hz.2.2]
  exact mul_nonneg (chi_nonneg _ _ _) (deriv_up_nonneg (by linarith) _)

theorem ends_nonneg (ι : ℝ) (z : ℝ²) : 0 ≤ ends S ι z := mul_nonneg (abs_nonneg _) (psi_nonneg _ _)

/-- In the block the test function rises in the strip only, with the slope at most `C₀ / d`. -/
theorem rise_le (hι : 0 < ι) {C₀ : ℝ} (hup : ∀ a b t : ℝ, a < b → deriv (up a b) t ≤ C₀ / (b - a)) {z : ℝ²} (hz : z ∈ S.G ι) :
    rise S ι z ≤ (S.strip ι).indicator (fun _ => C₀ / (ι * S.lam)) z := by
  have hd : 0 < ι * S.lam := mul_pos hι S.lam_pos
  rw [G_eq'] at hz
  rw [rise, deriv_psi hz.2.2]
  by_cases h : z ∈ S.strip ι
  · rw [Set.indicator_of_mem h]
    have h1 := hup (-(2 * (ι * S.lam))) (-(ι * S.lam)) (lvl 0 S.φ z) (by linarith)
    rw [show -(ι * S.lam) - -(2 * (ι * S.lam)) = ι * S.lam by ring] at h1
    exact (mul_le_of_le_one_left (deriv_up_nonneg (by linarith) _) (chi_le_one _ _ _)).trans h1
  · rw [Set.indicator_of_notMem h]
    refine le_of_eq ?_
    by_cases h1 : lvl 0 S.φ z ≤ -(2 * (ι * S.lam))
    · rw [deriv_up_left (by linarith) h1, mul_zero]
    by_cases h2 : -(ι * S.lam) ≤ lvl 0 S.φ z
    · rw [deriv_up_right (by linarith) h2, mul_zero]
    push Not at h1 h2
    exact absurd ⟨hz.1.1, hz.1.2, by rw [mul_assoc]; exact h1, h2⟩ h

variable {J : Type} {E : J → Set ℝ²}

/-- **The class of the strip sees almost the whole rise.** -/
theorem class_main (hι : 0 < ι) (hι1 : ι ≤ 1 / 100) (hE : Dens.IsPartition (S.G ι) E) (p : J) {C₀ η : ℝ} (hC₀ : 0 ≤ C₀)
    (hup : ∀ a b t : ℝ, a < b → deriv (up a b) t ≤ C₀ / (b - a)) (hs : volume.real (S.strip ι \ E p) ≤ η * ι * S.lam ^ 2) :
    S.lam - 2 * (ι * S.lam) - C₀ * η * S.lam ≤ ∫ z in E p, rise S ι z := by
  have hl := S.lam_pos
  have hd : 0 < ι * S.lam := mul_pos hι hl
  have hGm : MeasurableSet (S.G ι) := (isRim S ι).isOpen.measurableSet
  have hr := integrableOn_G S (rise_continuous S ι) ι
  have hU : E p ∪ (S.G ι \ E p) = S.G ι := by
    ext z
    constructor
    · rintro (h | h)
      · exact hE.sub p h
      · exact h.1
    · intro h
      by_cases h' : z ∈ E p
      · exact Or.inl h'
      · exact Or.inr ⟨h, h'⟩
  have h1 : ∫ z in S.G ι, rise S ι z = (∫ z in E p, rise S ι z) + ∫ z in S.G ι \ E p, rise S ι z := by
    conv_lhs => rw [← hU]
    exact setIntegral_union (Set.disjoint_left.2 fun z h h' => h'.2 h) (hGm.diff (hE.meas p)) (hr.mono_set (hE.sub p)) (hr.mono_set fun z h => h.1)
  have h2 : S.lam - 2 * (ι * S.lam) ≤ ∫ z in S.G ι, rise S ι z := by
    rw [G_eq']
    exact integral_main S.φ hd (by nlinarith)
  have hfin : volume (S.G ι \ E p) ≠ ⊤ := ((measure_mono (show S.G ι \ E p ⊆ S.G ι from fun z h => h.1)).trans_lt (volume_G_lt_top S ι)).ne
  have h3 : ∫ z in S.G ι \ E p, rise S ι z ≤ C₀ * η * S.lam := by
    calc ∫ z in S.G ι \ E p, rise S ι z ≤ ∫ z in S.G ι \ E p, (S.strip ι).indicator (fun _ => C₀ / (ι * S.lam)) z := by
          refine setIntegral_mono_on (hr.mono_set fun z h => h.1) ?_ (hGm.diff (hE.meas p)) fun z hz => rise_le S hι hup hz.1
          exact (integrableOn_const (hs := hfin)).indicator (measurableSet_strip S ι)
      _ = volume.real ((S.G ι \ E p) ∩ S.strip ι) * (C₀ / (ι * S.lam)) := by
          rw [setIntegral_indicator (measurableSet_strip S ι), setIntegral_const, smul_eq_mul]
      _ ≤ (η * ι * S.lam ^ 2) * (C₀ / (ι * S.lam)) := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ hs) (by positivity)
          refine measureReal_mono (fun z h => ⟨h.2, h.1.2⟩) ?_
          exact ((measure_mono (show S.strip ι \ E p ⊆ S.G ι from fun z h => strip_subset S hι h.1)).trans_lt (volume_G_lt_top S ι)).ne
      _ = C₀ * η * S.lam := by
          field_simp
  linarith

/-- **The inside of the block**: the partial sums of the divergences. -/
theorem sum_inside (hι : 0 < ι) (hE : Dens.IsPartition (S.G ι) E) (p : J) {co : J → ℝ} (hco : ∀ i, 0 ≤ co i ∧ co i ≤ 1) (hcp : co p = 1)
    {v : ℝ²} (hv : ‖v‖ ≤ 1) {m₀ : ℝ} (hm : 0 ≤ m₀) (hvm : (inner ℝ v S.ν : ℝ) = m₀) (I : Finset J) (hp : p ∈ I) :
    m₀ * (∫ z in E p, rise S ι z) - ∫ z in S.G ι, ends S ι z ≤
      ∑ i ∈ I, ∫ z in E i, Dens.divg (fun z => cut S.φ (ι * S.lam) S.lam z • (co i • v)) z := by
  have hr := integrableOn_G S (rise_continuous S ι) ι
  have he := integrableOn_G S (ends_continuous S ι) ι
  have hf := cut_isTest S hι
  have h1 : ∀ i, co i * m₀ * (∫ z in E i, rise S ι z) - ∫ z in E i, ends S ι z ≤
      ∫ z in E i, Dens.divg (fun z => cut S.φ (ι * S.lam) S.lam z • (co i • v)) z := by
    intro i
    rw [← integral_const_mul, ← integral_sub ((hr.mono_set (hE.sub i)).const_mul _) (he.mono_set (hE.sub i))]
    simp_rw [divg_smul_const hf.diff]
    refine setIntegral_mono_on (((hr.mono_set (hE.sub i)).const_mul _).sub (he.mono_set (hE.sub i))) (hf.integrable_fderiv_apply _).integrableOn
      (hE.meas i) fun z _ => ?_
    have h2 : (inner ℝ v (e (S.φ + π / 2)) : ℝ) = m₀ := hvm
    have h3 : |(inner ℝ v (e S.φ) : ℝ)| ≤ 1 := by
      have := abs_real_inner_le_norm v (e S.φ)
      rw [norm_e, mul_one] at this
      exact this.trans hv
    have h4 : -ends S ι z ≤ co i * inner ℝ v (e S.φ) * (deriv (chi (ι * S.lam) S.lam) (pos 0 S.φ z) * psi (ι * S.lam) (lvl 0 S.φ z)) := by
      have h5 : |co i * inner ℝ v (e S.φ) * (deriv (chi (ι * S.lam) S.lam) (pos 0 S.φ z) * psi (ι * S.lam) (lvl 0 S.φ z))| ≤ ends S ι z := by
        rw [abs_mul, abs_mul (deriv _ _), abs_of_nonneg (psi_nonneg _ _), abs_mul, abs_of_nonneg (hco i).1]
        exact mul_le_of_le_one_left (ends_nonneg S ι z) (mul_le_one₀ (hco i).2 (abs_nonneg _) h3)
      exact (abs_le.1 h5).1
    rw [fderiv_cut, real_inner_smul_left, real_inner_smul_left, h2]
    change co i * m₀ * rise S ι z - ends S ι z ≤ co i * inner ℝ v (e S.φ) * _ + co i * m₀ * rise S ι z
    linarith
  have h2 : ∑ i ∈ I, ∫ z in E i, ends S ι z ≤ ∫ z in S.G ι, ends S ι z := by
    rw [← integral_biUnion_finset I (fun i _ => hE.meas i) (fun i _ j _ hij => hE.disj hij) fun i _ => he.mono_set (hE.sub i)]
    exact setIntegral_mono_set he (ae_of_all _ (ends_nonneg S ι)) (ae_of_all _ (Set.iUnion₂_subset fun i _ => hE.sub i))
  have h3 : m₀ * ∫ z in E p, rise S ι z ≤ ∑ i ∈ I, co i * m₀ * ∫ z in E i, rise S ι z := by
    have h4 := Finset.single_le_sum (f := fun i => co i * m₀ * ∫ z in E i, rise S ι z) (s := I) (fun i _ => mul_nonneg (mul_nonneg (hco i).1 hm)
      (setIntegral_nonneg (hE.meas i) fun z hz => rise_nonneg S hι (hE.sub i hz))) hp
    simp only [hcp, one_mul] at h4
    exact h4
  have h4 := Finset.sum_le_sum fun i (_ : i ∈ I) => h1 i
  rw [Finset.sum_sub_distrib] at h4
  linarith

/-- **The rim**: the partial sums of the rim terms. -/
theorem sum_rim (hι : 0 < ι) {μ : Measure ℝ²} [IsFiniteMeasure μ] {C₁ : ℝ} {g : J → ℝ² → ℝ²}
    (hg : Dens.RimStructure (S.G ι) (S.G' ι) μ (S.σ ι) (fun _ => S.ν) E C₁ g) {co : J → ℝ} (hco : ∀ i, 0 ≤ co i ∧ co i ≤ 1)
    {v : ℝ²} {m₀ err : ℝ} (hm : 0 ≤ m₀) (hvm : (inner ℝ v S.ν : ℝ) = m₀) (he : 0 ≤ err)
    (hrim : ∀ (x : ℝ²) (i : J) (D : ℝ), RimPoint S ι μ (E i) x →
      Tendsto (fun r : ℝ => μ.real (Metric.closedBall x r) / (2 * r)) (𝓝[>] 0) (𝓝 D) → co i * m₀ ≤ D + err) (I : Finset J) :
    ∑ i ∈ I, Dens.rimTerm (S.σ ι) (fun _ => S.ν) g (cut S.φ (ι * S.lam) S.lam) (fun i _ => co i • v) i ≤
      ∫ x, (μ.rnDeriv (S.σ ι) x).toReal ∂(S.σ ι) + err * S.lam := by
  have := sigma_finite S ι
  have hf := cut_isTest S hι
  have hK : ∀ i, MeasurableSet {z | g i z = S.ν} := fun i => hg.meas i (measurableSet_singleton _)
  have hint : ∀ i, Integrable (fun z => cut S.φ (ι * S.lam) S.lam z * inner ℝ (co i • v) S.ν) (S.σ ι) := fun i => (hf.integrable _).mul_const _
  have hν : S.ν ≠ 0 := by
    intro h
    have h1 := norm_e (S.φ + π / 2)
    rw [show e (S.φ + π / 2) = 0 from h, norm_zero] at h1
    exact zero_ne_one h1
  have h1 : ∑ i ∈ I, Dens.rimTerm (S.σ ι) (fun _ => S.ν) g (cut S.φ (ι * S.lam) S.lam) (fun i _ => co i • v) i =
      ∫ z, ∑ i ∈ I, {z | g i z = S.ν}.indicator (fun z => cut S.φ (ι * S.lam) S.lam z * inner ℝ (co i • v) S.ν) z ∂(S.σ ι) := by
    rw [integral_finsetSum I fun i _ => (hint i).indicator (hK i)]
    exact Finset.sum_congr rfl fun i _ => (integral_indicator (hK i)).symm
  have h2 : ∫ x, ((μ.rnDeriv (S.σ ι) x).toReal + err) ∂(S.σ ι) = ∫ x, (μ.rnDeriv (S.σ ι) x).toReal ∂(S.σ ι) + err * S.lam := by
    rw [integral_add (integrable_density S ι μ) (integrable_const _), integral_const, sigma_univ S hι, smul_eq_mul, mul_comm S.lam]
  rw [h1, ← h2]
  refine integral_mono_ae (integrable_finsetSum _ fun i _ => (hint i).indicator (hK i)) ((integrable_density S ι μ).add (integrable_const _)) ?_
  filter_upwards [hg.trace, ae_rim S ι, tendsto_density S ι μ, inner_zero S ι μ] with x h3 h4 h5 h6
  obtain ⟨i, hi⟩ := h3
  have h7 := hrim x i _ ⟨h4.1, h4.2, h6, hi.fills⟩ h5
  have h8 : 0 ≤ (μ.rnDeriv (S.σ ι) x).toReal + err := add_nonneg ENNReal.toReal_nonneg he
  have h0 := cut_nonneg S.φ (ι * S.lam) S.lam x
  have h9 : ∀ l ∈ I, l ≠ i → {z | g l z = S.ν}.indicator (fun z => cut S.φ (ι * S.lam) S.lam z * inner ℝ (co l • v) S.ν) x = 0 := by
    intro l _ hl
    refine Set.indicator_of_notMem (fun h => hν ?_) _
    rw [← show g l x = S.ν from h]
    exact hi.other l hl
  by_cases hiI : i ∈ I
  · rw [Finset.sum_eq_single_of_mem i hiI h9, Set.indicator_of_mem (show x ∈ {z | g i z = S.ν} from hi.dens), real_inner_smul_left, hvm]
    calc cut S.φ (ι * S.lam) S.lam x * (co i * m₀) ≤ 1 * (co i * m₀) :=
          mul_le_mul_of_nonneg_right (cut_le_one _ _ _ _) (mul_nonneg (hco i).1 hm)
      _ ≤ _ := by rw [one_mul]; exact h7
  · rw [Finset.sum_eq_zero fun l hl => h9 l hl fun h => hiI (h ▸ hl)]
    exact h8

end Ca

open Ca in
/-- **The calibration** (6.6): under the jump condition at the boundaries and the trace condition at the rim the measure of the block and its rim is at
least `m₀ lam`, up to the errors. -/
theorem calibration : Calibration := by
  obtain ⟨C₀, hC₀, hup⟩ := exists_deriv_up_le
  refine ⟨C₀ + 8, by linarith, ?_⟩
  intro S ι η m₀ q err μ _ J _ E p co v hι hι1 hη hm hq he hE hiso hs hco hcp hv hvm hjump hrim
  obtain ⟨C', hC', hiso⟩ := hiso
  have hl := S.lam_pos
  have hd : 0 < ι * S.lam := mul_pos hι hl
  have hR := isRim S ι
  have := sigma_finite S ι
  have hGm : MeasurableSet (S.G ι) := hR.isOpen.measurableSet
  have hiso' : Dens.Iso (S.G ι) μ E C' := by
    intro x r hr hb
    obtain ⟨i, hi⟩ := hiso x r hr hb
    refine ⟨i, ?_⟩
    rwa [measureReal_restrict_apply Metric.isClosed_closedBall.measurableSet, Set.inter_eq_left.2 hb] at hi
  obtain ⟨C₁, -, hC₁⟩ := Dens.rim_structure.{0} C' hC' one_pos
  obtain ⟨g, hg⟩ := hC₁ hR hE hiso'
  have hf := cut_isTest S hι
  have hvc : ∀ i, ‖co i • v‖ ≤ 1 := fun i => by
    rw [norm_smul, Real.norm_of_nonneg (hco i).1]
    exact mul_le_one₀ (hco i).2 (norm_nonneg _) hv
  obtain ⟨T, hT, hTq⟩ := Dens.rim_count hGm hg (V := fun i _ => co i • v) (fun i => contDiff_const) zero_le_one (fun i x _ => hvc i) hf
    (cut_nonneg _ _ _) (q := q) (by linarith) (by
      filter_upwards [hjump, ae_restrict_mem hGm] with x hx hxG i j hij
      have h1 := hx i j (g i x) hxG hij.ne hij.ne_zero hij.flat hij.fills_left hij.fills_right
      rw [← sub_smul, real_inner_smul_left]
      exact h1)
  have h1 : ∫ x in S.G ι, cut S.φ (ι * S.lam) S.lam x ∂μ ≤ μ.real (S.G ι) := by
    calc ∫ x in S.G ι, cut S.φ (ι * S.lam) S.lam x ∂μ ≤ ∫ _x in S.G ι, (1 : ℝ) ∂μ :=
          integral_mono (hf.integrable _) (integrable_const _) (cut_le_one _ _ _)
      _ = μ.real (S.G ι) := by rw [setIntegral_const, smul_eq_mul, mul_one]
  have h2 : m₀ * (∫ z in E p, rise S ι z) - (∫ z in S.G ι, ends S ι z) - (∫ x, (μ.rnDeriv (S.σ ι) x).toReal ∂(S.σ ι) + err * S.lam) ≤ T := by
    refine ge_of_tendsto hT ?_
    filter_upwards [eventually_ge_atTop {p}] with I hI
    rw [Finset.sum_sub_distrib]
    exact sub_le_sub (sum_inside S hι hE p hco hcp hv hm hvm I (hI (Finset.mem_singleton_self p))) (sum_rim S hι hg hco hm hvm he hrim I)
  have h3 := class_main S hι hι1 hE p hC₀ hup hs
  have h4 : ∫ z in S.G ι, ends S ι z ≤ 6 * (ι * S.lam) := by
    rw [G_eq']
    exact integral_ends S.φ hd (by nlinarith)
  have h5 := density_mass S ι μ
  have h6 : 0 ≤ ∫ x, (μ.rnDeriv (S.σ ι) x).toReal ∂(S.σ ι) := integral_nonneg fun x => ENNReal.toReal_nonneg
  have hm1 : m₀ ≤ 1 := by
    have h7 := real_inner_le_norm v S.ν
    rw [hvm, show ‖S.ν‖ = 1 from norm_e _, mul_one] at h7
    exact h7.trans hv
  have h8 : m₀ * S.lam - 2 * (ι * S.lam) - C₀ * η * S.lam ≤ m₀ * ∫ z in E p, rise S ι z := by
    have h9 := mul_le_mul_of_nonneg_left h3 hm
    have h10 : 0 ≤ C₀ * η * S.lam := by positivity
    nlinarith [mul_nonneg (sub_nonneg.2 hm1) hd.le, mul_nonneg (sub_nonneg.2 hm1) h10]
  have h9 : q * ∫ x in S.G ι, cut S.φ (ι * S.lam) S.lam x ∂μ ≤ q * μ.real (S.G ι) := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h10 : q * (∫ x, (μ.rnDeriv (S.σ ι) x).toReal ∂(S.σ ι) + μ.real (S.G ι)) ≤ q * μ.real Set.univ := mul_le_mul_of_nonneg_left h5 (by linarith)
  have h11 : ∫ x, (μ.rnDeriv (S.σ ι) x).toReal ∂(S.σ ι) ≤ q * ∫ x, (μ.rnDeriv (S.σ ι) x).toReal ∂(S.σ ι) := le_mul_of_one_le_left h6 hq
  have h12 : (err + (C₀ + 8) * (ι + η)) * S.lam = err * S.lam + C₀ * η * S.lam + 8 * (ι * S.lam) + (C₀ * (ι * S.lam) + 8 * (η * S.lam)) := by ring
  have h13 : 0 ≤ C₀ * (ι * S.lam) + 8 * (η * S.lam) := by positivity
  rw [h12]
  rw [mul_add] at h10
  linarith

end

end E99Hoop.Block
