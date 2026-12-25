module

public import E99Hoop.Interfaces.HoopLimit
public import E99Hoop.Interfaces.RimFacts
public import E99Hoop.Interfaces.WallFacts
public import E99Hoop.Interfaces.CountEnd
public import E99Hoop.Interfaces.PairStructure
public import E99Hoop.Interfaces.SectionOne

@[expose] public section

/-!
# The skeleton: `erdos_99` from the interfaces

`erdos_99_of_interfaces`: the formal-conjectures statement from the statements that are left to prove, each a hypothesis. Proved here:
* `Section1` and "long bare hoops that are minimal optima don't exist" give the statement (`Frame.lean`);
* a sequence of long hoops, a limit object, the count of Section 8 (`CountEnd.lean`): the open disk has no mass, one class has the whole rim;
* section 7 of GAIN30 with the fixes E1, E2 of referee sk293 (`last_step`): then Theorem 5.1 for that class, Theorem G and Lemma X4 contradict each other.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop

noncomputable section

/-- **Sections 2 to 9**: bare hoops that are minimal optima have bounded diameter. -/
def HoopBounded : Prop :=
  ∃ D₀ : ℝ, ∀ (n : ℕ) (A : Finset ℝ²), Erdos99Lean.IsMinimalOptimum n A → Erdos99Lean.IsBareHoop A → Metric.diam (A : Set ℝ²) < D₀

variable {A : ℕ → Finset ℝ²}

/-- The input of the count, from the interfaces. -/
def countData (hA : HoopSeq A) (L : HoopLimit A) (hT : TraceParts) (hM : RimMass) (hF : RimFloor 0.2044) (hX : FluxBound 0.2044) (hE : Exchange)
    (hP : RimPrice 0.2044) : CountData 0.2044 0.3540 w where
  ι := L.ι
  countable := L.countable
  K := L.K
  K_meas := (hT A hA L).1
  K_per := fun i x => by
    show HasTrace _ _ ↔ HasTrace _ _
    unfold HasTrace
    rw [e_add_two_pi]
  K_disj := fun i j hij => Set.disjoint_left.2 fun α h1 h2 => not_two_traces (L.disj hij) α h1 h2
  K_cover := (hT A hA L).2
  t := fun i => π / 2 - L.θ i
  a := L.a
  a_int := (hM A L).1
  lam := L.inner / 0.2044
  lam_nonneg := div_nonneg measureReal_nonneg (by norm_num)
  mass := L.mass
  floor := by
    have := (hM A L).2
    rw [mul_div_cancel₀ _ (by norm_num)]
    linarith
  keep := fun i S hS hSK => by
    have := hE A hA L i S hS hSK
    simpa only [HoopLimit.tilt, add_sub_assoc] using this
  rim := fun i => by
    filter_upwards [hF A hA L, hP A hA L i] with α h1 h2 hα
    refine max_le h1 (le_trans ?_ (h2 hα))
    rw [HoopLimit.tilt, add_sub_assoc]
    refine min_le_min_left _ ?_
    have : (1.7320 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  flux := fun ψ Λ κ h1 h2 => hX A hA L ψ Λ κ h1 h2

/-- **Theorem 8.1**: the open disk has no mass. -/
theorem inner_eq_zero (hA : HoopSeq A) (L : HoopLimit A) (hT : TraceParts) (hM : RimMass) (hF : RimFloor 0.2044) (hX : FluxBound 0.2044)
    (hE : Exchange) (hP : RimPrice 0.2044) (hW : WallBasics) (hC : WallCert) : L.inner = 0 := by
  obtain ⟨f, hf, hfp, hwf, hf0, h1, h2⟩ := hC
  have h := (countData hA L hT hM hF hX hE hP).lam_eq_zero hW.1
    (Lw := √3 / 4) (fun x => abs_le.2 ⟨by linarith [(hW.2 x).1, Real.sqrt_nonneg 3], (hW.2 x).2⟩) w_periodic hf hfp hwf hf0 h1 h2
  have h3 : L.inner / 0.2044 = 0 := h
  rwa [div_eq_zero_iff, or_iff_left (by norm_num)] at h3

/-- **Section 7 of GAIN30**: one class can't have the whole rim. -/
theorem last_step (hA : HoopSeq A) (L : HoopLimit A) (hT : TraceParts) (hM : RimMass) (hE : Exchange) (hG : RimPrice30) (hW : WallBasics)
    (hN : WallNear30Half) (hc : C0 < cStar) (i : L.ι) (hi : ∀ᵐ α, α ∈ L.K i) : False := by
  have hπ := Real.pi_pos
  set γ := (cStar - C0) ^ 2 / 2 with hγ
  have hγ0 : 0 < γ := by
    have := pow_pos (sub_pos.2 hc) 2
    positivity
  obtain ⟨x₀, hx₀, hG'⟩ := hG A hA L (γ / 4) (by positivity)
  obtain ⟨x₁, hx₁, hN'⟩ := hN (γ / 4) (by positivity)
  set x₂ := min x₀ x₁ with hx₂
  have hx₂0 : 0 < x₂ := lt_min hx₀ hx₁
  have hcont : Continuous fun α => tiltDist (L.tilt i α) (π / 6) :=
    (continuous_tiltDist _).comp ((continuous_id.add continuous_const).sub continuous_const)
  set S := L.K i ∩ {α | x₂ ≤ tiltDist (L.tilt i α) (π / 6)} with hSdef
  have hSm : MeasurableSet S := ((hT A hA L).1 i).inter (measurableSet_le measurable_const hcont.measurable)
  have h1 := hE A hA L i S hSm Set.inter_subset_left
  obtain ⟨hai, h2⟩ := hM A L
  have h0 : 0 ≤ L.inner := measureReal_nonneg
  have h3 := integral_inter_add_sdiff hSm hai
  have hwm : Measurable fun α => w (L.tilt i α) := hW.1.comp ((measurable_id.add_const _).sub_const _)
  have hwi : IntegrableOn (fun α => w (L.tilt i α)) turn :=
    integrableOn_bdd (L := √3 / 4) hwm (fun x => abs_le.2 ⟨by linarith [(hW.2 (L.tilt i x)).1, Real.sqrt_nonneg 3], (hW.2 _).2⟩) subset_rfl
  have hai' := hai.mono_set (Set.sdiff_subset (s := turn) (t := S))
  have hwi' := hwi.mono_set (Set.sdiff_subset (s := turn) (t := S))
  -- off `S` the rim costs more than the free wall by a fixed amount
  have hnull : ∀ᵐ α, tiltDist (L.tilt i α) (π / 6) ≠ 0 := by
    have h4 : {α | tiltDist (L.tilt i α) (π / 6) = 0}.Countable := by
      refine ((countable_tiltDist_zero (π / 6)).preimage (f := L.tilt i) ?_)
      intro a b hab
      simp only [HoopLimit.tilt] at hab
      linarith
    exact (measure_eq_zero_iff_ae_notMem.1 (h4.measure_zero volume))
  have h5 : ∀ᵐ α ∂(volume.restrict (turn \ S)), γ / 2 ≤ L.a α - w (L.tilt i α) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.diff hSm), ae_restrict_of_ae hi, ae_restrict_of_ae hnull, ae_restrict_of_ae (hG' i)] with α hα hK hne hGα
    have hlt : tiltDist (L.tilt i α) (π / 6) < x₂ := by
      by_contra hge
      exact hα.2 ⟨hK, not_lt.1 hge⟩
    have h6 := hGα hK (hlt.le.trans (min_le_left _ _))
    obtain ⟨x, k, hx, hxd⟩ := exists_offset (L.tilt i α) (π / 6)
    have h7 := hN' x (by rw [← hxd]; exact lt_of_le_of_ne (tiltDist_nonneg _ _) (Ne.symm hne)) (by rw [← hxd]; exact hlt.le.trans (min_le_right _ _))
    rw [← w_add_int _ k, ← hx] at h7
    linarith
  have hfin : volume (turn \ S) ≠ ⊤ := ((measure_mono Set.sdiff_subset).trans_lt measure_Ioc_lt_top).ne
  have h8 : γ / 2 * volume.real (turn \ S) ≤ ∫ α in turn \ S, (L.a α - w (L.tilt i α)) := by
    have := setIntegral_mono_on_ae (integrableOn_const (C := γ / 2) hfin) (hai'.sub hwi') (measurableSet_Ioc.diff hSm)
      ((ae_restrict_iff' (measurableSet_Ioc.diff hSm)).1 h5)
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
  rw [integral_sub hai' hwi'] at h8
  -- the rest of the rim has positive length
  have h9 : 0 < volume.real (turn \ S) := by
    refine ENNReal.toReal_pos (ne_of_gt ?_) hfin
    have hopen : IsOpen (Set.Ioo 0 (2 * π) ∩ {α | tiltDist (L.tilt i α) (π / 6) < x₂}) := isOpen_Ioo.inter (isOpen_lt hcont continuous_const)
    refine lt_of_lt_of_le (hopen.measure_pos volume ?_) (measure_mono ?_)
    · have hp3 : (0 : ℝ) < π / 3 := by positivity
      have h10 := toIocMod_mem_Ioc hp3 0 (π / 6 - π / 2 + L.θ i)
      refine ⟨toIocMod hp3 0 (π / 6 - π / 2 + L.θ i), ⟨h10.1, by linarith [h10.2]⟩, ?_⟩
      have h11 : L.tilt i (toIocMod hp3 0 (π / 6 - π / 2 + L.θ i)) = π / 6 + ((-toIocDiv hp3 0 (π / 6 - π / 2 + L.θ i) : ℤ) : ℝ) * (π / 3) := by
        rw [HoopLimit.tilt, toIocMod, zsmul_eq_mul]
        push_cast
        ring
      rw [Set.mem_ofPred_eq, h11, tiltDist_add_int, tiltDist_self]
      exact hx₂0
    · rintro α ⟨hα1, hα2⟩
      exact ⟨Set.Ioo_subset_Ioc_self hα1, fun h => absurd (show x₂ ≤ tiltDist (L.tilt i α) (π / 6) from h.2) (not_le.2 hα2)⟩
  have h12 : 0 < γ / 2 * volume.real (turn \ S) := by positivity
  linarith

/-- **Sections 2 to 9 from the interfaces.** -/
theorem hoopBounded_of_interfaces (hL : LimitExists) (hT : TraceCover) (hO : OneClassOfNoMass) (hF : RimFloor 0.2044)
    (hX : FluxBound 0.2044) (hE : Exchange) (hP : RimPrice 0.2044) (hG : RimPrice30) (hW : WallBasics) (hC : WallCert) (hS : CStarFloor 0.2044)
    (hN : WallNear30Half) : HoopBounded := by
  by_contra hne
  unfold HoopBounded at hne
  push Not at hne
  choose n A h1 h2 h3 using fun j : ℕ => hne (j : ℝ)
  have hA : HoopSeq A := by
    refine ⟨fun j => ?_, h2, tendsto_atTop_mono h3 tendsto_natCast_atTop_atTop⟩
    have h4 : (A j).card = n j := (h1 j).isOptimal.1
    rw [h4]
    exact h1 j
  obtain ⟨φ, hφ, ⟨L⟩⟩ := hL A hA
  have hA' : HoopSeq (A ∘ φ) := ⟨fun j => hA.opt _, fun j => hA.bare _, hA.diam.comp hφ.tendsto_atTop⟩
  have hT' := traceParts_of_cover hT
  obtain ⟨i, hi⟩ := hO _ hA' L (inner_eq_zero hA' L hT' rimMass hF hX hE hP hW hC)
  exact last_step hA' L hT' rimMass hE hG hW hN (C0_lt_cStar hS) i hi

/-- `erdos_99` from Section 1 and the statements on limit objects. -/
theorem erdos_99_of_limit (h1 : Section1) (hL : LimitExists) (hT : TraceCover) (hO : OneClassOfNoMass) (hF : RimFloor 0.2044)
    (hX : FluxBound 0.2044) (hE : Exchange) (hP : RimPrice 0.2044) (hG : RimPrice30) (hW : WallBasics) (hC : WallCert) (hS : CStarFloor 0.2044)
    (hN : WallNear30Half) : Erdos99.Statement :=
  Erdos99Lean.erdos_99_of_halves h1 (hoopBounded_of_interfaces hL hT hO hF hX hE hP hG hW hC hS hN)

/-- **`erdos_99` from the interfaces.** The hypotheses are what is left to prove at this level: three on Section 1, seven on the limit of long hoops, four on
walls. -/
theorem erdos_99_of_interfaces
    -- Section 1
    (h1 : OneLargeCell) (h2 : CommonCorner) (h3 : HoopOfCommonCorner)
    -- the limit object and its density calculus
    (hL : LimitExists) (hI : ClassesIso) (hJ : PairPrice 0.2044) (hF : RimFloor 0.2044)
    -- the rim: exchange and prices
    (hE : Exchange) (hP : RimPrice 0.2044) (hG : RimPrice30)
    -- walls
    (hW : WallBasics) (hC : WallCert) (hS : CStarFloor 0.2044) (hN : WallNear30Half) : Erdos99.Statement :=
  erdos_99_of_limit (section1_of_parts h1 h2 h3) hL (traceCover_of hI) (oneClassOfNoMass_of hI) hF (fluxBound_of (by norm_num) hI hJ) hE hP hG hW hC hS hN

end

end E99Hoop
