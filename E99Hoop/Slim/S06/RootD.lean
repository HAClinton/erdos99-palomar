module

public import E99Hoop.Price.Closed
public import E99Hoop.Wall.Main
public import E99Hoop.Exchange.Main
public import E99Hoop.Corner.Main
public import E99Hoop.LargeCell.Main
public import E99Hoop.Slim.S06.AllC
public import E99Hoop.Slim.S06.BoxB
public import E99Hoop.Slim.S06.Count
public import E99Hoop.Slim.S12.Lower

@[expose] public section

/-!
# The statement from waves and one bound for the walls, over the floor of the row

The rim carries the unit row, so it costs at least `c`, the flux of the row's own wave straight across the row (`RowWave c`, S12), at every tilt but 0; a boundary inside costs at least
`b` (`ExistsWave b`). `Num b c F θ ρ` holds the numbers: walls up to `F`, the share `1 - θ` that the pulled vector gives away, the constant `ρ` of the flux functions.
`erdos_99_of_waves`: `b ≤ c ≤ 1.0353 b` and walls up to `c + .9407 b`.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Slim.S06.D

noncomputable section

/-- The numbers of the count. -/
structure Num (b c F θ ρ : ℝ) : Prop where
  hb : 19 / 100 ≤ b
  hb2 : b ≤ 1 / 2
  hc : 0 < c
  hc2 : c ≤ 1 / 2
  hcb : 4 / 3 * c ^ 2 ≤ (2 * b) ^ 2
  hF : c < F
  h0 : 0 ≤ θ
  h1 : θ ≤ 1
  pull : Pull (2 * b) F (F - (1 - θ) * (F - c))
  top : F - (1 - θ) * (F - c) ≤ 39 / 20 * b
  hρ : 0 ≤ ρ
  num : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → (3.1416 * (z * (θ * (1 - z) / 3 + (1 - θ)))) ^ 2 + (θ + 2 * ((1 - θ) * z)) ^ 2 ≤ ρ ^ 2 ∧
    (3.1416 * (θ * (z * (1 - z)) / 3 + (1 - θ) / 2)) ^ 2 + 1 ≤ ρ ^ 2
  lt : ρ * (F - c) < b

/-- The free wall over the floor `c`, capped at `F`. -/
def ovr (c F τ : ℝ) : ℝ := max (min (w τ) F - c) 0

/-- The price of the rim: `w`, or the floor `c`, off tilt 0. -/
def flr (c τ : ℝ) : ℝ := if 0 < tiltDist τ 0 then max (w τ) c else 0

theorem w_half (τ : ℝ) : w τ ≤ 1 / 2 :=
  (wallBasics_holds.2 τ).2.trans (by linarith [Real.sqrt_le_iff.2 (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ≤ 2 ∧ (3 : ℝ) ≤ 2 ^ 2)])

theorem under_flr {c : ℝ} (h2 : c ≤ 1 / 2) (hr : S12.RowWave c) : Under (flr c) where
  meas := Measurable.ite (measurableSet_lt measurable_const (continuous_tiltDist 0).measurable) (wallBasics_holds.1.max measurable_const) measurable_const
  nonneg τ := by
    unfold flr
    split_ifs
    exacts [(w_nonneg τ).trans (le_max_left _ _), le_rfl]
  half τ := by
    unfold flr
    split_ifs
    exacts [max_le (w_half τ) h2, by norm_num]
  le τ := by
    unfold flr
    split_ifs with h
    exacts [max_le (w_le_eRim τ) (S12.eRim_ge (S12.wallWindow_of S12.skinCount) hr h), (w_nonneg τ).trans (w_le_eRim τ)]

variable {A : ℕ → Finset ℝ²}

/-- **Theorem 5.1** for one limit: keep the class `i` over the part `S` of its rim, put flat walls over its lattice elsewhere. -/
def Keep (L : HoopLimit A) : Prop :=
  ∀ (i : L.ι) (S : Set ℝ), MeasurableSet S → S ⊆ L.K i → L.mass ≤ (∫ α in turn ∩ S, L.a α) + ∫ α in turn \ S, w (L.tilt i α)

theorem ae_tilt_ne (L : HoopLimit A) (i : L.ι) (β : ℝ) : ∀ᵐ α, tiltDist (L.tilt i α) β ≠ 0 :=
  measure_eq_zero_iff_ae_notMem.1 (((countable_tiltDist_zero β).preimage (f := L.tilt i) fun a b hab => by
    simp only [HoopLimit.tilt] at hab
    linarith).measure_zero volume)

theorem int_w (L : HoopLimit A) (i : L.ι) : IntegrableOn (fun α => w (L.tilt i α)) turn volume :=
  integrableOn_bdd (L := 1 / 2) (wallBasics_holds.1.comp ((measurable_id.add_const _).sub_const _)) (fun x => abs_le.2 ⟨(by linarith [w_nonneg (L.tilt i x)] : -(1 / 2) ≤ w (L.tilt i x)), w_half _⟩) subset_rfl

/-- The input of the count, from the interfaces. -/
def countData {b c F θ ρ : ℝ} (N : Num b c F θ ρ) (hw : ExistsWave b) (hr : S12.RowWave c) (hC : ∀ᵐ τ, w τ ≤ F) (hA : HoopSeq A) (L : HoopLimit A) (hT : TraceParts) (hX : FluxBound b)
    (hE : Keep L) : CountData b θ (ovr c F) where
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
  a := fun α => L.a α - c
  a_int := (rimMass A L).1.sub (integrableOn_const measure_Ioc_lt_top.ne)
  lam := L.inner / b
  lam_nonneg := div_nonneg measureReal_nonneg (by linarith [N.hb])
  mass := L.mass - ∫ _ in turn, c
  floor := by
    have := (rimMass A L).2
    rw [mul_div_cancel₀ _ (by linarith [N.hb] : b ≠ 0), integral_sub (rimMass A L).1 (integrableOn_const measure_Ioc_lt_top.ne)]
    linarith
  keep := fun i S hS hSK => by
    have h := hE i S hS hSK
    have i0 : IntegrableOn (fun _ => c) turn volume := integrableOn_const measure_Ioc_lt_top.ne
    have i1 := i0.mono_set (Set.sdiff_subset (s := turn) (t := S))
    have h1 := integral_inter_add_sdiff hS i0
    have hm : Measurable fun α => ovr c F (α + (π / 2 - L.θ i)) := (((wallBasics_holds.1.min measurable_const).sub_const c).max measurable_const).comp (measurable_add_const _)
    have i2 : IntegrableOn (fun α => ovr c F (α + (π / 2 - L.θ i))) (turn \ S) volume := integrableOn_bdd (L := F - c) hm (fun x => by
      unfold ovr
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_sub_right (min_le_right _ _) c) (sub_nonneg.2 N.hF.le)) Set.sdiff_subset
    have h2 : ∫ α in turn \ S, w (L.tilt i α) ≤ ∫ α in turn \ S, (c + ovr c F (α + (π / 2 - L.θ i))) := by
      refine setIntegral_mono_ae ((int_w L i).mono_set Set.sdiff_subset) (i1.add i2) ?_
      filter_upwards [(measurePreserving_add_right volume (π / 2 - L.θ i)).quasiMeasurePreserving.ae hC] with α hα
      show w (L.tilt i α) ≤ c + ovr c F (α + (π / 2 - L.θ i))
      rw [HoopLimit.tilt, add_sub_assoc, ovr, min_eq_left hα]
      linarith [le_max_left (w (α + (π / 2 - L.θ i)) - c) 0]
    rw [integral_add i1 i2] at h2
    rw [integral_sub ((rimMass A L).1.mono_set Set.inter_subset_left) (i0.mono_set Set.inter_subset_left)]
    linarith
  rim := fun i => by
    have hG : IsPrice b (39 / 20) (pl c F (1 - θ)) := isPrice_pl N.hc N.hcb N.hF (sub_nonneg.2 N.h1) (by linarith [N.h0]) N.pull N.top
    filter_upwards [rimAll (by linarith [N.hb]) N.hb2 hG hw (under_flr N.hc2 hr) A hA L i, ae_tilt_ne L i 0] with α h1 h2 hα
    have h3 := h1 hα
    rw [flr, if_pos (lt_of_le_of_ne (tiltDist_nonneg _ _) h2.symm), HoopLimit.tilt, add_sub_assoc, pl] at h3
    rw [ovr]
    rcases le_total (w (α + (π / 2 - L.θ i))) c with h4 | h4
    · rw [max_eq_right h4, min_eq_left N.hF.le, sub_self, max_self] at h3
      rw [max_eq_right (by linarith [min_le_left (w (α + (π / 2 - L.θ i))) F])]
      linarith
    · have h5 := sub_nonneg.2 (le_min h4 N.hF.le)
      rw [max_eq_left h4, max_eq_left h5] at h3
      rw [max_eq_left h5]
      linarith
  flux := fun ψ Λ κ h1 h2 => hX A hA L ψ Λ κ h1 h2

/-- **Theorem 8.1, slim**: one class has the whole rim. -/
theorem one_class {b c F θ ρ : ℝ} (N : Num b c F θ ρ) (hw : ExistsWave b) (hr : S12.RowWave c) (hC : ∀ᵐ τ, w τ ≤ F) (hA : HoopSeq A) (L : HoopLimit A) (hT : TraceParts) (hX : FluxBound b)
    (hE : Keep L) : ∃ i, ∀ᵐ α ∂(volume.restrict turn), α ∈ L.K i := by
  have hV := sub_pos.2 N.hF
  obtain ⟨i, hi⟩ := (countData N hw hr hC hA L hT hX hE).one_class (((wallBasics_holds.1.min measurable_const).sub_const c).max measurable_const)
    (fun x => le_max_right _ _) (fun x => max_le (sub_le_sub_right (min_le_right _ _) c) hV.le) (fun x => by rw [ovr, w_periodic x, ovr]) hV N.h0 N.h1 N.num N.hρ N.lt
  refine ⟨i, ?_⟩
  have h1 := (countData N hw hr hC hA L hT hX hE).len_compl i
  rw [hi, sub_self, measureReal_eq_zero_iff ((measure_mono Set.inter_subset_right).trans_lt measure_Ioc_lt_top).ne] at h1
  rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
  refine measure_mono_null (fun α hα => ?_) h1
  rw [Set.mem_ofPred_eq, Classical.not_imp] at hα
  exact ⟨hα.2, hα.1⟩

/-- **Theorem G**: the one rim theorem for the function that is nearly `cStar` near 30° and 0 elsewhere. -/
theorem rim30 {b : ℝ} (hb : 19 / 100 ≤ b) (hb2 : b ≤ 1 / 2) (hw : ExistsWave b) : RimPrice30 := by
  intro A hA L ε hε
  have hb0 : 0 < b := by linarith
  have hup := Box.Fin.cStar_le
  have hlow := star hb0 hw
  have h1 := lt_min hε hb0
  have h2 := min_le_right ε b
  obtain ⟨x₀, hx₀, h⟩ := eAt30 hb hw (min ε b) h1
  refine ⟨x₀, hx₀, fun i => ?_⟩
  have hu : Under fun τ => if tiltDist τ (π / 6) ≤ x₀ then cStar - min ε b else 0 :=
    ⟨Measurable.ite (measurableSet_le (continuous_tiltDist _).measurable measurable_const) measurable_const measurable_const, fun τ => by split_ifs <;> linarith,
      fun τ => by split_ifs <;> linarith, fun τ => by
        split_ifs with h3
        · obtain ⟨x, k, h4, h5⟩ := exists_offset τ (π / 6)
          rw [h4, eRim_periodic.int_mul k]
          exact h x (h5 ▸ h3)
        · exact (w_nonneg τ).trans (w_le_eRim τ)⟩
  have hG : IsPrice b (39 / 20) (pl (1.7 * b) (1.71 * b) 0) := by
    refine isPrice_pl (by positivity) (by nlinarith [sq_nonneg b]) (by linarith) le_rfl zero_le_one (fun t t0 t1 => ⟨0, le_rfl, zero_le_one, by linarith, ?_⟩) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ t0 t1 : t ^ 2 ≤ 1) (sq_nonneg b), sq_nonneg b]
  filter_upwards [rimAll hb0 hb2 hG hw hu A hA L i] with α h3 h4 h5
  have h6 := h3 h4
  simp only [if_pos h5, pl, zero_mul, sub_zero] at h6
  rw [min_eq_left (by linarith)] at h6
  linarith [min_le_left ε b]

/-- **Section 7 of GAIN30**: one class can't have the whole rim. Near 30° its rim costs more than free walls. -/
theorem last_step (hA : HoopSeq A) (L : HoopLimit A) (hT : TraceParts) (hE : Keep L) (hG : RimPrice30) (hN : WallNear30Half) (hc : C0 < cStar) (i : L.ι)
    (hi : ∀ᵐ α ∂(volume.restrict turn), α ∈ L.K i) : False := by
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = (cStar - C0) ^ 2 / 2 := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by
    have := sub_pos.2 hc
    rw [hγ]
    positivity
  obtain ⟨x₀, hx₀, hG⟩ := hG A hA L (γ / 4) (by positivity)
  obtain ⟨x₁, hx₁, hN⟩ := hN (γ / 4) (by positivity)
  have hNo : IsOpen {α | tiltDist (L.tilt i α) (π / 6) < min x₀ x₁} :=
    isOpen_lt ((continuous_tiltDist _).comp ((continuous_id.add continuous_const).sub continuous_const)) continuous_const
  have hSm := ((hT A hA L).1 i).diff hNo.measurableSet
  have h1 := hE i _ hSm Set.sdiff_subset
  obtain ⟨hai, h2⟩ := rimMass A L
  have h0 : 0 ≤ L.inner := measureReal_nonneg
  have h3 := integral_inter_add_sdiff hSm hai
  set E := turn \ (L.K i \ {α | tiltDist (L.tilt i α) (π / 6) < min x₀ x₁})
  have hEt : E ⊆ turn := Set.sdiff_subset
  have hEf : volume E ≠ ⊤ := ((measure_mono hEt).trans_lt measure_Ioc_lt_top).ne
  have h8 : ∫ _ in E, γ / 2 ≤ ∫ α in E, (L.a α - w (L.tilt i α)) := by
    refine integral_mono_ae (integrableOn_const hEf) ((hai.sub (int_w L i)).mono_set hEt) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.diff hSm), ae_restrict_of_ae_restrict_of_subset hEt hi, ae_restrict_of_ae (ae_tilt_ne L i (π / 6)), ae_restrict_of_ae (hG i)]
      with α hα hK hne hGα
    have hlt : tiltDist (L.tilt i α) (π / 6) < min x₀ x₁ := by
      by_contra hge
      exact hα.2 ⟨hK, hge⟩
    have h6 := hGα hK (hlt.le.trans (min_le_left _ _))
    obtain ⟨x, k, hx, hxd⟩ := exists_offset (L.tilt i α) (π / 6)
    have h7 := hN x (by rw [← hxd]; exact lt_of_le_of_ne (tiltDist_nonneg _ _) hne.symm) (by rw [← hxd]; exact hlt.le.trans (min_le_right _ _))
    rw [← w_add_int _ k, ← hx] at h7
    show γ / 2 ≤ L.a α - w (L.tilt i α)
    linarith
  rw [setIntegral_const, smul_eq_mul, integral_sub (hai.mono_set hEt) ((int_w L i).mono_set hEt)] at h8
  have h9 : 0 < volume.real E := by
    have hp3 : (0 : ℝ) < π / 3 := by positivity
    have h10 := toIocMod_mem_Ioc hp3 0 (π / 6 - π / 2 + L.θ i)
    refine ENNReal.toReal_pos (((isOpen_Ioo.inter hNo).measure_pos volume ⟨toIocMod hp3 0 (π / 6 - π / 2 + L.θ i), ⟨h10.1, ?_⟩, ?_⟩).trans_le
      (measure_mono fun α hα => (⟨Set.Ioo_subset_Ioc_self hα.1, fun h => h.2 hα.2⟩ : α ∈ E))).ne' hEf
    · show _ < 2 * π
      linarith [h10.2, Real.pi_pos]
    · have h11 : L.tilt i (toIocMod hp3 0 (π / 6 - π / 2 + L.θ i)) = π / 6 + ((-toIocDiv hp3 0 (π / 6 - π / 2 + L.θ i) : ℤ) : ℝ) * (π / 3) := by
        rw [HoopLimit.tilt, toIocMod, zsmul_eq_mul]
        push_cast
        ring
      rw [Set.mem_ofPred_eq, h11, tiltDist_add_int, tiltDist_self]
      exact lt_min hx₀ hx₁
  linarith [mul_pos h9 (half_pos hγ0)]

/-- **Sections 2 to 9**, from the waves, one bound for the walls and the numbers. -/
theorem hoopBounded_of {b c F θ ρ : ℝ} (N : Num b c F θ ρ) (hw : ExistsWave b) (hr : S12.RowWave c) (hC : ∀ᵐ τ, w τ ≤ F) : HoopBounded := by
  by_contra hne
  unfold HoopBounded at hne
  push Not at hne
  choose n A h1 h2 h3 using fun j : ℕ => hne (j : ℝ)
  have hA : HoopSeq A := by
    refine ⟨fun j => ?_, h2, tendsto_atTop_mono h3 tendsto_natCast_atTop_atTop⟩
    have h4 : (A j).card = n j := (h1 j).isOptimal.1
    rw [h4]
    exact h1 j
  have hb0 : 0 < b := by linarith [N.hb]
  obtain ⟨φ, hφ, ⟨L⟩⟩ := limitExists oneLatticeDisk_large latticeUnique A hA
  have hA' : HoopSeq (A ∘ φ) := ⟨fun j => hA.opt _, fun j => hA.bare _, hA.diam.comp hφ.tendsto_atTop⟩
  have hI := classesIso oneLatticeDisk_large latticeUnique
  have hT := traceParts_of_cover (traceCover_of hI)
  have hc : C0 < cStar := by linarith [C0_lt, star hb0 hw, N.hb]
  have hE : Keep L := exchange_holds _ hA' L
  obtain ⟨i, hi⟩ := one_class N hw hr hC hA' L hT (fluxBound_of hb0 hI (pairPrice_of_wave hb0 hw)) hE
  exact last_step hA' L hT hE (rim30 N.hb N.hb2 hw) (wallNear30 wallPacking hc.le).half hc i hi

/-- **`erdos_99`** from the waves, one bound for the walls and the numbers. -/
theorem erdos_99_of_num {b c F θ ρ : ℝ} (N : Num b c F θ ρ) (hw : ExistsWave b) (hr : S12.RowWave c) (hC : ∀ᵐ τ, w τ ≤ F) : Erdos99.Statement :=
  Erdos99Lean.erdos_99_of_halves (section1_of_parts oneLargeCell Corner.commonCorner Close.hoopOfCommonCorner) (hoopBounded_of N hw hr hC)

/-- The vector of 6.6 at the height `1.976 b`, pulled into the disc of radius `2b`: it gives away `.0413 b`. -/
theorem pull_num {b : ℝ} (hb : 0 < b) : Pull (2 * b) (1.976 * b) (1.976 * b - 0.0413 * b) := by
  intro t t0 t1
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - t := ⟨_, rfl⟩
  have ht : t = 1 - u := by rw [hu]; ring
  have hu0 : 0 ≤ u := by linarith
  have hu1 : 0 ≤ 1 - u := by linarith
  rcases le_total u 0.0836 with h | h
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_, ?_⟩
    · rw [← hu]
      nlinarith [mul_le_mul_of_nonneg_left h hb.le]
    · have h2 : (1 + t ^ 2 / 3) * (1 - 1 / 2 + (1 / 2) ^ 2) ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (1.976 * b)), sq_nonneg b]
  · have hu0 : 0 < u := by linarith
    have hs : 0.0418 / u * u = 0.0418 := div_mul_cancel₀ _ hu0.ne'
    refine ⟨0.0418 / u, by positivity, by rw [div_le_one hu0]; linarith, ?_, ?_⟩
    · rw [← hu, hs]
      linarith
    · have k1 := mul_nonneg (sq_nonneg (u - 0.29)) (sub_nonneg.2 h)
      have key : 1.976 ^ 2 * ((1 + t ^ 2 / 3) * (u ^ 2 - 0.0418 * u + 0.0418 ^ 2)) ≤ 4 * u ^ 2 := by
        rw [ht]
        nlinarith [sq_nonneg (u - 0.29), mul_nonneg k1 hu1]
      refine le_of_mul_le_mul_right ?_ (pow_pos hu0 2)
      calc (1.976 * b) ^ 2 * ((1 + t ^ 2 / 3) * (1 - 0.0418 / u + (0.0418 / u) ^ 2)) * u ^ 2
          = b ^ 2 * (1.976 ^ 2 * ((1 + t ^ 2 / 3) * (u ^ 2 - 0.0418 / u * u * u + (0.0418 / u * u) ^ 2))) := by ring
        _ = b ^ 2 * (1.976 ^ 2 * ((1 + t ^ 2 / 3) * (u ^ 2 - 0.0418 * u + 0.0418 ^ 2))) := by rw [hs]
        _ ≤ b ^ 2 * (4 * u ^ 2) := mul_le_mul_of_nonneg_left key (sq_nonneg b)
        _ = (2 * b) ^ 2 * u ^ 2 := by ring

/-- The numbers for tables whose vectors have one length: `b ≤ c ≤ b / cos 15°`. -/
theorem num_of {b c : ℝ} (hb : 19 / 100 ≤ b) (hb2 : b ≤ 0.48) (hbc : b ≤ c) (hc : c ≤ 1.0353 * b) : Num b c (c + 0.9407 * b) (8994 / 9407) 1.063 where
  hb := hb
  hb2 := by linarith
  hc := by linarith
  hc2 := by linarith
  hcb := by nlinarith
  hF := by linarith
  h0 := by norm_num
  h1 := by norm_num
  pull := by
    have h := (pull_num (by linarith : 0 < b)).shift (δ := 1.0353 * b - c) (by linarith) (by linarith)
    rw [show c + 0.9407 * b - (1 - 8994 / 9407) * (c + 0.9407 * b - c) = 1.976 * b - 0.0413 * b - (1.0353 * b - c) by ring, show c + 0.9407 * b = 1.976 * b - (1.0353 * b - c) by ring]
    exact h
  top := by linarith
  hρ := by norm_num
  num z h0 h1 := by
    have h2 := sub_nonneg.2 h1
    have a1 := mul_nonneg (sq_nonneg (z - 0.717)) h2
    have b2 := mul_nonneg (mul_nonneg (sq_nonneg (z - 1 / 2)) h2) h0
    constructor
    · nlinarith [mul_nonneg (sq_nonneg (z - 0.717)) h0, mul_nonneg a1 h0]
    · nlinarith [sq_nonneg (z - 1 / 2)]
  lt := by linarith

/-- **`erdos_99`** from waves with the floor `b` in every direction and `c` straight across the rows, and walls that cost at most `c + .9407 b` at almost every tilt. -/
theorem erdos_99_of_waves {b c : ℝ} (hb : 19 / 100 ≤ b) (hb2 : b ≤ 0.48) (hbc : b ≤ c) (hc : c ≤ 1.0353 * b) (hw : ExistsWave b) (hr : S12.RowWave c)
    (hC : ∀ᵐ τ, w τ ≤ c + 0.9407 * b) : Erdos99.Statement :=
  erdos_99_of_num (num_of hb hb2 hbc hc) hw hr hC

end

end E99Hoop.Slim.S06.D
