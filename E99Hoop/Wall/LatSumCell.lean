module

public import E99Hoop.Interfaces.WallCosts

@[expose] public section

/-!
# The symmetric cell kernel of a unit lattice (Lean push HWALL, helper A)

`ker τ` is the mean of the indicators of the two half-open unit cells `[-1/2, 1/2)²` and `(-1/2, 1/2]²` in lattice coordinates. It is even, has integral `√3/2`, support in
the unit disk, and its translates by the sites of a unit lattice add up to 1 at every point (`ksum_eq_one`), without exceptional null sets.
Used from elsewhere: `Erdos99Lean.fanLin` (`LBon4Tri`), `mp_coords` (`Interfaces/WallCosts.lean`).
-/

open scoped EuclideanGeometry ENNReal
open Real MeasureTheory

namespace E99Hoop

noncomputable section

namespace LatK

/-- First lattice coordinate. -/
def cu (τ : ℝ) (w : ℝ²) : ℝ := cross w (e (τ + π / 3)) / (√3 / 2)
/-- Second lattice coordinate. -/
def cv (τ : ℝ) (w : ℝ²) : ℝ := cross (e τ) w / (√3 / 2)

theorem expand (τ : ℝ) (w : ℝ²) : cu τ w • e τ + cv τ w • e (τ + π / 3) = w := by
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have h1 : cross (e τ) (e (τ + π / 3)) • w = cross w (e (τ + π / 3)) • e τ + cross (e τ) w • e (τ + π / 3) := by
    apply ext2 <;> simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  rw [cross_basis] at h1
  have h4 : w = (√3 / 2)⁻¹ • ((√3 / 2) • w) := (inv_smul_smul₀ (by positivity) _).symm
  rw [h1, smul_add, smul_smul, smul_smul, inv_mul_eq_div, inv_mul_eq_div] at h4
  exact h4.symm

theorem coord_comb (τ a b : ℝ) : cu τ (a • e τ + b • e (τ + π / 3)) = a ∧ cv τ (a • e τ + b • e (τ + π / 3)) = b :=
  lat_coord_unique (expand τ _)

theorem cu_sub (τ : ℝ) (v w : ℝ²) : cu τ (v - w) = cu τ v - cu τ w := by
  simp only [cu, cross, PiLp.sub_apply]
  ring
theorem cv_sub (τ : ℝ) (v w : ℝ²) : cv τ (v - w) = cv τ v - cv τ w := by
  simp only [cv, cross, PiLp.sub_apply]
  ring
theorem cu_neg (τ : ℝ) (w : ℝ²) : cu τ (-w) = -cu τ w := by
  simp only [cu, cross, PiLp.neg_apply]
  ring
theorem cv_neg (τ : ℝ) (w : ℝ²) : cv τ (-w) = -cv τ w := by
  simp only [cv, cross, PiLp.neg_apply]
  ring

theorem measurable_cu (τ : ℝ) : Measurable (cu τ) := by
  have : Continuous (cu τ) := by unfold cu cross; fun_prop
  exact this.measurable
theorem measurable_cv (τ : ℝ) : Measurable (cv τ) := by
  have : Continuous (cv τ) := by unfold cv cross; fun_prop
  exact this.measurable

/-- The points with both lattice coordinates in `I`. -/
def box (τ : ℝ) (I : Set ℝ) : Set ℝ² := {w | cu τ w ∈ I ∧ cv τ w ∈ I}

theorem measurableSet_box (τ : ℝ) {I : Set ℝ} (hI : MeasurableSet I) : MeasurableSet (box τ I) :=
  (measurable_cu τ hI).inter (measurable_cv τ hI)

theorem volume_box (τ : ℝ) {I : Set ℝ} (hI : MeasurableSet I) (h1 : volume I = 1) : volume (box τ I) = ENNReal.ofReal (√3 / 2) := by
  have hbox : box τ I = Erdos99Lean.fanLin (e τ) (e (τ + π / 3)) '' {v : ℝ² | v 0 ∈ I ∧ v 1 ∈ I} := by
    ext w
    constructor
    · rintro ⟨ha, hb⟩
      refine ⟨!₂[cu τ w, cv τ w], ⟨by simpa using ha, by simpa using hb⟩, ?_⟩
      rw [Erdos99Lean.fanLin_apply]
      simpa using expand τ w
    · rintro ⟨v, ⟨ha, hb⟩, rfl⟩
      rw [Erdos99Lean.fanLin_apply]
      obtain ⟨h2, h3⟩ := coord_comb τ (v 0) (v 1)
      exact ⟨by rw [h2]; exact ha, by rw [h3]; exact hb⟩
  have c0 : Measurable fun z : ℝ² => z 0 := by fun_prop
  have c1 : Measurable fun z : ℝ² => z 1 := by fun_prop
  have hm : MeasurableSet {v : ℝ² | v 0 ∈ I ∧ v 1 ∈ I} := (c0 hI).inter (c1 hI)
  have hpre : (fun p : ℝ × ℝ => (!₂[p.1, p.2] : ℝ²)) ⁻¹' {v : ℝ² | v 0 ∈ I ∧ v 1 ∈ I} = I ×ˢ I := by
    ext p
    simp
  have hv : volume {v : ℝ² | v 0 ∈ I ∧ v 1 ∈ I} = 1 := by
    rw [← mp_coords.measure_preimage hm.nullMeasurableSet, hpre, Measure.volume_eq_prod, Measure.prod_prod, h1, one_mul]
  have hc := cross_basis τ
  rw [cross] at hc
  rw [hbox, Measure.addHaar_image_linearMap, Erdos99Lean.det_fanLin, hv, hc, mul_one, abs_of_nonneg (by positivity)]

/-- In every coset of the integers exactly one number lies in `I`. -/
def Tile (I : Set ℝ) : Prop := ∀ s : ℝ, ∃ n : ℤ, ∀ m : ℤ, s - m ∈ I ↔ m = n

theorem tile_Ico : Tile (Set.Ico (-(1 / 2)) (1 / 2)) := by
  intro s
  refine ⟨⌊s + 1 / 2⌋, fun m => ?_⟩
  rw [eq_comm, Int.floor_eq_iff, Set.mem_Ico]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem tile_Ioc : Tile (Set.Ioc (-(1 / 2)) (1 / 2)) := by
  intro s
  refine ⟨⌈s - 1 / 2⌉, fun m => ?_⟩
  rw [eq_comm, Int.ceil_eq_iff, Set.mem_Ioc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem Tile.exists_site {I : Set ℝ} (hI : Tile I) (τ : ℝ) (o z : ℝ²) :
    ∃ p ∈ unitLattice τ o, ∀ q ∈ unitLattice τ o, z - q ∈ box τ I ↔ q = p := by
  obtain ⟨n, hn⟩ := hI (cu τ (z - o))
  obtain ⟨m, hm⟩ := hI (cv τ (z - o))
  refine ⟨o + ((n : ℝ) • e τ + (m : ℝ) • e (τ + π / 3)), ⟨n, m, rfl⟩, ?_⟩
  rintro q ⟨a, b, rfl⟩
  have h1 : z - (o + ((a : ℝ) • e τ + (b : ℝ) • e (τ + π / 3))) = z - o - ((a : ℝ) • e τ + (b : ℝ) • e (τ + π / 3)) := by abel
  obtain ⟨h2, h3⟩ := coord_comb τ a b
  rw [h1, box, Set.mem_ofPred_eq, cu_sub, cv_sub, h2, h3, hn, hm]
  constructor
  · rintro ⟨rfl, rfl⟩
    rfl
  · intro h
    have := lat_coord_unique (add_left_cancel h)
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

theorem norm_le_of_mem_box {τ : ℝ} {w : ℝ²} (h : w ∈ box τ (Set.Icc (-(1 / 2)) (1 / 2))) : ‖w‖ ≤ 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have h5 := norm_sq_lat τ (cu τ w) (cv τ w)
  rw [expand] at h5
  have h6 : ‖w‖ ^ 2 ≤ 1 ^ 2 := by
    rw [h5]
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
      mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h2)]
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 h6

/-- The two half-open cells round 0. -/
def PL (τ : ℝ) : Set ℝ² := box τ (Set.Ico (-(1 / 2)) (1 / 2))
/-- The mirror image of `PL`. -/
def PR (τ : ℝ) : Set ℝ² := box τ (Set.Ioc (-(1 / 2)) (1 / 2))

theorem volume_PL (τ : ℝ) : volume (PL τ) = ENNReal.ofReal (√3 / 2) :=
  volume_box τ measurableSet_Ico (by rw [Real.volume_Ico]; norm_num)
theorem volume_PR (τ : ℝ) : volume (PR τ) = ENNReal.ofReal (√3 / 2) :=
  volume_box τ measurableSet_Ioc (by rw [Real.volume_Ioc]; norm_num)

theorem neg_mem_PL {τ : ℝ} {w : ℝ²} : -w ∈ PL τ ↔ w ∈ PR τ := by
  simp only [PL, PR, box, Set.mem_ofPred_eq, cu_neg, cv_neg, Set.mem_Ico, Set.mem_Ioc]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
theorem neg_mem_PR {τ : ℝ} {w : ℝ²} : -w ∈ PR τ ↔ w ∈ PL τ := by rw [← neg_mem_PL, neg_neg]

theorem measurableSet_PL (τ : ℝ) : MeasurableSet (PL τ) := measurableSet_box τ measurableSet_Ico
theorem measurableSet_PR (τ : ℝ) : MeasurableSet (PR τ) := measurableSet_box τ measurableSet_Ioc

/-- **The kernel**: the mean of the indicators of the two half-open cells. -/
def ker (τ : ℝ) (w : ℝ²) : ℝ := ((PL τ).indicator (fun _ => (1 : ℝ)) w + (PR τ).indicator (fun _ => (1 : ℝ)) w) / 2

open Classical in
theorem ker_apply (τ : ℝ) (w : ℝ²) : ker τ w = ((if w ∈ PL τ then 1 else 0) + (if w ∈ PR τ then 1 else 0)) / 2 := by
  simp only [ker, Set.indicator_apply]

theorem ker_neg (τ : ℝ) (w : ℝ²) : ker τ (-w) = ker τ w := by
  classical
  rw [ker_apply, ker_apply, add_comm]
  simp only [neg_mem_PL, neg_mem_PR]

theorem ker_nonneg (τ : ℝ) (w : ℝ²) : 0 ≤ ker τ w := by
  classical
  rw [ker_apply]
  split_ifs <;> norm_num

theorem ker_le_one (τ : ℝ) (w : ℝ²) : ker τ w ≤ 1 := by
  classical
  rw [ker_apply]
  split_ifs <;> norm_num

theorem ker_eq_zero {τ : ℝ} {w : ℝ²} (h : 1 < ‖w‖) : ker τ w = 0 := by
  have h1 : w ∉ PL τ := fun hw => absurd (norm_le_of_mem_box ⟨Set.Ico_subset_Icc_self hw.1, Set.Ico_subset_Icc_self hw.2⟩) (not_le.2 h)
  have h2 : w ∉ PR τ := fun hw => absurd (norm_le_of_mem_box ⟨Set.Ioc_subset_Icc_self hw.1, Set.Ioc_subset_Icc_self hw.2⟩) (not_le.2 h)
  simp [ker, h1, h2]

theorem ker_eq_indicator (τ : ℝ) : ker τ = fun w => ((PL τ).indicator (fun _ => (1 : ℝ)) w + (PR τ).indicator (fun _ => (1 : ℝ)) w) / 2 := by
  rfl

theorem integrable_PL (τ : ℝ) : Integrable ((PL τ).indicator fun _ => (1 : ℝ)) :=
  (integrable_indicator_iff (measurableSet_PL τ)).2 (integrableOn_const (by rw [volume_PL]; exact ENNReal.ofReal_ne_top))
theorem integrable_PR (τ : ℝ) : Integrable ((PR τ).indicator fun _ => (1 : ℝ)) :=
  (integrable_indicator_iff (measurableSet_PR τ)).2 (integrableOn_const (by rw [volume_PR]; exact ENNReal.ofReal_ne_top))

theorem integrable_ker (τ : ℝ) : Integrable (ker τ) := by
  rw [ker_eq_indicator]
  exact ((integrable_PL τ).add (integrable_PR τ)).div_const 2

theorem measurable_ker (τ : ℝ) : Measurable (ker τ) := by
  rw [ker_eq_indicator]
  exact ((measurable_const.indicator (measurableSet_PL τ)).add (measurable_const.indicator (measurableSet_PR τ))).div_const 2

theorem integral_ker (τ : ℝ) : ∫ w, ker τ w = √3 / 2 := by
  have h3 : 0 ≤ √3 / 2 := by positivity
  have h1 : ∫ w, (PL τ).indicator (fun _ => (1 : ℝ)) w = √3 / 2 := by
    rw [integral_indicator (measurableSet_PL τ), setIntegral_const, measureReal_def]
    change (volume (PL τ)).toReal • (1 : ℝ) = _
    rw [volume_PL, ENNReal.toReal_ofReal h3, smul_eq_mul, mul_one]
  have h2 : ∫ w, (PR τ).indicator (fun _ => (1 : ℝ)) w = √3 / 2 := by
    rw [integral_indicator (measurableSet_PR τ), setIntegral_const, measureReal_def]
    change (volume (PR τ)).toReal • (1 : ℝ) = _
    rw [volume_PR, ENNReal.toReal_ofReal h3, smul_eq_mul, mul_one]
  rw [ker_eq_indicator, integral_div, integral_add (integrable_PL τ) (integrable_PR τ), h1, h2]
  ring

open Classical in
theorem ksum_formula (τ : ℝ) (o z : ℝ²) : ∃ p ∈ unitLattice τ o, ∃ p' ∈ unitLattice τ o, ‖z - p‖ ≤ 1 ∧ ‖z - p'‖ ≤ 1 ∧
    ∀ S : Finset ℝ², (∀ q ∈ S, q ∈ unitLattice τ o) →
      ∑ q ∈ S, ker τ (z - q) = ((if p ∈ S then 1 else 0) + (if p' ∈ S then 1 else 0)) / 2 := by
  obtain ⟨p, hp, h1⟩ := tile_Ico.exists_site τ o z
  obtain ⟨p', hp', h2⟩ := tile_Ioc.exists_site τ o z
  have m1 := (h1 p hp).2 rfl
  have m2 := (h2 p' hp').2 rfl
  refine ⟨p, hp, p', hp', norm_le_of_mem_box ⟨Set.Ico_subset_Icc_self m1.1, Set.Ico_subset_Icc_self m1.2⟩,
    norm_le_of_mem_box ⟨Set.Ioc_subset_Icc_self m2.1, Set.Ioc_subset_Icc_self m2.2⟩, fun S hS => ?_⟩
  have h3 : ∀ q ∈ S, ker τ (z - q) = ((if q = p then 1 else 0) + (if q = p' then 1 else 0)) / 2 := by
    intro q hq
    have e1 : z - q ∈ PL τ ↔ q = p := h1 q (hS q hq)
    have e2 : z - q ∈ PR τ ↔ q = p' := h2 q (hS q hq)
    simp only [ker_apply, e1, e2]
  rw [Finset.sum_congr rfl h3, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']

theorem ksum_nonneg (τ : ℝ) (S : Finset ℝ²) (z : ℝ²) : 0 ≤ ∑ q ∈ S, ker τ (z - q) := Finset.sum_nonneg fun _ _ => ker_nonneg _ _

theorem ksum_le_one {τ : ℝ} {o : ℝ²} {S : Finset ℝ²} (hS : ∀ q ∈ S, q ∈ unitLattice τ o) (z : ℝ²) : ∑ q ∈ S, ker τ (z - q) ≤ 1 := by
  classical
  obtain ⟨p, -, p', -, -, -, h⟩ := ksum_formula τ o z
  rw [h S hS]
  split_ifs <;> norm_num

/-- **The translates of the kernel add up to 1** at `z` as soon as the sum runs over all sites within 1 of `z`. -/
theorem ksum_eq_one {τ : ℝ} {o : ℝ²} {S : Finset ℝ²} (hS : ∀ q ∈ S, q ∈ unitLattice τ o) {z : ℝ²}
    (hz : ∀ q ∈ unitLattice τ o, ‖z - q‖ ≤ 1 → q ∈ S) : ∑ q ∈ S, ker τ (z - q) = 1 := by
  classical
  obtain ⟨p, hp, p', hp', h1, h2, h⟩ := ksum_formula τ o z
  rw [h S hS, if_pos (hz p hp h1), if_pos (hz p' hp' h2)]
  norm_num

theorem ksum_eq_zero {τ : ℝ} {S : Finset ℝ²} {z : ℝ²} (hz : ∀ q ∈ S, 1 < ‖z - q‖) : ∑ q ∈ S, ker τ (z - q) = 0 :=
  Finset.sum_eq_zero fun q hq => ker_eq_zero (hz q hq)

theorem abs_coord_le (w : ℝ²) : |w 0| ≤ ‖w‖ ∧ |w 1| ≤ ‖w‖ := by
  have h := norm_sq_eq w
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (w 1)]) (norm_nonneg _), abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (w 0)]) (norm_nonneg _)⟩

/-- A bounded measurable factor keeps the kernel integrable. -/
theorem integrable_ker_mul (τ : ℝ) {g : ℝ² → ℝ} (hg : Measurable g) {c : ℝ} (hc : ∀ w, ‖w‖ ≤ 1 → |g w| ≤ c) : Integrable fun w => ker τ w * g w := by
  refine ((integrable_ker τ).mul_const c).mono' ((measurable_ker τ).mul hg).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ker_nonneg _ _)]
  rcases le_or_gt ‖w‖ 1 with h | h
  · exact mul_le_mul_of_nonneg_left (hc w h) (ker_nonneg _ _)
  · rw [ker_eq_zero h, zero_mul, zero_mul]

/-- The kernel has no first moment. -/
theorem integral_ker_height (τ a : ℝ) : ∫ w, ker τ w * (a * w 1) = 0 := by
  have h := integral_neg_eq_self (fun w : ℝ² => ker τ w * (a * w 1)) volume
  have h2 : (fun w : ℝ² => ker τ (-w) * (a * (-w) 1)) = fun w => -(ker τ w * (a * w 1)) := by
    funext w
    rw [ker_neg, PiLp.neg_apply]
    ring
  rw [h2, integral_neg] at h
  linarith

/-- The mean of a Lipschitz function of the height over a cell is near its value at the site. -/
theorem abs_mean_sub_le (τ : ℝ) {φ : ℝ → ℝ} {L : ℝ} (hφ : Continuous φ) (hL : ∀ y z, |φ y - φ z| ≤ L * |y - z|) (hL0 : 0 ≤ L) (y : ℝ) :
    |√3 / 2 * φ y - ∫ w, ker τ w * φ (y + w 1)| ≤ √3 / 2 * L := by
  have c1 : Continuous fun z : ℝ² => z 1 := by fun_prop
  have hd : ∀ w : ℝ², ‖w‖ ≤ 1 → |φ (y + w 1) - φ y| ≤ L := fun w hw => by
    refine (hL _ _).trans ?_
    rw [add_sub_cancel_left]
    exact mul_le_of_le_one_right hL0 ((abs_coord_le w).2.trans hw)
  have hm : Measurable fun w : ℝ² => φ (y + w 1) := (hφ.comp (continuous_const.add c1)).measurable
  have i1 : Integrable fun w => ker τ w * (φ (y + w 1) - φ y) := integrable_ker_mul τ (hm.sub_const _) hd
  have h1 : ∫ w, ker τ w * φ (y + w 1) = √3 / 2 * φ y + ∫ w, ker τ w * (φ (y + w 1) - φ y) := by
    rw [← integral_ker τ, ← integral_mul_const, ← integral_add ((integrable_ker τ).mul_const _) i1]
    congr 1
    funext w
    ring
  rw [h1, sub_add_cancel_left, abs_neg, ← integral_ker τ, ← integral_mul_const]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_ker τ).mul_const L) (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ker_nonneg _ _)]
  rcases le_or_gt ‖w‖ 1 with h | h
  · exact mul_le_mul_of_nonneg_left (hd w h) (ker_nonneg _ _)
  · rw [ker_eq_zero h, zero_mul, zero_mul]

/-- The mean of a function of the height that is affine near the site is its value there. -/
theorem mean_eq (τ : ℝ) {φ : ℝ → ℝ} {y a b : ℝ} (h : ∀ z, |z - y| ≤ 2 → φ z = a * z + b) :
    ∫ w, ker τ w * φ (y + w 1) = √3 / 2 * φ y := by
  have c1 : Measurable fun z : ℝ² => z 1 := by fun_prop
  have i1 : Integrable fun w : ℝ² => ker τ w * (a * w 1) :=
    integrable_ker_mul τ (c1.const_mul a) (c := |a|) fun w hw => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) ((abs_coord_le w).2.trans hw)
  have h1 : (fun w : ℝ² => ker τ w * φ (y + w 1)) = fun w => ker τ w * φ y + ker τ w * (a * w 1) := by
    funext w
    rcases le_or_gt ‖w‖ 1 with hw | hw
    · have h2 := (abs_coord_le w).2.trans hw
      rw [h (y + w 1) (by rw [add_sub_cancel_left]; linarith), h y (by simp)]
      ring
    · rw [ker_eq_zero hw]
      ring
  rw [h1, integral_add ((integrable_ker τ).mul_const _) i1, integral_ker_height, integral_mul_const, integral_ker, add_zero]

end LatK

end

end E99Hoop
