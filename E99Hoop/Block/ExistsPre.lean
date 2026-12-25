module

public import E99Hoop.Block.GeoDefs
public import E99Hoop.Box.BoxLimitMass
public import E99Hoop.Price.ToLimit
public import E99Hoop.Rim.Hull

@[expose] public section

/-!
# The limit of the blocks, 1: scaled compact sets and the weak limit (Lean push HBLK, helper B)

* `Ex.near_hull`, `Ex.near_band`, `Ex.near_strip`: a compact set in `S.G ι`, `S.G' ι`, `S.strip ι`, scaled up by `√D`, lies for large `n` in the hull, in the column at the depths
  `[0, 3ιN]` (its points in the hull), in the strip off the end radii. From `HullLocal` and `Column`.
* `Ex.Pre S ι μ`: `μ` is the weak limit of the scaled excess of the triangles counted by `cost`; `Ex.exists_pre`: a subsequence has one.
* `Ex.Pre.weak`, `Ex.Pre.mass`, `Ex.Pre.lim`: the fields of the same names of `Blk`.

Used: `Limit.exists_weak_limit` (push HLIM), `Box.Cl.measure_le_of_test`, `Box.Cl.exWith_le` (push HBOX), `Price/Coords.lean`, `Price/ToLimit.lean` (push HPRICE).
Rows proposed (the registry holds the reviewed verdict): none of its own; a step of Proposition 6.3.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Block

noncomputable section

namespace Ex

variable (S : Runs)

/-- The point `z` in the coordinates of the limit. -/
def sc (n : ℕ) (z : ℝ²) : ℝ² := (S.R n)⁻¹ • (z - S.o n)

theorem R_pos (n : ℕ) : 0 < S.R n := Real.sqrt_pos.2 (by linarith [(S.H n).D_ge])

theorem R_top : Tendsto S.R atTop atTop := Real.tendsto_sqrt_atTop.comp S.top

theorem pos_sc (n : ℕ) (z : ℝ²) : pos (S.o n) S.φ z = S.R n * pos 0 S.φ (sc S n z) := by
  have h := Price.pos_scale (R_pos S n).ne' (S.o n) 0 z S.φ
  rwa [smul_zero, add_zero] at h

theorem lvl_sc (n : ℕ) (z : ℝ²) : lvl (S.o n) S.φ z = S.R n * lvl 0 S.φ (sc S n z) := by
  have h := Price.lvl_scale (R_pos S n).ne' (S.o n) 0 z S.φ
  rwa [smul_zero, add_zero] at h

theorem continuous_pos (φ : ℝ) : Continuous fun z : ℝ² => pos 0 φ z := by
  unfold pos
  fun_prop

theorem continuous_lvl (φ : ℝ) : Continuous fun z : ℝ² => lvl 0 φ z := by
  unfold lvl
  fun_prop

theorem norm_le (φ : ℝ) (z : ℝ²) : ‖z‖ ≤ |pos 0 φ z| + |lvl 0 φ z| := by
  have h := Price.dist_le_pos_lvl 0 φ z 0
  rwa [Price.pos_self, Price.lvl_self, sub_zero, sub_zero, dist_zero_right] at h

/-- The open rectangle in the frame `φ`. -/
def box (φ a b c d : ℝ) : Set ℝ² := {z | a < pos 0 φ z ∧ pos 0 φ z < b ∧ c < lvl 0 φ z ∧ lvl 0 φ z < d}

theorem isOpen_box (φ a b c d : ℝ) : IsOpen (box φ a b c d) :=
  (isOpen_lt continuous_const (continuous_pos φ)).inter ((isOpen_lt (continuous_pos φ) continuous_const).inter
    ((isOpen_lt continuous_const (continuous_lvl φ)).inter (isOpen_lt (continuous_lvl φ) continuous_const)))

/-- A compact set in an open rectangle keeps a distance from its sides. -/
theorem gap {φ a b c d : ℝ} {K : Set ℝ²} (hK : IsCompact K) (h : K ⊆ box φ a b c d) :
    ∃ δ > 0, ∀ w ∈ K, a + δ ≤ pos 0 φ w ∧ pos 0 φ w ≤ b - δ ∧ c + δ ≤ lvl 0 φ w ∧ lvl 0 φ w ≤ d - δ := by
  have h1 := continuous_pos φ
  have h2 := continuous_lvl φ
  obtain ⟨δ, hδ, h3⟩ := hK.exists_forall_le' (f := fun w => min (min (pos 0 φ w - a) (b - pos 0 φ w)) (min (lvl 0 φ w - c) (d - lvl 0 φ w))) (a := 0)
    (by fun_prop) fun w hw => by
      obtain ⟨h4, h5, h6, h7⟩ := h hw
      exact lt_min (lt_min (sub_pos.2 h4) (sub_pos.2 h5)) (lt_min (sub_pos.2 h6) (sub_pos.2 h7))
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have h4 := h3 w hw
  simp only [le_min_iff] at h4
  obtain ⟨⟨h5, h6⟩, h7, h8⟩ := h4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem G'_eq (ι : ℝ) : S.G' ι = box S.φ 0 S.lam (-(3 * ι * S.lam)) 1 := rfl

theorem G_eq (ι : ℝ) : S.G ι = box S.φ 0 S.lam (-(3 * ι * S.lam)) 0 := by
  ext z
  simp only [Runs.G, Runs.G', Runs.ν, Dens.halfPlane, box, Set.mem_inter_iff, Set.mem_ofPred_eq]
  change lvl 0 S.φ z < 0 ∧ _ ↔ _
  constructor
  · rintro ⟨h1, h2, h3, h4, -⟩
    exact ⟨h2, h3, h4, h1⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h4, h1, h2, h3, h4.trans one_pos⟩

theorem strip_eq (ι : ℝ) : S.strip ι = box S.φ 0 S.lam (-(2 * ι * S.lam)) (-(ι * S.lam)) := rfl

theorem isOpen_G (ι : ℝ) : IsOpen (S.G ι) := by
  rw [G_eq]
  exact isOpen_box _ _ _ _ _

theorem isOpen_strip (ι : ℝ) : IsOpen (S.strip ι) := by
  rw [strip_eq]
  exact isOpen_box _ _ _ _ _

theorem G_sub (ι : ℝ) : S.G ι ⊆ S.G' ι := Set.inter_subset_right

theorem strip_sub {ι : ℝ} (hι : 0 < ι) : S.strip ι ⊆ S.G ι := by
  rw [G_eq, strip_eq]
  rintro z ⟨h1, h2, h3, h4⟩
  have h5 := mul_pos hι S.lam_pos
  exact ⟨h1, h2, by linarith, by linarith⟩

/-- The number of sides, in units of `√D`, times a constant. -/
theorem len_mul (k : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, (k * S.lam - δ) * S.R n ≤ k * S.N n ∧ k * S.N n ≤ (k * S.lam + δ) * S.R n := by
  have h := S.len.const_mul k
  filter_upwards [h.eventually_const_lt (show k * S.lam - δ < k * S.lam by linarith), h.eventually_lt_const (show k * S.lam < k * S.lam + δ by linarith)] with n h1 h2
  have hR := R_pos S n
  have h3 : k * ((S.N n : ℝ) / √(S.H n).D) = k * S.N n / S.R n := (mul_div_assoc _ _ _).symm
  rw [h3] at h1 h2
  exact ⟨((lt_div_iff₀ hR).1 h1).le, ((div_lt_iff₀ hR).1 h2).le⟩

/-- **A compact set in the block lies in the hull.** -/
theorem near_hull (h1 : HullLocal) {ι : ℝ} (hι : 0 < ι) {K : Set ℝ²} (hK : IsCompact K) (h : K ⊆ S.G ι) :
    ∀ᶠ n in atTop, ∀ z, sc S n z ∈ K → z ∈ hull (S.A n) := by
  rw [G_eq] at h
  obtain ⟨δ, hδ, hg⟩ := gap hK h
  have hl := S.lam_pos
  have h0 := mul_pos hι hl
  filter_upwards [h1 S (S.lam + 3 * ι * S.lam) δ (by nlinarith) hδ] with n hn z hz
  obtain ⟨g1, g2, g3, g4⟩ := hg _ hz
  have hR := R_pos S n
  refine (hn z ?_).1 ?_ ?_
  · rw [pos_sc, abs_mul, abs_of_pos hR, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hR.le
  · rw [lvl_sc, mul_comm (S.R n), ← neg_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hR.le
  · rw [lvl_sc, mul_comm (S.R n), ← neg_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hR.le

/-- **A compact set in the rectangle**: its points in the hull lie in the column at the depths that `cost` counts. -/
theorem near_band (h2 : Column) {ι : ℝ} (hι : 0 < ι) {K : Set ℝ²} (hK : IsCompact K) (h : K ⊆ S.G' ι) :
    ∀ᶠ n in atTop, ∀ z ∈ hull (S.A n), sc S n z ∈ K → z ∈ (S.H n).band (S.a n) (S.N n) 0 (3 * ι * S.N n) := by
  rw [G'_eq] at h
  obtain ⟨δ, hδ, hg⟩ := gap hK h
  have h0 := mul_pos hι S.lam_pos
  filter_upwards [h2 S (3 * ι * S.lam) (δ / 2) (by linarith) (by linarith), len_mul S (3 * ι) (half_pos hδ)] with n hn hN z hzA hz
  obtain ⟨g1, g2, g3, g4⟩ := hg _ hz
  have hR := R_pos S n
  have p1 : δ / 2 * S.R n ≤ pos (S.o n) S.φ z := by
    rw [pos_sc, mul_comm (S.R n)]
    exact mul_le_mul_of_nonneg_right (by linarith) hR.le
  have p2 : pos (S.o n) S.φ z ≤ (S.lam - δ / 2) * S.R n := by
    rw [pos_sc, mul_comm (S.R n)]
    exact mul_le_mul_of_nonneg_right (by linarith) hR.le
  have p3 : (-(3 * ι * S.lam) + δ) * S.R n ≤ lvl (S.o n) S.φ z := by
    rw [lvl_sc, mul_comm (S.R n)]
    exact mul_le_mul_of_nonneg_right g3 hR.le
  have p4 := mul_pos hδ hR
  obtain ⟨q1, -, q3⟩ := hn z hzA p1 p2 (by linarith)
  refine ⟨hzA, q1, Metric.infDist_nonneg, ?_⟩
  have := (abs_le.1 q3).2
  linarith [hN.1]

/-- **A compact set in the strip** lies in the strip of the run, off its end radii. -/
theorem near_strip (h1 : HullLocal) (h2 : Column) {ι : ℝ} (hι : 0 < ι) {K : Set ℝ²} (hK : IsCompact K) (h : K ⊆ S.strip ι) :
    ∀ᶠ n in atTop, ∀ z, sc S n z ∈ K → z ∈ (S.H n).band (S.a n) (S.N n) (ι * S.N n) (2 * ι * S.N n) ∩ (S.H n).ends (S.a n) (S.N n) := by
  have h' := h.trans (strip_sub S hι)
  rw [strip_eq] at h
  obtain ⟨δ, hδ, hg⟩ := gap hK h
  have h0 := mul_pos hι S.lam_pos
  filter_upwards [near_hull S h1 hι hK h', h2 S (3 * ι * S.lam) (δ / 2) (by linarith) (by linarith), len_mul S ι (half_pos hδ),
    len_mul S (2 * ι) (half_pos hδ)] with n hA hn hN hN' z hz
  have hzA := hA z hz
  obtain ⟨g1, g2, g3, g4⟩ := hg _ hz
  have hR := R_pos S n
  have p1 : δ / 2 * S.R n ≤ pos (S.o n) S.φ z := by
    rw [pos_sc, mul_comm (S.R n)]
    exact mul_le_mul_of_nonneg_right (by linarith) hR.le
  have p2 : pos (S.o n) S.φ z ≤ (S.lam - δ / 2) * S.R n := by
    rw [pos_sc, mul_comm (S.R n)]
    exact mul_le_mul_of_nonneg_right (by linarith) hR.le
  have p3 : (-(2 * ι * S.lam) + δ) * S.R n ≤ lvl (S.o n) S.φ z := by
    rw [lvl_sc, mul_comm (S.R n)]
    exact mul_le_mul_of_nonneg_right g3 hR.le
  have p4 : lvl (S.o n) S.φ z ≤ (-(ι * S.lam) - δ) * S.R n := by
    rw [lvl_sc, mul_comm (S.R n)]
    exact mul_le_mul_of_nonneg_right g4 hR.le
  have p5 := mul_pos hδ hR
  have p6 := mul_pos h0 hR
  obtain ⟨q1, q2, q3⟩ := hn z hzA p1 p2 (by linarith)
  obtain ⟨q4, q5⟩ := abs_le.1 q3
  exact ⟨⟨hzA, q1, by linarith [hN.2], by linarith [hN'.1]⟩, q2⟩

/- ### The weak limit -/

/-- The points that `cost` counts, not far from the origin. -/
def U (ι : ℝ) (n : ℕ) : Set ℝ² := {z | z ∈ (S.H n).band (S.a n) (S.N n) 0 (3 * ι * S.N n) ∧ ‖sc S n z‖ ≤ S.lam + 3 * ι * S.lam + 1}

/-- `μ` is the weak limit of the scaled excess of the triangles that `cost` counts. -/
def Pre (ι : ℝ) (μ : Measure ℝ²) : Prop :=
  ∀ f : ℝ² → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n => (S.R n)⁻¹ * Box.exWith (S.tri n) (U S ι n) fun T => f (sc S n (centroid T))) atTop (𝓝 (∫ z, f z ∂μ))

theorem Pre.comp {S : Runs} {ι : ℝ} {μ : Measure ℝ²} (h : Pre S ι μ) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) : Pre (S.comp hψ) ι μ :=
  fun f h1 h2 => (h f h1 h2).comp hψ.tendsto_atTop

theorem ex_nonneg {n : ℕ} {T : Finset ℝ²} (hT : T ∈ S.tri n) : 0 ≤ exF T := ((S.H n).adm T hT).exF_nonneg

theorem exIn_U_le (ι : ℝ) (n : ℕ) : exIn (S.tri n) (U S ι n) ≤ (S.H n).cost ι (S.a n) (S.N n) := by
  classical
  unfold Rim.RimData.cost exIn
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T hT _ => ex_nonneg S (Finset.mem_filter.1 hT).1
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hT
  exact Finset.mem_filter.2 ⟨h1, h2.1⟩

/-- **A subsequence with a weak limit.** -/
theorem exists_pre {ι c : ℝ} (hι : 0 < ι) (hc : ∀ n, (S.H n).cost ι (S.a n) (S.N n) ≤ c * S.R n) :
    ∃ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (μ : Measure ℝ²), IsFiniteMeasure μ ∧ Pre (S.comp hψ) ι μ := by
  classical
  set M := S.lam + 3 * ι * S.lam + 1 with hM
  have hM0 : 0 < M := by
    have h1 := S.lam_pos
    have h2 := mul_pos hι h1
    linarith
  obtain ⟨ψ, hψ, ν, hν, hlim⟩ := Limit.exists_weak_limit (fun n => (S.tri n).filter fun T => centroid T ∈ U S ι n)
    (fun n T => (S.R n)⁻¹ * exF T) (fun n T => M⁻¹ • sc S n (centroid T)) (K := c)
    (fun n T hT => mul_nonneg (inv_pos.2 (R_pos S n)).le (ex_nonneg S (Finset.mem_filter.1 hT).1))
    (fun n => by
      rw [← Finset.mul_sum, inv_mul_le_iff₀ (R_pos S n), mul_comm]
      exact (exIn_U_le S ι n).trans (hc n))
    (Eventually.of_forall fun n T hT => by
      have h1 : ‖sc S n (centroid T)‖ ≤ M := (Finset.mem_filter.1 hT).2.2
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hM0).le, inv_mul_le_iff₀ hM0]
      linarith)
  have hcont : Continuous fun z : ℝ² => M • z := continuous_const_smul _
  refine ⟨ψ, hψ, ν.map fun z => M • z, inferInstance, fun f hf hfc => ?_⟩
  rw [integral_map hcont.aemeasurable hf.aestronglyMeasurable]
  refine (hlim (fun z => f (M • z)) (hf.comp hcont) (hfc.comp_smul hM0.ne')).congr fun n => ?_
  rw [Box.exWith, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [mul_assoc]
  rw [smul_inv_smul₀ hM0.ne']
  rfl

variable {S} {ι : ℝ} {μ : Measure ℝ²}

/-- The centroid of a triangle lies in the hull of the set. -/
theorem centroid_mem {n : ℕ} {T : Finset ℝ²} (hT : T ∈ S.tri n) : centroid T ∈ hull (S.A n) := by
  have h := (S.H n).del.triple T hT
  exact convexHull_mono (Finset.coe_subset.2 h.1) (Price.centroid_mem_hull h.2.1)

/-- The field `weak` of `Blk`: near the open rectangle all triangles count. -/
theorem Pre.weak (h : Pre S ι μ) (h2 : Column) (hι : 0 < ι) (f : ℝ² → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) (hfG : tsupport f ⊆ S.G' ι) :
    Tendsto (fun n => (S.R n)⁻¹ * ∑ T ∈ S.tri n, exF T * f ((S.R n)⁻¹ • (centroid T - S.o n))) atTop (𝓝 (∫ x, f x ∂μ)) := by
  classical
  refine (h f hf hfc).congr' ?_
  filter_upwards [near_band S h2 hι hfc hfG] with n hn
  congr 1
  rw [Box.exWith]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun T hT hT' => ?_
  have h1 : sc S n (centroid T) ∉ tsupport f := fun hcon => by
    refine hT' (Finset.mem_filter.2 ⟨hT, hn _ (centroid_mem hT) hcon, ?_⟩)
    obtain ⟨g1, g2, g3, g4⟩ := hfG hcon
    have h3 := norm_le S.φ (sc S n (centroid T))
    have h4 := mul_pos hι S.lam_pos
    have h5 : |pos 0 S.φ (sc S n (centroid T))| ≤ S.lam := abs_le.2 ⟨by linarith, g2.le⟩
    have h6 : |lvl 0 S.φ (sc S n (centroid T))| ≤ 3 * ι * S.lam + 1 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  change exF T * f (sc S n (centroid T)) = 0
  rw [image_eq_zero_of_notMem_tsupport h1, mul_zero]

/-- The field `mass` of `Blk`. -/
theorem Pre.mass [IsFiniteMeasure μ] (h : Pre S ι μ) (c : ℝ) (hc : ∀ᶠ n in atTop, (S.H n).cost ι (S.a n) (S.N n) ≤ c * S.R n) : μ.real Set.univ ≤ c := by
  classical
  have hc0 : 0 ≤ c := by
    obtain ⟨n, hn⟩ := hc.exists
    have h1 : 0 ≤ (S.H n).cost ι (S.a n) (S.N n) := by
      unfold Rim.RimData.cost exIn
      exact Finset.sum_nonneg fun T hT => ex_nonneg S (Finset.mem_filter.1 hT).1
    exact le_of_mul_le_mul_right (by rw [zero_mul]; exact h1.trans hn) (R_pos S n)
  refine ENNReal.toReal_le_of_le_ofReal hc0 (Box.Cl.measure_le_of_test isOpen_univ fun f hf hfc _ hf01 => ?_)
  refine le_of_tendsto (h f hf hfc) (hc.mono fun n hn => ?_)
  rw [inv_mul_le_iff₀ (R_pos S n), mul_comm]
  exact (Box.Cl.exWith_le (fun T => hf01 _) (fun T _ h1 _ => h1) fun T hT _ => ex_nonneg S hT).trans ((exIn_U_le S ι n).trans hn)

/-- **The setting of Section 2.1** on the block: the field `lim` of `Blk`. -/
theorem Pre.lim (h : Pre S ι μ) (h1 : HullLocal) (h2 : Column) (hι : 0 < ι) : Box.Lim (S.G ι) S.R S.A S.o S.tri (μ.restrict (S.G ι)) where
  isOpen := isOpen_G S ι
  sep := fun n => (S.H n).hoop.sep
  del := fun n => (S.H n).del
  top := R_top S
  clean := fun y s _ hG => by
    filter_upwards [near_hull S h1 hι (isCompact_closedBall y s) hG] with n hn
    refine ⟨fun T hT _ => (S.H n).adm T hT, fun z hz => ?_⟩
    have h3 : z ∈ hull (S.A n) := hn z ((Box.mem_disk (R_pos S n)).1 hz)
    exact ((S.H n).del.cover).ge h3
  weak := fun f hf hfc hfG => by
    have h3 : ∫ x, f x ∂(μ.restrict (S.G ι)) = ∫ x, f x ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => image_eq_zero_of_notMem_tsupport fun hcon => hx (hfG hcon)
    rw [h3]
    exact h.weak h2 hι f hf hfc (hfG.trans (G_sub S ι))

end Ex

end

end E99Hoop.Block
