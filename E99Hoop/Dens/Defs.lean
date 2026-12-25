module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

/-! # The density calculus: definitions

A finite measure `m` on the plane, an open set `G`, and countably many disjoint measurable sets `E i` that cover `G` up to
area 0 (the classes). The one hypothesis of the calculus is `Iso`: a disk whose double lies in `G` is filled by one class up to
an area at most `C` times the square of the mass of the double. For labelled disks it is proved in `Labels.lean`
(P0 of section 3.1 of data/erdos-99/hoop/leanplan/h2/RESULT.md).

Lean push HDENS, 2026-12-22. -/

open MeasureTheory Metric Set Filter Topology

namespace E99Hoop.Dens

/-- The plane. -/
abbrev Pl := EuclideanSpace ℝ (Fin 2)

/-- The divergence of a plane field. -/
noncomputable def divg (P : Pl → Pl) (x : Pl) : ℝ :=
  ∑ k : Fin 2, (fderiv ℝ P x (EuclideanSpace.single k 1)) k

/-- Disjoint measurable subsets of `G` that cover `G` up to area 0. -/
structure IsPartition {ι : Type*} (G : Set Pl) (E : ι → Set Pl) : Prop where
  meas : ∀ i, MeasurableSet (E i)
  disj : Pairwise (Function.onFun Disjoint E)
  sub : ∀ i, E i ⊆ G
  cover : volume (G \ ⋃ i, E i) = 0

/-- A disk whose double lies in `G` is filled by one class, up to `C` times the square of the mass of the double. -/
def Iso {ι : Type*} (G : Set Pl) (m : Measure Pl) (E : ι → Set Pl) (C : ℝ) : Prop :=
  ∀ x : Pl, ∀ r : ℝ, 0 < r → closedBall x (2 * r) ⊆ G →
    ∃ i, volume.real (ball x r \ E i) ≤ C * m.real (closedBall x (2 * r)) ^ 2

/-- The set `E` fills the half disks `{⟨z - x, u⟩ > 0}` at `x` up to `o(r²)`. -/
def FillsHalf (E : Set Pl) (x u : Pl) : Prop :=
  Tendsto (fun r : ℝ => volume.real ({z ∈ ball x r | 0 < inner ℝ (z - x) u} \ E) / r ^ 2) (𝓝[>] 0) (𝓝 0)

/-- Near `x` the measure is, to first order, length divided by `‖g‖` on the line through `x` normal to `g`. -/
structure FlatAt (m : Measure Pl) (x g : Pl) : Prop where
  dens : Tendsto (fun r : ℝ => m.real (closedBall x r) / (2 * r)) (𝓝[>] 0) (𝓝 (1 / ‖g‖))
  off : ∀ h : ℝ, 0 < h →
    Tendsto (fun r : ℝ => m.real {z ∈ closedBall x r | h * r ≤ |inner ℝ (z - x) (‖g‖⁻¹ • g)|} / r) (𝓝[>] 0) (𝓝 0)

lemma volume_real_ball (x : Pl) {r : ℝ} (hr : 0 ≤ r) : volume.real (ball x r) = Real.pi * r ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr]
  simp [mul_comm, Real.pi_pos.le]

lemma volume_real_closedBall (x : Pl) {r : ℝ} (hr : 0 ≤ r) : volume.real (closedBall x r) = Real.pi * r ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr]
  simp [mul_comm, Real.pi_pos.le]

/-- The mass of a closed disk is a measurable function of the centre. -/
lemma measurable_mass (m : Measure Pl) [IsFiniteMeasure m] (r : ℝ) : Measurable fun x => m (closedBall x r) := by
  have h : MeasurableSet {p : Pl × Pl | dist p.2 p.1 ≤ r} :=
    (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  exact measurable_measure_prodMk_left h

/-- At almost every point, by area, the mass of small disks is `o(r)`. -/
lemma ae_mass_div_tendsto_zero (m : Measure Pl) [IsFiniteMeasure m] :
    ∀ᵐ x ∂(volume : Measure Pl), Tendsto (fun r : ℝ => m.real (closedBall x r) / r) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv m (volume : Measure Pl), Measure.rnDeriv_lt_top m volume] with x hx hfin
  have h1 := (ENNReal.tendsto_toReal hfin.ne).comp hx
  have h2 : Tendsto (fun r : ℝ => Real.pi * r) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun r : ℝ => Real.pi * r) (𝓝 0) (𝓝 (Real.pi * 0)) := tendsto_id.const_mul _
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 := h1.mul h2
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr : 0 < r := hr
  have hv := volume_real_closedBall x hr.le
  rw [measureReal_def] at hv
  simp only [Function.comp_apply, ENNReal.toReal_div, hv, measureReal_def]
  have := Real.pi_pos
  field_simp

end E99Hoop.Dens
