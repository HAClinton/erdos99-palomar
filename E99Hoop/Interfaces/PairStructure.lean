module

public import E99Hoop.Interfaces.HoopLimit
public import E99Hoop.Interfaces.Flux
public import E99Hoop.Dens.DiskTrace

@[expose] public section

/-!
# The density calculus at the hoops: two statements are left

The density calculus (P0 to P5, section 3 of h2's RESULT.md, review sk294) is proved by Lean push HDENS in `Dens/`. At the hoops it needs two inputs:

* `ClassesIso` (P0): the classes of a limit object fill small disks up to the square of the mass;
* `PairPrice b` (P3 (c), Proposition 3.10): where two classes meet along a line, `μ` is at least `b` per unit of length.

From these follow here `TraceCover` (Lemma 2.2 (b)), `OneClassOfNoMass` (end of 8.1) and `FluxBound b` (the inequality behind Lemmas 8.2 and 8.3).
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop

noncomputable section

/-- **P0 at the hoops**: a disk whose double lies in the open unit disk is filled by one class, up to a constant times the square of the mass of the double. -/
def ClassesIso : Prop :=
  ∀ (A : ℕ → Finset ℝ²), HoopSeq A → ∀ L : HoopLimit A, ∃ C : ℝ, 0 ≤ C ∧ Dens.Iso (Metric.ball (0 : ℝ²) 1) L.μ L.E C

/-- **Proposition 3.10 at the scale of the hoop**: at almost every point (for `μ`) of the open disk where two classes meet along a line and `μ` is length
times a density `1/|c|` there, this density is at least `b`. -/
def PairPrice (b : ℝ) : Prop :=
  ∀ (A : ℕ → Finset ℝ²), HoopSeq A → ∀ L : HoopLimit A, Priced b (L.μ.restrict (Metric.ball 0 1)) L.E

/-- The classes of a limit object are a partition of the open disk. -/
theorem HoopLimit.isPartition {A : ℕ → Finset ℝ²} (L : HoopLimit A) : Dens.IsPartition (Metric.ball (0 : ℝ²) 1) L.E :=
  ⟨L.meas, L.disj, L.sub, L.cover⟩

/-- **Lemma 2.2 (b)** from P0. -/
theorem traceCover_of (h : ClassesIso) : TraceCover := by
  intro A hA L
  obtain ⟨C, hC, hiso⟩ := h A hA L
  exact Dens.ae_exists_trace L.isPartition hC hiso

/-- **End of 8.1** from P0. -/
theorem oneClassOfNoMass_of (h : ClassesIso) : OneClassOfNoMass := by
  intro A hA L h0
  obtain ⟨C, hC, hiso⟩ := h A hA L
  obtain ⟨i, hi⟩ := Dens.one_class_trace L.isPartition hiso ((measureReal_eq_zero_iff).1 h0)
  exact ⟨i, Eventually.of_forall hi⟩

/-- **The flux inequality** from P0 and Proposition 3.10. -/
theorem fluxBound_of {b : ℝ} (hb : 0 < b) (h : ClassesIso) (hp : PairPrice b) : FluxBound b := by
  intro A hA L ψ Λ κ h1 h2
  obtain ⟨C, hC, hiso⟩ := h A hA L
  exact (trace_and_flux hC hb L.isPartition hiso (hp A hA L)).2 ψ Λ κ h1 h2

end

end E99Hoop
