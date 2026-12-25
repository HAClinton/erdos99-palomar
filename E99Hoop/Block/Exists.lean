module

public import E99Hoop.Block.ExistsPre
public import E99Hoop.Box.BoxLimitArea
public import E99Hoop.Price.CollarGrid

@[expose] public section

/-!
# The limit of the blocks, 2: the class of the strip and the theorem (Lean push HBLK, helper B)

`blockExists_of : HullLocal → Column → BlockExists`, Section 6.3 with (6.3). The constants: `σ₁` is `σ_a` of Theorem D5, `C = 400π`.

The classes come from push HBOX's `Box.classesExist`; `Box.Cl.area_far` (push HBOX: Besicovitch's covering theorem and D5) bounds the area of the classes in the strip whose
directions leave those of `θ`: at most `200π · 2ιη · ι²lam²`, less than a quarter of the area `ι lam²` of the strip. So some class is near `θ`, and only one can be.
Rows proposed (the registry holds the reviewed verdict): none of its own; a step of Proposition 6.3.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Block

noncomputable section

namespace Ex

variable (S : Runs)

/-- The strip has at least a quarter of its area (all of it, but this is enough). -/
theorem strip_area {ι : ℝ} (hι : 0 < ι) : ENNReal.ofReal (ι * S.lam ^ 2 / 4) ≤ volume (S.strip ι) := by
  have hl := S.lam_pos
  have h0 := mul_pos hι hl
  let x := Price.pt 0 S.φ (S.lam / 2) (-(3 / 2 * (ι * S.lam)))
  have h1 : volume.real (slab x S.φ (S.lam / 4) (-(ι * S.lam / 4)) (ι * S.lam / 4)) = ι * S.lam ^ 2 / 4 := by
    rw [Price.Col.volume_slab x S.φ (by linarith) (by linarith)]
    ring
  have h2 : slab x S.φ (S.lam / 4) (-(ι * S.lam / 4)) (ι * S.lam / 4) ⊆ S.strip ι := by
    intro z hz
    rw [mem_slab] at hz
    obtain ⟨h3, h4, h5⟩ := hz
    have h6 : pos x S.φ z = pos 0 S.φ z - S.lam / 2 := by
      have h := Price.pos_pt 0 S.φ (S.lam / 2) (-(3 / 2 * (ι * S.lam)))
      change pos 0 S.φ x = _ at h
      rw [← h]
      simp only [pos, ← inner_sub_left]
      congr 1
      abel
    have h7 : lvl x S.φ z = lvl 0 S.φ z + 3 / 2 * (ι * S.lam) := by
      have h := Price.lvl_pt 0 S.φ (S.lam / 2) (-(3 / 2 * (ι * S.lam)))
      change lvl 0 S.φ x = _ at h
      rw [← sub_neg_eq_add, ← h]
      simp only [lvl, ← inner_sub_left]
      congr 1
      abel
    rw [h6] at h3
    rw [h7] at h4 h5
    obtain ⟨h8, h9⟩ := abs_le.1 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [← h1, measureReal_def]
  exact ENNReal.ofReal_toReal_le.trans (measure_mono h2)

/-- One class near the directions `t` nearly fills the open set `V`. (Push HBOX's `Cl.exists_class`, for any set in place of a band.) -/
theorem exists_class {G : Set ℝ²} {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {μ : Measure ℝ²} (K : Box.Classes G R Y o μ) (hR : Tendsto R atTop atTop)
    {t : ℕ → ℝ} (hdich : ∀ i, Limit.Near R (K.dir i) t ∨ Tendsto (fun n => R n * tiltDist (K.dir i n) (t n)) atTop atTop) {V : Set ℝ²} (hG : V ⊆ G) {v : ℝ}
    (hv : 0 ≤ v) (hvV : ENNReal.ofReal v < volume V)
    (hfar : volume {z | z ∈ V ∧ ∃ i, z ∈ K.E i ∧ Tendsto (fun n => R n * tiltDist (K.dir i n) (t n)) atTop atTop} ≤ ENNReal.ofReal v) :
    ∃ P, Limit.Near R (K.dir P) t ∧ volume.real (V \ K.E P) ≤ v := by
  set F := {z | z ∈ V ∧ ∃ i, z ∈ K.E i ∧ Tendsto (fun n => R n * tiltDist (K.dir i n) (t n)) atTop atTop}
  have hR0 : ∀ᶠ n in atTop, 0 ≤ R n := hR.eventually_ge_atTop 0
  have hnull : volume (F ∪ (G \ ⋃ i, K.E i)) ≤ ENNReal.ofReal v := by
    refine (measure_union_le _ _).trans ?_
    rw [K.part.cover, add_zero]
    exact hfar
  obtain ⟨P, hP⟩ : ∃ P, Limit.Near R (K.dir P) t := by
    by_contra! hno
    refine absurd ((measure_mono (fun z hz => ?_)).trans hnull) (not_le.2 hvV)
    by_cases h : z ∈ ⋃ i, K.E i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
      exact Or.inl ⟨hz, i, hi, (hdich i).resolve_left (hno i)⟩
    · exact Or.inr ⟨hG hz, h⟩
  refine ⟨P, hP, ENNReal.toReal_le_of_le_ofReal hv ((measure_mono ?_).trans hnull)⟩
  rintro z ⟨hz, hzP⟩
  by_cases h : z ∈ ⋃ i, K.E i
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
    refine Or.inl ⟨hz, i, hi, (hdich i).resolve_left fun hn => ?_⟩
    have hne : i ≠ P := fun hiP => hzP (hiP ▸ hi)
    exact (hn.trans hR0 hP.symm).not_tendsto (K.far i P hne)
  · exact Or.inr ⟨hG hz, h⟩

/-- **The area of the classes far from `θ` in the strip**, for any runs and classes. -/
theorem strip_far (h1 : HullLocal) (h2 : Column) : ∃ σa > 0, ∀ (S : Runs) (ι η : ℝ) (θ : ℕ → ℝ) (p : ℕ → ℝ²) (μ : Measure ℝ²) (K : Box.Classes (S.G ι) S.R S.A S.o μ),
    0 < ι → 0 < η → ι * η ≤ σa → (∀ n, (S.H n).FitsStrip ι (ι * η) (S.a n) (S.N n) (θ n) (p n)) →
      volume {z | z ∈ S.strip ι ∧ ∃ i, z ∈ K.E i ∧ Tendsto (fun n => S.R n * tiltDist (K.dir i n) (θ n)) atTop atTop} ≤
        ENNReal.ofReal (200 * π * (2 * (ι * η) * ι ^ 2 * S.lam ^ 2)) := by
  classical
  obtain ⟨σa, hσa, harea⟩ := Box.Cl.area_far
  refine ⟨σa, hσa, fun S ι η θ p μ K hι hη hσ hfit => ?_⟩
  let W : ℕ → Set ℝ² := fun n => (S.H n).band (S.a n) (S.N n) (ι * S.N n) (2 * ι * S.N n) ∩ (S.H n).ends (S.a n) (S.N n)
  let V : ℕ → Set ℝ² := fun n => if (S.N n : ℝ) ^ 2 ≤ 2 * S.lam ^ 2 * S.R n ^ 2 then W n else ∅
  have hl := S.lam_pos
  have hN : ∀ᶠ n in atTop, (S.N n : ℝ) ^ 2 ≤ 2 * S.lam ^ 2 * S.R n ^ 2 := by
    filter_upwards [len_mul S 1 (show 0 < 2 / 5 * S.lam by linarith)] with n hn
    have h3 : (S.N n : ℝ) ≤ 7 / 5 * S.lam * S.R n := by linarith [hn.2]
    have h4 := pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2
    have h5 : 0 ≤ S.lam ^ 2 * S.R n ^ 2 := by positivity
    calc (S.N n : ℝ) ^ 2 ≤ (7 / 5 * S.lam * S.R n) ^ 2 := h4
      _ = 49 / 25 * (S.lam ^ 2 * S.R n ^ 2) := by ring
      _ ≤ 2 * (S.lam ^ 2 * S.R n ^ 2) := by linarith
      _ = _ := by ring
  refine harea K (R_top S) (fun n => (S.H n).hoop.sep) (isOpen_strip S ι) (V := V) (fun y s hys => ?_) (t := θ) (A := 0) hσ fun n => ⟨θ n, p n, ?_, ?_⟩
  · filter_upwards [hN, near_strip S h1 h2 hι (isCompact_closedBall y s) hys] with n h3 h4 z hz
    simp only [V, if_pos h3]
    exact h4 z ((Box.mem_disk (R_pos S n)).1 hz)
  · rw [tiltDist_self, zero_div]
  · by_cases h3 : (S.N n : ℝ) ^ 2 ≤ 2 * S.lam ^ 2 * S.R n ^ 2
    · simp only [V, if_pos h3]
      refine (hfit n).mono subset_rfl le_rfl ?_
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ ι * η * ι ^ 2 by positivity)
      linarith
    · simp only [V, if_neg h3]
      have h4 : 0 ≤ 2 * (ι * η) * ι ^ 2 * S.lam ^ 2 * S.R n ^ 2 := by positivity
      exact ⟨∅, ∅, by simpa using h4, by simpa using h4, fun y hy => hy.2.elim, fun y hy => hy.2.elim⟩

end Ex

/-- **The block has a limit** (6.3), with the class of the lattices of the strips, from the geometry of the rim. -/
theorem blockExists_of (h1 : HullLocal) (h2 : Column) : BlockExists := by
  obtain ⟨σa, hσa, harea⟩ := Ex.strip_far h1 h2
  refine ⟨σa, hσa, 400 * π, by positivity, ?_⟩
  intro S ι η c θ p hι hι1 hη hη1 hσ hfit hcost
  have hl := S.lam_pos
  obtain ⟨φ, hφ, μ, hμ, hpre⟩ := Ex.exists_pre S hι hcost
  have hne : (S.G ι).Nonempty := by
    have h3 : volume (S.strip ι) ≠ 0 := by
      refine ne_of_gt (lt_of_lt_of_le ?_ (Ex.strip_area S hι))
      exact ENNReal.ofReal_pos.2 (by positivity)
    exact (nonempty_of_measure_ne_zero h3).mono (Ex.strip_sub S hι)
  obtain ⟨ψ, hψ, ⟨K₀⟩⟩ := Box.classesExist (G := S.G ι) hne (hpre.lim h1 h2 hι)
  have hcount := K₀.countable
  obtain ⟨χ, hχ, -, hdich⟩ := Limit.exists_extraction ((S.R ∘ φ) ∘ ψ)
    (Sum.elim K₀.dir (Sum.elim (fun _ : Unit => (S.β ∘ φ) ∘ ψ) fun _ : Unit => (θ ∘ φ) ∘ ψ))
  have hω : StrictMono (φ ∘ ψ ∘ χ) := hφ.comp (hψ.comp hχ)
  let S' : Runs := S.comp hω
  have hp : Ex.Pre S' ι μ := (hpre.comp hψ).comp hχ
  let K : Box.Classes (S'.G ι) S'.R S'.A S'.o (μ.restrict (S'.G ι)) := Box.Cl.classesComp K₀ hχ
  have hsmall : 200 * π * (2 * (ι * η) * ι ^ 2 * S.lam ^ 2) < ι * S.lam ^ 2 / 4 := by
    have h3 : 0 < ι * S.lam ^ 2 := by positivity
    have h4 : η * ι ^ 2 ≤ 1 * (1 / 100) ^ 2 := mul_le_mul hη1 (pow_le_pow_left₀ hι.le hι1 2) (by positivity) zero_le_one
    have h5 : 400 * π * (η * ι ^ 2) ≤ 400 * 3.15 * (1 * (1 / 100) ^ 2) :=
      mul_le_mul (by linarith [Real.pi_lt_d2]) h4 (by positivity) (by norm_num)
    calc 200 * π * (2 * (ι * η) * ι ^ 2 * S.lam ^ 2) = 400 * π * (η * ι ^ 2) * (ι * S.lam ^ 2) := by ring
      _ ≤ 400 * 3.15 * (1 * (1 / 100) ^ 2) * (ι * S.lam ^ 2) := mul_le_mul_of_nonneg_right h5 h3.le
      _ < ι * S.lam ^ 2 / 4 := by linarith
  have hv : 0 < 200 * π * (2 * (ι * η) * ι ^ 2 * S.lam ^ 2) := by positivity
  obtain ⟨P, hP, haP⟩ := Ex.exists_class K (Ex.R_top S') (t := θ ∘ φ ∘ ψ ∘ χ) (fun i => hdich (Sum.inl i) (Sum.inr (Sum.inr ()))) (Ex.strip_sub S' hι) hv.le
    (((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hsmall).trans_le (Ex.strip_area S' hι))
    (harea S' ι η (θ ∘ φ ∘ ψ ∘ χ) (p ∘ φ ∘ ψ ∘ χ) _ K hι hη hσ fun n => hfit _)
  refine ⟨φ ∘ ψ ∘ χ, hω, {
    μ := μ
    fin := hμ
    weak := hp.weak h2 hι
    mass := hp.mass
    lim := hp.lim h1 h2 hι
    K := K
    p := P
    near := hP
    along := fun j => hdich (Sum.inl j) (Sum.inr (Sum.inl ())) }, haP.trans ?_⟩
  have h3 : ι ^ 2 ≤ 1 := pow_le_one₀ hι.le (by linarith)
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 400 * π * η * ι * S.lam ^ 2 by positivity)
  calc 200 * π * (2 * (ι * η) * ι ^ 2 * S.lam ^ 2) = 400 * π * η * ι * S.lam ^ 2 * ι ^ 2 := by ring
    _ ≤ 400 * π * η * ι * S.lam ^ 2 * 1 := h4
    _ = _ := mul_one _

end

end E99Hoop.Block
