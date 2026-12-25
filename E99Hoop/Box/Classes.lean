module

public import E99Hoop.Box.Local
public import E99Hoop.Dens.RealLabels
public import E99Hoop.Lattice.Main

@[expose] public section

/-!
# The classes of Proposition 2.1 on an open set (Lean push HBOX, helper A)

`classesExist : ClassesExist`: along a subsequence the limit setting `Lim G R Y o tri μ` has classes. The proof is push HLIM's for the hoops (`Limit/Exists.lean`,
`LimData.exists_limit`), with any nonempty open `G` in place of the unit disk; P0 comes straight from push HDENS's `Dens.iso_of_labels`.

* `Cl.exists_fitsAt`: a disk in `G` of mass less than `ϑ s` carries lattices for large `n` (Theorem D2).
* `Cl.classesComp`: the classes along a further subsequence.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Box

noncomputable section

namespace Cl

variable {G : Set ℝ²} {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {μ : Measure ℝ²}

/-- **Lattices on clean disks**, from Theorem D2. -/
theorem exists_fitsAt [IsFiniteMeasure μ] (h : Lim G R Y o tri μ) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ ϑ > 0, ∀ (y : ℝ²) (s : ℝ), 0 < s → Metric.closedBall y s ⊆ G → μ.real (Metric.closedBall y s) < ϑ * s → ∃ d : ℕ → ℝ, FitsAt R Y o σ ε d y s := by
  obtain ⟨ϑ, hϑ, H₀, hD⟩ := oneLatticeDisk_large σ hσ ε hε
  refine ⟨ϑ, hϑ, fun y s hs hG hm => ?_⟩
  have key : ∀ᶠ n in atTop, ∃ (θ : ℝ) (oL : ℝ²), Fits (unitLattice θ oL) (Y n : Set ℝ²) (disk (R n) (o n) y s) σ (ε * (R n * s) ^ 2) := by
    filter_upwards [h.clean y s hs.le hG, h.exMeet_lt hs.le (sub_pos.2 hm) hG, h.top.eventually_ge_atTop (H₀ / s)] with n h1 h2 h3
    refine hD (Y n) (tri n) _ _ ((div_le_iff₀ hs).1 h3) (h.sep n) (h.del n) h1 (h2.le.trans (le_of_eq ?_))
    ring
  classical
  refine ⟨fun n => if hn : ∃ (θ : ℝ) (oL : ℝ²), Fits (unitLattice θ oL) (Y n : Set ℝ²) (disk (R n) (o n) y s) σ (ε * (R n * s) ^ 2)
    then hn.choose else 0, key.mono fun n hn => ?_⟩
  simp only [dif_pos hn]
  exact hn.choose_spec

theorem near_comp {R d d' : ℕ → ℝ} (h : Limit.Near R d d') {φ : ℕ → ℕ} (hφ : StrictMono φ) : Limit.Near (R ∘ φ) (d ∘ φ) (d' ∘ φ) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hφ.tendsto_atTop.eventually hC⟩

/-- The classes along a further subsequence. -/
def classesComp (K : Classes G R Y o μ) {φ : ℕ → ℕ} (hφ : StrictMono φ) : Classes G (R ∘ φ) (Y ∘ φ) (o ∘ φ) μ where
  ι := K.ι
  countable := K.countable
  E := K.E
  part := K.part
  dir := fun i => K.dir i ∘ φ
  far := fun i j hij => (K.far i j hij).comp hφ.tendsto_atTop
  fits := K.fits.mono fun x hx i hi σ hσ ε hε => by
    obtain ⟨s₀, hs₀, h⟩ := hx i hi σ hσ ε hε
    refine ⟨s₀, hs₀, fun s hs hss => ?_⟩
    obtain ⟨d, h1, h2⟩ := h s hs hss
    exact ⟨d ∘ φ, h1.comp hφ, near_comp h2 hφ⟩
  iso := K.iso

end Cl

/-- **Proposition 2.1** on an open set: along a subsequence the limit setting has classes, with their directions, lattices on small disks and P0. -/
theorem classesExist : ClassesExist := by
  intro G R Y o tri μ _ _ h
  classical
  obtain ⟨σa, hσa, hnear⟩ := exists_near latticeUnique
  obtain ⟨ϑ₀, hϑ₀, hfit⟩ := Cl.exists_fitsAt h hσa (show (0 : ℝ) < 1 / 1000 by norm_num)
  -- a countable dense family of disks and directions on them
  obtain ⟨Q, hQc, hQ⟩ := TopologicalSpace.exists_countable_dense (ℝ² × ℝ)
  have : Countable Q := hQc.to_subtype
  let d : Q → ℕ → ℝ := fun q => if hq : ∃ d, FitsAt R Y o σa (1 / 1000) d q.1.1 q.1.2 then hq.choose else 0
  have hd : ∀ q : Q, Dens.Clean G μ (ϑ₀ / 2) q.1.1 q.1.2 → FitsAt R Y o σa (1 / 1000) (d q) q.1.1 q.1.2 := by
    intro q hq
    have h1 : ∃ d, FitsAt R Y o σa (1 / 1000) d q.1.1 q.1.2 :=
      hfit _ _ hq.1 hq.2.1 (hq.2.2.trans_lt (by have := mul_pos hϑ₀ hq.1; linarith))
    simp only [d, dif_pos h1]
    exact h1.choose_spec
  obtain ⟨φ, hφ, -, hdich⟩ := Limit.exists_extraction R d
  have h' := h.comp hφ
  have hR0 : ∀ᶠ n in atTop, 0 ≤ (R ∘ φ) n := h'.top.eventually_ge_atTop 0
  -- the labels
  let S : Setoid Q := {
    r := fun q q' => Limit.Near (R ∘ φ) (d q ∘ φ) (d q' ∘ φ)
    iseqv := ⟨fun q => Limit.Near.refl _ _, fun h => h.symm, fun h1 h2 => h1.trans hR0 h2⟩ }
  obtain ⟨q₀, hq₀⟩ := hQ.nonempty
  let labQ : ℝ² → ℝ → Quotient S := fun y s => if hq : (y, s) ∈ Q then Quotient.mk S ⟨(y, s), hq⟩ else Quotient.mk S ⟨q₀, hq₀⟩
  have hlabQ : ∀ q : Q, labQ q.1.1 q.1.2 = Quotient.mk S q := fun q => by
    have h1 : (q.1.1, q.1.2) ∈ Q := q.2
    simp only [labQ, dif_pos h1]
  obtain ⟨lab, hcomp, hlab⟩ := Dens.exists_real_labels (G := G) (m := μ) hϑ₀ Q hQ labQ (by
    rintro p hp p' hp' hc hc' h1 h2 ⟨w, hw⟩
    rw [hlabQ ⟨p, hp⟩, hlabQ ⟨p', hp'⟩]
    refine Quotient.sound (s := S) ?_
    have h0 := hc.1
    have h0' := hc'.1
    have h3 : p.2 ^ 2 ≤ (201 / 100 * p'.2) ^ 2 := pow_le_pow_left₀ h0.le h1 2
    exact hnear h'.top h'.sep ((hd ⟨p, hp⟩ hc).comp hφ) ((hd ⟨p', hp'⟩ hc').comp hφ) (by positivity)
      (hw.trans Set.inter_subset_left) (hw.trans Set.inter_subset_right) (by nlinarith) (by nlinarith))
  have hϑ : 0 < 49 / 100 * ϑ₀ := by positivity
  refine ⟨φ, hφ, ⟨{
    ι := Quotient S
    countable := inferInstance
    E := Dens.classOf G μ (49 / 100 * ϑ₀) lab
    part := Dens.classOf_isPartition h.isOpen hϑ hcomp
    dir := fun i => d i.out ∘ φ
    far := fun i j hij => (hdich i.out j.out).resolve_left fun hn => hij ?_
    fits := ?_
    iso := ⟨_, by positivity, Dens.iso_of_labels hϑ hcomp⟩ }⟩⟩
  · rw [← Quotient.out_eq i, ← Quotient.out_eq j]
    exact Quotient.sound (s := S) hn
  · filter_upwards [Dens.ae_mass_div_tendsto_zero μ] with x hx i hxi σ hσ ε hε
    obtain ⟨δ, hδ, hxi⟩ := hxi
    obtain ⟨ϑ', hϑ', hfit'⟩ := Cl.exists_fitsAt h' (lt_min hσ hσa) (lt_min hε (show (0 : ℝ) < 1 / 1000 by norm_num))
    obtain ⟨ρ, hρ, hsmall⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (hx.eventually_lt_const hϑ')
    have hρ : 0 < ρ := hρ
    have hm := lt_min hδ hρ
    refine ⟨min δ ρ / 2, by linarith, fun s hs hs0 => ?_⟩
    have hsδ : s < δ := by linarith [min_le_left δ ρ]
    have hsρ : s < ρ := by linarith [min_le_right δ ρ]
    have hmass : μ.real (Metric.closedBall x s) < ϑ' * s := by
      have h1 : μ.real (Metric.closedBall x s) / s < ϑ' := hsmall ⟨hs, hsρ⟩
      rwa [div_lt_iff₀ hs] at h1
    obtain ⟨hcl, hli⟩ := hxi s hs hsδ
    obtain ⟨d', hd'⟩ := hfit' x s hs hcl.2.1 hmass
    obtain ⟨p, hpQ, hp1, hp2, hp3, hp4, hp5⟩ := hlab x s (hcl.weaken hϑ)
    have hp0 := hp4.1
    refine ⟨d', hd'.weaken (min_le_left _ _) (min_le_left _ _), ?_⟩
    have hn1 : Limit.Near (R ∘ φ) d' (d ⟨p, hpQ⟩ ∘ φ) :=
      hnear h'.top h'.sep (w := p.1) (t := p.2) (hd'.weaken (min_le_right _ _) (min_le_right _ _)) ((hd ⟨p, hpQ⟩ hp4).comp hφ) hp0 hp1 subset_rfl
        (by
          have := pow_le_pow_left₀ (show (0 : ℝ) ≤ 999 / 1000 * s by positivity) hp2 2
          nlinarith) (by
          change 1 / 1000 * p.2 ^ 2 ≤ _
          nlinarith)
    refine hn1.trans hR0 (Quotient.exact (s := S) ?_)
    rw [Quotient.out_eq, ← hlabQ ⟨p, hpQ⟩, ← hp5, hli]

end

end E99Hoop.Box
