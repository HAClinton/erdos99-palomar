module

public import E99Hoop.SecOne.SatDefs
public import E99Hoop.SecOne.RhombiArea

@[expose] public section

/-!
# E99Hoop, Section 1: the strips against a turned cut (Lean push HSECA)

`D = diam A`, `δ > 0`, the tents and cuts as in `SatDefs.lean`. The oriented strips are `strips A`, the track of a strip `p` is
`Erdos99.trackOf (core A) s(p.1, p.2)`.

* `card_filter_strips`: for a set 𝒯 of tracks, exactly `2 * card 𝒯` oriented strips have their track in 𝒯.
* `two_mul_card_tracks_le`, `card_tracks_le`: twice the number of tracks is at most the number of oriented strips, so there are at most `3q` tracks.
* `norm_mids_sub_le`: the midpoints of the first and the last edge of a strip with m rhombi are at distance at most m.
* `abs_stripCut_sub_rimNet_le`: if every strip outside a set S has the same sign against the cut and against the tangent, the strips' side of
  Lemma 1.15 for the cut differs from `rimNet` by at most the sum over S of the changes of the tent along the strips.
* `strips_cut`: outside a set Bad of places, with `card Bad * (c₂ D) ≤ 20000 * (number of tracks)`, replacing the tangent by the cut turned to
  the left or to the right changes the strips' side by at most `E j`, and the `E j` add up to at most
  `12 q M L c₁ + 4 * (number of tracks with length in [c₁ D, c₂ D)) + 163840 / (δ c₂)` (M places, L the Lipschitz constant of the tents).
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsLexMinimalOptimum core edgesT)

namespace E99Hoop.SecOne

noncomputable section

/-- The change of the tent `j` along the strip `p`. -/
def tentStep (A : Finset ℝ²) (o : ℝ²) (R δ : ℝ) (j : ℕ) (p : ℝ² × ℝ²) : ℝ :=
  |tent δ j (place o R p) - tent δ j (place o R (hopEnd (core A) p))|

theorem tentStep_nonneg (A : Finset ℝ²) (o : ℝ²) (R δ : ℝ) (j : ℕ) (p : ℝ² × ℝ²) : 0 ≤ tentStep A o R δ j p := abs_nonneg _

theorem edir_hopEnd (X : Finset ℝ²) (p : ℝ² × ℝ²) : edir (hopEnd X p) = edir p := hopEnd_sub p

theorem abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num

/-- If the strips outside S have the same sign against ξ and against the tangent, only the strips of S count. -/
theorem abs_stripCut_sub_rimNet_le {A : Finset ℝ²} {o : ℝ²} {R δ : ℝ} {j : ℕ} {ξ : ℝ²} {S : Finset (ℝ² × ℝ²)}
    (hS : S ⊆ strips A)
    (hs : ∀ p ∈ strips A, p ∉ S → Real.sign (cross ξ (edir p)) = Real.sign (cross (rimTan δ j) (edir p))) :
    |stripCut A o R δ j ξ - rimNet A o R δ j| ≤ ∑ p ∈ S, tentStep A o R δ j p := by
  have e : stripCut A o R δ j ξ - rimNet A o R δ j = 1 / 2 * ∑ p ∈ strips A,
      (tent δ j (place o R p) - tent δ j (place o R (hopEnd (core A) p))) *
        (Real.sign (cross ξ (edir p)) - Real.sign (cross (rimTan δ j) (edir p))) := by
    unfold stripCut rimNet cutFun
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [edir_hopEnd]
    ring
  have e2 : ∑ p ∈ strips A, (tent δ j (place o R p) - tent δ j (place o R (hopEnd (core A) p))) *
        (Real.sign (cross ξ (edir p)) - Real.sign (cross (rimTan δ j) (edir p))) =
      ∑ p ∈ S, (tent δ j (place o R p) - tent δ j (place o R (hopEnd (core A) p))) *
        (Real.sign (cross ξ (edir p)) - Real.sign (cross (rimTan δ j) (edir p))) := by
    refine (Finset.sum_subset hS fun p hp hpS => ?_).symm
    rw [hs p hp hpS, sub_self, mul_zero]
  rw [e, e2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 : |∑ p ∈ S, (tent δ j (place o R p) - tent δ j (place o R (hopEnd (core A) p))) *
        (Real.sign (cross ξ (edir p)) - Real.sign (cross (rimTan δ j) (edir p)))| ≤
      ∑ p ∈ S, 2 * tentStep A o R δ j p := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [abs_mul, mul_comm (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (abs_sub _ _).trans ?_
    linarith [abs_sign_le_one (cross ξ (edir p)), abs_sign_le_one (cross (rimTan δ j) (edir p))]
  rw [← Finset.mul_sum] at h1
  linarith

section Lex

variable {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A)
include h

/-- Exactly two oriented strips for each track of a set of tracks. -/
theorem card_filter_strips {𝒯 : Finset (Finset (Sym2 ℝ²))} (h𝒯 : 𝒯 ⊆ Erdos99.tracks (core A)) :
    ((strips A).filter (fun p => Erdos99.trackOf (core A) s(p.1, p.2) ∈ 𝒯)).card = 2 * 𝒯.card := by
  have hS := lex_sepCore h
  have ht := lex_triCore h
  have hmaps : ∀ p ∈ (strips A).filter (fun p => Erdos99.trackOf (core A) s(p.1, p.2) ∈ 𝒯),
      Erdos99.trackOf (core A) s(p.1, p.2) ∈ 𝒯 := fun p hp => (Finset.mem_filter.1 hp).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have h2 : ∀ T ∈ 𝒯, (((strips A).filter (fun p => Erdos99.trackOf (core A) s(p.1, p.2) ∈ 𝒯)).filter
      (fun p => Erdos99.trackOf (core A) s(p.1, p.2) = T)).card = 2 := by
    intro T hT
    refine Eq.trans (congrArg Finset.card ?_) (card_strips_of_mem_tracks hS ht (h𝒯 hT))
    ext p
    simp only [Finset.mem_filter, mem_strips]
    constructor
    · rintro ⟨⟨h3, -⟩, h4⟩
      exact ⟨h3.mem, h3, (h3.stripEdges_eq hS ht).trans h4⟩
    · rintro ⟨-, h3, h4⟩
      have h5 := (h3.stripEdges_eq hS ht).symm.trans h4
      exact ⟨⟨h3, h5 ▸ hT⟩, h5⟩
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

theorem two_mul_card_tracks_le : 2 * (Erdos99.tracks (core A)).card ≤ (strips A).card := by
  rw [← card_filter_strips h (Finset.Subset.refl _)]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem card_tracks_le (hn : 3 ≤ n) : (Erdos99.tracks (core A)).card ≤ 3 * (edgesT A).card := by
  have h1 := two_mul_card_tracks_le h
  have h2 := card_strips_le h hn
  omega

/-- The midpoints of the ends of a strip are at distance at most its number of rhombi. -/
theorem norm_mids_sub_le (p : ℝ² × ℝ²) : ∀ k ≤ hopLen (core A) p, ‖mids (core A) p k - mids (core A) p 0‖ ≤ k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := (mids_step (lex_sepCore h) (lex_triCore h) (show k < hopLen (core A) p by omega)).1
    have h2 := norm_add_le (mids (core A) p (k + 1) - mids (core A) p k) (mids (core A) p k - mids (core A) p 0)
    rw [sub_add_sub_cancel, h1] at h2
    have h3 := ih (by omega)
    push_cast
    linarith

theorem norm_place_sub_le {o : ℝ²} {R : ℝ} (hR : 0 < R) {p : ℝ² × ℝ²} (hp : IsStrip (core A) p) :
    ‖place o R p - place o R (hopEnd (core A) p)‖ ≤ hopLen (core A) p / R := by
  have h1 := norm_mids_sub_le h p _ le_rfl
  unfold mids at h1
  rw [hp.dart_hopLen, dart_zero, norm_sub_rev] at h1
  have e : place o R p - place o R (hopEnd (core A) p) = R⁻¹ • (midpt p - midpt (hopEnd (core A) p)) := by
    unfold place
    module
  rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hR.le)

omit h in
theorem hopEnd_mem_core {p : ℝ² × ℝ²} (hp : IsStrip (core A) p) :
    (hopEnd (core A) p).1 ∈ core A ∧ (hopEnd (core A) p).2 ∈ core A := by
  have h1 := dart_mem hp.mem (hopLen (core A) p)
  rw [hp.dart_hopLen] at h1
  exact Finset.mem_product.1 h1

variable {o : ℝ²} {R δ : ℝ} (hT : TentFacts δ)
  (hplace : ∀ p : ℝ² × ℝ², p.1 ∈ core A → p.2 ∈ core A → ‖place o R p‖ ≤ 1 + δ / 4)
include hT hplace

omit h in
/-- Along one strip the tents change by at most 2 in all. -/
theorem sum_tentStep_le_two {p : ℝ² × ℝ²} (hp : IsStrip (core A) p) :
    ∑ j ∈ Finset.range (rimM δ), tentStep A o R δ j p ≤ 2 := by
  have key : ∀ q : ℝ² × ℝ², q.1 ∈ core A → q.2 ∈ core A → ∑ j ∈ Finset.range (rimM δ), tent δ j (place o R q) ≤ 1 := by
    intro q h1 h2
    have h3 := hT.sum_eq _ (hplace q h1 h2)
    linarith [hT.coreTent_nonneg (place o R q)]
  have h1 := Finset.mem_product.1 hp.mem
  have h2 := hopEnd_mem_core hp
  have h3 : ∑ j ∈ Finset.range (rimM δ), tentStep A o R δ j p ≤
      ∑ j ∈ Finset.range (rimM δ), (tent δ j (place o R p) + tent δ j (place o R (hopEnd (core A) p))) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have h4 := hT.tent_nonneg j (place o R p)
    have h5 := hT.tent_nonneg j (place o R (hopEnd (core A) p))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [Finset.sum_add_distrib] at h3
  linarith [key p h1.1 h1.2, key _ h2.1 h2.2]

theorem tentStep_le (hR : 0 < R) (hδ : 0 < δ) (j : ℕ) {p : ℝ² × ℝ²} (hp : IsStrip (core A) p) :
    tentStep A o R δ j p ≤ tentLip δ * (hopLen (core A) p / R) := by
  have h1 := Finset.mem_product.1 hp.mem
  have h2 := hopEnd_mem_core hp
  have h3 : 0 ≤ tentLip δ := by unfold tentLip; positivity
  exact (hT.lip j _ _ (hplace p h1.1 h1.2) (hplace _ h2.1 h2.2)).trans
    (mul_le_mul_of_nonneg_left (norm_place_sub_le h hR hp) h3)

end Lex

/-- **The strips against the turned cuts.** -/
theorem strips_cut {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) (hn : 3 ≤ n) {D : ℝ}
    (hDA : D = Metric.diam (A : Set ℝ²)) (hD : 0 < D) {δ : ℝ} (hδ : 0 < δ) (hT : TentFacts δ) {o : ℝ²}
    (hplace : ∀ p : ℝ² × ℝ², p.1 ∈ core A → p.2 ∈ core A → ‖place o (D / 2) p‖ ≤ 1 + δ / 4)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) :
    ∃ Bad ⊆ Finset.range (rimM δ), (Bad.card : ℝ) * (c₂ * D) ≤ 20000 * (Erdos99.tracks (core A)).card ∧
      ∃ E : ℕ → ℝ, (∀ j, 0 ≤ E j) ∧
        ∑ j ∈ Finset.range (rimM δ), E j ≤ 12 * (edgesT A).card * (rimM δ * tentLip δ * c₁) +
          4 * ((Erdos99.tracks (core A)).filter (fun T => c₁ * D ≤ Erdos99.trackLength (core A) T ∧
            (Erdos99.trackLength (core A) T : ℝ) < c₂ * D)).card + 163840 / (δ * c₂) ∧
        ∀ j ∈ Finset.range (rimM δ), j ∉ Bad →
          |stripCut A o (D / 2) δ j (cutPos δ j) - rimNet A o (D / 2) δ j| ≤ E j ∧
          |stripCut A o (D / 2) δ j (cutNeg δ j) - rimNet A o (D / 2) δ j| ≤ E j := by
  have hS := lex_sepCore h
  have ht := lex_triCore h
  have hc₂ : 0 < c₂ := hc₁.trans_le hc
  have hR : 0 < D / 2 := by positivity
  have hL : 0 ≤ tentLip δ := by unfold tentLip; positivity
  obtain ⟨Disc, hDisc, Cs, hCs, hD1, hD2, hD3⟩ :=
    track_clustering_core h (E99Hoop.SecOne.card_core_le h hn) hδ (mul_pos hc₂ hD)
  rw [← hDA] at hD1
  set tr : ℝ² × ℝ² → Finset (Sym2 ℝ²) := fun p => Erdos99.trackOf (core A) s(p.1, p.2) with htr
  set 𝒯 := (Erdos99.tracks (core A)).filter (fun T => c₁ * D ≤ Erdos99.trackLength (core A) T ∧
            (Erdos99.trackLength (core A) T : ℝ) < c₂ * D) with h𝒯
  set P : ℂ → Finset ℕ := fun c => (Finset.range (rimM δ)).filter
    (fun j => ∃ u : ℝ², ‖u‖ = 1 ∧ ‖Erdos99.dir6 u - c‖ ≤ 2 * δ ∧ |cross (rimTan δ j) u| ≤ 8 * δ) with hP
  set few := (strips A).filter (fun p => (hopLen (core A) p : ℝ) < c₂ * D ∨ tr p ∈ Disc) with hfew
  have hlen : ∀ p ∈ strips A, Erdos99.trackLength (core A) (tr p) = hopLen (core A) p :=
    fun p hp => (mem_strips.1 hp).trackLength_trackOf hS ht
  refine ⟨Cs.biUnion P, ?_, ?_, fun j => ∑ p ∈ few, tentStep A o (D / 2) δ j p,
    fun j => Finset.sum_nonneg fun p _ => tentStep_nonneg _ _ _ _ _ _, ?_, ?_⟩
  · exact Finset.biUnion_subset.2 fun c _ => Finset.filter_subset _ _
  · -- few bad places
    have h1 : ((Cs.biUnion P).card : ℝ) ≤ Cs.card * 10000 := by
      have h2 : ((Cs.biUnion P).card : ℝ) ≤ ∑ c ∈ Cs, ((P c).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      refine h2.trans ((Finset.sum_le_sum fun c hc => hT.crit c (hCs c hc)).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
    have h3 := mul_le_mul_of_nonneg_right h1 (mul_pos hc₂ hD).le
    linarith
  · -- the sum of the errors
    rw [Finset.sum_comm]
    set K : ℝ := rimM δ * (tentLip δ * (2 * c₁)) with hK
    have hK0 : 0 ≤ K := by positivity
    have h1 : ∀ p ∈ few, ∑ j ∈ Finset.range (rimM δ), tentStep A o (D / 2) δ j p ≤
        K + if tr p ∈ 𝒯 ∪ Disc then 2 else 0 := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      have hps := mem_strips.1 hp1
      by_cases hs : (hopLen (core A) p : ℝ) < c₁ * D
      · have h2 : ∀ j ∈ Finset.range (rimM δ), tentStep A o (D / 2) δ j p ≤ tentLip δ * (2 * c₁) := by
          intro j _
          refine (tentStep_le h hT hplace hR hδ j hps).trans (mul_le_mul_of_nonneg_left ?_ hL)
          rw [div_le_iff₀ hR]
          linarith
        have h3 := Finset.sum_le_sum h2
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
        have h4 : (0 : ℝ) ≤ if tr p ∈ 𝒯 ∪ Disc then 2 else 0 := by split_ifs <;> norm_num
        linarith
      · have h2 : tr p ∈ 𝒯 ∪ Disc := by
          rcases hp2 with h3 | h3
          · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hps.trackOf_mem, ?_, ?_⟩)
            · rw [hlen p hp1]; exact not_lt.1 hs
            · rw [hlen p hp1]; exact h3
          · exact Finset.mem_union_right _ h3
        rw [if_pos h2]
        linarith [sum_tentStep_le_two hT hplace hps]
    have h2 : ∑ p ∈ few, ∑ j ∈ Finset.range (rimM δ), tentStep A o (D / 2) δ j p ≤
        ∑ p ∈ strips A, (K + if tr p ∈ 𝒯 ∪ Disc then 2 else 0) := by
      refine (Finset.sum_le_sum h1).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_)
      intro p _ _
      split_ifs <;> linarith
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_filter_strips h (Finset.union_subset (Finset.filter_subset _ _) hDisc)] at h2
    have h3 : ((strips A).card : ℝ) ≤ 6 * (edgesT A).card := by exact_mod_cast card_strips_le h hn
    have h4 := mul_le_mul_of_nonneg_right h3 hK0
    have h5 : ((𝒯 ∪ Disc).card : ℝ) ≤ 𝒯.card + Disc.card := by exact_mod_cast Finset.card_union_le _ _
    have h6 : (Disc.card : ℝ) ≤ 40960 / (δ * c₂) := by
      rw [le_div_iff₀ (mul_pos hδ hc₂)]
      refine le_of_mul_le_mul_right ?_ hD
      linarith
    have h7 : (163840 : ℝ) / (δ * c₂) = 4 * (40960 / (δ * c₂)) := by ring
    have h8 : 6 * ((edgesT A).card : ℝ) * K = 12 * (edgesT A).card * (rimM δ * tentLip δ * c₁) := by
      rw [hK]; ring
    push_cast at h2
    rw [h7, ← h8]
    linarith
  · -- the strips that aren't few have the same sign
    intro j hj hjB
    have key : ∀ p ∈ strips A, p ∉ few → ‖edir p‖ = 1 ∧ 8 * δ < |cross (rimTan δ j) (edir p)| := by
      intro p hp hpf
      have hps := mem_strips.1 hp
      have hu : ‖edir p‖ = 1 := hps.norm_dir hS ht
      refine ⟨hu, ?_⟩
      have h1 : ¬ ((hopLen (core A) p : ℝ) < c₂ * D ∨ tr p ∈ Disc) := fun h2 => hpf (Finset.mem_filter.2 ⟨hp, h2⟩)
      rw [not_or, not_lt] at h1
      obtain ⟨c, hcC, hcd⟩ := hD3 (tr p) hps.trackOf_mem h1.2 (by rw [hlen p hp]; exact h1.1)
      have hself : s(p.1, p.2) ∈ tr p := by
        obtain ⟨q, hq⟩ := hps.2
        exact Erdos99.mem_trackOf_self hq.rhombusEdge
      have e : Erdos99.tdir (tr p) = Erdos99.dir6 (edir p) := by
        rw [Erdos99.tdir_eq hps.trackOf_mem hself, Erdos99.dir6_dv_mk, ← Erdos99.dir6_neg, neg_sub]
        rfl
      rw [e] at hcd
      by_contra hle
      exact hjB (Finset.mem_biUnion.2 ⟨c, hcC, Finset.mem_filter.2 ⟨hj, edir p, hu, hcd, not_lt.1 hle⟩⟩)
    constructor
    · exact abs_stripCut_sub_rimNet_le (Finset.filter_subset _ _) fun p hp hpf =>
        hT.sign_pos_far j _ (key p hp hpf).1 (key p hp hpf).2
    · exact abs_stripCut_sub_rimNet_le (Finset.filter_subset _ _) fun p hp hpf =>
        hT.sign_neg_far j _ (key p hp hpf).1 (key p hp hpf).2

end

end E99Hoop.SecOne
