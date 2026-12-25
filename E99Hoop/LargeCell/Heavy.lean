module

public import E99Hoop.LargeCell.Base
public import E99Hoop.LargeCell.CrossLoc
public import E99Hoop.LargeCell.PhaseDir
public import E99Hoop.LargeCell.PhaseDefs

@[expose] public section

/-!
# E99Hoop, Section 1: two phases can't be heavy at one place (Lean push HLARGE, piece PHASE)

* `ph_clusters`: strips with at least `cR` rhombi have, but for `o(R)` of them, phases near a finite set (Factory's track clustering).
* `ph_negl_on`: `o(R)` strips have `o(R²)` rhombi.
* `ph_pair`: two rhombi near `x`, neither flat nor on a strip with an end inside, whose strips have phases farther than κ from each other,
  have strips that cross in a flat rhombus. `ph_exclude`: so two phases aren't both heavy near `x`: each pair (Q₁, Q₂) would give a flat
  rhombus, each flat rhombus at most `16² (3R)²` times, and there are only `O(R)` flat ones.
-/

open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsLexMinimalOptimum core edgesT)
open E99Hoop.SecOne

namespace E99Hoop.LargeC

noncomputable section

variable (S : LexSeq)

open LexSeq

/- ### Long strips have finitely many phases -/

theorem ph_card_tracks_le (k : ℕ) : ((Erdos99.tracks (core (S.A k))).card : ℝ) ≤ 42 * S.R k := by
  refine le_trans (Nat.cast_le.2 ?_) (S.card_st_le k)
  refine (Finset.card_le_card (fun T hT => ?_)).trans (Finset.card_image_le (s := S.st k) (f := stripEdges (core (S.A k))))
  obtain ⟨p, hp, -, h2⟩ := exists_strip_of_mem_tracks (S.sep k) (S.tri k) hT
  exact Finset.mem_image.2 ⟨p, S.mem_st.2 hp, ((h2 p).2 (Or.inl rfl)).2⟩

theorem ph_tdir {X : Finset ℝ²} (hX : Erdos99.IsSeparated X) (htri : ¬ Erdos99.HasUnitTriangle X) {s : ℝ² × ℝ²} (hs : IsStrip X s) :
    Erdos99.tdir (stripEdges X s) = phDir s := by
  rw [Erdos99.tdir_eq (hs.stripEdges_mem hX htri) (ph_mem_stripEdges_dart (s := s) (i := 0) (Nat.zero_le _)), Erdos99.dir6_dv_mk]
  unfold phDir
  rw [← Erdos99.dir6_neg]
  congr 1
  exact neg_sub _ _

theorem ph_clusters {c : ℝ} (hc : 0 < c) : ∃ P : Finset ℂ, (∀ p ∈ P, ‖p‖ = 1) ∧ ∀ η > 0, S.Negl (fun k =>
    (((S.st k).filter (fun s => c * S.R k ≤ S.len k s ∧ ∀ p ∈ P, η < ‖phDir s - p‖)).card : ℝ)) := by
  have H : ∀ k, ∃ Disc ⊆ Erdos99.tracks (core (S.A k)), ∃ Cs : Finset ℂ, (∀ c ∈ Cs, ‖c‖ = 1) ∧
      (Disc.card : ℝ) * ((√(S.R k))⁻¹ * (c * S.R k)) ≤ 40960 * Metric.diam (S.A k : Set ℝ²) ∧
      (Cs.card : ℝ) * (c * S.R k) ≤ 2 * (Erdos99.tracks (core (S.A k))).card ∧
      ∀ T ∈ Erdos99.tracks (core (S.A k)), T ∉ Disc → c * S.R k ≤ Erdos99.trackLength (core (S.A k)) T →
        ∃ c ∈ Cs, ‖Erdos99.tdir T - c‖ ≤ 2 * (√(S.R k))⁻¹ := by
    intro k
    have hR := S.R_pos k
    exact track_clustering_core (S.lex k) (card_core_le (S.lex k) (S.three k)) (by positivity) (by positivity)
  choose Disc hD Cs hC1 hC2 hC3 hC4 using H
  set M := ⌈84 / c⌉₊ with hM
  have hCM : ∀ k, (Cs k).card ≤ M := by
    intro k
    have hR := S.R_pos k
    have h1 := (hC3 k).trans (mul_le_mul_of_nonneg_left (ph_card_tracks_le S k) (by norm_num))
    have h2 : ((Cs k).card : ℝ) ≤ 84 / c := by
      rw [le_div_iff₀ hc]
      refine le_of_mul_le_mul_right ?_ hR
      linarith
    exact_mod_cast h2.trans (Nat.le_ceil _)
  let f : ℕ → ℕ → ℂ := fun i k => (Cs k).toList.getD i 1
  have hf1 : ∀ i k, f i k ∈ Metric.sphere (0 : ℂ) 1 := by
    intro i k
    rw [mem_sphere_zero_iff_norm]
    show ‖(Cs k).toList.getD i 1‖ = 1
    rw [List.getD_eq_getElem?_getD]
    cases h : (Cs k).toList[i]? with
    | none => simp
    | some z =>
      rw [Option.getD_some]
      exact hC1 k z (Finset.mem_toList.1 (List.mem_of_getElem? h))
  have hf2 : ∀ k, ∀ z ∈ Cs k, ∃ i < M, f i k = z := by
    intro k z hz
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem (Finset.mem_toList.2 hz)
    refine ⟨i, ?_, ?_⟩
    · rw [Finset.length_toList] at hi
      exact hi.trans_le (hCM k)
    · show (Cs k).toList.getD i 1 = z
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, e]
  have hlim : ∀ i, ∃ a ∈ Metric.sphere (0 : ℂ) 1, Tendsto (f i) U (nhds a) := fun i =>
    exists_lim_U (isCompact_sphere _ _) (Eventually.of_forall (hf1 i))
  choose a ha1 ha2 using hlim
  refine ⟨(Finset.range M).image a, ?_, fun η hη ε hε => ?_⟩
  · intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    exact mem_sphere_zero_iff_norm.1 (ha1 i)
  have h1 : ∀ᶠ k in U, ∀ i ∈ Finset.range M, ‖f i k - a i‖ < η / 2 := by
    rw [Filter.eventually_all_finset]
    intro i _
    have := (Metric.tendsto_nhds.1 (ha2 i)) (η / 2) (by positivity)
    exact this.mono (fun k hk => by rwa [dist_eq_norm] at hk)
  filter_upwards [h1, S.R_ge ((4 / η) ^ 2), S.R_ge ((163840 / (c * ε)) ^ 2)] with k h1 h2 h3
  have hR := S.R_pos k
  have hsq : √(S.R k) ^ 2 = S.R k := Real.sq_sqrt hR.le
  have hs0 : 0 < √(S.R k) := Real.sqrt_pos.2 hR
  have h2' : 4 / η ≤ √(S.R k) := Real.le_sqrt_of_sq_le h2
  have h3' : 163840 / (c * ε) ≤ √(S.R k) := Real.le_sqrt_of_sq_le h3
  have h4 : 2 * (√(S.R k))⁻¹ ≤ η / 2 := by
    rw [div_le_iff₀ hη] at h2'
    rw [← div_eq_mul_inv, div_le_iff₀ hs0]
    linarith
  set B := (S.st k).filter (fun s => c * S.R k ≤ S.len k s ∧ ∀ p ∈ (Finset.range M).image a, η < ‖phDir s - p‖) with hB
  have hBD : ∀ s ∈ B, stripEdges (core (S.A k)) s ∈ Disc k := by
    intro s hs
    obtain ⟨hs1, hs2, hs3⟩ := Finset.mem_filter.1 hs
    have hst := S.mem_st.1 hs1
    by_contra hno
    have hT := hst.stripEdges_mem (S.sep k) (S.tri k)
    obtain ⟨z, hz, hz2⟩ := hC4 k _ hT hno (by
      rw [hst.stripEdges_eq (S.sep k) (S.tri k), hst.trackLength_trackOf (S.sep k) (S.tri k)]
      exact hs2)
    rw [ph_tdir (S.sep k) (S.tri k) hst] at hz2
    obtain ⟨i, hi, rfl⟩ := hf2 k z hz
    have h5 := h1 i (Finset.mem_range.2 hi)
    have h6 := hs3 (a i) (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi))
    have h7 := norm_sub_le_norm_sub_add_norm_sub (phDir s) (f i k) (a i)
    linarith
  have hcard : B.card ≤ 2 * (Disc k).card := by
    refine Finset.card_le_mul_card_image_of_maps_to hBD 2 (fun T hT => ?_)
    refine le_trans (Finset.card_le_card (fun s hs => ?_)) (card_strips_of_mem_tracks (S.sep k) (S.tri k) (hD k hT)).le
    obtain ⟨hs1, hs2⟩ := Finset.mem_filter.1 hs
    have hst := S.mem_st.1 (Finset.mem_filter.1 hs1).1
    exact Finset.mem_filter.2 ⟨hst.mem, hst, hs2⟩
  have h8 : (B.card : ℝ) ≤ 2 * (Disc k).card := by exact_mod_cast hcard
  have h9 := hC2 k
  rw [show Metric.diam (S.A k : Set ℝ²) = 2 * S.R k from S.D_eq k] at h9
  have h10 : (√(S.R k))⁻¹ * (c * S.R k) = c * √(S.R k) := by
    nth_rewrite 2 [← hsq]
    field_simp
  rw [h10] at h9
  rw [div_le_iff₀ (by positivity)] at h3'
  have h11 : (B.card : ℝ) * (c * √(S.R k)) ≤ ε * S.R k * (c * √(S.R k)) := by
    calc (B.card : ℝ) * (c * √(S.R k)) ≤ 2 * (Disc k).card * (c * √(S.R k)) := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ ≤ 163840 * S.R k := by linarith
      _ ≤ √(S.R k) * (c * ε) * S.R k := mul_le_mul_of_nonneg_right h3' hR.le
      _ = _ := by ring
  exact le_of_mul_le_mul_right h11 (by positivity)

/- ### Negligible sets -/

theorem ph_not_negl2 {f : ℕ → ℝ} (h : ¬ S.Negl2 f) : ∃ ε > 0, ∀ᶠ k in U, ε * S.R k ^ 2 < f k := by
  unfold LexSeq.Negl2 at h
  push Not at h
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, ?_⟩
  have h1 : ¬ ∀ᶠ k in U, f k ≤ ε * S.R k ^ 2 := by
    rw [Filter.not_eventually]
    exact h.mono (fun k hk => not_le.2 hk)
  exact (not_eventually_U.1 h1).mono (fun k hk => not_le.1 hk)

theorem ph_negl2_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (h : ∀ i ∈ s, S.Negl2 (f i)) :
    S.Negl2 (fun k => ∑ i ∈ s, f i k) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact negl2_of_linear (C := 0) (Eventually.of_forall fun k => by rw [zero_mul])
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- `o(R)` strips have `o(R²)` rhombi. -/
theorem ph_negl_on {T : (k : ℕ) → Finset (ℝ² × ℝ²)} (hT : ∀ k, T k ⊆ S.st k) (h : S.Negl (fun k => ((T k).card : ℝ))) :
    S.Negl2 (fun k => (((S.rh k).filter (fun Q => ∃ s ∈ T k, phOn (core (S.A k)) s Q)).card : ℝ)) := by
  refine (h.mul_linear (C := 3) (by norm_num)).mono (Eventually.of_forall fun k => ?_)
  have h1 : (S.rh k).filter (fun Q => ∃ s ∈ T k, phOn (core (S.A k)) s Q) ⊆
      (T k).biUnion (fun s => (S.rh k).filter (phOn (core (S.A k)) s)) := by
    intro Q hQ
    obtain ⟨h1, s, h2, h3⟩ := Finset.mem_filter.1 hQ
    exact Finset.mem_biUnion.2 ⟨s, h2, Finset.mem_filter.2 ⟨h1, h3⟩⟩
  refine (Nat.cast_le.2 ((Finset.card_le_card h1).trans Finset.card_biUnion_le)).trans ?_
  rw [Nat.cast_sum, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ (fun s hs => ?_)
  have e : ((S.rh k).filter (phOn (core (S.A k)) s)).card = S.len k s := ph_card_on (S.sep k) (S.tri k)
  rw [e]
  exact S.len_le (hT k hs)

/- ### Two rhombi with different phases -/

theorem ph_mids_dist {X : Finset ℝ²} (hX : Erdos99.IsSeparated X) (htri : ¬ Erdos99.HasUnitTriangle X) (p : ℝ² × ℝ²) (i n : ℕ)
    (h : i + n ≤ hopLen X p) : ‖mids X p (i + n) - mids X p i‖ ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 := (mids_step hX htri (show i + n < hopLen X p by omega)).1
    have h3 := norm_sub_le_norm_sub_add_norm_sub (mids X p (i + (n + 1))) (mids X p (i + n)) (mids X p i)
    rw [← add_assoc] at h3 ⊢
    push_cast
    linarith

/-- The strip through a rhombus near x with both ends outside goes on for long on both sides. -/
theorem ph_index {k : ℕ} {s : ℝ² × ℝ²} (hs : s ∈ S.st k) {Q : Finset ℝ²} (hQ : phOn (core (S.A k)) s Q) {x : ℝ²} {δ r r' : ℝ}
    (hx : ‖x‖ ≤ r) (hin : S.phIn k x δ Q) (h0 : r' < ‖S.pl k s‖) (h1 : r' < ‖S.pl k (S.fin k s)‖) :
    ∃ i ≤ S.len k s, (r' - r - δ) * S.R k - 1 ≤ i ∧ (r' - r - δ) * S.R k - 1 ≤ (S.len k s : ℝ) - i ∧
      ‖mids (core (S.A k)) s i - (S.o k + S.R k • x)‖ ≤ δ * S.R k + 1 := by
  have hst := S.mem_st.1 hs
  have hR := S.R_pos k
  obtain ⟨i, hi, v, hv, h2⟩ := phOn_near (S.sep k) (S.tri k) hst hQ
  have h3 := hin v hv
  have h4 : ‖mids (core (S.A k)) s i - (S.o k + S.R k • x)‖ ≤ δ * S.R k + 1 := by
    have := norm_sub_le_norm_sub_add_norm_sub (mids (core (S.A k)) s i) v (S.o k + S.R k • x)
    rw [← sub_sub] at this
    rw [sub_sub v] at h3
    rw [sub_sub] at this
    linarith
  have h5 : ‖mids (core (S.A k)) s i - S.o k‖ ≤ δ * S.R k + 1 + r * S.R k := by
    have e : mids (core (S.A k)) s i - S.o k = (mids (core (S.A k)) s i - (S.o k + S.R k • x)) + S.R k • x := by abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add h4 ?_)
    rw [norm_smul, Real.norm_of_nonneg hR.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hx hR.le
  have hplace : ∀ q : ℝ² × ℝ², r' < ‖S.pl k q‖ → r' * S.R k ≤ ‖midpt q - S.o k‖ := by
    intro q hq
    have e : ‖S.pl k q‖ = ‖midpt q - S.o k‖ / S.R k := by
      show ‖(S.R k)⁻¹ • (midpt q - S.o k)‖ = _
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, div_eq_inv_mul]
    rw [e, lt_div_iff₀ hR] at hq
    exact hq.le
  have h6 := hplace s h0
  have h7 := hplace _ h1
  have e0 : midpt s = mids (core (S.A k)) s 0 := rfl
  have e1 : midpt (S.fin k s) = mids (core (S.A k)) s (S.len k s) := by
    unfold mids LexSeq.len
    rw [hst.dart_hopLen]
    rfl
  have d0 := ph_mids_dist (S.sep k) (S.tri k) s 0 i (by omega)
  have d1 := ph_mids_dist (S.sep k) (S.tri k) s i (S.len k s - i) (by unfold LexSeq.len; omega)
  have hi' : i ≤ S.len k s := hi.le
  rw [zero_add] at d0
  rw [Nat.add_sub_cancel' hi', Nat.cast_sub hi'] at d1
  rw [e0] at h6
  rw [e1] at h7
  have t0 := norm_sub_le_norm_sub_add_norm_sub (mids (core (S.A k)) s 0) (mids (core (S.A k)) s i) (S.o k)
  have t1 := norm_sub_le_norm_sub_add_norm_sub (mids (core (S.A k)) s (S.len k s)) (mids (core (S.A k)) s i) (S.o k)
  rw [norm_sub_rev (mids (core (S.A k)) s 0) (mids (core (S.A k)) s i)] at t0
  refine ⟨i, hi', ?_, ?_, h4⟩ <;> linarith

/-- `Q` is not flat by m and all its strips have both ends outside the disk of radius r'. -/
def phGood (k : ℕ) (m r' : ℝ) (Q : Finset ℝ²) : Prop :=
  ¬ IsFlat m Q ∧ ∀ s ∈ S.st k, phOn (core (S.A k)) s Q → r' < ‖S.pl k s‖ ∧ r' < ‖S.pl k (S.fin k s)‖

theorem ph_pair {r : ℝ} (hr : r < 1) {κ : ℝ} (hκ : 0 < κ) : ∃ δ > 0, δ ≤ (1 - r) / 8 ∧ ∃ m > 0, ∃ R₀ : ℝ, ∀ k, R₀ ≤ S.R k →
    ∀ x : ℝ², ‖x‖ ≤ r → ∀ Q₁ Q₂, S.phIn k x δ Q₁ → S.phIn k x δ Q₂ → phGood S k m ((1 + r) / 2) Q₁ → phGood S k m ((1 + r) / 2) Q₂ →
      ∀ s₁ ∈ S.st k, ∀ s₂ ∈ S.st k, phOn (core (S.A k)) s₁ Q₁ → phOn (core (S.A k)) s₂ Q₂ → κ ≤ ‖phDir s₁ - phDir s₂‖ →
      ∃ a ∈ S.st k, ∃ b ∈ S.st k, phOn (core (S.A k)) a Q₁ ∧ phOn (core (S.A k)) b Q₂ ∧
        ∃ Q, IsFlat (m / 2) Q ∧ phOn (core (S.A k)) a Q ∧ phOn (core (S.A k)) b Q := by
  obtain ⟨m, hm, hdirs⟩ := ph_dirs hκ
  set ρ : ℝ := (1 - r) / 2 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  refine ⟨min (m * ρ / 6400) (ρ / 4), by positivity, (min_le_right _ _).trans (by rw [hρ]; linarith), m, hm,
    max (40 / ρ) (6400 / (m * ρ)), ?_⟩
  intro k hRk x hx Q₁ Q₂ hi1 hi2 hg1 hg2 s₁ hs1 s₂ hs2 ho1 ho2 hκ'
  set δ : ℝ := min (m * ρ / 6400) (ρ / 4) with hδ
  have hδ1 : δ ≤ m * ρ / 6400 := min_le_left _ _
  have hδ2 : δ ≤ ρ / 4 := min_le_right _ _
  have hR := S.R_pos k
  have hR1 : 40 ≤ ρ * S.R k := by
    have := (le_max_left _ _).trans hRk
    rw [div_le_iff₀ hρ0] at this
    linarith
  have hR2 : 6400 ≤ m * ρ * S.R k := by
    have := (le_max_right _ _).trans hRk
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hX := S.sep k
  have ht := S.tri k
  obtain ⟨t₁, ht1, hot1, n1, n2, n3, -⟩ := phOn_other hX ht ho1
  obtain ⟨t₂, ht2, hot2, n1', n2', n3', -⟩ := phOn_other hX ht ho2
  have f1 : 1 / 2 - m ≤ |inner ℝ (edir s₁) (edir t₁)| := by
    by_contra hno
    push Not at hno
    exact hg1.1 (phOn_flat hX ht ho1 hot1 n3 hm.le hno)
  have f2 : 1 / 2 - m ≤ |inner ℝ (edir s₂) (edir t₂)| := by
    by_contra hno
    push Not at hno
    exact hg2.1 (phOn_flat hX ht ho2 hot2 n3' hm.le hno)
  obtain ⟨u, hu, w, hw, huw⟩ := hdirs _ _ _ _ n2 n3 n2' n3' n1 f1 n1' f2 hκ'
  obtain ⟨a, ha, hoa, hau⟩ : ∃ a ∈ S.st k, phOn (core (S.A k)) a Q₁ ∧ edir a = u := by
    rcases hu with rfl | rfl
    · exact ⟨s₁, hs1, ho1, rfl⟩
    · exact ⟨t₁, S.mem_st.2 ht1, hot1, rfl⟩
  obtain ⟨b, hb, hob, hbw⟩ : ∃ b ∈ S.st k, phOn (core (S.A k)) b Q₂ ∧ edir b = w := by
    rcases hw with rfl | rfl
    · exact ⟨s₂, hs2, ho2, rfl⟩
    · exact ⟨t₂, S.mem_st.2 ht2, hot2, rfl⟩
  subst hau hbw
  obtain ⟨i, hi, i1, i2, i3⟩ := ph_index S ha hoa hx hi1 (hg1.2 a ha hoa).1 (hg1.2 a ha hoa).2
  obtain ⟨j, hj, j1, j2, j3⟩ := ph_index S hb hob hx hi2 (hg2.2 b hb hob).1 (hg2.2 b hb hob).2
  have eρ : (1 + r) / 2 - r - δ = ρ - δ := by rw [hρ]; ring
  rw [eρ] at i1 i2 j1 j2
  set N := ⌊ρ * S.R k / 20⌋₊ with hN
  have hN1 : (N : ℝ) ≤ ρ * S.R k / 20 := Nat.floor_le (by positivity)
  have hN2 : ρ * S.R k / 20 < N + 1 := Nat.lt_floor_add_one _
  have hN3 : ρ * S.R k / 40 ≤ N := by linarith
  have hN4 : 1 ≤ N := by
    have : (1 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hδR : δ * S.R k ≤ ρ / 4 * S.R k := mul_le_mul_of_nonneg_right hδ2 hR.le
  have hδR' : δ * S.R k ≤ m * ρ / 6400 * S.R k := mul_le_mul_of_nonneg_right hδ1 hR.le
  have hfit : 7 * (N : ℝ) ≤ (ρ - δ) * S.R k - 1 := by
    rw [sub_mul]
    linarith
  have hd : ‖mids (core (S.A k)) a i - mids (core (S.A k)) b j‖ ≤ 2 * (δ * S.R k + 1) := by
    have := norm_sub_le_norm_sub_add_norm_sub (mids (core (S.A k)) a i) (S.o k + S.R k • x) (mids (core (S.A k)) b j)
    rw [norm_sub_rev (S.o k + S.R k • x)] at this
    linarith
  have hdN : 2 * (δ * S.R k + 1) ≤ m * N / 40 := by
    have : m * (ρ * S.R k / 40) ≤ m * N := mul_le_mul_of_nonneg_left hN3 hm.le
    linarith
  have c1 : 7 * N ≤ i := by exact_mod_cast hfit.trans i1
  have c2 : i + 7 * N ≤ S.len k a := by
    have : (i : ℝ) + 7 * N ≤ S.len k a := by linarith
    exact_mod_cast this
  have c3 : 7 * N ≤ j := by exact_mod_cast hfit.trans j1
  have c4 : j + 7 * N ≤ S.len k b := by
    have : (j : ℝ) + 7 * N ≤ S.len k b := by linarith
    exact_mod_cast this
  obtain ⟨Q, q1, q2⟩ := ph_cross hX ht (S.mem_st.1 ha) (S.mem_st.1 hb) hm huw hN4 c1 c2 c3 c4 hd hdN
  exact ⟨a, ha, b, hb, hoa, hob, Q, phOn_flat hX ht q1 q2 (S.norm_edir hb) (by positivity) (by linarith), q1, q2⟩

/-- The double count of `ph_exclude`. -/
theorem ph_count (k : ℕ) {Z₁ Z₂ F : Finset (Finset ℝ²)} (h1 : Z₁ ⊆ S.rh k) (h2 : Z₂ ⊆ S.rh k)
    (h : ∀ Q₁ ∈ Z₁, ∀ Q₂ ∈ Z₂, ∃ a ∈ S.st k, ∃ b ∈ S.st k, phOn (core (S.A k)) a Q₁ ∧ phOn (core (S.A k)) b Q₂ ∧
      ∃ Q ∈ F, phOn (core (S.A k)) a Q ∧ phOn (core (S.A k)) b Q) :
    (Z₁.card : ℝ) * Z₂.card ≤ F.card * (48 * S.R k) ^ 2 := by
  have hR := S.R_pos k
  let W : Finset ℝ² → Finset (Finset ℝ²) := fun Q => ((S.st k).filter (fun s => phOn (core (S.A k)) s Q)).biUnion
    (fun s => (S.rh k).filter (phOn (core (S.A k)) s))
  have hW : ∀ Q, ((W Q).card : ℝ) ≤ 48 * S.R k := by
    intro Q
    refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    have h3 : ∀ s ∈ (S.st k).filter (fun s => phOn (core (S.A k)) s Q),
        (((S.rh k).filter (phOn (core (S.A k)) s)).card : ℝ) ≤ 3 * S.R k := by
      intro s hs
      have e : ((S.rh k).filter (phOn (core (S.A k)) s)).card = S.len k s := ph_card_on (S.sep k) (S.tri k)
      rw [e]
      exact S.len_le (Finset.mem_filter.1 hs).1
    refine (Finset.sum_le_card_nsmul _ _ _ h3).trans ?_
    rw [nsmul_eq_mul]
    have h4 : (((S.st k).filter (fun s => phOn (core (S.A k)) s Q)).card : ℝ) ≤ 16 := by
      exact_mod_cast ph_card_on_le (S.sep k) (S.tri k) (S.st k) (fun s hs => S.mem_st.1 hs) Q
    nlinarith
  have hsub : Z₁ ×ˢ Z₂ ⊆ F.biUnion (fun Q => W Q ×ˢ W Q) := by
    rintro ⟨Q₁, Q₂⟩ hQ
    obtain ⟨m1, m2⟩ := Finset.mem_product.1 hQ
    obtain ⟨a, ha, b, hb, o1, o2, Q, hQF, o3, o4⟩ := h Q₁ m1 Q₂ m2
    refine Finset.mem_biUnion.2 ⟨Q, hQF, Finset.mem_product.2 ⟨?_, ?_⟩⟩
    · exact Finset.mem_biUnion.2 ⟨a, Finset.mem_filter.2 ⟨ha, o3⟩, Finset.mem_filter.2 ⟨h1 m1, o1⟩⟩
    · exact Finset.mem_biUnion.2 ⟨b, Finset.mem_filter.2 ⟨hb, o4⟩, Finset.mem_filter.2 ⟨h2 m2, o2⟩⟩
  have h5 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [Finset.card_product] at h5
  have h6 : ((Z₁.card * Z₂.card : ℕ) : ℝ) ≤ ((∑ Q ∈ F, (W Q ×ˢ W Q).card : ℕ) : ℝ) := Nat.cast_le.2 h5
  rw [Nat.cast_mul, Nat.cast_sum] at h6
  refine h6.trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ (fun Q _ => ?_)
  rw [Finset.card_product, Nat.cast_mul, sq]
  exact mul_le_mul (hW Q) (hW Q) (Nat.cast_nonneg _) (by positivity)

/-- The rhombi that aren't good are negligible. -/
theorem ph_bad {m r' : ℝ} (hm : 0 < m) (hr' : r' < 1) : S.Negl2 (fun k => (((S.rh k).filter (fun Q => ¬ phGood S k m r' Q)).card : ℝ)) := by
  let T : (k : ℕ) → Finset (ℝ² × ℝ²) := fun k => (S.st k).filter (fun p => ‖S.pl k p‖ ≤ r') ∪ (S.st k).filter (fun p => ‖S.pl k (S.fin k p)‖ ≤ r')
  have h1 : S.Negl (fun k => ((T k).card : ℝ)) :=
    ((S.inner_start hr').add (S.inner_end hr')).mono (Eventually.of_forall fun k => by exact_mod_cast Finset.card_union_le _ _)
  have h2 := ph_negl_on S (T := T) (fun k => Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) h1
  have h3 : S.Negl2 (fun k => (((S.rh k).filter (IsFlat m)).card : ℝ)) :=
    negl2_of_linear (Eventually.of_forall fun k => S.card_flat_le k hm)
  refine (h3.add h2).mono (Eventually.of_forall fun k => ?_)
  have hsub : (S.rh k).filter (fun Q => ¬ phGood S k m r' Q) ⊆
      (S.rh k).filter (IsFlat m) ∪ (S.rh k).filter (fun Q => ∃ s ∈ T k, phOn (core (S.A k)) s Q) := by
    intro Q hQ
    obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hQ
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hf : IsFlat m Q
    · exact Or.inl ⟨q1, hf⟩
    · refine Or.inr ⟨q1, ?_⟩
      by_contra hno
      push Not at hno
      refine q2 ⟨hf, fun s hs ho => ?_⟩
      constructor
      · by_contra h
        exact hno s (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hs, not_lt.1 h⟩)) ho
      · by_contra h
        exact hno s (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hs, not_lt.1 h⟩)) ho
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- **Two phases aren't both heavy near a place.** -/
theorem ph_exclude {r : ℝ} (hr : r < 1) {κ : ℝ} (hκ : 0 < κ) : ∃ δ > 0, δ ≤ (1 - r) / 8 ∧ ∀ x : ℝ², ‖x‖ ≤ r → ∀ p q : ℂ, κ ≤ ‖p - q‖ →
    S.Negl2 (fun k => (((S.rh k).filter (fun Q => S.phIn k x δ Q ∧ S.phNear k p (κ / 3) Q)).card : ℝ)) ∨
    S.Negl2 (fun k => (((S.rh k).filter (fun Q => S.phIn k x δ Q ∧ S.phNear k q (κ / 3) Q)).card : ℝ)) := by
  obtain ⟨δ, hδ, hδ1, m, hm, R₀, H⟩ := ph_pair S hr (κ := κ / 3) (by positivity)
  refine ⟨δ, hδ, hδ1, fun x hx p q hpq => ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨h1, h2⟩ := hno
  obtain ⟨ε₁, hε1, h1⟩ := ph_not_negl2 S h1
  obtain ⟨ε₂, hε2, h2⟩ := ph_not_negl2 S h2
  have hb := ph_bad S hm (show (1 + r) / 2 < 1 by linarith)
  set ε := min ε₁ ε₂ / 2 with hε
  have hε0 : 0 < ε := by positivity
  have e1 : 2 * ε ≤ ε₁ := by rw [hε]; linarith [min_le_left ε₁ ε₂]
  have e2 : 2 * ε ≤ ε₂ := by rw [hε]; linarith [min_le_right ε₁ ε₂]
  obtain ⟨k, k1, k2, k3, k4, k5⟩ :=
    (h1.and (h2.and ((hb ε hε0).and ((S.R_ge R₀).and (S.R_ge (160 / m * 48 ^ 2 / ε ^ 2 + 1)))))).exists
  have hR := S.R_pos k
  have hR2 : 0 < S.R k ^ 2 := by positivity
  set Z₁ := (S.rh k).filter (fun Q => S.phIn k x δ Q ∧ S.phNear k p (κ / 3) Q)
  set Z₂ := (S.rh k).filter (fun Q => S.phIn k x δ Q ∧ S.phNear k q (κ / 3) Q)
  set B := (S.rh k).filter (fun Q => ¬ phGood S k m ((1 + r) / 2) Q)
  have hcount := ph_count S k (Z₁ := Z₁ \ B) (Z₂ := Z₂ \ B) (F := (S.rh k).filter (IsFlat (m / 2)))
    (Finset.sdiff_subset.trans (Finset.filter_subset _ _)) (Finset.sdiff_subset.trans (Finset.filter_subset _ _)) (by
      intro Q₁ q1 Q₂ q2
      obtain ⟨q1, b1⟩ := Finset.mem_sdiff.1 q1
      obtain ⟨q2, b2⟩ := Finset.mem_sdiff.1 q2
      obtain ⟨r1, i1, s₁, hs1, o1, d1⟩ := Finset.mem_filter.1 q1
      obtain ⟨r2, i2, s₂, hs2, o2, d2⟩ := Finset.mem_filter.1 q2
      have g1 : phGood S k m ((1 + r) / 2) Q₁ := by
        by_contra h
        exact b1 (Finset.mem_filter.2 ⟨r1, h⟩)
      have g2 : phGood S k m ((1 + r) / 2) Q₂ := by
        by_contra h
        exact b2 (Finset.mem_filter.2 ⟨r2, h⟩)
      have hd : κ / 3 ≤ ‖phDir s₁ - phDir s₂‖ := by
        have t1 := norm_sub_le_norm_sub_add_norm_sub p (phDir s₁) q
        have t2 := norm_sub_le_norm_sub_add_norm_sub (phDir s₁) (phDir s₂) q
        rw [norm_sub_rev p (phDir s₁)] at t1
        linarith
      obtain ⟨a, ha, b, hb, oa, ob, Q, hf, oa', ob'⟩ := H k k4 x hx Q₁ Q₂ i1 i2 g1 g2 s₁ hs1 s₂ hs2 o1 o2 hd
      exact ⟨a, ha, b, hb, oa, ob, Q, Finset.mem_filter.2 ⟨oa'.mem_rhombi, hf⟩, oa', ob'⟩)
  have c1 : ε * S.R k ^ 2 ≤ ((Z₁ \ B).card : ℝ) := by
    have h3 : (Z₁.card : ℝ) ≤ (Z₁ \ B).card + B.card := by exact_mod_cast Finset.card_le_card_sdiff_add_card
    have h4 : 2 * ε * S.R k ^ 2 ≤ ε₁ * S.R k ^ 2 := mul_le_mul_of_nonneg_right e1 hR2.le
    linarith
  have c2 : ε * S.R k ^ 2 ≤ ((Z₂ \ B).card : ℝ) := by
    have h3 : (Z₂.card : ℝ) ≤ (Z₂ \ B).card + B.card := by exact_mod_cast Finset.card_le_card_sdiff_add_card
    have h4 : 2 * ε * S.R k ^ 2 ≤ ε₂ * S.R k ^ 2 := mul_le_mul_of_nonneg_right e2 hR2.le
    linarith
  have c3 : (((S.rh k).filter (IsFlat (m / 2))).card : ℝ) ≤ 160 / m * S.R k := by
    have := S.card_flat_le k (η := m / 2) (by positivity)
    rwa [show 80 / (m / 2) = 160 / m by field_simp; norm_num] at this
  have c4 : (ε * S.R k ^ 2) * (ε * S.R k ^ 2) ≤ 160 / m * S.R k * (48 * S.R k) ^ 2 :=
    (mul_le_mul c1 c2 (by positivity) (Nat.cast_nonneg _)).trans (hcount.trans (mul_le_mul_of_nonneg_right c3 (by positivity)))
  have c5 : 160 / m * 48 ^ 2 < S.R k * ε ^ 2 := by
    have : 160 / m * 48 ^ 2 / ε ^ 2 < S.R k := by linarith
    rwa [div_lt_iff₀ (by positivity)] at this
  have c6 : 160 / m * 48 ^ 2 * S.R k ^ 3 < S.R k * ε ^ 2 * S.R k ^ 3 := mul_lt_mul_of_pos_right c5 (by positivity)
  nlinarith

end

end E99Hoop.LargeC
