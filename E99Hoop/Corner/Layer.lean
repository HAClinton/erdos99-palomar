module

public import E99Hoop.Corner.Thick
public import E99Hoop.Corner.Cells
public import E99Hoop.Corner.Final

@[expose] public section

/-!
# E99Hoop, Lemmas 1.28 and 1.29 for one large set (Lean push HCORNER)

* `ringBound : RingBound`: Proposition 1.25, from push HCLOSE.
* `exists_arc`: an inner strip that connecting strips cross positively has a direction `e α` and a first and a last connecting strip that cross it,
  at sides `i₁ ≤ i₂` with normals within 30° of `α`; every crossing is between them (mod one turn).
* `layerExists : LayerExists`: all data of `Member` and `ArcData` for a large set without a common corner.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition IsLexMinimalOptimum core diamPoints IsEdgeT edgesT)

namespace E99Hoop.Corner

open E99Hoop.SecOne E99Hoop.Close

theorem ringBound : RingBound := ring_bound

namespace Layer

open Thick

variable {X : Finset ℝ²} {o : ℝ²} {R ε : ℝ} {v : ℕ → ℝ²} {φ : ℕ → ℝ}

theorem φ_add_mul (w : Walk X o R ε v φ) (i k : ℕ) : φ (i + k * X.card) = φ i + k * (2 * Real.pi) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show i + (k + 1) * X.card = i + k * X.card + X.card by ring, w.per_φ, ih]
    push_cast
    ring

theorem v_add_mul (w : Walk X o R ε v φ) (i k : ℕ) : v (i + k * X.card) = v i := by
  rw [← v_mod w (i + k * X.card), Nat.add_mul_mod_self_right, v_mod w]

/-- A normal turned by full turns to a place after the start is the normal of a later copy of the same side. -/
theorem exists_index (w : Walk X o R ε v φ) (i : ℕ) (k : ℤ) (h : φ 0 < φ i + k * (2 * Real.pi)) :
    ∃ i', φ i' = φ i + k * (2 * Real.pi) ∧ v i' = v i ∧ v (i' + 1) = v (i + 1) := by
  have hpi := Real.pi_pos
  have hp : 0 < X.card := Finset.card_pos.2 ⟨_, (w.side 0).1⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, φ i = φ (i % X.card) + d * (2 * Real.pi) := ⟨i / X.card, by rw [← φ_add_mul w, Nat.mod_add_div']⟩
  have h1 := hd
  have h2 : φ (i % X.card) ≤ φ 0 + 2 * Real.pi := by
    rw [← w.per_φ 0]
    exact w.mono (by have := Nat.mod_lt i hp; omega)
  have h3 : (0 : ℤ) ≤ k + d := by
    by_contra hc
    push Not at hc
    have h4 : ((k + d : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : k + (d : ℤ) ≤ -1)
    push_cast at h4
    have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 2 * Real.pi by positivity)
    linarith
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h3
  have hm' : (k : ℝ) + (d : ℝ) = m := by exact_mod_cast hm
  refine ⟨i % X.card + m * X.card, ?_, ?_, ?_⟩
  · rw [φ_add_mul w, h1, ← hm']
    ring
  · rw [v_add_mul w, v_mod w]
  · rw [show i % X.card + m * X.card + 1 = i % X.card + 1 + m * X.card by ring, v_add_mul w, v_mod_succ w]

/-- An angle with cosine above `√3/2` is within 30° of a multiple of a full turn. -/
theorem near_of_cos {t : ℝ} (ht : √3 / 2 < Real.cos t) : ∃ k : ℤ, |t + k * (2 * Real.pi)| ≤ Real.pi / 6 := by
  rw [← Real.cos_pi_div_six] at ht
  exact exists_int_of_cos_lt (by positivity) ht

theorem crossSet_conn {A X : Finset ℝ²} {p q : ℝ² × ℝ²} (h : q ∈ crossSet A X p) : IsConn A X p := (Finset.mem_filter.1 h).2.1

theorem crossSet_subset (A X : Finset ℝ²) (p : ℝ² × ℝ²) : crossSet A X p ⊆ posStrips A X := by
  intro q hq
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
  exact Finset.mem_filter.2 ⟨h1, p, h2⟩

variable {n : ℕ} {A : Finset ℝ²} {δ : ℝ}

/-- Every connecting strip is the one at a side of the walk. -/
theorem conn_index (h : Ring n A X o R δ) (w : Walk X o R ε v φ) {p : ℝ² × ℝ²} (hp : IsConn A X p) : ∃ i, p = (v (i + 1), v i) := by
  obtain ⟨i, -, hi⟩ := w.surj p.2 hp.2.1.1
  have h1 : IsSide X p.2 (v (i + 1)) := hi ▸ w.side i
  exact ⟨i, Prod.ext (hp.2.1.succ_unique h.cell.2.1 h1) hi.symm⟩

theorem inner_dir {q : ℝ² × ℝ²} {α : ℝ} (hα : q.2 - q.1 = e α) (β : ℝ) : inner ℝ (e β) (q.2 - q.1) = Real.cos (β - α) := by
  rw [hα, inner_e_e]

/-- **The arc of an inner strip.** `hcos`: the positive crossings have an angle below 30°. -/
theorem exists_arc (h : Ring n A X o R δ) (w : Walk X o R ε v φ)
    (hcos : ∀ i, ∀ q ∈ crossSet A X (v (i + 1), v i), √3 / 2 < inner ℝ (e (φ i)) (q.2 - q.1)) {q : ℝ² × ℝ²} (hq : q ∈ posStrips A X) :
    ∃ (α : ℝ) (i₁ i₂ : ℕ), q.2 - q.1 = e α ∧ φ 0 + Real.pi ≤ α ∧ α < φ 0 + 3 * Real.pi ∧ i₁ ≤ i₂ ∧
      q ∈ crossSet A X (v (i₁ + 1), v i₁) ∧ q ∈ crossSet A X (v (i₂ + 1), v i₂) ∧ |φ i₁ - α| ≤ Real.pi / 6 ∧ |φ i₂ - α| ≤ Real.pi / 6 ∧
      ∀ i, q ∈ crossSet A X (v (i + 1), v i) → ∃ k : ℤ, φ i₁ ≤ φ i + k * (2 * Real.pi) ∧ φ i + k * (2 * Real.pi) ≤ φ i₂ := by
  have hpi := Real.pi_pos
  obtain ⟨hqi, p, hpq⟩ := Finset.mem_filter.1 hq
  have hstrip := (mem_innerStrips.1 hqi).1
  obtain ⟨α₀, -, hα₀⟩ := exists_e_eq (hstrip.norm_dir (lex_sepCore h.lex) (lex_triCore h.lex))
  obtain ⟨k₀, hk₀, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos α₀ (φ 0 + Real.pi)
  rw [zsmul_eq_mul] at hk₀
  set α := α₀ + k₀ * (2 * Real.pi) with hαdef
  have hα : q.2 - q.1 = e α := by rw [hα₀, hαdef, e_add_int_two_pi]
  -- every crossing has a copy with its normal near α
  have hcopy : ∀ i, q ∈ crossSet A X (v (i + 1), v i) → ∃ i', q ∈ crossSet A X (v (i' + 1), v i') ∧ |φ i' - α| ≤ Real.pi / 6 ∧
      ∃ k : ℤ, φ i' = φ i + k * (2 * Real.pi) := by
    intro i hi
    have h1 := hcos i q hi
    rw [inner_dir hα] at h1
    obtain ⟨k, hk⟩ := near_of_cos h1
    have hk' := abs_le.1 hk
    obtain ⟨i', e1, e2, e3⟩ := exists_index w i k (by linarith [hk₀.1, hk'.1])
    refine ⟨i', by rw [e2, e3]; exact hi, ?_, k, e1⟩
    rw [e1, show φ i + k * (2 * Real.pi) - α = φ i - α + k * (2 * Real.pi) by ring]
    exact hk
  set I := (Finset.range (3 * X.card)).filter (fun i => q ∈ crossSet A X (v (i + 1), v i) ∧ |φ i - α| ≤ Real.pi / 6) with hI
  have hmemI : ∀ i, q ∈ crossSet A X (v (i + 1), v i) → |φ i - α| ≤ Real.pi / 6 → i ∈ I := by
    intro i h1 h2
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, h1, h2⟩
    by_contra hc
    push Not at hc
    have h3 := w.mono hc
    have h4 := φ_add_mul w 0 3
    rw [zero_add] at h4
    push_cast at h4
    linarith [(abs_le.1 h2).2, hk₀.2]
  obtain ⟨i₀, hi₀⟩ := conn_index h w hpq.1
  have hq₀ : q ∈ crossSet A X (v (i₀ + 1), v i₀) := by
    rw [← hi₀]
    exact Finset.mem_filter.2 ⟨hqi, hpq⟩
  obtain ⟨i', h1, h2, -⟩ := hcopy i₀ hq₀
  have hIne : I.Nonempty := ⟨i', hmemI i' h1 h2⟩
  obtain ⟨-, m1, m2⟩ := Finset.mem_filter.1 (I.min'_mem hIne)
  obtain ⟨-, m3, m4⟩ := Finset.mem_filter.1 (I.max'_mem hIne)
  refine ⟨α, I.min' hIne, I.max' hIne, hα, hk₀.1, by linarith [hk₀.2], I.min'_le_max' hIne, m1, m3, m2, m4, ?_⟩
  intro i hi
  obtain ⟨j, j1, j2, k, j3⟩ := hcopy i hi
  have hj := hmemI j j1 j2
  refine ⟨k, ?_, ?_⟩
  · rw [← j3]
    exact w.mono (I.min'_le j hj)
  · rw [← j3]
    exact w.mono (I.le_max' j hj)

/-- The directed sides of the cell, along the walk. -/
theorem sum_sides (h : Ring n A X o R δ) (w : Walk X o R ε v φ) (f : ℝ² × ℝ² → ℕ) :
    ∑ s ∈ ccwSides X, f s = ∑ i ∈ Finset.range X.card, f (v i, v (i + 1)) := by
  symm
  refine Finset.sum_bij (fun i _ => (v i, v (i + 1))) (fun i _ => mem_ccwSides.2 (w.side i)) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj hij
    exact w.inj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) (Prod.ext_iff.1 hij).1
  · intro s hs
    have hs' := mem_ccwSides.1 hs
    obtain ⟨i, hi, he⟩ := w.surj s.1 hs'.1
    refine ⟨i, Finset.mem_range.2 hi, Prod.ext he ?_⟩
    have h1 : IsSide X s.1 (v (i + 1)) := he ▸ w.side i
    exact h1.succ_unique h.cell.2.1 hs'

end Layer

open Layer

/-- **Lemmas 1.28 and 1.29 for one large set without a common corner of the cell and F.** -/
theorem layerExists : LayerExists := by
  obtain ⟨κ₀, hκ₀, K₀, R₁, hbound⟩ := ringBound
  obtain ⟨K₁, hout⟩ := outsideCount K₀
  obtain ⟨R₂, hthick⟩ := stripThick
  set K : ℕ := 5 * K₀ + 14 + K₁ with hK
  obtain ⟨R₃, hrev⟩ := stripRev K
  obtain ⟨C₀, R₄, η₁, hη₁, hbetween⟩ := stripBetween K
  refine ⟨K, fun ε hε => ?_⟩
  obtain ⟨η₂, hη₂, R₅, hnear⟩ := nearStrip K ε hε
  set ε' := min (ε / 4) (min η₁ η₂) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hε'1 : ε' ≤ ε / 4 := min_le_left _ _
  have hε'2 : ε' ≤ η₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hε'3 : ε' ≤ η₂ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨κ₁, hκ₁, R₆, hwalk⟩ := walkExists ε' hε'0
  refine ⟨min (min κ₀ κ₁) (min (min η₁ η₂) (1 / ((K₁ : ℝ) + 1))), by positivity,
    max (max (max R₁ R₂) (max R₃ R₄)) (max (max R₅ R₆) (max (K₁ : ℝ) (max (C₀ : ℝ) (C₀ * (4 / ε))))), fun n A X o R δ h hR hδ => ?_⟩
  have hR' := max_le_iff.1 hR
  obtain ⟨⟨hR12, hR34⟩, hR56, hR7⟩ := (⟨max_le_iff.1 hR'.1, max_le_iff.1 hR'.2⟩ : _ ∧ _)
  obtain ⟨r1, r2⟩ := max_le_iff.1 hR12
  obtain ⟨r3, r4⟩ := max_le_iff.1 hR34
  obtain ⟨r5, r6⟩ := max_le_iff.1 hR56
  obtain ⟨r7, hR8⟩ := max_le_iff.1 hR7
  obtain ⟨r8, r9⟩ := max_le_iff.1 hR8
  have hR0 := h.R_pos
  have hδ' : ∀ κ, min (min κ₀ κ₁) (min (min η₁ η₂) (1 / ((K₁ : ℝ) + 1))) ≤ κ → δ ≤ κ * R := fun κ hκ =>
    hδ.trans (mul_le_mul_of_nonneg_right hκ hR0.le)
  have d1 := hδ' κ₀ ((min_le_left _ _).trans (min_le_left _ _))
  have d2 := hδ' κ₁ ((min_le_left _ _).trans (min_le_right _ _))
  have d3 := hδ' η₁ ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have d4 := hδ' η₂ ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have d5 : K₁ * δ ≤ R := by
    have h1 := hδ' (1 / ((K₁ : ℝ) + 1)) ((min_le_right _ _).trans (min_le_right _ _))
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
    have h2 := h.round.nonneg
    linarith
  obtain ⟨b1, b2⟩ := hbound n A X o R δ h r1 d1
  have hinner := innerCount n A X o R δ h
  have hfew := fewSides n A X o R δ h
  have hcount := hout n A X o R δ h b1 b2 r7 d5
  set m : ℤ := ((edgesT A).card : ℤ) - X.card with hm
  have hiK : (innerStrips A X).card ≤ K := by omega
  have hposc := hrev n A X o R δ h r3 hiK
  obtain ⟨v, φ, w⟩ := hwalk n A X o R δ h r6 d2
  have hth : ∀ i, IsConn A X (v (i + 1), v i) → _ := fun i hi => hthick n A X o R δ h r2 _ (φ i) hi (w.dir i)
  have hcos : ∀ i, ∀ q ∈ crossSet A X (v (i + 1), v i), √3 / 2 < inner ℝ (e (φ i)) (q.2 - q.1) := fun i q hq =>
    (hth i (crossSet_conn hq)).2.1 q hq
  -- the enumeration of the long strips
  set M := (posStrips A X).card with hMdef
  set E : Fin M ≃ posStrips A X := (posStrips A X).equivFin.symm with hE
  have harc : ∀ j : Fin M, _ := fun j => exists_arc h w hcos (E j).2
  choose α i₁ i₂ hα hα1 hα2 hi12 hc1 hc2 hn1 hn2 hall using harc
  set C : ℕ → Finset (Fin M) := fun i => Finset.univ.filter (fun j => (E j).1 ∈ crossSet A X (v (i + 1), v i)) with hC
  have hCmem : ∀ i j, j ∈ C i ↔ (E j).1 ∈ crossSet A X (v (i + 1), v i) := fun i j => by simp [hC]
  have hCsum : ∀ (i : ℕ) (β : Type) [AddCommMonoid β] (f : ℝ² × ℝ² → β),
      ∑ j ∈ C i, f (E j).1 = ∑ q ∈ crossSet A X (v (i + 1), v i), f q := by
    intro i β _ f
    refine Finset.sum_bij (fun j _ => (E j).1) (fun j hj => (hCmem i j).1 hj) ?_ ?_ (fun _ _ => rfl)
    · intro j _ j' _ hjj
      exact E.injective (Subtype.ext hjj)
    · intro q hq
      refine ⟨E.symm ⟨q, crossSet_subset A X _ hq⟩, ?_, ?_⟩
      · rw [hCmem, Equiv.apply_symm_apply]
        exact hq
      · rw [Equiv.apply_symm_apply]
  have hCcard : ∀ i, (C i).card = (crossSet A X (v (i + 1), v i)).card := by
    intro i
    have h1 := hCsum i ℕ (fun _ => 1)
    rwa [← Finset.card_eq_sum_ones, ← Finset.card_eq_sum_ones] at h1
  have hCconn : ∀ i, (C i).Nonempty ↔ IsConn A X (v (i + 1), v i) := by
    intro i
    constructor
    · rintro ⟨j, hj⟩
      exact crossSet_conn ((hCmem i j).1 hj)
    · intro hi
      rw [← Finset.card_pos, hCcard, (hth i hi).2.2]
      exact hi.1.one_le_hopLen
  have hbad : ((Finset.range X.card).filter (fun i => ¬ IsConn A X (v (i + 1), v i))).card ≤ 5 * K₀ := by
    have h1 : ((Finset.range X.card).filter (fun i => ¬ IsConn A X (v (i + 1), v i))).card =
        ((ccwSides X).filter (fun s => ¬ IsConn A X (s.2, s.1))).card := by
      rw [Finset.card_filter, Finset.card_filter]
      exact (sum_sides h w (fun s => if ¬ IsConn A X (s.2, s.1) then 1 else 0)).symm
    rw [h1]
    omega
  have hMK : M ≤ K := by omega
  have hφ0 := w.start
  have hpi := Real.pi_pos
  have hpi4 : Real.pi < 3.15 := Real.pi_lt_d2
  refine ⟨M, m, v, φ, C, α, fun j => φ (i₁ j), fun j => φ (i₂ j), ⟨w.mono_error hR0.le (by linarith), h.cell.2.1,
    h.cell.1.trans (Erdos99Lean.core_subset A), ?_, h.round.diam, ?_, ?_, ?_⟩, ⟨?_, Thick.thick_periodic A X, hMK, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun p hp q hq hpq => lex_sep h.lex p hp q hq hpq
  · intro i
    refine (Finset.card_le_univ _).trans ?_
    rw [Fintype.card_fin]
    exact hMK
  · refine le_trans (Finset.card_le_card ?_) (hbad.trans (by omega))
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    refine Finset.mem_filter.2 ⟨h1, fun hc => ?_⟩
    exact (Finset.card_pos.2 ((hCconn i).2 hc)).ne' h2
  · refine hcount.trans (add_le_add ?_ (by omega))
    rw [Finset.sum_filter, sum_sides h w (fun s => if IsConn A X (s.2, s.1) then hopLen (core A) (s.2, s.1) else 0)]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hi
    · rw [hCcard, (hth i hi).2.2]
    · exact Nat.zero_le _
  · exact Thick.continuous_thick (Finset.card_pos.1 (by have := three_le_diam h.lex h.three_le; omega)) ⟨_, (w.side 0).1⟩
  · have h1 := perimeterThick n A X o R δ h
    rw [hm]
    push_cast
    exact h1
  · intro j
    rw [abs_le]
    constructor <;> linarith [hα1 j, hα2 j, hφ0.1, hφ0.2]
  · intro j
    linarith [(abs_le.1 (hn1 j)).1]
  · intro j
    linarith [(abs_le.1 (hn2 j)).2]
  · intro j
    exact w.mono (hi12 j)
  · intro i hi
    rw [(hth i ((hCconn i).1 hi)).1, ← hCsum i ℝ (fun q => inner ℝ (e (φ i)) (q.2 - q.1))]
    exact Finset.sum_congr rfl fun j _ => inner_dir (hα j) (φ i)
  · intro θ
    obtain ⟨i, hi, k, h1, h2⟩ := hnear n A X o R δ v φ h r5 d4 (w.mono_error hR0.le hε'3) (hbad.trans (by omega)) hiK θ
    exact ⟨i, (hCconn i).2 hi, k, h1, h2⟩
  · intro i j hj
    exact hall j i ((hCmem i j).1 hj)
  · intro i hi j k ha hb
    have hconn := (hCconn i).1 hi
    have hn1' := abs_le.1 (hn1 j)
    obtain ⟨i', e1, e2, e3⟩ := exists_index w i k (by linarith [hα1 j])
    rw [← e1] at ha hb
    have hC₀ : (C₀ : ℝ) / R ≤ ε / 4 := by
      rw [div_le_iff₀ hR0]
      have h1 : (C₀ : ℝ) = C₀ * (4 / ε) * (ε / 4) := by field_simp
      rw [h1, mul_comm (ε / 4)]
      exact mul_le_mul_of_nonneg_right r9 (by positivity)
    have hC₀X : C₀ ≤ 2 * X.card := by
      have h1 := h.card_ge
      have h2 : (C₀ : ℝ) ≤ ((2 * X.card : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast h2
    have hstep : ∀ s, φ (s + C₀) - φ s ≤ ε / 2 := by
      intro s
      have h1 := (abs_le.1 (w.lin s (s + C₀) (by omega) (by omega))).2
      push_cast at h1
      rw [add_sub_cancel_left] at h1
      linarith
    have g1 : i₁ j + C₀ ≤ i' := by
      by_contra hc
      push Not at hc
      have h1 := w.mono hc.le
      have h2 := hstep (i₁ j)
      linarith
    have g2 : i' + C₀ ≤ i₂ j := by
      by_contra hc
      push Not at hc
      have h1 := w.mono hc.le
      have h2 := hstep i'
      linarith
    have h1 := hbetween n A X o R δ ε' v φ h r4 d3 hε'2 hiK w (E j).1 (α j) (i₁ j) i' (i₂ j) (hα j) g1 g2 (hn1 j) (hn2 j) (hc1 j) (hc2 j)
      (by rw [e2, e3]; exact hconn)
    rw [e2, e3] at h1
    exact (hCmem i j).2 h1

end E99Hoop.Corner
