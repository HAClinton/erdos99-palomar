module

public import E99Hoop.Exchange.WindowJoin

@[expose] public section

/-!
# The exchange: counting the cells of directions (helper L of Lean push HEXCH)

`theorem cellCount : CellCount`, the statement of `Exchange/WindowJoin.lean`. Only the measure of the line is used.

* `Cells.card_le`: `Q` cells of length `λ = 2π/Q`; the measure of the union of a set `J` of cells is `λ |J|`.
* `Cells.sum_r_le`: disjoint windows in `(0, 2π)` have lengths of sum at most `2π`.
* `Cells.few`: a cell neither off the windows nor well inside one lies in one of `6M` intervals of length `2h r l + 2λ`, so there are few.
* `Cells.far_sum`: the integral over the cells off the windows is at most the integral over one round of `F` cut off to the set `Z` off the open windows.
-/

open scoped EuclideanGeometry Topology
open Real MeasureTheory Filter

namespace E99Hoop.Exchange

noncomputable section

namespace Cells

/-- The cell `q` of length `lam` in the round that starts at `a`. -/
def cell (a lam : ℝ) (q : ℕ) : Set ℝ := Set.Ioc (a + q * lam) (a + (q + 1) * lam)

theorem cell_disj (a lam : ℝ) (hl : 0 < lam) : Pairwise (Function.onFun Disjoint (cell a lam)) := by
  have key : ∀ p q : ℕ, p < q → Disjoint (cell a lam p) (cell a lam q) := by
    intro p q hpq
    rw [Set.disjoint_left]
    rintro z ⟨_, h1⟩ ⟨h2, _⟩
    have h3 : (p : ℝ) + 1 ≤ q := by exact_mod_cast hpq
    have h4 := mul_le_mul_of_nonneg_right h3 hl.le
    linarith
  intro p q hpq
  rcases lt_or_gt_of_ne hpq with h | h
  · exact key p q h
  · exact (key q p h).symm

theorem cell_meas (a lam : ℝ) (q : ℕ) : MeasurableSet (cell a lam q) := measurableSet_Ioc

theorem cell_vol (a lam : ℝ) (q : ℕ) : volume (cell a lam q) = ENNReal.ofReal lam := by
  rw [cell, Real.volume_Ioc]
  congr 1
  ring

theorem cell_sub (a lam : ℝ) (hl : 0 < lam) (Q : ℕ) (hQ : (Q : ℝ) * lam = 2 * π) (q : ℕ) (hq : q < Q) : cell a lam q ⊆ Set.Ioc a (a + 2 * π) := by
  rintro z ⟨h1, h2⟩
  have h3 : (q : ℝ) + 1 ≤ Q := by exact_mod_cast hq
  have h4 := mul_le_mul_of_nonneg_right h3 hl.le
  have h5 : 0 ≤ (q : ℝ) * lam := by positivity
  exact ⟨by linarith, by linarith⟩

/-- Cells that lie in a set `U` are at most as many as its measure allows. -/
theorem card_le (a lam : ℝ) (hl : 0 < lam) (J : Finset ℕ) (U : Set ℝ) (hJ : ∀ q ∈ J, cell a lam q ⊆ U) : ENNReal.ofReal (lam * (J.card : ℝ)) ≤ volume U := by
  have h1 : volume (⋃ q ∈ J, cell a lam q) = ∑ q ∈ J, volume (cell a lam q) :=
    measure_biUnion_finset (fun p _ q _ hpq => cell_disj a lam hl hpq) fun q _ => cell_meas a lam q
  have h2 : ∑ q ∈ J, volume (cell a lam q) = ENNReal.ofReal (lam * (J.card : ℝ)) := by
    rw [Finset.sum_congr rfl fun q _ => cell_vol a lam q, Finset.sum_const, nsmul_eq_mul, mul_comm lam, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  rw [← h2, ← h1]
  exact measure_mono (Set.iUnion₂_subset hJ)

/-- Disjoint windows inside `(0, 2π)` have lengths of sum at most `2π`. -/
theorem sum_r_le {M : ℕ} (x r : Fin M → ℝ) (hr : ∀ l, 0 < r l ∧ 0 < x l - r l / 2 ∧ x l + r l / 2 < 2 * π)
    (hd : Pairwise fun l l' => Disjoint (Set.Icc (x l - r l / 2) (x l + r l / 2)) (Set.Icc (x l' - r l' / 2) (x l' + r l' / 2))) : ∑ l, r l ≤ 2 * π := by
  have h1 : volume (⋃ l, Set.Icc (x l - r l / 2) (x l + r l / 2)) = ∑' l, volume (Set.Icc (x l - r l / 2) (x l + r l / 2)) :=
    measure_iUnion hd fun l => measurableSet_Icc
  have h2 : volume (⋃ l, Set.Icc (x l - r l / 2) (x l + r l / 2)) ≤ volume (Set.Icc 0 (2 * π)) := by
    refine measure_mono (Set.iUnion_subset fun l z hz => ?_)
    have := hr l
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  rw [h1, tsum_fintype, Real.volume_Icc, sub_zero] at h2
  have h3 : ∑ l, volume (Set.Icc (x l - r l / 2) (x l + r l / 2)) = ENNReal.ofReal (∑ l, r l) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun l _ => (hr l).1.le]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Real.volume_Icc]
    congr 1
    ring
  rw [h3] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

/-- The two strips at the ends of the window `l`, in the round `m` (−1, 0 or 1). -/
def strips (h lam c r : ℝ) : Set ℝ := Set.Icc (c + r / 2 - 2 * h * r - lam) (c + r / 2 + lam) ∪ Set.Icc (c - r / 2 - lam) (c - r / 2 + 2 * h * r + lam)

theorem strips_vol (h lam c r : ℝ) (hh : 0 ≤ h) (hl : 0 ≤ lam) (hr : 0 ≤ r) : volume (strips h lam c r) ≤ ENNReal.ofReal (4 * h * r + 4 * lam) := by
  refine (measure_union_le _ _).trans ?_
  have h1 : 0 ≤ h * r := mul_nonneg hh hr
  rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The rounds that occur. -/
def rounds : Finset ℤ := {-1, 0, 1}

/-- A cell neither off the windows nor well inside one lies in the strips at the ends of a window. -/
theorem bad_sub {M : ℕ} (x r : Fin M → ℝ) (h a : ℝ) (hr : ∀ l, 0 < r l ∧ 0 < x l - r l / 2 ∧ x l + r l / 2 < 2 * π)
    (ha : 0 ≤ a) (ha' : a ≤ 2 * π) (Q : ℕ) (hQ : 0 < Q) (q : ℕ) (hq : q < Q) (h1 : ¬ farCell a Q x r q) (h2 : ¬ nearCell h a Q x r q) :
    cell a (2 * π / Q) q ⊆ ⋃ l : Fin M, ⋃ m ∈ rounds, strips h (2 * π / Q) (π / 2 + x l + 2 * π * m) (r l) := by
  have hpi := Real.pi_pos
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hl : 0 < 2 * π / Q := by positivity
  have hQl : (Q : ℝ) * (2 * π / Q) = 2 * π := by field_simp
  have h5 : 0 ≤ (q : ℝ) * (2 * π / Q) := by positivity
  have h3 : (q : ℝ) + 1 ≤ Q := by exact_mod_cast hq
  have h4 := mul_le_mul_of_nonneg_right h3 hl.le
  unfold farCell at h1
  unfold nearCell at h2
  push Not at h1 h2
  obtain ⟨y, hy1, hy2, l, m, hy⟩ := h1
  obtain ⟨y', hy1', hy2', hy'⟩ := h2 l m
  generalize hlam : 2 * π / (Q : ℝ) = lam at *
  have hrl := hr l
  rw [abs_lt] at hy
  have hm : m ∈ rounds := by
    have e1 : (-2 : ℝ) < m := by
      by_contra hc
      have : 2 * π * (m : ℝ) ≤ 2 * π * (-2) := mul_le_mul_of_nonneg_left (not_lt.1 hc) (by positivity)
      linarith [hy.2]
    have e2 : (m : ℝ) < 2 := by
      by_contra hc
      have : 2 * π * 2 ≤ 2 * π * (m : ℝ) := mul_le_mul_of_nonneg_left (not_lt.1 hc) (by positivity)
      linarith [hy.1]
    have e3 : -2 < m := by exact_mod_cast e1
    have e4 : m < 2 := by exact_mod_cast e2
    simp only [rounds, Finset.mem_insert, Finset.mem_singleton]
    omega
  rintro z ⟨hz1, hz2⟩
  refine Set.mem_iUnion.2 ⟨l, Set.mem_iUnion₂.2 ⟨m, hm, ?_⟩⟩
  have e5 : (q + 1 : ℝ) * lam = q * lam + lam := by ring
  have e6 : r l * (1 / 2 - 2 * h) = r l / 2 - 2 * h * r l := by ring
  rw [e6] at hy'
  rcases lt_abs.1 hy' with h6 | h6
  · exact Or.inl ⟨by linarith, by linarith [hy.2]⟩
  · exact Or.inr ⟨by linarith [hy.1], by linarith⟩

/-- **Few cells are neither off the windows nor well inside one.** -/
theorem few {M : ℕ} (x r : Fin M → ℝ) (h a : ℝ) (hh : 0 < h) (hr : ∀ l, 0 < r l ∧ 0 < x l - r l / 2 ∧ x l + r l / 2 < 2 * π)
    (hd : Pairwise fun l l' => Disjoint (Set.Icc (x l - r l / 2) (x l + r l / 2)) (Set.Icc (x l' - r l' / 2) (x l' + r l' / 2)))
    (ha : 0 ≤ a) (ha' : a ≤ 2 * π) (Q : ℕ) (hQ : 0 < Q) (J : Finset ℕ) (hJ : ∀ q ∈ J, q < Q ∧ ¬ farCell a Q x r q ∧ ¬ nearCell h a Q x r q) :
    2 * π / Q * (J.card : ℝ) ≤ 24 * π * h + 12 * M * (2 * π / Q) := by
  have hpi := Real.pi_pos
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hl : 0 < 2 * π / Q := by positivity
  have h1 := card_le a (2 * π / Q) hl J _ fun q hq => bad_sub x r h a hr ha ha' Q hQ q (hJ q hq).1 (hJ q hq).2.1 (hJ q hq).2.2
  have hnn : ∀ l, 0 ≤ 4 * h * r l + 4 * (2 * π / Q) := fun l => by
    have := mul_pos hh (hr l).1
    linarith
  have h2 : volume (⋃ l : Fin M, ⋃ m ∈ rounds, strips h (2 * π / Q) (π / 2 + x l + 2 * π * m) (r l)) ≤
      ENNReal.ofReal (∑ l : Fin M, 3 * (4 * h * r l + 4 * (2 * π / Q))) := by
    refine (measure_iUnion_le _).trans ?_
    rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun l _ => mul_nonneg (by norm_num) (hnn l)]
    refine Finset.sum_le_sum fun l _ => ?_
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun m _ => strips_vol h (2 * π / Q) _ (r l) hh.le hl.le (hr l).1.le).trans ?_
    have hc : rounds.card = 3 := by decide
    rw [Finset.sum_const, hc, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num)]
    simp
  have h3 : 0 ≤ ∑ l : Fin M, 3 * (4 * h * r l + 4 * (2 * π / Q)) := Finset.sum_nonneg fun l _ => mul_nonneg (by norm_num) (hnn l)
  have h4 := (ENNReal.ofReal_le_ofReal_iff h3).1 (h1.trans h2)
  have h5 : ∑ l : Fin M, 3 * (4 * h * r l + 4 * (2 * π / Q)) = 12 * h * ∑ l, r l + 12 * M * (2 * π / Q) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h6 : 12 * h * ∑ l, r l ≤ 12 * h * (2 * π) := mul_le_mul_of_nonneg_left (sum_r_le x r hr hd) (by positivity)
  rw [h5] at h4
  linarith

/-- The directions off the open windows, in all rounds. -/
def off {M : ℕ} (x r : Fin M → ℝ) : Set ℝ := {t | ∀ (l : Fin M) (m : ℤ), r l / 2 ≤ |t - x l - 2 * π * m|}

theorem off_meas {M : ℕ} (x r : Fin M → ℝ) : MeasurableSet (off x r) := by
  have h : off x r = ⋂ (l : Fin M), ⋂ (m : ℤ), {t | r l / 2 ≤ |t - x l - 2 * π * m|} := by
    ext t
    simp [off]
  rw [h]
  exact (isClosed_iInter fun l => isClosed_iInter fun m => isClosed_le continuous_const (by fun_prop)).measurableSet

theorem off_add {M : ℕ} (x r : Fin M → ℝ) (t : ℝ) : t + 2 * π ∈ off x r ↔ t ∈ off x r := by
  constructor
  · intro h l m
    have := h l (m + 1)
    push_cast at this
    rwa [show t + 2 * π - x l - 2 * π * (m + 1) = t - x l - 2 * π * m by ring] at this
  · intro h l m
    have := h l (m - 1)
    push_cast at this
    rwa [show t - x l - 2 * π * (m - 1) = t + 2 * π - x l - 2 * π * m by ring] at this

theorem integrableOn_of_bdd (F : ℝ → ℝ) (hF : Measurable F) (h01 : ∀ t, 0 ≤ F t ∧ F t ≤ 1) (S : Set ℝ) (hS : volume S ≠ ⊤) : IntegrableOn F S := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hS⟩
  refine Integrable.of_bound hF.aestronglyMeasurable 1 (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h01 t).1]
  exact (h01 t).2

/-- The cells off the windows: their integral is at most the one over the round of `F` cut off to `off x r`. -/
theorem far_sum {M : ℕ} (x r : Fin M → ℝ) (a : ℝ) (Q : ℕ) (hQ : 0 < Q) (F : ℝ → ℝ) (hF : Measurable F) (hp : Function.Periodic F (2 * π))
    (h01 : ∀ t, 0 ≤ F t ∧ F t ≤ 1) (J : Finset ℕ) (hJ : ∀ q ∈ J, q < Q ∧ farCell a Q x r q) :
    ∑ q ∈ J, ∫ y in Set.Ioc (a + q * (2 * π / Q)) (a + (q + 1) * (2 * π / Q)), F (y - π / 2) ≤ ∫ t in turn, (off x r).indicator F t := by
  have hpi := Real.pi_pos
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hl : 0 < 2 * π / Q := by positivity
  have hQl : (Q : ℝ) * (2 * π / Q) = 2 * π := by field_simp
  set G : ℝ → ℝ := (off x r).indicator F with hG
  have hGm : Measurable G := hF.indicator (off_meas x r)
  have hG01 : ∀ t, 0 ≤ G t ∧ G t ≤ 1 := by
    intro t
    by_cases ht : t ∈ off x r
    · rw [hG, Set.indicator_of_mem ht]
      exact h01 t
    · rw [hG, Set.indicator_of_notMem ht]
      exact ⟨le_rfl, zero_le_one⟩
  have hGp : Function.Periodic G (2 * π) := by
    intro t
    by_cases ht : t ∈ off x r
    · rw [hG, Set.indicator_of_mem ht, Set.indicator_of_mem ((off_add x r t).2 ht), hp t]
    · rw [hG, Set.indicator_of_notMem ht, Set.indicator_of_notMem fun h => ht ((off_add x r t).1 h)]
  have hsm : Measurable fun y : ℝ => G (y - π / 2) := hGm.comp (measurable_id.sub_const _)
  have hint : IntegrableOn (fun y => G (y - π / 2)) (Set.Ioc a (a + 2 * π)) :=
    integrableOn_of_bdd _ hsm (fun t => hG01 _) _ (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have h1 : ∑ q ∈ J, ∫ y in Set.Ioc (a + q * (2 * π / Q)) (a + (q + 1) * (2 * π / Q)), F (y - π / 2) = ∑ q ∈ J, ∫ y in cell a (2 * π / Q) q, G (y - π / 2) := by
    refine Finset.sum_congr rfl fun q hq => setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    have hy' : y - π / 2 ∈ off x r := (hJ q hq).2 y hy.1.le hy.2
    show F (y - π / 2) = G (y - π / 2)
    rw [hG, Set.indicator_of_mem hy']
  have hsub : ∀ q ∈ J, cell a (2 * π / Q) q ⊆ Set.Ioc a (a + 2 * π) := fun q hq => cell_sub a _ hl Q hQl q (hJ q hq).1
  have h2 : ∑ q ∈ J, ∫ y in cell a (2 * π / Q) q, G (y - π / 2) = ∫ y in ⋃ q ∈ J, cell a (2 * π / Q) q, G (y - π / 2) :=
    (integral_biUnion_finset J (fun q _ => cell_meas a _ q) (fun p _ q _ hpq => cell_disj a _ hl hpq) fun q hq => hint.mono_set (hsub q hq)).symm
  have h3 : ∫ y in ⋃ q ∈ J, cell a (2 * π / Q) q, G (y - π / 2) ≤ ∫ y in Set.Ioc a (a + 2 * π), G (y - π / 2) :=
    setIntegral_mono_set hint (Eventually.of_forall fun y => (hG01 _).1) (Set.iUnion₂_subset hsub).eventuallySubset
  have h4 : ∫ y in Set.Ioc a (a + 2 * π), G (y - π / 2) = ∫ t in turn, G t := by
    rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_sub_right (fun t => G t) (π / 2),
      show a + 2 * π - π / 2 = (a - π / 2) + 2 * π by ring, hGp.intervalIntegral_add_eq (a - π / 2) 0, zero_add,
      intervalIntegral.integral_of_le (by positivity)]
  rw [h1, h2, ← h4]
  exact h3

/-- Off the open windows, what `S` keeps has little measure. -/
theorem off_S {M : ℕ} (x r : Fin M → ℝ) (S : Set ℝ) : volume (S ∩ off x r) ≤ volume (S \ ⋃ l, Set.Icc (x l - r l / 2) (x l + r l / 2)) := by
  have hfin : (⋃ l : Fin M, ({x l - r l / 2, x l + r l / 2} : Set ℝ)).Finite := Set.finite_iUnion fun l => (Set.finite_singleton _).insert _
  have hsub : S ∩ off x r ⊆ (S \ ⋃ l, Set.Icc (x l - r l / 2) (x l + r l / 2)) ∪ ⋃ l : Fin M, ({x l - r l / 2, x l + r l / 2} : Set ℝ) := by
    rintro t ⟨hS, ht⟩
    by_cases hU : t ∈ ⋃ l, Set.Icc (x l - r l / 2) (x l + r l / 2)
    · right
      obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hU
      refine Set.mem_iUnion.2 ⟨l, ?_⟩
      have h1 := ht l 0
      rw [Int.cast_zero, mul_zero, sub_zero] at h1
      rcases le_abs.1 h1 with h2 | h2
      · exact Or.inr (le_antisymm hl.2 (by linarith))
      · exact Or.inl (le_antisymm (by linarith) hl.1)
    · exact Or.inl ⟨hS, hU⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [hfin.measure_zero volume, add_zero]

/-- The round of `F` cut off to `off x r` against the integral off `S`. -/
theorem round_le {M : ℕ} (x r : Fin M → ℝ) (F : ℝ → ℝ) (hF : Measurable F) (h01 : ∀ t, 0 ≤ F t ∧ F t ≤ 1) (S : Set ℝ) (hS : MeasurableSet S) (hSt : S ⊆ turn)
    (ε : ℝ) (hε : 0 < ε) (hvol : volume (S \ ⋃ l, Set.Icc (x l - r l / 2) (x l + r l / 2)) ≤ ENNReal.ofReal ε) :
    ∫ t in turn, (off x r).indicator F t ≤ (∫ t in turn \ S, F t) + ε := by
  have htop : volume turn ≠ ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hFt : IntegrableOn F turn := integrableOn_of_bdd F hF h01 _ htop
  have hGt : IntegrableOn ((off x r).indicator F) turn := hFt.indicator (off_meas x r)
  have h1 : ∫ t in turn, (off x r).indicator F t = (∫ t in S, (off x r).indicator F t) + ∫ t in turn \ S, (off x r).indicator F t := by
    have := integral_inter_add_sdiff (f := (off x r).indicator F) hS hGt
    rw [Set.inter_eq_self_of_subset_right hSt] at this
    exact this.symm
  have h2 : ∫ t in turn \ S, (off x r).indicator F t ≤ ∫ t in turn \ S, F t := by
    refine setIntegral_mono (hGt.mono_set Set.sdiff_subset) (hFt.mono_set Set.sdiff_subset) fun t => ?_
    exact Set.indicator_le_self' (fun _ _ => (h01 t).1) t
  have h3 : ∫ t in S, (off x r).indicator F t ≤ ε := by
    have hle : volume (S ∩ off x r) ≤ ENNReal.ofReal ε := (off_S x r S).trans hvol
    have hne : volume (S ∩ off x r) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    rw [setIntegral_indicator (off_meas x r)]
    calc ∫ t in S ∩ off x r, F t ≤ ∫ _ in S ∩ off x r, (1 : ℝ) :=
          setIntegral_mono (integrableOn_of_bdd F hF h01 _ hne) (integrableOn_const hne) fun t => (h01 t).2
      _ = volume.real (S ∩ off x r) := by simp
      _ ≤ ε := ENNReal.toReal_le_of_le_ofReal hε.le hle
  rw [h1]
  linarith

end Cells

/-- **Counting cells.** At most the share `200 h + ε` of the round lies in cells that are neither off the windows nor well inside one; and the integral of `F` over
the cells off the windows is at most the one off `S`, up to `ε`. -/
theorem cellCount : CellCount := by
  classical
  intro M x r h hh _ hr hd ε hε
  have hpi := Real.pi_pos
  refine ⟨⌈2 * π * (12 * M + 1) / ε⌉₊, fun Q hQ hQ0 a ha ha' => ⟨?_, ?_⟩⟩
  · have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ0
    have h1 := Cells.few x r h a hh hr hd ha ha' Q hQ0 _ fun q hq => ⟨Finset.mem_range.1 (Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2⟩
    refine h1.trans ?_
    have h2 : 2 * π * (12 * M + 1) / ε ≤ Q := (Nat.le_ceil _).trans (by exact_mod_cast hQ)
    rw [div_le_iff₀ hε] at h2
    have h3 : 12 * (M : ℝ) * (2 * π / Q) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ hQ']
      linarith
    have h4 : 24 * π * h ≤ 200 * h := mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) hh.le
    linarith
  · intro F hF hp h01 S hS hSt hvol
    exact (Cells.far_sum x r a Q hQ0 F hF hp h01 _ fun q hq => ⟨Finset.mem_range.1 (Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2⟩).trans
      (Cells.round_le x r F hF h01 S hS hSt ε hε hvol)

end

end E99Hoop.Exchange
