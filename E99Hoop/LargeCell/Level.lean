module

public import E99Hoop.LargeCell.Seq

@[expose] public section

/-!
# E99Hoop, Section 1: a family of disjoint graphs over the height (Lean push HLARGE, piece SPAN)

The finite combinatorics behind `spans`. A strip q of a family is, in the scaled disk, the graph over the heights `a q ≤ x ≤ b q` of a
continuous function `u q` (x = height, `u q x` = position along the axis). `SpLevels` lists what is used: two graphs never meet, all lie in
the disk of radius 1 + ρ, few start or end in the disk of radius 1 - ρ, few cross a height in a short interval. `SpProf`: the net numbers
below a height x are nearly `R · prof x` on both sides.

* `spExact`: the change of the number of graphs to the left of p between two heights;
* `spDown`: a graph p in the middle at height 0 starts at the bottom;
* `spSpan`: some graph goes from the bottom to the top (`spDown` for the family and for its negative).
-/

open scoped Classical

namespace E99Hoop.LargeC

noncomputable section

variable {ι : Type*}

/-- 1 or 0. -/
def spI (P : Prop) : ℝ := if P then 1 else 0

theorem spI_true {P : Prop} (h : P) : spI P = 1 := if_pos h
theorem spI_false {P : Prop} (h : ¬ P) : spI P = 0 := if_neg h
theorem spI_nonneg (P : Prop) : 0 ≤ spI P := by unfold spI; split_ifs <;> norm_num
theorem sum_spI (F : Finset ι) (P : ι → Prop) [DecidablePred P] : ∑ q ∈ F, spI (P q) = ((F.filter P).card : ℝ) := by
  rw [Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun q _ => by by_cases h : P q <;> simp [spI, h]

/-- What is used of a family of strips. -/
structure SpLevels (F : Finset ι) (a b : ι → ℝ) (u : ι → ℝ → ℝ) (R ρ ε C : ℝ) : Prop where
  lt : ∀ q ∈ F, a q < b q
  cont : ∀ q ∈ F, Continuous (u q)
  ne : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → ∀ x, a p ≤ x → x ≤ b p → a q ≤ x → x ≤ b q → u p x ≠ u q x
  norm : ∀ q ∈ F, ∀ x, a q ≤ x → x ≤ b q → u q x ^ 2 + x ^ 2 ≤ (1 + ρ) ^ 2
  innerS : ((F.filter (fun q => u q (a q) ^ 2 + a q ^ 2 ≤ (1 - ρ) ^ 2)).card : ℝ) ≤ ε * R
  innerE : ((F.filter (fun q => u q (b q) ^ 2 + b q ^ 2 ≤ (1 - ρ) ^ 2)).card : ℝ) ≤ ε * R
  few : ∀ x v l, 0 ≤ l → ((F.filter (fun q => a q ≤ x ∧ x ≤ b q ∧ v ≤ u q x ∧ u q x ≤ v + l)).card : ℝ) ≤ C * (l * R + 1)

/-- Starts less ends on the left, not higher than x. -/
def spNetL (F : Finset ι) (a b : ι → ℝ) (u : ι → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ q ∈ F, (spI (u q (a q) < 0 ∧ a q ≤ x) - spI (u q (b q) < 0 ∧ b q ≤ x))

/-- Starts less ends on the right, not higher than x. -/
def spNetR (F : Finset ι) (a b : ι → ℝ) (u : ι → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ q ∈ F, (spI (0 ≤ u q (a q) ∧ a q ≤ x) - spI (0 ≤ u q (b q) ∧ b q ≤ x))

/-- The net numbers are nearly `R · prof x`. -/
def SpProf (F : Finset ι) (a b : ι → ℝ) (u : ι → ℝ → ℝ) (R ε η : ℝ) : Prop :=
  ∀ x, -1 + η ≤ x → x ≤ 0 → |spNetL F a b u x - R * prof x| ≤ ε * R ∧ |spNetR F a b u x - R * prof x| ≤ ε * R

/-- The number of graphs that cross the height x to the left of p. -/
def spLeft (F : Finset ι) (a b : ι → ℝ) (u : ι → ℝ → ℝ) (p : ι) (x : ℝ) : ℝ :=
  ((F.filter (fun q => a q ≤ x ∧ x < b q ∧ u q x < u p x)).card : ℝ)

/-- The graphs that cross the height x. -/
def spC (F : Finset ι) (a b : ι → ℝ) (x : ℝ) : Finset ι := F.filter (fun q => a q ≤ x ∧ x < b q)

theorem prof_ge {x : ℝ} (h0 : -1 ≤ x) (h1 : x ≤ 0) : (1 + x) / 2 ≤ prof x := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlt : √3 < 2 := by nlinarith
  have hgt : 1.7 < √3 := by
    by_contra hc
    push Not at hc
    nlinarith
  unfold prof
  split_ifs with h
  · have : 1 ≤ 2 / √3 := by rw [le_div_iff₀ h3]; linarith
    nlinarith
  · push Not at h
    have h4 : √3 / 2 ≤ √(1 - x ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    have h5 : 2 / √3 = 2 / 3 * √3 := by field_simp; linarith
    rw [h5]
    nlinarith

namespace SpLevels

variable {F : Finset ι} {a b : ι → ℝ} {u : ι → ℝ → ℝ} {R ρ ε C : ℝ}

/-- The family upside down. -/
theorem neg (h : SpLevels F a b u R ρ ε C) :
    SpLevels F (fun q => -b q) (fun q => -a q) (fun q x => -u q (-x)) R ρ ε C where
  lt q hq := neg_lt_neg (h.lt q hq)
  cont q hq := ((h.cont q hq).comp continuous_neg).neg
  ne p hp q hq hpq x h1 h2 h3 h4 he := h.ne p hp q hq hpq (-x) (by linarith) (by linarith) (by linarith) (by linarith) (neg_injective he)
  norm q hq x h1 h2 := by
    have := h.norm q hq (-x) (by linarith) (by linarith)
    simpa using this
  innerS := by simpa using h.innerE
  innerE := by simpa using h.innerS
  few x v l hl := by
    refine le_trans ?_ (h.few (-x) (-(v + l)) l hl)
    exact_mod_cast Finset.card_le_card (fun q hq => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := Finset.mem_filter.1 hq
      refine Finset.mem_filter.2 ⟨h1, ?_, ?_, ?_, ?_⟩ <;> linarith)

/-- Two graphs keep their order. -/
theorem order (h : SpLevels F a b u R ρ ε C) {p q : ι} (hp : p ∈ F) (hq : q ∈ F) (hpq : q ≠ p) {x y : ℝ}
    (hx1 : a p ≤ x) (hx2 : x ≤ b p) (hx3 : a q ≤ x) (hx4 : x ≤ b q) (hy1 : a p ≤ y) (hy2 : y ≤ b p) (hy3 : a q ≤ y) (hy4 : y ≤ b q)
    (hlt : u q x < u p x) : u q y < u p y := by
  by_contra hc
  push Not at hc
  have hcont : ContinuousOn (fun t => u q t - u p t) (Set.uIcc x y) := ((h.cont q hq).sub (h.cont p hp)).continuousOn
  have h0 : (0 : ℝ) ∈ Set.uIcc (u q x - u p x) (u q y - u p y) := Set.mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
  obtain ⟨t, ht, hte⟩ := intermediate_value_uIcc hcont h0
  have ht1 : min x y ≤ t := ht.1
  have ht2 : t ≤ max x y := ht.2
  have : u q t = u p t := by simpa [sub_eq_zero] using hte
  exact h.ne q hq p hp hpq t ((le_min hx3 hy3).trans ht1) (ht2.trans (max_le hx4 hy4)) ((le_min hx1 hy1).trans ht1)
    (ht2.trans (max_le hx2 hy2)) this

theorem order_iff (h : SpLevels F a b u R ρ ε C) {p q : ι} (hp : p ∈ F) (hq : q ∈ F) (hpq : q ≠ p) {x y : ℝ}
    (hx1 : a p ≤ x) (hx2 : x ≤ b p) (hx3 : a q ≤ x) (hx4 : x ≤ b q) (hy1 : a p ≤ y) (hy2 : y ≤ b p) (hy3 : a q ≤ y) (hy4 : y ≤ b q) :
    u q x < u p x ↔ u q y < u p y :=
  ⟨h.order hp hq hpq hx1 hx2 hx3 hx4 hy1 hy2 hy3 hy4, h.order hp hq hpq hy1 hy2 hy3 hy4 hx1 hx2 hx3 hx4⟩

end SpLevels

/-- The bookkeeping for one graph. -/
theorem spI_aux {A B x₁ : ℝ} {l₀ l₁ lA lB sA sB iA iB : Prop} (hAB : A < B) (hx : x₁ ≤ 0)
    (h01 : A ≤ x₁ → 0 ≤ B → (l₀ ↔ l₁)) (hA0 : x₁ < A → A ≤ 0 → 0 ≤ B → (lA ↔ l₀)) (hB1 : A ≤ x₁ → x₁ < B → B ≤ 0 → (lB ↔ l₁))
    (hBA : x₁ < A → B ≤ 0 → (lB ↔ lA)) (hsA : x₁ < A → A ≤ 0 → ¬ iA → (sA ↔ lA)) (hsB : x₁ < B → B ≤ 0 → ¬ iB → (sB ↔ lB)) :
    |(spI (A ≤ 0 ∧ 0 < B ∧ l₀) - spI (A ≤ x₁ ∧ x₁ < B ∧ l₁)) -
      ((spI (sA ∧ A ≤ 0) - spI (sB ∧ B ≤ 0)) - (spI (sA ∧ A ≤ x₁) - spI (sB ∧ B ≤ x₁)))| ≤ spI iA + spI iB := by
  have key : ∀ {P Q i : Prop}, (¬ i → (P ↔ Q)) → |spI P - spI Q| ≤ spI i := by
    intro P Q i hi
    by_cases h : i
    · rw [spI_true h]
      unfold spI
      split_ifs <;> norm_num
    · have := hi h
      simp only [this, sub_self, abs_zero]
      exact spI_nonneg _
  have nA := spI_nonneg iA
  have nB := spI_nonneg iB
  rcases le_or_gt A x₁ with h1 | h1
  · have hA : A ≤ 0 := h1.trans hx
    rcases le_or_gt B x₁ with h2 | h2
    · have hB : B ≤ 0 := h2.trans hx
      simp only [hA, h1, hB, h2, not_lt.2 hB, not_lt.2 h2, and_true, false_and, and_false, sub_self, abs_zero]
      linarith
    · rcases le_or_gt B 0 with h3 | h3
      · have e := key (fun hi => (hsB h2 h3 hi).trans (hB1 h1 h2 h3))
        rw [abs_le] at e ⊢
        simp only [hA, h1, h3, h2, not_lt.2 h3, not_le.2 h2, and_true, true_and, false_and, and_false,
          spI_false not_false]
        constructor <;> linarith
      · have e := h01 h1 h3.le
        simp only [hA, h1, h3, h2, not_le.2 h3, not_le.2 h2, and_true, true_and, and_false, e, sub_self, abs_zero]
        linarith
  · have h2 : x₁ < B := h1.trans hAB
    rcases le_or_gt A 0 with h3 | h3
    · rcases le_or_gt B 0 with h4 | h4
      · have e1 := key (fun hi => hsA h1 h3 hi)
        have e2 := key (fun hi => (hsB h2 h4 hi).trans (hBA h1 h4))
        rw [abs_le] at e1 e2 ⊢
        simp only [h3, h4, not_lt.2 h4, not_le.2 h1, not_le.2 h2, and_true, false_and, and_false,
          spI_false not_false]
        constructor <;> linarith
      · have e1 := key (fun hi => (hsA h1 h3 hi).trans (hA0 h1 h3 h4.le))
        rw [abs_le] at e1 ⊢
        simp only [h3, h4, not_le.2 h4, not_le.2 h1, not_le.2 h2, and_true, true_and, false_and, and_false,
          spI_false not_false]
        constructor <;> linarith
    · have h4 : 0 < B := h3.trans hAB
      simp only [not_le.2 h3, not_le.2 h4, not_le.2 h1, not_le.2 h2, false_and, and_false, sub_self, abs_zero]
      linarith

namespace SpLevels

variable {F : Finset ι} {a b : ι → ℝ} {u : ι → ℝ → ℝ} {R ρ ε C : ℝ}

/-- The number of graphs to the left of p changes from `x₁` to 0 like the net number of starts on the left, when p stays inside. -/
theorem spExact (h : SpLevels F a b u R ρ ε C) {p : ι} (hp : p ∈ F) {x₁ : ℝ} (hx : x₁ ≤ 0) (hap : a p ≤ x₁) (hbp : 0 < b p)
    (hin : ∀ x, x₁ < x → x ≤ 0 → u p x ^ 2 + x ^ 2 < (1 - ρ) ^ 2) :
    |(spLeft F a b u p 0 - spLeft F a b u p x₁) - (spNetL F a b u 0 - spNetL F a b u x₁)| ≤ 2 * (ε * R) := by
  have sgn : ∀ {s t x : ℝ}, t ^ 2 + x ^ 2 < (1 - ρ) ^ 2 → ¬ (s ^ 2 + x ^ 2 ≤ (1 - ρ) ^ 2) → (s < 0 ↔ s < t) := by
    intro s t x h1 h2
    have h3 : t ^ 2 < s ^ 2 := by linarith
    have h4 := sq_lt_sq.1 h3
    constructor
    · intro hs
      rw [abs_of_neg hs] at h4
      linarith [(abs_lt.1 h4).1]
    · intro hs
      by_contra hc
      push Not at hc
      rw [abs_of_nonneg hc] at h4
      linarith [(abs_lt.1 h4).2]
  unfold spLeft spNetL
  rw [← sum_spI, ← sum_spI, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hS := h.innerS
  have hE := h.innerE
  rw [← sum_spI] at hS hE
  refine le_trans (Finset.sum_le_sum (g := fun q => spI (u q (a q) ^ 2 + a q ^ 2 ≤ (1 - ρ) ^ 2) +
    spI (u q (b q) ^ 2 + b q ^ 2 ≤ (1 - ρ) ^ 2)) fun q hq => ?_) (by rw [Finset.sum_add_distrib]; linarith)
  by_cases hpq : q = p
  · subst hpq
    have h1 : a q ≤ 0 := hap.trans hx
    simp only [lt_irrefl, and_false, h1, hap, not_le.2 hbp, not_le.2 (hx.trans_lt hbp), and_true, sub_self, abs_zero]
    exact add_nonneg (spI_nonneg _) (spI_nonneg _)
  · have hab := h.lt q hq
    refine spI_aux (lA := u q (a q) < u p (a q)) (lB := u q (b q) < u p (b q)) hab hx ?_ ?_ ?_ ?_ ?_ ?_
    · intro h1 h2
      exact h.order_iff hp hq hpq (hap.trans hx) hbp.le (h1.trans hx) h2 hap (hx.trans hbp.le) h1 (hx.trans h2)
    · intro h1 h2 h3
      exact h.order_iff hp hq hpq (hap.trans h1.le) (h2.trans hbp.le) le_rfl hab.le (hap.trans hx) hbp.le h2 h3
    · intro h1 h2 h3
      exact h.order_iff hp hq hpq (hap.trans h2.le) (h3.trans hbp.le) hab.le le_rfl hap (hx.trans hbp.le) h1 h2.le
    · intro h1 h2
      exact h.order_iff hp hq hpq (hap.trans (h1.trans hab).le) (h2.trans hbp.le) hab.le le_rfl (hap.trans h1.le)
        ((hab.le.trans h2).trans hbp.le) le_rfl hab.le
    · intro h1 h2 h3
      exact sgn (hin _ h1 h2) h3
    · intro h1 h2 h3
      exact sgn (hin _ h1 h2) h3

/-- The net numbers of both sides count the crossing graphs. -/
theorem card_spC (h : SpLevels F a b u R ρ ε C) (x : ℝ) :
    ((spC F a b x).card : ℝ) = spNetL F a b u x + spNetR F a b u x := by
  unfold spC spNetL spNetR
  rw [← sum_spI, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hab := h.lt q hq
  have aux : ∀ s t : ℝ, spI (s < 0 ∧ t ≤ x) + spI (0 ≤ s ∧ t ≤ x) = spI (t ≤ x) := by
    intro s t
    rcases lt_or_ge s 0 with h1 | h1
    · simp [h1, not_le.2 h1, spI]
    · simp [h1, not_lt.2 h1, spI]
  have e1 := aux (u q (a q)) (a q)
  have e2 := aux (u q (b q)) (b q)
  have e3 : spI (a q ≤ x ∧ x < b q) = spI (a q ≤ x) - spI (b q ≤ x) := by
    rcases le_or_gt (a q) x with h1 | h1
    · rcases le_or_gt (b q) x with h2 | h2
      · simp [h1, h2, not_lt.2 h2, spI]
      · simp [h1, h2, not_le.2 h2, spI]
    · simp [not_le.2 h1, not_le.2 (h1.trans hab), spI]
  linarith

/-- Left, right and p itself. -/
theorem card_split (h : SpLevels F a b u R ρ ε C) {p : ι} (hp : p ∈ F) {x : ℝ} (h1 : a p ≤ x) (h2 : x < b p) :
    ((spC F a b x).card : ℝ) = spLeft F a b u p x + 1 + ((F.filter (fun q => a q ≤ x ∧ x < b q ∧ u p x < u q x)).card : ℝ) := by
  unfold spC spLeft
  have e1 : (1 : ℝ) = ∑ q ∈ F, spI (q = p) := by
    simp [spI, hp]
  rw [e1, ← sum_spI, ← sum_spI, ← sum_spI, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  by_cases hpq : q = p
  · subst hpq
    simp [spI, h1, h2]
  · by_cases h3 : a q ≤ x ∧ x < b q
    · have := h.ne q hq p hp hpq x h3.1 h3.2.le h1 h2.le
      rcases lt_or_gt_of_ne this with h4 | h4
      · simp [spI, hpq, h3.1, h3.2, h4, h4.not_gt]
      · simp [spI, hpq, h3.1, h3.2, h4, h4.not_gt]
    · have h5 : ¬ (a q ≤ x ∧ x < b q ∧ u q x < u p x) := fun h => h3 ⟨h.1, h.2.1⟩
      have h6 : ¬ (a q ≤ x ∧ x < b q ∧ u p x < u q x) := fun h => h3 ⟨h.1, h.2.1⟩
      simp [spI, hpq, h3, h5, h6]

theorem near_circle (h : SpLevels F a b u R ρ ε C) (hρ : 0 ≤ ρ) {p : ι} {x : ℝ} (hn : (1 - ρ) ^ 2 ≤ u p x ^ 2 + x ^ 2) :
    ∃ s, (∀ q ∈ F, a q ≤ x → x ≤ b q → |u q x| ≤ s) ∧ s ≤ |u p x| + 2 * √ρ := by
  refine ⟨√((1 + ρ) ^ 2 - x ^ 2), fun q hq h3 h4 => Real.abs_le_sqrt (by linarith [h.norm q hq x h3 h4]), ?_⟩
  have hge : √((1 - ρ) ^ 2 - x ^ 2) ≤ |u p x| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs : √((1 + ρ) ^ 2 - x ^ 2) ≤ √((1 - ρ) ^ 2 - x ^ 2) + 2 * √ρ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e1 : (1 - ρ) ^ 2 - x ^ 2 ≤ √((1 - ρ) ^ 2 - x ^ 2) ^ 2 := by
      rcases le_total 0 ((1 - ρ) ^ 2 - x ^ 2) with h0 | h0
      · exact (Real.sq_sqrt h0).ge
      · exact h0.trans (sq_nonneg _)
    have e2 := Real.sq_sqrt hρ
    have e3 : 0 ≤ √((1 - ρ) ^ 2 - x ^ 2) * √ρ := by positivity
    nlinarith
  linarith

/-- p's position at a height where it is near the circle, on the left: few graphs are to the left of it. -/
theorem left_few (h : SpLevels F a b u R ρ ε C) (hρ : 0 ≤ ρ) {p : ι} {x : ℝ}
    (hn : (1 - ρ) ^ 2 ≤ u p x ^ 2 + x ^ 2) (hneg : u p x < 0) : spLeft F a b u p x ≤ C * (2 * √ρ * R + 1) := by
  obtain ⟨s, hle, hs⟩ := h.near_circle hρ hn
  rw [abs_of_neg hneg] at hs
  refine le_trans ?_ (h.few x (-s) (2 * √ρ) (by positivity))
  unfold spLeft
  exact_mod_cast Finset.card_le_card (fun q hq => by
    obtain ⟨h3, h4, h5, h6⟩ := Finset.mem_filter.1 hq
    have := (abs_le.1 (hle q h3 h4 h5.le)).1
    exact Finset.mem_filter.2 ⟨h3, h4, h5.le, this, by linarith⟩)

/-- The same on the right. -/
theorem right_few (h : SpLevels F a b u R ρ ε C) (hρ : 0 ≤ ρ) {p : ι} {x : ℝ}
    (hn : (1 - ρ) ^ 2 ≤ u p x ^ 2 + x ^ 2) (hpos : 0 ≤ u p x) :
    ((F.filter (fun q => a q ≤ x ∧ x < b q ∧ u p x < u q x)).card : ℝ) ≤ C * (2 * √ρ * R + 1) := by
  obtain ⟨s, hle, hs⟩ := h.near_circle hρ hn
  rw [abs_of_nonneg hpos] at hs
  refine le_trans ?_ (h.few x (s - 2 * √ρ) (2 * √ρ) (by positivity))
  exact_mod_cast Finset.card_le_card (fun q hq => by
    obtain ⟨h3, h4, h5, h6⟩ := Finset.mem_filter.1 hq
    have := (abs_le.1 (hle q h3 h4 h5.le)).2
    exact Finset.mem_filter.2 ⟨h3, h4, h5.le, by linarith, by linarith⟩)

/-- **Down:** a graph in the middle at the height 0 that starts near the circle starts at the bottom. -/
theorem down (h : SpLevels F a b u R ρ ε C) {η κ : ℝ} (hP : SpProf F a b u R ε η) (hR : 0 < R) (hρ : 0 ≤ ρ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {p : ι} (hp : p ∈ F) (hap : a p ≤ 0) (hbp : 0 < b p) (hs : ¬ u p (a p) ^ 2 + a p ^ 2 ≤ (1 - ρ) ^ 2)
    (hL : |spLeft F a b u p 0 - R * prof 0| ≤ κ) (hsm : κ + 6 * (ε * R) + 1 + C * (2 * √ρ * R + 1) < η / 2 * R) : a p ≤ -1 + η := by
  by_contra hc
  push Not at hc
  push Not at hs
  let K : Set ℝ := Set.Icc (a p) 0 ∩ {x | (1 - ρ) ^ 2 ≤ u p x ^ 2 + x ^ 2}
  have hcu := h.cont p hp
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
  obtain ⟨x₁, hx₁, hmax⟩ := hK.exists_isGreatest ⟨a p, ⟨le_rfl, hap⟩, hs.le⟩
  obtain ⟨⟨hx1, hx2⟩, hx3⟩ := hx₁
  have hx3' : (1 - ρ) ^ 2 ≤ u p x₁ ^ 2 + x₁ ^ 2 := hx3
  have hex := h.spExact hp hx2 hx1 hbp (fun x h1 h2 => by
    by_contra h3
    push Not at h3
    exact absurd (hmax ⟨⟨hx1.trans h1.le, h2⟩, h3⟩) (not_le.2 h1))
  have hx4 : -1 + η ≤ x₁ := hc.le.trans hx1
  obtain ⟨hl0, hr0⟩ := hP 0 (by linarith) le_rfl
  obtain ⟨hl1, hr1⟩ := hP x₁ hx4 hx2
  have hpr : η / 2 * R ≤ R * prof x₁ := by
    have : η / 2 ≤ prof x₁ := le_trans (by linarith) (prof_ge (by linarith) hx2)
    nlinarith
  have hbx : x₁ < b p := hx2.trans_lt hbp
  rw [abs_le] at hex hl0 hl1 hr1 hL
  rcases lt_or_ge (u p x₁) 0 with h5 | h5
  · have := h.left_few hρ hx3' h5
    linarith [hex.1, hex.2, hl0.1, hl0.2, hl1.1, hl1.2, hL.1, hL.2]
  · have e1 := h.card_split hp hx1 hbx
    rw [h.card_spC] at e1
    have := h.right_few hρ hx3' h5
    linarith [hex.1, hex.2, hl0.1, hl0.2, hl1.1, hl1.2, hL.1, hL.2, hr1.1, hr1.2]

end SpLevels

/-- A finite set with an injective function has an element outside `Bad` of any given rank, up to the size of `Bad`. -/
theorem exists_rank {s Bad : Finset ι} {f : ι → ℝ} (hf : Set.InjOn f s) {m : ℕ} (hm : m + Bad.card < s.card) :
    ∃ p ∈ s, p ∉ Bad ∧ m ≤ (s.filter (fun q => f q < f p)).card ∧ (s.filter (fun q => f q < f p)).card ≤ m + Bad.card := by
  let r : ι → ℕ := fun p => (s.filter (fun q => f q < f p)).card
  have hlt : ∀ p ∈ s, ∀ q ∈ s, f p < f q → r p < r q := by
    intro p hp q hq hpq
    refine Finset.card_lt_card ⟨fun t ht => ?_, fun hsub => ?_⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
      exact Finset.mem_filter.2 ⟨h1, h2.trans hpq⟩
    · exact lt_irrefl _ (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨hp, hpq⟩))).2
  have hinj : Set.InjOn r s := by
    intro p hp q hq hpq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (hf hp hq h)) with h | h
    · exact absurd hpq (hlt p hp q hq h).ne
    · exact absurd hpq (hlt q hq p hp h).ne'
  have himg : s.image r = Finset.range s.card := by
    refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) ?_
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hj
      refine Finset.mem_range.2 (Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => ?_⟩)
      exact lt_irrefl _ (Finset.mem_filter.1 (hsub hp)).2
    · rw [Finset.card_range, Finset.card_image_of_injOn hinj]
  by_contra hno
  push Not at hno
  have hsub : Finset.Icc m (m + Bad.card) ⊆ Bad.image r := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    have : j ∈ s.image r := by rw [himg]; exact Finset.mem_range.2 (h2.trans_lt hm)
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 this
    by_contra hpB
    exact absurd h2 (not_le.2 (hno p hp (fun h => hpB (Finset.mem_image_of_mem _ h)) h1))
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Nat.card_Icc] at this
  omega

theorem prof_zero : prof 0 = 2 - 2 / √3 := by
  unfold prof
  rw [if_neg (by norm_num)]
  norm_num

/-- **Some graph goes from the bottom to the top.** -/
theorem spSpan {F : Finset ι} {a b : ι → ℝ} {u : ι → ℝ → ℝ} {R ρ ε C : ℝ} (h : SpLevels F a b u R ρ ε C) {η : ℝ}
    (hP : SpProf F a b u R ε η) (hP' : SpProf F (fun q => -b q) (fun q => -a q) (fun q x => -u q (-x)) R ε η)
    (hR : 0 < R) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hsm : 12 * (ε * R) + 3 + 4 * (C * (2 * ρ * R + 1)) + C * (2 * √ρ * R + 1) < η / 2 * R) :
    ∃ p ∈ F, a p ≤ -1 + η ∧ 1 - η ≤ b p := by
  let N (v : ℝ) : Finset ι := F.filter (fun q => a q ≤ 0 ∧ 0 ≤ b q ∧ v ≤ u q 0 ∧ u q 0 ≤ v + 2 * ρ)
  let I₁ : Finset ι := F.filter (fun q => u q (a q) ^ 2 + a q ^ 2 ≤ (1 - ρ) ^ 2)
  let I₂ : Finset ι := F.filter (fun q => u q (b q) ^ 2 + b q ^ 2 ≤ (1 - ρ) ^ 2)
  let Bad : Finset ι := (I₁ ∪ I₂) ∪ (N (1 - ρ) ∪ N (-1 - ρ))
  have hN : ∀ v, ((N v).card : ℝ) ≤ C * (2 * ρ * R + 1) := fun v => h.few 0 v (2 * ρ) (by linarith)
  have hBad : (Bad.card : ℝ) ≤ 2 * (ε * R) + 2 * (C * (2 * ρ * R + 1)) := by
    have e1 : (Bad.card : ℝ) ≤ (((I₁.card + I₂.card) + ((N (1 - ρ)).card + (N (-1 - ρ)).card) : ℕ) : ℝ) :=
      Nat.cast_le.2 ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)))
    push_cast at e1
    have e2 : (I₁.card : ℝ) ≤ ε * R := h.innerS
    have e3 : (I₂.card : ℝ) ≤ ε * R := h.innerE
    linarith [hN (1 - ρ), hN (-1 - ρ)]
  have hnear : ∀ q ∈ F, a q ≤ 0 → 0 ≤ b q → ¬ u q 0 ^ 2 + 0 ^ 2 ≤ (1 - ρ) ^ 2 → q ∈ Bad := by
    intro q hq h1 h2 h3
    have h4 : u q 0 ^ 2 ≤ (1 + ρ) ^ 2 := by linarith [h.norm q hq 0 h1 h2]
    have h5 : (1 - ρ) ^ 2 < u q 0 ^ 2 := by linarith
    have h7 : |u q 0| ≤ 1 + ρ := abs_le_of_sq_le_sq h4 (by linarith)
    have h8 : 1 - ρ < |u q 0| := by
      by_contra hc
      push Not at hc
      have := sq_abs (u q 0)
      nlinarith [abs_nonneg (u q 0)]
    refine Finset.mem_union_right _ ?_
    rcases le_or_gt 0 (u q 0) with h9 | h9
    · rw [abs_of_nonneg h9] at h7 h8
      exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hq, h1, h2, h8.le, by linarith⟩)
    · rw [abs_of_neg h9] at h7 h8
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hq, h1, h2, by linarith, by linarith⟩)
  have hstart : ∀ q ∈ F, u q (a q) ^ 2 + a q ^ 2 ≤ (1 - ρ) ^ 2 → q ∈ Bad := fun q hq h1 =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hq, h1⟩))
  have hend : ∀ q ∈ F, u q (b q) ^ 2 + b q ^ 2 ≤ (1 - ρ) ^ 2 → q ∈ Bad := fun q hq h1 =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hq, h1⟩))
  have ha0 : ∀ q ∈ F, a q = 0 → q ∈ Bad := by
    intro q hq h1
    by_cases h2 : u q (a q) ^ 2 + a q ^ 2 ≤ (1 - ρ) ^ 2
    · exact hstart q hq h2
    · rw [h1] at h2
      exact hnear q hq h1.le (h1 ▸ (h.lt q hq).le) h2
  have hb0 : ∀ q ∈ F, b q = 0 → q ∈ Bad := by
    intro q hq h1
    by_cases h2 : u q (b q) ^ 2 + b q ^ 2 ≤ (1 - ρ) ^ 2
    · exact hend q hq h2
    · rw [h1] at h2
      exact hnear q hq (h1 ▸ (h.lt q hq).le) h1.ge h2
  have hp0 : 1 / 2 ≤ prof 0 := le_trans (by norm_num) (prof_ge (by norm_num) le_rfl)
  have hpR : 1 / 2 * R ≤ R * prof 0 := by nlinarith
  have hηR : η / 2 * R ≤ 1 / 2 * R := by nlinarith
  have hεR : 0 ≤ ε * R := by positivity
  have hX0 : 0 ≤ C * (2 * ρ * R + 1) := by positivity
  have hX1 : 0 ≤ C * (2 * √ρ * R + 1) := by positivity
  obtain ⟨hl0, hr0⟩ := hP 0 (by linarith) le_rfl
  have hs := h.card_spC 0
  rw [abs_le] at hl0 hr0
  have hm1 := Nat.le_ceil (R * prof 0)
  have hm2 := Nat.ceil_lt_add_one (show 0 ≤ R * prof 0 by linarith)
  have hinj : Set.InjOn (fun q => u q 0) (spC F a b 0 : Set ι) := by
    intro q hq q' hq' he
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hq
    obtain ⟨h1', h2', h3'⟩ := Finset.mem_filter.1 hq'
    by_contra hne
    exact h.ne q h1 q' h1' hne 0 h2 h3.le h2' h3'.le he
  obtain ⟨p, hp, hpB, hr1, hr2⟩ := exists_rank (Bad := Bad) hinj (m := ⌈R * prof 0⌉₊) (by
    have : ((⌈R * prof 0⌉₊ + Bad.card : ℕ) : ℝ) < ((spC F a b 0).card : ℝ) := by
      push_cast
      linarith [hl0.1, hr0.1]
    exact_mod_cast this)
  obtain ⟨hpF, hap, hbp⟩ := Finset.mem_filter.1 hp
  have hap' : a p < 0 := lt_of_le_of_ne hap (fun h1 => hpB (ha0 p hpF h1))
  have hrank : (((spC F a b 0).filter (fun q => u q 0 < u p 0)).card : ℝ) = spLeft F a b u p 0 := by
    unfold spC spLeft
    rw [Finset.filter_filter]
    simp only [and_assoc]
  have hr1' : R * prof 0 ≤ spLeft F a b u p 0 := by
    rw [← hrank]
    exact hm1.trans (by exact_mod_cast hr1)
  have hr2' : spLeft F a b u p 0 ≤ R * prof 0 + 1 + Bad.card := by
    rw [← hrank]
    have : (((spC F a b 0).filter (fun q => u q 0 < u p 0)).card : ℝ) ≤ ((⌈R * prof 0⌉₊ + Bad.card : ℕ) : ℝ) := by exact_mod_cast hr2
    push_cast at this
    linarith
  have hsplit := h.card_split hpF hap hbp
  have hc1 : spLeft F (fun q => -b q) (fun q => -a q) (fun q x => -u q (-x)) p 0 ≤
      ((F.filter (fun q => a q ≤ 0 ∧ 0 < b q ∧ u p 0 < u q 0)).card : ℝ) + Bad.card := by
    unfold spLeft
    exact_mod_cast (Finset.card_le_card (fun q hq => by
      obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.1 hq
      simp only [neg_zero] at h2 h3 h4
      by_cases h5 : b q = 0
      · exact Finset.mem_union_right _ (hb0 q h1 h5)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, by linarith, lt_of_le_of_ne (by linarith) (Ne.symm h5), by linarith⟩))).trans
      (Finset.card_union_le _ _)
  have hc2 : ((F.filter (fun q => a q ≤ 0 ∧ 0 < b q ∧ u p 0 < u q 0)).card : ℝ) ≤
      spLeft F (fun q => -b q) (fun q => -a q) (fun q x => -u q (-x)) p 0 + Bad.card := by
    unfold spLeft
    exact_mod_cast (Finset.card_le_card (fun q hq => by
      obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.1 hq
      by_cases h5 : a q = 0
      · exact Finset.mem_union_right _ (ha0 q h1 h5)
      · have h6 : a q < 0 := lt_of_le_of_ne h2 h5
        refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, by linarith, by linarith, ?_⟩)
        simp only [neg_zero]
        linarith)).trans (Finset.card_union_le _ _)
  refine ⟨p, hpF, ?_, ?_⟩
  · refine h.down (κ := 6 * (ε * R) + 2 + 4 * (C * (2 * ρ * R + 1))) hP hR hρ hη0 hη1 hpF hap hbp (fun h1 => hpB (hstart p hpF h1)) ?_ (by linarith)
    rw [abs_le]
    constructor <;> linarith
  · have := h.neg.down (κ := 6 * (ε * R) + 2 + 4 * (C * (2 * ρ * R + 1))) hP' hR hρ hη0 hη1 hpF (by linarith) (by linarith) ?_ ?_ (by linarith)
    · linarith
    · intro h1
      refine hpB (hend p hpF ?_)
      simpa using h1
    · rw [abs_le]
      constructor <;> linarith [hl0.1, hl0.2, hr0.1, hr0.2]

end

end E99Hoop.LargeC
