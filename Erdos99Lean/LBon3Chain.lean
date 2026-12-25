module

public import Erdos99Lean.LBon3Wirt

@[expose] public section

/-!
# Lean push LBON3: Wirtinger's inequality along a chain of zeros (milestone 4, the sum over the gaps)

Rows proposed (the registry holds the reviewed verdict): none. A step toward `BonnesenRCentred`
(`LBon3Core.lean`); it moves no registry row.

Plain-word statements:

* **`wirtinger_chain`**: let `g` be continuous on `ℝ`, with derivative `g'` off a countable set, `g'` and `g'²`
  interval integrable on `[a, b]`, `g(a) = g(b) = 0`; let `Z` be a finite set of zeros of `g` such that every
  closed interval `[x, x + π]` inside `[a, b]` contains a point of `Z`. Then `∫_a^b g² ≤ ∫_a^b g'²`. Proof: by
  induction on the number of points of `Z` strictly inside `(a, b)`; if `b − a ≤ π` this is `wirtinger_zero_ends`;
  otherwise the least point `z` of `Z` in `(a, b)` has `z ≤ a + π` (else `[x, x + π]` with `a < x`, `x + π < z`
  would hold a smaller point), and `[a, b]` splits at `z`.

Credits: classical (the gap argument of the support-function proof of Bonnesen's inequality).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Erdos99Lean

open Classical in
theorem wirtinger_chain {g g' : ℝ → ℝ} {s : Set ℝ} (hs : s.Countable) (hc : Continuous g)
    (hd : ∀ x ∉ s, HasDerivAt g (g' x) x) (Z : Finset ℝ) (hZ : ∀ z ∈ Z, g z = 0) :
    ∀ (n : ℕ) (a b : ℝ), (Z.filter (fun z => a < z ∧ z < b)).card = n → a ≤ b →
      IntervalIntegrable g' MeasureTheory.volume a b →
      IntervalIntegrable (fun x => g' x ^ 2) MeasureTheory.volume a b →
      g a = 0 → g b = 0 →
      (∀ x, a ≤ x → x + Real.pi ≤ b → ∃ z ∈ Z, x ≤ z ∧ z ≤ x + Real.pi) →
      ∫ x in a..b, g x ^ 2 ≤ ∫ x in a..b, g' x ^ 2 := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih a b hn hab hi1 hi2 ha hb hgap
  by_cases hπ : b - a ≤ Real.pi
  · exact wirtinger_zero_ends hab hπ hs hc.continuousOn (fun x hx => hd x hx.2) hi1 hi2 ha hb
  push_neg at hπ
  set Z' := Z.filter (fun z => a < z ∧ z < b) with hZ'
  have hne : Z'.Nonempty := by
    obtain ⟨z, hz, h1, h2⟩ := hgap (a + (b - a - Real.pi) / 2) (by linarith) (by linarith)
    exact ⟨z, Finset.mem_filter.2 ⟨hz, by linarith, by linarith⟩⟩
  set z := Z'.min' hne with hzdef
  have hzZ' : z ∈ Z' := Finset.min'_mem _ _
  obtain ⟨hzZ, hza, hzb⟩ := Finset.mem_filter.1 hzZ'
  have hzπ : z ≤ a + Real.pi := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨w, hw, h1, h2⟩ := hgap (a + (z - a - Real.pi) / 2) (by linarith) (by linarith)
    have hwZ' : w ∈ Z' := Finset.mem_filter.2 ⟨hw, by linarith, by linarith⟩
    have := Finset.min'_le Z' w hwZ'
    linarith
  have hsub1 : Set.uIcc a z ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le hza.le]
    exact Set.Icc_subset_Icc le_rfl hzb.le
  have hsub2 : Set.uIcc z b ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le hzb.le]
    exact Set.Icc_subset_Icc hza.le le_rfl
  have hleft := wirtinger_zero_ends hza.le (by linarith) hs hc.continuousOn (fun x hx => hd x hx.2)
    (hi1.mono_set hsub1) (hi2.mono_set hsub1) ha (hZ z hzZ)
  have hcard : (Z.filter (fun w => z < w ∧ w < b)).card < n := by
    rw [← hn]
    apply Finset.card_lt_card
    refine ⟨?_, ?_⟩
    · intro w hw
      obtain ⟨hwZ, h1, h2⟩ := Finset.mem_filter.1 hw
      exact Finset.mem_filter.2 ⟨hwZ, by linarith, h2⟩
    · intro hsub
      have h := Finset.mem_filter.1 (hsub hzZ')
      exact lt_irrefl z h.2.1
  have hright := ih _ hcard z b rfl hzb.le (hi1.mono_set hsub2) (hi2.mono_set hsub2) (hZ z hzZ) hb
    (fun x hx1 hx2 => hgap x (by linarith) hx2)
  have hg2 : ∀ p q : ℝ, IntervalIntegrable (fun x => g x ^ 2) MeasureTheory.volume p q :=
    fun p q => (hc.pow 2).intervalIntegrable p q
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg2 a z) (hg2 z b),
    ← intervalIntegral.integral_add_adjacent_intervals (hi2.mono_set hsub1) (hi2.mono_set hsub2)]
  linarith

end Erdos99Lean
