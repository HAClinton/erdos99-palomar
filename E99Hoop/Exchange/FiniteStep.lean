module

public import E99Hoop.Exchange.RimBound
public import E99Hoop.Exchange.WindowAt
public import E99Hoop.Exchange.RimWindow
public import E99Hoop.Exchange.DTile

@[expose] public section

/-!
# The exchange at one hoop (5.5 and 5.6 of the text; Lean push HEXCH)

`exists_finite`: finitely many disjoint kept windows (`WindowStep`), flat walls over the lattice `unitLattice θ 0` on the cells of directions off the windows, nothing on the few cells between. For a
large optimum the excess is at most the cost of the cells plus the costs of the windows.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop.Exchange

noncomputable section

theorem WindowStep.mono {A : Finset ℝ²} {o : ℝ²} {x ρ h S S' θ c : ℝ} (H : WindowStep A o x ρ h S θ c) (hS : S ≤ S') : WindowStep A o x ρ h S' θ c := by
  obtain ⟨t, H⟩ := H
  refine ⟨t, fun o₀ d h1 h2 => ?_⟩
  obtain ⟨K, Kb, G, k1, k2, k3, k4⟩ := H o₀ d h1 h2
  exact ⟨K, Kb, G, k1, k2, fun p hp => ⟨(k3 p hp).1.trans (by linarith), (k3 p hp).2⟩, k4⟩

/-- Disjoint windows in `(0, 2π)` are apart modulo a full turn. -/
theorem windows_apart {x x' r r' : ℝ} (hr : 0 < r ∧ 0 < x - r / 2 ∧ x + r / 2 < 2 * π) (hr' : 0 < r' ∧ 0 < x' - r' / 2 ∧ x' + r' / 2 < 2 * π)
    (hd : Disjoint (Set.Icc (x - r / 2) (x + r / 2)) (Set.Icc (x' - r' / 2) (x' + r' / 2))) (m : ℤ) : (r + r') / 2 ≤ |x - x' - 2 * π * m| := by
  have hpi := Real.pi_pos
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨h1', h2', h3'⟩ := hr'
  rcases lt_trichotomy m 0 with hm | hm | hm
  · have h4 : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
    refine le_trans ?_ (le_abs_self _)
    nlinarith
  · rw [hm, Int.cast_zero, mul_zero, sub_zero]
    by_contra h4
    rw [not_le, abs_lt] at h4
    exact Set.disjoint_left.1 hd (show max (x - r / 2) (x' - r' / 2) ∈ Set.Icc _ _ from ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩)
      ⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩
  · have h4 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    refine le_trans ?_ (neg_le_abs _)
    nlinarith

open Classical in
/-- **The exchange at one hoop.** -/
theorem exists_finite {N : ℕ} {B S h η β : ℝ} (hN : 4 ≤ N) (hB : 0 ≤ B) (hS : 0 ≤ S) (hh : 0 < h) (hh8 : h ≤ 1 / 8) (hη : 0 < η) (hη1 : η ≤ 1 / 8)
    (hβ : 0 < β) {M : ℕ} (x r : Fin M → ℝ) (hr : ∀ l, 0 < r l ∧ 0 < x l - r l / 2 ∧ x l + r l / 2 < 2 * π) (hr10 : ∀ l, r l ≤ h / 10)
    (hd : Pairwise fun l l' => Disjoint (Set.Icc (x l - r l / 2) (x l + r l / 2)) (Set.Icc (x l' - r l' / 2) (x l' + r l' / 2))) :
    ∃ D₁ : ℝ, 400 ≤ D₁ ∧ ∀ (n : ℕ) (A : Finset ℝ²) (k : ℕ) (v : ZMod k → ℝ²) (α φ : ℤ → ℝ) (o : ℝ²) (𝒯 : Finset (Finset ℝ²)), Hoop A k v →
      Erdos99Lean.IsOptimal n A → IsDelaunay A 𝒯 → IsAngles k v α → RoundAt A o → IsPolar A v α o φ → Blocks A v α N B η β →
      D₁ ≤ Metric.diam (A : Set ℝ²) → ∀ (θ : ℝ) (Q : ℕ), 0 < Q → ∀ (c : ℕ → ℝ) (g : ℕ → Prop), (∀ q, 0 ≤ c q ∧ c q ≤ 9) → (∀ q < Q, ¬ g q → c q = 9) →
      CellWalls (α 0) θ N Q B η c g → ∀ cl : Fin M → ℝ, (∀ l, WindowStep A o (x l) (r l) h S θ (cl l)) →
      Ex 𝒯 ≤ N * perCell (Metric.diam (A : Set ℝ²)) N Q * (∑ q ∈ (Finset.range Q).filter (farCell (α 0) Q x r), c q +
          9 * (((Finset.range Q).filter fun q => ¬ farCell (α 0) Q x r q ∧ ¬ nearCell h (α 0) Q x r q).card : ℝ)) +
        5 * (N + 8) ^ 2 * (2 * π / β + 1) + (∑ l, cl l) * radius A + 1 := by
  choose D₀ hD₀ H using fun l l' => windowRim N B S h hN hB hS hh hh8 (r l) (r l') (hr l).1 (hr10 l) (hr l').1 (hr10 l')
  have hle : ∀ l l', D₀ l l' ≤ 400 + ∑ l, ∑ l', |D₀ l l'| := fun l l' => by
    have h1 := Finset.single_le_sum (f := fun l' => |D₀ l l'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l')
    have h2 := Finset.single_le_sum (f := fun l => ∑ l', |D₀ l l'|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    have h3 := le_abs_self (D₀ l l')
    linarith
  have h400 : 400 ≤ 400 + ∑ l, ∑ l', |D₀ l l'| := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨_, h400, fun n A k v α φ o 𝒯 hA hopt h𝒯 hα ho hφ hBl hD θ Q hQ c g hc hc9 hw cl hwin => ?_⟩
  have H' := fun l l' => H l l' A k v α o φ hA hα ho hφ ((hle l l').trans hD)
  -- one direction for all windows
  choose t ht using hwin
  obtain ⟨d, d0, d1, d2⟩ := exists_generic A θ (Finset.univ.image t)
  have ht' : ∀ l, t l ∈ Finset.univ.image t := fun l => Finset.mem_image_of_mem _ (Finset.mem_univ l)
  choose K Kb G k1 k2 k3 k4 k5 k6 k7 k8 using fun l => ht l 0 d (d1 _ (ht' l)) (d2 _ (ht' l))
  have kap : ∀ l l', l ≠ l' → ∀ p ∈ K l, ∀ q ∈ K l', 1 ≤ dist p q := fun l l' hne p hp q hq =>
    (H' l l' (x l)).2.2.2 (x l') (windows_apart (hr l) (hr l') (hd hne)) p q (k3 l p hp).1 (k3 l p hp).2 (k3 l' q hq).1 (k3 l' q hq).2
  -- the blocks well inside a window
  set Jl : Fin M → Finset ℕ := fun l => (Finset.range (k / N)).filter fun j => ∃ m : ℤ, |bd α N j - π / 2 - x l - 2 * π * m| ≤ r l * (1 / 2 - 2 * h) with hJl
  have hJ : ∀ l, (N : ℝ) * (Jl l).card ≤ (G l).card := fun l => by
    have := (H' l l (x l)).2.2.1 (Jl l) (fun j hj => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
      exact ⟨Finset.mem_range.1 h1, h2⟩) (G l) (k7 l)
    exact_mod_cast this
  have hb := rim_bound hA hopt h𝒯 hα hφ (h400.trans hD) (tile_of_skew d0) 0 hN hB hη hη1 hβ hBl hQ hc hc9 hw
    (U := (Finset.range Q).filter (farCell (α 0) Q x r))
    (M := (Finset.range Q).filter fun q => ¬ farCell (α 0) Q x r q ∧ ¬ nearCell h (α 0) Q x r q) (In := Finset.univ.biUnion Jl)
    (fun j hj => by
      obtain ⟨c1, c2, c3⟩ := cellOf_spec hα hQ hj
      by_cases h1 : farCell (α 0) Q x r (cellOf α N Q j)
      · exact Or.inr (Or.inl (Finset.mem_filter.2 ⟨Finset.mem_range.2 c1, h1⟩))
      by_cases h2 : nearCell h (α 0) Q x r (cellOf α N Q j)
      · obtain ⟨l, m, h3⟩ := h2
        exact Or.inl (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, m, h3 _ c2 c3.le⟩⟩)
      · exact Or.inr (Or.inr (Finset.mem_filter.2 ⟨Finset.mem_range.2 c1, h1, h2⟩)))
    (K := Finset.univ.biUnion K) (Kb := ⋃ l, Kb l)
    (fun p hp q hq hne => by
      obtain ⟨l, -, hp⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hp)
      obtain ⟨l', -, hq⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hq)
      by_cases hl : l = l'
      · subst hl
        exact k1 l p hp q hq hne
      · exact kap l l' hl p hp q hq)
    (fun p hp => by
      obtain ⟨l, -, hp⟩ := Finset.mem_biUnion.1 hp
      exact k2 l p hp)
    (fun j hj hU p p1 p2 p3 p4 q hq => by
      obtain ⟨l, -, hq⟩ := Finset.mem_biUnion.1 hq
      obtain ⟨-, c2, c3⟩ := cellOf_spec hα hQ hj
      exact (H' l l (x l)).1 η hη hη1 j (fun m => (Finset.mem_filter.1 hU).2 _ c2 c3.le l m) p q p1 p2 p3 p4 (k3 l q hq).1 (k3 l q hq).2)
    ((measure_iUnion_fintype_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun l _ => (k4 l).lt_top)).ne
    (fun z hz y hy hzy ⟨p, hp, hpd⟩ => by
      obtain ⟨l, -, hp⟩ := Finset.mem_biUnion.1 hp
      exact Set.mem_iUnion.2 ⟨l, k5 l z hz y hy hzy ⟨p, hp, hpd⟩⟩)
    (fun z hz y hy hzy hyi j hj _ hdz => by
      obtain ⟨l, -, hj⟩ := Finset.mem_biUnion.1 hj
      obtain ⟨a1, a2⟩ := (H' l l (x l)).2.1 j (Finset.mem_filter.1 hj).2 z hdz
      exact Set.mem_iUnion.2 ⟨l, k6 l z hz y hy hzy hyi a1 a2⟩)
  -- the windows' costs
  have s1 : ((Finset.univ.biUnion K).card : ℝ) = ∑ l, ((K l).card : ℝ) := by
    rw [Finset.card_biUnion fun l _ l' _ hne => ?_, Nat.cast_sum]
    refine Finset.disjoint_left.2 fun p hp hp' => ?_
    have := kap l l' hne p hp p hp'
    rw [dist_self] at this
    linarith
  have s2 : volume.real (⋃ l, Kb l) ≤ ∑ l, volume.real (Kb l) := measureReal_iUnion_fintype_le _
  have s3 : (N : ℝ) * ((Finset.univ.biUnion Jl).card : ℝ) ≤ ∑ l, ((G l).card : ℝ) := by
    have h1 : ((Finset.univ.biUnion Jl).card : ℝ) ≤ ∑ l, ((Jl l).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => hJ l
  have s4 : ∑ l, volume.real (Kb l) - √3 / 2 * ∑ l, ((K l).card : ℝ) + √3 / 4 * ∑ l, ((G l).card : ℝ) ≤ (∑ l, cl l) * radius A := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun l _ => k8 l
  have s5 := mul_le_mul_of_nonneg_left s3 (show 0 ≤ √3 / 4 by positivity)
  rw [s1] at hb
  linarith

end

end E99Hoop.Exchange
