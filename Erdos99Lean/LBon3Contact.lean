module

public import Erdos99Lean.LBon3Chain

@[expose] public section

/-!
# Lean push LBON3: the contact points of a smallest enclosing disc (milestone 4b)

Rows proposed (the registry holds the reviewed verdict): none. A step toward `BonnesenRCentred`
(`LBon3Core.lean`); it moves no registry row.

Plain-word statements:

* **`encRadius_le_of_finset`**: if every point of a non-empty finite set `A` lies within `r` of `c`, then the
  enclosing radius of the convex hull of `A` is at most `r`.
* **`exists_contact`**: let `A` be a non-empty finite set in the plane with `‖a‖ ≤ R` for every `a ∈ A`, and let
  `R` be minimal (whenever every point of `A` lies within `r` of some `c`, `R ≤ r`). Then for every vector `u`
  some point `p ∈ A` has `‖p‖ = R` and `⟨p, u⟩ ≥ 0`: the contact points lie in no open half-plane through the
  centre. Proof: otherwise moving the centre a little in the direction `−u` would bring every point strictly
  inside a smaller disc.

Credits: classical (the contact points of the circumscribed circle).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open scoped EuclideanGeometry

namespace Erdos99Lean

open Filter Topology

theorem encRadius_le_of_finset {A : Finset ℝ²} (hA : A.Nonempty) {c : ℝ²} {r : ℝ}
    (h : ∀ a ∈ A, dist a c ≤ r) : encRadius (convexHull ℝ (A : Set ℝ²)) ≤ r := by
  refine encRadius_le ?_ ?_ (c := c)
  · obtain ⟨a, ha⟩ := hA
    exact ⟨a, subset_convexHull ℝ _ (Finset.mem_coe.2 ha)⟩
  · refine convexHull_min ?_ (convex_closedBall c r)
    intro a ha
    exact Metric.mem_closedBall.2 (h a (Finset.mem_coe.1 ha))

theorem exists_contact {A : Finset ℝ²} (hA : A.Nonempty) {R : ℝ} (hR : ∀ a ∈ A, ‖a‖ ≤ R)
    (hmin : ∀ (c : ℝ²) (r : ℝ), (∀ a ∈ A, dist a c ≤ r) → R ≤ r) (u : ℝ²) :
    ∃ p ∈ A, ‖p‖ = R ∧ 0 ≤ inner ℝ p u := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨a0, ha0⟩ := hA
  have hR0 : 0 ≤ R := (norm_nonneg a0).trans (hR a0 ha0)
  have hev : ∀ a ∈ A, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖a + ε • u‖ < R := by
    intro a ha
    rcases (hR a ha).lt_or_eq with hlt | heq
    · have hc : Continuous fun ε : ℝ => ‖a + ε • u‖ :=
        (continuous_const.add (continuous_id.smul continuous_const)).norm
      have ht := hc.tendsto 0
      simp only [zero_smul, add_zero] at ht
      exact nhdsWithin_le_nhds (ht.eventually_lt_const hlt)
    · have hneg := hcon a ha heq
      set δ := -2 * inner ℝ a u / (‖u‖ ^ 2 + 1) with hδ
      have hδpos : 0 < δ := by
        rw [hδ]
        apply div_pos (by linarith) (by positivity)
      have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < δ :=
        nhdsWithin_le_nhds ((continuous_id.tendsto (0 : ℝ)).eventually_lt_const hδpos)
      filter_upwards [hlt, self_mem_nhdsWithin] with ε hεδ hε0
      have hε0' : 0 < ε := hε0
      have hsq : ‖a + ε • u‖ ^ 2 = R ^ 2 + ε * (2 * inner ℝ a u + ε * ‖u‖ ^ 2) := by
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hε0', heq]
        ring
      have hkey : ε * ‖u‖ ^ 2 < -2 * inner ℝ a u := by
        have h1 : δ * (‖u‖ ^ 2 + 1) = -2 * inner ℝ a u := by
          rw [hδ]
          field_simp
        have h2 : ε * ‖u‖ ^ 2 ≤ δ * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hεδ.le (by positivity)
        nlinarith
      have hlt2 : ‖a + ε • u‖ ^ 2 < R ^ 2 := by
        rw [hsq]
        nlinarith
      by_contra hge
      push_neg at hge
      nlinarith [norm_nonneg (a + ε • u)]
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a ∈ A, ‖a + ε • u‖ < R :=
    (Filter.eventually_all_finset A).2 hev
  obtain ⟨ε, hε⟩ := hall.exists
  obtain ⟨b, hb, hbeq⟩ := Finset.exists_mem_eq_sup' ⟨a0, ha0⟩ (fun a => ‖a + ε • u‖)
  have hle := hmin (-(ε • u)) (‖b + ε • u‖) (by
    intro a ha
    rw [dist_eq_norm, sub_neg_eq_add, ← hbeq]
    exact Finset.le_sup' (fun a => ‖a + ε • u‖) ha)
  have := hε b hb
  linarith

end Erdos99Lean
