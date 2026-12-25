module

public import E99Hoop.Corner.Statements

@[expose] public section

/-!
# E99Hoop, Proposition 1.31: the final contradiction from the named steps (Lean push HCORNER)

`commonCorner_of`: `LayerExists`, `ArcLimit` and `Rebuild` give `CommonCorner`. Suppose sets without a common corner of the cell and `F` exist for arbitrarily large
sizes and arbitrarily round cells. Take one for each `k` with error `1 / (k + 1)`, pass to the limit, rebuild one late set: it has at least as many points,
is 1-separated and has a smaller diameter, against optimality.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition IsLexMinimalOptimum core diamPoints IsEdgeT edgesT)

namespace E99Hoop.Corner

open E99Hoop.SecOne E99Hoop.Close

/-- A large cell without a common corner with F gives the setting of Section 1.7, with the same κ. -/
theorem ring_of_largeCell {n : ℕ} {A : Finset ℝ²} (h : IsLexMinimalOptimum n A) {o : ℝ²} {P : Finset ℂ} {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 10000)
    (hD : 80 ≤ Metric.diam (A : Set ℝ²)) (hP : LargeCell κ A o P) (hno : ¬ ∃ z ∈ diamPoints A, Erdos99.toC z ∈ P) :
    ∃ X, Ring n A X o (Metric.diam (A : Set ℝ²) / 2) (κ * (Metric.diam (A : Set ℝ²) / 2)) := by
  obtain ⟨X, hX, rfl, hr⟩ := exists_cell_of_largeCell h hD (hP.mono hκ)
  obtain ⟨-, -, hin, hout, -⟩ := hP
  refine ⟨X, h, hX, ⟨by positivity, by nlinarith, hr.big, hr.diam, ?_, ?_⟩, ?_⟩
  · intro x hx
    rw [← Erdos99Lean.toC_mem_convexHull_iff]
    apply hin
    rw [Metric.mem_closedBall, LinearIsometryEquiv.dist_map]
    have h1 := Metric.mem_closedBall.1 hx
    linarith
  · intro x hx
    have h1 := Metric.mem_closedBall.1 (hout (Finset.mem_coe.2 hx))
    linarith
  · intro z hz hzF
    apply hno
    refine ⟨z, hzF, ?_⟩
    rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]
    exact hz

/-- An optimum isn't beaten by a 1-separated set with at least as many points and a smaller diameter. -/
theorem not_better {n : ℕ} {A A' : Finset ℝ²} (h : IsLexMinimalOptimum n A) (hc : A.card ≤ A'.card) (hs : Sep (A' : Set ℝ²))
    (hd : Metric.diam (A' : Set ℝ²) < Metric.diam (A : Set ℝ²)) : False := by
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq hc
  have h1 := h.1.1.diam_le_of_separated (hB.trans h.1.1.1) (fun p hp q hq hpq => hs p (hBA hp) q (hBA hq) hpq)
  have h2 : Metric.diam (B : Set ℝ²) ≤ Metric.diam (A' : Set ℝ²) :=
    Metric.diam_mono (Finset.coe_subset.2 hBA) A'.finite_toSet.isBounded
  linarith

theorem Walk.mono_error {X : Finset ℝ²} {o : ℝ²} {R ε ε' : ℝ} {v : ℕ → ℝ²} {φ : ℕ → ℝ} (w : Walk X o R ε v φ) (hR : 0 ≤ R) (h : ε ≤ ε') :
    Walk X o R ε' v φ :=
  ⟨w.side, w.dir, w.per_v, w.per_φ, w.surj, w.inj, w.mono, fun i j h1 h2 => (w.lin i j h1 h2).trans h,
    fun i => (w.pos i).trans (mul_le_mul_of_nonneg_right h hR), w.start⟩

theorem Member.mono_error {A X : Finset ℝ²} {o : ℝ²} {R ε ε' : ℝ} {K : ℕ} {v : ℕ → ℝ²} {φ : ℕ → ℝ} {r : ℕ → ℕ} (w : Member A X o R ε K v φ r)
    (h : ε ≤ ε') : Member A X o R ε' K v φ r :=
  ⟨w.walk.mono_error (by have h1 := w.diam; have h2 : 0 ≤ Metric.diam (A : Set ℝ²) := Metric.diam_nonneg; linarith) h, w.conv, w.sub, w.sep, w.diam,
    w.r_le, w.few, w.count⟩

/-- **Proposition 1.31 from its steps.** -/
theorem commonCorner_of (h1 : LayerExists) (h2 : ArcLimit) (h3 : Rebuild) : CommonCorner := by
  by_contra hcon
  obtain ⟨K, h1⟩ := h1
  have key : ∀ k : ℕ, ∃ (n : ℕ) (A X : Finset ℝ²) (o : ℝ²) (M : ℕ) (m : ℤ) (v : ℕ → ℝ²) (φ : ℕ → ℝ) (C : ℕ → Finset (Fin M)) (α a b : Fin M → ℝ),
      IsLexMinimalOptimum n A ∧ (k : ℝ) ≤ Metric.diam (A : Set ℝ²) / 2 ∧
      Member A X o (Metric.diam (A : Set ℝ²) / 2) (1 / ((k : ℝ) + 1)) K v φ (fun i => (C i).card) ∧
      ArcData (thick A X) φ K M m C α a b (1 / ((k : ℝ) + 1)) := by
    intro k
    obtain ⟨κ, hκ, R₀, hk⟩ := h1 (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨N', hN'⟩ := exists_diam_ge (max 80 (2 * max (k : ℝ) R₀))
    unfold CommonCorner at hcon
    push Not at hcon
    obtain ⟨n, hn, A, hA, o, P, hP, hno⟩ := hcon (min κ (1 / 10000)) (by positivity) N'
    have hD := hN' n hn A hA.1.1
    have hD1 := (le_max_left _ _).trans hD
    have hD2 := (le_max_right _ _).trans hD
    have hD3 := le_max_left (k : ℝ) R₀
    have hD4 := le_max_right (k : ℝ) R₀
    obtain ⟨X, hX⟩ := ring_of_largeCell hA (by positivity) (min_le_right _ _) hD1 hP (by push Not; exact hno)
    obtain ⟨M, m, v, φ, C, α, a, b, h4, h5⟩ := hk n A X o _ _ hX (by linarith) (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith))
    exact ⟨n, A, X, o, M, m, v, φ, C, α, a, b, hA, by linarith, h4, h5⟩
  choose n A X o M m v φ C α a b hlex hR hmem harc using key
  have hε : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, m', α', a', b', H, Z, S, hL, hnear⟩ := h2 K (fun k => thick (A k) (X k)) φ M m C α a b _ harc hε
  obtain ⟨η, hη, R₀, hreb⟩ := h3 N m' α' a' b' H Z S hL K
  obtain ⟨k₁, hk₁⟩ := ((hε.eventually (gt_mem_nhds hη)).and (Filter.eventually_ge_atTop ⌈R₀⌉₊)).exists_forall_of_atTop
  obtain ⟨k, hk, hk2, hk3⟩ := hnear η hη k₁
  obtain ⟨hk4, hk5⟩ := hk₁ k hk
  have hk6 : R₀ ≤ Metric.diam (A k : Set ℝ²) / 2 := (Nat.le_ceil R₀).trans ((Nat.cast_le.2 hk5).trans (hR k))
  obtain ⟨A', hc, hs, hd⟩ := hreb (A k) (X k) (o k) _ (v k) (φ k) _ ((hmem k).mono_error hk4.le) hk6 hk2
    (fun i hi => hk3 i (Finset.card_ne_zero.1 hi))
  exact not_better (hlex k) hc hs hd

end E99Hoop.Corner
