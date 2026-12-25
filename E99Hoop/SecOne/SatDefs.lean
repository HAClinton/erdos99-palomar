module

public import E99Hoop.SecOne.StripSum
public import E99Hoop.SecOne.HalfPlane
public import E99Hoop.SecOne.HullRound

@[expose] public section

/-!
# E99Hoop, Section 1: F1, the finite form of Lemmas 1.15 to 1.17: definitions (Lean push HSECA)

`o` is the centre, `D = diam A`, `R = D/2`. No angles and no measures: a place is a point `y` of the plane in the scale where the circle has radius 1.

* `rimM δ`: the number M of the places; `rimPt δ j = e (2πj/M)`, `j < M`: equally spaced points of the unit circle.
* `rimBump δ j`, `coreBump δ`: the 1-Lipschitz functions `max 0 (δ - |y - rimPt j|)` and `max 0 (1 - δ/4 - |y|)`; `bumpSum` is their sum.
* `tent δ j = rimBump j / bumpSum`, `coreTent δ = coreBump / bumpSum`: on the disk of radius `1 + δ/4` a partition of unity; the tents live within δ of the
  points of the circle, and the core tent is 0 outside radius `1 - δ/4` and 1 inside radius `1 - δ`.
* `place o R p`: the scaled midpoint of a directed edge p. `edir p = p.2 - p.1`.
* `rimTan δ j`: the tangent `J (rimPt j)`; `cutPos`, `cutNeg`: the tangent turned a little to the left and to the right.
* `rimF` (b_j): the sides of F, weighted with the tent; `rimW` (w_j): the shares `w(Q)/k_Q` of the sides of the exceptional cells;
  `rimNet` (m_j): the strips, start minus end, with the sign of their direction against the tangent; `innerW`: the shares inside.
* `RimRound A o κ c`: the roundness that is used (from `exists_round`).
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT)

namespace E99Hoop.SecOne

noncomputable section

/-- The number of places on the circle. -/
def rimM (δ : ℝ) : ℕ := ⌈32 / δ⌉₊

/-- The place number `j`. -/
def rimPt (δ : ℝ) (j : ℕ) : ℝ² := e (2 * Real.pi * j / rimM δ)

def rimBump (δ : ℝ) (j : ℕ) (y : ℝ²) : ℝ := max 0 (δ - ‖y - rimPt δ j‖)

def coreBump (δ : ℝ) (y : ℝ²) : ℝ := max 0 (1 - δ / 4 - ‖y‖)

def bumpSum (δ : ℝ) (y : ℝ²) : ℝ := coreBump δ y + ∑ j ∈ Finset.range (rimM δ), rimBump δ j y

def tent (δ : ℝ) (j : ℕ) (y : ℝ²) : ℝ := rimBump δ j y / bumpSum δ y

def coreTent (δ : ℝ) (y : ℝ²) : ℝ := coreBump δ y / bumpSum δ y

/-- The Lipschitz constant of the tents. -/
def tentLip (δ : ℝ) : ℝ := 4 * (rimM δ + 2) / δ

/-- The scaled midpoint of a directed edge. -/
def place (o : ℝ²) (R : ℝ) (p : ℝ² × ℝ²) : ℝ² := R⁻¹ • (midpt p - o)

def edir (p : ℝ² × ℝ²) : ℝ² := p.2 - p.1

/-- The tangent of the circle at the place `j`. -/
def rimTan (δ : ℝ) (j : ℕ) : ℝ² := J (rimPt δ j)

/-- The tangent turned a little to the left. -/
def cutPos (δ : ℝ) (j : ℕ) : ℝ² := rimTan δ j + (4 * δ) • J (rimTan δ j)

/-- The tangent turned a little to the right. -/
def cutNeg (δ : ℝ) (j : ℕ) : ℝ² := rimTan δ j - (4 * δ) • J (rimTan δ j)

/-- The test function of Lemma 1.15: a weight of the place times the sign of the direction against the cut `ξ`. -/
def cutFun (o : ℝ²) (R δ : ℝ) (j : ℕ) (ξ : ℝ²) (p : ℝ² × ℝ²) : ℝ := tent δ j (place o R p) * Real.sign (cross ξ (edir p))

/-- The share of a side of the cell X. -/
def share (X : Finset ℝ²) : ℝ := (wt X : ℝ) / X.card

/-- `b_j`. -/
def rimF (A : Finset ℝ²) (o : ℝ²) (R δ : ℝ) (j : ℕ) : ℝ := ∑ p ∈ edgesT A, tent δ j (place o R p)

/-- `w_j`. -/
def rimW (A : Finset ℝ²) (o : ℝ²) (R δ : ℝ) (j : ℕ) : ℝ := ∑ X ∈ excCells A, ∑ p ∈ ccwSides X, share X * tent δ j (place o R p)

/-- The shares inside. -/
def innerW (A : Finset ℝ²) (o : ℝ²) (R δ : ℝ) : ℝ := ∑ X ∈ excCells A, ∑ p ∈ ccwSides X, share X * coreTent δ (place o R p)

/-- `m_j`. -/
def rimNet (A : Finset ℝ²) (o : ℝ²) (R δ : ℝ) (j : ℕ) : ℝ :=
  1 / 2 * ∑ p ∈ strips A, (tent δ j (place o R p) - tent δ j (place o R (hopEnd (core A) p))) * Real.sign (cross (rimTan δ j) (edir p))

/-- What F1 uses of the tents and the cuts (proved in `Tents.lean`: `tentFacts`). -/
structure TentFacts (δ : ℝ) : Prop where
  tent_nonneg : ∀ j y, 0 ≤ tent δ j y
  coreTent_nonneg : ∀ y, 0 ≤ coreTent δ y
  sum_eq : ∀ y : ℝ², ‖y‖ ≤ 1 + δ / 4 → coreTent δ y + ∑ j ∈ Finset.range (rimM δ), tent δ j y = 1
  core_zero : ∀ y : ℝ², 1 - δ / 4 ≤ ‖y‖ → coreTent δ y = 0
  core_one : ∀ y : ℝ², ‖y‖ ≤ 1 - δ → coreTent δ y = 1
  lip : ∀ j, ∀ y y' : ℝ², ‖y‖ ≤ 1 + δ / 4 → ‖y'‖ ≤ 1 + δ / 4 → |tent δ j y - tent δ j y'| ≤ tentLip δ * ‖y - y'‖
  supp : ∀ j y, tent δ j y ≠ 0 → ‖y - rimPt δ j‖ < δ
  /-- few places are near a given direction -/
  near : ∀ v : ℝ², ‖v‖ = 1 → ∀ s : ℝ, 0 ≤ s →
    (((Finset.range (rimM δ)).filter (fun j => ‖rimPt δ j - v‖ ≤ s)).card : ℝ) ≤ 40 * s / δ + 4
  /-- few places have a tangent near a direction with a given phase -/
  crit : ∀ c : ℂ, ‖c‖ = 1 → (((Finset.range (rimM δ)).filter
    (fun j => ∃ u : ℝ², ‖u‖ = 1 ∧ ‖Erdos99.dir6 u - c‖ ≤ 2 * δ ∧ |cross (rimTan δ j) u| ≤ 8 * δ)).card : ℝ) ≤ 10000
  cutPos_ne : ∀ j, cutPos δ j ≠ 0
  cutNeg_ne : ∀ j, cutNeg δ j ≠ 0
  /-- a direction near the tangent is to the right of the left cut and to the left of the right cut -/
  sign_pos_near : ∀ j, ∀ u : ℝ², ‖u‖ = 1 → ‖u - rimTan δ j‖ ≤ 2 * δ → Real.sign (cross (cutPos δ j) u) = -1
  sign_neg_near : ∀ j, ∀ u : ℝ², ‖u‖ = 1 → ‖u - rimTan δ j‖ ≤ 2 * δ → Real.sign (cross (cutNeg δ j) u) = 1
  /-- a direction away from the tangent has the same side of both cuts and of the tangent -/
  sign_pos_far : ∀ j, ∀ u : ℝ², ‖u‖ = 1 → 8 * δ < |cross (rimTan δ j) u| →
    Real.sign (cross (cutPos δ j) u) = Real.sign (cross (rimTan δ j) u)
  sign_neg_far : ∀ j, ∀ u : ℝ², ‖u‖ = 1 → 8 * δ < |cross (rimTan δ j) u| →
    Real.sign (cross (cutNeg δ j) u) = Real.sign (cross (rimTan δ j) u)

/-- The share of `b_j` that comes from the sides of F longer than `cD`. -/
def rimLong (A : Finset ℝ²) (o : ℝ²) (R δ c : ℝ) (j : ℕ) : ℝ :=
  ∑ p ∈ (edgesT A).filter (fun p => c * Metric.diam (A : Set ℝ²) < dist p.1 p.2), tent δ j (place o R p)

/-- The strips' side of Lemma 1.15 for the cut `ξ`. -/
def stripCut (A : Finset ℝ²) (o : ℝ²) (R δ : ℝ) (j : ℕ) (ξ : ℝ²) : ℝ :=
  1 / 2 * ∑ p ∈ strips A, (cutFun o R δ j ξ p - cutFun o R δ j ξ (hopEnd (core A) p))

/-- The roundness that F1 uses. -/
structure RimRound (A : Finset ℝ²) (o : ℝ²) (κ c : ℝ) : Prop where
  corner : ∀ v ∈ diamPoints A, (1 / 2 - κ) * Metric.diam (A : Set ℝ²) ≤ dist v o ∧ dist v o ≤ (1 / 2 + κ) * Metric.diam (A : Set ℝ²)
  ball : ∀ x ∈ A, dist x o ≤ (1 / 2 + κ) * Metric.diam (A : Set ℝ²)
  dir : ∀ v w, IsEdgeT A v w → dist v w ≤ c * Metric.diam (A : Set ℝ²) → ∀ x ∈ segment ℝ v w,
    ‖sideDir v w - J (‖x - o‖⁻¹ • (x - o))‖ ≤ κ

theorem RimRound.mono {A : Finset ℝ²} {o : ℝ²} {κ c c' : ℝ} (h : RimRound A o κ c) (hc : c' ≤ c) : RimRound A o κ c' :=
  ⟨h.corner, h.ball, fun v w hs hd => h.dir v w hs (hd.trans (mul_le_mul_of_nonneg_right hc Metric.diam_nonneg))⟩

theorem exists_rimRound {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1 / 200) :
    ∃ c > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset ℝ², IsLexMinimalOptimum n A → ∃ o : ℝ², RimRound A o κ c := by
  obtain ⟨c, hc, N, hN⟩ := exists_round hκ0 hκ1
  refine ⟨c, hc, N, fun n hn A h => ?_⟩
  obtain ⟨o, h1, h2, -, h4⟩ := hN n hn A h.isMinimalOptimum.isOptimal
  refine ⟨o, h2, fun x hx => ?_, h4⟩
  have hsub : convexHull ℝ (Erdos99.hullVertices A : Set ℝ²) ⊆ Metric.closedBall o ((1 / 2 + κ) * Metric.diam (A : Set ℝ²)) := by
    refine convexHull_min (fun v hv => ?_) (convex_closedBall _ _)
    have := h1.outer v (Finset.mem_coe.1 hv)
    rw [Metric.mem_closedBall]
    linarith
  have hx' : x ∈ convexHull ℝ (Erdos99.hullVertices A : Set ℝ²) := by
    rw [Erdos99.convexHull_hullVertices]
    exact subset_convexHull ℝ _ (Finset.mem_coe.2 hx)
  exact Metric.mem_closedBall.1 (hsub hx')

theorem revDart_edir (p : ℝ² × ℝ²) : edir (revDart p) = -edir p := by
  unfold edir
  rw [revDart_fst, revDart_snd, neg_sub]

theorem place_revDart (o : ℝ²) (R : ℝ) (p : ℝ² × ℝ²) : place o R (revDart p) = place o R p := by
  unfold place
  rw [midpt_revDart]

/-- The test function is odd under reversal. -/
theorem cutFun_revDart (o : ℝ²) (R δ : ℝ) (j : ℕ) (ξ : ℝ²) (p : ℝ² × ℝ²) :
    cutFun o R δ j ξ (revDart p) = -cutFun o R δ j ξ p := by
  unfold cutFun
  have h1 : cross ξ (-edir p) = -cross ξ (edir p) := by
    unfold cross
    simp only [PiLp.neg_apply]
    ring
  rw [place_revDart, revDart_edir, h1, Real.sign_neg, mul_neg]

end

end E99Hoop.SecOne
