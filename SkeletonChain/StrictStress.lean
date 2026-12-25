/- Changed again for https://github.com/HAClinton/erdos99-palomar by Hunter Clinton, December 2026: converted to Lean's module system, to Lean 4.37.1 and Mathlib v4.37.1; see NOTICE. -/
module

public import Erdos99Lean.PlaneStatement
public import Mathlib
public import SkeletonChain.ContactMinimal

@[expose] public section

/-
# Erdős Problem 99: Stiemke's lemma and the strict stress of a contact-minimal minimizer

Written by the agent of experiment E-19 of the Erdős 99 workstream,
29 Nov 2026. Report: the project log E-19. Item numbers refer to the findings file of the project, section 9.3.

This file uses `ContactMinimal.lean` (experiment E-12) and does not compile alone. Check:
  oma_local_check.py assemble Joined.lean ContactMinimal.lean StrictStress.lean
  oma_local_check.py lemmas Joined.lean
The result of this check is recorded in the project log E-19 and the project note README-strict-stress.

Main declarations (namespace `E99.StrictStress`):

* `farkas`, `stiemke`, `stiemke_pointwise`: Farkas' lemma (Bartl's induction on the number of
  functionals; no topology) and Stiemke's lemma for finitely many linear functionals on a real
  vector space of any dimension.
* `IsStrictStress A μ`, `force A μ p`: a symmetric weight on pairs, strictly positive on the
  unit pairs of `A`, whose weighted sum of `⟪p - q, v p - v q⟫` over the unit pairs vanishes for
  every field `v` constant on the diametral pairs; the net force at a point.
* `exists_isStrictStress`, `strict_stress`: a contact-minimal triangle-free minimizer has a
  strict stress (item 1).
* `IsStrictStress.sum_force_eq_zero`, `IsStrictStress.force_eq_zero`: the net force on every
  set of points closed under diametral partners, and at every point in no diametral pair, is 0.
* `DiamClassIn A S`, `ContactComponentIn A S`: the classes of the diametral graph of `A` on a
  set `S` of points, and the components of the union of the unit graph and the diametral
  graph, as quotients of `↥S`. `DiamClass A`, `ContactComponent A`: the case `S = A`.
* `unit_pair_count_of_closed`: let `S ⊆ A` be closed under unit and diametral partners and
  contain a unit pair, with `m` unordered unit pairs, `c` classes and `k` components. Then
  `2 * c + 1 ≤ m + 2 * k` (item 2, the count). `unit_pair_count`: the case `S = A`; no side
  condition is needed. `unit_pair_count_sub`, `unitPairs_ge`: other forms of it.
* `unit_pair_count_card`: `2 * #A + 1 ≤ m + 2 * d + 2 * k`, `d` unordered diametral pairs.
* `exists_diam_pair_of_unit_closed`, `exists_unit_chain_to_diam_pair`: a set closed under unit
  partners that contains a unit pair contains an endpoint of a diametral pair; every point with
  a unit neighbour is joined to such an endpoint by a chain of unit pairs (item 3).
* `card_contactComponent_le_add`, `unit_pair_count_free`: with `f` free points, there are at
  most `d + f` components, and `2 * #A + 1 ≤ m + 4 * d + 2 * f`.
* `exists_unit_neighbour_of_diam_pair`: every endpoint of a diametral pair has a unit
  neighbour (statement S7 (a) of the project log E-04). `filter_free_eq`: so the free points are the
  points with no unit neighbour. `unit_pair_count_skeleton`: `2 * s + 1 ≤ m + 4 * d`, where
  `s` is the number of points with a unit neighbour.
-/

namespace E99.StrictStress

open Set Metric EuclideanGeometry Filter
open scoped InnerProductSpace Topology

/- ### Part 1: Farkas' lemma and Stiemke's lemma for finitely many linear functionals -/

/-- **Farkas' lemma** for finitely many linear functionals on a real vector space (of any
dimension): if `b` is nonnegative wherever all the `a e` with `e ∈ s` are nonnegative, then `b`
is a combination of the `a e` with nonnegative coefficients. The proof is the induction on the
number of functionals of D. Bartl. -/
theorem farkas {ι V : Type*} [AddCommGroup V] [Module ℝ V] (s : Finset ι)
    (a : ι → V →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] ℝ)
    (h : ∀ v : V, (∀ e ∈ s, 0 ≤ a e v) → 0 ≤ b v) :
    ∃ c : ι → ℝ, (∀ e ∈ s, 0 ≤ c e) ∧ ∀ v : V, b v = ∑ e ∈ s, c e * a e v := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    refine ⟨fun _ => 0, fun _ _ => le_rfl, fun v => ?_⟩
    have h1 := h v (by simp)
    have h2 := h (-v) (by simp)
    rw [map_neg] at h2
    rw [Finset.sum_empty]
    linarith
  | insert i t hi ih =>
    by_cases hcase : ∀ v : V, (∀ e ∈ t, 0 ≤ a e v) → 0 ≤ b v
    · obtain ⟨c, hc0, hc⟩ := ih a b hcase
      refine ⟨fun e => if e = i then 0 else c e, fun e he => ?_, fun v => ?_⟩
      · by_cases hei : e = i
        · simp [hei]
        · simp only [if_neg hei]
          exact hc0 e ((Finset.mem_insert.mp he).resolve_left hei)
      · rw [Finset.sum_insert hi]
        dsimp only
        rw [if_pos rfl, zero_mul, zero_add, hc v]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [if_neg (fun h' : e = i => hi (h' ▸ he))]
    · obtain ⟨x, hx, hbx⟩ : ∃ x : V, (∀ e ∈ t, 0 ≤ a e x) ∧ b x < 0 := by
        by_contra hne
        exact hcase fun v hv => by
          by_contra hb
          exact hne ⟨v, hv, not_le.mp hb⟩
      have hα : a i x < 0 := by
        by_contra hcon
        have := h x ((Finset.forall_mem_insert _ _ _).mpr ⟨not_lt.mp hcon, hx⟩)
        linarith
      have hα0 : a i x ≠ 0 := ne_of_lt hα
      have hred : ∀ v : V, (∀ e ∈ t, 0 ≤ (a e - (a e x / a i x) • a i) v) →
          0 ≤ (b - (b x / a i x) • a i) v := by
        intro v hv
        have hy : ∀ e ∈ insert i t, 0 ≤ a e (v - (a i v / a i x) • x) := by
          refine (Finset.forall_mem_insert _ _ _).mpr ⟨?_, fun e he => ?_⟩
          · have h0 : a i (v - (a i v / a i x) • x) = 0 := by
              rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hα0, sub_self]
            exact le_of_eq h0.symm
          · have h1 := hv e he
            rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h1
            rw [map_sub, map_smul, smul_eq_mul]
            have e1 : a e v - a i v / a i x * a e x = a e v - a e x / a i x * a i v := by ring
            rw [e1]
            exact h1
        have key := h _ hy
        rw [map_sub, map_smul, smul_eq_mul] at key
        rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        have e2 : b v - b x / a i x * a i v = b v - a i v / a i x * b x := by ring
        rw [e2]
        exact key
      obtain ⟨c, hc0, hc⟩ := ih _ _ hred
      refine ⟨fun e => if e = i then (b x - ∑ f ∈ t, c f * a f x) / a i x else c e,
        fun e he => ?_, fun v => ?_⟩
      · by_cases hei : e = i
        · simp only [if_pos hei]
          refine div_nonneg_of_nonpos ?_ (le_of_lt hα)
          have : 0 ≤ ∑ f ∈ t, c f * a f x :=
            Finset.sum_nonneg fun f hf => mul_nonneg (hc0 f hf) (hx f hf)
          linarith
        · simp only [if_neg hei]
          exact hc0 e ((Finset.mem_insert.mp he).resolve_left hei)
      · have hv := hc v
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hv
        have e1 : ∑ e ∈ t, c e * (a e v - a e x / a i x * a i v)
            = ∑ e ∈ t, c e * a e v - (∑ e ∈ t, c e * a e x) / a i x * a i v := by
          rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          ring
        rw [e1] at hv
        rw [Finset.sum_insert hi]
        dsimp only
        rw [if_pos rfl]
        have e3 : ∑ e ∈ t, (if e = i then (b x - ∑ f ∈ t, c f * a f x) / a i x else c e) * a e v
            = ∑ e ∈ t, c e * a e v := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [if_neg (fun h' : e = i => hi (h' ▸ he))]
        rw [e3]
        linear_combination hv

/-- **Stiemke's lemma**, pointwise form: if every `v` at which all the functionals `a e`, `e ∈ s`,
are nonnegative is a common zero of them, then some combination of the `a e` with strictly
positive coefficients vanishes. -/
theorem stiemke_pointwise {ι V : Type*} [AddCommGroup V] [Module ℝ V] (s : Finset ι)
    (a : ι → V →ₗ[ℝ] ℝ)
    (h : ∀ v : V, (∀ e ∈ s, 0 ≤ a e v) → ∀ e ∈ s, a e v = 0) :
    ∃ μ : ι → ℝ, (∀ e ∈ s, 0 < μ e) ∧ ∀ v : V, ∑ e ∈ s, μ e * a e v = 0 := by
  classical
  have key : ∀ e ∈ s, ∃ c : ι → ℝ, (∀ f ∈ s, 0 ≤ c f) ∧
      ∀ v : V, -(a e v) = ∑ f ∈ s, c f * a f v := by
    intro e he
    obtain ⟨c, hc0, hc⟩ := farkas s a (-(a e)) (fun v hv => by
      rw [LinearMap.neg_apply, h v hv e he, neg_zero])
    exact ⟨c, hc0, fun v => by rw [← hc v, LinearMap.neg_apply]⟩
  choose! c hc0 hc using key
  refine ⟨fun f => 1 + ∑ e ∈ s, c e f, fun f hf => ?_, fun v => ?_⟩
  · have : 0 ≤ ∑ e ∈ s, c e f := Finset.sum_nonneg fun e he => hc0 e he f hf
    linarith
  · have h1 : ∑ f ∈ s, (1 + ∑ e ∈ s, c e f) * a f v
        = ∑ f ∈ s, a f v + ∑ e ∈ s, ∑ f ∈ s, c e f * a f v := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [add_mul, one_mul, Finset.sum_mul]
    have h2 : ∑ e ∈ s, ∑ f ∈ s, c e f * a f v = ∑ e ∈ s, -(a e v) :=
      Finset.sum_congr rfl fun e he => (hc e he v).symm
    rw [h1, h2, Finset.sum_neg_distrib, add_neg_cancel]

/-- **Stiemke's lemma** (a theorem of the alternative) for finitely many linear functionals
`a e`, `e ∈ s`, on a real vector space of any dimension. Exactly one of the following holds:
some `v` has `a e v ≥ 0` for all `e ∈ s` and `a e v > 0` for some `e ∈ s`; or there are weights
`μ e > 0` for all `e ∈ s` with `∑ e ∈ s, μ e • a e = 0`. -/
theorem stiemke {ι V : Type*} [AddCommGroup V] [Module ℝ V] (s : Finset ι)
    (a : ι → V →ₗ[ℝ] ℝ) :
    (¬ ∃ v : V, (∀ e ∈ s, 0 ≤ a e v) ∧ ∃ e ∈ s, 0 < a e v) ↔
      ∃ μ : ι → ℝ, (∀ e ∈ s, 0 < μ e) ∧ ∑ e ∈ s, μ e • a e = 0 := by
  constructor
  · intro h
    obtain ⟨μ, hμ, hsum⟩ := stiemke_pointwise s a (fun v hv e he => by
      by_contra hne
      exact h ⟨v, hv, e, he, lt_of_le_of_ne (hv e he) (Ne.symm hne)⟩)
    refine ⟨μ, hμ, LinearMap.ext fun v => ?_⟩
    rw [LinearMap.sum_apply, LinearMap.zero_apply, ← hsum v]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [LinearMap.smul_apply, smul_eq_mul]
  · rintro ⟨μ, hμ, hsum⟩ ⟨v, hv, e₀, he₀, hpos⟩
    have h0 : ∑ e ∈ s, μ e * a e v = 0 := by
      have := LinearMap.congr_fun hsum v
      rw [LinearMap.sum_apply, LinearMap.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [LinearMap.smul_apply, smul_eq_mul]
    have h1 : 0 < ∑ e ∈ s, μ e * a e v :=
      Finset.sum_pos' (fun e he => mul_nonneg (le_of_lt (hμ e he)) (hv e he))
        ⟨e₀, he₀, mul_pos (hμ e₀ he₀) hpos⟩
    linarith

/- ### Part 2: the strict stress of a contact-minimal minimizer -/

open E99.ContactMinimal

/-- The functional `v ↦ ⟪p - q, v p - v q⟫` on fields `v : ℝ² → ℝ²`. It is half the derivative
at `t = 0` of `dist (p + t • v p) (q + t • v q) ^ 2`. -/
noncomputable def edgeFun (p q : ℝ²) : (ℝ² → ℝ²) →ₗ[ℝ] ℝ where
  toFun v := ⟪p - q, v p - v q⟫_ℝ
  map_add' v w := by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, inner_add_right]
  map_smul' c v := by
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, real_inner_smul_right, RingHom.id_apply,
      smul_eq_mul]

lemma edgeFun_apply (p q : ℝ²) (v : ℝ² → ℝ²) : edgeFun p q v = ⟪p - q, v p - v q⟫_ℝ := rfl

lemma edgeFun_swap (p q : ℝ²) (v : ℝ² → ℝ²) : edgeFun q p v = edgeFun p q v := by
  rw [edgeFun_apply, edgeFun_apply, ← neg_sub p q, ← neg_sub (v p) (v q), inner_neg_neg]

/-- The fields `v : ℝ² → ℝ²` that take the same value at the two ends of every diametral pair
of `A`. -/
def diamFields (A : Finset ℝ²) : Submodule ℝ (ℝ² → ℝ²) where
  carrier := {v | ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → v p = v q}
  add_mem' := by
    intro v w hv hw p hp q hq h
    rw [Pi.add_apply, Pi.add_apply, hv p hp q hq h, hw p hp q hq h]
  zero_mem' := fun _ _ _ _ _ => rfl
  smul_mem' := by
    intro c v hv p hp q hq h
    rw [Pi.smul_apply, Pi.smul_apply, hv p hp q hq h]

/-- The net force at `p` of the weights `μ` on the unit pairs of `A`:
`∑ μ p q • (p - q)` over the unit neighbours `q` of `p` in `A`. -/
noncomputable def force (A : Finset ℝ²) (μ : ℝ² → ℝ² → ℝ) (p : ℝ²) : ℝ² :=
  ∑ q ∈ A.filter (fun q => dist p q = 1), μ p q • (p - q)

/-- `μ` is a strict stress of `A`: a symmetric weight on pairs of points that is strictly
positive on every unit pair of `A` and such that the weighted sum of `⟪p - q, v p - v q⟫` over
the (ordered) unit pairs of `A` vanishes for every field `v` that is constant on the diametral
pairs of `A`. -/
def IsStrictStress (A : Finset ℝ²) (μ : ℝ² → ℝ² → ℝ) : Prop :=
  (∀ p q, μ p q = μ q p) ∧ (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 < μ p q) ∧
    ∀ v : ℝ² → ℝ², (∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → v p = v q) →
      ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
        μ z.1 z.2 * ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ = 0

/-- A contact-minimal triangle-free minimizer has a strict stress: Stiemke's lemma applied to
statement (★) (`E99.ContactMinimal.perturbation`). -/
theorem exists_isStrictStress {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) :
    ∃ μ : ℝ² → ℝ² → ℝ, IsStrictStress A μ := by
  have hmemU : ∀ z : ℝ² × ℝ², z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1) ↔
      z.1 ∈ A ∧ z.2 ∈ A ∧ dist z.1 z.2 = 1 := by
    intro z
    rw [Finset.mem_filter, Finset.mem_product, and_assoc]
  obtain ⟨μ₀, hμ₀, hsum⟩ := stiemke_pointwise ((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1))
    (fun z => (edgeFun z.1 z.2).domRestrict (diamFields A)) (by
      intro v hv z hz
      have hstar := perturbation hA v.1
        (fun p hp q hq hpq => by
          have h0 := hv (p, q) ((hmemU _).mpr ⟨hp, hq, hpq⟩)
          rw [LinearMap.domRestrict_apply, edgeFun_apply] at h0
          exact h0)
        (fun p hp q hq hpq => v.2 p hp q hq hpq)
      obtain ⟨h1, h2, h3⟩ := (hmemU z).mp hz
      rw [LinearMap.domRestrict_apply, edgeFun_apply, hstar z.1 h1 z.2 h2 h3, sub_self,
        inner_zero_right])
  refine ⟨fun p q => μ₀ (p, q) + μ₀ (q, p), fun p q => add_comm _ _,
    fun p hp q hq hpq => ?_, fun v hv => ?_⟩
  · have h1 := hμ₀ (p, q) ((hmemU _).mpr ⟨hp, hq, hpq⟩)
    have h2 := hμ₀ (q, p) ((hmemU _).mpr ⟨hq, hp, by rw [dist_comm]; exact hpq⟩)
    exact add_pos h1 h2
  · have h1 := hsum ⟨v, hv⟩
    simp only [LinearMap.domRestrict_apply, edgeFun_apply] at h1
    have h2 : ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
          μ₀ z.swap * ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ
        = ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
          μ₀ z * ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ := by
      refine Finset.sum_equiv (Equiv.prodComm ℝ² ℝ²) (fun z => ?_) (fun z _ => ?_)
      · rw [hmemU, hmemU]
        show _ ↔ z.2 ∈ A ∧ z.1 ∈ A ∧ dist z.2 z.1 = 1
        rw [dist_comm z.2 z.1]
        tauto
      · show _ = μ₀ z.swap * ⟪z.2 - z.1, v z.2 - v z.1⟫_ℝ
        rw [← neg_sub z.1 z.2, ← neg_sub (v z.1) (v z.2), inner_neg_neg]
    have h3 : ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
          (μ₀ (z.1, z.2) + μ₀ (z.2, z.1)) * ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ
        = ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
            μ₀ z * ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ
          + ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
            μ₀ z.swap * ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => add_mul _ _ _
    show ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
      (μ₀ (z.1, z.2) + μ₀ (z.2, z.1)) * ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ = 0
    rw [h3, h2, h1, add_zero]

/-- Double counting: for a symmetric weight `μ`, the weighted sum over the ordered unit pairs
of `A` of `⟪p - q, v p - v q⟫` is twice the sum over the points `p` of `A` of
`⟪force A μ p, v p⟫` (the virtual work of the net forces). -/
theorem sum_unit_pairs_eq (A : Finset ℝ²) (μ : ℝ² → ℝ² → ℝ) (hμ : ∀ p q, μ p q = μ q p)
    (v : ℝ² → ℝ²) :
    ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
        μ z.1 z.2 * ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ
      = 2 * ∑ p ∈ A, ⟪force A μ p, v p⟫_ℝ := by
  have hswap : ∀ g : ℝ² → ℝ² → ℝ,
      ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1), g z.1 z.2
        = ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1), g z.2 z.1 := by
    intro g
    refine Finset.sum_equiv (Equiv.prodComm ℝ² ℝ²) (fun z => ?_) (fun z _ => rfl)
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
    show _ ↔ (z.2 ∈ A ∧ z.1 ∈ A) ∧ dist z.2 z.1 = 1
    rw [dist_comm z.2 z.1]
    tauto
  have h1 : ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
        μ z.1 z.2 * ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ
      = ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1), μ z.1 z.2 * ⟪z.1 - z.2, v z.1⟫_ℝ
        - ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
          μ z.1 z.2 * ⟪z.1 - z.2, v z.2⟫_ℝ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [inner_sub_right, mul_sub]
  have h2 : ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
        μ z.1 z.2 * ⟪z.1 - z.2, v z.2⟫_ℝ
      = -∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
          μ z.1 z.2 * ⟪z.1 - z.2, v z.1⟫_ℝ := by
    have h := hswap (fun p q => μ p q * ⟪p - q, v q⟫_ℝ)
    rw [h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hμ z.2 z.1, ← neg_sub z.1 z.2, inner_neg_left, mul_neg]
  have h3 : ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
        μ z.1 z.2 * ⟪z.1 - z.2, v z.1⟫_ℝ
      = ∑ p ∈ A, ⟪force A μ p, v p⟫_ℝ := by
    rw [Finset.sum_finset_product ((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)) A
      (fun p => A.filter (fun q => dist p q = 1)) (fun z => by
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter, and_assoc])]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [force, sum_inner]
    exact Finset.sum_congr rfl fun q _ => (real_inner_smul_left _ _ _).symm
  rw [h1, h2, h3]
  ring

/-- Virtual work: the net forces of a strict stress are orthogonal to every field that is
constant on the diametral pairs. -/
theorem IsStrictStress.sum_force_inner {A : Finset ℝ²} {μ : ℝ² → ℝ² → ℝ}
    (h : IsStrictStress A μ) (v : ℝ² → ℝ²)
    (hv : ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → v p = v q) :
    ∑ p ∈ A, ⟪force A μ p, v p⟫_ℝ = 0 := by
  have h1 := h.2.2 v hv
  rw [sum_unit_pairs_eq A μ h.1 v] at h1
  linarith

/-- The net force of a strict stress on a set `S` of points of `A` that is closed under
diametral partners is zero. In particular the net force on every class of the diametral graph
is zero. -/
theorem IsStrictStress.sum_force_eq_zero {A : Finset ℝ²} {μ : ℝ² → ℝ² → ℝ}
    (h : IsStrictStress A μ) {S : Finset ℝ²} (hSA : S ⊆ A)
    (hS : ∀ p ∈ S, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → q ∈ S) :
    ∑ p ∈ S, force A μ p = 0 := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : ℝ², F = ∑ p ∈ S, force A μ p := ⟨_, rfl⟩
  rw [← hF]
  have h1 := h.sum_force_inner (fun p => if p ∈ S then F else 0) (by
    intro p hp q hq hpq
    have hiff : p ∈ S ↔ q ∈ S :=
      ⟨fun hpS => hS p hpS q hq hpq,
        fun hqS => hS q hqS p hp (by rw [dist_comm]; exact hpq)⟩
    by_cases hpS : p ∈ S
    · rw [if_pos hpS, if_pos (hiff.mp hpS)]
    · rw [if_neg hpS, if_neg (fun hqS => hpS (hiff.mpr hqS))])
  have h2 : ∑ p ∈ A, ⟪force A μ p, if p ∈ S then F else 0⟫_ℝ = ∑ p ∈ S, ⟪force A μ p, F⟫_ℝ := by
    refine (Finset.sum_subset hSA ?_).symm.trans ?_
    · intro p _ hpS
      rw [if_neg hpS, inner_zero_right]
    · exact Finset.sum_congr rfl fun p hpS => by rw [if_pos hpS]
  rw [h2, ← sum_inner, ← hF] at h1
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp h1

/-- The net force of a strict stress at a point of `A` that lies in no diametral pair is zero:
such a point is in equilibrium under strictly positive forces from its unit neighbours. -/
theorem IsStrictStress.force_eq_zero {A : Finset ℝ²} {μ : ℝ² → ℝ² → ℝ}
    (h : IsStrictStress A μ) {p : ℝ²} (hp : p ∈ A)
    (hpd : ∀ q ∈ A, dist p q ≠ diam (A : Set ℝ²)) : force A μ p = 0 := by
  have h1 := h.sum_force_eq_zero (S := {p}) (Finset.singleton_subset_iff.mpr hp) (by
    intro x hx q hq hxq
    rw [Finset.mem_singleton] at hx
    rw [hx] at hxq
    exact absurd hxq (hpd q hq))
  rw [Finset.sum_singleton] at h1
  exact h1

/-- **Strict stress** (item 1 of findings 9.3), with every notion spelled out. For a
contact-minimal triangle-free minimizer `A` there is a symmetric weight `μ` on pairs with
`μ p q > 0` on every unit pair of `A` such that:
* for every field `v` that is constant on the diametral pairs, the sum over the ordered unit
  pairs of `μ p q * ⟪p - q, v p - v q⟫` is zero;
* for every set `S ⊆ A` closed under diametral partners, the sum over `p ∈ S` and the unit
  neighbours `q` of `p` of `μ p q • (p - q)` is zero;
* at every point `p` of `A` in no diametral pair, the sum over the unit neighbours `q` of `p`
  of `μ p q • (p - q)` is zero. -/
theorem strict_stress {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) :
    ∃ μ : ℝ² → ℝ² → ℝ, (∀ p q, μ p q = μ q p) ∧
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 < μ p q) ∧
      (∀ v : ℝ² → ℝ², (∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → v p = v q) →
        ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
          μ z.1 z.2 * ⟪z.1 - z.2, v z.1 - v z.2⟫_ℝ = 0) ∧
      (∀ S : Finset ℝ², S ⊆ A →
        (∀ p ∈ S, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → q ∈ S) →
        ∑ p ∈ S, ∑ q ∈ A.filter (fun q => dist p q = 1), μ p q • (p - q) = 0) ∧
      (∀ p ∈ A, (∀ q ∈ A, dist p q ≠ diam (A : Set ℝ²)) →
        ∑ q ∈ A.filter (fun q => dist p q = 1), μ p q • (p - q) = 0) := by
  obtain ⟨μ, hμ⟩ := exists_isStrictStress hA
  exact ⟨μ, hμ.1, hμ.2.1, hμ.2.2, fun S hSA hS => hμ.sum_force_eq_zero hSA hS,
    fun p hp hpd => hμ.force_eq_zero hp hpd⟩

/- ### Part 4: the count of unit pairs -/

/-- If a linear map `g : V → V'` is injective on the common kernel of finitely many linear
functionals `a e`, `e ∈ s`, on `V`, then `dim V ≤ dim V' + #s`. -/
theorem finrank_le_of_common_kernel {ι V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] [FiniteDimensional ℝ V'] (s : Finset ι)
    (a : ι → V →ₗ[ℝ] ℝ) (g : V →ₗ[ℝ] V')
    (hg : ∀ v : V, (∀ e ∈ s, a e v = 0) → g v = 0 → v = 0) :
    Module.finrank ℝ V ≤ Module.finrank ℝ V' + s.card := by
  have hinj : Function.Injective ((LinearMap.pi fun e : ↥s => a e.1).prod g) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have h1 : (LinearMap.pi fun e : ↥s => a e.1) v = 0 := congrArg Prod.fst hv
    exact hg v (fun e he => congrFun h1 ⟨e, he⟩) (congrArg Prod.snd hv)
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
  omega

/-- If finitely many linear functionals `a e`, `e ∈ s`, on `V` satisfy a linear relation
`∑ e ∈ s, μ e • a e = 0` with some coefficient `μ e₀ ≠ 0`, and a linear map `g : V → V'` is
injective on their common kernel, then `dim V + 1 ≤ dim V' + #s`. -/
theorem finrank_add_one_le_of_relation {ι V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V'] [Module ℝ V'] [FiniteDimensional ℝ V'] (s : Finset ι)
    (a : ι → V →ₗ[ℝ] ℝ) (μ : ι → ℝ) (g : V →ₗ[ℝ] V')
    (hg : ∀ v : V, (∀ e ∈ s, a e v = 0) → g v = 0 → v = 0)
    {e₀ : ι} (he₀ : e₀ ∈ s) (hμ : μ e₀ ≠ 0) (hsum : ∀ v : V, ∑ e ∈ s, μ e * a e v = 0) :
    Module.finrank ℝ V + 1 ≤ Module.finrank ℝ V' + s.card := by
  classical
  have h1 := finrank_le_of_common_kernel (s.erase e₀) a g (fun v hv hgv => by
    have h4 : μ e₀ * a e₀ v + ∑ e ∈ s.erase e₀, μ e * a e v = 0 :=
      (Finset.add_sum_erase s (fun e => μ e * a e v) he₀).trans (hsum v)
    have h5 : ∑ e ∈ s.erase e₀, μ e * a e v = 0 :=
      Finset.sum_eq_zero fun e he => by rw [hv e he, mul_zero]
    rw [h5, add_zero] at h4
    refine hg v (fun e he => ?_) hgv
    by_cases hee : e = e₀
    · rw [hee]
      exact (mul_eq_zero.mp h4).resolve_left hμ
    · exact hv e (Finset.mem_erase.mpr ⟨hee, he⟩))
  rw [Finset.card_erase_of_mem he₀] at h1
  have h2 : 0 < s.card := Finset.card_pos.mpr ⟨e₀, he₀⟩
  omega

/-- A finite set `E` of ordered pairs that is closed under swapping and contains no pair
`(x, x)` is the disjoint union of a set `E'` and its mirror image: `E'` contains `z` or
`z.swap` for every `z ∈ E`, `#E = 2 * #E'`, and a sum over `E` of a function that is invariant
under swapping is twice its sum over `E'`. -/
theorem exists_orientation {α : Type*} (E : Finset (α × α)) (hswap : ∀ z ∈ E, z.swap ∈ E)
    (hne : ∀ z ∈ E, z.1 ≠ z.2) :
    ∃ E' : Finset (α × α), E' ⊆ E ∧ (∀ z ∈ E, z ∈ E' ∨ z.swap ∈ E') ∧ E.card = 2 * E'.card ∧
      ∀ F : α × α → ℝ, (∀ z ∈ E, F z.swap = F z) → ∑ z ∈ E, F z = 2 * ∑ z ∈ E', F z := by
  classical
  let _ : LinearOrder α := Classical.choose (exists_wellFoundedLT α)
  have hmem : ∀ z : α × α, z ∈ E.filter (fun z => ¬ z.1 < z.2) ↔
      Equiv.prodComm α α z ∈ E.filter (fun z => z.1 < z.2) := by
    intro z
    rw [Finset.mem_filter, Finset.mem_filter]
    show z ∈ E ∧ ¬ z.1 < z.2 ↔ z.swap ∈ E ∧ z.2 < z.1
    constructor
    · rintro ⟨hz, hlt⟩
      exact ⟨hswap z hz, lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (hne z hz))⟩
    · rintro ⟨hz, hlt⟩
      have hz' : z.swap.swap ∈ E := hswap _ hz
      exact ⟨hz', not_lt.mpr (le_of_lt hlt)⟩
  refine ⟨E.filter (fun z => z.1 < z.2), Finset.filter_subset _ _, fun z hz => ?_, ?_,
    fun F hF => ?_⟩
  · by_cases h : z.1 < z.2
    · exact Or.inl (Finset.mem_filter.mpr ⟨hz, h⟩)
    · exact Or.inr ((hmem z).mp (Finset.mem_filter.mpr ⟨hz, h⟩))
  · have h1 := Finset.card_filter_add_card_filter_not (s := E) (fun z : α × α => z.1 < z.2)
    have h2 := Finset.card_equiv (Equiv.prodComm α α) hmem
    omega
  · have h1 := Finset.sum_filter_add_sum_filter_not E (fun z : α × α => z.1 < z.2) F
    have h2 : ∑ z ∈ E.filter (fun z => ¬ z.1 < z.2), F z
        = ∑ z ∈ E.filter (fun z => z.1 < z.2), F z :=
      Finset.sum_equiv (Equiv.prodComm α α) hmem
        (fun z hz => (hF z (Finset.mem_filter.mp hz).1).symm)
    linarith

/-- The space of maps from a finite type `ι` to the plane has dimension `2 * #ι`. -/
lemma finrank_fun_plane (ι : Type*) [Finite ι] :
    Module.finrank ℝ (ι → ℝ²) = 2 * Nat.card ι := by
  have := Fintype.ofFinite ι
  rw [Module.finrank_pi_fintype ℝ, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    finrank_euclideanSpace_fin, Nat.card_eq_fintype_card, mul_comm]

/-- The space of real functions on a finite type `ι` has dimension `#ι`. -/
lemma finrank_fun_real (ι : Type*) [Finite ι] : Module.finrank ℝ (ι → ℝ) = Nat.card ι := by
  have := Fintype.ofFinite ι
  rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- Extension by zero as a linear map: a function `w` on `ι` and a map `c : S → ι` give the
field that is `w (c p)` at the points `p` of `S` and `0` at all other points. -/
lemma exists_extension {ι M : Type*} [AddCommGroup M] [Module ℝ M] (S : Finset ℝ²)
    (c : S → ι) :
    ∃ L : (ι → M) →ₗ[ℝ] (ℝ² → M),
      (∀ (w : ι → M) (p : ℝ²) (hp : p ∈ S), L w p = w (c ⟨p, hp⟩)) ∧
      ∀ (w : ι → M) (p : ℝ²), p ∉ S → L w p = 0 := by
  classical
  exact ⟨{ toFun := fun w p => if h : p ∈ S then w (c ⟨p, h⟩) else 0
           map_add' := fun w w' => funext fun p => by by_cases h : p ∈ S <;> simp [h]
           map_smul' := fun a w => funext fun p => by by_cases h : p ∈ S <;> simp [h] },
    fun w p hp => dif_pos hp, fun w p hp => dif_neg hp⟩

/-- The functional `f ↦ f p - f q` on real functions on the plane. -/
noncomputable def diffFun (p q : ℝ²) : (ℝ² → ℝ) →ₗ[ℝ] ℝ where
  toFun f := f p - f q
  map_add' f g := by rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  map_smul' c f := by rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, RingHom.id_apply]

/-- The classes of the diametral graph of `A` on a set `S` of points: the points of `S` up to
the equivalence relation generated by the pairs at distance `diam A` (see
`diamClassIn_eq_iff`). -/
abbrev DiamClassIn (A S : Finset ℝ²) : Type :=
  Quot (fun p q : S => dist (p : ℝ²) q = diam (A : Set ℝ²))

/-- The connected components, on a set `S` of points, of the union of the unit-distance graph
and the diametral graph of `A`: the points of `S` up to the equivalence relation generated by
the pairs at distance `1` or `diam A` (see `contactComponentIn_eq_iff`). -/
abbrev ContactComponentIn (A S : Finset ℝ²) : Type :=
  Quot (fun p q : S => dist (p : ℝ²) q = 1 ∨ dist (p : ℝ²) q = diam (A : Set ℝ²))

/-- The classes of the diametral graph of `A`. -/
abbrev DiamClass (A : Finset ℝ²) : Type := DiamClassIn A A

/-- The connected components of the union of the unit-distance graph and the diametral graph
of `A`. -/
abbrev ContactComponent (A : Finset ℝ²) : Type := ContactComponentIn A A

lemma diamClassIn_eq_iff {A S : Finset ℝ²} (p q : S) :
    (Quot.mk _ p : DiamClassIn A S) = Quot.mk _ q ↔
      Relation.EqvGen (fun p q : S => dist (p : ℝ²) q = diam (A : Set ℝ²)) p q := Quot.eq

lemma contactComponentIn_eq_iff {A S : Finset ℝ²} (p q : S) :
    (Quot.mk _ p : ContactComponentIn A S) = Quot.mk _ q ↔
      Relation.EqvGen
        (fun p q : S => dist (p : ℝ²) q = 1 ∨ dist (p : ℝ²) q = diam (A : Set ℝ²)) p q :=
  Quot.eq

/-- Every component is a union of classes, so there are at most as many components as
classes. -/
lemma card_contactComponentIn_le (A S : Finset ℝ²) :
    Nat.card (ContactComponentIn A S) ≤ Nat.card (DiamClassIn A S) := by
  refine Nat.card_le_card_of_surjective
    (Quot.lift (fun p : S => (Quot.mk _ p : ContactComponentIn A S))
      (fun _ _ h => Quot.sound (Or.inr h)) : DiamClassIn A S → ContactComponentIn A S)
    fun κ => ?_
  obtain ⟨p, rfl⟩ := Quot.exists_rep κ
  exact ⟨Quot.mk _ p, rfl⟩

/-- A graph has at least `#vertices - #edges` components. Here for the graph on `S` of the
pairs at distance `diam A ≠ 0`: if `d` is the number of unordered such pairs in `S`, then
`#S ≤ #classes + d`. -/
theorem card_le_card_diamClassIn_add {A S : Finset ℝ²} (hd : diam (A : Set ℝ²) ≠ 0) :
    ∃ d : ℕ, ((S ×ˢ S).filter (fun z => dist z.1 z.2 = diam (A : Set ℝ²))).card = 2 * d ∧
      S.card ≤ Nat.card (DiamClassIn A S) + d := by
  classical
  have hE : ∀ z : ℝ² × ℝ², z ∈ (S ×ˢ S).filter (fun z => dist z.1 z.2 = diam (A : Set ℝ²)) ↔
      z.1 ∈ S ∧ z.2 ∈ S ∧ dist z.1 z.2 = diam (A : Set ℝ²) := fun z => by
    rw [Finset.mem_filter, Finset.mem_product, and_assoc]
  obtain ⟨E', -, hor, hcard, -⟩ :=
    exists_orientation ((S ×ˢ S).filter (fun z => dist z.1 z.2 = diam (A : Set ℝ²)))
      (fun z hz => by
        obtain ⟨h1, h2, h3⟩ := (hE z).mp hz
        exact (hE _).mpr ⟨h2, h1, (dist_comm _ _).trans h3⟩)
      (fun z hz h => by
        have h3 := ((hE z).mp hz).2.2
        rw [h, dist_self] at h3
        exact hd h3.symm)
  obtain ⟨X, hX, -⟩ := exists_extension (M := ℝ) S (fun p : S => p)
  have key := finrank_le_of_common_kernel E' (fun z : ℝ² × ℝ² => (diffFun z.1 z.2).comp X)
    (LinearMap.funLeft ℝ ℝ (fun κ : DiamClassIn A S => Quot.out κ))
    (fun f hf hσ => by
      have hK : ∀ a b : S, dist (a : ℝ²) b = diam (A : Set ℝ²) → f a = f b := by
        intro a b h
        have hX1 : X f a.1 - X f b.1 = 0 := by
          rcases hor (a.1, b.1) ((hE _).mpr ⟨a.2, b.2, h⟩) with h' | h'
          · exact hf _ h'
          · have h1 : X f b.1 - X f a.1 = 0 := hf _ h'
            linarith
        rw [hX f a.1 a.2, hX f b.1 b.2] at hX1
        exact sub_eq_zero.mp hX1
      obtain ⟨f', hf'⟩ : ∃ f' : DiamClassIn A S → ℝ, ∀ a : S, f' (Quot.mk _ a) = f a :=
        ⟨Quot.lift f hK, fun _ => rfl⟩
      funext a
      have h1 : f' (Quot.mk _ (Quot.out (Quot.mk _ a : DiamClassIn A S))) = f' (Quot.mk _ a) :=
        congrArg f' (Quot.out_eq _)
      rw [hf', hf'] at h1
      have h2 : f (Quot.out (Quot.mk _ a : DiamClassIn A S)) = 0 := congrFun hσ (Quot.mk _ a)
      exact h1.symm.trans h2)
  have hS : Nat.card S = S.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [finrank_fun_real, finrank_fun_real, hS] at key
  exact ⟨E'.card, hcard, key⟩

/-- **The count** (item 2 of findings 9.3), for a set `S` of points of a contact-minimal
triangle-free minimizer `A` that is closed under unit partners and diametral partners (a union
of components) and contains a unit pair. Let `S` have `m` unordered unit pairs (so
`unitPairs S = 2 * m`), `c` classes of the diametral graph and `k` components of the union of
the unit graph and the diametral graph. Then `2 * c + 1 ≤ m + 2 * k`, that is
`m ≥ 2 * (c - k) + 1`.

Proof: the fields that vanish outside `S` and are constant on the classes in `S` form a space
of dimension `2 * c`. By (★), such a field in the common kernel of the `m` functionals
`v ↦ ⟪p - q, v p - v q⟫` of the unit pairs in `S` is constant on the components, and these
fields form a space of dimension `2 * k`. The strict stress is a linear relation with nonzero
coefficients among the `m` functionals, and `m ≥ 1`, so their common kernel has codimension at
most `m - 1`. -/
theorem unit_pair_count_of_closed {n : ℕ} {A S : Finset ℝ²} (hA : IsContactMinimal n A)
    (hSA : S ⊆ A)
    (hS : ∀ p ∈ S, ∀ q ∈ A, dist p q = 1 ∨ dist p q = diam (A : Set ℝ²) → q ∈ S)
    (hne : ∃ p ∈ S, ∃ q ∈ S, dist p q = 1) :
    ∃ m : ℕ, unitPairs S = 2 * m ∧
      2 * Nat.card (DiamClassIn A S) + 1 ≤ m + 2 * Nat.card (ContactComponentIn A S) := by
  classical
  obtain ⟨μ, hμsymm, hμpos, hμsum⟩ := exists_isStrictStress hA
  obtain ⟨p₀, hp₀, q₀, hq₀, hpq₀⟩ := hne
  have hE : ∀ (B : Finset ℝ²) (z : ℝ² × ℝ²),
      z ∈ (B ×ˢ B).filter (fun z => dist z.1 z.2 = 1) ↔
        z.1 ∈ B ∧ z.2 ∈ B ∧ dist z.1 z.2 = 1 := fun B z => by
    rw [Finset.mem_filter, Finset.mem_product, and_assoc]
  have hS' : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 ∨ dist p q = diam (A : Set ℝ²) →
      (p ∈ S ↔ q ∈ S) := fun p hp q hq h =>
    ⟨fun hpS => hS p hpS q hq h, fun hqS => hS q hqS p hp (by rw [dist_comm q p]; exact h)⟩
  obtain ⟨E', hsub, hor, hcard, hsumE⟩ :=
    exists_orientation ((S ×ˢ S).filter (fun z => dist z.1 z.2 = 1))
      (fun z hz => by
        obtain ⟨h1, h2, h3⟩ := (hE S z).mp hz
        exact (hE S _).mpr ⟨h2, h1, (dist_comm _ _).trans h3⟩)
      (fun z hz h => by
        have h3 := ((hE S z).mp hz).2.2
        rw [h, dist_self] at h3
        exact zero_ne_one h3)
  obtain ⟨L, hL, hL0⟩ := exists_extension (M := ℝ²) S
    (fun p : S => (Quot.mk _ p : DiamClassIn A S))
  have hLD : ∀ (w : DiamClassIn A S → ℝ²), ∀ p ∈ A, ∀ q ∈ A,
      dist p q = diam (A : Set ℝ²) → L w p = L w q := by
    intro w p hp q hq h
    by_cases hpS : p ∈ S
    · have hqS : q ∈ S := (hS' p hp q hq (Or.inr h)).mp hpS
      rw [hL w p hpS, hL w q hqS]
      exact congrArg w (Quot.sound h)
    · have hqS : q ∉ S := fun hqS => hpS ((hS' p hp q hq (Or.inr h)).mpr hqS)
      rw [hL0 w p hpS, hL0 w q hqS]
  have hLU : ∀ (w : DiamClassIn A S → ℝ²), ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → p ∉ S →
      L w p - L w q = 0 := by
    intro w p hp q hq h hpS
    have hqS : q ∉ S := fun hqS => hpS ((hS' p hp q hq (Or.inl h)).mpr hqS)
    rw [hL0 w p hpS, hL0 w q hqS, sub_zero]
  have hsum : ∀ w : DiamClassIn A S → ℝ²,
      ∑ z ∈ E', μ z.1 z.2 * ((edgeFun z.1 z.2).comp L) w = 0 := by
    intro w
    have h1 := hμsum (L w) (hLD w)
    have h0 : ∑ z ∈ (S ×ˢ S).filter (fun z => dist z.1 z.2 = 1),
          μ z.1 z.2 * ⟪z.1 - z.2, L w z.1 - L w z.2⟫_ℝ
        = ∑ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1),
          μ z.1 z.2 * ⟪z.1 - z.2, L w z.1 - L w z.2⟫_ℝ := by
      refine Finset.sum_subset (fun z hz => ?_) (fun z hz hzS => ?_)
      · obtain ⟨h1, h2, h3⟩ := (hE S z).mp hz
        exact (hE A z).mpr ⟨hSA h1, hSA h2, h3⟩
      · obtain ⟨h1, h2, h3⟩ := (hE A z).mp hz
        have hpS : z.1 ∉ S := fun hpS =>
          hzS ((hE S z).mpr ⟨hpS, (hS' z.1 h1 z.2 h2 (Or.inl h3)).mp hpS, h3⟩)
        rw [hLU w z.1 h1 z.2 h2 h3 hpS, inner_zero_right, mul_zero]
    have h2 := hsumE (fun z => μ z.1 z.2 * ⟪z.1 - z.2, L w z.1 - L w z.2⟫_ℝ)
      (fun z _ => by
        show μ z.2 z.1 * ⟪z.2 - z.1, L w z.2 - L w z.1⟫_ℝ = _
        rw [hμsymm z.2 z.1, ← neg_sub z.1 z.2, ← neg_sub (L w z.1) (L w z.2),
          inner_neg_neg])
    show ∑ z ∈ E', μ z.1 z.2 * ⟪z.1 - z.2, L w z.1 - L w z.2⟫_ℝ = 0
    linarith
  have hg : ∀ w : DiamClassIn A S → ℝ²,
      (∀ z ∈ E', ((edgeFun z.1 z.2).comp L) w = 0) →
      LinearMap.funLeft ℝ ℝ²
        (fun κ : ContactComponentIn A S => (Quot.mk _ (Quot.out κ) : DiamClassIn A S)) w = 0 →
      w = 0 := by
    intro w hw hσ
    have hu : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → L w p = L w q := by
      refine perturbation hA (L w) (fun p hp q hq hpq => ?_) (hLD w)
      by_cases hpS : p ∈ S
      · have hqS : q ∈ S := (hS' p hp q hq (Or.inl hpq)).mp hpS
        rcases hor (p, q) ((hE S _).mpr ⟨hpS, hqS, hpq⟩) with h | h
        · have h0 : ⟪p - q, L w p - L w q⟫_ℝ = 0 := hw _ h
          exact le_of_eq h0.symm
        · have h0 : ⟪q - p, L w q - L w p⟫_ℝ = 0 := hw _ h
          have h1 : ⟪p - q, L w p - L w q⟫_ℝ = ⟪q - p, L w q - L w p⟫_ℝ := by
            rw [← neg_sub q p, ← neg_sub (L w q) (L w p), inner_neg_neg]
          exact le_of_eq (h1.trans h0).symm
      · have h0 : ⟪p - q, L w p - L w q⟫_ℝ = 0 := by
          rw [hLU w p hp q hq hpq hpS, inner_zero_right]
        exact le_of_eq h0.symm
    have hK : ∀ a b : S,
        (dist (a : ℝ²) b = 1 ∨ dist (a : ℝ²) b = diam (A : Set ℝ²)) →
        w (Quot.mk _ a) = w (Quot.mk _ b) := by
      intro a b h
      rcases h with h | h
      · have h1 := hu a.1 (hSA a.2) b.1 (hSA b.2) h
        rw [hL w a.1 a.2, hL w b.1 b.2] at h1
        exact h1
      · exact congrArg w (Quot.sound h)
    obtain ⟨f, hf⟩ : ∃ f : ContactComponentIn A S → ℝ²,
        ∀ a : S, f (Quot.mk _ a) = w (Quot.mk _ a) :=
      ⟨Quot.lift (fun a : S => w (Quot.mk _ a)) hK, fun _ => rfl⟩
    funext c
    obtain ⟨p, rfl⟩ := Quot.exists_rep c
    have h1 : f (Quot.mk _ (Quot.out (Quot.mk _ p : ContactComponentIn A S)))
        = f (Quot.mk _ p) := congrArg f (Quot.out_eq _)
    rw [hf, hf] at h1
    have h2 : w (Quot.mk _ (Quot.out (Quot.mk _ p : ContactComponentIn A S))) = 0 :=
      congrFun hσ (Quot.mk _ p)
    exact h1.symm.trans h2
  obtain ⟨e₀, he₀⟩ : ∃ e₀, e₀ ∈ E' :=
    (hor (p₀, q₀) ((hE S _).mpr ⟨hp₀, hq₀, hpq₀⟩)).elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
  have hμ₀ : μ e₀.1 e₀.2 ≠ 0 := by
    obtain ⟨h1, h2, h3⟩ := (hE S e₀).mp (hsub he₀)
    exact ne_of_gt (hμpos _ (hSA h1) _ (hSA h2) h3)
  have key := finrank_add_one_le_of_relation E'
    (fun z : ℝ² × ℝ² => (edgeFun z.1 z.2).comp L) (fun z => μ z.1 z.2)
    (LinearMap.funLeft ℝ ℝ²
      (fun κ : ContactComponentIn A S => (Quot.mk _ (Quot.out κ) : DiamClassIn A S)))
    hg he₀ hμ₀ hsum
  rw [finrank_fun_plane, finrank_fun_plane] at key
  have key' : 2 * Nat.card (DiamClassIn A S) + 1
      ≤ 2 * Nat.card (ContactComponentIn A S) + E'.card := key
  exact ⟨E'.card, hcard, by omega⟩

/-- **The count** for the whole set: a contact-minimal triangle-free minimizer with `m`
unordered unit pairs, `c` classes and `k` components has `2 * c + 1 ≤ m + 2 * k`. No side
condition is needed. -/
theorem unit_pair_count {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) :
    ∃ m : ℕ, unitPairs A = 2 * m ∧
      2 * Nat.card (DiamClass A) + 1 ≤ m + 2 * Nat.card (ContactComponent A) :=
  unit_pair_count_of_closed hA (Finset.Subset.refl A) (fun _ _ _ hq _ => hq) hA.1.2.1.2

/-- The count with a subtraction: `m ≥ 2 * (c - k) + 1` for the number `m` of unordered unit
pairs, the number `c` of classes and the number `k` of components. -/
theorem unit_pair_count_sub {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) :
    ∃ m : ℕ, unitPairs A = 2 * m ∧
      2 * (Nat.card (DiamClass A) - Nat.card (ContactComponent A)) + 1 ≤ m := by
  obtain ⟨m, h1, h2⟩ := unit_pair_count hA
  have h3 : Nat.card (ContactComponent A) ≤ Nat.card (DiamClass A) :=
    card_contactComponentIn_le A A
  exact ⟨m, h1, by omega⟩

/-- The count for the number `unitPairs A` of ordered unit pairs. -/
theorem unitPairs_ge {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) :
    4 * Nat.card (DiamClass A) + 2 ≤ unitPairs A + 4 * Nat.card (ContactComponent A) := by
  obtain ⟨m, h1, h2⟩ := unit_pair_count hA
  omega

/-- The count in terms of the number of points: with `m` unordered unit pairs, `d` unordered
diametral pairs and `k` components, `m ≥ 2 * (#A - d - k) + 1`. -/
theorem unit_pair_count_card {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) :
    ∃ m d : ℕ, unitPairs A = 2 * m ∧ diamPairs A = 2 * d ∧
      2 * A.card + 1 ≤ m + 2 * d + 2 * Nat.card (ContactComponent A) := by
  obtain ⟨m, h1, h2⟩ := unit_pair_count hA
  have hd : diam (A : Set ℝ²) ≠ 0 := (lt_of_lt_of_le zero_lt_one (one_le_diam hA.1.2.1)).ne'
  obtain ⟨d, h3, h4⟩ := card_le_card_diamClassIn_add (A := A) (S := A) hd
  have h5 : A.card ≤ Nat.card (DiamClass A) + d := h4
  exact ⟨m, d, h1, h3, by omega⟩

/- ### Part 5: free points and skeleton -/

/-- **Free points and skeleton** (item 3 of findings 9.3). If a set `S` of points of a
contact-minimal triangle-free minimizer `A` is closed under unit partners and contains a unit
pair, then some point of `S` is an endpoint of a diametral pair of `A`.

Proof: otherwise the field that is the identity on `S` and zero elsewhere (a dilation of `S`)
satisfies the hypotheses of (★) and moves the two ends of a unit pair of `S` differently. -/
theorem exists_diam_pair_of_unit_closed {n : ℕ} {A S : Finset ℝ²} (hA : IsContactMinimal n A)
    (hSA : S ⊆ A) (hS : ∀ p ∈ S, ∀ q ∈ A, dist p q = 1 → q ∈ S)
    (hne : ∃ p ∈ S, ∃ q ∈ S, dist p q = 1) :
    ∃ p ∈ S, ∃ q ∈ A, dist p q = diam (A : Set ℝ²) := by
  classical
  by_contra hcon
  obtain ⟨p₀, hp₀, q₀, hq₀, hpq₀⟩ := hne
  have hiff : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → (p ∈ S ↔ q ∈ S) := fun p hp q hq h =>
    ⟨fun hpS => hS p hpS q hq h, fun hqS => hS q hqS p hp ((dist_comm q p).trans h)⟩
  have h1 : (if p₀ ∈ S then p₀ else 0) = (if q₀ ∈ S then q₀ else 0) :=
    perturbation hA (fun p => if p ∈ S then p else 0)
      (fun p hp q hq hpq => by
        show 0 ≤ ⟪p - q, (if p ∈ S then p else 0) - (if q ∈ S then q else 0)⟫_ℝ
        by_cases hpS : p ∈ S
        · rw [if_pos hpS, if_pos ((hiff p hp q hq hpq).mp hpS)]
          exact real_inner_self_nonneg
        · have hqS : q ∉ S := fun hqS => hpS ((hiff p hp q hq hpq).mpr hqS)
          have h0 : ⟪p - q, (0 : ℝ²) - 0⟫_ℝ = 0 := by rw [sub_zero, inner_zero_right]
          rw [if_neg hpS, if_neg hqS]
          exact le_of_eq h0.symm)
      (fun p hp q hq hpq => by
        have hpS : p ∉ S := fun hpS => hcon ⟨p, hpS, q, hq, hpq⟩
        have hqS : q ∉ S := fun hqS => hcon ⟨q, hqS, p, hp, (dist_comm q p).trans hpq⟩
        show (if p ∈ S then p else 0) = (if q ∈ S then q else 0)
        rw [if_neg hpS, if_neg hqS])
      p₀ (hSA hp₀) q₀ (hSA hq₀) hpq₀
  rw [if_pos hp₀, if_pos hq₀] at h1
  rw [h1, dist_self] at hpq₀
  exact zero_ne_one hpq₀

/-- A set of points of `A` that is closed under unit and diametral partners (a union of
components) and contains a unit pair contains a diametral pair. -/
theorem exists_diam_pair_of_closed {n : ℕ} {A S : Finset ℝ²} (hA : IsContactMinimal n A)
    (hSA : S ⊆ A)
    (hS : ∀ p ∈ S, ∀ q ∈ A, dist p q = 1 ∨ dist p q = diam (A : Set ℝ²) → q ∈ S)
    (hne : ∃ p ∈ S, ∃ q ∈ S, dist p q = 1) :
    ∃ p ∈ S, ∃ q ∈ S, dist p q = diam (A : Set ℝ²) := by
  obtain ⟨p, hp, q, hq, h⟩ := exists_diam_pair_of_unit_closed hA hSA
    (fun p hp q hq h => hS p hp q hq (Or.inl h)) hne
  exact ⟨p, hp, q, hS p hp q hq (Or.inr h), h⟩

/-- Every point of `A` with a unit neighbour is joined by a chain of unit pairs of `A` to an
endpoint of a diametral pair of `A`. So a point of a contact-minimal triangle-free minimizer
is a free point (no unit neighbour) or lies in a component that contains a diametral pair. -/
theorem exists_unit_chain_to_diam_pair {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
    {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A) (hpq : dist p q = 1) :
    ∃ p' ∈ A, ∃ q' ∈ A, dist p' q' = diam (A : Set ℝ²) ∧
      Relation.ReflTransGen (fun a b : ℝ² => b ∈ A ∧ dist a b = 1) p p' := by
  classical
  obtain ⟨p', hp', q', hq', h⟩ := exists_diam_pair_of_unit_closed hA
    (S := A.filter (Relation.ReflTransGen (fun a b : ℝ² => b ∈ A ∧ dist a b = 1) p))
    (Finset.filter_subset _ _)
    (fun x hx y hy hxy =>
      Finset.mem_filter.mpr ⟨hy, (Finset.mem_filter.mp hx).2.tail ⟨hy, hxy⟩⟩)
    ⟨p, Finset.mem_filter.mpr ⟨hp, Relation.ReflTransGen.refl⟩, q,
      Finset.mem_filter.mpr ⟨hq, Relation.ReflTransGen.single ⟨hq, hpq⟩⟩, hpq⟩
  exact ⟨p', (Finset.mem_filter.mp hp').1, q', hq', h, (Finset.mem_filter.mp hp').2⟩

/-- Points joined by a chain of unit pairs of `A` lie in the same component. -/
lemma contactComponent_eq_of_chain {A : Finset ℝ²} {p x : ℝ²} (hp : p ∈ A)
    (h : Relation.ReflTransGen (fun a b : ℝ² => b ∈ A ∧ dist a b = 1) p x) :
    ∃ hx : x ∈ A, (Quot.mk _ ⟨x, hx⟩ : ContactComponent A) = Quot.mk _ ⟨p, hp⟩ := by
  induction h with
  | refl => exact ⟨hp, rfl⟩
  | tail _ hbc ih =>
    obtain ⟨hb, hb'⟩ := ih
    have h1 : (Quot.mk _ ⟨_, hbc.1⟩ : ContactComponent A) = Quot.mk _ ⟨_, hb⟩ :=
      Quot.sound (Or.inl ((dist_comm _ _).trans hbc.2))
    exact ⟨hbc.1, h1.trans hb'⟩

/-- **Components.** A contact-minimal triangle-free minimizer has at most `d + f` components,
where `d` is the number of unordered diametral pairs and `f` the number of free points (the
points with no unit neighbour and no diametral partner): every component is a free point or
contains a diametral pair. -/
theorem card_contactComponent_le_add {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) :
    ∃ d : ℕ, diamPairs A = 2 * d ∧ Nat.card (ContactComponent A) ≤ d +
      (A.filter (fun p => ∀ q ∈ A, dist p q ≠ 1 ∧ dist p q ≠ diam (A : Set ℝ²))).card := by
  obtain ⟨F, hF⟩ : ∃ F : Finset ℝ², F =
      A.filter (fun p => ∀ q ∈ A, dist p q ≠ 1 ∧ dist p q ≠ diam (A : Set ℝ²)) := ⟨_, rfl⟩
  rw [← hF]
  have hd0 : diam (A : Set ℝ²) ≠ 0 := (lt_of_lt_of_le zero_lt_one (one_le_diam hA.1.2.1)).ne'
  have hE : ∀ z : ℝ² × ℝ², z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 = diam (A : Set ℝ²)) ↔
      z.1 ∈ A ∧ z.2 ∈ A ∧ dist z.1 z.2 = diam (A : Set ℝ²) := fun z => by
    rw [Finset.mem_filter, Finset.mem_product, and_assoc]
  obtain ⟨E', hsub, hor, hcard, -⟩ :=
    exists_orientation ((A ×ˢ A).filter (fun z => dist z.1 z.2 = diam (A : Set ℝ²)))
      (fun z hz => by
        obtain ⟨h1, h2, h3⟩ := (hE z).mp hz
        exact (hE _).mpr ⟨h2, h1, (dist_comm _ _).trans h3⟩)
      (fun z hz h => by
        have h3 := ((hE z).mp hz).2.2
        rw [h, dist_self] at h3
        exact hd0 h3.symm)
  have hFA : ∀ p ∈ F, p ∈ A := fun p hp => by
    rw [hF] at hp
    exact (Finset.mem_filter.mp hp).1
  have hE'A : ∀ z ∈ E', z.1 ∈ A := fun z hz => ((hE z).mp (hsub hz)).1
  have hsurj : Function.Surjective (fun x : F ⊕ E' => Sum.elim
      (fun p : F => (Quot.mk _ ⟨p.1, hFA p.1 p.2⟩ : ContactComponent A))
      (fun z : E' => (Quot.mk _ ⟨z.1.1, hE'A z.1 z.2⟩ : ContactComponent A)) x) := by
    intro κ
    obtain ⟨p, rfl⟩ := Quot.exists_rep κ
    by_cases hfree : ∀ q ∈ A, dist p.1 q ≠ 1 ∧ dist p.1 q ≠ diam (A : Set ℝ²)
    · have hpF : p.1 ∈ F := by
        rw [hF]
        exact Finset.mem_filter.mpr ⟨p.2, hfree⟩
      exact ⟨Sum.inl ⟨p.1, hpF⟩, rfl⟩
    · obtain ⟨a, ha, b, hb, hab, hcomp⟩ : ∃ a, ∃ ha : a ∈ A, ∃ b ∈ A,
          dist a b = diam (A : Set ℝ²) ∧
            (Quot.mk _ ⟨a, ha⟩ : ContactComponent A) = Quot.mk _ p := by
        have hex : ∃ q ∈ A, dist p.1 q = 1 ∨ dist p.1 q = diam (A : Set ℝ²) := by
          by_contra hno
          exact hfree fun q hq =>
            ⟨fun h => hno ⟨q, hq, Or.inl h⟩, fun h => hno ⟨q, hq, Or.inr h⟩⟩
        obtain ⟨q, hq, h | h⟩ := hex
        · obtain ⟨a, -, b, hb, hab, hchain⟩ := exists_unit_chain_to_diam_pair hA p.2 hq h
          obtain ⟨ha, hcomp⟩ := contactComponent_eq_of_chain p.2 hchain
          exact ⟨a, ha, b, hb, hab, hcomp⟩
        · exact ⟨p.1, p.2, q, hq, h, rfl⟩
      rcases hor (a, b) ((hE _).mpr ⟨ha, hb, hab⟩) with h | h
      · exact ⟨Sum.inr ⟨(a, b), h⟩, hcomp⟩
      · have h1 : (Quot.mk _ ⟨b, hb⟩ : ContactComponent A) = Quot.mk _ ⟨a, ha⟩ :=
          Quot.sound (Or.inr ((dist_comm _ _).trans hab))
        exact ⟨Sum.inr ⟨(b, a), h⟩, h1.trans hcomp⟩
  have h1 : Nat.card (ContactComponent A) ≤ Nat.card (F ⊕ E') :=
    Nat.card_le_card_of_surjective _ hsurj
  have hcF : Nat.card F = F.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hcE : Nat.card E' = E'.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [Nat.card_sum, hcF, hcE] at h1
  exact ⟨E'.card, hcard, by omega⟩

/-- **The count without quotients.** With `m` unordered unit pairs, `d` unordered diametral
pairs and `f` free points (no unit neighbour and no diametral partner):
`2 * #A + 1 ≤ m + 4 * d + 2 * f`, that is `m ≥ 2 * (#A - f) - 4 * d + 1`. -/
theorem unit_pair_count_free {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) :
    ∃ m d : ℕ, unitPairs A = 2 * m ∧ diamPairs A = 2 * d ∧ 2 * A.card + 1 ≤ m + 4 * d +
      2 * (A.filter (fun p => ∀ q ∈ A, dist p q ≠ 1 ∧ dist p q ≠ diam (A : Set ℝ²))).card := by
  obtain ⟨m, d, h1, h2, h3⟩ := unit_pair_count_card hA
  obtain ⟨d', h4, h5⟩ := card_contactComponent_le_add hA
  exact ⟨m, d, h1, h2, by omega⟩

/- ### Part 6: every endpoint of a diametral pair has a unit neighbour (S7 (a) of E-04) -/

/-- Two diametral partners `b`, `r` of a point `p` satisfy `0 < ⟪b - p, r - p⟫`: the angle at
`p` between them is at most 60 degrees, because `dist b r ≤ diam A`. -/
lemma inner_pos_of_diam_partners {A : Finset ℝ²} (hd : 0 < diam (A : Set ℝ²)) {p b r : ℝ²}
    (hb : b ∈ A) (hr : r ∈ A) (hpb : dist p b = diam (A : Set ℝ²))
    (hpr : dist p r = diam (A : Set ℝ²)) : 0 < ⟪b - p, r - p⟫_ℝ := by
  have h1 : ‖b - p‖ = diam (A : Set ℝ²) := by
    rw [← dist_eq_norm, dist_comm]
    exact hpb
  have h2 : ‖r - p‖ = diam (A : Set ℝ²) := by
    rw [← dist_eq_norm, dist_comm]
    exact hpr
  have h3 : ‖(b - p) - (r - p)‖ ≤ diam (A : Set ℝ²) := by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
    exact dist_le_diam_of_mem A.finite_toSet.isBounded hb hr
  have h4 := norm_sub_sq_real (b - p) (r - p)
  rw [h1, h2] at h4
  have h5 : ‖(b - p) - (r - p)‖ ^ 2 ≤ diam (A : Set ℝ²) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h3 2
  have h6 : 0 < diam (A : Set ℝ²) ^ 2 := pow_pos hd 2
  linarith

/-- **Every endpoint of a diametral pair has a unit neighbour** (statement S7 (a) of
the project log E-04). Otherwise move the endpoint `p` towards its partner `q` and nothing else: no
unit pair contains `p`, and every diametral pair at `p` gets strictly shorter to first order,
which `E99.ContactMinimal.perturbation_strong` excludes. -/
theorem exists_unit_neighbour_of_diam_pair {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
    {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A) (hpq : dist p q = diam (A : Set ℝ²)) :
    ∃ r ∈ A, dist p r = 1 := by
  classical
  by_contra hno
  have hno' : ∀ r ∈ A, dist p r ≠ 1 := fun r hr h => hno ⟨r, hr, h⟩
  have hd : 0 < diam (A : Set ℝ²) := lt_of_lt_of_le zero_lt_one (one_le_diam hA.1.2.1)
  have hne : ∀ b : ℝ², dist p b = diam (A : Set ℝ²) → b ≠ p := by
    intro b hb hbp
    rw [hbp, dist_self] at hb
    exact hd.ne hb
  obtain ⟨v, hv⟩ : ∃ v : ℝ² → ℝ², v = fun x => if x = p then q - p else 0 := ⟨_, rfl⟩
  have hvp : v p = q - p := by
    rw [hv]
    exact if_pos rfl
  have hvn : ∀ x, x ≠ p → v x = 0 := fun x hx => by
    rw [hv]
    exact if_neg hx
  have hunit : ∀ a ∈ A, ∀ b ∈ A, dist a b = 1 → 0 ≤ ⟪a - b, v a - v b⟫_ℝ := by
    intro a ha b hb hab
    have hap : a ≠ p := fun h => hno' b hb (by rw [← h]; exact hab)
    have hbp : b ≠ p := fun h => hno' a ha (by rw [← h, dist_comm]; exact hab)
    simp only [hvn a hap, hvn b hbp, sub_zero, inner_zero_right, le_refl]
  have hdiam : ∀ a ∈ A, ∀ b ∈ A, dist a b = diam (A : Set ℝ²) →
      v a = v b ∨ ⟪a - b, v a - v b⟫_ℝ < 0 := by
    intro a ha b hb hab
    by_cases hap : a = p
    · rw [hap] at hab ⊢
      have h := inner_pos_of_diam_partners hd hb hq hab hpq
      right
      rw [hvp, hvn b (hne b hab), sub_zero, ← neg_sub b p, inner_neg_left]
      linarith
    · by_cases hbp : b = p
      · rw [hbp] at hab ⊢
        have h := inner_pos_of_diam_partners hd ha hq ((dist_comm _ _).trans hab) hpq
        right
        rw [hvn a hap, hvp, zero_sub, inner_neg_right]
        linarith
      · left
        rw [hvn a hap, hvn b hbp]
  have key := (perturbation_strong hA v hunit hdiam).2 p hp q hq hpq
  rw [hvp, hvn q (hne q hpq)] at key
  exact hne q hpq (sub_eq_zero.mp key)

/-- The free points (no unit neighbour and no diametral partner) of a contact-minimal minimizer
are exactly its points with no unit neighbour. -/
theorem filter_free_eq {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) :
    A.filter (fun p => ∀ q ∈ A, dist p q ≠ 1 ∧ dist p q ≠ diam (A : Set ℝ²)) =
      A.filter (fun p => ∀ q ∈ A, dist p q ≠ 1) := by
  refine Finset.filter_congr fun p hp => ⟨fun h q hq => (h q hq).1, fun h q hq => ?_⟩
  refine ⟨h q hq, fun hpq => ?_⟩
  obtain ⟨r, hr, hpr⟩ := exists_unit_neighbour_of_diam_pair hA hp hq hpq
  exact h r hr hpr

/-- **The count for the skeleton.** Let `s` be the number of points of `A` with a unit
neighbour, `m` the number of unordered unit pairs and `d` the number of unordered diametral
pairs. Then `2 * s + 1 ≤ m + 4 * d`, that is `m ≥ 2 * s - 4 * d + 1`. -/
theorem unit_pair_count_skeleton {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) :
    ∃ m d : ℕ, unitPairs A = 2 * m ∧ diamPairs A = 2 * d ∧
      2 * (A.filter (fun p => ∃ q ∈ A, dist p q = 1)).card + 1 ≤ m + 4 * d := by
  obtain ⟨m, d, h1, h2, h3⟩ := unit_pair_count_free hA
  rw [filter_free_eq hA] at h3
  have h4 : A.filter (fun p => ∀ q ∈ A, dist p q ≠ 1) =
      A.filter (fun p => ¬ ∃ q ∈ A, dist p q = 1) :=
    Finset.filter_congr fun p _ =>
      ⟨fun h ⟨q, hq, hpq⟩ => h q hq hpq, fun h q hq hpq => h ⟨q, hq, hpq⟩⟩
  have h5 := Finset.card_filter_add_card_filter_not (s := A)
    (p := fun p => ∃ q ∈ A, dist p q = 1)
  rw [h4] at h3
  exact ⟨m, d, h1, h2, by omega⟩

end E99.StrictStress
