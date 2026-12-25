module

public import Erdos99Lean.Bridge

@[expose] public section

/-!
# Erdős 99 in Lean, Lean catch-up push LC2: `SCOPE_G3o:L5`, `L5(a)` and `L6` (robust capacity, covering, width)

Workspace file `data/erdos-99/lean/Erdos99Lean/MinWidth.lean` (Lean push LC2, 2026-12-11).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

This file uses, and does not re-prove, one theorem of the Factory Droid chain (`factory-ahmet-demirbas/erdos99-reduction`,
commit `6ac62e9`, Apache-2.0; their `NOTICE` credits N. Stewart's Erdos-99-Partial, Apache-2.0), vendored unchanged in
`data/erdos-99/lean/vendor/factory/`: `E99.ContactMinimal.minimizer_of_sep_of_diam_le` (`SkeletonChain/ContactMinimal.lean`:
a 1-separated set with as many points as a minimizer and no larger diameter has a pair at distance exactly 1 and the
same diameter; otherwise shrinking it by its least distance would beat the minimizer). It is stated with
formal-conjectures' own `HasMinDist1` and `IsMinOn`, not with Core01's redefined `Erdos99.IsOptimal`, and is not one of the
52 traps (T53). It is the write-up's rescaling step (`g3/SCOPE_G3o.md` §1.3, L5's proof: if `U(A′) = ∅` the minimum
distance exceeds 1 and rescaling beats `D(n)`). What is ours: the statements below and their proofs (L5's surgery, L5(a)
with `S = {t}`, `X = {x}`, and L6 from L5(a) and a constant-width completion).

**Pál's completion theorem is a named hypothesis** (`PalCompletion`): every finite planar set lies in a compact convex
set whose width in every direction equals the set's diameter (J. Pál, 1920; the write-up cites it, classical, not
re-proved: `g3/SCOPE_G3o.md`, Background). It is not in Mathlib at the pin, nor in any Lean we hold (Lean scoping 2,
`data/erdos-99/lean/SCOPING2.md` §3: constant-width completion, none anywhere). L6's proof uses it exactly once.

## Rows proposed (the registry holds the reviewed verdict)

* `SCOPE_G3o:L5` (robust capacity), in the row's class, every minimal optimum: `IsMinimalOptimum.l5`. The row's
  `> 1` is kept (not the relaxed `≥ 1` of the different row `SCOPE_G3o:L5 relaxed (≥ 1)`), and `|X| = |S|`.
* `SCOPE_G3o:L5(a)` (covering), every minimal optimum: `IsMinimalOptimum.l5a` (a point of `A ∖ {t}` within 1),
  `IsMinimalOptimum.l5a_infDist` (the row's `dist(x, A ∖ {t}) ≤ 1`) and `IsMinimalOptimum.l5a_cover` (the closed unit
  discs about `A` cover `Ω ⊇ conv A`).
* `SCOPE_G3o:L6` (minimum width), every minimal optimum, **given `PalCompletion`**: `IsMinimalOptimum.l6`,
  `IsMinimalOptimum.l6_points`.

## Words

* `D = diam A`; `omegaD A = Ω = ⋂_{y ∈ A} B̄(y, D)`, the write-up's `Ω` (`g3/SCOPE_G3o.md` §1, line `Ω := ∩_{y∈A} B̄(y, D)`).
* `dirWidth K u = sup {⟨x − y, u⟩ : x, y ∈ K}`: the width of `K` in the direction `u` (for a unit vector `u`), that is
  `h_K(u) + h_K(−u)`; for a polygon `conv A` it is the write-up's `width_u(conv A)`.
* `PalCompletion`: every non-empty finite set `X` of the plane lies in a compact convex `K` with `dirWidth K u = diam X`
  for every unit vector `u` (a set of constant width `diam X`).

Exists: the core point `t` of L5(a): a hypothesis.
Exists: the point of `A ∖ {t}` within 1: the conclusion of `l5a`.
Exists: the completion `K`: the hypothesis `PalCompletion`, applied to `A` (non-empty: a minimal optimum has a unit pair).
Exists: the two support points of `K` in L6's proof: `IsCompact.exists_isMaxOn` and `exists_isMinOn` (`K` compact and
non-empty).

Named hypotheses (`lean/WORKING_RULES.md` rule 14): `PalCompletion` only (no registry row: Pál's classical theorem, which
the write-up cites in L6's proof; see Credit), and only in `l6` and `l6_points`.

## Theorems, in plain words

* `mem_omegaD`: `x ∈ Ω` if and only if `x` is within `D` of every point of `A`.
* `convexHull_subset_omegaD`: `conv A ⊆ Ω` (for every finite set).
* `IsMinimalOptimum.l5`: **`SCOPE_G3o:L5`.** In a minimal optimum `A`, for a set `S ⊆ A` holding at least one core point,
  there is no set `X` of `|S|` points with every distance between two points of `X`, and from `X` to `A ∖ S`, greater
  than 1, and `diam(X ∪ (A ∖ S)) ≤ D`.
* `IsMinimalOptimum.l5a`: **`SCOPE_G3o:L5(a)`.** In a minimal optimum, for every core point `t` and every `x ∈ Ω`, some
  point `y ≠ t` of `A` has `dist x y ≤ 1`.
* `IsMinimalOptimum.l5a_infDist`: the same as the row writes it, `dist(x, A ∖ {t}) ≤ 1` (Mathlib's `Metric.infDist`).
* `IsMinimalOptimum.l5a_cover`: **`SCOPE_G3o:L5(a)`, in particular:** `conv A ⊆ Ω` and the closed unit discs about the
  points of `A` cover `Ω`.
* `inner_le_dirWidth`: for a bounded `K` and `x, y ∈ K`, `⟨x − y, u⟩ ≤ dirWidth K u`.
* `dist_le_of_dirWidth_le`: if `dirWidth K u ≤ d` for every unit vector `u`, any two points of `K` are at most `d` apart.
* `IsMinimalOptimum.l6_points`: **`SCOPE_G3o:L6`, given `PalCompletion`, in its strongest form:** for every unit vector
  `u` there are `a, b ∈ A` with `⟨a − b, u⟩ ≥ D − 2`.
* `IsMinimalOptimum.l6`: **`SCOPE_G3o:L6`, given `PalCompletion`:** `width_u(conv A) ≥ D − 2` for every unit vector `u`.

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### Ω -/

/-- The write-up's `Ω = ⋂_{y ∈ A} B̄(y, D)`, `D = diam A`. -/
noncomputable def omegaD (A : Finset ℝ²) : Set ℝ² :=
  ⋂ y ∈ A, Metric.closedBall y (Metric.diam (A : Set ℝ²))

theorem mem_omegaD (A : Finset ℝ²) (x : ℝ²) :
    x ∈ omegaD A ↔ ∀ y ∈ A, dist x y ≤ Metric.diam (A : Set ℝ²) := by
  unfold omegaD
  simp only [Set.mem_iInter, Metric.mem_closedBall]

/-- `conv A ⊆ Ω`. -/
theorem convexHull_subset_omegaD (A : Finset ℝ²) : convexHull ℝ (A : Set ℝ²) ⊆ omegaD A := by
  apply convexHull_min
  · intro x hx
    rw [mem_omegaD]
    intro y hy
    exact dist_le_diam A x y (Finset.mem_coe.1 hx) hy
  · unfold omegaD
    exact convex_iInter₂ (fun y _ => convex_closedBall y _)

/- ### `SCOPE_G3o:L5` -/

/-- **`SCOPE_G3o:L5` (robust capacity).** Let `A` be a minimal optimum and `S ⊆ A` a set containing at least one core
point. There is no set `X` of `|S|` points with (i) every distance within `X` and from `X` to `A ∖ S` greater than 1,
and (ii) `diam(X ∪ (A ∖ S)) ≤ D`. -/
theorem IsMinimalOptimum.l5 {n : ℕ} {A S : Finset ℝ²} (h : IsMinimalOptimum n A) (hSA : S ⊆ A)
    (hSC : ∃ s ∈ S, s ∈ core A) :
    ¬ ∃ X : Finset ℝ², X.card = S.card ∧
      (∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → 1 < dist x x') ∧
      (∀ x ∈ X, ∀ y ∈ A \ S, 1 < dist x y) ∧
      Metric.diam ((X ∪ (A \ S) : Finset ℝ²) : Set ℝ²) ≤ Metric.diam (A : Set ℝ²) := by
  rintro ⟨X, hXc, hXX, hXA, hdiam⟩
  have hAopt : IsOptimal n A := h.1
  obtain ⟨⟨hcard, hmd, hmin⟩, htf, hU⟩ := h
  set A' := X ∪ (A \ S) with hA'
  have hdisj : Disjoint X (A \ S) := by
    rw [Finset.disjoint_left]
    intro x hx hxA
    have h1 := hXA x hx x hxA
    rw [dist_self] at h1
    linarith
  have hcardA' : A'.card = A.card := by
    rw [hA', Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hSA, hXc]
    have := Finset.card_le_card hSA
    omega
  have hsepA : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q := hmd.1
  have hsep' : ∀ p ∈ A', ∀ q ∈ A', p ≠ q → 1 ≤ dist p q := by
    intro p hp q hq hpq
    rcases Finset.mem_union.1 hp with hpX | hpA <;> rcases Finset.mem_union.1 hq with hqX | hqA
    · exact (hXX p hpX q hqX hpq).le
    · exact (hXA p hpX q hqA).le
    · rw [dist_comm]
      exact (hXA q hqX p hpA).le
    · exact hsepA p (Finset.mem_sdiff.1 hpA).1 q (Finset.mem_sdiff.1 hqA).1 hpq
  have hmin' : IsMinOn (fun C : Finset ℝ² => Metric.diam (C : Set ℝ²))
      {C : Finset ℝ² | C.card = A.card ∧ Erdos99.HasMinDist1 C} A := by
    rw [hcard]
    exact hmin
  obtain ⟨hmd', hdiam'⟩ := E99.ContactMinimal.minimizer_of_sep_of_diam_le hmd hmin' hcardA' hsep' hdiam
  obtain ⟨-, -, hle⟩ := (isOptimal_iff n A).1 hAopt
  have hopt' : IsOptimal n A' :=
    (isOptimal_iff n A').2 ⟨hcardA'.trans hcard, hmd', fun B hB1 hB2 => by rw [hdiam']; exact hle B hB1 hB2⟩
  -- a unit pair of `A′` lies in `A ∖ S`: every distance at a point of `X` exceeds 1
  have hunitA : ∀ p ∈ A', ∀ q ∈ A', dist p q = 1 → p ∈ A \ S ∧ q ∈ A \ S := by
    have hone : ∀ p ∈ A', ∀ q ∈ A', dist p q = 1 → p ∈ A \ S := by
      intro p hp q hq hpq
      rcases Finset.mem_union.1 hp with hpX | hpA
      · exfalso
        have hne : p ≠ q := by
          intro e
          rw [e, dist_self] at hpq
          exact zero_ne_one hpq
        rcases Finset.mem_union.1 hq with hqX | hqA
        · have := hXX p hpX q hqX hne
          linarith
        · have := hXA p hpX q hqA
          linarith
      · exact hpA
    intro p hp q hq hpq
    exact ⟨hone p hp q hq hpq, hone q hq p hp (by rw [dist_comm]; exact hpq)⟩
  have htf' : TriangleFree A' := by
    rintro ⟨p, hp, q, hq, r, hr, hpq, hqr, hpr⟩
    obtain ⟨hp', hq'⟩ := hunitA p hp q hq hpq
    obtain ⟨-, hr'⟩ := hunitA q hq r hr hqr
    exact htf ⟨p, (Finset.mem_sdiff.1 hp').1, q, (Finset.mem_sdiff.1 hq').1, r, (Finset.mem_sdiff.1 hr').1,
      hpq, hqr, hpr⟩
  have hsubset : unitPairs A' ⊆ unitPairs A := by
    rintro ⟨p, q⟩ hpq
    obtain ⟨hp, hq, hd⟩ := (mem_unitPairs A' p q).1 hpq
    obtain ⟨hp', hq'⟩ := hunitA p hp q hq hd
    exact (mem_unitPairs A p q).2 ⟨(Finset.mem_sdiff.1 hp').1, (Finset.mem_sdiff.1 hq').1, hd⟩
  have hss : unitPairs A' ⊂ unitPairs A := by
    rw [Finset.ssubset_iff_of_subset hsubset]
    obtain ⟨s, hsS, hsC⟩ := hSC
    obtain ⟨hsA, q, hq, hsq⟩ := (mem_core A s).1 hsC
    refine ⟨(s, q), (mem_unitPairs A s q).2 ⟨hsA, hq, hsq⟩, fun hmem => ?_⟩
    obtain ⟨hs', hq', -⟩ := (mem_unitPairs A' s q).1 hmem
    exact (Finset.mem_sdiff.1 (hunitA s hs' q hq' hsq).1).2 hsS
  have hlt : numUnitPairs A' < numUnitPairs A := Finset.card_lt_card hss
  have hge := hU A' hopt' htf'
  omega

/- ### `SCOPE_G3o:L5(a)` -/

/-- **`SCOPE_G3o:L5(a)` (covering).** In a minimal optimum, for every core point `t` and every `x ∈ Ω`, some point
`y ≠ t` of `A` has `dist x y ≤ 1`. -/
theorem IsMinimalOptimum.l5a {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A) {t : ℝ²}
    (ht : t ∈ core A) {x : ℝ²} (hx : x ∈ omegaD A) :
    ∃ y ∈ A, y ≠ t ∧ dist x y ≤ 1 := by
  by_contra hcon
  push Not at hcon
  apply h.l5 (S := {t}) (Finset.singleton_subset_iff.2 (core_subset A ht))
    ⟨t, Finset.mem_singleton_self t, ht⟩
  refine ⟨{x}, by simp, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    rw [Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  · intro a ha y hy
    rw [Finset.mem_singleton] at ha
    rw [ha]
    obtain ⟨hyA, hyt⟩ := Finset.mem_sdiff.1 hy
    exact hcon y hyA (fun e => hyt (Finset.mem_singleton.2 e))
  · apply Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
    have hxA := (mem_omegaD A x).1 hx
    intro a ha b hb
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_singleton] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [ha, hb, dist_self]
      exact Metric.diam_nonneg
    · rw [ha]
      exact hxA b (Finset.mem_sdiff.1 hb).1
    · rw [hb, dist_comm]
      exact hxA a (Finset.mem_sdiff.1 ha).1
    · exact dist_le_diam A a b (Finset.mem_sdiff.1 ha).1 (Finset.mem_sdiff.1 hb).1

/-- **`SCOPE_G3o:L5(a)`, as the row writes it:** `dist(x, A ∖ {t}) ≤ 1` for every `x ∈ Ω` and every core point `t`. -/
theorem IsMinimalOptimum.l5a_infDist {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A) {t : ℝ²}
    (ht : t ∈ core A) {x : ℝ²} (hx : x ∈ omegaD A) :
    Metric.infDist x ((A : Set ℝ²) \ {t}) ≤ 1 := by
  obtain ⟨y, hy, hyt, hxy⟩ := h.l5a ht hx
  have hmem : y ∈ (A : Set ℝ²) \ {t} := ⟨Finset.mem_coe.2 hy, hyt⟩
  exact (Metric.infDist_le_dist_of_mem hmem).trans hxy

/-- **`SCOPE_G3o:L5(a)`, in particular:** in a minimal optimum, `conv A ⊆ Ω` and the closed unit discs about the points
of `A` cover `Ω`. -/
theorem IsMinimalOptimum.l5a_cover {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A) :
    convexHull ℝ (A : Set ℝ²) ⊆ omegaD A ∧ omegaD A ⊆ ⋃ y ∈ A, Metric.closedBall y 1 := by
  refine ⟨convexHull_subset_omegaD A, fun x hx => ?_⟩
  obtain ⟨t, ht⟩ := core_nonempty A h.1.2.1
  obtain ⟨y, hy, -, hxy⟩ := h.l5a ht hx
  exact Set.mem_iUnion₂.2 ⟨y, hy, Metric.mem_closedBall.2 hxy⟩

/- ### Width, and `SCOPE_G3o:L6` -/

/-- The width of `K` in the direction `u`: `sup {⟨x − y, u⟩ : x, y ∈ K}`. -/
noncomputable def dirWidth (K : Set ℝ²) (u : ℝ²) : ℝ :=
  sSup ((fun p : ℝ² × ℝ² => inner ℝ (p.1 - p.2) u) '' (K ×ˢ K))

/-- **Pál's completion theorem (1920), as a named hypothesis:** every non-empty finite set `X` of the plane lies in a
compact convex set `K` of constant width `diam X`. -/
def PalCompletion : Prop :=
  ∀ X : Finset ℝ², X.Nonempty → ∃ K : Set ℝ², (X : Set ℝ²) ⊆ K ∧ Convex ℝ K ∧ IsCompact K ∧
    ∀ u : ℝ², ‖u‖ = 1 → dirWidth K u = Metric.diam (X : Set ℝ²)

/-- For a bounded `K` and `x, y ∈ K`: `⟨x − y, u⟩ ≤ dirWidth K u`. -/
theorem inner_le_dirWidth {K : Set ℝ²} (hK : Bornology.IsBounded K) {x y : ℝ²} (hx : x ∈ K) (hy : y ∈ K)
    (u : ℝ²) : inner ℝ (x - y) u ≤ dirWidth K u := by
  apply le_csSup
  · refine ⟨Metric.diam K * ‖u‖, ?_⟩
    rintro r ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    show inner ℝ (a - b) u ≤ Metric.diam K * ‖u‖
    calc inner ℝ (a - b) u ≤ ‖a - b‖ * ‖u‖ := real_inner_le_norm _ _
      _ ≤ Metric.diam K * ‖u‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg u)
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem hK ha hb
  · exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩

/-- If `dirWidth K u ≤ d` for every unit vector `u` (`K` bounded), any two points of `K` are at most `d` apart. -/
theorem dist_le_of_dirWidth_le {K : Set ℝ²} (hK : Bornology.IsBounded K) {d : ℝ} (hd : 0 ≤ d)
    (hw : ∀ u : ℝ², ‖u‖ = 1 → dirWidth K u ≤ d) {x y : ℝ²} (hx : x ∈ K) (hy : y ∈ K) : dist x y ≤ d := by
  rcases eq_or_ne x y with hxy | hxy
  · rw [hxy, dist_self]
    exact hd
  · have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    set u : ℝ² := (1 / ‖x - y‖) • (x - y) with hudef
    have hu : ‖u‖ = 1 := by
      rw [hudef, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hr)]
      exact one_div_mul_cancel hr.ne'
    have hin : inner ℝ (x - y) u = ‖x - y‖ := by
      rw [hudef, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    rw [dist_eq_norm, ← hin]
    exact (inner_le_dirWidth hK hx hy u).trans (hw u hu)

/-- **`SCOPE_G3o:L6`, given `PalCompletion`, strongest form.** In a minimal optimum, for every unit vector `u` there are
`a, b ∈ A` with `⟨a − b, u⟩ ≥ D − 2`. -/
theorem IsMinimalOptimum.l6_points (hPal : PalCompletion) {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A)
    (u : ℝ²) (hu : ‖u‖ = 1) :
    ∃ a ∈ A, ∃ b ∈ A, Metric.diam (A : Set ℝ²) - 2 ≤ inner ℝ (a - b) u := by
  have hne : A.Nonempty := (core_nonempty A h.1.2.1).mono (core_subset A)
  obtain ⟨K, hAK, -, hKc, hKw⟩ := hPal A hne
  have hKb : Bornology.IsBounded K := hKc.isBounded
  have hKne : K.Nonempty := (Finset.coe_nonempty.2 hne).mono hAK
  -- `K ⊆ Ω`: `K` has diameter `D`
  have hKΩ : K ⊆ omegaD A := by
    intro z hz
    rw [mem_omegaD]
    intro y hy
    exact dist_le_of_dirWidth_le hKb Metric.diam_nonneg (fun v hv => (hKw v hv).le) hz (hAK (Finset.mem_coe.2 hy))
  -- the two support points of `K` in the direction `u`
  have hcont : ContinuousOn (fun z : ℝ² => inner ℝ z u) K := (continuous_id.inner continuous_const).continuousOn
  obtain ⟨zp, hzp, hmax⟩ := hKc.exists_isMaxOn hKne hcont
  obtain ⟨zm, hzm, hmin⟩ := hKc.exists_isMinOn hKne hcont
  have hwidth : Metric.diam (A : Set ℝ²) ≤ inner ℝ zp u - inner ℝ zm u := by
    rw [← hKw u hu]
    apply csSup_le
    · exact ⟨_, ⟨(zp, zm), ⟨hzp, hzm⟩, rfl⟩⟩
    · rintro r ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      show inner ℝ (a - b) u ≤ inner ℝ zp u - inner ℝ zm u
      rw [inner_sub_left]
      have h1 : inner ℝ a u ≤ inner ℝ zp u := isMaxOn_iff.1 hmax a ha
      have h2 : inner ℝ zm u ≤ inner ℝ b u := isMinOn_iff.1 hmin b hb
      linarith
  -- each support point is within 1 of a point of `A` (`SCOPE_G3o:L5(a)`)
  obtain ⟨-, hcover⟩ := h.l5a_cover
  obtain ⟨a, ha, hza⟩ := Set.mem_iUnion₂.1 (hcover (hKΩ hzp))
  obtain ⟨b, hb, hzb⟩ := Set.mem_iUnion₂.1 (hcover (hKΩ hzm))
  rw [Metric.mem_closedBall] at hza hzb
  have h1 : inner ℝ (zp - a) u ≤ 1 := by
    calc inner ℝ (zp - a) u ≤ ‖zp - a‖ * ‖u‖ := real_inner_le_norm _ _
      _ = dist zp a := by rw [hu, mul_one, dist_eq_norm]
      _ ≤ 1 := hza
  have h2 : inner ℝ (b - zm) u ≤ 1 := by
    calc inner ℝ (b - zm) u ≤ ‖b - zm‖ * ‖u‖ := real_inner_le_norm _ _
      _ = dist zm b := by rw [hu, mul_one, dist_eq_norm, norm_sub_rev]
      _ ≤ 1 := hzb
  rw [inner_sub_left] at h1 h2
  refine ⟨a, ha, b, hb, ?_⟩
  rw [inner_sub_left]
  linarith

/-- **`SCOPE_G3o:L6` (minimum width), given `PalCompletion`.** In a minimal optimum, `width_u(conv A) ≥ D − 2` for every
unit vector `u`. -/
theorem IsMinimalOptimum.l6 (hPal : PalCompletion) {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A)
    (u : ℝ²) (hu : ‖u‖ = 1) :
    Metric.diam (A : Set ℝ²) - 2 ≤ dirWidth (convexHull ℝ (A : Set ℝ²)) u := by
  obtain ⟨a, ha, b, hb, hab⟩ := h.l6_points hPal u hu
  have hbd : Bornology.IsBounded (convexHull ℝ (A : Set ℝ²)) :=
    (A.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded
  exact hab.trans (inner_le_dirWidth hbd (subset_convexHull ℝ _ (Finset.mem_coe.2 ha))
    (subset_convexHull ℝ _ (Finset.mem_coe.2 hb)) u)

end Erdos99Lean
