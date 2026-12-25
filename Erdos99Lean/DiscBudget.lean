module

public import Erdos99Lean.Rim
public import Reduction.DensityBound

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3: the deep face budget in a diametral-free disc, `WALLS2:Z7` (ii)

Workspace file `data/erdos-99/lean/Erdos99Lean/DiscBudget.lean` (stage 3, ninth push, 2026-12-04).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

Uses, from the Factory Droid chain (`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`,
Apache-2.0; their `NOTICE` credits N. Stewart's Erdos-99-Partial, Apache-2.0), vendored unchanged in
`data/erdos-99/lean/vendor/factory/`: the density bound `E99.DensityBound.card_le_density_mul_sq`
(`Reduction/DensityBound.lean`, Stewart's isodiametric and Voronoi-cell argument: a 1-separated
set has at most `π/(2√3) (diam + 2)²` points), `EstablishedExternalResults.bdryEdges`,
`Erdos99.cVerts`, `Erdos99.cUnitEdges`, `Erdos99.toC`, `Erdos99.cUnitEdges_isPlaneGraph` and
`Erdos99.mem_cVerts`; the rest comes through `Rim.lean` and push 3's `DiscLaw.lean` (their headers
list it). None is stated with `Core01`'s redefined `Erdos99.IsOptimal`, and none is one of the 52
trap declarations of the audit (T53).

## Setting and words

As in `Rim.lean`: `A` is a pinned finite set with minimum distance at least 1 and no unit triangle,
`C = core A`, `T = diamPoints A`, `G` the unit graph on `C` drawn in `ℂ`, `ℓ(Y)` the edge-side length
of a face `Y` of `G` (`sideLen`; the number of corners for a bounded face of a set in normal form).
For a centre `x` and a radius `r`: `C ∩ B(x, r) = coreDisc A x r` (push 3) and
`E_ρ(x) = discEdges A x ρ`, the unit pairs of `A` with an end in the open disc `B(x, ρ)` (push 3).
That `B(x, ρ)` holds no diametral point is `∀ t ∈ T, ρ ≤ dist x t`. The **corners** of a bounded
face `Y` are read as in push 5's `WALLS2:Z7` (i): the ends of the boundary edges of `Y`
(`EstablishedExternalResults.bdryEdges`), which for a bounded face are its vertices in the closure.

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

* `WALLS2:Z7` (ii) (deep face budget in a diametral-free disc): if `B(x, ρ)` holds no diametral
  point, the bounded faces `Y` of `G` with all corners in `B(x, ρ/2)` have
  `ρ/2 · (6 + Σ (ℓ(Y) - 4)) ≤ 2 E_ρ(x)` when there is one (WALLS2's own step,
  `IsPinned.disc_faces_sharp`), hence `Σ (ℓ(Y) - 4) ≤ max(0, 4E_ρ(x)/ρ - 6)` (the row's form,
  `IsPinned.disc_faces`). With `E_ρ(x) ≤ 2|C ∩ B(x, ρ + 1)| - 4` (`card_discEdges_add_four_le`) and
  the Factory's packing of 1-separated sets: `ρ Σ (ℓ(Y) - 4) ≤ (3628/125)(ρ + 2)² - 6ρ - 16`
  (`IsPinned.disc_faces_packing`), so `Σ (ℓ(Y) - 4) ≤ 30ρ + 111 + 101/ρ` for every `ρ > 0`
  (`IsPinned.disc_faces_le`), at most `32ρ + 211` for `ρ ≥ 1` (`IsPinned.disc_faces_le_32`), and
  WALLS2's exact `32ρ + 96 + 72/ρ` for `ρ ≥ 7` (`IsPinned.disc_faces_le_walls2`). WALLS2's constant
  for every `ρ` uses discs of radius `1/2` (`|C ∩ B(x, ρ + 1)| ≤ 4(ρ + 3/2)²`); the Factory's
  Voronoi packing gives the slightly weaker `(907/250)(ρ + 2)²`.
* The coarea step for `φ = dist(·, x)`, stated once for reuse: `coarea_disc` and `disc_budget`.

## Theorems, in plain words

* `sublevelCore_dist_eq`: the sublevel set of `dist(·, x)` at `r` is `C ∩ B(x, r)`.
* `touchedEdges_dist_subset`: the unit pairs touched by `dist(·, x)` on `(a, b)` have an end in
  `B(x, b)`.
* `coarea_disc` (**`WALLS2:Z1` for discs**): `∫_a^b ∂(C ∩ B(x, r)) dr ≤ E_b(x)` for all `a`, `b`.
* `disc_budget`: if `a ≤ b` and `K ≤ 2 ∂(C ∩ B(x, r))` for every `r ∈ (a, b)`, then
  `(b - a) K ≤ 2 E_b(x)`.
* `IsPinned.disc_faces_sharp`, `IsPinned.disc_faces`: **`WALLS2:Z7` (ii)**, sharp form and the
  row's form (stated above).
* `three_le_card_of_two_le_card_sym2`: two distinct non-loop edges with ends in `V` give `|V| ≥ 3`.
* `card_discEdges_add_four_le`: if `E_ρ(x) ≥ 2` then `E_ρ(x) + 4 ≤ 2|C ∩ B(x, ρ + 1)|`
  (factored out of push 3's `IsPinned.disc_law`).
* `card_coreDisc_le`: for `r ≥ 0`, `|C ∩ B(x, r)| ≤ π/(2√3) · (2r + 2)²` (the Factory's packing).
* `pi_div_two_sqrt_three_le`: `π/(2√3) ≤ 907/1000`.
* `card_coreDisc_le_num`: for `r ≥ 0`, `|C ∩ B(x, r)| ≤ (907/250)(r + 1)²`.
* `IsPinned.disc_faces_packing`, `IsPinned.disc_faces_le`, `IsPinned.disc_faces_le_32`,
  `IsPinned.disc_faces_le_walls2`: the headline bounds (stated above).
* `IsNormalForm.disc_faces`, `IsNormalForm.disc_faces_le`, `IsMinimalOptimum.disc_faces`,
  `IsMinimalOptimum.disc_faces_le`, `IsMinimalOptimum.disc_faces_le_walls2`: the same for every
  set in normal form and for minimal optima.

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### The coarea step for `φ = dist(·, x)` -/

/-- The sublevel set of `dist(·, x)` at `r` is `C ∩ B(x, r)`. -/
theorem sublevelCore_dist_eq (A : Finset ℝ²) (x : ℝ²) (r : ℝ) :
    sublevelCore A (fun v => dist v x) r = coreDisc A x r := by
  ext v
  simp only [mem_sublevelCore, mem_coreDisc]

/-- The unit pairs touched by `dist(·, x)` on `(a, b)` have an end in `B(x, b)`. -/
theorem touchedEdges_dist_subset (A : Finset ℝ²) (x : ℝ²) (a b : ℝ) :
    touchedEdges A (fun v => dist v x) a b ⊆ discEdges A x b := by
  intro e he
  unfold touchedEdges at he
  rw [Finset.mem_filter] at he
  obtain ⟨y, hy, hyb⟩ := he.2.1
  exact (mem_discEdges A x b e).2 ⟨he.1, y, hy, hyb⟩

/-- **`WALLS2:Z1` for discs.** For all reals `a`, `b`: `∫_a^b ∂(C ∩ B(x, r)) dr ≤ E_b(x)`. -/
theorem coarea_disc (A : Finset ℝ²) (x : ℝ²) (a b : ℝ) :
    ∫ r in a..b, ((edgesLeaving A (coreDisc A x r)).card : ℝ) ≤ ((discEdges A x b).card : ℝ) := by
  have h := coarea_sublevel A (fun v => dist v x) (lipschitz_dist_pt x) a b
  simp only [sublevelCore_dist_eq] at h
  have hsub : ((touchedEdges A (fun v => dist v x) a b).card : ℝ) ≤ ((discEdges A x b).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (touchedEdges_dist_subset A x a b)
  linarith

/-- **The disc budget** (the coarea step of `WALLS2:Z7` (ii), for reuse). If `a ≤ b` and
`K ≤ 2 ∂(C ∩ B(x, r))` for every `r ∈ (a, b)`, then `(b - a) K ≤ 2 E_b(x)`. -/
theorem disc_budget (A : Finset ℝ²) (x : ℝ²) (a b : ℝ) (hab : a ≤ b) (K : ℝ)
    (hK : ∀ r ∈ Set.Ioo a b, K ≤ 2 * ((edgesLeaving A (coreDisc A x r)).card : ℝ)) :
    (b - a) * K ≤ 2 * ((discEdges A x b).card : ℝ) := by
  have hcut : ∀ r ∈ Set.Ioo a b, K / 2 ≤ ((edgesLeaving A (coreDisc A x r)).card : ℝ) := by
    intro r hr
    have := hK r hr
    linarith
  have hg : IntervalIntegrable (fun r => ((edgesLeaving A (coreDisc A x r)).card : ℝ))
      MeasureTheory.volume a b := by
    have h := intervalIntegrable_card_edgesLeaving A (fun v => dist v x) a b
    simpa only [sublevelCore_dist_eq] using h
  have hint := intervalIntegral.integral_mono_on_of_le_Ioo hab intervalIntegrable_const hg hcut
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  have h2 := coarea_disc A x a b
  linarith

/- ### `WALLS2:Z7` (ii): the deep face budget in a diametral-free disc -/

/-- **`WALLS2:Z7` (ii), sharp form.** Let `ρ > 0` and let `B(x, ρ)` hold no diametral point (any
centre `x`). For a non-empty finite set `𝓨` of bounded faces of `G` all of whose boundary edges
have both ends in `B(x, ρ/2)`: `ρ/2 · (6 + Σ_{Y ∈ 𝓨} (ℓ(Y) - 4)) ≤ 2 E_ρ(x)`. -/
theorem IsPinned.disc_faces_sharp {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (x : ℝ²) (ρ : ℝ)
    (hρ : 0 < ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2)
    (hne : 𝓨.Nonempty) :
    ρ / 2 * (6 + ∑ Y ∈ 𝓨,
      ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4)) ≤
      2 * ((discEdges A x ρ).card : ℝ) := by
  have hPl := Erdos99.cUnitEdges_isPlaneGraph (isSeparated_of_subset hsep (core_subset A))
  have hcore : ∀ Y ∈ 𝓨, ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y,
      ∀ z ∈ e, Erdos99.toC.symm z ∈ core A := fun Y _ e he z hz =>
    Erdos99.mem_cVerts.1 (hPl.mem_V e (bdryEdges_subset _ Y he) z hz)
  obtain ⟨Y0, hY0⟩ := hne
  have h4 := four_le_sideLen_of_bounded hsep htf (h𝓨 Y0 hY0).1 (h𝓨 Y0 hY0).2.1
  have h2 := sideLen_le_two_mul_card_bdryEdges hPl (h𝓨 Y0 hY0).1
  obtain ⟨e0, he0⟩ := Finset.card_pos.1 (by omega :
    0 < (EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y0).card)
  have hK : ∀ r ∈ Set.Ioo (ρ / 2) ρ, (6 + ∑ Y ∈ 𝓨,
      ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4)) ≤
      2 * ((edgesLeaving A (coreDisc A x r)).card : ℝ) := by
    intro r hr
    have hSC : coreDisc A x r ⊆ core A := fun v hv => ((mem_coreDisc A x r v).1 hv).1
    have hST : ∀ p ∈ coreDisc A x r, p ∉ diamPoints A := by
      intro p hp hpT
      have h1 : dist p x < r := ((mem_coreDisc A x r p).1 hp).2
      have h2 := hT p hpT
      rw [dist_comm] at h2
      linarith [hr.2]
    have hin : ∀ Y ∈ 𝓨, ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y,
        ∀ z ∈ e, Erdos99.toC.symm z ∈ coreDisc A x r := by
      intro Y hY e he z hz
      exact (mem_coreDisc A x r _).2
        ⟨hcore Y hY e he z hz, by linarith [(h𝓨 Y hY).2.2 e he z hz, hr.1]⟩
    have hSne : (coreDisc A x r).Nonempty := ⟨_, hin Y0 hY0 e0 he0 e0.out.1 (Sym2.out_fst_mem e0)⟩
    have h := hA.cut_ineq_faces hsep htf (coreDisc A x r) hSne hSC hST 𝓨 (fun Y hY => (h𝓨 Y hY).1)
    have hR' : ((6 + ∑ F ∈ 𝓨, (sideLenIn A (coreDisc A x r) F : ℤ) - 4 * (𝓨.card : ℤ) : ℤ) : ℝ) ≤
        ((2 * ((edgesLeaving A (coreDisc A x r)).card : ℤ) : ℤ) : ℝ) := Int.cast_le.2 h
    push_cast at hR'
    have heq : ∑ Y ∈ 𝓨, (sideLenIn A (coreDisc A x r) Y : ℝ) =
        ∑ Y ∈ 𝓨, (sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) :=
      Finset.sum_congr rfl fun Y hY => by
        rw [sideLenIn_eq_sideLen_of_bdry hsep (h𝓨 Y hY).1 (hin Y hY)]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith
  have hb := disc_budget A x (ρ / 2) ρ (by linarith) _ hK
  have e : ρ - ρ / 2 = ρ / 2 := by ring
  rw [e] at hb
  exact hb

/-- **`WALLS2:Z7` (ii), the row's form.** Let `ρ > 0` and let `B(x, ρ)` hold no diametral point.
For any finite set `𝓨` of bounded faces of `G` all of whose boundary edges have both ends in
`B(x, ρ/2)`: `Σ_{Y ∈ 𝓨} (ℓ(Y) - 4) ≤ max(0, 4 E_ρ(x)/ρ - 6)`. -/
theorem IsPinned.disc_faces {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (x : ℝ²) (ρ : ℝ)
    (hρ : 0 < ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      max 0 (4 * ((discEdges A x ρ).card : ℝ) / ρ - 6) := by
  rcases 𝓨.eq_empty_or_nonempty with h0 | hne
  · rw [h0, Finset.sum_empty]
    exact le_max_left _ _
  have h := hA.disc_faces_sharp hsep htf x ρ hρ hT 𝓨 h𝓨 hne
  refine le_max_of_le_right ?_
  rw [le_sub_iff_add_le, le_div_iff₀ hρ]
  linarith

/- ### `E_ρ(x) ≤ 2|C ∩ B(x, ρ + 1)| - 4` and the packing -/

/-- Two distinct edges, neither a loop, with all ends in `V`, give `|V| ≥ 3`. -/
theorem three_le_card_of_two_le_card_sym2 {α : Type*} (V : Finset α) (E : Finset (Sym2 α))
    (hd : ∀ e ∈ E, ¬ e.IsDiag) (hV : ∀ e ∈ E, ∀ z ∈ e, z ∈ V) (h : 2 ≤ E.card) : 3 ≤ V.card := by
  obtain ⟨e1, he1, e2, he2, hne⟩ := Finset.one_lt_card.1 h
  induction e1 using Sym2.ind with
  | _ a b =>
    induction e2 using Sym2.ind with
    | _ c d =>
      have hab : a ≠ b := fun h => hd _ he1 (Sym2.mk_isDiag_iff.2 h)
      have hcd : c ≠ d := fun h => hd _ he2 (Sym2.mk_isDiag_iff.2 h)
      have ha := hV _ he1 a (Sym2.mem_mk_left a b)
      have hb := hV _ he1 b (Sym2.mem_mk_right a b)
      have hc := hV _ he2 c (Sym2.mem_mk_left c d)
      have hd' := hV _ he2 d (Sym2.mem_mk_right c d)
      have key : ∃ y ∈ V, y ≠ a ∧ y ≠ b := by
        by_cases hca : c = a
        · subst hca
          exact ⟨d, hd', fun h => hcd h.symm, fun hdb => hne (by rw [hdb])⟩
        · by_cases hcb : c = b
          · subst hcb
            exact ⟨d, hd', fun hda => hne (by rw [hda, Sym2.eq_swap]), fun h => hcd h.symm⟩
          · exact ⟨c, hc, hca, hcb⟩
      obtain ⟨y, hy, hya, hyb⟩ := key
      have hsub : ({a, b, y} : Finset α) ⊆ V := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have h3 : ({a, b, y} : Finset α).card = 3 :=
        Finset.card_eq_three.2 ⟨a, b, y, hab, hya.symm, hyb.symm, rfl⟩
      have := Finset.card_le_card hsub
      omega

/-- **`E_ρ(x) ≤ 2|C ∩ B(x, ρ + 1)| - 4`** (factored out of push 3's `IsPinned.disc_law`): if at least
two unit pairs have an end in `B(x, ρ)`, then `E_ρ(x) + 4 ≤ 2|C ∩ B(x, ρ + 1)|`. -/
theorem card_discEdges_add_four_le {A : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htf : TriangleFree A) (x : ℝ²) (ρ : ℝ) (h2 : 2 ≤ (discEdges A x ρ).card) :
    (discEdges A x ρ).card + 4 ≤ 2 * (coreDisc A x (ρ + 1)).card := by
  have hsubA : coreDisc A x (ρ + 1) ⊆ A := fun v hv => core_subset A ((mem_coreDisc A x _ v).1 hv).1
  have hends : ∀ e ∈ discEdges A x ρ, ∃ p q : ℝ², e = s(p, q) ∧ p ∈ core (coreDisc A x (ρ + 1)) ∧
      q ∈ core (coreDisc A x (ρ + 1)) ∧ dist p q = 1 := by
    intro e he
    obtain ⟨heU, y, hy, hyx⟩ := (mem_discEdges A x ρ e).1 he
    obtain ⟨p, q, rfl, hp, hq, hpq⟩ := exists_rep_of_mem_unitEdges A e heU
    have hqp : dist q p = 1 := by rw [dist_comm]; exact hpq
    have hpC : p ∈ core A := (mem_core A p).2 ⟨hp, q, hq, hpq⟩
    have hqC : q ∈ core A := (mem_core A q).2 ⟨hq, p, hp, hqp⟩
    have key : dist p x < ρ + 1 ∧ dist q x < ρ + 1 := by
      rcases Sym2.mem_iff.1 hy with h | h
      · rw [h] at hyx
        exact ⟨by linarith, by linarith [dist_triangle q p x]⟩
      · rw [h] at hyx
        exact ⟨by linarith [dist_triangle p q x], by linarith⟩
    have hpW : p ∈ coreDisc A x (ρ + 1) := (mem_coreDisc A x _ p).2 ⟨hpC, key.1⟩
    have hqW : q ∈ coreDisc A x (ρ + 1) := (mem_coreDisc A x _ q).2 ⟨hqC, key.2⟩
    exact ⟨p, q, rfl, (mem_core _ p).2 ⟨hpW, q, hqW, hpq⟩, (mem_core _ q).2 ⟨hqW, p, hpW, hqp⟩, hpq⟩
  have h3 : 3 ≤ (core (coreDisc A x (ρ + 1))).card := by
    refine three_le_card_of_two_le_card_sym2 _ (discEdges A x ρ) ?_ ?_ h2
    · intro e he hdiag
      obtain ⟨p, q, rfl, -, -, hpq⟩ := hends e he
      have hpq' : p = q := Sym2.mk_isDiag_iff.1 hdiag
      rw [hpq', dist_self] at hpq
      exact zero_ne_one hpq
    · intro e he z hz
      obtain ⟨p, q, rfl, hp, hq, -⟩ := hends e he
      rcases Sym2.mem_iff.1 hz with h | h
      · rw [h]
        exact hp
      · rw [h]
        exact hq
  have hsep' : ∀ p ∈ coreDisc A x (ρ + 1), ∀ q ∈ coreDisc A x (ρ + 1), p ≠ q → 1 ≤ dist p q :=
    fun p hp q hq hpq => hsep p (hsubA hp) q (hsubA hq) hpq
  have htf' : TriangleFree (coreDisc A x (ρ + 1)) := by
    intro hX
    apply htf
    obtain ⟨p, hp, q, hq, r, hr, h⟩ := hX
    exact ⟨p, hsubA hp, q, hsubA hq, r, hsubA hr, h⟩
  have hedge := card_unitEdges_add_four_le _ hsep' htf' h3
  have hcore := card_core_le (coreDisc A x (ρ + 1))
  have hsubE : discEdges A x ρ ⊆ unitEdges (coreDisc A x (ρ + 1)) := by
    intro e he
    obtain ⟨p, q, rfl, hp, hq, hpq⟩ := hends e he
    rw [mk_mem_unitEdges]
    exact ⟨core_subset _ hp, core_subset _ hq, hpq⟩
  have hdisc := Finset.card_le_card hsubE
  omega

/-- **Packing** (the Factory's density bound for 1-separated sets): for `r ≥ 0`,
`|C ∩ B(x, r)| ≤ π/(2√3) · (2r + 2)²`. -/
theorem card_coreDisc_le {A : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (x : ℝ²) (r : ℝ) (hr : 0 ≤ r) :
    ((coreDisc A x r).card : ℝ) ≤ Real.pi / (2 * Real.sqrt 3) * (2 * r + 2) ^ 2 := by
  have hsub : coreDisc A x r ⊆ A := fun v hv => core_subset A ((mem_coreDisc A x r v).1 hv).1
  have h := E99.DensityBound.card_le_density_mul_sq (coreDisc A x r)
    (fun p hp q hq hpq => hsep p (hsub hp) q (hsub hq) hpq)
  have hd : Metric.diam ((coreDisc A x r : Finset ℝ²) : Set ℝ²) ≤ 2 * r := by
    apply Metric.diam_le_of_forall_dist_le (by linarith)
    intro p hp q hq
    have h1 := ((mem_coreDisc A x r p).1 (Finset.mem_coe.1 hp)).2
    have h2 := ((mem_coreDisc A x r q).1 (Finset.mem_coe.1 hq)).2
    have h3 := dist_triangle p x q
    rw [dist_comm x q] at h3
    linarith
  have hd0 : 0 ≤ Metric.diam ((coreDisc A x r : Finset ℝ²) : Set ℝ²) := Metric.diam_nonneg
  have hc : 0 ≤ Real.pi / (2 * Real.sqrt 3) := by positivity
  have hsq : (Metric.diam ((coreDisc A x r : Finset ℝ²) : Set ℝ²) + 2) ^ 2 ≤ (2 * r + 2) ^ 2 := by
    nlinarith
  exact h.trans (mul_le_mul_of_nonneg_left hsq hc)

/-- `π/(2√3) ≤ 907/1000` (from `π < 3.1416` and `√3 > 1.732`). -/
theorem pi_div_two_sqrt_three_le : Real.pi / (2 * Real.sqrt 3) ≤ 907 / 1000 := by
  have hpi : Real.pi < 3927 / 1250 := lt_of_lt_of_eq Real.pi_lt_d4 (by norm_num)
  have hs : (433 / 250 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs0 : 0 < 2 * Real.sqrt 3 := by positivity
  rw [div_le_iff₀ hs0]
  linarith

/-- **Packing, numerically:** for `r ≥ 0`, `|C ∩ B(x, r)| ≤ (907/250)(r + 1)²`. -/
theorem card_coreDisc_le_num {A : Finset ℝ²} (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (x : ℝ²) (r : ℝ) (hr : 0 ≤ r) :
    ((coreDisc A x r).card : ℝ) ≤ 907 / 250 * (r + 1) ^ 2 := by
  have h := card_coreDisc_le hsep x r hr
  have h0 : 0 ≤ (2 * r + 2) ^ 2 := sq_nonneg _
  have h1 : Real.pi / (2 * Real.sqrt 3) * (2 * r + 2) ^ 2 ≤ 907 / 1000 * (2 * r + 2) ^ 2 :=
    mul_le_mul_of_nonneg_right pi_div_two_sqrt_three_le h0
  nlinarith

/- ### The headline: excess `32ρ + O(1)` per diametral-free disc -/

/-- **`WALLS2:Z7` (ii) with the Factory's packing.** Under the hypotheses of `IsPinned.disc_faces`:
`ρ · Σ_{Y ∈ 𝓨} (ℓ(Y) - 4) ≤ (3628/125)(ρ + 2)² - 6ρ - 16`. -/
theorem IsPinned.disc_faces_packing {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (x : ℝ²) (ρ : ℝ)
    (hρ : 0 < ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2) :
    ρ * ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      3628 / 125 * (ρ + 2) ^ 2 - 6 * ρ - 16 := by
  rcases 𝓨.eq_empty_or_nonempty with h0 | hne
  · rw [h0, Finset.sum_empty, mul_zero]
    nlinarith [sq_nonneg ρ]
  have h := hA.disc_faces_sharp hsep htf x ρ hρ hT 𝓨 h𝓨 hne
  rcases le_or_gt 2 (discEdges A x ρ).card with h2 | h2
  · have hE := card_discEdges_add_four_le hsep htf x ρ h2
    have hE' : ((discEdges A x ρ).card : ℝ) + 4 ≤ 2 * ((coreDisc A x (ρ + 1)).card : ℝ) := by
      exact_mod_cast hE
    have hN := card_coreDisc_le_num hsep x (ρ + 1) (by linarith)
    have e : (ρ + 1 + 1) ^ 2 = (ρ + 2) ^ 2 := by ring
    rw [e] at hN
    nlinarith
  · have h1 : (discEdges A x ρ).card ≤ 1 := by omega
    have hE : ((discEdges A x ρ).card : ℝ) ≤ 1 := by exact_mod_cast h1
    nlinarith [sq_nonneg ρ]

/-- **`WALLS2:Z7` (ii), the headline** (excess `32ρ + O(1)` per diametral-free disc), with the
Factory's packing: for every `ρ > 0`, `Σ_{Y ∈ 𝓨} (ℓ(Y) - 4) ≤ 30ρ + 111 + 101/ρ`. -/
theorem IsPinned.disc_faces_le {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (x : ℝ²) (ρ : ℝ)
    (hρ : 0 < ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      30 * ρ + 111 + 101 / ρ := by
  have h := hA.disc_faces_packing hsep htf x ρ hρ hT 𝓨 h𝓨
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have e : 30 * ρ + 111 + 101 / ρ = (30 * ρ ^ 2 + 111 * ρ + 101) / ρ := by
    field_simp
  rw [e, le_div_iff₀ hρ]
  nlinarith [sq_nonneg ρ]

/-- **The headline in the row's words:** for `ρ ≥ 1`, `Σ_{Y ∈ 𝓨} (ℓ(Y) - 4) ≤ 32ρ + 211`. -/
theorem IsPinned.disc_faces_le_32 {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (x : ℝ²) (ρ : ℝ)
    (hρ : 1 ≤ ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      32 * ρ + 211 := by
  have hρ0 : 0 < ρ := by linarith
  have h := hA.disc_faces_packing hsep htf x ρ hρ0 hT 𝓨 h𝓨
  have hgoal : (∑ Y ∈ 𝓨,
      ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4)) * ρ ≤
      (32 * ρ + 211) * ρ := by
    nlinarith
  exact le_of_mul_le_mul_right hgoal hρ0

/-- **`WALLS2:Z7` (ii) with WALLS2's exact constant, for `ρ ≥ 7`:**
`Σ_{Y ∈ 𝓨} (ℓ(Y) - 4) ≤ 32ρ + 96 + 72/ρ`. -/
theorem IsPinned.disc_faces_le_walls2 {A : Finset ℝ²} (hA : IsPinned A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (x : ℝ²) (ρ : ℝ)
    (hρ : 7 ≤ ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      32 * ρ + 96 + 72 / ρ := by
  have hρ0 : 0 < ρ := by linarith
  have h := hA.disc_faces_packing hsep htf x ρ hρ0 hT 𝓨 h𝓨
  have hρne : ρ ≠ 0 := hρ0.ne'
  have e : 32 * ρ + 96 + 72 / ρ = (32 * ρ ^ 2 + 96 * ρ + 72) / ρ := by
    field_simp
  have hsq : 7 * ρ ≤ ρ ^ 2 := by nlinarith
  rw [e, le_div_iff₀ hρ0]
  nlinarith

/- ### The classes -/

theorem IsNormalForm.disc_faces {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (x : ℝ²) (ρ : ℝ)
    (hρ : 0 < ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      max 0 (4 * ((discEdges A x ρ).card : ℝ) / ρ - 6) :=
  hA.isPinned.disc_faces hsep htf x ρ hρ hT 𝓨 h𝓨

theorem IsNormalForm.disc_faces_le {A : Finset ℝ²} (hA : IsNormalForm A)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (htf : TriangleFree A) (x : ℝ²) (ρ : ℝ)
    (hρ : 0 < ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      30 * ρ + 111 + 101 / ρ :=
  hA.isPinned.disc_faces_le hsep htf x ρ hρ hT 𝓨 h𝓨

theorem IsMinimalOptimum.disc_faces {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A) (x : ℝ²)
    (ρ : ℝ) (hρ : 0 < ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      max 0 (4 * ((discEdges A x ρ).card : ℝ) / ρ - 6) :=
  h.isNormalForm.disc_faces h.isOptimal.sep h.triangleFree x ρ hρ hT 𝓨 h𝓨

theorem IsMinimalOptimum.disc_faces_le {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A) (x : ℝ²)
    (ρ : ℝ) (hρ : 0 < ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      30 * ρ + 111 + 101 / ρ :=
  h.isNormalForm.disc_faces_le h.isOptimal.sep h.triangleFree x ρ hρ hT 𝓨 h𝓨

theorem IsMinimalOptimum.disc_faces_le_walls2 {n : ℕ} {A : Finset ℝ²} (h : IsMinimalOptimum n A)
    (x : ℝ²) (ρ : ℝ) (hρ : 7 ≤ ρ) (hT : ∀ t ∈ diamPoints A, ρ ≤ dist x t) (𝓨 : Finset (Set ℂ))
    (h𝓨 : ∀ Y ∈ 𝓨, Y ∈ coreFaces A ∧ Bornology.IsBounded Y ∧
      ∀ e ∈ EstablishedExternalResults.bdryEdges (Erdos99.cUnitEdges (core A)) Y, ∀ z ∈ e,
        dist (Erdos99.toC.symm z) x < ρ / 2) :
    ∑ Y ∈ 𝓨, ((sideLen (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) Y : ℝ) - 4) ≤
      32 * ρ + 96 + 72 / ρ :=
  h.isNormalForm.isPinned.disc_faces_le_walls2 h.isOptimal.sep h.triangleFree x ρ hρ hT 𝓨 h𝓨

end Erdos99Lean
