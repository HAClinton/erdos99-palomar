module

public import Erdos99Lean.LC16Chain

@[expose] public section

/-!
# Erdős 99 in Lean, Lean catch-up push LC16 (part three): a face that holds a rattler has at least 7 sides

Workspace file `data/erdos-99/lean/Erdos99Lean/LC16Seven.lean` (Lean push LC16, 2026-12-16).
Built against formal-conjectures at the pin of `repo/data/catalog.json`.

## Rows proposed (the registry holds the reviewed verdict)

* `SCOPE:§2.4` (`data/erdos-99/g3/SCOPE.md` §2.4), the clause that a rattler face is a unit `k`-gon with `7 ≤ k`, which
  is also the last clause of `P:Lemma 7` (a face containing a rattler has length at least 7): for a lex-minimal
  optimum, a bounded face of `G` that holds a rattler has at least 7 sides. This is LC10's named hypothesis
  `RattlerFaceSeven` (`Z4Count.lean`), its statement unchanged, proved here outright: `rattlerFaceSeven`.
* `WALLS2:Z4(a)`, `WALLS2:Z5` (ii): LC10's and LC12's `z4aCount_of_rattlerFaceSeven`, `z5Rim_of_rattlerFaceSeven`
  with their one named hypothesis discharged (`z4aCount`, `z5Rim`).
* `KCOUNT:§K5` item 3 and `KCOUNT:K0.1` G3(o) ⇒ (H): the compositions under two named hypotheses only, `Bonnesen`
  (classical, 1921) and `B42Pockets` (`BAYS:B4.2`).

## The proof

The classical angle count, written with complex numbers so that no angle sum of a polygon is needed. Let `P` be the
corner set of the face (a strictly convex polygon with unit sides, `Faces.lean`), `σ` the counter-clockwise successor,
`x` the rattler. For a corner `a` put `z_a = (σa − x)/(a − x)` in `ℂ`.

1. `∏_a z_a = 1`, because `σ` permutes the corners.
2. `Im z_a > 0`: `x` is interior to the polygon, so strictly on the left of the side from `a` to `σa`.
3. `|z_a| < 2·Re z_a`: the side has length 1 and `x` is farther than 1 from both ends (a rattler is at distance other
   than 1 from every point of `A`, and at least 1), so the angle at `x` is less than `π/3`.
4. So `θ_a = arg z_a ∈ (0, π/3)`, and `exp(i·Σθ_a) = ∏ z_a/|z_a|` is a positive real of modulus 1, that is 1. Hence
   `Σθ_a` is a positive multiple of `2π`, while `Σθ_a < |P|·π/3`: `|P| ≥ 7`.

## Credit

**Not new.** The statement is `P:Lemma 7`'s last clause and `SCOPE.md` §2.4's, and the Factory Droid chain reports it
Lean-checked in a more general form: their Theorem 2.5.6 (a), (b) (`writeup/erdos99-appendix.md`, `writeup/erdos99.md`
section 1.4 item 1; logs `E-23.md` S16(a) and R1, `E-28.md` item 5), Lean names
`E99.FreePointCounts.seven_le_card_unitBdryEdges_of_far_ends`, `seven_le_card_unitBdryEdges`,
`seven_le_card_unitBdryEdges_of_freePoint` (any finite set, no convexity of the face). Their file
`lean/FreePointCounts.lean` is not in the repository's `SRC/` at the commit we hold (`6ac62e9`), so it could not be
imported; the proof here is our own, for lex-minimal optima, and runs on the face polygon. Their idea (rays from `x`
leave through a boundary edge seen under less than 60°) and ours are the same classical angle count; the device of
summing `arg((v − x)/(u − x))` to a multiple of `2π` is also in their vendored `Core01.lean` (section Winding:
`windSum`, `exp_windSum`, `windSum_mem_int`), which we do not use. Uses our `Faces.lean` and `FaceWalk.lean` (`IsNormalForm.exists_facePolygon`,
`IsFacePolygon.inConvexPosition`, `three_le_card`, `isSide_unit`, `cornersR_subset_core`, `polySucc`,
`isSide_polySucc`, `polySucc_mem`, `polySucc_injOn`), `Sides.lean` (`IsFacePolygon.sideLen_eq`), `Separation.lean`
(`toC_mem_convexHull_iff`), `Tube.lean` (`rot_zero`, `rot_one`, `norm_rot`), LC15's interior transport
(`K5Outer.lean`, `toC_mem_interior_hull_iff`'s proof, repeated here for any finite set), LC10's and LC12's
`z4aCount_of_rattlerFaceSeven`, `z5Rim_of_rattlerFaceSeven`. From the Factory Droid chain
(`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`, Apache-2.0), vendored unchanged: `Erdos99.toC_eq`,
`Erdos99.norm_toC`, `Erdos99.cVerts_image_symm`, `Erdos99.convex_det2_halfplane`, `Erdos99.det2`, `Erdos99.rot`.
Mathlib: `Complex.norm_mul_exp_arg_mul_I`, `Complex.exp_eq_one_iff`, `Complex.cos_arg`, `Real.cos_pi_div_three`.

## Theorems, in plain words

* `toC_re`, `toC_im`: the real and imaginary parts of a drawn point are its two coordinates.
* `toC_mem_interior_convexHull_iff`: for a finite `X ⊆ ℝ²`, `toC x` is interior to the hull of the drawn `X` in `ℂ` iff
  `x` is interior to `conv X`.
* `det2_pos_of_mem_interior`: if every point of `X` is on the closed left of the line through `p` in direction `d ≠ 0`,
  a point interior to `conv X` is strictly on its left.
* **`seven_le_card_of_prod`**: complex numbers `z_a` (`a` in a non-empty finite set) with product 1, each with
  `Im z_a > 0` and `|z_a| < 2·Re z_a`, number at least 7.
* **`rattlerFaceSeven`**: LC10's `RattlerFaceSeven`: for a lex-minimal optimum, a bounded face of `G` that holds a
  rattler has at least 7 sides.
* `z4aCount`, `z5Rim`: `WALLS2:Z4(a)` and `WALLS2:Z5` (ii) (LC1's `Z4aCount`, `Z5Rim`), with no named hypothesis.
* **`isCaseH_of_lexMin_seq_LC16'`**, **`caseH_of_not_G3oLex_LC16'`**: `KCOUNT:K0.1` G3(o) ⇒ (H) under `Bonnesen` and
  `B42Pockets` only.

Dialect: the site checker's (`context/checker-rules.md`); private.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace Erdos99Lean

/- ### Coordinates and interiors -/

theorem toC_re (v : ℝ²) : (Erdos99.toC v).re = v 0 := by
  rw [Erdos99.toC_eq]
  simp

theorem toC_im (v : ℝ²) : (Erdos99.toC v).im = v 1 := by
  rw [Erdos99.toC_eq]
  simp

/-- For a finite `X ⊆ ℝ²`: `toC x` is interior to the hull of the drawn `X` iff `x` is interior to `conv X`. -/
theorem toC_mem_interior_convexHull_iff (X : Finset ℝ²) (x : ℝ²) :
    Erdos99.toC x ∈ interior (convexHull ℝ (Erdos99.cVerts X : Set ℂ)) ↔
      x ∈ interior (convexHull ℝ (X : Set ℝ²)) := by
  have key : ∀ y : ℝ², (Erdos99.toC.toHomeomorph : ℝ² → ℂ) y = Erdos99.toC y := fun y => rfl
  have hpre : (Erdos99.toC.toHomeomorph : ℝ² → ℂ) ⁻¹' convexHull ℝ (Erdos99.cVerts X : Set ℂ) =
      convexHull ℝ (X : Set ℝ²) := by
    ext y
    rw [Set.mem_preimage, key]
    exact toC_mem_convexHull_iff X y
  have h := Erdos99.toC.toHomeomorph.preimage_interior (convexHull ℝ (Erdos99.cVerts X : Set ℂ))
  rw [hpre] at h
  constructor
  · intro hx
    have hx' : x ∈ (Erdos99.toC.toHomeomorph : ℝ² → ℂ) ⁻¹'
        interior (convexHull ℝ (Erdos99.cVerts X : Set ℂ)) := by
      rw [Set.mem_preimage, key]
      exact hx
    rw [h] at hx'
    exact hx'
  · intro hx
    rw [← h, Set.mem_preimage, key] at hx
    exact hx

/-- If every point of `X` is on the closed left of the line through `p` in direction `d ≠ 0`, a point interior to
`conv X` is strictly on its left. -/
theorem det2_pos_of_mem_interior {X : Finset ℝ²} {p d x : ℝ²} (hd : d ≠ 0)
    (hl : ∀ y ∈ X, 0 ≤ Erdos99.det2 d (y - p)) (hx : x ∈ interior (convexHull ℝ (X : Set ℝ²))) :
    0 < Erdos99.det2 d (x - p) := by
  have hsub : convexHull ℝ (X : Set ℝ²) ⊆ {z : ℝ² | 0 ≤ Erdos99.det2 d (z - p)} :=
    convexHull_min (fun y hy => hl y hy) (Erdos99.convex_det2_halfplane d p)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  have hdn : 0 < ‖d‖ := norm_pos_iff.2 hd
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ρ / (2 * ‖d‖) := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact div_pos hρ (mul_pos two_pos hdn)
  have e1 : t * ‖d‖ = ρ / 2 := by
    rw [ht, div_mul_eq_mul_div, mul_div_mul_right _ _ hdn.ne']
  have hmem : x - t • Erdos99.rot d ∈ Metric.ball x ρ := by
    rw [Metric.mem_ball, dist_eq_norm, show x - t • Erdos99.rot d - x = -(t • Erdos99.rot d) by abel, norm_neg,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht0, norm_rot]
    linarith
  have hz : 0 ≤ Erdos99.det2 d (x - t • Erdos99.rot d - p) := hsub (interior_subset (hball hmem))
  have e : Erdos99.det2 d (x - t • Erdos99.rot d - p) = Erdos99.det2 d (x - p) - t * (d 0 ^ 2 + d 1 ^ 2) := by
    simp only [Erdos99.det2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, rot_zero, rot_one]
    ring
  have hd2 : 0 < d 0 ^ 2 + d 1 ^ 2 := by
    rw [← Erdos99.norm_sq_coord]
    exact pow_pos hdn 2
  rw [e] at hz
  have hpos := mul_pos ht0 hd2
  linarith

/- ### The angle count -/

/-- **The angle count.** Complex numbers `z a` (`a` in a non-empty finite set) with product 1, each with positive
imaginary part and `‖z a‖ < 2·Re (z a)` (argument in `(0, π/3)`), number at least 7. -/
theorem seven_le_card_of_prod {ι : Type*} (X : Finset ι) (z : ι → ℂ) (hne : X.Nonempty)
    (hprod : ∏ a ∈ X, z a = 1) (him : ∀ a ∈ X, 0 < (z a).im) (hre : ∀ a ∈ X, ‖z a‖ < 2 * (z a).re) :
    7 ≤ X.card := by
  by_contra hlt
  have hcard : X.card ≤ 6 := by omega
  have hpi := Real.pi_pos
  have hz0 : ∀ a ∈ X, z a ≠ 0 := by
    intro a ha h0
    have h1 := him a ha
    rw [h0, Complex.zero_im] at h1
    exact lt_irrefl 0 h1
  have hθ0 : ∀ a ∈ X, 0 < Complex.arg (z a) := by
    intro a ha
    have h1 : 0 ≤ Complex.arg (z a) := Complex.arg_nonneg_iff.2 (him a ha).le
    rcases h1.lt_or_eq with h | h
    · exact h
    · exfalso
      have h2 := (Complex.arg_eq_zero_iff.1 h.symm).2
      have h3 := him a ha
      linarith
  have hθ1 : ∀ a ∈ X, Complex.arg (z a) < Real.pi / 3 := by
    intro a ha
    by_contra hge
    have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : (0 : ℝ) ≤ Real.pi / 3)
      (Complex.arg_le_pi (z a)) (not_lt.1 hge)
    rw [Real.cos_pi_div_three, Complex.cos_arg (hz0 a ha)] at h1
    have hn : 0 < ‖z a‖ := norm_pos_iff.2 (hz0 a ha)
    rw [div_le_iff₀ hn] at h1
    have h2 := hre a ha
    linarith
  -- the sum of the arguments lies in `(0, 2π)`
  have hS0 : 0 < ∑ a ∈ X, Complex.arg (z a) := Finset.sum_pos hθ0 hne
  have hS1 : ∑ a ∈ X, Complex.arg (z a) < 2 * Real.pi := by
    have h1 : ∑ a ∈ X, Complex.arg (z a) < ∑ _a ∈ X, Real.pi / 3 := Finset.sum_lt_sum_of_nonempty hne hθ1
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (X.card : ℝ) ≤ 6 := by exact_mod_cast hcard
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ Real.pi / 3)
    linarith
  -- the product in polar form
  have hpolar : ∏ a ∈ X, z a = ((∏ a ∈ X, ‖z a‖ : ℝ) : ℂ) *
      Complex.exp (((∑ a ∈ X, Complex.arg (z a) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_prod, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun a _ => (Complex.norm_mul_exp_arg_mul_I (z a)).symm)
  rw [hprod] at hpolar
  have hr0 : 0 < ∏ a ∈ X, ‖z a‖ := Finset.prod_pos (fun a ha => norm_pos_iff.2 (hz0 a ha))
  have hnorm := congrArg norm hpolar
  rw [norm_one, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr0] at hnorm
  rw [← hnorm, Complex.ofReal_one, one_mul] at hpolar
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hpolar.symm
  have hn' : ((∑ a ∈ X, Complex.arg (z a) : ℝ) : ℂ) = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
    have h1 : ((∑ a ∈ X, Complex.arg (z a) : ℝ) : ℂ) * Complex.I =
        (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      rw [hn]
      push_cast
      ring
    exact mul_right_cancel₀ Complex.I_ne_zero h1
  have hS : ∑ a ∈ X, Complex.arg (z a) = (n : ℝ) * (2 * Real.pi) := Complex.ofReal_injective hn'
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle
    have h1 := mul_nonneg (neg_nonneg.2 (not_lt.1 hle)) h2pi
    linarith
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hnpos
  have hn1 : (1 : ℤ) ≤ n := by omega
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have h3 := mul_le_mul_of_nonneg_right hn1' h2pi
  linarith

/- ### A face that holds a rattler has at least 7 sides -/

/-- **`SCOPE:§2.4` (rattler faces) / `P:Lemma 7`, last clause** (LC10's `RattlerFaceSeven`): for a lex-minimal
optimum, a bounded face of `G` that holds a rattler has at least 7 sides. -/
theorem rattlerFaceSeven : RattlerFaceSeven := by
  intro n A h F hF hFb x hx hxF
  have hA := h.isNormalForm
  have hsep := h.1.1.sep
  have htf : TriangleFree A := h.1.triangleFree
  obtain ⟨P, hP⟩ := hA.exists_facePolygon hsep hF hFb
  have hX := hP.inConvexPosition
  have h3 := hP.three_le_card hsep htf hF hFb
  have hcardP : unitSideLen (core A) F = (cornersR P).card := by
    unfold unitSideLen
    rw [hP.sideLen_eq hsep hF, card_cornersR]
  rw [hcardP]
  -- the rattler is interior to the corner polygon
  have hxI : x ∈ interior (convexHull ℝ (cornersR P : Set ℝ²)) := by
    have hc : Erdos99.cVerts (cornersR P) = P := Erdos99.cVerts_image_symm P
    have h1 : Erdos99.toC x ∈ interior (convexHull ℝ (P : Set ℂ)) := by
      rw [← hP.2.2.1]
      exact hxF
    rw [← hc] at h1
    exact (toC_mem_interior_convexHull_iff (cornersR P) x).1 h1
  -- and farther than 1 from every corner
  obtain ⟨hxA, hxne⟩ := (mem_rattlers A x).1 hx
  have hxC : x ∉ core A := (Finset.mem_sdiff.1 hx).2
  have hfar : ∀ a ∈ cornersR P, 1 < dist a x := by
    intro a ha
    have haC : a ∈ core A := hP.cornersR_subset_core ha
    have haA : a ∈ A := core_subset A haC
    have hax : a ≠ x := by
      intro h0
      rw [h0] at haC
      exact hxC haC
    have h1 := hsep a haA x hxA hax
    have h2 : dist a x ≠ 1 := by
      rw [dist_comm]
      exact hxne a haA
    exact lt_of_le_of_ne h1 (Ne.symm h2)
  have hW0 : ∀ a ∈ cornersR P, Erdos99.toC (a - x) ≠ 0 := by
    intro a ha
    have h1 : 0 < ‖Erdos99.toC (a - x)‖ := by
      rw [Erdos99.norm_toC, ← dist_eq_norm]
      linarith [hfar a ha]
    exact norm_pos_iff.1 h1
  have hinj : Set.InjOn (polySucc (cornersR P)) (cornersR P : Set ℝ²) := by
    intro u hu w hw huw
    exact polySucc_injOn hX h3 (Finset.mem_coe.1 hu) (Finset.mem_coe.1 hw) huw
  apply seven_le_card_of_prod (cornersR P)
    (fun a => Erdos99.toC (polySucc (cornersR P) a - x) / Erdos99.toC (a - x))
  · exact Finset.card_pos.1 (by omega)
  · -- the product is 1: the successor permutes the corners
    show ∏ a ∈ cornersR P, Erdos99.toC (polySucc (cornersR P) a - x) / Erdos99.toC (a - x) = 1
    have himg : (cornersR P).image (polySucc (cornersR P)) = cornersR P := by
      apply Finset.eq_of_subset_of_card_le
      · intro b hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
        exact polySucc_mem hX h3 ha
      · exact (Finset.card_image_of_injOn hinj).ge
    have hperm : ∏ a ∈ cornersR P, Erdos99.toC (polySucc (cornersR P) a - x) =
        ∏ a ∈ cornersR P, Erdos99.toC (a - x) := by
      have h1 : ∏ b ∈ (cornersR P).image (polySucc (cornersR P)), Erdos99.toC (b - x) =
          ∏ a ∈ cornersR P, Erdos99.toC (polySucc (cornersR P) a - x) := Finset.prod_image hinj
      rw [himg] at h1
      exact h1.symm
    rw [Finset.prod_div_distrib, hperm]
    exact div_self (Finset.prod_ne_zero_iff.2 hW0)
  · -- positive imaginary part: the rattler is strictly on the left of every side
    intro a ha
    show 0 < (Erdos99.toC (polySucc (cornersR P) a - x) / Erdos99.toC (a - x)).im
    have hside := isSide_polySucc hX h3 ha
    have hd : polySucc (cornersR P) a - a ≠ 0 := sub_ne_zero.2 (Ne.symm hside.2.2.1)
    have hpos := det2_pos_of_mem_interior hd (fun y hy => hside.2.2.2 y hy) hxI
    have hN : 0 < Complex.normSq (Erdos99.toC (a - x)) := Complex.normSq_pos.2 (hW0 a ha)
    have him : (Erdos99.toC (polySucc (cornersR P) a - x) / Erdos99.toC (a - x)).im =
        Erdos99.det2 (polySucc (cornersR P) a - a) (x - a) / Complex.normSq (Erdos99.toC (a - x)) := by
      rw [Complex.div_im]
      simp only [toC_re, toC_im, Erdos99.det2, PiLp.sub_apply]
      ring
    rw [him]
    exact div_pos hpos hN
  · -- the angle at the rattler is less than `π/3`: a unit side seen from farther than 1
    intro a ha
    show ‖Erdos99.toC (polySucc (cornersR P) a - x) / Erdos99.toC (a - x)‖ <
      2 * (Erdos99.toC (polySucc (cornersR P) a - x) / Erdos99.toC (a - x)).re
    have hside := isSide_polySucc hX h3 ha
    have hb := polySucc_mem hX h3 ha
    have hunit : dist a (polySucc (cornersR P) a) = 1 := hP.isSide_unit a _ hside
    have hp := hfar a ha
    have hq := hfar _ hb
    have hP0 : 0 < dist a x := by linarith
    have hnorm : ‖Erdos99.toC (polySucc (cornersR P) a - x) / Erdos99.toC (a - x)‖ =
        dist (polySucc (cornersR P) a) x / dist a x := by
      rw [norm_div, Erdos99.norm_toC, Erdos99.norm_toC, ← dist_eq_norm, ← dist_eq_norm]
    have hre : (Erdos99.toC (polySucc (cornersR P) a - x) / Erdos99.toC (a - x)).re =
        inner ℝ (polySucc (cornersR P) a - x) (a - x) / dist a x ^ 2 := by
      rw [Complex.div_re, Complex.normSq_eq_norm_sq, Erdos99.norm_toC, ← dist_eq_norm, Erdos99.inner_coord]
      simp only [toC_re, toC_im]
      ring
    have hinner : 2 * inner ℝ (polySucc (cornersR P) a - x) (a - x) =
        dist (polySucc (cornersR P) a) x ^ 2 + dist a x ^ 2 - 1 := by
      have h1 := norm_sub_sq_real (polySucc (cornersR P) a - x) (a - x)
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
        dist_comm (polySucc (cornersR P) a) a, hunit] at h1
      linarith
    have key : dist (polySucc (cornersR P) a) x * dist a x <
        2 * inner ℝ (polySucc (cornersR P) a - x) (a - x) := by
      have hpq := mul_pos (sub_pos.2 hp) (sub_pos.2 hq)
      nlinarith [sq_nonneg (dist a x - dist (polySucc (cornersR P) a) x)]
    have e1 : dist (polySucc (cornersR P) a) x / dist a x =
        dist (polySucc (cornersR P) a) x * dist a x / dist a x ^ 2 := by
      rw [pow_two, mul_div_mul_right _ _ hP0.ne']
    have e2 : 2 * (inner ℝ (polySucc (cornersR P) a - x) (a - x) / dist a x ^ 2) =
        2 * inner ℝ (polySucc (cornersR P) a - x) (a - x) / dist a x ^ 2 := by ring
    rw [hnorm, hre, e1, e2]
    exact (div_lt_div_iff_of_pos_right (pow_pos hP0 2)).2 key

/- ### `WALLS2:Z4(a)`, `WALLS2:Z5` (ii) and `KCOUNT:K0.1` with `RattlerFaceSeven` discharged -/

/-- **`WALLS2:Z4(a)`** (LC1's `Z4aCount`), with no named hypothesis. -/
theorem z4aCount : Z4aCount := z4aCount_of_rattlerFaceSeven rattlerFaceSeven

/-- **`WALLS2:Z5` (ii)** (LC1's `Z5Rim`), with no named hypothesis. -/
theorem z5Rim : Z5Rim := z5Rim_of_rattlerFaceSeven rattlerFaceSeven

/-- **`KCOUNT:K0.1` G3(o) ⇒ (H)** along a sequence of lex-minimal optima with `|C_k|/n_k → 0`, under `Bonnesen` and
`B42Pockets` only. -/
theorem isCaseH_of_lexMin_seq_LC16' (hBon : Bonnesen) (hB42 : B42Pockets)
    {ν : ℕ → ℕ} {A : ℕ → Finset ℝ²} (hν : Filter.Tendsto ν Filter.atTop Filter.atTop)
    (hA : ∀ k, IsLexMinimalOptimum (ν k) (A k))
    (hδ : Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
      Filter.atTop (nhds 0)) :
    IsCaseH A :=
  isCaseH_of_lexMin_seq_LC16 rattlerFaceSeven hBon hB42 hν hA hδ

/-- **`¬ G3oLex ⇒ (H)`** along a sequence, under `Bonnesen` and `B42Pockets` only. -/
theorem caseH_of_not_G3oLex_LC16' (hBon : Bonnesen) (hB42 : B42Pockets) (hG : ¬ G3oLex) :
    ∃ (ν : ℕ → ℕ) (A : ℕ → Finset ℝ²), Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k, IsLexMinimalOptimum (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0) ∧
      IsCaseH A :=
  caseH_of_not_G3oLex_LC16 rattlerFaceSeven hBon hB42 hG

end Erdos99Lean
