module

public import E99Hoop.Sound.Arc
public import E99Hoop.Sound.Fourth

@[expose] public section

/-!
# The longest side, midpoint and direction fixed (push HSOUND, helper LONG; `cert/CERT_READY.md`, 6)

* `LongH.uniq`: on an open set the second derivative of a `Path2` is determined;
* `LongH.side_chain`, `LongH.side_second`: `Φ` in `B` alone, `|G''| ≤ g2`, `|G''''| ≤ g4`; it is even, so `|G'(B)| ≤ g2·B`, `|G'''(B)| ≤ g4·B`;
* `LongH.numer_le`: `|G''·sin B - G'·cos B| ≤ (g4 + g2)·B³/3`;
* `long_side`: the second derivative of the side is at most `longCost`.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert

namespace E99Hoop.Sound

noncomputable section

namespace LongH

/-- On an open set the second derivative is determined. -/
theorem uniq {I : Set ℝ} (hI : IsOpen I) {f f1 f2 g1 g2 : ℝ → ℝ} (hf : Path2 I f f1 f2) (hg : Path2 I f g1 g2) : ∀ s ∈ I, f2 s = g2 s := by
  intro s hs
  have h1 : g1 =ᶠ[nhds s] f1 := by
    filter_upwards [hI.mem_nhds hs] with x hx using (hg.d1 x hx).unique (hf.d1 x hx)
  exact ((hf.d2 s hs).congr_of_eventuallyEq h1).unique (hg.d2 s hs)

/-- `Φ` as a function of `B` alone: four derivatives. -/
theorem side_chain {ws : List WaveCoef} {C : StepConst} (hF : FourBounds ws C) (m : ℝ²) (t : ℝ) :
    ∃ G1 G2 G3 G4 : ℝ → ℝ, TurnH.Chain4 (fun B : ℝ => sideVal ws m t B) G1 G2 G3 G4 ∧ ∀ s : ℝ, |G4 s| ≤ C.g4 := by
  have a1 : |(1 : ℝ)| = 1 := abs_one
  have a2 : |(-1 : ℝ)| = 1 := by simp
  have hr : (0 : ℝ) ≤ 1 / 2 := by norm_num
  obtain ⟨P1, P2, P3, P4, hP, bP⟩ := TurnH.stepU_chain hF m t (t + π) a1 a2 hr
  obtain ⟨Q1, Q2, Q3, Q4, hQ, bQ⟩ := TurnH.stepU_chain hF m t t a1 a2 hr
  obtain ⟨R1, R2, R3, R4, hR, bR⟩ := TurnH.stepU_chain hF m t (t + π) a2 a1 hr
  obtain ⟨S1, S2, S3, S4, hS, bS⟩ := TurnH.stepU_chain hF m t t a2 a1 hr
  have h := ((hP.add hQ).add hR).add hS
  have hfun : (fun B : ℝ => sideVal ws m t B) = fun x : ℝ => (1 / 2 : ℝ) *
      (stepU ws (t + 1 * x) (m + (1 / 2 : ℝ) • e (t + π + -1 * x)) + stepU ws (t + 1 * x) (m + (1 / 2 : ℝ) • e (t + -1 * x)) +
        stepU ws (t + -1 * x) (m + (1 / 2 : ℝ) • e (t + π + 1 * x)) + stepU ws (t + -1 * x) (m + (1 / 2 : ℝ) • e (t + 1 * x))) := by
    funext x
    have e1 : e (t + π + -1 * x) = -e (t - x) := by rw [show t + π + -1 * x = t - x + π by ring, e_add_pi]
    have e2 : e (t + π + 1 * x) = -e (t + x) := by rw [show t + π + 1 * x = t + x + π by ring, e_add_pi]
    rw [e1, e2, show t + 1 * x = t + x by ring, show t + -1 * x = t - x by ring, smul_neg, smul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg, sideVal]
    ring
  rw [hfun]
  refine ⟨_, _, _, _, ⟨fun s => (h.d1 s).const_mul (1 / 2), fun s => (h.d2 s).const_mul (1 / 2), fun s => (h.d3 s).const_mul (1 / 2),
    fun s => (h.d4 s).const_mul (1 / 2)⟩, fun s => ?_⟩
  have b1 := abs_le.1 (bP s)
  have b2 := abs_le.1 (bQ s)
  have b3 := abs_le.1 (bR s)
  have b4 := abs_le.1 (bS s)
  rw [StepConst.g4, abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]

/-- The second derivative in `B` alone. -/
theorem side_second {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (m : ℝ²) (t : ℝ) {G1 G2 : ℝ → ℝ}
    (hG : Path2 Set.univ (fun B : ℝ => sideVal ws m t B) G1 G2) : ∀ s : ℝ, |G2 s| ≤ C.g2 := by
  have hid : Path2 Set.univ (fun s : ℝ => s) (fun _ : ℝ => (1 : ℝ)) (fun _ : ℝ => (0 : ℝ)) :=
    ⟨fun s _ => hasDerivAt_id s, fun s _ => hasDerivAt_const s 1⟩
  obtain ⟨F1, F2, hF, -, hb⟩ := sideVal_path hC (Path2.const (I := Set.univ) m) (Path2.const (I := Set.univ) t) hid
  intro s
  rw [uniq isOpen_univ hG hF s (Set.mem_univ s)]
  refine (hb s rfl).trans (le_of_eq ?_)
  rw [StepConst.g2]
  norm_num
  ring

theorem deriv_even {f f' : ℝ → ℝ} (h : ∀ s : ℝ, HasDerivAt f (f' s) s) (he : ∀ s : ℝ, f (-s) = f s) : ∀ s : ℝ, f' (-s) = -f' s := by
  intro s
  have h1 := (h (-s)).scomp s (hasDerivAt_neg s)
  have h2 : HasDerivAt f ((-1 : ℝ) • f' (-s)) s := h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => (he x).symm)
  have h3 := h2.unique (h s)
  rw [smul_eq_mul] at h3
  linarith

theorem deriv_odd {f f' : ℝ → ℝ} (h : ∀ s : ℝ, HasDerivAt f (f' s) s) (he : ∀ s : ℝ, f (-s) = -f s) : ∀ s : ℝ, f' (-s) = f' s := by
  intro s
  have h1 := ((h (-s)).scomp s (hasDerivAt_neg s)).neg
  have h2 : HasDerivAt f (-((-1 : ℝ) • f' (-s))) s := h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
    simp only [Pi.neg_apply, Function.comp_apply, he x, neg_neg])
  have h3 := h2.unique (h s)
  rw [smul_eq_mul] at h3
  linarith

theorem lin_bound {f f' : ℝ → ℝ} (h : ∀ s : ℝ, HasDerivAt f (f' s) s) (h0 : f 0 = 0) {K : ℝ} (hK : ∀ s : ℝ, |f' s| ≤ K) {x : ℝ} (hx : 0 ≤ x) :
    |f x| ≤ K * x := by
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (C := K) (s := Set.univ) (x := 0) (y := x)
    (fun s _ => (h s).hasDerivWithinAt) (fun s _ => hK s) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  rwa [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx] at h1

/-- The numerator of the second derivative along `B = arccos c`. -/
theorem numer_le {G1 G2 G3 : ℝ → ℝ} (h1 : ∀ s : ℝ, HasDerivAt G1 (G2 s) s) (h2 : ∀ s : ℝ, HasDerivAt G2 (G3 s) s) (h0 : G1 0 = 0) {K L : ℝ}
    (b1 : ∀ x : ℝ, 0 ≤ x → |G1 x| ≤ K * x) (b3 : ∀ x : ℝ, 0 ≤ x → |G3 x| ≤ L * x) {B : ℝ} (hB : 0 ≤ B) :
    |G2 B * Real.sin B - G1 B * Real.cos B| ≤ (L + K) * B ^ 3 / 3 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun x : ℝ => G2 x * Real.sin x - G1 x * Real.cos x) ((G3 s + G1 s) * Real.sin s) s := by
    intro s
    refine (((h2 s).mul (Real.hasDerivAt_sin s)).sub ((h1 s).mul (Real.hasDerivAt_cos s))).congr_deriv ?_
    ring
  have hB' : ∀ s : ℝ, HasDerivAt (fun x : ℝ => (L + K) * x ^ 3 / 3) ((L + K) * s ^ 2) s := by
    intro s
    refine (((hasDerivAt_pow 3 s).const_mul (L + K)).div_const 3).congr_deriv ?_
    norm_num
    ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun x : ℝ => G2 x * Real.sin x - G1 x * Real.cos x)
    (f' := fun s : ℝ => (G3 s + G1 s) * Real.sin s) (a := 0) (b := B) (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).hasDerivWithinAt) (B := fun x : ℝ => (L + K) * x ^ 3 / 3) (B' := fun s : ℝ => (L + K) * s ^ 2) (by simp [h0]) hB'
    (fun s hs => by
      have hs0 : 0 ≤ s := hs.1
      have i1 : |G3 s + G1 s| ≤ (L + K) * s := (abs_add_le _ _).trans (by linarith [b1 s hs0, b3 s hs0])
      have i2 : |Real.sin s| ≤ s := by
        have := Real.abs_sin_le_abs (x := s)
        rwa [abs_of_nonneg hs0] at this
      rw [Real.norm_eq_abs, abs_mul]
      calc |G3 s + G1 s| * |Real.sin s| ≤ (L + K) * s * s := mul_le_mul i1 i2 (abs_nonneg _) ((abs_nonneg _).trans i1)
        _ = _ := by ring)
  exact key (Set.right_mem_Icc.2 hB)

/-- `sin B ≥ .977·B` up to `B = .35`. -/
theorem sin_ge {B : ℝ} (h0 : 0 ≤ B) (h1 : B ≤ 0.35) : 0.977 * B ≤ Real.sin B := by
  have h := (abs_le.1 (Real.sin_bound (x := B) (by rw [abs_of_nonneg h0]; linarith))).1
  rw [abs_of_nonneg h0] at h
  have h2 : B ^ 2 ≤ 0.35 ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : B ^ 3 ≤ 0.35 ^ 3 := pow_le_pow_left₀ h0 h1 3
  have h4 : 0 ≤ B * (0.023 - B ^ 2 / 6 - B ^ 3 * (5 / 96)) := mul_nonneg h0 (by norm_num at h2 h3 ⊢; linarith)
  nlinarith [h4]

/-- The arithmetic near `B = 0`. -/
theorem near_arith {S B K A N G c1 c2 P Q : ℝ} (hS : 0 < S) (hB : 0 ≤ B) (hBS : 0.977 * B ≤ S) (hK : 0 ≤ K) (hA : 0 ≤ A) (hN : |N| ≤ K * B ^ 3 / 3)
    (hG : |G| ≤ A * B) (h1 : |c1| ≤ P) (h2 : |c2| ≤ Q) : |c1 ^ 2 * (N / S ^ 3) - c2 * (G / S)| ≤ 0.36 * K * P ^ 2 + 1.03 * A * Q := by
  have hB1 : B ≤ 1.024 * S := by linarith
  have hB3 : B ^ 3 ≤ (1.024 * S) ^ 3 := pow_le_pow_left₀ hB hB1 3
  have hS3 : 0 < S ^ 3 := by positivity
  have n1 : |N / S ^ 3| ≤ 0.36 * K := by
    rw [abs_div, abs_of_pos hS3, div_le_iff₀ hS3]
    have i1 : K * B ^ 3 ≤ K * (1.024 * S) ^ 3 := mul_le_mul_of_nonneg_left hB3 hK
    have i2 : 0 ≤ K * S ^ 3 := by positivity
    have i3 : K * (1.024 * S) ^ 3 = 1.073741824 * (K * S ^ 3) := by ring
    linarith
  have n2 : |G / S| ≤ 1.03 * A := by
    rw [abs_div, abs_of_pos hS, div_le_iff₀ hS]
    have i1 : A * B ≤ A * (1.024 * S) := mul_le_mul_of_nonneg_left hB1 hA
    have i2 : 0 ≤ A * S := by positivity
    linarith
  have hP : 0 ≤ P := (abs_nonneg _).trans h1
  have hQ : 0 ≤ Q := (abs_nonneg _).trans h2
  have h1' : c1 ^ 2 ≤ P ^ 2 := by
    rw [← sq_abs c1]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have t1 : |c1 ^ 2 * (N / S ^ 3)| ≤ P ^ 2 * (0.36 * K) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg c1)]
    exact mul_le_mul h1' n1 (abs_nonneg _) (sq_nonneg P)
  have t2 : |c2 * (G / S)| ≤ Q * (1.03 * A) := by
    rw [abs_mul]
    exact mul_le_mul h2 n2 (abs_nonneg _) hQ
  refine (abs_sub _ _).trans ?_
  linarith

/-- The direct bound grows with the half length. -/
theorem direct_mono {A L c c₀ c1 c2 P Q : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (h0 : 0 ≤ c) (hc : c ≤ c₀) (hc₀ : c₀ < 1) (h1 : |c1| ≤ P) (h2 : |c2| ≤ Q) :
    A * (-(c1 / √(1 - c ^ 2))) ^ 2 + L * |-((c2 + c * (c1 ^ 2 / (1 - c ^ 2))) / √(1 - c ^ 2))| ≤
      A * P ^ 2 / (1 - c₀ ^ 2) + L * ((Q + c₀ * P ^ 2 / (1 - c₀ ^ 2)) / √(1 - c₀ ^ 2)) := by
  have hc0 : 0 ≤ c₀ := h0.trans hc
  have hsq : c ^ 2 ≤ c₀ ^ 2 := pow_le_pow_left₀ h0 hc 2
  have hD₀ : 0 < 1 - c₀ ^ 2 := by nlinarith
  have hD : 1 - c₀ ^ 2 ≤ 1 - c ^ 2 := by linarith
  have hD1 : 0 < 1 - c ^ 2 := hD₀.trans_le hD
  have hr₀ : 0 < √(1 - c₀ ^ 2) := Real.sqrt_pos.2 hD₀
  have hr : √(1 - c₀ ^ 2) ≤ √(1 - c ^ 2) := Real.sqrt_le_sqrt hD
  have hr1 : 0 < √(1 - c ^ 2) := hr₀.trans_le hr
  have hQ : 0 ≤ Q := (abs_nonneg _).trans h2
  have h1' : c1 ^ 2 ≤ P ^ 2 := by
    rw [← sq_abs c1]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have q0 : 0 ≤ c1 ^ 2 / (1 - c ^ 2) := div_nonneg (sq_nonneg _) hD1.le
  have q1 : c1 ^ 2 / (1 - c ^ 2) ≤ P ^ 2 / (1 - c₀ ^ 2) := div_le_div₀ (sq_nonneg _) h1' hD₀ hD
  have q2 : c * (c1 ^ 2 / (1 - c ^ 2)) ≤ c₀ * P ^ 2 / (1 - c₀ ^ 2) := by
    rw [mul_div_assoc]
    exact mul_le_mul hc q1 q0 hc0
  have e1 : (-(c1 / √(1 - c ^ 2))) ^ 2 = c1 ^ 2 / (1 - c ^ 2) := by rw [neg_sq, div_pow, Real.sq_sqrt hD1.le]
  have q3 : |c2 + c * (c1 ^ 2 / (1 - c ^ 2))| ≤ Q + c₀ * P ^ 2 / (1 - c₀ ^ 2) := by
    refine (abs_add_le _ _).trans (add_le_add h2 ?_)
    rwa [abs_of_nonneg (mul_nonneg h0 q0)]
  rw [e1, abs_neg, abs_div, abs_of_pos hr1, mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left q1 hA)
    (mul_le_mul_of_nonneg_left (div_le_div₀ ((abs_nonneg _).trans q3) q3 hr₀ hr) hL)

/-- Away from `B = 0` the direct bound lies below the near bound. -/
theorem far_arith {A L D4 S c P Q : ℝ} (hL : 0 ≤ L) (hLA : 3 * L ≤ A) (hA4 : 100 * A ≤ D4) (hS : 0.34 ≤ S) (h0 : 0 ≤ c) (h1 : c ≤ 1) (hQ : 0 ≤ Q) :
    A * P ^ 2 / S ^ 2 + L * ((Q + c * P ^ 2 / S ^ 2) / S) ≤ 0.36 * (D4 + A) * P ^ 2 + 1.03 * A * Q := by
  have hS0 : 0 < S := by linarith
  have hA : 0 ≤ A := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / S := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; positivity
  have r1 : r ≤ 2.95 := by
    rw [hr, div_le_iff₀ hS0]
    linarith
  have r2 : r ^ 2 ≤ 2.95 ^ 2 := pow_le_pow_left₀ r0 r1 2
  have r3 : r ^ 3 ≤ 2.95 ^ 3 := pow_le_pow_left₀ r0 r1 3
  have e1 : A * P ^ 2 / S ^ 2 + L * ((Q + c * P ^ 2 / S ^ 2) / S) = A * P ^ 2 * r ^ 2 + L * Q * r + L * P ^ 2 * (c * r ^ 3) := by
    rw [hr]
    field_simp
    ring
  rw [e1]
  have p1 : 0 ≤ A * P ^ 2 := by positivity
  have p2 : 0 ≤ L * Q := by positivity
  have p3 : 0 ≤ L * P ^ 2 := by positivity
  have t1 := mul_le_mul_of_nonneg_left r2 p1
  have t2 := mul_le_mul_of_nonneg_left r1 p2
  have t3 : L * P ^ 2 * (c * r ^ 3) ≤ L * P ^ 2 * 2.95 ^ 3 := by
    refine mul_le_mul_of_nonneg_left ?_ p3
    calc c * r ^ 3 ≤ 1 * r ^ 3 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ _ := by rwa [one_mul]
  have u1 : 3 * (L * P ^ 2) ≤ A * P ^ 2 := by nlinarith [sq_nonneg P]
  have u2 : 100 * (A * P ^ 2) ≤ D4 * P ^ 2 := by nlinarith [sq_nonneg P]
  have u3 : 3 * (L * Q) ≤ A * Q := by nlinarith
  have e2 : 0.36 * (D4 + A) * P ^ 2 + 1.03 * A * Q = 0.36 * (D4 * P ^ 2) + 0.36 * (A * P ^ 2) + 1.03 * (A * Q) := by ring
  rw [e2]
  norm_num at t1 t2 t3 ⊢
  linarith

end LongH

open LongH in
/-- **The longest side**, midpoint and direction fixed, half length `c(s) ∈ [1/2, 1)`. -/
theorem long_side {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) (hG : Good C) (m : ℝ²) (t : ℝ)
    {I : Set ℝ} (hI : IsOpen I) {c c1 c2 : ℝ → ℝ} (hc : Path2 I c c1 c2) (h0 : ∀ s ∈ I, 1 / 2 ≤ c s) (h1 : ∀ s ∈ I, c s < 1) :
    ∃ F1 F2 : ℝ → ℝ, Path2 I (fun s : ℝ => sideVal ws m t (Real.arccos (c s))) F1 F2 ∧
      ∀ s ∈ I, ∀ c₀ P Q : ℝ, c s ≤ c₀ → |c1 s| ≤ P → |c2 s| ≤ Q → |F2 s| ≤ longCost C c₀ P Q := by
  have hB := arccos_path hc fun s hs => abs_lt.2 ⟨by linarith [h0 s hs], h1 s hs⟩
  obtain ⟨F1, F2, hF, -, hb⟩ := sideVal_path hC (Path2.const (I := I) m) (Path2.const (I := I) t) hB
  refine ⟨F1, F2, hF, fun s hs c₀ P Q hc₀ hP hQ => ?_⟩
  have hs0 := h0 s hs
  have hs1 := h1 s hs
  have hc0 : 0 ≤ c s := by linarith
  have hQ0 : 0 ≤ Q := (abs_nonneg _).trans hQ
  obtain ⟨n20, n10, n11, n02, n01⟩ := StepBounds.nonneg hC
  have hl : 0 ≤ C.l0 := by rw [StepConst.l0]; positivity
  have hg2 : 0 ≤ C.g2 := by linarith [hG.1]
  have hg4 : 0 ≤ C.g4 := by linarith [hG.2]
  -- the direct bound
  have hdir : |F2 s| ≤ C.g2 * (-(c1 s / √(1 - c s ^ 2))) ^ 2 + C.l0 * |-((c2 s + c s * (c1 s ^ 2 / (1 - c s ^ 2))) / √(1 - c s ^ 2))| := by
    refine (hb s rfl).trans (le_of_eq ?_)
    rw [show (0 : ℝ) ^ 2 - (-(c1 s / √(1 - c s ^ 2))) ^ 2 = -(-(c1 s / √(1 - c s ^ 2))) ^ 2 by ring, abs_neg, abs_of_nonneg (sq_nonneg _),
      norm_zero, StepConst.g2]
    ring
  -- the bound by evenness
  have hnear : |F2 s| ≤ 0.36 * (C.g4 + C.g2) * P ^ 2 + 1.03 * C.g2 * Q := by
    have hD : 0 < 1 - c s ^ 2 := by nlinarith
    have hS : 0 < √(1 - c s ^ 2) := Real.sqrt_pos.2 hD
    have hS2 : √(1 - c s ^ 2) ^ 2 = 1 - c s ^ 2 := Real.sq_sqrt hD.le
    have hsin : Real.sin (Real.arccos (c s)) = √(1 - c s ^ 2) := Real.sin_arccos _
    have hcos : Real.cos (Real.arccos (c s)) = c s := Real.cos_arccos (by linarith) hs1.le
    obtain ⟨hB0, hB1, -, -⟩ := arccos_side hs0 hs1.le
    rcases le_or_gt (Real.arccos (c s)) 0.35 with hle | hgt
    · obtain ⟨G1, G2, G3, G4, hch, b4⟩ := side_chain (StepBounds.four_self hC hws) m t
      have b2 := side_second hC m t ⟨fun s _ => hch.d1 s, fun s _ => hch.d2 s⟩
      have o1 := deriv_even hch.d1 fun x => sideVal_neg ws m t x
      have o2 := deriv_odd hch.d2 o1
      have o3 := deriv_even hch.d3 o2
      have z1 : G1 0 = 0 := by
        have := o1 0
        rw [neg_zero] at this
        linarith
      have z3 : G3 0 = 0 := by
        have := o3 0
        rw [neg_zero] at this
        linarith
      have l1 : ∀ x : ℝ, 0 ≤ x → |G1 x| ≤ C.g2 * x := fun x hx => lin_bound hch.d2 z1 b2 hx
      have l3 : ∀ x : ℝ, 0 ≤ x → |G3 x| ≤ C.g4 * x := fun x hx => lin_bound hch.d4 z3 b4 hx
      have hN := numer_le hch.d2 hch.d3 z1 l1 l3 hB0
      have hval := uniq hI hF (Path2.comp hch.d1 hch.d2 hB) s hs
      have hsg := sin_ge hB0 hle
      have hG1 := l1 _ hB0
      rw [hsin, hcos] at hN
      rw [hsin] at hsg
      have := near_arith hS hB0 hsg (by linarith : 0 ≤ C.g4 + C.g2) hg2 hN hG1 hP hQ
      refine le_trans (le_of_eq ?_) this
      rw [hval]
      congr 1
      simp only [smul_eq_mul]
      generalize √(1 - c s ^ 2) = S at hS hS2 ⊢
      rw [← hS2]
      field_simp
      ring
    · have hsg : 0.34 ≤ √(1 - c s ^ 2) := by
        have i1 := sin_ge (B := 0.35) (by norm_num) le_rfl
        have i2 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hgt.le
        rw [hsin] at i2
        norm_num at i1 i2 ⊢
        linarith
      have i3 := direct_mono hg2 hl hc0 le_rfl hs1 hP hQ
      have i4 := far_arith (P := P) hl hG.1 hG.2 hsg hc0 hs1.le hQ0
      rw [hS2] at i4
      exact hdir.trans (i3.trans i4)
  simp only [longCost]
  split_ifs with hlt
  · exact le_min hnear (hdir.trans (direct_mono hg2 hl hc0 hc₀ hlt hP hQ))
  · exact hnear

end

end E99Hoop.Sound
