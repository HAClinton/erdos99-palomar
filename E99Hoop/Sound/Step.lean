module

public import E99Hoop.Sound.Paths

@[expose] public section

/-!
# One unit step and one side along a path (push HSOUND; `cert/CERT_READY.md`, 1 and 2)

* `stepU_path`: along a path with direction `T(s)` and midpoint `Y(s)` the step `stepU ws` has a second derivative at most
  `a20·T'² + a10|T''| + 4a11|T'||Y'| + 4a02|Y'|² + 2a01|Y''|`;
* `sideVal ws m t B`: `Φ` on the segment with midpoint `m`, direction `t`, half length `cos B`, by the two-path form; it makes sense for every
  real `B` and is even in `B`; `tablePhi_eq_sideVal`;
* `sideVal_path`: the second derivative of a side whose direction turns with constant speed.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert

namespace E99Hoop.Sound

noncomputable section

/- ### The functions `w_k(t)` and `E_k(y)` -/

/-- `w_k` as a function of the direction. -/
def wt (w : WaveCoef) (t : ℝ) : ℂ := w.W (e t)

theorem contDiff_e {n : WithTop ℕ∞} : ContDiff ℝ n e := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin

theorem contDiff_ofReal' {n : WithTop ℕ∞} : ContDiff ℝ n (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff

theorem contDiff_wt (w : WaveCoef) {n : WithTop ℕ∞} : ContDiff ℝ n (wt w) := by
  have h1 : ContDiff ℝ n fun t : ℝ => ((polK w.k (e t) : ℝ) : ℂ) := contDiff_ofReal'.comp ((contDiff_polK w.k).comp contDiff_e)
  have h2 : ContDiff ℝ n fun t : ℝ => ((Real.sin (π * inner ℝ w.k (e t)) : ℝ) : ℂ) :=
    contDiff_ofReal'.comp (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_const.inner ℝ contDiff_e)))
  have h3 : ContDiff ℝ n fun t : ℝ => w.trigU (e t) := by
    simp only [WaveCoef.trigU_e]
    refine ContDiff.sum fun j _ => ?_
    exact (contDiff_const.mul (contDiff_ofReal'.comp (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))).add
      (contDiff_const.mul (contDiff_ofReal'.comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))))
  exact (contDiff_const.mul h1).add (h3.mul h2)

theorem hasDerivAt_wt (w : WaveCoef) (j : ℕ) (t : ℝ) : HasDerivAt (iteratedDeriv j (wt w)) (iteratedDeriv (j + 1) (wt w) t) t := by
  rw [iteratedDeriv_succ]
  exact ((contDiff_wt w (n := ⊤)).differentiable_iteratedDeriv j (by exact_mod_cast WithTop.coe_lt_top _) t).hasDerivAt

/-- A summand of `derivSum`. -/
theorem derivSum_eq (ws : List WaveCoef) (j i : ℕ) (t : ℝ) :
    derivSum ws j i t = (ws.map fun w : WaveCoef => (π * ‖w.k‖) ^ i * ‖iteratedDeriv j (wt w) t‖).sum := rfl

theorem derivSum_nonneg (ws : List WaveCoef) (j i : ℕ) (t : ℝ) : 0 ≤ derivSum ws j i t := by
  rw [derivSum_eq]
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
  have := Real.pi_pos
  positivity

theorem hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (h : HasDerivAt f f' s) : HasDerivAt (fun x : ℝ => (f x).re) f'.re s :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h

/-- `E_k` along a path. -/
theorem E_path (w : WaveCoef) {I : Set ℝ} {Y Y1 Y2 : ℝ → ℝ²} (hY : Path2 I Y Y1 Y2) :
    Path2 I (fun s : ℝ => w.E (Y s)) (fun s : ℝ => w.E (Y s) * ((2 * π * inner ℝ w.k (Y1 s) : ℝ) * Complex.I))
      (fun s : ℝ => w.E (Y s) * ((2 * π * inner ℝ w.k (Y1 s) : ℝ) * Complex.I) * ((2 * π * inner ℝ w.k (Y1 s) : ℝ) * Complex.I) +
        w.E (Y s) * ((2 * π * inner ℝ w.k (Y2 s) : ℝ) * Complex.I)) := by
  have key : ∀ {Z : ℝ → ℝ²} {z : ℝ²} {s : ℝ}, HasDerivAt Z z s →
      HasDerivAt (fun x : ℝ => ((2 * π * inner ℝ w.k (Z x) : ℝ) : ℂ) * Complex.I) ((2 * π * inner ℝ w.k z : ℝ) * Complex.I) s := by
    intro Z z s h
    have h1 : HasDerivAt (fun x : ℝ => inner ℝ w.k (Z x)) (inner ℝ w.k z) s := by
      simpa using (hasDerivAt_const s w.k).inner ℝ h
    exact ((h1.const_mul (2 * π)).ofReal_comp).mul_const Complex.I
  have hE : ∀ s ∈ I, HasDerivAt (fun s : ℝ => w.E (Y s)) (w.E (Y s) * ((2 * π * inner ℝ w.k (Y1 s) : ℝ) * Complex.I)) s :=
    fun s hs => (key (hY.d1 s hs)).cexp
  exact ⟨hE, fun s hs => (hE s hs).mul (key (hY.d2 s hs))⟩

theorem abs_two_pi_inner_le (k y : ℝ²) : ‖((2 * π * inner ℝ k y : ℝ) : ℂ) * Complex.I‖ ≤ 2 * (π * ‖k‖) * ‖y‖ := by
  have := Real.pi_pos
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  calc 2 * π * |inner ℝ k y| ≤ 2 * π * (‖k‖ * ‖y‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm k y) (by positivity)
    _ = _ := by ring

/-- One wave of a step along a path. -/
theorem wave_path (w : WaveCoef) {I : Set ℝ} {T T1 T2 : ℝ → ℝ} {Y Y1 Y2 : ℝ → ℝ²} (hT : Path2 I T T1 T2) (hY : Path2 I Y Y1 Y2) :
    ∃ F1 F2 : ℝ → ℝ, Path2 I (fun s : ℝ => (w.W (e (T s)) * w.E (Y s)).re) F1 F2 ∧ ∀ s : ℝ, |F2 s| ≤
      T1 s ^ 2 * ((π * ‖w.k‖) ^ 0 * ‖iteratedDeriv 2 (wt w) (T s)‖) + |T2 s| * ((π * ‖w.k‖) ^ 0 * ‖iteratedDeriv 1 (wt w) (T s)‖) +
      4 * (|T1 s| * ‖Y1 s‖) * ((π * ‖w.k‖) ^ 1 * ‖iteratedDeriv 1 (wt w) (T s)‖) +
      4 * ‖Y1 s‖ ^ 2 * ((π * ‖w.k‖) ^ 2 * ‖iteratedDeriv 0 (wt w) (T s)‖) +
      2 * ‖Y2 s‖ * ((π * ‖w.k‖) ^ 1 * ‖iteratedDeriv 0 (wt w) (T s)‖) := by
  have hE := E_path w hY
  have hW1 : ∀ x : ℝ, HasDerivAt (wt w) (iteratedDeriv 1 (wt w) x) x := fun x => by
    have := hasDerivAt_wt w 0 x
    rwa [iteratedDeriv_zero] at this
  have hW : Path2 I (fun s : ℝ => wt w (T s)) (fun s : ℝ => T1 s • iteratedDeriv 1 (wt w) (T s))
      (fun s : ℝ => (T1 s ^ 2) • iteratedDeriv 2 (wt w) (T s) + T2 s • iteratedDeriv 1 (wt w) (T s)) :=
    Path2.comp hW1 (hasDerivAt_wt w 1) hT
  refine ⟨_, _, ⟨fun s hs => hasDerivAt_re ((hW.d1 s hs).mul (hE.d1 s hs)),
    fun s hs => hasDerivAt_re (((hW.d2 s hs).mul (hE.d1 s hs)).add ((hW.d1 s hs).mul (hE.d2 s hs)))⟩, fun s => ?_⟩
  refine (Complex.abs_re_le_norm _).trans ?_
  have hpi := Real.pi_pos
  have hn := w.norm_E (Y s)
  have h1 := abs_two_pi_inner_le w.k (Y1 s)
  have h2 := abs_two_pi_inner_le w.k (Y2 s)
  rw [iteratedDeriv_zero]
  generalize ((2 * π * inner ℝ w.k (Y1 s) : ℝ) : ℂ) * Complex.I = D1 at *
  generalize ((2 * π * inner ℝ w.k (Y2 s) : ℝ) : ℂ) * Complex.I = D2 at *
  generalize w.E (Y s) = E0 at *
  generalize wt w (T s) = U0
  generalize iteratedDeriv 1 (wt w) (T s) = U1
  generalize iteratedDeriv 2 (wt w) (T s) = U2
  generalize hK : π * ‖w.k‖ = K at *
  have hK0 : 0 ≤ K := by rw [← hK]; positivity
  have e1 : ((T1 s ^ 2) • U2 + T2 s • U1) * E0 + T1 s • U1 * (E0 * D1) + (T1 s • U1 * (E0 * D1) + U0 * (E0 * D1 * D1 + E0 * D2)) =
      (T1 s ^ 2) • U2 * E0 + T2 s • U1 * E0 + (2 * T1 s) • U1 * E0 * D1 + U0 * E0 * D1 * D1 + U0 * E0 * D2 := by
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [e1]
  have n1 : ‖(T1 s ^ 2) • U2 * E0‖ = T1 s ^ 2 * ‖U2‖ := by
    rw [norm_mul, hn, mul_one, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have n2 : ‖T2 s • U1 * E0‖ = |T2 s| * ‖U1‖ := by rw [norm_mul, hn, mul_one, norm_smul, Real.norm_eq_abs]
  have n3 : ‖(2 * T1 s) • U1 * E0 * D1‖ ≤ 2 * |T1 s| * ‖U1‖ * (2 * K * ‖Y1 s‖) := by
    rw [norm_mul, norm_mul, hn, mul_one, norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have n4 : ‖U0 * E0 * D1 * D1‖ ≤ ‖U0‖ * ((2 * K * ‖Y1 s‖) * (2 * K * ‖Y1 s‖)) := by
    rw [norm_mul, norm_mul, norm_mul, hn, mul_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h1 (norm_nonneg _) (by positivity)) (norm_nonneg _)
  have n5 : ‖U0 * E0 * D2‖ ≤ ‖U0‖ * (2 * K * ‖Y2 s‖) := by
    rw [norm_mul, norm_mul, hn, mul_one]
    exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add n1.le n2.le)) n3)) n4)) n5).trans (le_of_eq ?_))
  ring

/-- The bound of `stepU_path`: `T' = a`, `T'' = b`, `|Y'| = y`, `|Y''| = z`. -/
def stepBd (C : StepConst) (a b y z : ℝ) : ℝ := C.a20 * a ^ 2 + C.a10 * |b| + 4 * C.a11 * (|a| * y) + 4 * C.a02 * y ^ 2 + 2 * C.a01 * z

theorem sum_map_lin (ws : List WaveCoef) (a b c d f : ℝ) (A B D E' G : WaveCoef → ℝ) :
    (ws.map fun w => a * A w + b * B w + c * D w + d * E' w + f * G w).sum =
      a * (ws.map A).sum + b * (ws.map B).sum + c * (ws.map D).sum + d * (ws.map E').sum + f * (ws.map G).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- **One step along a path.** -/
theorem stepU_path {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) {I : Set ℝ} {T T1 T2 : ℝ → ℝ} {Y Y1 Y2 : ℝ → ℝ²}
    (hT : Path2 I T T1 T2) (hY : Path2 I Y Y1 Y2) :
    ∃ F1 F2 : ℝ → ℝ, Path2 I (fun s : ℝ => stepU ws (T s) (Y s)) F1 F2 ∧ ∀ s : ℝ, |F2 s| ≤ stepBd C (T1 s) (T2 s) ‖Y1 s‖ ‖Y2 s‖ := by
  have key : ∀ ws : List WaveCoef, ∃ F1 F2 : ℝ → ℝ, Path2 I (fun s : ℝ => stepU ws (T s) (Y s)) F1 F2 ∧ ∀ s : ℝ, |F2 s| ≤
      T1 s ^ 2 * derivSum ws 2 0 (T s) + |T2 s| * derivSum ws 1 0 (T s) + 4 * (|T1 s| * ‖Y1 s‖) * derivSum ws 1 1 (T s) +
        4 * ‖Y1 s‖ ^ 2 * derivSum ws 0 2 (T s) + 2 * ‖Y2 s‖ * derivSum ws 0 1 (T s) := by
    intro ws
    induction ws with
    | nil => exact ⟨fun _ => 0, fun _ => 0, by simpa [stepU] using Path2.const (I := I) (0 : ℝ), fun s => by simp [derivSum]⟩
    | cons w ws ih =>
      obtain ⟨F1, F2, hF, hb⟩ := ih
      obtain ⟨G1, G2, hG, hg⟩ := wave_path w hT hY
      refine ⟨_, _, by simpa only [stepU, List.map_cons, List.sum_cons] using hG.add hF, fun s => ?_⟩
      refine (abs_add_le _ _).trans ((add_le_add (hg s) (hb s)).trans (le_of_eq ?_))
      simp only [derivSum_eq, List.map_cons, List.sum_cons]
      ring
  obtain ⟨F1, F2, hF, hb⟩ := key ws
  refine ⟨F1, F2, hF, fun s => (hb s).trans ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hC.h20 (T s)) (sq_nonneg (T1 s))
  have h2 := mul_le_mul_of_nonneg_left (hC.h10 (T s)) (abs_nonneg (T2 s))
  have h3 := mul_le_mul_of_nonneg_left (hC.h11 (T s)) (by positivity : 0 ≤ 4 * (|T1 s| * ‖Y1 s‖))
  have h4 := mul_le_mul_of_nonneg_left (hC.h02 (T s)) (by positivity : 0 ≤ 4 * ‖Y1 s‖ ^ 2)
  have h5 := mul_le_mul_of_nonneg_left (hC.h01 (T s)) (by positivity : 0 ≤ 2 * ‖Y2 s‖)
  rw [stepBd]
  linarith

/- ### One side -/

/-- **`Φ` on a side by the two-path form**, for every real `B`. -/
def sideVal (ws : List WaveCoef) (m : ℝ²) (t B : ℝ) : ℝ :=
  (stepU ws (t + B) (m - (1 / 2 : ℝ) • e (t - B)) + stepU ws (t + B) (m + (1 / 2 : ℝ) • e (t - B)) +
    stepU ws (t - B) (m - (1 / 2 : ℝ) • e (t + B)) + stepU ws (t - B) (m + (1 / 2 : ℝ) • e (t + B))) / 2

theorem sideVal_neg (ws : List WaveCoef) (m : ℝ²) (t B : ℝ) : sideVal ws m t (-B) = sideVal ws m t B := by
  rw [sideVal, sideVal, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

/-- `Φ` on a segment, `|B| < 90°`. -/
theorem tablePhi_eq_sideVal (ws : List WaveCoef) (m : ℝ²) (t : ℝ) {B : ℝ} (hB : |B| < π / 2) :
    tablePhi ws (m - Real.cos B • e t) (m + Real.cos B • e t) = sideVal ws m t B := by
  rcases le_total 0 B with h | h
  · rw [abs_of_nonneg h] at hB
    exact twoPath ws m t h hB
  · rw [abs_of_nonpos h] at hB
    rw [← sideVal_neg, ← Real.cos_neg]
    exact twoPath ws m t (neg_nonneg.2 h) hB

theorem StepBounds.nonneg {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) :
    0 ≤ C.a20 ∧ 0 ≤ C.a10 ∧ 0 ≤ C.a11 ∧ 0 ≤ C.a02 ∧ 0 ≤ C.a01 :=
  ⟨(derivSum_nonneg ws 2 0 0).trans (hC.h20 0), (derivSum_nonneg ws 1 0 0).trans (hC.h10 0), (derivSum_nonneg ws 1 1 0).trans (hC.h11 0),
    (derivSum_nonneg ws 0 2 0).trans (hC.h02 0), (derivSum_nonneg ws 0 1 0).trans (hC.h01 0)⟩

theorem norm_e_mul (c t : ℝ) : ‖c • e t‖ = |c| := by rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs]
theorem norm_Je_mul (c t : ℝ) : ‖c • J (e t)‖ = |c| := by rw [norm_smul, norm_J, norm_e, mul_one, Real.norm_eq_abs]

theorem abs_half_two (a : ℝ) : |2 * a / 2| = |a| := by rw [mul_div_cancel_left₀ _ (two_ne_zero)]

/-- The arithmetic of a side: `x`, `y` the rates `t' + B'`, `t' - B'`; `p`, `q` and `r`, `s` the speeds of the midpoints of the two steps of a
path. -/
theorem side_arith {C : StepConst} (h11 : 0 ≤ C.a11) (h01 : 0 ≤ C.a01) {x y b M M2 p q r s zp zq zr zs : ℝ}
    (h1 : p ^ 2 + q ^ 2 = 2 * M ^ 2 + y ^ 2 / 2) (h2 : r ^ 2 + s ^ 2 = 2 * M ^ 2 + x ^ 2 / 2)
    (z1 : zp ≤ M2 + (|b| + y ^ 2) / 2) (z2 : zq ≤ M2 + (|b| + y ^ 2) / 2) (z3 : zr ≤ M2 + (|b| + x ^ 2) / 2)
    (z4 : zs ≤ M2 + (|b| + x ^ 2) / 2) :
    (stepBd C x b p zp + stepBd C x b q zq + stepBd C y (-b) r zr + stepBd C y (-b) s zs) / 2 ≤
      C.s0 * (x ^ 2 + y ^ 2) + 8 * C.a02 * M ^ 2 + 4 * C.a11 * √((x ^ 2 + y ^ 2) * (2 * M ^ 2 + (x ^ 2 + y ^ 2) / 4)) + C.l0 * |b| +
        4 * C.a01 * M2 := by
  have hmix : |x| * p + |x| * q + |y| * r + |y| * s ≤ 2 * √((x ^ 2 + y ^ 2) * (2 * M ^ 2 + (x ^ 2 + y ^ 2) / 4)) := by
    have hx := abs_nonneg x
    have hy := abs_nonneg y
    have ex := sq_abs x
    have ey := sq_abs y
    have h0 : (|x| * p + |x| * q + |y| * r + |y| * s) ^ 2 ≤ (2 * (x ^ 2 + y ^ 2)) * (p ^ 2 + q ^ 2 + (r ^ 2 + s ^ 2)) := by
      rw [← ex, ← ey]
      nlinarith [sq_nonneg (|x| * q - |x| * p), sq_nonneg (|x| * r - |y| * p), sq_nonneg (|x| * s - |y| * p), sq_nonneg (|x| * r - |y| * q),
        sq_nonneg (|x| * s - |y| * q), sq_nonneg (|y| * r - |y| * s)]
    have h3 : (2 * (x ^ 2 + y ^ 2)) * (p ^ 2 + q ^ 2 + (r ^ 2 + s ^ 2)) =
        2 ^ 2 * ((x ^ 2 + y ^ 2) * (2 * M ^ 2 + (x ^ 2 + y ^ 2) / 4)) := by rw [h1, h2]; ring
    rw [h3] at h0
    have h4 := Real.le_sqrt_of_sq_le h0
    rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at h4
  have w1 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add z1 z2) (add_le_add z3 z4)) h01
  have w2 := mul_le_mul_of_nonneg_left hmix h11
  have e1 : C.a02 * (p ^ 2 + q ^ 2) = C.a02 * (2 * M ^ 2 + y ^ 2 / 2) := by rw [h1]
  have e2 : C.a02 * (r ^ 2 + s ^ 2) = C.a02 * (2 * M ^ 2 + x ^ 2 / 2) := by rw [h2]
  simp only [stepBd, abs_neg, StepConst.s0, StepConst.l0]
  linarith

/-- The same with a fixed midpoint: the mixed term exactly. -/
theorem side_arith_fixed {C : StepConst} (h01 : 0 ≤ C.a01) {x y b M2 zp zq zr zs : ℝ}
    (z1 : zp ≤ M2 + (|b| + y ^ 2) / 2) (z2 : zq ≤ M2 + (|b| + y ^ 2) / 2) (z3 : zr ≤ M2 + (|b| + x ^ 2) / 2)
    (z4 : zs ≤ M2 + (|b| + x ^ 2) / 2) :
    (stepBd C x b (|y| / 2) zp + stepBd C x b (|y| / 2) zq + stepBd C y (-b) (|x| / 2) zr + stepBd C y (-b) (|x| / 2) zs) / 2 ≤
      C.s0 * (x ^ 2 + y ^ 2) + 4 * C.a11 * |x * y| + C.l0 * |b| + 4 * C.a01 * M2 := by
  have w1 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add z1 z2) (add_le_add z3 z4)) h01
  have e1 : (|x| / 2) ^ 2 = x ^ 2 / 4 := by rw [div_pow, sq_abs]; ring
  have e2 : (|y| / 2) ^ 2 = y ^ 2 / 4 := by rw [div_pow, sq_abs]; ring
  simp only [stepBd, abs_neg, StepConst.s0, StepConst.l0, e1, e2, abs_mul]
  linarith

/-- **One side along a path:** midpoint `m(s)`, direction `t(s)` with constant speed, `B(s)`. The second derivative is at most the general bound,
and at a parameter where the midpoint has speed 0 also at most the bound with the mixed term `4a11|t'² - B'²|`. -/
theorem sideVal_path {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) {I : Set ℝ} {m m1 m2 : ℝ → ℝ²} {t t1 B B1 B2 : ℝ → ℝ}
    (hm : Path2 I m m1 m2) (ht : Path2 I t t1 (fun _ : ℝ => 0)) (hB : Path2 I B B1 B2) :
    ∃ F1 F2 : ℝ → ℝ, Path2 I (fun s : ℝ => sideVal ws (m s) (t s) (B s)) F1 F2 ∧
      (∀ s : ℝ, |F2 s| ≤ C.s0 * (2 * (t1 s ^ 2 + B1 s ^ 2)) + 8 * C.a02 * ‖m1 s‖ ^ 2 +
        4 * C.a11 * √(2 * (t1 s ^ 2 + B1 s ^ 2) * (2 * ‖m1 s‖ ^ 2 + 2 * (t1 s ^ 2 + B1 s ^ 2) / 4)) + C.l0 * |B2 s| + 4 * C.a01 * ‖m2 s‖) ∧
      ∀ s : ℝ, m1 s = 0 → |F2 s| ≤ C.s0 * (2 * (t1 s ^ 2 + B1 s ^ 2)) + 4 * C.a11 * |t1 s ^ 2 - B1 s ^ 2| + C.l0 * |B2 s| +
        4 * C.a01 * ‖m2 s‖ := by
  obtain ⟨-, -, h11, -, h01⟩ := StepBounds.nonneg hC
  have hp := ht.add hB
  have hn := ht.sub hB
  have ep := (Path2.e hp).const_smul (1 / 2)
  have en := (Path2.e hn).const_smul (1 / 2)
  obtain ⟨P1, P2, hP, bP⟩ := stepU_path hC hp (hm.sub en)
  obtain ⟨Q1, Q2, hQ, bQ⟩ := stepU_path hC hp (hm.add en)
  obtain ⟨R1, R2, hR, bR⟩ := stepU_path hC hn (hm.sub ep)
  obtain ⟨S1, S2, hS, bS⟩ := stepU_path hC hn (hm.add ep)
  have hF := (((hP.add hQ).add hR).add hS).const_smul (1 / 2)
  refine ⟨_, _, hF.congr' fun s => ?_, fun s => ?_, fun s h0 => ?_⟩
  · simp only [sideVal, smul_eq_mul]
    ring
  all_goals
    have hz : ∀ (c d θ : ℝ) (M : ℝ²), ‖M - (1 / 2 : ℝ) • (c • J (e θ) - d ^ 2 • e θ)‖ ≤ ‖M‖ + (|c| + d ^ 2) / 2 ∧
        ‖M + (1 / 2 : ℝ) • (c • J (e θ) - d ^ 2 • e θ)‖ ≤ ‖M‖ + (|c| + d ^ 2) / 2 := by
      intro c d θ M
      have h3 : ‖(1 / 2 : ℝ) • (c • J (e θ) - d ^ 2 • e θ)‖ ≤ (|c| + d ^ 2) / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have h4 := norm_sub_le (c • J (e θ)) (d ^ 2 • e θ)
        rw [norm_Je_mul, norm_e_mul, abs_of_nonneg (sq_nonneg d)] at h4
        linarith
      exact ⟨(norm_sub_le _ _).trans (by linarith), (norm_add_le _ _).trans (by linarith)⟩
    have habs : |(1 / 2 : ℝ) • (P2 s + Q2 s + R2 s + S2 s)| ≤ (|P2 s| + |Q2 s| + |R2 s| + |S2 s|) / 2 := by
      rw [smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have a1 := abs_add_le (P2 s + Q2 s + R2 s) (S2 s)
      have a2 := abs_add_le (P2 s + Q2 s) (R2 s)
      have a3 := abs_add_le (P2 s) (Q2 s)
      linarith
    refine habs.trans ((div_le_div_of_nonneg_right (add_le_add (add_le_add (add_le_add (bP s) (bQ s)) (bR s)) (bS s))
      (by norm_num)).trans ?_)
    have z1 := (hz (0 - B2 s) (t1 s - B1 s) (t s - B s) (m2 s)).1
    have z2 := (hz (0 - B2 s) (t1 s - B1 s) (t s - B s) (m2 s)).2
    have z3 := (hz (0 + B2 s) (t1 s + B1 s) (t s + B s) (m2 s)).1
    have z4 := (hz (0 + B2 s) (t1 s + B1 s) (t s + B s) (m2 s)).2
    rw [zero_sub, abs_neg] at z1 z2
    rw [zero_add] at z3 z4
    rw [zero_add, zero_sub]
  · have hpar : ∀ (v : ℝ²) (c θ : ℝ), ‖v - (1 / 2 : ℝ) • c • J (e θ)‖ ^ 2 + ‖v + (1 / 2 : ℝ) • c • J (e θ)‖ ^ 2 =
        2 * ‖v‖ ^ 2 + c ^ 2 / 2 := by
      intro v c θ
      have h3 := parallelogram_law_with_norm ℝ v ((1 / 2 : ℝ) • c • J (e θ))
      have h4 : ‖(1 / 2 : ℝ) • c • J (e θ)‖ ^ 2 = c ^ 2 / 4 := by
        rw [smul_smul, norm_Je_mul, sq_abs]; ring
      rw [h4] at h3
      linarith
    have := side_arith h11 h01
      (hpar (m1 s) (t1 s - B1 s) (t s - B s)) (hpar (m1 s) (t1 s + B1 s) (t s + B s)) z1 z2 z3 z4
    refine this.trans (le_of_eq ?_)
    rw [show (t1 s + B1 s) ^ 2 + (t1 s - B1 s) ^ 2 = 2 * (t1 s ^ 2 + B1 s ^ 2) by ring]
  · have hv : ∀ c θ : ℝ, ‖m1 s - (1 / 2 : ℝ) • c • J (e θ)‖ = |c| / 2 ∧ ‖m1 s + (1 / 2 : ℝ) • c • J (e θ)‖ = |c| / 2 := by
      intro c θ
      rw [h0, zero_sub, zero_add, norm_neg, smul_smul, norm_Je_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      constructor <;> ring
    rw [(hv _ _).1, (hv _ _).2, (hv _ _).1, (hv _ _).2]
    refine (side_arith_fixed h01 z1 z2 z3 z4).trans (le_of_eq ?_)
    rw [show (t1 s + B1 s) ^ 2 + (t1 s - B1 s) ^ 2 = 2 * (t1 s ^ 2 + B1 s ^ 2) by ring,
      show (t1 s + B1 s) * (t1 s - B1 s) = t1 s ^ 2 - B1 s ^ 2 by ring]

end

end E99Hoop.Sound
