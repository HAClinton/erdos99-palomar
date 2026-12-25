module

public import E99Hoop.Sound.Consts

@[expose] public section

/-!
# Continuity of a side, and `B = arccos c` along a path (push HSOUND)

* `continuous_sideVal`: `sideVal ws` is continuous in the midpoint, the direction and `B` together;
* `arccos_path`: the first two derivatives of `B = arccos c`, for `|c| < 1` (`cert/CERT_READY.md`, 5).
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert

namespace E99Hoop.Sound

noncomputable section

theorem continuous_e' : Continuous e := (contDiff_e (n := 0)).continuous

theorem continuous_stepU (ws : List WaveCoef) : Continuous fun x : ℝ × ℝ² => stepU ws x.1 x.2 := by
  induction ws with
  | nil => simpa [stepU] using continuous_const
  | cons w ws ih =>
    have h1 : Continuous fun x : ℝ × ℝ² => (wt w x.1 * w.E x.2).re := by
      refine Complex.continuous_re.comp (((contDiff_wt w (n := 0)).continuous.comp continuous_fst).mul ?_)
      refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
      exact continuous_const.mul (continuous_const.inner continuous_snd)
    have h2 : Continuous fun x : ℝ × ℝ² => (wt w x.1 * w.E x.2).re + stepU ws x.1 x.2 := h1.add ih
    simpa only [stepU, List.map_cons, List.sum_cons, wt] using h2

theorem continuous_sideVal (ws : List WaveCoef) : Continuous fun x : ℝ² × ℝ × ℝ => sideVal ws x.1 x.2.1 x.2.2 := by
  have hs := continuous_stepU ws
  have hm : Continuous fun x : ℝ² × ℝ × ℝ => x.1 := continuous_fst
  have ht : Continuous fun x : ℝ² × ℝ × ℝ => x.2.1 := continuous_fst.comp continuous_snd
  have hB : Continuous fun x : ℝ² × ℝ × ℝ => x.2.2 := continuous_snd.comp continuous_snd
  have hp : Continuous fun x : ℝ² × ℝ × ℝ => (1 / 2 : ℝ) • e (x.2.1 + x.2.2) := (continuous_e'.comp (ht.add hB)).const_smul (1 / 2 : ℝ)
  have hn : Continuous fun x : ℝ² × ℝ × ℝ => (1 / 2 : ℝ) • e (x.2.1 - x.2.2) := (continuous_e'.comp (ht.sub hB)).const_smul (1 / 2 : ℝ)
  exact ((((hs.comp ((ht.add hB).prodMk (hm.sub hn))).add (hs.comp ((ht.add hB).prodMk (hm.add hn)))).add
    (hs.comp ((ht.sub hB).prodMk (hm.sub hp)))).add (hs.comp ((ht.sub hB).prodMk (hm.add hp)))).div_const 2

/-- `B = arccos c` along a path. -/
theorem arccos_path {I : Set ℝ} {c c1 c2 : ℝ → ℝ} (hc : Path2 I c c1 c2) (h : ∀ s ∈ I, |c s| < 1) :
    Path2 I (fun s : ℝ => Real.arccos (c s)) (fun s : ℝ => -(c1 s / √(1 - c s ^ 2)))
      (fun s : ℝ => -((c2 s + c s * (c1 s ^ 2 / (1 - c s ^ 2))) / √(1 - c s ^ 2))) := by
  have hpos : ∀ s ∈ I, 0 < 1 - c s ^ 2 := fun s hs => by
    have := (sq_lt_one_iff_abs_lt_one (c s)).2 (h s hs)
    linarith
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have h1 := abs_lt.1 (h s hs)
    have h2 := (Real.hasDerivAt_arccos (by linarith : c s ≠ -1) (by linarith : c s ≠ 1)).comp s (hc.d1 s hs)
    refine h2.congr_deriv ?_
    ring
  · have h0 := hpos s hs
    have hr : 0 < √(1 - c s ^ 2) := Real.sqrt_pos.2 h0
    have h1 : HasDerivAt (fun x : ℝ => 1 - c x ^ 2) (-(2 * c s * c1 s)) s := by
      refine (((hc.d1 s hs).pow 2).const_sub 1).congr_deriv ?_
      simp
    have h2 := ((hc.d2 s hs).div (h1.sqrt h0.ne') hr.ne').neg
    refine h2.congr_deriv ?_
    have h3 : √(1 - c s ^ 2) ^ 2 = 1 - c s ^ 2 := Real.sq_sqrt h0.le
    generalize √(1 - c s ^ 2) = r at *
    rw [← h3]
    field_simp
    ring

end

end E99Hoop.Sound
