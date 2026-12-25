module

public import E99Hoop.Cert.RoundBook

@[expose] public section

/-!
# Rounding, second part: one corner (push PAIRCERT, helper D)

* `cornerErr`: the digits `Gint` of a corner against `cornerG'` of the interpolated function; `norm_cornerG'_le`;
* `E_phase`, `edErr`: the digits of `E`, `rot` turns later at the offset `f`, against `E(R e θ)`;
* `trigErr`: the rounded cosines and sines of the positions against `exp(2πi s N/48)`;
* `nodeQ_sum`, `nodeB_sum`: the costs summed over all waves.
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.PairCert

noncomputable section

namespace Round

/- ### Angles in units -/

theorem fine_add (P : Par) (a b : ℕ) : fine P (a + b) = fine P a + fine P b := by
  unfold fine
  push_cast
  ring

theorem fine_sub (P : Par) {a b : ℕ} (h : b ≤ a) : fine P (a - b) = fine P a - fine P b := by
  unfold fine
  rw [Nat.cast_sub h]
  ring

theorem fine_shift (P : Par) (a : ℕ) : fine P (a * 2 ^ P.ff) = ang a := by
  unfold fine ang
  have h1 : (2 : ℝ) ^ (20 + P.ff) = 2 ^ 20 * 2 ^ P.ff := pow_add _ _ _
  rw [h1]
  push_cast
  field_simp

theorem ang_add (a b : ℕ) : ang (a + b) = ang a + ang b := by
  unfold ang
  push_cast
  ring

theorem ang_sub {a b : ℕ} (h : b ≤ a) : ang (a - b) = ang a - ang b := by
  unfold ang
  rw [Nat.cast_sub h]
  ring

theorem ang_right : ang 3145728 = π / 2 := by
  unfold ang
  push_cast
  ring

theorem ang_three : ang 9437184 = 3 * π / 2 := by
  unfold ang
  push_cast
  ring

theorem ang_half : ang 6291456 = π := by
  unfold ang
  push_cast
  ring

theorem ang_full (k : ℕ) : ang (12582912 * k) = k * (2 * π) := by
  unfold ang
  push_cast
  ring

theorem ang_unit : ang 1048576 = π / 6 := by
  unfold ang
  push_cast
  ring

theorem ang_mod (a : ℕ) : ang (a % 12582912) = ang a + ((-((a / 12582912 : ℕ) : ℤ) : ℤ) : ℝ) * (2 * π) := by
  have h1 := Nat.mod_add_div a 12582912
  have h2 : ang a = ang (a % 12582912) + ((a / 12582912 : ℕ) : ℝ) * (2 * π) := by
    rw [← ang_full, ← ang_add, h1]
  rw [h2]
  generalize a / 12582912 = q
  push_cast
  ring

/- ### Complex numbers from digits -/

theorem norm_le_two {z : ℂ} {a : ℝ} (h1 : |z.re| ≤ a) (h2 : |z.im| ≤ a) : ‖z‖ ≤ √2 * a :=
  (Complex.norm_le_sqrt_two_mul_max z).trans (mul_le_mul_of_nonneg_left (max_le h1 h2) (Real.sqrt_nonneg 2))

theorem cz_err {d : ℤ × ℤ} {S a : ℝ} {c : ℂ} (h1 : |(d.1 : ℝ) - S * c.re| ≤ a) (h2 : |(d.2 : ℝ) - S * c.im| ≤ a) : ‖cz d - (S : ℂ) * c‖ ≤ √2 * a := by
  apply norm_le_two
  · simpa [cz] using h1
  · simpa [cz] using h2

/-- The rounded division. -/
theorem cut_err (A : ℤ) {m : ℕ} (hm : 1 ≤ m) : |(((A + 2 ^ (m - 1)) / 2 ^ m : ℤ) : ℝ) - (A : ℝ) / 2 ^ m| ≤ 1 / 2 := by
  obtain ⟨m, rfl⟩ : ∃ l : ℕ, m = l + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hH : (0 : ℤ) < 2 ^ (m + 1) := by positivity
  have hR : (0 : ℝ) < 2 ^ (m + 1) := by positivity
  have h1 := Int.emod_nonneg (A + 2 ^ m) hH.ne'
  have h2 := Int.emod_lt_of_pos (A + 2 ^ m) hH
  have h3 := Int.mul_ediv_add_emod (A + 2 ^ m) (2 ^ (m + 1))
  set q : ℤ := (A + 2 ^ m) / 2 ^ (m + 1)
  set r : ℤ := (A + 2 ^ m) % 2 ^ (m + 1)
  have h1' : (0 : ℝ) ≤ r := by exact_mod_cast h1
  have h2' : (r : ℝ) < 2 ^ (m + 1) := by exact_mod_cast h2
  have h3' : (2 : ℝ) ^ (m + 1) * q + r = A + 2 ^ m := by exact_mod_cast h3
  have h4 : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m := by ring
  have h5 : (q : ℝ) - (A : ℝ) / 2 ^ (m + 1) = (2 ^ m - r) / 2 ^ (m + 1) := by
    field_simp
    linarith
  rw [h5, abs_div, abs_of_pos hR, div_le_iff₀ hR, abs_le]
  constructor <;> linarith

/-- The rounded division of two parts. -/
theorem cut_err2 (A B : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    ‖cz ((A + 2 ^ (m - 1)) / 2 ^ m, (B + 2 ^ (m - 1)) / 2 ^ m) - cz (A, B) / ((2 ^ m : ℝ) : ℂ)‖ ≤ √2 * (1 / 2) := by
  apply norm_le_two
  · have h := cut_err A hm
    have e1 : (cz ((A + 2 ^ (m - 1)) / 2 ^ m, (B + 2 ^ (m - 1)) / 2 ^ m) - cz (A, B) / ((2 ^ m : ℝ) : ℂ)).re =
        (((A + 2 ^ (m - 1)) / 2 ^ m : ℤ) : ℝ) - (A : ℝ) / 2 ^ m := by
      rw [Complex.sub_re, Complex.div_ofReal_re]
      rfl
    rw [e1]
    exact h
  · have h := cut_err B hm
    have e1 : (cz ((A + 2 ^ (m - 1)) / 2 ^ m, (B + 2 ^ (m - 1)) / 2 ^ m) - cz (A, B) / ((2 ^ m : ℝ) : ℂ)).im =
        (((B + 2 ^ (m - 1)) / 2 ^ m : ℤ) : ℝ) - (B : ℝ) / 2 ^ m := by
      rw [Complex.sub_im, Complex.div_ofReal_im]
      rfl
    rw [e1]
    exact h

/- ### The corner -/

/-- The four directions of the unit steps at a corner, in fine units. -/
def dl (P : Par) (pos Al : ℕ) : ℕ := (pos + Al + 3145728) * 2 ^ P.ff
def dr (P : Par) (pos Ac : ℕ) : ℕ := (pos + 9437184 - Ac) * 2 ^ P.ff

theorem cornerOf_eq (P : Par) (pos Al Bl Ac Bc en : ℕ) : cornerOf P.con pos Al Bl Ac Bc en =
    ⟨(interp P.con (dl P pos Al + Bl)).1 ++ ((interp P.con (dl P pos Al - Bl)).1 ++ ((interp P.con (dr P pos Ac + Bc)).2 ++ (interp P.con (dr P pos Ac - Bc)).2)),
      (interp P.con (dl P pos Al + Bl)).2 ++ ((interp P.con (dl P pos Al - Bl)).2 ++ ((interp P.con (dr P pos Ac + Bc)).1 ++ (interp P.con (dr P pos Ac - Bc)).1)),
      en, pos / P.st⟩ := by
  have h1 : dl P pos Al = Nat.shiftLeft (Nat.add (Nat.add pos Al) 3145728) P.ff := (Nat.shiftLeft_eq _ _).symm
  have h2 : dr P pos Ac = Nat.shiftLeft (Nat.sub (Nat.add pos 9437184) Ac) P.ff := (Nat.shiftLeft_eq _ _).symm
  rw [h1, h2]
  simp only [← appL_eq]
  rfl

/-- The costs of the four directions. -/
def cornQ (P : Par) (pos Al Bl Ac Bc j : ℕ) (g : ℝ → ℂ) : ℝ :=
  nodeQ P (dl P pos Al + Bl) j g + nodeQ P (dl P pos Al - Bl) j g + nodeQ P (dr P pos Ac + Bc) j g + nodeQ P (dr P pos Ac - Bc) j g

/-- The bounds of the four directions. -/
def cornB (P : Par) (pos Al Bl Ac Bc j : ℕ) (g : ℝ → ℂ) : ℝ :=
  nodeB P (dl P pos Al + Bl) j g + nodeB P (dl P pos Al - Bl) j g + nodeB P (dr P pos Ac + Bc) j g + nodeB P (dr P pos Ac - Bc) j g

theorem dirs {P : Par} (pos Al Bl Ac Bc : ℕ) (hBl : Bl ≤ 3 * 2 ^ (20 + P.ff)) (hBc : Bc ≤ 3 * 2 ^ (20 + P.ff)) (hAc : Ac ≤ 6291456) :
    fine P (dl P pos Al + Bl) = ang pos + ang Al + π / 2 + fine P Bl ∧ fine P (dl P pos Al - Bl) = ang pos + ang Al + π / 2 - fine P Bl ∧
      fine P (dr P pos Ac + Bc) = ang pos + 3 * π / 2 - ang Ac + fine P Bc ∧ fine P (dr P pos Ac - Bc) = ang pos + 3 * π / 2 - ang Ac - fine P Bc := by
  have h0 : (2 : ℕ) ^ (20 + P.ff) = 1048576 * 2 ^ P.ff := by
    rw [pow_add]
    norm_num
  rw [h0, ← mul_assoc] at hBl hBc
  have h1 : Bl ≤ dl P pos Al := hBl.trans (Nat.mul_le_mul_right _ (by omega))
  have h2 : Bc ≤ dr P pos Ac := hBc.trans (Nat.mul_le_mul_right _ (by omega))
  have h3 : fine P (dl P pos Al) = ang pos + ang Al + π / 2 := by
    rw [dl, fine_shift, ang_add, ang_add, ang_right]
  have h4 : fine P (dr P pos Ac) = ang pos + 3 * π / 2 - ang Ac := by
    rw [dr, fine_shift, ang_sub (by omega), ang_add, ang_three]
  exact ⟨by rw [fine_add, h3], by rw [fine_sub P h1, h3], by rw [fine_add, h4], by rw [fine_sub P h2, h4]⟩

/-- The angles of `cornerG'` are those of the four directions. -/
theorem cornerG'_dirs {P : Par} (g : ℝ → ℂ) (pos Al Bl Ac Bc j : ℕ) (k : ℤ) (hBl : Bl ≤ 3 * 2 ^ (20 + P.ff)) (hBc : Bc ≤ 3 * 2 ^ (20 + P.ff)) (hAc : Ac ≤ 6291456) {θ : ℝ}
    (hθ : θ = 2 * π * j / P.n + ang pos + k * (2 * π)) : cornerG' g θ (ang Al) (fine P Bl) (ang Ac) (fine P Bc) =
      g (2 * π * j / P.n + fine P (dl P pos Al + Bl) + k * (2 * π)) + g (2 * π * j / P.n + fine P (dl P pos Al - Bl) + k * (2 * π)) -
        g (2 * π * j / P.n + fine P (dr P pos Ac + Bc) + k * (2 * π)) - g (2 * π * j / P.n + fine P (dr P pos Ac - Bc) + k * (2 * π)) := by
  obtain ⟨h1, h2, h3, h4⟩ := dirs (P := P) pos Al Bl Ac Bc hBl hBc hAc
  rw [h1, h2, h3, h4, hθ, cornerG']
  congr 1
  · congr 1
    · congr 1
      · congr 1
        ring
      · congr 1
        ring
    · congr 1
      ring
  · congr 1
    ring

theorem norm_cornerG'_le {P : Par} (h : P.Good) {g : ℝ → ℂ} (hg : Per g) (pos Al Bl Ac Bc j : ℕ) (k : ℤ) (hBl : Bl ≤ 3 * 2 ^ (20 + P.ff))
    (hBc : Bc ≤ 3 * 2 ^ (20 + P.ff)) (hAc : Ac ≤ 6291456) {θ : ℝ} (hθ : θ = 2 * π * j / P.n + ang pos + k * (2 * π)) :
    ‖cornerG' (lag4 P.nn g) θ (ang Al) (fine P Bl) (ang Ac) (fine P Bc)‖ ≤ cornB P pos Al Bl Ac Bc j g := by
  rw [cornerG'_dirs _ pos Al Bl Ac Bc j k hBl hBc hAc hθ]
  unfold cornB
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_lag4_le h hg _ j k)
    (norm_lag4_le h hg _ j k))) (norm_lag4_le h hg _ j k))) (norm_lag4_le h hg _ j k))

/-- **The digits of `G` at a corner.** -/
theorem cornerErr {P : Par} (h : P.Good) {g : ℝ → ℂ} (hg : Per g) (td : Dig) (p i : ℕ)
    (hz : ∀ r < P.mm, ∀ j < P.n, ‖cz (td r p i j) - ((2 ^ P.sm : ℝ) : ℂ) * nv P g (r + P.mm * j)‖ ≤ √2) (pos Al Bl Ac Bc en j : ℕ) (k : ℤ)
    (hBl : Bl ≤ 3 * 2 ^ (20 + P.ff)) (hBc : Bc ≤ 3 * 2 ^ (20 + P.ff)) (hAc : Ac ≤ 6291456) {θ : ℝ} (hθ : θ = 2 * π * j / P.n + ang pos + k * (2 * π)) :
    ‖cz (Gint P td (cornerOf P.con pos Al Bl Ac Bc en) p i j) - ((2 ^ P.sm : ℝ) : ℂ) * cornerG' (lag4 P.nn g) θ (ang Al) (fine P Bl) (ang Ac) (fine P Bc)‖ ≤
      √2 * 5.6 + 2 ^ P.sm / 2 ^ P.sw * cornQ P pos Al Bl Ac Bc j g := by
  have hW : (0 : ℝ) < 2 ^ P.sw := by positivity
  have hWc : ((2 ^ P.sw : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  set z : ℕ → ℕ → ℂ := fun r j => cz (td r p i j) with hzdef
  have d1 := dirErr h hg z hz (dl P pos Al + Bl) j k
  have d2 := dirErr h hg z hz (dl P pos Al - Bl) j k
  have d3 := dirErr h hg z hz (dr P pos Ac + Bc) j k
  have d4 := dirErr h hg z hz (dr P pos Ac - Bc) j k
  rw [cornerG'_dirs _ pos Al Bl Ac Bc j k hBl hBc hAc hθ]
  set C : Corner := cornerOf P.con pos Al Bl Ac Bc en with hC
  -- the cut
  set A : ℤ := ndSum P (fun r j => (td r p i j).1) C.pos j - ndSum P (fun r j => (td r p i j).1) C.neg j with hA
  set B : ℤ := ndSum P (fun r j => (td r p i j).2) C.pos j - ndSum P (fun r j => (td r p i j).2) C.neg j with hB
  have hG : Gint P td C p i j = ((A + 2 ^ (P.sw - 1)) / 2 ^ P.sw, (B + 2 ^ (P.sw - 1)) / 2 ^ P.sw) := rfl
  have hcut := cut_err2 A B (m := P.sw) (by have := h.sw_lo; omega)
  rw [← hG] at hcut
  have hAB : cz (A, B) = cnd P z C.pos j - cnd P z C.neg j := by
    rw [hzdef, cnd_cz P (fun r j => td r p i j), cnd_cz P (fun r j => td r p i j), hA, hB]
    apply Complex.ext <;> simp [cz]
  have hpos : cnd P z C.pos j = cnd P z (interp P.con (dl P pos Al + Bl)).1 j + (cnd P z (interp P.con (dl P pos Al - Bl)).1 j +
      (cnd P z (interp P.con (dr P pos Ac + Bc)).2 j + cnd P z (interp P.con (dr P pos Ac - Bc)).2 j)) := by
    rw [hC, cornerOf_eq]
    simp only [cnd_append]
  have hneg : cnd P z C.neg j = cnd P z (interp P.con (dl P pos Al + Bl)).2 j + (cnd P z (interp P.con (dl P pos Al - Bl)).2 j +
      (cnd P z (interp P.con (dr P pos Ac + Bc)).1 j + cnd P z (interp P.con (dr P pos Ac - Bc)).1 j)) := by
    rw [hC, cornerOf_eq]
    simp only [cnd_append]
  set g1 : ℂ := lag4 P.nn g (2 * π * j / P.n + fine P (dl P pos Al + Bl) + k * (2 * π))
  set g2 : ℂ := lag4 P.nn g (2 * π * j / P.n + fine P (dl P pos Al - Bl) + k * (2 * π))
  set g3 : ℂ := lag4 P.nn g (2 * π * j / P.n + fine P (dr P pos Ac + Bc) + k * (2 * π))
  set g4 : ℂ := lag4 P.nn g (2 * π * j / P.n + fine P (dr P pos Ac - Bc) + k * (2 * π))
  have hsum : ‖cz (A, B) - ((2 ^ P.sm : ℝ) : ℂ) * ((2 ^ P.sw : ℝ) : ℂ) * (g1 + g2 - g3 - g4)‖ ≤
      √2 * (5 * 2 ^ P.sw + 16) + 2 ^ P.sm * cornQ P pos Al Bl Ac Bc j g := by
    rw [hAB, hpos, hneg]
    refine le_trans (le_of_eq ?_) (((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add d1 d2)) d3)) d4)).trans
      (le_of_eq ?_))
    · congr 1
      ring
    · unfold cornQ
      ring
  have hdiv : ‖cz (A, B) / ((2 ^ P.sw : ℝ) : ℂ) - ((2 ^ P.sm : ℝ) : ℂ) * (g1 + g2 - g3 - g4)‖ ≤
      (√2 * (5 * 2 ^ P.sw + 16) + 2 ^ P.sm * cornQ P pos Al Bl Ac Bc j g) / 2 ^ P.sw := by
    have e1 : cz (A, B) / ((2 ^ P.sw : ℝ) : ℂ) - ((2 ^ P.sm : ℝ) : ℂ) * (g1 + g2 - g3 - g4) =
        (cz (A, B) - ((2 ^ P.sm : ℝ) : ℂ) * ((2 ^ P.sw : ℝ) : ℂ) * (g1 + g2 - g3 - g4)) / ((2 ^ P.sw : ℝ) : ℂ) := by
      field_simp
    rw [e1, norm_div, Complex.norm_real, Real.norm_of_nonneg hW.le]
    exact div_le_div_of_nonneg_right hsum hW.le
  have hW2 : (1024 : ℝ) ≤ 2 ^ P.sw := by
    calc (1024 : ℝ) = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ P.sw := pow_le_pow_right₀ (by norm_num) h.sw_lo
  have h16 : (16 : ℝ) / 2 ^ P.sw ≤ 1 / 64 := by
    rw [div_le_iff₀ hW]
    linarith
  have e2 : (√2 * (5 * 2 ^ P.sw + 16) + 2 ^ P.sm * cornQ P pos Al Bl Ac Bc j g) / 2 ^ P.sw =
      √2 * (5 + 16 / 2 ^ P.sw) + 2 ^ P.sm / 2 ^ P.sw * cornQ P pos Al Bl Ac Bc j g := by
    field_simp
  rw [e2] at hdiv
  have h17 := mul_le_mul_of_nonneg_left h16 (Real.sqrt_nonneg 2)
  have h18 := Real.sqrt_nonneg 2
  refine (norm_sub_le_norm_sub_add_norm_sub _ (cz (A, B) / ((2 ^ P.sw : ℝ) : ℂ)) _).trans ((add_le_add hcut hdiv).trans ?_)
  linarith

/- ### The factor `E` -/

/-- `E_(p,q)(R e θ)` by the phase of the kernel. -/
theorem E_phase (w : WaveCoef) (p : ℕ) (hp : w.p = (p : ℤ)) (R θ : ℝ) :
    w.E (R • e θ) = Complex.exp ((phase R θ p ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ : ℝ) * Complex.I) := by
  have hq : ((Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ : ℤ) : ℝ) * ((w.q.natAbs : ℕ) : ℝ) = (w.q : ℝ) := by
    have : Wave.sg ⟨w.q.natAbs, decide (0 ≤ w.q)⟩ * ((w.q.natAbs : ℕ) : ℤ) = w.q := by
      unfold Wave.sg
      by_cases h : 0 ≤ w.q
      · simp only [h, decide_true, if_true]
        omega
      · simp only [h, decide_false, Bool.false_eq_true, if_false]
        omega
    have h := congrArg (Int.cast : ℤ → ℝ) this
    rwa [Int.cast_mul, Int.cast_natCast] at h
  have h3 : √3 ≠ 0 := by positivity
  have h33 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs : Real.sin (θ + 2 * π / 3) = -(1 / 2) * Real.sin θ + √3 / 2 * Real.cos θ := by
    rw [show θ + 2 * π / 3 = θ + (π - π / 3) by ring, Real.sin_add, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring
  have hpr : (w.p : ℝ) = (p : ℝ) := by
    rw [hp]
    simp
  rw [WaveCoef.E]
  congr 3
  rw [inner_smul_right, inner_eq]
  unfold phase
  simp only [WaveCoef.k, e_zero_coord, e_one_coord, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hq, hs, hpr]
  field_simp
  ring

theorem phase_per (R θ : ℝ) (p : ℕ) (w : Wave) (k : ℤ) : phase R (θ + k * (2 * π)) p w = phase R θ p w := by
  unfold phase
  rw [show θ + k * (2 * π) + 2 * π / 3 = θ + 2 * π / 3 + k * (2 * π) by ring, Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Turn `j` at `pos = rot·st + f` is turn `j + rot` at the offset `f`. -/
theorem turn_off {P : Par} (h : P.Good) (pos j : ℕ) (k : ℤ) : ∃ l : ℤ,
    2 * π * j / P.n + ang pos + k * (2 * π) = 2 * π * ((j + pos / P.st) % P.n : ℕ) / P.n + ang (pos % P.st) + l * (2 * π) := by
  have hn : (0 : ℝ) < P.n := by exact_mod_cast h.rd_n_pos
  have hst : (P.st : ℝ) * P.n = 12 * 2 ^ 20 := by exact_mod_cast h.rd_st_eq
  have h1 : (pos : ℝ) = (pos % P.st : ℕ) + P.st * (pos / P.st : ℕ) := by exact_mod_cast (Nat.mod_add_div pos P.st).symm
  have h2 : ((j : ℝ) + (pos / P.st : ℕ)) = ((j + pos / P.st) % P.n : ℕ) + P.n * ((j + pos / P.st) / P.n : ℕ) := by
    exact_mod_cast (Nat.mod_add_div (j + pos / P.st) P.n).symm
  refine ⟨k + (((j + pos / P.st) / P.n : ℕ) : ℤ), ?_⟩
  have h3 : ang pos = ang (pos % P.st) + 2 * π * (pos / P.st : ℕ) / P.n := by
    unfold ang
    rw [h1]
    have h4 : (P.st : ℝ) = 12 * 2 ^ 20 / P.n := by
      rw [eq_div_iff hn.ne', hst]
    rw [show (((pos % P.st : ℕ) : ℝ) + (P.st : ℝ) * ((pos / P.st : ℕ) : ℝ)) / 2 ^ 20 = ((pos % P.st : ℕ) : ℝ) / 2 ^ 20 + (P.st : ℝ) * ((pos / P.st : ℕ) : ℝ) / 2 ^ 20 by ring]
    have h5 : ((P.st : ℝ) * ((pos / P.st : ℕ) : ℝ)) / 2 ^ 20 = 12 * ((pos / P.st : ℕ) : ℝ) / P.n := by
      rw [h4]
      field_simp
    rw [h5]
    ring
  have h6 : (((j + pos / P.st) % P.n : ℕ) : ℝ) = j + (pos / P.st : ℕ) - P.n * ((j + pos / P.st) / P.n : ℕ) := by linarith
  rw [h3, h6]
  generalize (j + pos / P.st) / P.n = q
  push_cast
  field_simp
  ring

/-- **The digits of `E` at a corner.** -/
theorem edErr {P : Par} (h : P.Good) (w : WaveCoef) (p : ℕ) (hp : w.p = (p : ℤ)) (R : ℝ) (d : ℕ → ℤ × ℤ) (a : ℝ) (pos f : ℕ) (hf : f = pos % P.st)
    (hd : ∀ j < P.n, |((d j).1 : ℝ) - 2 ^ P.se * Real.cos (phase R (2 * π * j / P.n + ang f) p ⟨w.q.natAbs, decide (0 ≤ w.q)⟩)| ≤ a ∧
      |((d j).2 : ℝ) - 2 ^ P.se * Real.sin (phase R (2 * π * j / P.n + ang f) p ⟨w.q.natAbs, decide (0 ≤ w.q)⟩)| ≤ a) (j : ℕ) (k : ℤ) {θ : ℝ}
    (hθ : θ = 2 * π * j / P.n + ang pos + k * (2 * π)) : ‖cz (d ((j + pos / P.st) % P.n)) - ((2 ^ P.se : ℝ) : ℂ) * w.E (R • e θ)‖ ≤ √2 * a := by
  obtain ⟨l, hl⟩ := turn_off h pos j k
  obtain ⟨h1, h2⟩ := hd ((j + pos / P.st) % P.n) (Nat.mod_lt _ h.rd_n_pos)
  rw [E_phase w p hp, hθ, hl, phase_per, ← hf]
  apply cz_err
  · rw [Complex.exp_ofReal_mul_I_re]
    exact h1
  · rw [Complex.exp_ofReal_mul_I_im]
    exact h2

/- ### The positions -/

/-- The rounded cosines and sines. -/
theorem trigErr {P : Par} (h : P.Good) {ct sn : ℕ → ℤ} {eT : ℝ} (hT : TrigOK P ct sn eT) (s : ℤ) (hs : s = 1 ∨ s = -1) (N : ℕ) :
    ‖cz (ct N, s * sn N) / ((P.tt : ℝ) : ℂ) - Complex.exp ((2 * π * (s * N) / 48 : ℝ) * Complex.I)‖ ≤ √2 * eT / P.tt := by
  have htt : (0 : ℝ) < P.tt := by
    have := h.tt_lo
    exact_mod_cast (by omega : 0 < P.tt)
  have httc : ((P.tt : ℝ) : ℂ) ≠ 0 := by exact_mod_cast htt.ne'
  obtain ⟨h1, h2⟩ := hT N
  have h3 : ‖cz (ct N, s * sn N) - ((P.tt : ℝ) : ℂ) * Complex.exp ((2 * π * (s * N) / 48 : ℝ) * Complex.I)‖ ≤ √2 * eT := by
    apply cz_err
    · rw [Complex.exp_ofReal_mul_I_re]
      rcases hs with rfl | rfl
      · simpa using h1
      · have : 2 * π * (((-1 : ℤ) : ℝ) * N) / 48 = -(2 * π * N / 48) := by
          push_cast
          ring
        rw [this, Real.cos_neg]
        exact h1
    · rw [Complex.exp_ofReal_mul_I_im]
      rcases hs with rfl | rfl
      · simpa using h2
      · have : 2 * π * (((-1 : ℤ) : ℝ) * N) / 48 = -(2 * π * N / 48) := by
          push_cast
          ring
        rw [this, Real.sin_neg]
        rw [abs_sub_comm] at h2
        refine le_trans (le_of_eq ?_) h2
        push_cast
        congr 1
        ring
  have e1 : cz (ct N, s * sn N) / ((P.tt : ℝ) : ℂ) - Complex.exp ((2 * π * (s * N) / 48 : ℝ) * Complex.I) =
      (cz (ct N, s * sn N) - ((P.tt : ℝ) : ℂ) * Complex.exp ((2 * π * (s * N) / 48 : ℝ) * Complex.I)) / ((P.tt : ℝ) : ℂ) := by
    field_simp
  rw [e1, norm_div, Complex.norm_real, Real.norm_of_nonneg htt.le]
  exact div_le_div_of_nonneg_right h3 htt.le

/- ### The costs of all waves -/

theorem nodeQ_sum {ι : Type} (s : Finset ι) (P : Par) (G : ι → ℝ → ℂ) {gs : ℝ} (hgs : ∀ ν : ℕ, ∑ x ∈ s, ‖nv P (G x) ν‖ ≤ gs) (β j : ℕ) :
    ∑ x ∈ s, nodeQ P β j (G x) ≤ 6 * gs := by
  simp only [nodeQ, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [hgs (mid P β j - 1), hgs (mid P β j), hgs (mid P β j + 1), hgs (mid P β j + 2)]

theorem nodeB_sum {ι : Type} (s : Finset ι) (P : Par) (G : ι → ℝ → ℂ) {gs : ℝ} (h0 : 0 ≤ gs) (hgs : ∀ ν : ℕ, ∑ x ∈ s, ‖nv P (G x) ν‖ ≤ gs) (β j : ℕ) :
    ∑ x ∈ s, nodeB P β j (G x) ≤ 5 / 4 * gs := by
  have hx := frac_mem P β
  obtain ⟨a0, a1, a2, a3⟩ := L_nonneg hx.1 hx.2.le
  simp only [nodeB, Finset.sum_add_distrib, ← Finset.mul_sum]
  have b0 := mul_le_mul_of_nonneg_left (hgs (mid P β j - 1)) a0
  have b1 := mul_le_mul_of_nonneg_left (hgs (mid P β j)) a1
  have b2 := mul_le_mul_of_nonneg_left (hgs (mid P β j + 1)) a2
  have b3 := mul_le_mul_of_nonneg_left (hgs (mid P β j + 2)) a3
  have c := mul_le_mul_of_nonneg_right (L_small (frac P β)) h0
  have e1 : L1 (frac P β) * gs = gs + (L0 (frac P β) + L3 (frac P β)) * gs - L2 (frac P β) * gs := by
    rw [L_sum]
    ring
  linarith

theorem cornQ_sum {ι : Type} (s : Finset ι) (P : Par) (G : ι → ℝ → ℂ) {gs : ℝ} (hgs : ∀ ν : ℕ, ∑ x ∈ s, ‖nv P (G x) ν‖ ≤ gs) (pos Al Bl Ac Bc j : ℕ) :
    ∑ x ∈ s, cornQ P pos Al Bl Ac Bc j (G x) ≤ 24 * gs := by
  simp only [cornQ, Finset.sum_add_distrib]
  linarith [nodeQ_sum s P G hgs (dl P pos Al + Bl) j, nodeQ_sum s P G hgs (dl P pos Al - Bl) j, nodeQ_sum s P G hgs (dr P pos Ac + Bc) j,
    nodeQ_sum s P G hgs (dr P pos Ac - Bc) j]

theorem cornB_sum {ι : Type} (s : Finset ι) (P : Par) (G : ι → ℝ → ℂ) {gs : ℝ} (h0 : 0 ≤ gs) (hgs : ∀ ν : ℕ, ∑ x ∈ s, ‖nv P (G x) ν‖ ≤ gs)
    (pos Al Bl Ac Bc j : ℕ) : ∑ x ∈ s, cornB P pos Al Bl Ac Bc j (G x) ≤ 5 * gs := by
  simp only [cornB, Finset.sum_add_distrib]
  linarith [nodeB_sum s P G h0 hgs (dl P pos Al + Bl) j, nodeB_sum s P G h0 hgs (dl P pos Al - Bl) j, nodeB_sum s P G h0 hgs (dr P pos Ac + Bc) j,
    nodeB_sum s P G h0 hgs (dr P pos Ac - Bc) j]

end Round

end

end E99Hoop.PairCert
