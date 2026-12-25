module

public import E99Hoop.Wave.Circle

@[expose] public section

/-!
# The mirror of the two tables, and (C) for sorted triangles only (CHAIN2 section 3.2.3, "The mirror")

* `mirX v = (v 0, -v 1)`, the mirror in the line of `P_A`; `-mirX v` is the mirror in the line of `P_R`;
* `phiA_mirror`, `phiR_mirror`: `Φ(σp, σq) = -Φ(p, q)` for these mirrors, an identity between the integers of the tables;
* `condC_of_sorted`: for an odd periodic `Φ` with such a mirror, (C) follows from the inequality for `A₁ ≤ A₂ ≤ A₃` only, the centre in one cell and
  the turn in one full turn; `condC_R_of_sorted`, `condC_A_of_sorted`: **what a certificate has to supply** for the two tables.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

noncomputable section

/-- The mirror in the line of direction `e 0`. -/
def mirX (v : ℝ²) : ℝ² := !₂[v 0, -v 1]

@[simp] theorem mirX_zero_coord (v : ℝ²) : mirX v 0 = v 0 := rfl
@[simp] theorem mirX_one_coord (v : ℝ²) : mirX v 1 = -v 1 := rfl

theorem mirX_add (v w : ℝ²) : mirX (v + w) = mirX v + mirX w := by
  apply ext2 <;> simp <;> ring
theorem mirX_sub (v w : ℝ²) : mirX (v - w) = mirX v - mirX w := by
  apply ext2 <;> simp <;> ring
theorem mirX_smul (c : ℝ) (v : ℝ²) : mirX (c • v) = c • mirX v := by
  apply ext2 <;> simp
theorem inner_mirX (v w : ℝ²) : inner ℝ v (mirX w) = inner ℝ (mirX v) w := by
  simp only [inner_eq, mirX_zero_coord, mirX_one_coord]; ring
theorem norm_mirX (v : ℝ²) : ‖mirX v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq, mirX_zero_coord, mirX_one_coord, neg_sq]
theorem dist_mirX (v w : ℝ²) : dist (mirX v) (mirX w) = dist v w := by
  rw [dist_eq_norm, dist_eq_norm, ← mirX_sub, norm_mirX]
theorem J_mirX (v : ℝ²) : J (mirX v) = -mirX (J v) := by
  apply ext2 <;> simp
theorem cross_mirX (v w : ℝ²) : cross (mirX v) (mirX w) = -cross v w := by
  simp only [cross, mirX_zero_coord, mirX_one_coord]; ring

theorem stepL_mirX (v : ℝ²) : stepL (mirX v) = mirX (stepR v) := by
  rw [stepL, stepR, norm_mirX, J_mirX, mirX_sub, mirX_smul, mirX_smul]
  module
theorem stepR_mirX (v : ℝ²) : stepR (mirX v) = mirX (stepL v) := by
  rw [stepL, stepR, norm_mirX, J_mirX, mirX_add, mirX_smul, mirX_smul]
  module

/- ### The kernel -/

theorem rowTerm_flip (n h c s : ℝ) : rowTerm n (-h) c (-s) = -rowTerm n h c s := by
  simp only [rowTerm, mul_neg, neg_mul, neg_neg]
  ring

theorem rowTerm_neg_wave (n h c s : ℝ) : rowTerm (-n) (-h) c s = -rowTerm n h c s := by
  simp only [rowTerm, mul_neg, neg_mul, Real.cos_neg, sinc_neg]
  ring

theorem polK_neg_wave (k u : ℝ²) : polK (-k) u = -polK k u := by
  simp only [polK, inner_neg_left, rowTerm_neg_wave]
  ring

theorem polK_mirX (k u : ℝ²) : polK k (mirX u) = -polK (mirX k) u := by
  have key : ∀ a b : ℝ, mirX (e a) = -e b → ∀ k u : ℝ²,
      rowTerm (inner ℝ k (e a)) (inner ℝ k (J (e a))) (inner ℝ (mirX u) (e a)) (inner ℝ (mirX u) (J (e a))) =
        -rowTerm (inner ℝ (mirX k) (e b)) (inner ℝ (mirX k) (J (e b))) (inner ℝ u (e b)) (inner ℝ u (J (e b))) := by
    intro a b hab k u
    have h1 : e a = -mirX (e b) := by
      apply ext2
      · have := congrFun (congrArg WithLp.ofLp hab) 0
        simpa using this
      · have := congrFun (congrArg WithLp.ofLp hab) 1
        simp at this ⊢
        exact this
    have h2 : J (e a) = mirX (J (e b)) := by rw [h1, J_neg, J_mirX, neg_neg]
    rw [h2, h1, inner_neg_right, inner_neg_right]
    have h3 : ∀ v w : ℝ², inner ℝ (mirX (mirX v)) w = inner ℝ v w := by
      intro v w
      simp only [inner_eq, mirX_zero_coord, mirX_one_coord, neg_neg]
    simp only [inner_mirX, h3]
    simp only [rowTerm, mul_neg, neg_mul, Real.cos_neg, sinc_neg, neg_neg, ← sub_eq_add_neg, sub_neg_eq_add]
    ring
  have h0 : rowTerm (inner ℝ k (e 0)) (inner ℝ k (J (e 0))) (inner ℝ (mirX u) (e 0)) (inner ℝ (mirX u) (J (e 0))) =
      -rowTerm (inner ℝ (mirX k) (e 0)) (inner ℝ (mirX k) (J (e 0))) (inner ℝ u (e 0)) (inner ℝ u (J (e 0))) := by
    rw [← rowTerm_flip]
    congr 1 <;> simp [inner_eq]
  have e120 : mirX (e (π / 3)) = -e (π / 3 + π / 3) := by
    have := e_add_two_pi_div_three 0
    rw [zero_add] at this
    rw [this]
    apply ext2
    · simp only [mirX_zero_coord, PiLp.neg_apply, PiLp.sub_apply, e_zero_coord, Real.cos_zero, Real.cos_pi_div_three]; norm_num
    · simp only [mirX_one_coord, PiLp.neg_apply, PiLp.sub_apply, e_one_coord, Real.sin_zero, sub_zero]
  have e60 : mirX (e (π / 3 + π / 3)) = -e (π / 3) := by
    have := e_add_two_pi_div_three 0
    rw [zero_add] at this
    rw [this]
    apply ext2
    · simp only [mirX_zero_coord, PiLp.neg_apply, PiLp.sub_apply, e_zero_coord, Real.cos_zero, Real.cos_pi_div_three]; norm_num
    · simp only [mirX_one_coord, PiLp.neg_apply, PiLp.sub_apply, e_one_coord, Real.sin_zero, sub_zero]
  rw [polK, polK, h0, key _ _ e120, key _ _ e60]
  ring

/- ### Operations on the data of a wave -/

namespace WaveCoef

/-- The wave `mirX k` with `c, -α, β`. -/
def mir (w : WaveCoef) : WaveCoef where
  p := w.p
  q := w.p - w.q
  c := w.c
  deg := w.deg
  α j := -w.α j
  β := w.β

/-- The wave `-k` with the negated conjugates: the same function. -/
def conjNeg (w : WaveCoef) : WaveCoef where
  p := -w.p
  q := -w.q
  c := -(starRingEnd ℂ) w.c
  deg := w.deg
  α j := -(starRingEnd ℂ) (w.α j)
  β j := -(starRingEnd ℂ) (w.β j)

/-- The wave `-k` with the negated coefficients. -/
def negNeg (w : WaveCoef) : WaveCoef where
  p := -w.p
  q := -w.q
  c := -w.c
  deg := w.deg
  α j := -w.α j
  β j := -w.β j

/-- The same `k` with the negated coefficients. -/
def negC (w : WaveCoef) : WaveCoef where
  p := w.p
  q := w.q
  c := -w.c
  deg := w.deg
  α j := -w.α j
  β j := -w.β j

variable (w : WaveCoef)

theorem phi_negC (p q : ℝ²) : w.negC.phi p q = -w.phi p q := by
  have hk : w.negC.k = w.k := rfl
  have h1 : ∀ u, w.negC.W u = -w.W u := by
    intro u
    have h2 : w.negC.trigU u = -w.trigU u := by
      rw [trigU, trigU, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [negC]
      ring
    rw [W, W, h2, hk]
    simp only [negC]
    ring
  have h3 : w.negC.shape (q - p) = -w.shape (q - p) := by
    rw [shape, shape, h1, h1, hk]
    ring
  have h4 : ∀ z, w.negC.E z = w.E z := fun z => by rw [E, E, hk]
  rw [phi, phi, h3, h4, neg_mul, Complex.neg_re]

theorem k_mir : w.mir.k = mirX w.k := by
  apply ext2
  · simp [k, mir]
  · simp [k, mir]; ring
theorem k_conjNeg : w.conjNeg.k = -w.k := by
  apply ext2
  · simp [k, conjNeg]
  · simp [k, conjNeg]; ring
theorem k_negNeg : w.negNeg.k = -w.k := by
  apply ext2
  · simp [k, negNeg]
  · simp [k, negNeg]; ring

theorem trigU_mir (u : ℝ²) : w.trigU (mirX u) = -w.mir.trigU u := by
  have h : ∀ n : ℕ, (⟨(mirX u) 0, (mirX u) 1⟩ : ℂ) ^ n = (starRingEnd ℂ) ((⟨u 0, u 1⟩ : ℂ) ^ n) := by
    intro n
    rw [map_pow]
    rfl
  rw [trigU, trigU, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h, Complex.conj_re, Complex.conj_im]
  simp only [mir]
  push_cast
  ring

theorem trigU_conjNeg (u : ℝ²) : w.conjNeg.trigU u = -(starRingEnd ℂ) (w.trigU u) := by
  rw [trigU, trigU, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [conjNeg, map_add, map_mul, Complex.conj_ofReal]
  ring

theorem trigU_negNeg (u : ℝ²) : w.negNeg.trigU u = -w.trigU u := by
  rw [trigU, trigU, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [negNeg]
  ring

theorem W_mir (u : ℝ²) : w.W (mirX u) = -w.mir.W u := by
  rw [W, W, polK_mirX, trigU_mir, k_mir, inner_mirX]
  simp only [mir]
  push_cast
  ring

theorem W_conjNeg (u : ℝ²) : w.conjNeg.W u = (starRingEnd ℂ) (w.W u) := by
  rw [W, W, k_conjNeg, polK_neg_wave, trigU_conjNeg, inner_neg_left, mul_neg, Real.sin_neg, map_add, map_mul, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal]
  simp only [conjNeg]
  push_cast
  ring

theorem W_negNeg (u : ℝ²) : w.negNeg.W u = w.W u := by
  rw [W, W, k_negNeg, polK_neg_wave, trigU_negNeg, inner_neg_left, mul_neg, Real.sin_neg]
  simp only [negNeg]
  push_cast
  ring

theorem E_mir (z : ℝ²) : w.E (mirX z) = w.mir.E z := by rw [E, E, k_mir, inner_mirX]

theorem E_conjNeg (z : ℝ²) : w.conjNeg.E z = (starRingEnd ℂ) (w.E z) := by
  rw [E, E, k_conjNeg, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, inner_neg_left]
  congr 1
  push_cast
  ring

theorem phi_mirX (p q : ℝ²) : w.phi (mirX p) (mirX q) = -w.mir.phi p q := by
  have h : w.shape (mirX q - mirX p) = -w.mir.shape (q - p) := by
    rw [← mirX_sub, shape, shape, stepL_mirX, stepR_mirX, W_mir, W_mir, inner_mirX, inner_mirX, k_mir]
    ring
  rw [phi, phi, h, ← mirX_add, ← mirX_smul, E_mir, neg_mul, Complex.neg_re]

theorem phi_conjNeg (p q : ℝ²) : w.conjNeg.phi p q = w.phi p q := by
  have h : w.conjNeg.shape (q - p) = (starRingEnd ℂ) (w.shape (q - p)) := by
    rw [shape, shape, W_conjNeg, W_conjNeg, k_conjNeg, inner_neg_left, inner_neg_left, mul_neg, mul_neg, Real.cos_neg, Real.cos_neg,
      map_add, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  rw [phi, phi, h, E_conjNeg, ← map_mul, Complex.conj_re]

theorem phi_neg_neg (p q : ℝ²) : w.phi (-p) (-q) = -w.negNeg.phi p q := by
  have h : w.shape (-q - -p) = -w.negNeg.shape (q - p) := by
    rw [show -q - -p = -(q - p) by abel, shape_neg, shape, shape, W_negNeg, W_negNeg, k_negNeg, inner_neg_left, inner_neg_left, mul_neg,
      mul_neg, Real.cos_neg, Real.cos_neg]
  have h2 : w.E ((1 / 2 : ℝ) • (-p + -q)) = w.negNeg.E ((1 / 2 : ℝ) • (p + q)) := by
    rw [E, E, k_negNeg, show (1 / 2 : ℝ) • (-p + -q) = -((1 / 2 : ℝ) • (p + q)) by module, inner_neg_right, inner_neg_left]
  rw [phi, phi, h, h2, neg_mul, Complex.neg_re]

end WaveCoef

/- ### The two tables -/

deriving instance DecidableEq for IntWave

namespace IntWave

/-- The mirror in the line of direction 0° on a line of a table. -/
def mirA (r : IntWave) : IntWave := ⟨r.p, r.p - r.q, r.c, r.α.map fun x => (-x.1, -x.2), r.β⟩
/-- The mirror in the line of direction 90°. -/
def mirR (r : IntWave) : IntWave := ⟨-r.p, r.q - r.p, r.c, r.α.map fun x => (-x.1, -x.2), r.β⟩
/-- `-k` with the negated conjugates: the same function. -/
def cn (r : IntWave) : IntWave := ⟨-r.p, -r.q, (-r.c.1, r.c.2), r.α.map fun x => (-x.1, x.2), r.β.map fun x => (-x.1, x.2)⟩

theorem coef20_neg (x : ℤ × ℤ) : coef20 (-x.1, -x.2) = -coef20 x := by
  apply Complex.ext <;> simp [coef20] <;> ring
theorem coef20_cn (x : ℤ × ℤ) : coef20 (-x.1, x.2) = -(starRingEnd ℂ) (coef20 x) := by
  apply Complex.ext <;> simp [coef20] <;> ring

theorem getD_map (l : List (ℤ × ℤ)) (f : ℤ × ℤ → ℤ × ℤ) (hf : f (0, 0) = (0, 0)) (j : ℕ) :
    (l.map f).getD j (0, 0) = f (l.getD j (0, 0)) := by
  have h := List.getD_map l (0, 0) f (n := j)
  rwa [hf] at h

theorem waveCoef_ext {v w : WaveCoef} (h1 : v.p = w.p) (h2 : v.q = w.q) (h3 : v.c = w.c) (h4 : v.deg = w.deg) (h5 : ∀ j, v.α j = w.α j)
    (h6 : ∀ j, v.β j = w.β j) : v = w := by
  cases v
  cases w
  simp only [WaveCoef.mk.injEq]
  exact ⟨h1, h2, h3, h4, funext h5, funext h6⟩

theorem toCoef_mirA (r : IntWave) : r.mirA.toCoef = r.toCoef.mir := by
  refine waveCoef_ext rfl rfl rfl (by simp [toCoef, mirA, WaveCoef.mir]) (fun j => ?_) fun j => rfl
  simp only [toCoef, mirA, WaveCoef.mir]
  rw [getD_map _ _ (by simp), coef20_neg]

theorem toCoef_cn (r : IntWave) : r.cn.toCoef = r.toCoef.conjNeg := by
  refine waveCoef_ext rfl rfl ?_ (by simp [toCoef, cn, WaveCoef.conjNeg]) (fun j => ?_) fun j => ?_
  · simp only [toCoef, cn, WaveCoef.conjNeg]
    rw [coef20_cn]
  · simp only [toCoef, cn, WaveCoef.conjNeg]
    rw [getD_map _ _ (by simp), coef20_cn]
  · simp only [toCoef, cn, WaveCoef.conjNeg]
    rw [getD_map _ _ (by simp), coef20_cn]

/-- One line under the mirror in the line of direction 0°. -/
theorem phi_mirA (r : IntWave) (p q : ℝ²) : r.toCoef.phi (mirX p) (mirX q) = -r.mirA.toCoef.phi p q := by
  rw [WaveCoef.phi_mirX, toCoef_mirA]

theorem phi_cn (r : IntWave) (p q : ℝ²) : r.cn.toCoef.phi p q = r.toCoef.phi p q := by
  rw [toCoef_cn, WaveCoef.phi_conjNeg]

/-- One line under the mirror in the line of direction 90°. -/
theorem phi_mirR (r : IntWave) (p q : ℝ²) : r.toCoef.phi (-mirX p) (-mirX q) = -r.mirR.toCoef.phi p q := by
  have h : r.toCoef.negNeg.mir = r.mirR.toCoef.negC := by
    refine waveCoef_ext rfl ?_ rfl (by simp [toCoef, mirR, WaveCoef.mir, WaveCoef.negNeg, WaveCoef.negC]) (fun j => ?_) fun j => rfl
    · simp only [toCoef, mirR, WaveCoef.mir, WaveCoef.negNeg, WaveCoef.negC]
      ring
    · simp only [toCoef, mirR, WaveCoef.mir, WaveCoef.negNeg, WaveCoef.negC]
      rw [getD_map _ _ (by simp), coef20_neg]
  rw [WaveCoef.phi_neg_neg, WaveCoef.phi_mirX, h, WaveCoef.phi_negC, neg_neg]

end IntWave

/-- A table whose lines a mirror permutes, up to `cn`: `Φ(σp, σq) = -Φ(p, q)`. -/
theorem table_mirror (T : List IntWave) (M : IntWave → IntWave) (σ : ℝ² → ℝ²)
    (hM : ∀ r p q, (IntWave.toCoef r).phi (σ p) (σ q) = -(M r).toCoef.phi p q)
    (hT : T.Perm (T.map fun r => if M r ∈ T then M r else (M r).cn)) (p q : ℝ²) :
    tablePhi (T.map IntWave.toCoef) (σ p) (σ q) = -tablePhi (T.map IntWave.toCoef) p q := by
  have h1 : ∀ x y, tablePhi (T.map IntWave.toCoef) x y = (T.map fun r => r.toCoef.phi x y).sum := by
    intro x y
    rw [tablePhi, List.map_map]
    rfl
  have h2 : (T.map fun r => r.toCoef.phi p q).sum = (T.map fun r => (M r).toCoef.phi p q).sum := by
    rw [(hT.map fun r => r.toCoef.phi p q).sum_eq, List.map_map]
    congr 1
    refine List.map_congr_left fun r _ => ?_
    simp only [Function.comp_apply]
    split_ifs
    · rfl
    · exact IntWave.phi_cn _ p q
  have h3 : ∀ l : List IntWave, (l.map fun r => -(M r).toCoef.phi p q).sum = -(l.map fun r => (M r).toCoef.phi p q).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  rw [h1, h1, h2, ← h3]
  simp only [hM]

/-- **The mirror of Table A**, in the line of `P_A`: an identity between the integers of the table. -/
theorem phiA_mirror (p q : ℝ²) : phiA (mirX p) (mirX q) = -phiA p q :=
  table_mirror tableA IntWave.mirA mirX IntWave.phi_mirA (by decide) p q

/-- **The mirror of Table R**, in the line of `P_R`. -/
theorem phiR_mirror (p q : ℝ²) : phiR (-mirX p) (-mirX q) = -phiR p q :=
  table_mirror tableR IntWave.mirR (fun v => -mirX v) IntWave.phi_mirR (by decide) p q

/- ### Sorted triangles suffice -/

theorem sin_lt_sin_of_add_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) (h : a + b < π) : Real.sin a < Real.sin b := by
  have h1 : Real.sin b - Real.sin a = 2 * Real.sin ((b - a) / 2) * Real.cos ((b + a) / 2) := Real.sin_sub_sin b a
  have h2 : 0 < Real.sin ((b - a) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h3 : 0 < Real.cos ((b + a) / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have : 0 < 2 * Real.sin ((b - a) / 2) * Real.cos ((b + a) / 2) := by positivity
  linarith

/-- For an odd `Φ` with a mirror `σ` (an isometry that turns the sense round) (C) is needed for triangles with
`|qr| ≤ |rp| ≤ |pq|` only. -/
theorem condC_of_sorted_sides {Φ : ℝ² → ℝ² → ℝ} (hodd : ∀ p q, Φ q p = -Φ p q) (σ : ℝ² → ℝ²) (hd : ∀ p q, dist (σ p) (σ q) = dist p q)
    (hc : ∀ p q r, cross (σ q - σ p) (σ r - σ p) = -cross (q - p) (r - p)) (hσ : ∀ p q, Φ (σ p) (σ q) = -Φ p q)
    (h : ∀ p q r, Admissible p q r → Ccw p q r → dist q r ≤ dist r p → dist r p ≤ dist p q → Φ p q + Φ q r + Φ r p ≤ ex p q r) :
    CondC Φ := by
  -- `p q` longest
  have h1 : ∀ p q r, Admissible p q r → Ccw p q r → dist q r ≤ dist p q → dist r p ≤ dist p q → Φ p q + Φ q r + Φ r p ≤ ex p q r := by
    intro p q r ha hw l1 l2
    rcases le_total (dist q r) (dist r p) with l | l
    · exact h p q r ha hw l l2
    · have hw' : Ccw (σ q) (σ p) (σ r) := by
        rw [Ccw, hc, cross_rotate q p r |>.symm, cross_swap, neg_neg]
        rw [Ccw] at hw
        rw [cross_swap, ← cross_rotate] at hw
        simp only [cross, PiLp.sub_apply] at hw ⊢
        linarith
      have h2 := h (σ q) (σ p) (σ r) (ha.flip.rotate.rotate.map σ hd) hw' (by rw [hd, hd, dist_comm p r, dist_comm r q]; exact l)
        (by rw [hd, hd, dist_comm r q, dist_comm q p]; exact l1)
      rw [hσ, hσ, hσ, ex_isometry σ hd] at h2
      have e1 : ex q p r = ex p q r := by rw [← ex_rotate, ex_flip]
      rw [e1, hodd p q, hodd r p, hodd q r] at h2
      linarith
  intro p q r ha hw
  rcases le_total (dist q r) (dist p q) with l1 | l1
  · rcases le_total (dist r p) (dist p q) with l2 | l2
    · exact h1 p q r ha hw l1 l2
    · have h2 := h1 r p q ha.rotate.rotate hw.rotate.rotate l2 (l1.trans l2)
      rw [ex_rotate, ex_rotate] at h2
      linarith
  · rcases le_total (dist r p) (dist q r) with l2 | l2
    · have h2 := h1 q r p ha.rotate hw.rotate l2 l1
      rw [ex_rotate] at h2
      linarith
    · have h2 := h1 r p q ha.rotate.rotate hw.rotate.rotate (l1.trans l2) l2
      rw [ex_rotate, ex_rotate] at h2
      linarith

/-- **What a certificate has to show:** for an odd `Φ` with the period of the lattice and a mirror, the inequality for the angles
`α ≤ A₁ ≤ A₂ ≤ A₃`, `α ≥ 30°`, the centre `x·e 0 + y·e 60°` in one cell and the turn in one full turn. -/
theorem condC_of_sorted {Φ : ℝ² → ℝ² → ℝ} (hodd : ∀ p q, Φ q p = -Φ p q) (hper : ∀ v ∈ latVec 0, ∀ p q, Φ (v + p) (v + q) = Φ p q)
    (σ : ℝ² → ℝ²) (hd : ∀ p q, dist (σ p) (σ q) = dist p q)
    (hc : ∀ p q r, cross (σ q - σ p) (σ r - σ p) = -cross (q - p) (r - p)) (hσ : ∀ p q, Φ (σ p) (σ q) = -Φ p q)
    (h : ∀ x y ω α A₁ A₂ A₃ : ℝ, 0 ≤ x → x < 1 → 0 ≤ y → y < 1 → 0 < ω → ω ≤ 2 * π → AngleShape α A₁ A₂ A₃ → A₁ ≤ A₂ → A₂ ≤ A₃ →
      circSum Φ (x • e 0 + y • e (π / 3)) ω α A₁ A₃ ≤ 2 * circR α ^ 2 * (Real.sin A₁ * Real.sin A₂ * Real.sin A₃) - √3 / 4) : CondC Φ := by
  refine condC_of_sorted_sides hodd σ hd hc hσ fun p q r ha hw l1 l2 => ?_
  obtain ⟨O, ω, α, A₁, A₂, A₃, w1, w2, hs, rfl, rfl, rfl⟩ := exists_angleShape ha hw 0
  rw [zero_add] at w2
  obtain ⟨-, k0, hR, -, -, s1, s2, s3⟩ := hs.basic
  have hpos : 0 < α := lt_of_lt_of_le (by positivity) hs.1
  have hs' := hs
  obtain ⟨-, a1, a2, a3, hsum⟩ := hs'
  have d1 := dist_circle O hR.le ω (a := A₃) (by linarith)
  have d2 := dist_circle O hR.le (ω + 2 * A₃) (a := A₁) (by linarith)
  have d3 := dist_circle O hR.le (ω + 2 * A₃ + 2 * A₁) (a := A₂) (by linarith)
  rw [show ω + 2 * A₃ + 2 * A₁ + 2 * A₂ = ω + 2 * π by linarith, e_add_two_pi] at d3
  rw [d2, d3] at l1
  rw [d1, d3] at l2
  have h2R : 0 < 2 * circR α := by linarith
  have s12 : A₁ ≤ A₂ := by
    by_contra hlt
    exact absurd (le_of_mul_le_mul_left l1 h2R) (not_le.2 (sin_lt_sin_of_add_lt (by linarith) (not_le.1 hlt) (by linarith)))
  have s23 : A₂ ≤ A₃ := by
    by_contra hlt
    exact absurd (le_of_mul_le_mul_left l2 h2R) (not_le.2 (sin_lt_sin_of_add_lt (by linarith) (not_le.1 hlt) (by linarith)))
  rw [(hs.triangle O ω).2.2]
  obtain ⟨v, hv, x, y, x0, x1, y0, y1, rfl⟩ := exists_latVec_cell O
  simp only [add_assoc v, hper v hv]
  exact h x y ω α A₁ A₂ A₃ x0 x1 y0 y1 w1 w2 hs s12 s23

theorem tablePhi_odd (ws : List WaveCoef) (p q : ℝ²) : tablePhi ws q p = -tablePhi ws p q := by
  obtain ⟨C, hC⟩ := exists_preWave_table ws
  exact hC.odd p q

/-- The inequality a certificate has to supply for a function `Φ`: sorted angles, one cell, one full turn. -/
def SortedCert (Φ : ℝ² → ℝ² → ℝ) : Prop :=
  ∀ x y ω α A₁ A₂ A₃ : ℝ, 0 ≤ x → x < 1 → 0 ≤ y → y < 1 → 0 < ω → ω ≤ 2 * π → AngleShape α A₁ A₂ A₃ → A₁ ≤ A₂ → A₂ ≤ A₃ →
    circSum Φ (x • e 0 + y • e (π / 3)) ω α A₁ A₃ ≤ 2 * circR α ^ 2 * (Real.sin A₁ * Real.sin A₂ * Real.sin A₃) - √3 / 4

theorem condC_A_of_sorted (h : SortedCert phiA) : CondC phiA :=
  condC_of_sorted (tablePhi_odd _) (fun _ hv => tablePhi_add_lat _ hv) mirX dist_mirX
    (fun p q r => by rw [← mirX_sub, ← mirX_sub, cross_mirX]) phiA_mirror h

theorem condC_R_of_sorted (h : SortedCert phiR) : CondC phiR :=
  condC_of_sorted (tablePhi_odd _) (fun _ hv => tablePhi_add_lat _ hv) (fun v => -mirX v)
    (fun p q => by rw [dist_neg_neg, dist_mirX])
    (fun p q r => by
      rw [← cross_mirX, mirX_sub, mirX_sub]
      simp only [cross, PiLp.sub_apply, PiLp.neg_apply]
      ring) phiR_mirror h

end

end E99Hoop
