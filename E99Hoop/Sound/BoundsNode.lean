module

public import E99Hoop.Sound.BoundsFix
public import E99Hoop.Sound.BoundsForm

@[expose] public section

/-!
# The numbers of a node are right (push HSOUND, helper BOUNDS)

`NodeAp N t`: every field of `N` approximates its real number at the direction `t`; `mkNode_ap`: `mkNode T` does so at `t = T/2^20`.
-/

set_option autoImplicit false

open scoped EuclideanGeometry
open Real E99Hoop.PairCert

namespace E99Hoop.Sound.Bounds

noncomputable section

/-- `u` approximates `exp(ia)`. -/
def CS (a : ℝ) (u : CI) (r : ℕ) : Prop := Ap (Real.cos a) u.re r 1 ∧ Ap (Real.sin a) u.im r 1

theorem abs_cos_one (a : ℝ) : |Real.cos a| ≤ ((1 : ℕ) : ℝ) := by simpa using Real.abs_cos_le_one a
theorem abs_sin_one (a : ℝ) : |Real.sin a| ≤ ((1 : ℕ) : ℝ) := by simpa using Real.abs_sin_le_one a

theorem CS.weaken {a : ℝ} {u : CI} {r : ℕ} (h : CS a u r) (r' : ℕ) (hr : r ≤ r') : CS a u r' :=
  ⟨h.1.weaken' r' 1 hr le_rfl, h.2.weaken' r' 1 hr le_rfl⟩

theorem CS.congr {a b : ℝ} {u : CI} {r : ℕ} (h : CS a u r) (hab : a = b) : CS b u r := hab ▸ h

theorem CS.mul {a b : ℝ} {u v : CI} {r s : ℕ} (h : CS a u r) (k : CS b v s) (hr : r ≤ 2 ^ 40) (hs : s ≤ 2 ^ 40) :
    CS (a + b) (CI.mul u v) (2 * (r + s) + 6) := by
  have h0 : r * s / 2 ^ 80 ≤ 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
    calc r * s ≤ 2 ^ 40 * 2 ^ 40 := Nat.mul_le_mul hr hs
      _ ≤ _ := by norm_num
  constructor
  · refine Ap.weaken (r := (1 * s + 1 * r + r * s / 2 ^ 80 + 2) + (1 * s + 1 * r + r * s / 2 ^ 80 + 2)) (A := 1 * 1 + 1 * 1) ?_ _ (by omega)
      (abs_cos_one _)
    rw [Real.cos_add]
    exact (h.1.mul k.1).sub (h.2.mul k.2)
  · refine Ap.weaken (r := (1 * s + 1 * r + r * s / 2 ^ 80 + 2) + (1 * s + 1 * r + r * s / 2 ^ 80 + 2)) (A := 1 * 1 + 1 * 1) ?_ _ (by omega)
      (abs_sin_one _)
    rw [Real.sin_add, add_comm]
    exact (h.1.mul k.2).add (h.2.mul k.1)

theorem CS.one : CS 0 CI.one 0 := by
  constructor
  · rw [Real.cos_zero]
    exact Ap.exact _ _ _ (by norm_num [CI.one]) (by simp)
  · rw [Real.sin_zero]
    exact Ap.exact _ _ _ (by norm_num [CI.one]) (by simp)

theorem CS.conj {a : ℝ} {u : CI} {r : ℕ} (h : CS a u r) : CS (-a) u.conj r := by
  constructor
  · rw [Real.cos_neg]; exact h.1
  · rw [Real.sin_neg]; exact h.2.neg

theorem powL_ap {a : ℝ} {u : CI} (h : CS a u 13580) (n : ℕ) (hn : n ≤ 4) : CS ((n : ℝ) * a) ((powL u).getD n CI.one) 217310 := by
  have h2 := (h.mul h (by norm_num) (by norm_num)).weaken 54326 (by norm_num)
  have h3 := (h.mul h2 (by norm_num) (by norm_num)).weaken 135818 (by norm_num)
  have h4 := (h2.mul h2 (by norm_num) (by norm_num)).weaken 217310 (by norm_num)
  interval_cases n
  · exact (CS.one.weaken 217310 (by norm_num)).congr (by simp)
  · exact (h.weaken 217310 (by norm_num)).congr (by simp)
  · exact (h2.weaken 217310 (by norm_num)).congr (by push_cast; ring)
  · exact (h3.weaken 217310 (by norm_num)).congr (by push_cast; ring)
  · exact h4.congr (by push_cast; ring)

theorem pick_ap {a : ℝ} {u : CI} (h : CS a u 13580) (p : ℤ) (hp : p.natAbs ≤ 4) : CS ((p : ℝ) * a) (pick (powL u) p) 217310 := by
  rcases p with n | n
  · exact (powL_ap h n (by simpa using hp)).congr (by simp)
  · exact (powL_ap h (n + 1) (by simpa using hp)).conj.congr (by push_cast; ring)

/- ### The two constants -/

theorem PI_ap : Ap π PI 6050 4 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  constructor
  · rw [abs_le, PI]
    push_cast
    constructor <;> norm_num at h1 h2 ⊢ <;> linarith
  · rw [abs_of_pos Real.pi_pos]
    push_cast
    linarith [Real.pi_le_four]

theorem IS_ap : Ap (1 / √3) IS 1 1 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e : (1 / √3 * 2 ^ 80) ^ 2 * 3 = 2 ^ 160 := by
    rw [mul_pow, div_pow, hs]
    norm_num
  have hp : 0 < 1 / √3 * 2 ^ 80 := by positivity
  constructor
  · generalize 1 / √3 * 2 ^ 80 = x at *
    rw [abs_le, IS]
    push_cast
    constructor
    · by_contra hc
      push Not at hc
      have h5 : x ≤ 697973647384795113131131 := by linarith
      have h6 : x ^ 2 ≤ 697973647384795113131131 ^ 2 := pow_le_pow_left₀ hp.le h5 2
      norm_num at h6 e
      linarith
    · by_contra hc
      push Not at hc
      have h5 : 697973647384795113131133 ≤ x := by linarith
      have h6 : (697973647384795113131133 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) h5 2
      norm_num at h6 e
      linarith
  · rw [abs_of_pos (by positivity), div_le_iff₀ h3]
    push_cast
    nlinarith

theorem pi_div_sqrt : π * (1 / √3) ≤ 1819 / 1000 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have h1 : 17320 / 10000 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 := Real.pi_lt_d4
  rw [mul_one_div, div_le_iff₀ h3]
  nlinarith

/- ### The node -/

/-- The angles behind `U` and `V`. -/
def aU (t : ℝ) : ℝ := π * Real.cos t - π * (1 / √3) * Real.sin t
def aV (t : ℝ) : ℝ := 2 * (π * (1 / √3) * Real.sin t)

theorem abs_aU (t : ℝ) : |aU t| ≤ 39 / 10 := by
  have hs : (1 / √3) ^ 2 = 1 / 3 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h1 := Real.sin_sq_add_cos_sq t
  have h2 : (Real.cos t - 1 / √3 * Real.sin t) ^ 2 ≤ 4 / 3 := by
    have h3 : (1 / √3 * Real.sin t) ^ 2 * 3 = Real.sin t ^ 2 := by rw [mul_pow, hs]; ring
    nlinarith [sq_nonneg (Real.cos t + 3 * (1 / √3 * Real.sin t))]
  have h4 : |Real.cos t - 1 / √3 * Real.sin t| ≤ 12 / 10 := abs_le_of_sq_le_sq (by linarith) (by norm_num)
  rw [aU, show π * Real.cos t - π * (1 / √3) * Real.sin t = π * (Real.cos t - 1 / √3 * Real.sin t) by ring, abs_mul, abs_of_pos Real.pi_pos]
  have h5 := Real.pi_lt_d2
  have h6 := Real.pi_pos
  calc π * |Real.cos t - 1 / √3 * Real.sin t| ≤ 3.15 * (12 / 10) := mul_le_mul h5.le h4 (abs_nonneg _) (by norm_num)
    _ ≤ 39 / 10 := by norm_num

theorem abs_aV (t : ℝ) : |aV t| ≤ 39 / 10 := by
  have h0 : 0 ≤ π * (1 / √3) := by positivity
  rw [aV, abs_mul, abs_mul, abs_of_nonneg h0, abs_two]
  have h1 := Real.abs_sin_le_one t
  have h2 := pi_div_sqrt
  have h3 := abs_nonneg (Real.sin t)
  nlinarith

/-- Every number of the node is right. -/
structure NodeAp (N : Node) (t : ℝ) : Prop where
  A : Ap (π * Real.cos t) N.A 6892 4
  B : Ap (π * (1 / √3) * Real.sin t) N.B 6478 2
  A' : Ap (π * Real.sin t) N.A' 6892 4
  B' : Ap (π * (1 / √3) * Real.cos t) N.B' 6478 2
  U : ∀ p : ℤ, p.natAbs ≤ 4 → CS ((p : ℝ) * aU t) (pick N.U p) 217310
  V : ∀ p : ℤ, p.natAbs ≤ 4 → CS ((p : ℝ) * aV t) (pick N.V p) 217310
  z3 : CS (3 * t) N.z3 2118
  z6 : CS (6 * t) N.z6 8478
  z12 : CS (12 * t) N.z12 33918
  z18 : CS (18 * t) N.z18 84798

theorem mkNode_ap (T : ℤ) (hT : |(T : ℝ) / 2 ^ 20| ≤ 39 / 10) : NodeAp (mkNode T) ((T : ℝ) / 2 ^ 20) := by
  set t : ℝ := (T : ℝ) / 2 ^ 20 with ht
  have h0 : Ap t (T * 1152921504606846976) 0 4 := Ap.exact _ _ _ (by rw [ht]; push_cast; ring) (hT.trans (by norm_num))
  have z1 : CS t (expI (T * 1152921504606846976)) 210 := expI_ap h0 hT (by norm_num)
  have z2 := (z1.mul z1 (by norm_num) (by norm_num)).weaken 846 (by norm_num)
  have z3 := ((z1.mul z2 (by norm_num) (by norm_num)).weaken 2118 (by norm_num)).congr (show _ = 3 * t by ring)
  have z6 := ((z3.mul z3 (by norm_num) (by norm_num)).weaken 8478 (by norm_num)).congr (show _ = 6 * t by ring)
  have z12 := ((z6.mul z6 (by norm_num) (by norm_num)).weaken 33918 (by norm_num)).congr (show _ = 12 * t by ring)
  have z18 := ((z6.mul z12 (by norm_num) (by norm_num)).weaken 84798 (by norm_num)).congr (show _ = 18 * t by ring)
  have PS : Ap (π * (1 / √3)) (mu PI IS) 6056 2 := (PI_ap.mul IS_ap).weaken 6056 (by norm_num) (by
    rw [abs_of_nonneg (by positivity)]
    push_cast
    linarith [pi_div_sqrt])
  have A := (PI_ap.mul z1.1).weaken' 6892 4 (by norm_num) (by norm_num)
  have B := (PS.mul z1.2).weaken' 6478 2 (by norm_num) (by norm_num)
  have A' := (PI_ap.mul z1.2).weaken' 6892 4 (by norm_num) (by norm_num)
  have B' := (PS.mul z1.1).weaken' 6478 2 (by norm_num) (by norm_num)
  have U : CS (aU t) (expI (mu PI (expI (T * 1152921504606846976)).re - mu (mu PI IS) (expI (T * 1152921504606846976)).im)) 13580 :=
    expI_ap (A.sub B) (abs_aU t) (by norm_num)
  have V : CS (aV t) (expI (2 * mu (mu PI IS) (expI (T * 1152921504606846976)).im)) 13580 := by
    have h := (B.imul 2 2 (by norm_num)).congr (show _ = aV t by rw [aV]; push_cast; ring)
    exact CS.weaken (expI_ap h (abs_aV t) (by norm_num)) 13580 (by norm_num)
  exact ⟨A, B, A', B', fun p hp => pick_ap U p hp, fun p hp => pick_ap V p hp, z3, z6, z12, z18⟩

end

end E99Hoop.Sound.Bounds
