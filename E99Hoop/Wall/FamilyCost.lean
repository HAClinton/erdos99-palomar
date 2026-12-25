module

public import E99Hoop.Wall.FamilyBound
public import E99Hoop.Wall.CertForms

@[expose] public section

/-!
# Families near a lattice direction, in the form `FamCost` (Lean push HWALL, helper F)

`famCost_of`: from the check of a family and a few inequalities between rational numbers to `Cert.FamCost a b F C X`. The family is written along the vector
`(a + b, -b)`, the mirror image of `(a, b)`, because a tilt `τ` near `+ vecAngle a b` turns that vector into the wall.
-/

open Real

namespace E99Hoop

namespace Fam

noncomputable section

/-- The mirror image of `(a, b)` has the direction `(cos φ, -sin φ)`, `φ = vecAngle a b`. -/
theorem dir_vecAngle {a b : ℕ} (hc : IsCoprime (a : ℤ) (b : ℤ)) (ha : 0 < a) : Dir (a + b) (-b) (Cert.vecAngle a b) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) ≤ b := by positivity
  have hV : (0 : ℝ) < 2 * a + b := by linarith
  set t : ℝ := √3 * ((b : ℝ) / (2 * a + b)) with ht
  have h1 : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hN : √((nrm ((a : ℤ) + b) (-b) : ℤ) : ℝ) = (2 * a + b) / 2 * √(1 + t ^ 2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by simp only [nrm]; push_cast; nlinarith) (by positivity)]
    have h2 : √(1 + t ^ 2) * √(1 + t ^ 2) = 1 + t ^ 2 := Real.mul_self_sqrt (by positivity)
    have h3 : t ^ 2 = 3 * b ^ 2 / (2 * a + b) ^ 2 := by
      rw [ht, mul_pow, sq3, div_pow]
      ring
    symm
    calc (2 * a + b) / 2 * √(1 + t ^ 2) * ((2 * a + b) / 2 * √(1 + t ^ 2)) = ((2 * a + b) / 2) ^ 2 * (√(1 + t ^ 2) * √(1 + t ^ 2)) := by ring
      _ = _ := by
        rw [h2, h3]
        simp only [nrm]
        push_cast
        field_simp
        ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨u, v, h⟩ := hc
    exact ⟨u, u - v, by linear_combination h⟩
  · have : (0 : ℤ) < a := by exact_mod_cast ha
    have hb : (0 : ℤ) ≤ b := by positivity
    simp only [nrm]
    nlinarith [mul_nonneg this.le hb]
  · rw [hN, Cert.vecAngle, ← ht, Real.cos_arctan]
    have h4 : √(1 + t ^ 2) * (1 / √(1 + t ^ 2)) = 1 := mul_one_div_cancel h1.ne'
    push_cast
    linear_combination ((2 * a + b) / 2 : ℝ) * h4
  · rw [hN, Cert.vecAngle, ← ht, Real.sin_arctan]
    have h4 : √(1 + t ^ 2) * (t / √(1 + t ^ 2)) = t := mul_div_cancel₀ _ h1.ne'
    have h5 : (2 * a + b) * t = √3 * b := by
      rw [ht]
      field_simp
    push_cast
    linear_combination ((2 * a + b) / 2 : ℝ) * h4 + h5 / 2

/-- What the numbers need of a window: `k`, `G`, `e`, `mu - lam`, `hi - lo`. -/
def key (w : FWin) : ℕ × ℤ × ℤ × ℤ × ℤ :=
  (w.k, (w.A.length : ℤ) - w.ZA.length, (w.E.length : ℤ) + w.F.length - w.ZE.length - w.ZF.length, w.mu - w.lam, w.hi - w.lo)

/-- `off` from the key -/
def kOff (K : ℤ) (t : ℕ × ℤ × ℤ × ℤ × ℤ) : ℝ := (t.2.1 : ℝ) / t.1 * ((t.2.2.2.1 : ℝ) / K)
/-- the factor of `ℓ` in `loss`, from the key; `N = ℓ²` -/
def kA (K N : ℤ) (t : ℕ × ℤ × ℤ × ℤ × ℤ) : ℝ := (t.2.1 : ℝ) / t.1 * ((t.2.2.2.2 : ℝ) / (4 * K) / N + 1) + ((t.2.1 : ℝ) - t.2.2.1)
/-- the rest of `loss` -/
def kB (t : ℕ × ℤ × ℤ × ℤ × ℤ) : ℝ := (t.2.1 : ℝ) / t.1

theorem off_eq (K : ℤ) (w : FWin) : w.off K = kOff K (key w) := by
  simp only [FWin.off, FWin.G, kOff, key]
  push_cast
  ring

theorem loss_eq {K N : ℤ} {l : ℝ} (hl : 0 < l) (hN : l ^ 2 = N) (w : FWin) : w.loss K l = kA K N (key w) * l + kB (key w) := by
  have h : ((w.hi : ℝ) - w.lo) / (4 * K) / l = ((w.hi : ℝ) - w.lo) / (4 * K) / N * l := by
    rw [← hN]
    field_simp
  simp only [FWin.loss, FWin.G, FWin.e0, kA, kB, key]
  rw [h]
  push_cast
  ring

theorem sum_loss {K N : ℤ} {l : ℝ} (hl : 0 < l) (hN : l ^ 2 = N) (W : List FWin) :
    (W.map (FWin.loss K l)).sum = ((W.map key).map (kA K N)).sum * l + ((W.map key).map kB).sum := by
  induction W with
  | nil => simp
  | cons w W ih =>
    simp only [List.map_cons, List.sum_cons, ih, loss_eq hl hN]
    ring

theorem sum_off (K : ℤ) (W : List FWin) : (W.map (FWin.off K)).sum = ((W.map key).map (kOff K)).sum := by
  induction W with
  | nil => simp
  | cons w W ih => simp only [List.map_cons, List.sum_cons, ih, off_eq]

/-- **From the check and a few rational inequalities to `FamCost`.** `n ≥ |v|` is rational, `T` the list of the keys. -/
theorem famCost_of (hB : ListBound) {a b : ℕ} (hc : IsCoprime (a : ℤ) (b : ℤ)) (ha : 0 < a) {a' b' K L Xn Xd N : ℤ} (ha' : a' = a + b) (hb' : b' = -b)
    {W : List FWin} (hW : checkFam a' b' K L Xn Xd W = true) {T : List (ℕ × ℤ × ℤ × ℤ × ℤ)} (hT : W.map key = T) {n F C X : ℝ}
    (hN : nrm a' b' = N) (hn0 : 0 < n) (hn : (N : ℝ) ≤ n ^ 2) (hX : X ≤ (Xn : ℝ) / Xd)
    (hS0 : 0 ≤ (T.map (kOff K)).sum) (hS : (T.map (kOff K)).sum ≤ n / 2) (hF : 1.7320508076 * (1 / 4 - (T.map (kOff K)).sum / (2 * n)) ≤ F)
    (hA : 0 ≤ (T.map (kA K N)).sum) (hC : (T.map (kA K N)).sum * n + (T.map kB).sum ≤ C) (hC0 : 0 ≤ C) : Cert.FamCost a b F C X := by
  intro τ hG h0 h1
  have hD : Dir a' b' (Cert.vecAngle a b) := by
    rw [ha', hb']
    exact dir_vecAngle hc ha
  have hl := hD.len_pos
  have hsq : √(nrm a' b' : ℝ) ^ 2 = (N : ℝ) := by rw [Real.sq_sqrt (by exact_mod_cast hD.pos.le), hN]
  have hln : √(nrm a' b' : ℝ) ≤ n := by
    apply Real.sqrt_le_iff.2 ⟨hn0.le, ?_⟩
    rw [hN]
    exact hn
  have h3 : √3 ≤ 1.7320508076 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  refine family_bound hB hD hW ?_ ?_ hC0 hG (sub_ne_zero.1 (abs_pos.1 h0)) (h1.trans hX)
  · rw [sum_off, hT]
    generalize (T.map (kOff K)).sum = S at hS0 hS hF
    have e1 : √3 / 4 - √3 / 2 / √(nrm a' b' : ℝ) * S = √3 * (1 / 4 - S / (2 * √(nrm a' b' : ℝ))) := by
      field_simp
    have e2 : S / (2 * n) ≤ S / (2 * √(nrm a' b' : ℝ)) := by gcongr
    have e3 : 0 ≤ 1 / 4 - S / (2 * n) := by
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      linarith
    rw [e1]
    calc √3 * (1 / 4 - S / (2 * √(nrm a' b' : ℝ))) ≤ √3 * (1 / 4 - S / (2 * n)) := by gcongr
      _ ≤ 1.7320508076 * (1 / 4 - S / (2 * n)) := by gcongr
      _ ≤ F := hF
  · rw [sum_loss hl hsq, hT]
    have := mul_le_mul_of_nonneg_left hln hA
    linarith

end

end Fam

end E99Hoop
