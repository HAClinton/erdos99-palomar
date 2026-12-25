module

public import E99Hoop.Slim.S08.New.Ints
public import E99Hoop.Slim.S08.New.SubList
public import E99Hoop.Wall.CertForms

@[expose] public section

/-!
# Soundness of the checker for lists of windows

`cellOK_sound`: a cell that passes gives walls at every good tilt with slope in the cell. The slope is the mean `E t r0 r1` of the two ends of the cell; the
windows, with the same means of their ends, are a list that is valid for the sites of the sublattice `m ∣ i + γ j` (`m = M / 2`, `γ = (G + 1) / 2`), and
Lemma 4.7 on a sublattice (`subBound`) gives the wall. All heights are in units of `un τ`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Slim.S07

open E99Hoop.Slim.S08

noncomputable section

/-- The point of the frame of `L₀` that the pair `(X, Y)` of the checker stands for. -/
def pt (p : ℕ × ℕ) : ℝ² := !₂[((p.1 : ℝ) - 64 * K) / (2 * K), √3 / 2 * (((p.2 : ℝ) - 64 * K) / K)]

/-- The unit of heights over `R`. -/
def un (τ : ℝ) : ℝ := √3 / 2 * cos τ / (K * R)

theorem site0_co (x : ℤ × ℤ) : site0 x 0 = x.1 + x.2 / 2 ∧ site0 x 1 = √3 / 2 * x.2 := by
  constructor <;> simp [site0, cos_pi_div_three, sin_pi_div_three] <;> ring

theorem dist_lt {p q : ℕ × ℕ} {x : ℤ × ℤ} : dist (pt p - pt q) (site0 x) < 1 ↔ Nr p q (2 * x.1 + x.2) x.2 := by
  have e : dist (pt p - pt q) (site0 x) ^ 2 * 4398046511104 = ((p.1 : ℝ) - q.1 - (2 * x.1 + x.2) * K) ^ 2 + 3 * ((p.2 : ℝ) - q.2 - x.2 * K) ^ 2 := by
    rw [dist_sq_eq, (site0_co x).1, (site0_co x).2]
    simp only [pt, PiLp.sub_apply, K, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast
    linear_combination ((p.2 : ℝ) - q.2 - x.2 * 1048576) ^ 2 * sq_sqrt (zero_le_three (α := ℝ))
  rw [← sq_lt_one_iff₀ dist_nonneg, Nr, ← Int.cast_lt (R := ℝ)]
  push_cast
  rw [← e]
  constructor <;> intro h <;> linarith

theorem ht_co {τ ρ : ℝ} (h : sin τ * R = √3 * ρ * cos τ) : (∀ p : ℕ × ℕ, ht τ (pt p) = un τ * (ρ * (p.1 - 64 * K) + R * (p.2 - 64 * K))) ∧
    ∀ x : ℤ × ℤ, ht τ (site0 x) = un τ * (K * (ρ * (2 * x.1 + x.2) + R * x.2)) := by
  simp only [ht, site0_co, pt, un, K, R, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at *
  push_cast at *
  exact ⟨fun p => by linear_combination ((p.1 : ℝ) - 67108864) / 412316860416 * h, fun x => by linear_combination ((x.1 : ℝ) + x.2 / 2) / 196608 * h⟩

/-- A window that passes as a template. -/
theorem win_sound {τ t : ℝ} {r0 r1 : ℕ} {w : Win} (ht0 : 0 ≤ t ∧ t ≤ 1) (hr : sin τ * R = √3 * E t r0 r1 * cos τ) (hu : 0 ≤ un τ) (h0 : r0 ≤ R) (h1 : r1 ≤ R)
    (hw : winOK r0 r1 w (pk w.P) = true) : ∃ T : Tmpl, T.lo = un τ * (R * E t w.lo0 w.lo1) ∧ T.hi = un τ * (R * E t w.hi0 w.hi1) ∧
      (∀ a ∈ T.A, ∃ p ∈ w.P, pt p = a) ∧ Sep (T.A : Set ℝ²) ∧ 0 ≤ T.lo ∧ T.lo ≤ T.hi ∧ (∀ a ∈ T.A, ht τ a ≤ T.lo) ∧
      (∀ a ∈ T.A, ∀ c : ℤ × ℤ, c ∉ T.Z → dist a (site0 c) < 1 → T.hi ≤ ht τ (site0 c)) ∧
      w.g * (un τ * (R * E t (w.hi0 - w.lo0) (w.hi1 - w.lo1))) ≤ T.gain * (T.hi - T.lo) := by
  classical
  obtain ⟨⟨l0, l1, -⟩, hs, hg, hP⟩ := winOK_sound hw h0 h1
  obtain ⟨Z, hZ, hZ'⟩ := near_sound ht0 h0 h1 hw
  have hd : (w.P.map pt).Pairwise fun a b => 1 ≤ dist a b := List.pairwise_map.2 ((sep_sound hs).2.imp fun {p q} h => not_lt.1 fun k =>
    absurd ((dist_lt (x := 0)).1 (by simpa [site0, dist_eq_norm] using k)) (by simpa [Nr] using h))
  have z (a b : ℕ) : 0 ≤ un τ * (R * E t a b) := by
    have := ht0.1
    have := sub_nonneg.2 ht0.2
    unfold E
    positivity
  have hA {a : ℝ²} (h : a ∈ (w.P.map pt).toFinset) : ∃ p ∈ w.P, pt p = a := by simpa using h
  refine ⟨⟨Z, (w.P.map pt).toFinset, _, _⟩, rfl, rfl, fun a h => hA h, ?_, z _ _, mm hu (mm (Nat.cast_nonneg _) (E_mono ht0 l0 l1)), fun a h => ?_, fun a h c hc k => ?_, ?_⟩
  · have : Std.Symm fun a b : ℝ² => 1 ≤ dist a b := ⟨fun a b h => by rwa [dist_comm]⟩
    exact fun a ha b hb => hd.forall (by simpa using ha) (by simpa using hb)
  · obtain ⟨p, hp, rfl⟩ := hA h
    obtain ⟨-, -, -, -, e⟩ := hP p hp
    rw [(ht_co hr).1]
    have := E_mono ht0 e.1 e.2
    refine mm hu ?_
    unfold E at *
    push_cast at this
    linarith
  · obtain ⟨p, hp, rfl⟩ := hA h
    have o : pt (64 * K, 64 * K) = 0 := ext2 (by simp [pt]) (by simp [pt])
    rw [(ht_co hr).2]
    exact mm hu (hZ' c hc p hp (dist_lt.1 (by rwa [o, sub_zero])))
  · have e : un τ * (R * E t w.hi0 w.hi1) - un τ * (R * E t w.lo0 w.lo1) = un τ * (R * E t (w.hi0 - w.lo0) (w.hi1 - w.lo1)) := by
      unfold E
      rw [Nat.cast_sub l0, Nat.cast_sub l1]
      ring
    have : (w.g : ℝ) + Z.card ≤ w.P.length := by exact_mod_cast (Nat.add_le_add_left hZ _).trans hg
    refine (mul_le_mul_of_nonneg_right ?_ (z _ _)).trans_eq (congrArg _ e.symm)
    rw [Tmpl.gain, List.toFinset_card_of_nodup (hd.imp fun {a b} h e => by norm_num [e] at h), List.length_map]
    linarith

theorem rec_sum (f : Win → ℕ) (W : List Win) : @List.rec Win (fun _ => ℕ) 0 (fun w _ ih => Nat.add (f w) ih) W = ∑ i : Fin W.length, f W[(i : ℕ)] := by
  rw [Fin.sum_univ_fun_getElem]
  induction W with
  | nil => rfl
  | cons w W ih => exact congrArg (f w + ·) ih

/-- **The checker is sound**: a cell that passes gives walls at every good tilt whose slope is in the cell. -/
theorem cellOK_sound {c : Cell} (h : cellOK c = true) {V : ℕ} (hV0 : V * (c.M / 2) ≤ val0 c.W) (hV1 : V * (c.M / 2) ≤ val1 c.W) :
    Cert.CellCost K R c.r0 c.r1 V := by
  intro τ hτ hτ0 hτ6 hl hr
  simp only [cellOK, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨b1, b2, b3, b4, b5, hW⟩ := h
  have b4 : c.M % 2 = 0 := b4
  have b5 : c.G % 2 = 1 := b5
  have h0 := b1.trans b2
  obtain ⟨g1, g2⟩ := winsOK_sound hW
  have hc : 0 < cos τ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hR : (0 : ℝ) < R := by norm_num [R]
  rw [div_le_iff₀' hR] at hl
  rw [le_div_iff₀' hR] at hr
  obtain ⟨s, t, hs, ht, hst, e⟩ := (segment_eq_Icc (hl.trans hr)).symm ▸ Set.mem_Icc.2 ⟨hl, hr⟩
  obtain rfl : s = 1 - t := by linarith
  have ht : 0 ≤ t ∧ t ≤ 1 := ⟨ht, sub_nonneg.1 hs⟩
  have hs : sin τ * R = √3 * E t c.r0 c.r1 * cos τ := by
    rw [show E t c.r0 c.r1 = _ from e, tan_eq_sin_div_cos]
    field_simp
  have hu : 0 ≤ un τ := by unfold un; positivity
  have : NeZero (c.M / 2) := ⟨by omega⟩
  let φ : ℤ × ℤ →+ ZMod (c.M / 2) := (Int.castAddHom _).comp (AddMonoidHom.fst ℤ ℤ + (((c.G + 1) / 2 : ℕ) : ℤ) • AddMonoidHom.snd ℤ ℤ)
  have w (i : Fin c.W.length) := g1 _ (List.getElem_mem i.2)
  choose T e1 e2 hA t1 t2 t3 t4 t5 hg using fun i => win_sound ht hs hu h0 b2 (w i).1
  refine ⟨_, subBound φ T hτ ⟨t1, t2, t3, t4, t5, fun i i' x hx hne a ha a' ha' hd => ?_⟩, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hA i a ha
    obtain ⟨q, hq, rfl⟩ := hA i' a' ha'
    have hd := dist_lt.1 hd
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x.1 + ((c.G + 1) / 2 : ℕ) * x.2) _).1 hx
    have hk : 2 * x.1 + x.2 + c.G * x.2 = c.M * k := by
      have e1 : (c.M : ℤ) = 2 * (c.M / 2 : ℕ) := by omega
      have e2 : (c.G : ℤ) + 1 = 2 * ((c.G + 1) / 2 : ℕ) := by omega
      linear_combination 2 * hk + x.2 * e2 - k * e1
    rw [e1, e1, e2, e2, (ht_co hs).2, sub_le_iff_le_add, le_sub_iff_add_le, ← mul_add, ← mul_add]
    refine Or.imp (mm hu) (mm hu) ?_
    have A := pair_sound ht b3 h0 b2 (w i).1 (w i').1 hp hq hd ⟨k, hk⟩
    have B := pair_sound (S := -(2 * x.1 + x.2)) (J := -x.2) ht b3 h0 b2 (w i').1 (w i).1 hq hp (by unfold Nr at *; linarith) ⟨-k, by linear_combination -hk⟩
    push_cast at A B
    rcases lt_trichotomy i i' with o | rfl | o
    · exact (B (Or.inl (List.pairwise_iff_getElem.1 g2 i i' i.2 i'.2 o))).symm.imp (fun h => by linarith) fun h => by linarith
    · by_cases o : 0 < x.2 ∨ x.2 = 0 ∧ 0 < 2 * x.1 + x.2
      · exact A (Or.inr ⟨rfl, (w i).2, o⟩)
      · have : ¬ (x.1 = 0 ∧ x.2 = 0) := fun h => hne rfl (Prod.ext h.1 h.2)
        exact (B (Or.inr ⟨rfl, (w i).2, by omega⟩)).symm.imp (fun h => by linarith) fun h => by linarith
    · exact A (Or.inl (List.pairwise_iff_getElem.1 g2 i' i i'.2 i.2 o))
  · have e : √3 / 2 * cos τ * ((V : ℝ) / K) * (c.M / 2 : ℕ) = un τ * (R * E t (V * (c.M / 2)) (V * (c.M / 2))) := by
      simp only [un, E, K, R]
      push_cast
      ring
    rw [sub_le_sub_iff_left, le_div_iff₀ (Nat.cast_pos.2 (by omega)), e]
    refine (mm hu (mm hR.le (E_mono ht hV0 hV1))).trans (Eq.trans_le ?_ (Finset.sum_le_sum fun i _ => hg i))
    rw [show val0 c.W = _ from rec_sum (fun w => w.g * (w.hi0 - w.lo0)) c.W, show val1 c.W = _ from rec_sum (fun w => w.g * (w.hi1 - w.lo1)) c.W]
    simp only [E, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

end

end E99Hoop.Slim.S07
