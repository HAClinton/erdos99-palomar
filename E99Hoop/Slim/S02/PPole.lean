module

public import E99Hoop.Slim.S02.PWave
public import E99Hoop.Cert.RealsArc
public import E99Hoop.Cert.Pack

@[expose] public section

/-!
# The six values at the directions `60° a` (piece 4c)
-/

open Real

set_option autoImplicit false

namespace E99Hoop.Slim.S02

open E99Hoop.PairCert

theorem p_div (A : ℕ) {D : ℕ} (hD : 0 < D) : |(((A + D) / (2 * D) : ℕ) : ℝ) - (A : ℝ) / (2 * (D : ℝ))| ≤ 1 / 2 := by
  have h1 : (2 * D : ℝ) * ((A + D) / (2 * D) : ℕ) + ((A + D) % (2 * D) : ℕ) = A + D := by exact_mod_cast Nat.div_add_mod (A + D) (2 * D)
  have h2 : (((A + D) % (2 * D) : ℕ) : ℝ) < 2 * D := by exact_mod_cast Nat.mod_lt (A + D) (by omega : 0 < 2 * D)
  have h3 : (0 : ℝ) ≤ ((A + D) % (2 * D) : ℕ) := Nat.cast_nonneg _
  have h4 : (0 : ℝ) < 2 * D := by exact_mod_cast (by omega : 0 < 2 * D)
  generalize (((A + D) / (2 * D) : ℕ) : ℝ) = q at *
  have a : (A : ℝ) / (2 * D) ≤ q + 1 / 2 := by rw [div_le_iff₀ h4]; linarith
  have b : q - 1 / 2 ≤ (A : ℝ) / (2 * D) := by rw [le_div_iff₀ h4]; linarith
  rw [abs_le]
  constructor <;> linarith

theorem p_kk (w : IntWave) : 0 < kk w := Nat.mul_pos (Sound.Bounds.KI_pos _) (Sound.Bounds.KI_pos _)

theorem p_eq (k : CP) (w : IntWave) (n : ℕ) : poleN k w n =
    (2 * n * 506306251562500 * (7952612221854180428156873215033002147388781540663 * 2 ^ k.sm) + 3 * kk w * 2 ^ 180) / (2 * (3 * kk w * 2 ^ 180)) := rfl

theorem p_D (w : IntWave) : 0 < 3 * kk w * 2 ^ 180 := Nat.mul_pos (Nat.mul_pos (by norm_num) (p_kk w)) (by positivity)

theorem p_zero (k : CP) (w : IntWave) : poleN k w 0 = 0 := by
  rw [p_eq, Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
  exact Nat.div_eq_of_lt (lt_mul_of_one_lt_left (p_D w) (by norm_num))

theorem p_N (k : CP) (w : IntWave) (n : ℕ) :
    |(poleN k w n : ℝ) - 2 ^ k.sm * (lam w * n) / (3 * 2 ^ 20) * (7952612221854180428156873215033002147388781540663 * uu)| ≤ 1 / 2 := by
  have h := p_div (2 * n * 506306251562500 * (7952612221854180428156873215033002147388781540663 * 2 ^ k.sm)) (p_D w)
  rw [← p_eq] at h
  have hk : (0 : ℝ) < kk w := by exact_mod_cast p_kk w
  have hr : (kk w : ℝ) * (kk w : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hk.ne'
  refine (le_of_eq ?_).trans h
  congr 2
  rw [eq_div_iff (by push_cast; positivity), lam, uu, div_eq_mul_inv _ (kk w : ℝ)]
  push_cast
  linear_combination (2 * n * 506306251562500 * (7952612221854180428156873215033002147388781540663 * 2 ^ k.sm)) * hr

theorem p_pi : |7952612221854180428156873215033002147388781540663 * uu - π * √3| ≤ π * √3 / 2 ^ 64 := by
  have h1 := pi_sqrt3_hi
  have h2 := pi_sqrt3_lo
  have h3 := uu_pos
  rw [abs_le]
  constructor <;> linarith

theorem p_pos {k : CP} (hsm : k.sm ≤ 62) (w : IntWave) (n : ℕ) (h : lam w * n * (π / √3) / 2 ^ 20 ≤ 1 / 2) :
    |(poleN k w n : ℝ) - 2 ^ k.sm * (lam w * n * (π / √3) / 2 ^ 20)| ≤ 1 := by
  have hN := p_N k w n
  have hP := p_pi
  have hY : 0 ≤ π * √3 := by positivity
  have l0 : 0 ≤ lam w := by unfold lam; positivity
  have M1 : (2 : ℝ) ^ k.sm ≤ 2 ^ 62 := pow_le_pow_right₀ (by norm_num) hsm
  rw [w_pi] at h ⊢
  generalize 7952612221854180428156873215033002147388781540663 * uu = P at *
  generalize π * √3 = Y at *
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2 ^ k.sm * (lam w * n) / (3 * 2 ^ 20) := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT]; positivity
  have b : 2 ^ k.sm * (lam w * n * (Y / 3) / 2 ^ 20) = T * Y := by rw [hT]; ring
  have c : T * Y ≤ 2 ^ 62 * (1 / 2) := by rw [← b]; exact mul_le_mul M1 h (by positivity) (by positivity)
  have d := mul_le_mul_of_nonneg_left hP T0
  rw [← hT] at hN
  rw [b, show (poleN k w n : ℝ) - T * Y = (poleN k w n - T * P) + T * (P - Y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg T0]
  linarith

/-- One digit. -/
theorem p_dig {k : CP} (hsm : k.sm ≤ 62) (w : IntWave) (z : ℤ) (h : |lam w * z * (π / √3) / 2 ^ 20| ≤ 1 / 2) :
    ∃ v : ℤ, ((Nat.sub (Nat.add (Nat.pow 2 k.sm) (poleN k w (Int.toNat z))) (poleN k w (Int.toNat (Int.neg z))) : ℕ) : ℤ) = v + 2 ^ k.sm ∧
      |(v : ℝ) - 2 ^ k.sm * (lam w * z * (π / √3) / 2 ^ 20)| ≤ 1 := by
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [Int.toNat_natCast, show Int.toNat (Int.neg (n : ℤ)) = 0 by show (-(n : ℤ)).toNat = 0; omega, p_zero]
    refine ⟨poleN k w n, ?_, ?_⟩
    · show ((2 ^ k.sm + poleN k w n : ℕ) : ℤ) = _
      push_cast; ring
    · simp only [Int.cast_natCast] at h ⊢
      exact p_pos hsm w n ((le_abs_self _).trans h)
  · rw [show Int.toNat (-(n : ℤ)) = 0 by omega, show Int.toNat (Int.neg (-(n : ℤ))) = n by show (-(-(n : ℤ))).toNat = n; omega, p_zero]
    simp only [Int.cast_neg, Int.cast_natCast] at h ⊢
    have e : lam w * -(n : ℝ) * (π / √3) / 2 ^ 20 = -(lam w * n * (π / √3) / 2 ^ 20) := by ring
    rw [e, abs_neg] at h
    have h1 := (le_abs_self _).trans h
    have p := p_pos hsm w n h1
    have le : poleN k w n ≤ 2 ^ k.sm := by
      have h2 := (abs_le.1 p).2
      have M0 : (0 : ℝ) < 2 ^ k.sm := by positivity
      have h3 := mul_le_mul_of_nonneg_left h1 M0.le
      have h4 : (poleN k w n : ℝ) < 2 ^ k.sm + 1 := by linarith
      exact Nat.lt_succ_iff.1 (by exact_mod_cast h4)
    refine ⟨-(poleN k w n : ℤ), ?_, ?_⟩
    · show ((2 ^ k.sm + 0 - poleN k w n : ℕ) : ℤ) = _
      rw [Nat.add_zero, Nat.cast_sub le]
      push_cast; ring
    · rw [e]
      refine (le_of_eq ?_).trans p
      rw [← abs_neg]
      congr 1
      push_cast; ring

/-- Six digits, `h` places apart. -/
theorem p_six {F h : ℕ} (hh : 0 < h) (G : ℤ → ℕ) (w : IntWave) (u : ℕ → ℤ) (hu : ∀ a < 6, (G ((jas w).getD a 0) : ℤ) = u a) :
    IsPack F (h * 6) (catL (Nat.mul F h) (mapL G (jas w))) (fun j => if j % h = 0 then u (j / h) else 0) := by
  refine catL_pack (w := F) (c := h) (f := fun j : ℕ => if j % h = 0 then u (j / h) else 0) (mapL G (jas w)) fun z hz => ?_
  change z < 6 at hz
  have g : (mapL G (jas w)).getD z 0 = G ((jas w).getD z 0) := by interval_cases z <;> rfl
  rw [g]
  have h1 : IsPack F h (G ((jas w).getD z 0)) (fun t => if t = 0 then (G ((jas w).getD z 0) : ℤ) else 0) := by simp [IsPack, hh]
  refine h1.congr fun t ht => ?_
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht, Nat.mul_add_div hh, Nat.div_eq_of_lt ht, Nat.add_zero, hu z hz]

/-- **Piece 4c.** The sparse row of the six values. -/
theorem poleR_spec {k : CP} {h : ℕ} (hh : 0 < h) (hF : 0 < k.F) (hsm : k.sm ≤ 62) {w : IntWave} (hw : WOK w) {x : ℤ} (hx : ∀ a < 6, |poleV w x a| ≤ 1 / 2) :
    ∃ v : ℕ → ℤ, IsPack k.F (h * 6) (poleR k h w x) (fun j => if j % h = 0 then v (j / h) + 2 ^ k.sm else 0) ∧ ∀ a < 6, |(v a : ℝ) - 2 ^ k.sm * poleV w x a| ≤ 1 := by
  have e : ∀ a, poleV w x a = lam w * (Int.mul x ((jas w).getD a 0) : ℤ) * (π / √3) / 2 ^ 20 := fun a => by
    rw [poleV, show Int.mul x ((jas w).getD a 0) = x * (jas w).getD a 0 from rfl, Int.cast_mul]
    ring
  have H := fun (a : ℕ) (ha : a < 6) => p_dig hsm w (Int.mul x ((jas w).getD a 0)) (by rw [← e]; exact hx a ha)
  choose! v hv using H
  exact ⟨v, p_six hh _ w (fun a => v a + 2 ^ k.sm) fun a ha => (hv a ha).1, fun a ha => by rw [e]; exact (hv a ha).2⟩

end E99Hoop.Slim.S02
