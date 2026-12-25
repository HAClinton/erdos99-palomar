module

public import E99Hoop.Slim.S08.LevTrip

@[expose] public section

/-!
# A test with its own transform

`posStmt (hX : XStmt) : PosStmt`. With `e0 = 5·2^(F-3) - (θ + 1)` a lane holds `V + tt·a + 2^(F-1) - (θ + 1)`; no lane has its top bit, so `V + tt·a ≤ θ`.
-/

set_option autoImplicit false

namespace E99Hoop.Slim.S02.Lev

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03

namespace Pos

theorem andB_both {a b : Bool} (h : andB a b = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | exact absurd h Bool.false_ne_true

/-- No digit has its top bit. -/
theorem notop {w m N x : ℕ} {f : ℕ → ℤ} (hwm : w = m + 1) (h : IsPack w N x f) (h0 : ∀ i < N, 0 ≤ f i) (h1 : ∀ i < N, f i < 2 ^ w)
    (ht : x &&& (2 ^ m * rep w N) = 0) {i : ℕ} (hi : i < N) : f i < 2 ^ m := by
  subst hwm
  have hw := Nat.succ_pos m
  have hmm : 2 ^ m < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m)
  obtain ⟨e1, e2⟩ := PackW.divmod_unique (n := m + 1) (D := (m + 1) * i + m) (q := i) (j := m) (Nat.lt_succ_self m) rfl
  have e := congrArg (fun z : ℕ => z.testBit ((m + 1) * i + m)) ht
  simp only [Nat.testBit_and, Nat.zero_testBit] at e
  rw [h.testBit hw h0 h1, (const_pack hw N (2 ^ m)).testBit hw (fun i _ => Int.natCast_nonneg _) (fun i _ => by exact_mod_cast hmm), e1, e2, Int.toNat_natCast,
    Trip.bit_top hmm, Trip.bit_top (IsPack.toNat_lt (h1 i hi)), decide_eq_true hi, decide_eq_true le_rfl] at e
  have e' : ¬ 2 ^ m ≤ (f i).toNat := by simpa using e
  have h2 := Int.toNat_of_nonneg (h0 i hi)
  rw [← h2]
  exact_mod_cast Nat.lt_of_not_le e'

end Pos

open Pos

/-- **A test with its own transform**, from the transform. -/
theorem posStmt (hX : XStmt) : PosStmt := by
  unfold PosStmt
  intro P groups l Z a θ z hG hg hT hθ hZ h x y j hx hy hj
  obtain ⟨m, hm⟩ : ∃ m, P.F = m + 3 := ⟨P.F - 3, by have := hT.F_lo; omega⟩
  obtain ⟨ha, hl⟩ := andB_both h
  have ha' : l.tt * a ≤ 2 ^ (P.F - 3) := by
    have h1 : a ≤ 2 ^ (P.F - 3) / l.tt := Nat.le_of_ble_eq_true ha
    exact (Nat.mul_le_mul_left _ h1).trans (Nat.mul_div_le _ _)
  have p8 : 2 ^ P.F = 8 * 2 ^ (P.F - 3) := by rw [hm, Nat.add_sub_cancel, pow_add]; ring
  have p4 : 2 ^ (P.F - 1) = 4 * 2 ^ (P.F - 3) := by rw [hm, Nat.add_sub_cancel, show m + 3 - 1 = m + 2 by omega, pow_add]; ring
  have pV : 2 ^ (P.F - 4) ≤ 2 ^ (P.F - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨hV, hlen, hp⟩ := hX P groups l Z a 0 (5 * 2 ^ (P.F - 3) - (θ + 1)) z hG hg hT (Nat.zero_le _) (by omega) (by omega) ha' hZ
  have hn := hG.n_pos
  have hF1 : P.F = P.F - 1 + 1 := by omega
  -- one of the two numbers at `x₀ < H`: the position `X`
  have one : ∀ X t : ℕ, X < 2 * l.H → IsPack P.F (2 * l.H * (P.n + 0)) t
      (fun D => Vz l groups z X (D / (P.n + 0)) (D % (P.n + 0) % P.n) + l.tt * a + ((5 * 2 ^ (P.F - 3) - (θ + 1) : ℕ) : ℤ) - 2 ^ (P.F - 3)) →
      Nat.beq (Nat.land t (cT P l (kwOf groups) 0).top) 0 = true → Vz l groups z X y j + l.tt * a ≤ θ := by
    intro X t hXH hq ht
    have ht : t &&& (cT P l (kwOf groups) 0).top = 0 := Nat.eq_of_beq_eq_true ht
    rw [show (cT P l (kwOf groups) 0).top = 2 ^ (P.F - 1) * rep P.F (2 * l.H * (P.n + 0)) from congrArg (fun z : ℕ => 2 ^ (P.F - 1) * z) (repS_eq P.F _)] at ht
    have q8 : (2 : ℤ) ^ P.F = 8 * 2 ^ (P.F - 3) := by exact_mod_cast p8
    have q4 : (2 : ℤ) ^ (P.F - 1) = 4 * 2 ^ (P.F - 3) := by exact_mod_cast p4
    have qV : (2 : ℤ) ^ (P.F - 4) ≤ 2 ^ (P.F - 3) := by exact_mod_cast pV
    have qa : (l.tt : ℤ) * a ≤ 2 ^ (P.F - 3) := by exact_mod_cast ha'
    have qa0 : (0 : ℤ) ≤ (l.tt : ℤ) * a := by positivity
    have qe : ((5 * 2 ^ (P.F - 3) - (θ + 1) : ℕ) : ℤ) = 5 * 2 ^ (P.F - 3) - (θ + 1) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have qθ : 4 * ((θ : ℤ) + 1) ≤ 2 ^ P.F := by exact_mod_cast hθ
    have b : ∀ D < 2 * l.H * (P.n + 0), |Vz l groups z X (D / (P.n + 0)) (D % (P.n + 0) % P.n)| ≤ 2 ^ (P.F - 4) := fun D hD =>
      hV X hXH _ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hD)) _ (Nat.mod_lt _ hn)
    have hy1 : y * P.n + j < 2 * l.H * P.n := by
      calc y * P.n + j < (y + 1) * P.n := by rw [Nat.succ_mul]; omega
        _ ≤ 2 * l.H * P.n := Nat.mul_le_mul_right _ hy
    obtain ⟨e1, e2⟩ := PackW.divmod_unique (n := P.n) (D := y * P.n + j) (q := y) (j := j) hj (by ring)
    have r := notop hF1 hq (fun D hD => by
        have := abs_le.1 (b D hD)
        rw [qe]
        linarith) (fun D hD => by
        have := abs_le.1 (b D hD)
        rw [qe, q8]
        have : (0 : ℤ) ≤ θ := Int.natCast_nonneg θ
        linarith [show (0 : ℤ) < 2 ^ (P.F - 3) by positivity]) ht (i := y * P.n + j) hy1
    beta_reduce at r
    rw [Nat.add_zero, e1, e2, Nat.mod_eq_of_lt hj, qe, q4] at r
    linarith
  -- the entry `x₀` of the list passes its test
  have two : ∀ x₀ < l.H, Vz l groups z x₀ y j + l.tt * a ≤ θ ∧ Vz l groups z (x₀ + l.H) y j + l.tt * a ≤ θ := by
    intro x₀ hx₀
    have h1 := hp x₀ hx₀
    have h2 := List.all_eq_true.1 ((allL_eq _ _).symm.trans hl) _ (List.getElem_mem (hlen.symm ▸ hx₀))
    rw [List.getD_eq_getElem _ _ (hlen.symm ▸ hx₀)] at h1
    obtain ⟨t1, t2⟩ := andB_both h2
    exact ⟨one _ _ (by omega) h1.1 t1, one _ _ (by omega) h1.2 t2⟩
  by_cases hc : x < l.H
  · exact (two x hc).1
  · have := (two (x - l.H) (by omega)).2
    rwa [Nat.sub_add_cancel (Nat.le_of_not_lt hc)] at this

end E99Hoop.Slim.S02.Lev
