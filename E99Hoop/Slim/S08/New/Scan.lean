module

public import E99Hoop.Slim.S08.Check

@[expose] public section

/-!
# The row scan of the checker counts every site that matters

Shorter text of `E99Hoop/Slim/S07/Scan.lean`: `rows` of `E99Hoop/Slim/S08/Check.lean` is at least the number of sites of the class in the box that are
neither high, low nor pass `f`.
-/

namespace E99Hoop.Slim.S07

open E99Hoop.Slim.S08

variable {r0 r1 a0 a1 d0 d1 M b j : ℕ} {f : ℕ → Bool}

/-- One row from any start: the sites `s₀ + M k`, `k < n`. -/
theorem row_ge : ∀ (n s₀ : ℕ) (S : Finset (ℕ × ℕ)), (∀ p ∈ S, (∃ k < n, p = (s₀ + M * k, j)) ∧
    ¬(a0 ≤ r0 * p.1 + b ∧ a1 ≤ r1 * p.1 + b) ∧ ¬(r0 * p.1 + b ≤ d0 ∧ r1 * p.1 + b ≤ d1) ∧ f p.1 = false) → S.card ≤ row r0 r1 a0 a1 d0 d1 M b f n s₀
  | 0, s₀, S, h => Nat.le_of_not_lt fun e => by
    obtain ⟨p, hp⟩ := Finset.card_pos.1 e
    simpa using (h p hp).1
  | n + 1, s₀, S, h => by
    have key := row_ge n (s₀ + M) (S.erase (s₀, j)) fun p hp => by
      obtain ⟨hne, hp⟩ := Finset.mem_erase.1 hp
      obtain ⟨⟨_ | k, hk, rfl⟩, h⟩ := h p hp
      · simp at hne
      · exact ⟨⟨k, by omega, by ring_nf⟩, h⟩
    change _ ≤ bif _ && _ then 0 else _ + row r0 r1 a0 a1 d0 d1 M b f n (s₀ + M)
    simp only [Bool.cond_eq_ite, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.add_eq, Nat.mul_eq]
    split_ifs with c e
    · refine Nat.le_of_not_lt fun e => ?_
      obtain ⟨p, hp⟩ := Finset.card_pos.1 e
      obtain ⟨⟨k, -, rfl⟩, h, -⟩ := h p hp
      simp only [Nat.mul_add] at h
      omega
    · rw [Finset.erase_eq_of_notMem fun hp => by have := h _ hp; simp_all] at key
      omega
    · have := S.pred_card_le_card_erase (a := (s₀, j))
      omega

theorem scan_low {d B r s : ℕ} (hs : 0 < s) (h : s ≤ (d - B).div r) : r * s + B ≤ d := by
  have a := Nat.mul_le_of_le_div r s _ h
  rcases r.eq_zero_or_pos with rfl | hr
  · have := h.trans_eq (Nat.div_zero _)
    omega
  · have := Nat.mul_pos hs hr
    rw [Nat.mul_comm]
    omega

theorem scan_step {r t c s : ℕ}(hM : 0 < M) (ht : t < s) (hr : s < r) (hc : (s + c) % M = 0) :
    ∃ k < (r + (M - 1) - (t + M - (t + c) % M)) / M, s = t + M - (t + c) % M + M * k := by
  obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero hc
  have := Nat.mod_lt (t + c) hM
  have := Nat.div_add_mod (t + c) M
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_mul_lt_mul_left (a := M) (by omega) : (t + c) / M < a)
  simp only [Nat.mul_add, Nat.mul_one] at ha
  refine ⟨k, (Nat.le_div_iff_mul_le hM).2 ?_, by omega⟩
  rw [Nat.succ_mul, Nat.mul_comm]
  omega

/-- **The scan counts every site that matters**: a set of sites of the class, in the box of the scan, none of them high, low or passing `f`,
has at most as many elements as `rows` returns. -/
theorem card_le_rows {r0 r1 a0 a1 d0 d1 M G l r : ℕ} {f : ℕ → ℕ → Bool} {j n : ℕ} (hM : 0 < M) (T : Finset (ℕ × ℕ))
    (hT : ∀ p ∈ T, j ≤ p.2 ∧ p.2 < j + n ∧ l < p.1 ∧ p.1 < r ∧ (p.1 + G * p.2) % M = 0 ∧
      ¬(a0 ≤ r0 * p.1 + R * p.2 ∧ a1 ≤ r1 * p.1 + R * p.2) ∧ ¬(r0 * p.1 + R * p.2 ≤ d0 ∧ r1 * p.1 + R * p.2 ≤ d1) ∧ f p.1 p.2 = false) :
    T.card ≤ rows r0 r1 a0 a1 d0 d1 M G l r f j n := by
  induction n generalizing T with
  | zero =>
    refine Nat.le_of_not_lt fun e => ?_
    obtain ⟨p, hp⟩ := Finset.card_pos.1 e
    have := hT p hp
    omega
  | succ n ih =>
    rw [← Finset.card_filter_add_card_filter_not (s := T) fun p => p.2 = j + n]
    refine Nat.add_le_add (row_ge (j := j + n) _ _ _ fun p hp => ?_) (ih _ fun p hp => ?_) <;> obtain ⟨hp, e⟩ := Finset.mem_filter.1 hp <;>
      obtain ⟨h1, h2, h3, h4, h5, h⟩ := hT p hp
    · obtain ⟨s, _⟩ := p
      subst e
      refine ⟨(scan_step hM ?_ h4 h5).imp fun k h => ⟨h.1, Prod.ext h.2 rfl⟩, h⟩
      have a d r := @scan_low d (R * (j + n)) r s (Nat.zero_lt_of_lt h3)
      have := a d0 r0
      have := a d1 r1
      simp only [Bool.cond_eq_ite, Nat.ble_eq, Nat.sub_eq, Nat.mul_eq, Nat.add_eq] at *
      split_ifs <;> omega
    · exact ⟨h1, by omega, h3, h4, h5, h⟩

end E99Hoop.Slim.S07
