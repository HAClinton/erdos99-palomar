module

public import E99Hoop.Slim.S08.Check

@[expose] public section

/-!
# Soundness of the packed comparisons of the checker

Shorter text of `E99Hoop/Slim/S07/Pack.lean`. A linear form `U` in the fields of a pack has on `pk l` the digits `U (pk [p])`, `p ∈ l`, in base `2^64` (`Lin`, proved
by one tactic for every form). `dig`: the bitwise test `leq` compares two such numbers digit by digit. `digc`: the same with a constant below, of any size.
-/

namespace E99Hoop.Slim.S07

open E99Hoop.Slim.S08

/-- All coordinates are at most `2^27`. -/
def Small (l : List (ℕ × ℕ)) : Prop := ∀ p ∈ l, p.1 ≤ 134217728 ∧ p.2 ≤ 134217728

theorem pkd : pk [] = ⟨0, 0, 0, 0⟩ ∧ ∀ p t, pk (p :: t) = ⟨2 ^ 64 * (pk t).o + 1, p.1 + 2 ^ 64 * (pk t).x, p.2 + 2 ^ 64 * (pk t).y,
    p.1 * p.1 + 3 * (p.2 * p.2) + 2 ^ 64 * (pk t).q⟩ := ⟨rfl, fun _ _ => rfl⟩

theorem pko (p : ℕ × ℕ) (t : List (ℕ × ℕ)) : (pk (p :: t)).o = 2 ^ 64 * (pk t).o + 1 := rfl

theorem leqi {o u v : ℕ} : (leq o u v = true) = ((u + 2 ^ 63 * o - v) &&& (2 ^ 63 * o) = 2 ^ 63 * o) := Nat.beq_eq

/-- The lowest digit and the rest of a bitwise test. -/
theorem land2 {a b d D e E : ℕ} (h : a &&& b = b) (ha : a = d + 2 ^ 64 * D) (hb : b = e + 2 ^ 64 * E) (hd : d < 2 ^ 64) (he : e < 2 ^ 64) :
    e ≤ d ∧ D &&& E = E := by
  have m := Nat.and_mod_two_pow.symm.trans (congrArg (· % 2 ^ 64) h)
  have q := Nat.and_div_two_pow.symm.trans (congrArg (· / 2 ^ 64) h)
  rw [show a % 2 ^ 64 = d by omega, show b % 2 ^ 64 = e by omega] at m
  rw [show a / 2 ^ 64 = D by omega, show b / 2 ^ 64 = E by omega] at q
  exact ⟨m.ge.trans Nat.and_le_left, q⟩

def Lin (U : Pk → ℕ) : Prop := U (pk []) = 0 ∧ ∀ p l, U (pk (p :: l)) = U (pk [p]) + 2 ^ 64 * U (pk l)

variable {U V : Pk → ℕ} {l : List (ℕ × ℕ)} {r : ℕ × ℕ} {m n : ℕ}

theorem pkle (hV : Lin V) (h : ∀ p ∈ l, V (pk [p]) ≤ 2 ^ 63) : V (pk l) ≤ 2 ^ 63 * (pk l).o := by
  induction l with
  | nil => exact hV.1.trans_le (Nat.zero_le _)
  | cons p t ih =>
    rw [List.forall_mem_cons] at h
    have := ih h.2
    rw [hV.2, pko]
    omega

variable (U V) in
theorem dig (hr : r ∈ l) (h : leq (pk l).o (U (pk l)) (V (pk l)) = true) (hb : ∀ p ∈ l, U (pk [p]) < 2 ^ 63 ∧ V (pk [p]) ≤ 2 ^ 63)
    (hu : U (pk [r]) = m := by simp [pkd]) (hv : V (pk [r]) = n := by simp [pkd])
    (hU : Lin U := by exact ⟨rfl, fun _ _ => by simp only [pkd]; ring⟩) (hV : Lin V := by exact ⟨rfl, fun _ _ => by simp only [pkd]; ring⟩) : n ≤ m := by
  suffices ∀ r ∈ l, V (pk [r]) ≤ U (pk [r]) from hu ▸ hv ▸ this r hr
  clear hr
  induction l with
  | nil => simp
  | cons p t ih =>
    rw [List.forall_mem_cons] at hb ⊢
    have := pkle hV fun q hq => (hb.2 q hq).2
    rw [leqi, hU.2, hV.2, pko] at h
    obtain ⟨m, q⟩ := land2 (d := U (pk [p]) + 2 ^ 63 - V (pk [p])) (D := U (pk t) + 2 ^ 63 * (pk t).o - V (pk t)) (e := 2 ^ 63) (E := 2 ^ 63 * (pk t).o) h
      (by omega) (by omega) (by omega) (by omega)
    exact ⟨by omega, ih (leqi.mpr q) hb.2⟩

variable (U) in
theorem digc (hr : r ∈ l) (h : leq (pk l).o (U (pk l)) (n * (pk l).o) = true) (hb : ∀ p ∈ l, U (pk [p]) < 2 ^ 63) (hu : U (pk [r]) = m := by simp [pkd])
    (hU : Lin U := by exact ⟨rfl, fun _ _ => by simp only [pkd]; ring⟩) : n ≤ m := by
  have := pkle hU fun q hq => (hb q hq).le
  have b : 0 < (pk l).o := by cases l <;> [cases hr; exact Nat.succ_pos _]
  have := (leqi.mp h).ge.trans Nat.and_le_left
  have c : n ≤ 2 ^ 63 := Nat.le_of_mul_le_mul_right (by omega) b
  exact dig U (fun a => n * a.o) hr h (fun q hq => ⟨hb q hq, by simpa [pkd]⟩) hu (hU := hU)

theorem far_sound {l : List (ℕ × ℕ)} (hl : Small l) {x y : ℕ} (h : far (pk l) x y = true) {p : ℕ × ℕ} (hp : p ∈ l) :
    (4398046511104 : ℤ) ≤ ((p.1 : ℤ) - x) ^ 2 + 3 * ((p.2 : ℤ) - y) ^ 2 := by
  simp only [far, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨hx, hy, h⟩ := h
  have := dig (fun a => a.q + (x * x + 3 * (y * y)) * a.o) (fun a => 4398046511104 * a.o + (2 * x * a.x + 6 * y * a.y)) hp h (fun q hq => by
    obtain ⟨a, b⟩ := hl q hq
    have m {a b c d : ℕ} := @Nat.mul_le_mul a b c d
    simp only [pkd]
    constructor <;> linarith [m a a, m b b, m hx hx, m hy hy, m hx a, m hy b]) rfl rfl
  simp only [pkd] at this
  zify at this
  linarith

theorem sep_sound {l : List (ℕ × ℕ)} (h : sep l = true) :
    Small l ∧ l.Pairwise fun p q => (4398046511104 : ℤ) ≤ ((p.1 : ℤ) - q.1) ^ 2 + 3 * ((p.2 : ℤ) - q.2) ^ 2 := by
  induction l with
  | nil => exact ⟨by simp [Small], .nil⟩
  | cons p t ih =>
    change (_ && (_ && (far (pk t) p.1 p.2 && sep t))) = true at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨a, b⟩ := ih h4
    exact ⟨List.forall_mem_cons.2 ⟨⟨h1, h2⟩, a⟩, .cons (fun q hq => by linarith [far_sound a h3 hq]) b⟩

theorem winOK_sound {r0 r1 : ℕ} {w : Win} (h : winOK r0 r1 w (pk w.P) = true) (h0 : r0 ≤ R) (h1 : r1 ≤ R) :
    (w.lo0 ≤ w.hi0 ∧ w.lo1 ≤ w.hi1 ∧ 2 ≤ w.xa ∧ w.xb ≤ 126 ∧ 2 ≤ w.ya ∧ w.yb ≤ 126) ∧ sep w.P = true ∧
      w.g + near r0 r1 w (pk w.P) ≤ w.P.length ∧
      ∀ p ∈ w.P, w.xa * K ≤ p.1 ∧ p.1 ≤ w.xb * K ∧ w.ya * K ≤ p.2 ∧ p.2 ≤ w.yb * K ∧
        r0 * p.1 + R * p.2 ≤ R * w.lo0 + 64 * (r0 + R) * K ∧ r1 * p.1 + R * p.2 ≤ R * w.lo1 + 64 * (r1 + R) * K := by
  simp only [winOK, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16⟩ := h
  refine ⟨⟨c1, c2, c5, c6, c7, c8⟩, c9, c16, fun p hp => ⟨digc Pk.x hp c10 ?_, dig (w.xb * K * ·.o) Pk.x hp c11 ?_, digc Pk.y hp c12 ?_,
    dig (w.yb * K * ·.o) Pk.y hp c13 ?_, dig ((R * w.lo0 + 64 * (r0 + R) * K) * ·.o) (fun a => r0 * a.x + R * a.y) hp c14 ?_,
    dig ((R * w.lo1 + 64 * (r1 + R) * K) * ·.o) (fun a => r1 * a.x + R * a.y) hp c15 ?_⟩⟩ <;>
  · intro q hq
    have a := (sep_sound c9).1 q hq
    have := Nat.mul_le_mul h0 a.1
    have := Nat.mul_le_mul h1 a.1
    simp only [pkd, K, R, mul_zero, add_zero] at *
    omega

end E99Hoop.Slim.S07
