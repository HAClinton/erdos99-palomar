module

public import Mathlib
public import E99Hoop.Wall.Checker

@[expose] public section

/-!
# What the checker's tests mean, in numbers (Lean push HWALL, helper E)

First half of the soundness of `E99Hoop.WallChk.checkCell`: from Boolean tests on naturals to inequalities between integers (distances) and reals (heights at a
slope `ρ / R` inside the cell). No geometry here; that is `E99Hoop.Wall.CheckerSound`.
-/

namespace E99Hoop.WallChk

/-- A linear function that is at most `c` at both ends of an interval is at most `c` inside. -/
theorem lin_end {a b ρ x c : ℝ} (h0 : a ≤ ρ) (h1 : ρ ≤ b) (A : a * x ≤ c) (B : b * x ≤ c) : ρ * x ≤ c := by
  rcases le_total 0 x with hx | hx
  · exact (mul_le_mul_of_nonneg_right h1 hx).trans B
  · exact (mul_le_mul_of_nonpos_right h0 hx).trans A

theorem ds_sq (a b : ℕ) : ((ds a b : ℕ) : ℤ) ^ 2 = ((a : ℤ) - b) ^ 2 := by
  have h : ds a b = (a - b) + (b - a) := rfl
  rcases le_total a b with hab | hab
  · rw [h, Nat.sub_eq_zero_of_le hab, zero_add, Nat.cast_sub hab]
    ring
  · rw [h, Nat.sub_eq_zero_of_le hab, add_zero, Nat.cast_sub hab]

theorem far_sound {q x y u v : ℕ} (h : far q x y u v = true) : (q : ℤ) ≤ ((x : ℤ) - u) ^ 2 + 3 * ((y : ℤ) - v) ^ 2 := by
  have h1 : q ≤ ds x u ^ 2 + 3 * ds y v ^ 2 := Nat.le_of_ble_eq_true h
  have h2 : (q : ℤ) ≤ (ds x u : ℤ) ^ 2 + 3 * (ds y v : ℤ) ^ 2 := by exact_mod_cast h1
  rwa [ds_sq, ds_sq] at h2

theorem sepL_sound {q : ℕ} : ∀ {P : List ℕ}, sepL q P = true →
    P.Pairwise fun p u => (q : ℤ) ≤ ((px p : ℤ) - px u) ^ 2 + 3 * ((py p : ℤ) - py u) ^ 2
  | [], _ => List.Pairwise.nil
  | p :: t, h => by
    have h := Bool.and_eq_true_iff.1 h
    exact List.Pairwise.cons (fun u hu => far_sound (List.all_eq_true.1 h.1 u hu)) (sepL_sound h.2)

theorem up_iff {K R r0 r1 d0 d1 s j : ℕ} (h : up K R r0 r1 d0 d1 s j = true) :
    d0 ≤ (r0 * s + R * j) * K ∧ d1 ≤ (r1 * s + R * j) * K := by
  have h := Bool.and_eq_true_iff.1 h
  exact ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩

theorem dn_iff {K R r0 r1 d0 d1 s j : ℕ} (h : dn K R r0 r1 d0 d1 s j = true) :
    (r0 * s + R * j) * K ≤ d0 ∧ (r1 * s + R * j) * K ≤ d1 := by
  have h := Bool.and_eq_true_iff.1 h
  exact ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩

theorem lev_eq (K R r d a b : ℕ) : lev K R r d a b = R * d + (a * r + b * R) * K := rfl

/- ### (W1) -/

/-- The four rows and the two sites in each that the checker looks at are all sites nearer than 1. -/
theorem near_site {K x y : ℕ} (hK : 0 < K) (hx : K ≤ x) (hy : K ≤ y) {s j : ℤ} (hp : (s + j) % 2 = 0)
    (h : ((x : ℤ) - s * K) ^ 2 + 3 * ((y : ℤ) - j * K) ^ 2 < 4 * (K : ℤ) ^ 2) :
    ∃ S J : ℕ, (S : ℤ) = s ∧ (J : ℤ) = j ∧ (J = y / K - 1 ∨ J = y / K ∨ J = y / K + 1 ∨ J = y / K + 2) ∧
      (S = beside (x / K) J ∨ S = beside (x / K) J + 2) := by
  have hK' : (0 : ℤ) < K := by exact_mod_cast hK
  have ax : |(x : ℤ) - s * K| < 2 * K := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg ((y : ℤ) - j * K)]) (by positivity)
  have ay : |(y : ℤ) - j * K| < 2 * K := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg ((x : ℤ) - s * K)]) (by positivity)
  obtain ⟨ax1, ax2⟩ := abs_lt.1 ax
  obtain ⟨ay1, ay2⟩ := abs_lt.1 ay
  have key : ∀ (z : ℕ) (t : ℤ), K ≤ z → -(2 * (K : ℤ)) < z - t * K → (z : ℤ) - t * K < 2 * K →
      1 ≤ z / K ∧ ((z / K : ℕ) : ℤ) - 2 < t ∧ t < ((z / K : ℕ) : ℤ) + 3 := by
    intro z t hz h1 h2
    have e1 : ((z / K : ℕ) : ℤ) * K ≤ z := by exact_mod_cast Nat.div_mul_le_self z K
    have e2 : (z : ℤ) < (((z / K : ℕ) : ℤ) + 1) * K := by exact_mod_cast (Nat.div_lt_iff_lt_mul hK).1 (Nat.lt_succ_self (z / K))
    refine ⟨(Nat.one_le_div_iff hK).2 hz, ?_, ?_⟩
    · exact lt_of_mul_lt_mul_right (by linarith : (((z / K : ℕ) : ℤ) - 2) * K < t * K) hK'.le
    · exact lt_of_mul_lt_mul_right (by linarith : t * K < (((z / K : ℕ) : ℤ) + 3) * K) hK'.le
  obtain ⟨a1, a2, a3⟩ := key x s hx ax1 ax2
  obtain ⟨b1, b2, b3⟩ := key y j hy ay1 ay2
  refine ⟨s.toNat, j.toNat, by omega, by omega, by omega, ?_⟩
  have hb : beside (x / K) j.toNat = x / K - (x / K + j.toNat) % 2 := rfl
  rw [hb]
  omega

theorem site_sound {K R r0 r1 hi x y S J : ℕ} {Z : List (ℕ × ℕ × ℕ)} {ρ : ℝ} (h0 : (r0 : ℝ) ≤ ρ) (h1 : ρ ≤ r1)
    (h : site K (4 * (K * K)) R r0 r1 (lev K R r0 hi 32 8) (lev K R r1 hi 32 8) Z x y S J = true) :
    4 * (K : ℤ) ^ 2 ≤ ((x : ℤ) - S * K) ^ 2 + 3 * ((y : ℤ) - J * K) ^ 2 ∨ inZ Z S J = true ∨
      (R : ℝ) * hi ≤ (ρ * ((S : ℝ) - 32) + R * ((J : ℝ) - 8)) * K := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · left
    have h := far_sound h
    have e1 : ((Nat.mul S K : ℕ) : ℤ) = S * K := Nat.cast_mul S K
    have e2 : ((Nat.mul J K : ℕ) : ℤ) = J * K := Nat.cast_mul J K
    rw [e1, e2] at h
    push_cast at h
    linarith
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact Or.inr (Or.inl h)
  · right; right
    obtain ⟨A, B⟩ := up_iff h
    rw [lev_eq] at A B
    have A' : (R : ℝ) * hi + (32 * r0 + 8 * R) * K ≤ (r0 * S + R * J) * K := by exact_mod_cast A
    have B' : (R : ℝ) * hi + (32 * r1 + 8 * R) * K ≤ (r1 * S + R * J) * K := by exact_mod_cast B
    have := lin_end (x := (32 - (S : ℝ)) * K) (c := R * ((J : ℝ) - 8) * K - R * hi) h0 h1 (by linarith) (by linarith)
    linarith

/-- What (W1) says about one point of a window. -/
structure PtGood (K R : ℕ) (ρ : ℝ) (w : Win) (p : ℕ) : Prop where
  low : ρ * ((px p : ℝ) - 32 * K) + R * ((py p : ℝ) - 8 * K) ≤ R * w.lo
  xf : w.xf ≤ px p
  xl : px p ≤ w.xl
  high : ∀ a b : ℤ, (a + b) % 2 = 0 →
    ((px p : ℤ) - 32 * K - a * K) ^ 2 + 3 * ((py p : ℤ) - 8 * K - b * K) ^ 2 < 4 * (K : ℤ) ^ 2 →
    (∃ S J : ℕ, (S : ℤ) = a + 32 ∧ (J : ℤ) = b + 8 ∧ inZ w.Z S J = true) ∨ (R : ℝ) * w.hi ≤ (ρ * a + R * b) * K

theorem ptOK_sound {K R r0 r1 p : ℕ} {w : Win} {ρ : ℝ} (hK : 0 < K) (h0 : (r0 : ℝ) ≤ ρ) (h1 : ρ ≤ r1)
    (h : ptOK K (4 * (K * K)) R r0 r1 (lev K R r0 w.lo 32 8) (lev K R r1 w.lo 32 8) (lev K R r0 w.hi 32 8) (lev K R r1 w.hi 32 8)
      w.xf w.xl w.Z (px p) (py p) = true) : PtGood K R ρ w p := by
  unfold ptOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨A, B, C, D, E, F, G1, G2, G3, G4⟩ := h
  have A : r0 * px p + R * py p ≤ lev K R r0 w.lo 32 8 := Nat.le_of_ble_eq_true A
  have B : r1 * px p + R * py p ≤ lev K R r1 w.lo 32 8 := Nat.le_of_ble_eq_true B
  have E : K ≤ px p := Nat.le_of_ble_eq_true E
  have F : K ≤ py p := Nat.le_of_ble_eq_true F
  refine ⟨?_, Nat.le_of_ble_eq_true C, Nat.le_of_ble_eq_true D, ?_⟩
  · rw [lev_eq] at A B
    have A' : (r0 : ℝ) * px p + R * py p ≤ R * w.lo + (32 * r0 + 8 * R) * K := by exact_mod_cast A
    have B' : (r1 : ℝ) * px p + R * py p ≤ R * w.lo + (32 * r1 + 8 * R) * K := by exact_mod_cast B
    have := lin_end (x := (px p : ℝ) - 32 * K) (c := R * w.lo - R * ((py p : ℝ) - 8 * K)) h0 h1 (by linarith) (by linarith)
    linarith
  · intro a b hab hd
    have hd' : ((px p : ℤ) - (a + 32) * K) ^ 2 + 3 * ((py p : ℤ) - (b + 8) * K) ^ 2 < 4 * (K : ℤ) ^ 2 := by
      have e1 : (px p : ℤ) - (a + 32) * K = (px p : ℤ) - 32 * K - a * K := by ring
      have e2 : (py p : ℤ) - (b + 8) * K = (py p : ℤ) - 8 * K - b * K := by ring
      rwa [e1, e2]
    obtain ⟨S, J, hS, hJ, hj, hs⟩ := near_site hK E F (by omega) hd'
    have row : rowPt K (4 * (K * K)) R r0 r1 (lev K R r0 w.hi 32 8) (lev K R r1 w.hi 32 8) w.Z (px p) (py p) J = true := by
      rcases hj with rfl | rfl | rfl | rfl
      · exact G1
      · exact G2
      · exact G3
      · exact G4
    rw [← hS, ← hJ] at hd'
    have sit : site K (4 * (K * K)) R r0 r1 (lev K R r0 w.hi 32 8) (lev K R r1 w.hi 32 8) w.Z (px p) (py p) S J = true := by
      rcases Bool.or_eq_true_iff.1 row with r | r
      · exfalso
        have r1 : 4 * (K * K) ≤ 3 * ds (py p) (J * K) ^ 2 := Nat.le_of_ble_eq_true r
        have r2 : 4 * ((K : ℤ) * K) ≤ 3 * (ds (py p) (J * K) : ℤ) ^ 2 := by exact_mod_cast r1
        rw [ds_sq] at r2
        push_cast at r2
        nlinarith [sq_nonneg ((px p : ℤ) - S * K)]
      · have r := Bool.and_eq_true_iff.1 r
        rcases hs with rfl | rfl
        · exact r.1
        · exact r.2
    rcases site_sound h0 h1 sit with g | g | g
    · exact absurd hd' (not_lt.2 g)
    · exact Or.inl ⟨S, J, hS, hJ, g⟩
    · right
      have e1 : (S : ℝ) - 32 = a := by
        have : (S : ℝ) = a + 32 := by exact_mod_cast hS
        linarith
      have e2 : (J : ℝ) - 8 = b := by
        have : (J : ℝ) = b + 8 := by exact_mod_cast hJ
        linarith
      rwa [e1, e2] at g

/-- What `winOK` says. -/
structure WinGood (K R : ℕ) (ρ : ℝ) (w : Win) : Prop where
  lo_le : w.lo ≤ w.hi
  cnt_le : cnt w.Z ≤ w.P.length
  sep : w.P.Pairwise fun p u => 4 * (K : ℤ) ^ 2 ≤ ((px p : ℤ) - px u) ^ 2 + 3 * ((py p : ℤ) - py u) ^ 2
  pt : ∀ p ∈ w.P, PtGood K R ρ w p

theorem winOK_sound {K R r0 r1 : ℕ} {w : Win} {ρ : ℝ} (hK : 0 < K) (h0 : (r0 : ℝ) ≤ ρ) (h1 : ρ ≤ r1) (h : winOK K R r0 r1 w = true) :
    WinGood K R ρ w := by
  unfold winOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨A, B, C, D⟩ := h
  refine ⟨Nat.le_of_ble_eq_true A, Nat.le_of_ble_eq_true B, ?_, fun p hp => ptOK_sound hK h0 h1 (List.all_eq_true.1 D p hp)⟩
  refine (sepL_sound C).imp fun {p u} hpu => ?_
  have e : ((Nat.mul 4 (Nat.mul K K) : ℕ) : ℤ) = 4 * (K : ℤ) ^ 2 := by
    change ((4 * (K * K) : ℕ) : ℤ) = _
    push_cast
    ring
  rwa [e] at hpu

/- ### (W2) -/

/-- (W2) for the windows `v`, `w` and the site `(a, b)` (`a = 2 i + j`, `b = j`) at the slope `ρ / R`. -/
def Good (K R : ℕ) (ρ : ℝ) (v w : Win) (a b : ℤ) : Prop :=
  (R : ℝ) * v.hi - (ρ * a + R * b) * K ≤ R * w.lo ∨ (R : ℝ) * w.hi ≤ R * v.lo - (ρ * a + R * b) * K ∨
    ∀ p ∈ v.P, ∀ u ∈ w.P, 4 * (K : ℤ) ^ 2 ≤ ((px p : ℤ) - px u - a * K) ^ 2 + 3 * ((py p : ℤ) - py u - b * K) ^ 2

theorem Good.symm {K R : ℕ} {ρ : ℝ} {v w : Win} {a b : ℤ} (h : Good K R ρ v w a b) : Good K R ρ w v (-a) (-b) := by
  rcases h with h | h | h
  · right; left
    push_cast
    linarith
  · left
    push_cast
    linarith
  · right; right
    intro p hp u hu
    have := h u hu p hp
    nlinarith

theorem pairAll_sound {K : ℕ} {P Q : List ℕ} {s j : ℕ} (h : pairAll K (4 * (K * K)) P Q s j = true) :
    ∀ p ∈ P, ∀ u ∈ Q, 4 * (K : ℤ) ^ 2 ≤ ((px p : ℤ) - px u - ((s : ℤ) - 64) * K) ^ 2 + 3 * ((py p : ℤ) - py u - ((j : ℤ) - 32) * K) ^ 2 := by
  intro p hp u hu
  have h : far (4 * (K * K)) (px p + 64 * K) (py p + 32 * K) (px u + s * K) (py u + j * K) = true :=
    List.all_eq_true.1 (List.all_eq_true.1 h p hp) u hu
  have h := far_sound h
  push_cast at h
  linarith

section W2

variable {K R r0 r1 : ℕ} {ρ : ℝ} {v w : Win}

/-- the first alternative of (W2), from the test `up`; it holds for all higher sites of the column -/
theorem alt_up (h0 : (r0 : ℝ) ≤ ρ) (h1 : ρ ≤ r1) {s j : ℕ}
    (h : up K R r0 r1 (lev K R r0 v.hi 64 32 - R * w.lo) (lev K R r1 v.hi 64 32 - R * w.lo) s j = true) {i : ℤ} (hi : (j : ℤ) ≤ i) :
    Good K R ρ v w ((s : ℤ) - 64) (i - 32) := by
  left
  obtain ⟨A, B⟩ := up_iff h
  rw [Nat.sub_le_iff_le_add, lev_eq] at A B
  have A' : (R : ℝ) * v.hi + (64 * r0 + 32 * R) * K ≤ (r0 * s + R * j) * K + R * w.lo := by exact_mod_cast A
  have B' : (R : ℝ) * v.hi + (64 * r1 + 32 * R) * K ≤ (r1 * s + R * j) * K + R * w.lo := by exact_mod_cast B
  have := lin_end (x := (64 - (s : ℝ)) * K) (c := R * w.lo - R * v.hi + R * ((j : ℝ) - 32) * K) h0 h1 (by linarith) (by linarith)
  have hi' : (j : ℝ) ≤ i := by exact_mod_cast hi
  have hm : (R : ℝ) * j * K ≤ R * i * K := by gcongr
  push_cast
  linarith

/-- the second alternative of (W2), from the test `dn`; it holds for all lower sites of the column -/
theorem alt_dn (h0 : (r0 : ℝ) ≤ ρ) (h1 : ρ ≤ r1) (c0 : R * w.hi ≤ lev K R r0 v.lo 64 32) (c1 : R * w.hi ≤ lev K R r1 v.lo 64 32) {s j : ℕ}
    (h : dn K R r0 r1 (lev K R r0 v.lo 64 32 - R * w.hi) (lev K R r1 v.lo 64 32 - R * w.hi) s j = true) {i : ℤ} (hi : i ≤ (j : ℤ)) :
    Good K R ρ v w ((s : ℤ) - 64) (i - 32) := by
  right; left
  obtain ⟨A, B⟩ := dn_iff h
  rw [Nat.le_sub_iff_add_le c0, lev_eq] at A
  rw [Nat.le_sub_iff_add_le c1, lev_eq] at B
  have A' : ((r0 : ℝ) * s + R * j) * K + R * w.hi ≤ R * v.lo + (64 * r0 + 32 * R) * K := by exact_mod_cast A
  have B' : ((r1 : ℝ) * s + R * j) * K + R * w.hi ≤ R * v.lo + (64 * r1 + 32 * R) * K := by exact_mod_cast B
  have := lin_end (x := ((s : ℝ) - 64) * K) (c := R * v.lo - R * w.hi - R * ((j : ℝ) - 32) * K) h0 h1 (by linarith) (by linarith)
  have hi' : (i : ℝ) ≤ j := by exact_mod_cast hi
  have hm : (R : ℝ) * i * K ≤ R * j * K := by gcongr
  push_cast
  linarith

theorem scan_sound (h0 : (r0 : ℝ) ≤ ρ) (h1 : ρ ≤ r1) (c0 : R * w.hi ≤ lev K R r0 v.lo 64 32) (c1 : R * w.hi ≤ lev K R r1 v.lo 64 32) {s : ℕ} :
    ∀ (f j : ℕ), scan K (4 * (K * K)) R r0 r1 (lev K R r0 v.hi 64 32 - R * w.lo) (lev K R r1 v.hi 64 32 - R * w.lo)
        (lev K R r0 v.lo 64 32 - R * w.hi) (lev K R r1 v.lo 64 32 - R * w.hi) v.P w.P s f j = true →
      ∀ i : ℤ, (j : ℤ) ≤ i → ((s : ℤ) + i) % 2 = 0 → Good K R ρ v w ((s : ℤ) - 64) (i - 32) := by
  intro f
  induction f with
  | zero => intro j h; exact absurd h Bool.false_ne_true
  | succ f ih =>
    intro j h i hi hp
    unfold scan at h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact alt_up h0 h1 h hi
    obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.1 h
    rcases hi.eq_or_lt with rfl | hlt
    · rcases Bool.or_eq_true_iff.1 h with h | h
      · exfalso
        have h : (s + j) % 2 = 1 := Nat.eq_of_beq_eq_true h
        omega
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact alt_dn h0 h1 c0 c1 h le_rfl
      · exact Or.inr (Or.inr (pairAll_sound h))
    · exact ih (j + 1) h' i (by push_cast; omega) hp

theorem col_sound (h0 : (r0 : ℝ) ≤ ρ) (h1 : ρ ≤ r1) (c0 : R * w.hi ≤ lev K R r0 v.lo 64 32) (c1 : R * w.hi ≤ lev K R r1 v.lo 64 32) {s : ℕ}
    (h : col K (4 * (K * K)) R r0 r1 (lev K R r0 v.hi 64 32 - R * w.lo) (lev K R r1 v.hi 64 32 - R * w.lo)
        (lev K R r0 v.lo 64 32 - R * w.hi) (lev K R r1 v.lo 64 32 - R * w.hi) v.P w.P s = true)
    (i : ℤ) (hp : ((s : ℤ) + i) % 2 = 0) : Good K R ρ v w ((s : ℤ) - 64) (i - 32) := by
  unfold col at h
  obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.1 h
  rcases le_or_gt i (lowJ K R r0 r1 (lev K R r0 v.lo 64 32 - R * w.hi) (lev K R r1 v.lo 64 32 - R * w.hi) s : ℤ) with hi | hi
  · exact alt_dn h0 h1 c0 c1 h hi
  · exact scan_sound h0 h1 c0 c1 _ _ h' i (by simp only [Nat.add_eq]; push_cast; omega) hp

theorem below_sound {f : ℕ → Bool} : ∀ {n : ℕ}, below f n = true → ∀ t < n, f t = true
  | 0, _, t, ht => absurd ht (Nat.not_lt_zero t)
  | n + 1, h, t, ht => by
    obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.1 h
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with g | rfl
    · exact below_sound h' t g
    · exact h

/-- right of the box all pairs are far -/
theorem right_far (hv : ∀ p ∈ v.P, px p ≤ v.xl) (hw : ∀ p ∈ w.P, w.xf ≤ px p) {e : ℕ} (he : v.xl + 66 * K ≤ e * K + w.xf) {s : ℤ} (hs : (e : ℤ) ≤ s)
    (i : ℤ) : Good K R ρ v w (s - 64) (i - 32) := by
  right; right
  intro p hp u hu
  have a1 : (px p : ℤ) ≤ v.xl := by exact_mod_cast hv p hp
  have a2 : (w.xf : ℤ) ≤ px u := by exact_mod_cast hw u hu
  have a3 : (v.xl : ℤ) + 66 * K ≤ e * K + w.xf := by exact_mod_cast he
  have a4 : (e : ℤ) * K ≤ s * K := by gcongr
  have a5 : 2 * (K : ℤ) ≤ -((px p : ℤ) - px u - (s - 64) * K) := by linarith
  have a6 : (0 : ℤ) ≤ K := by positivity
  nlinarith [sq_nonneg ((py p : ℤ) - py u - (i - 32) * K)]

/-- left of the box all pairs are far -/
theorem left_far (hv : ∀ p ∈ v.P, v.xf ≤ px p) (hw : ∀ p ∈ w.P, px p ≤ w.xl) {e : ℕ} (he : e * K + w.xl ≤ v.xf + 62 * K) {s : ℤ} (hs : s ≤ (e : ℤ))
    (i : ℤ) : Good K R ρ v w (s - 64) (i - 32) := by
  right; right
  intro p hp u hu
  have a1 : (v.xf : ℤ) ≤ px p := by exact_mod_cast hv p hp
  have a2 : (px u : ℤ) ≤ w.xl := by exact_mod_cast hw u hu
  have a3 : (e : ℤ) * K + w.xl ≤ v.xf + 62 * K := by exact_mod_cast he
  have a4 : s * K ≤ (e : ℤ) * K := by gcongr
  have a5 : 2 * (K : ℤ) ≤ (px p : ℤ) - px u - (s - 64) * K := by linarith
  have a6 : (0 : ℤ) ≤ K := by positivity
  nlinarith [sq_nonneg ((py p : ℤ) - py u - (i - 32) * K)]

/-- **(W2) for two windows.** -/
theorem twoOK_sound (h0 : (r0 : ℝ) ≤ ρ) (h1 : ρ ≤ r1) (hv : WinGood K R ρ v) (hw : WinGood K R ρ w) (h : twoOK K R r0 r1 v w = true)
    (a b : ℤ) (hp : (a + b) % 2 = 0) : Good K R ρ v w a b := by
  unfold twoOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨c0, c1, e1, e2, h⟩ := h
  have c0 := Nat.le_of_ble_eq_true c0
  have c1 := Nat.le_of_ble_eq_true c1
  have e1 := Nat.le_of_ble_eq_true e1
  have e2 := Nat.le_of_ble_eq_true e2
  have key : ∀ s i : ℤ, (s + i) % 2 = 0 → Good K R ρ v w (s - 64) (i - 32) := by
    intro s i hs
    rcases le_or_gt s (leftEnd K v w : ℤ) with g | g
    · exact left_far (fun p hp => (hv.pt p hp).xf) (fun p hp => (hw.pt p hp).xl) e2 g i
    rcases le_or_gt (rightEnd K v w : ℤ) s with g' | g'
    · exact right_far (fun p hp => (hv.pt p hp).xl) (fun p hp => (hw.pt p hp).xf) e1 g' i
    have c := below_sound h (s.toNat - leftEnd K v w) (by simp only [Nat.sub_eq]; omega)
    have es : Nat.add (leftEnd K v w) (s.toNat - leftEnd K v w) = s.toNat := by simp only [Nat.add_eq]; omega
    simp only [es] at c
    have := col_sound h0 h1 c0 c1 c i (by omega)
    rwa [Int.toNat_of_nonneg (by omega)] at this
  have := key (a + 64) (b + 32) (by omega)
  simpa using this

/-- **(W2) for a window with itself.** -/
theorem selfOK_sound (h0 : (r0 : ℝ) ≤ ρ) (h1 : ρ ≤ r1) (hw : WinGood K R ρ w) (h : selfOK K R r0 r1 w = true)
    (a b : ℤ) (hp : (a + b) % 2 = 0) (hab : a ≠ 0 ∨ b ≠ 0) : Good K R ρ w w a b := by
  unfold selfOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨c0, c1, e1, h2, h⟩ := h
  have c0 := Nat.le_of_ble_eq_true c0
  have c1 := Nat.le_of_ble_eq_true c1
  have e1 := Nat.le_of_ble_eq_true e1
  have key : ∀ a b : ℤ, (a + b) % 2 = 0 → (0 < a ∨ a = 0 ∧ 0 < b) → Good K R ρ w w a b := by
    intro a b hp hab
    rcases hab with ha | ⟨rfl, hb⟩
    · rcases le_or_gt (rightEnd K w w : ℤ) (a + 64) with g' | g'
      · simpa using right_far (R := R) (ρ := ρ) (fun p hp => (hw.pt p hp).xl) (fun p hp => (hw.pt p hp).xf) e1 g' (b + 32)
      have c := below_sound h ((a + 64).toNat - 65) (by simp only [Nat.sub_eq]; omega)
      have es : Nat.add 65 ((a + 64).toNat - 65) = (a + 64).toNat := by simp only [Nat.add_eq]; omega
      simp only [es] at c
      have := col_sound h0 h1 c0 c1 c (b + 32) (by omega)
      rw [Int.toNat_of_nonneg (by omega)] at this
      simpa using this
    · have := scan_sound h0 h1 c0 c1 _ _ h2 (b + 32) (by push_cast; omega) (by push_cast; omega)
      simpa using this
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have := (key (-a) (-b) (by omega) (Or.inl (by omega))).symm
    simpa using this
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · have := (key 0 (-b) (by omega) (Or.inr ⟨rfl, by omega⟩)).symm
      simpa using this
    · simp at hab
    · exact key 0 b hp (Or.inr ⟨rfl, hb⟩)
  · exact key a b hp (Or.inl ha)

end W2

/- ### The whole list -/

/-- What the checker says about a list of windows at the slope `ρ / R`. -/
theorem winsOK_sound {K R r0 r1 : ℕ} {ρ : ℝ} (hK : 0 < K) (h0 : (r0 : ℝ) ≤ ρ) (h1 : ρ ≤ r1) : ∀ {W : List Win}, winsOK K R r0 r1 W = true →
    (∀ w ∈ W, WinGood K R ρ w ∧ ∀ a b : ℤ, (a + b) % 2 = 0 → (a ≠ 0 ∨ b ≠ 0) → Good K R ρ w w a b) ∧
      W.Pairwise fun v w => ∀ a b : ℤ, (a + b) % 2 = 0 → Good K R ρ v w a b
  | [], _ => ⟨by simp, List.Pairwise.nil⟩
  | w :: t, h => by
    unfold winsOK at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨A, B, C, D⟩ := h
    obtain ⟨i1, i2⟩ := winsOK_sound hK h0 h1 D
    have hw := winOK_sound hK h0 h1 A
    refine ⟨?_, List.Pairwise.cons (fun u hu => twoOK_sound h0 h1 hw (i1 u hu).1 (List.all_eq_true.1 C u hu)) i2⟩
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨hw, selfOK_sound h0 h1 hw B⟩
    · exact i1 u hu

theorem checkAll_mem {K R : ℕ} : ∀ {L : List Cell}, checkAll K R L = true → ∀ c ∈ L, checkCell K R c = true
  | [], _, c, hc => absurd hc List.not_mem_nil
  | d :: t, h, c, hc => by
    obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.1 h
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h
    · exact checkAll_mem h' c hc

end E99Hoop.WallChk
