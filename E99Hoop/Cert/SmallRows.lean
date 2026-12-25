module

public import E99Hoop.Cert.TestBase
public import E99Hoop.Cert.Trig
public import E99Hoop.Cert.SmallKernel

@[expose] public section

/-!
# Rows of cosines and sines (push PAIRCERT, task I)

`circle_spec`: a row accepted by `circleOK` holds, with the bias `S`, integers near `S·cos(2πj/N)` and `S·sin(2πj/N)`, `N = 12·2^J`.
-/

open Real

set_option autoImplicit false

namespace E99Hoop.PairCert

noncomputable section

/- ### Points of a quarter -/

theorem rnd_err (S v : ℕ) : |(rnd S v : ℝ) - S * (v * uu)| ≤ 1 / 2 := by
  have h0 : rnd S v = (S * v + 2 ^ 159) / 2 ^ 160 := Nat.shiftRight_eq_div_pow _ _
  have hu := uu_pos
  have e1 := uu_mul
  have h1 : rnd S v * 2 ^ 160 ≤ S * v + 2 ^ 159 := by rw [h0]; exact Nat.div_mul_le_self _ _
  have h2 : S * v + 2 ^ 159 < (rnd S v + 1) * 2 ^ 160 := by rw [h0]; exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by positivity)
  have h1' : (rnd S v : ℝ) * 2 ^ 160 ≤ S * v + 2 ^ 159 := by exact_mod_cast h1
  have h2' : (S : ℝ) * v + 2 ^ 159 ≤ (rnd S v + 1) * 2 ^ 160 := by exact_mod_cast h2.le
  have e0 : (2 : ℝ) ^ 160 = 2 ^ 159 * 2 := by rw [← pow_succ]
  rw [e0] at e1 h1' h2'
  generalize (2 : ℝ) ^ 159 = q at e1 h1' h2'
  generalize (rnd S v : ℝ) = r at h1' h2' ⊢
  have h3 := mul_le_mul_of_nonneg_right h1' hu.le
  have h4 := mul_le_mul_of_nonneg_right h2' hu.le
  have e2 : r * (q * 2) * uu = r := by linear_combination r * e1
  have e3 : (r + 1) * (q * 2) * uu = r + 1 := by linear_combination (r + 1) * e1
  have e4 : ((S : ℝ) * v + q) * uu = S * (v * uu) + 1 / 2 := by linear_combination e1 / 2
  rw [e2, e4] at h3
  rw [e3, e4] at h4
  rw [abs_le]
  constructor <;> linarith

theorem turnsL_spec (t d : Cs) : ∀ (k : ℕ) (w : Cs), (turnsL t k w).length = k ∧ ∀ i < k, (turnsL t k w).getD i d = (rotC t)^[i] w
  | 0, _ => ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | k + 1, w => by
    have e : turnsL t (k + 1) w = w :: turnsL t k (rotC t w) := rfl
    obtain ⟨h1, h2⟩ := turnsL_spec t d k (rotC t w)
    rw [e]
    refine ⟨by rw [List.length_cons, h1], fun i hi => ?_⟩
    cases i with
    | zero => rfl
    | succ i => rw [List.getD_cons_succ, h2 i (by omega), Function.iterate_succ_apply]

theorem stepC_err {J : ℕ} (hJ : J ≤ 62) : ‖cv (stepC J) - zz (π / 6 / 2 ^ J)‖ ≤ 5 * uu := by
  obtain ⟨h1, h2⟩ := tabAt_good hJ
  unfold stepC
  cases h : tabAt J with
  | nil => rw [h] at h2; simp at h2
  | cons t l => rw [h] at h1; exact h1.1

theorem iter_err {t w : Cs} {θ φ E : ℝ} (hθ : 0 ≤ θ) (hφ : 0 ≤ φ) (hw : ‖cv w - zz φ‖ ≤ E) (ht : ‖cv t - zz θ‖ ≤ 5 * uu) :
    ∀ i : ℕ, φ + i * θ ≤ π / 2 → E + 8 * i * uu ≤ 4096 * uu → ‖cv ((rotC t)^[i] w) - zz (φ + i * θ)‖ ≤ E + 8 * i * uu
  | 0, _, _ => by simpa using hw
  | i + 1, h1, h2 => by
    have hu := uu_pos
    push_cast at h1 h2 ⊢
    have h3 : E + 8 * i * uu ≤ 4096 * uu := by nlinarith
    have ih := iter_err hθ hφ hw ht i (by nlinarith) h3
    rw [Function.iterate_succ_apply', show φ + (i + 1) * θ = (φ + i * θ) + θ by ring]
    refine (rotC_err hθ (by positivity) (by linarith) ih ht h3).trans (le_of_eq (by ring))

/-- The point `j` of a quarter with blocks of `b` points. -/
def pt (J b j : ℕ) : Cs := (rotC (stepC J))^[j % b] (csGo (tabAt J) (b * (j / b)))

theorem pt_err {J b j : ℕ} (hJ : J ≤ 62) (hb0 : 0 < b) (hb : b ≤ 448) (hj : j < 3 * 2 ^ J) : ‖cv (pt J b j) - zz (π / 6 * (j / 2 ^ J))‖ ≤ 4096 * uu := by
  have hu := uu_pos
  have hp : (0 : ℝ) < 2 ^ J := by positivity
  have hd := Nat.div_add_mod j b
  have hm := Nat.mod_lt j hb0
  have h1 := csAt_err (J := J) (x := b * (j / b)) hJ (by omega)
  have hj' : (j : ℝ) = ((b * (j / b) : ℕ) : ℝ) + ((j % b : ℕ) : ℝ) := by exact_mod_cast hd.symm
  have e : π / 6 * (((b * (j / b) : ℕ) : ℝ) / 2 ^ J) + ((j % b : ℕ) : ℝ) * (π / 6 / 2 ^ J) = π / 6 * (j / 2 ^ J) := by rw [hj']; ring
  have h3 : (j : ℝ) / 2 ^ J ≤ 3 := by
    rw [div_le_iff₀ hp]
    exact_mod_cast hj.le
  have hi : ((j % b : ℕ) : ℝ) ≤ 448 := by exact_mod_cast (by omega : j % b ≤ 448)
  have h4 : 512 * uu + 8 * ((j % b : ℕ) : ℝ) * uu ≤ 4096 * uu := by nlinarith
  have h2 := iter_err (by positivity) (by positivity) h1 (stepC_err hJ) (j % b) (by rw [e]; nlinarith [Real.pi_pos]) h4
  rw [e] at h2
  exact h2.trans h4

/-- A rounded value. -/
theorem rnd_near {S v : ℕ} {x : ℝ} (h : |(v : ℝ) * uu - x| ≤ 4096 * uu) (hS : S ≤ 2 ^ 100) : |(rnd S v : ℝ) - S * x| ≤ 1 / 2 + 1 / 1000 := by
  have h1 := rnd_err S v
  have hS' : (S : ℝ) ≤ 2 ^ 100 := by exact_mod_cast hS
  have h2 : (S : ℝ) * (4096 * uu) ≤ 1 / 1000 := by
    refine (mul_le_mul_of_nonneg_right hS' (by have := uu_pos; positivity)).trans ?_
    unfold uu
    norm_num
  have h3 : |(S : ℝ) * (v * uu) - S * x| ≤ S * (4096 * uu) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg S)]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg S)
  calc _ = |((rnd S v : ℝ) - S * (v * uu)) + ((S : ℝ) * (v * uu) - S * x)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

theorem rnd_le {S v : ℕ} {x : ℝ} (h : |(v : ℝ) * uu - x| ≤ 4096 * uu) (hS : S ≤ 2 ^ 100) (hx : x ≤ 1) : rnd S v ≤ S := by
  have h1 := (abs_le.1 (rnd_near h hS)).2
  have h2 : (S : ℝ) * x ≤ S := mul_le_of_le_one_right (Nat.cast_nonneg S) hx
  have h3 : (rnd S v : ℝ) < S + 1 := by linarith
  have : rnd S v < S + 1 := by exact_mod_cast h3
  omega

/- ### Lists of digits -/

theorem catL_digits (F : ℕ) (l : List ℕ) : IsPack F l.length (catL F l) (fun i => ((l.getD i 0 : ℕ) : ℤ)) := by
  have h := catL_pack (w := F) (c := 1) (f := fun i => ((l.getD i 0 : ℕ) : ℤ)) l fun z _ => by simp [IsPack]
  simpa only [one_mul, mul_one] using h

theorem getD_iota (n i d : ℕ) (h : i < n) : (iota 0 n).getD i d = i := by
  rw [iota_eq, List.getD_eq_getElem?_getD]
  simp [h]

theorem len_iota (n : ℕ) : (iota 0 n).length = n := by rw [iota_eq]; simp

/-- A row made of a list of `n` values. -/
theorem catL_iota (F n : ℕ) (g : ℕ → ℕ) : IsPack F n (catL F (mapL g (iota 0 n))) (fun i => ((g i : ℕ) : ℤ)) := by
  have h := catL_digits F (mapL g (iota 0 n))
  rw [mapL_eq, List.length_map, len_iota] at h
  rw [mapL_eq]
  exact h.congr fun i hi => by rw [getD_map' _ _ _ 0 _ (by rw [len_iota]; exact hi), getD_iota _ _ _ hi]

theorem quarter_pack (F S J b m : ℕ) : IsPack F (b * m) (quarter F S J b m).re (fun j => ((rnd S (pt J b j).c : ℕ) : ℤ)) ∧
    IsPack F (b * m) (quarter F S J b m).im (fun j => ((rnd S (pt J b j).s : ℕ) : ℤ)) := by
  have bl : ∀ (g : Cs → ℕ) (z : ℕ), IsPack F b (catL F (mapL g (turnsL (stepC J) b (csGo (tabAt J) (b * z))))) (fun t => ((g (pt J b (b * z + t)) : ℕ) : ℤ)) := fun g z => by
    obtain ⟨h1, h2⟩ := turnsL_spec (stepC J) ⟨0, 0⟩ b (csGo (tabAt J) (b * z))
    have h := catL_digits F (mapL g (turnsL (stepC J) b (csGo (tabAt J) (b * z))))
    rw [mapL_eq, List.length_map, h1] at h
    rw [mapL_eq]
    refine h.congr fun t ht => ?_
    have e1 : (b * z + t) % b = t := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    have e2 : (b * z + t) / b = z := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, add_zero]
    rw [getD_map' _ _ _ ⟨0, 0⟩ _ (by rw [h1]; exact ht), h2 t ht, pt, e1, e2]
  have lm : ∀ g : Pr → ℕ, (mapL g (mapL (blockQ F S J b) (iota 0 m))).length = m ∧
      ∀ z < m, (mapL g (mapL (blockQ F S J b) (iota 0 m))).getD z 0 = g (blockQ F S J b z) := fun g => by
    rw [mapL_eq, mapL_eq]
    refine ⟨by rw [List.length_map, List.length_map, len_iota], fun z hz => ?_⟩
    rw [getD_map' _ _ _ ⟨0, 0⟩ _ (by rw [List.length_map, len_iota]; exact hz), getD_map' _ _ _ 0 _ (by rw [len_iota]; exact hz), getD_iota _ _ _ hz]
  constructor
  · have h := catL_pack (w := F) (c := b) (f := fun j => ((rnd S (pt J b j).c : ℕ) : ℤ)) (mapL Pr.re (mapL (blockQ F S J b) (iota 0 m))) fun z hz => by
      rw [(lm _).1] at hz
      rw [(lm _).2 z hz]
      exact bl (fun w => rnd S w.c) z
    rw [(lm _).1] at h
    exact h
  · have h := catL_pack (w := F) (c := b) (f := fun j => ((rnd S (pt J b j).s : ℕ) : ℤ)) (mapL Pr.im (mapL (blockQ F S J b) (iota 0 m))) fun z hz => by
      rw [(lm _).1] at hz
      rw [(lm _).2 z hz]
      exact bl (fun w => rnd S w.s) z
    rw [(lm _).1] at h
    exact h

/- ### The whole rows -/

def quadC (c s : ℕ → ℕ) (q j : ℕ) : ℤ := if j < q then c j else if j < 2 * q then -s (j - q) else if j < 3 * q then -c (j - 2 * q) else s (j - 3 * q)
def quadS (c s : ℕ → ℕ) (q j : ℕ) : ℤ := if j < q then s j else if j < 2 * q then c (j - q) else if j < 3 * q then -s (j - 2 * q) else -c (j - 3 * q)

theorem placed {F q Q : ℕ} {u : ℕ → ℤ} (h : IsPack F q Q u) (a : ℕ) {N : ℕ} (hN : a + q ≤ N) :
    IsPack F N (Q * 2 ^ (F * a)) (fun j => if a ≤ j ∧ j < a + q then u (j - a) else 0) := by
  have h1 := ((zero_pack F a).append h).pad hN
  rw [zero_add] at h1
  refine h1.congr fun j _ => ?_
  by_cases h2 : j < a + q
  · by_cases h3 : j < a
    · rw [if_pos h2, if_pos h3, if_neg (by omega)]
    · rw [if_pos h2, if_neg h3, if_pos (by omega)]
  · rw [if_neg h2, if_neg (by omega)]

theorem rows_pack {F S q u v : ℕ} {c s : ℕ → ℕ} (hF : 0 < F) (hu : IsPack F q u (fun j => (c j : ℤ))) (hv : IsPack F q v (fun j => (s j : ℤ)))
    (hc : ∀ j, c j ≤ S) (hs : ∀ j, s j ≤ S) :
    IsPack F (4 * q) (rowC F S q u v) (fun j => quadC c s q j + S) ∧ IsPack F (4 * q) (rowSn F S q u v) (fun j => quadS c s q j + S) := by
  have hc' : ∀ j, (c j : ℤ) ≤ S := fun j => by exact_mod_cast hc j
  have hs' : ∀ j, (s j : ℤ) ≤ S := fun j => by exact_mod_cast hs j
  have k := const_pack hF (4 * q) S
  have u0 := hu.pad (show q ≤ 4 * q by omega)
  have v0 := hv.pad (show q ≤ 4 * q by omega)
  have u1 := placed hu q (N := 4 * q) (by omega)
  have v1 := placed hv q (N := 4 * q) (by omega)
  have u2 := placed hu (2 * q) (N := 4 * q) (by omega)
  have v2 := placed hv (2 * q) (N := 4 * q) (by omega)
  have u3 := placed hu (3 * q) (N := 4 * q) (by omega)
  have v3 := placed hv (3 * q) (N := 4 * q) (by omega)
  constructor
  · refine IsPack.congr (((k.add u0).add v3).sub (v1.add u2) fun j hj => ?_) fun j hj => ?_
    · have a1 := hc' (j - 2 * q)
      have a2 := hs' (j - q)
      have a3 := hc' j
      have a4 := hs' (j - 3 * q)
      split_ifs <;> omega
    · unfold quadC
      split_ifs <;> omega
  · refine IsPack.congr (((k.add v0).add u1).sub (v2.add u3) fun j hj => ?_) fun j hj => ?_
    · have a1 := hs' (j - 2 * q)
      have a2 := hc' (j - 3 * q)
      split_ifs <;> omega
    · unfold quadS
      split_ifs <;> omega

theorem quad_abs {c s : ℕ → ℕ} {S : ℕ} (q : ℕ) (hc : ∀ j, c j ≤ S) (hs : ∀ j, s j ≤ S) (j : ℕ) : |quadC c s q j| ≤ S ∧ |quadS c s q j| ≤ S := by
  have h : ∀ x : ℕ, x ≤ S → |(x : ℤ)| ≤ S ∧ |-(x : ℤ)| ≤ S := fun x hx => by
    rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg x)]
    exact ⟨by exact_mod_cast hx, by exact_mod_cast hx⟩
  unfold quadC quadS
  constructor <;> split_ifs <;> first | exact (h _ (hc _)).1 | exact (h _ (hs _)).1 | exact (h _ (hc _)).2 | exact (h _ (hs _)).2

theorem quad_err {c s : ℕ → ℕ} {S q : ℕ} {ε : ℝ} (hq : 0 < q)
    (h : ∀ i < q, |(c i : ℝ) - S * Real.cos (2 * π * i / (4 * q))| ≤ ε ∧ |(s i : ℝ) - S * Real.sin (2 * π * i / (4 * q))| ≤ ε) {j : ℕ} (hj : j < 4 * q) :
    |(quadC c s q j : ℝ) - S * Real.cos (2 * π * j / (4 * q))| ≤ ε ∧ |(quadS c s q j : ℝ) - S * Real.sin (2 * π * j / (4 * q))| ≤ ε := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have neg : ∀ x y : ℝ, |x - S * y| ≤ ε → |-x - S * -y| ≤ ε := fun x y h => by
    rwa [show -x - S * -y = -(x - S * y) by ring, abs_neg]
  have ang : ∀ k i : ℕ, 2 * π * ((k * q + i : ℕ) : ℝ) / (4 * q) = 2 * π * i / (4 * q) + k * (π / 2) := fun k i => by
    push_cast
    field_simp
    ring
  unfold quadC quadS
  by_cases h1 : j < q
  · simp only [if_pos h1]
    exact_mod_cast h j h1
  by_cases h2 : j < 2 * q
  · obtain ⟨i, rfl⟩ : ∃ i, j = 1 * q + i := ⟨j - q, by omega⟩
    have hi := h i (by omega)
    simp only [if_neg h1, if_pos h2, show 1 * q + i - q = i by omega]
    rw [ang, Nat.cast_one, one_mul, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    push_cast
    exact ⟨neg _ _ hi.2, hi.1⟩
  by_cases h3 : j < 3 * q
  · obtain ⟨i, rfl⟩ : ∃ i, j = 2 * q + i := ⟨j - 2 * q, by omega⟩
    have hi := h i (by omega)
    simp only [if_neg h1, if_neg h2, if_pos h3, show 2 * q + i - 2 * q = i by omega]
    rw [ang, show ((2 : ℕ) : ℝ) * (π / 2) = π by push_cast; ring, Real.cos_add_pi, Real.sin_add_pi]
    push_cast
    exact ⟨neg _ _ hi.1, neg _ _ hi.2⟩
  · obtain ⟨i, rfl⟩ : ∃ i, j = 3 * q + i := ⟨j - 3 * q, by omega⟩
    have hi := h i (by omega)
    simp only [if_neg h1, if_neg h2, if_neg h3, show 3 * q + i - 3 * q = i by omega]
    rw [ang, show 2 * π * (i : ℝ) / (4 * q) + ((3 : ℕ) : ℝ) * (π / 2) = (2 * π * (i : ℝ) / (4 * q) + π / 2) + π by push_cast; ring, Real.cos_add_pi, Real.sin_add_pi,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_neg]
    push_cast
    exact ⟨hi.2, neg _ _ hi.1⟩

private theorem andB_iff {a b : Bool} : andB a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> decide

/-- **A row of cosines and a row of sines.** -/
theorem circle_spec {F S J b m s c : ℕ} (hF : 0 < F) (hJ : J ≤ 62) (hb0 : 0 < b) (hb : b ≤ 448) (hbm : b * m = 3 * 2 ^ J) (hS : S ≤ 2 ^ 100)
    (h : circleOK F S J b m s c = true) : ∃ fc fs : ℕ → ℤ, IsPack F (12 * 2 ^ J) c (fun j => fc j + S) ∧ IsPack F (12 * 2 ^ J) s (fun j => fs j + S) ∧
      (∀ j, |fc j| ≤ S ∧ |fs j| ≤ S) ∧ ∀ ε : ℝ, (∀ j < 3 * 2 ^ J, |(rnd S (pt J b j).c : ℝ) - S * Real.cos (π / 6 * (j / 2 ^ J))| ≤ ε ∧
          |(rnd S (pt J b j).s : ℝ) - S * Real.sin (π / 6 * (j / 2 ^ J))| ≤ ε) →
        ∀ j < 12 * 2 ^ J, |(fc j : ℝ) - S * Real.cos (2 * π * j / (12 * 2 ^ J : ℕ))| ≤ ε ∧ |(fs j : ℝ) - S * Real.sin (2 * π * j / (12 * 2 ^ J : ℕ))| ≤ ε := by
  obtain ⟨h1, h2⟩ := andB_iff.1 h
  replace h1 : s = rowSn F S (b * m) (quarter F S J b m).re (quarter F S J b m).im := Nat.eq_of_beq_eq_true h1
  replace h2 : c = rowC F S (b * m) (quarter F S J b m).re (quarter F S J b m).im := Nat.eq_of_beq_eq_true h2
  obtain ⟨q1, q2⟩ := quarter_pack F S J b m
  rw [hbm] at h1 h2 q1 q2
  set q := 3 * 2 ^ J with hq
  have hq0 : 0 < q := by positivity
  have e4 : 12 * 2 ^ J = 4 * q := by rw [hq]; ring
  have near : ∀ j < q, _ := fun j hj => parts_of_norm (pt_err (b := b) hJ hb0 hb hj)
  set cc : ℕ → ℕ := fun j => if j < q then rnd S (pt J b j).c else 0
  set ss : ℕ → ℕ := fun j => if j < q then rnd S (pt J b j).s else 0
  have hc : ∀ j, cc j ≤ S := fun j => by
    by_cases hj : j < q
    · simp only [cc, if_pos hj]; exact rnd_le (near j hj).1 hS (Real.cos_le_one _)
    · simp only [cc, if_neg hj]; exact Nat.zero_le _
  have hs : ∀ j, ss j ≤ S := fun j => by
    by_cases hj : j < q
    · simp only [ss, if_pos hj]; exact rnd_le (near j hj).2 hS (Real.sin_le_one _)
    · simp only [ss, if_neg hj]; exact Nat.zero_le _
  obtain ⟨r1, r2⟩ := rows_pack (c := cc) (s := ss) hF (q1.congr fun j hj => by simp only [cc, if_pos hj]) (q2.congr fun j hj => by simp only [ss, if_pos hj]) hc hs
  refine ⟨quadC cc ss q, quadS cc ss q, by rw [e4, h2]; exact r1, by rw [e4, h1]; exact r2, quad_abs q hc hs, fun ε hε j hj => ?_⟩
  rw [e4] at hj ⊢
  rw [Nat.cast_mul]
  refine quad_err hq0 (fun i hi => ?_) hj
  have e5 : 2 * π * (i : ℝ) / (4 * (q : ℝ)) = π / 6 * (i / 2 ^ J) := by
    rw [hq]
    push_cast
    field_simp
    ring
  simp only [cc, ss, if_pos hi]
  rw [e5]
  exact hε i hi

end

end E99Hoop.PairCert
