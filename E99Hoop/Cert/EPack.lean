module

public import E99Hoop.Cert.Pack
public import E99Hoop.Cert.EScalar

@[expose] public section

/-!
# The powers of `U` in the kernel hold the integers `powI` (push PAIRCERT, helper C)

`Row P x X`: the dense row `x` holds the integers `X l`, `l < c`, with the bias `2^(su+1)`. `mulD_row`: the product of two rows digit by digit. `powers_row`: all entries of `powers`.
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace E99Hoop.PairCert.Tab

/-- A dense row with bias `2^(su+1)`. -/
def Row (P : Par) (x : ℕ) (X : ℕ → ℤ) : Prop := IsPack P.F P.c x (fun l => X l + 2 ^ (P.su + 1))

theorem Row.congr {P : Par} {x : ℕ} {X Y : ℕ → ℤ} (h : Row P x X) (e : ∀ l < P.c, X l = Y l) : Row P x Y :=
  IsPack.congr h fun l hl => by rw [e l hl]

theorem sml_mul {su : ℕ} {x y : ℤ} (hx : Sml su x) (hy : Sml su y) : 25 * |x * y| ≤ 36 * (2 ^ su * 2 ^ su) := by
  unfold Sml at hx hy
  rw [abs_mul]
  have := mul_le_mul hx hy (by positivity) (by positivity)
  linarith

theorem sml_one {su : ℕ} : Sml su 1 := by
  unfold Sml
  have : (1 : ℤ) ≤ 2 ^ su := one_le_pow₀ (by norm_num)
  rw [abs_one]; linarith

/-- The rounded product is at most `1.45·2^su`. -/
theorem mI_bd {su : ℕ} (hs : 24 ≤ su) {x y : ℤ} (hx : Sml su x) (hy : Sml su y) : 2 * |mI su x y| ≤ 3 * 2 ^ su := by
  have h := sml_mul hx hy
  have m := mI_err (su := su) (by omega) x y
  have hS := S_big hs
  have S0 : (0 : ℝ) < 2 ^ su := by positivity
  have h' : (25 : ℝ) * |(x : ℝ) * y| ≤ 36 * (2 ^ su * 2 ^ su) := by exact_mod_cast h
  have k : |(x : ℝ) * y / 2 ^ su| ≤ 36 / 25 * 2 ^ su := by rw [abs_div, abs_of_pos S0, div_le_iff₀ S0]; linarith
  have : (2 : ℝ) * |(mI su x y : ℝ)| ≤ 3 * 2 ^ su := by
    have := abs_add_le ((mI su x y : ℝ) - (x : ℝ) * y / 2 ^ su) ((x : ℝ) * y / 2 ^ su)
    rw [sub_add_cancel] at this; linarith
  exact_mod_cast this

/-- A row made signed with a last digit 1. -/
def sg1 (c : ℕ) (X : ℕ → ℤ) (t : ℕ) : ℤ := if t < c then X t else 1

theorem sg1_sml {su c : ℕ} {X : ℕ → ℤ} (h : ∀ l < c, Sml su (X l)) (t : ℕ) : Sml su (sg1 c X t) := by
  unfold sg1; split_ifs with ht
  · exact h t ht
  · exact sml_one

section

variable {P : Par}

theorem Good.pow_F (hP : P.Good) : (8 : ℤ) * (2 ^ P.su * 2 ^ P.su) ≤ 2 ^ P.F := by
  have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) hP.su_hi
  calc (8 : ℤ) * (2 ^ P.su * 2 ^ P.su) = 2 ^ (2 * P.su + 3) := by rw [pow_add, two_mul, pow_add]; ring
    _ ≤ _ := this

theorem Good.b_lt (hP : P.Good) (k : ℕ) (hk : 0 < k) : 2 ^ (P.su + 1) < 2 ^ (k * P.F) := by
  apply Nat.pow_lt_pow_right (by norm_num)
  have := hP.su_hi
  have : P.F ≤ k * P.F := Nat.le_mul_of_pos_left _ hk
  omega

/-- The digits of a row lie in `[0, 2^F)`. -/
theorem Row.range (hP : P.Good) {X : ℕ → ℤ} (hX : ∀ l < P.c, Sml P.su (X l)) : ∀ l < P.c, 0 ≤ X l + 2 ^ (P.su + 1) ∧ X l + 2 ^ (P.su + 1) < 2 ^ P.F := by
  intro l hl
  have h := hX l hl
  have h2 := Good.pow_F hP
  have h3 : (2 : ℤ) ^ (P.su + 1) = 2 * 2 ^ P.su := by ring
  have h4 : (1 : ℤ) ≤ 2 ^ P.su := one_le_pow₀ (by norm_num)
  unfold Sml at h
  obtain ⟨a, b⟩ := abs_le.1 (le_refl |X l|)
  rw [h3]
  constructor
  · linarith
  · nlinarith

/-- `x + topD` -/
theorem Row.signedD (hP : P.Good) {x : ℕ} {X : ℕ → ℤ} (h : Row P x X) : IsPack P.F (P.c + 1) (x + P.con.topD) (sg1 P.c X) := by
  have := IsPack.signed (Par.Good.F_pos hP) (by simpa using Good.b_lt hP 1 one_pos) h
  refine IsPack.congr this fun t _ => ?_
  unfold sg1; split_ifs
  · push_cast; ring
  · rfl

/-- A dense row spread to step `k + 1`, signed with a last digit 1. (`k = 46`: `mulD`; `k = 45`: `spreadQ`.) -/
theorem Row.spread (hP : P.Good) {k : ℕ} (hk : P.c ≤ k) {y : ℕ} {Y : ℕ → ℤ} (h : Row P y Y) (hY : ∀ l < P.c, Sml P.su (Y l)) :
    IsPack ((k + 1) * P.F) (P.c + 1) ((y * rep (k * P.F) P.c &&& (2 ^ P.F - 1) * rep ((k + 1) * P.F) P.c) +
      (2 ^ ((k + 1) * P.F * P.c) - 2 ^ (P.su + 1) * rep ((k + 1) * P.F) P.c)) (sg1 P.c Y) := by
  have hF := Par.Good.F_pos hP
  have hc := Par.Good.c_pos hP
  have k0 : 0 < k := lt_of_lt_of_le hc hk
  have r := Row.range hP hY
  have h1 := IsPack.mul h (rep_pack (Nat.mul_pos k0 hF) P.c) hk k0
  have h2 := IsPack.pick (k := k + 1) (c := P.c) (s := 0) (m := P.F) hF (Nat.succ_pos k) h1
    (by
      intro i _; split_ifs with hi
      · rw [mul_one]; exact (r _ hi).1
      · exact le_rfl)
    (by
      intro i _; split_ifs with hi
      · rw [mul_one]; exact (r _ hi).2
      · positivity)
    (by
      obtain ⟨d, hd⟩ : ∃ d : ℕ, P.c = d + 1 := ⟨P.c - 1, by omega⟩
      rw [hd] at hk ⊢
      simp only [Nat.add_sub_cancel]
      nlinarith)
    (by omega)
    (by
      intro i _; rw [zero_add]; split_ifs with hi
      · rw [mul_one]; exact (r _ hi).2
      · positivity)
  rw [Nat.shiftRight_zero] at h2
  have h3 : IsPack ((k + 1) * P.F) P.c (y * rep (k * P.F) P.c &&& (2 ^ P.F - 1) * rep ((k + 1) * P.F) P.c) (fun l => Y l + 2 ^ (P.su + 1)) := by
    refine IsPack.congr h2 fun i hi => ?_
    have e : (k + 1) * i % k = i := by
      rw [add_mul, one_mul, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (lt_of_lt_of_le hi hk)
    simp only [e, if_pos hi, mul_one, pow_zero, Int.ediv_one]
  have h4 := IsPack.signed (Nat.mul_pos (Nat.succ_pos k) hF) (Good.b_lt hP (k + 1) (Nat.succ_pos k)) h3
  refine IsPack.congr h4 fun t _ => ?_
  unfold sg1; split_ifs
  · push_cast; ring
  · rfl

theorem mulD_eq (P : Par) (x y : ℕ) : mulD P.con x y =
    (((P.con.kpD + (x + P.con.topD) * ((y * P.con.r46 &&& P.con.m47) + P.con.topS)) >>> P.su) &&& P.con.m48D) % P.con.q47 := rfl

/-- **The product of two rows.** -/
theorem mulD_row (hP : P.Good) {x y : ℕ} {X Y : ℕ → ℤ} (hx : Row P x X) (hy : Row P y Y) (sX : ∀ l < P.c, Sml P.su (X l)) (sY : ∀ l < P.c, Sml P.su (Y l)) :
    Row P (mulD P.con x y) (fun l => mI P.su (X l) (Y l)) := by
  have hF := Par.Good.F_pos hP
  have hc := Par.Good.c_pos hP
  have c45 := hP.c_hi
  have hs := hP.su_lo
  have hsu := hP.su_hi
  have h1 := Row.signedD hP hx
  have h2 := Row.spread hP (k := 46) (by omega) hy sY
  norm_num only at h2
  rw [mulD_eq, Par.con_r46, Par.con_m47, Par.con_topS, Par.con_kpD, Par.con_m48D, Par.con_q47]
  have h3 := IsPack.mulc h1 h2 (by omega : P.c < 47)
  norm_num only at h3
  have h4 := (const_pack hF (48 * P.c + 1) (2 ^ (P.su + 1) * 2 ^ P.su + 2 ^ (P.su - 1))).add h3
  set d : ℕ → ℤ := fun t => ((2 ^ (P.su + 1) * 2 ^ P.su + 2 ^ (P.su - 1) : ℕ) : ℤ) + (if t % 47 ≤ P.c then sg1 P.c X (t % 47) * sg1 P.c Y (t / 47) else 0) with hd
  have pF := Good.pow_F hP
  have S1 : (2 : ℤ) ^ 24 ≤ 2 ^ P.su := pow_le_pow_right₀ (by norm_num) hs
  have half : (2 : ℤ) ^ P.su = 2 * 2 ^ (P.su - 1) := by rw [← pow_succ']; congr 1; omega
  have rng : ∀ t : ℕ, 0 ≤ d t ∧ d t < 4 * (2 ^ P.su * 2 ^ P.su) := by
    intro t
    have : |(if t % 47 ≤ P.c then sg1 P.c X (t % 47) * sg1 P.c Y (t / 47) else 0 : ℤ)| * 25 ≤ 36 * (2 ^ P.su * 2 ^ P.su) := by
      split_ifs
      · have := sml_mul (sg1_sml sX (t % 47)) (sg1_sml sY (t / 47)); linarith
      · simp
    simp only [hd]
    push_cast
    rw [pow_succ]
    obtain ⟨a, b⟩ := abs_le.1 (le_refl |(if t % 47 ≤ P.c then sg1 P.c X (t % 47) * sg1 P.c Y (t / 47) else 0 : ℤ)|)
    have q0 : (0 : ℤ) < 2 ^ (P.su - 1) := by positivity
    constructor
    · nlinarith
    · nlinarith
  have p4 : (4 : ℤ) * (2 ^ P.su * 2 ^ P.su) = 2 ^ (P.su + (P.su + 2)) := by rw [pow_add, pow_add]; ring
  have h5 := IsPack.pick (k := 48) (c := P.c) (s := P.su) (m := P.su + 2) hF (by norm_num) h4 (fun i _ => (rng i).1)
    (fun i _ => lt_of_lt_of_le (rng i).2 (by nlinarith)) (by omega) (by omega) (fun i _ => by rw [← p4]; exact (rng _).2)
  have S0 : (0 : ℤ) < 2 ^ P.su := by positivity
  have val : ∀ i < P.c, d (48 * i) / 2 ^ P.su = mI P.su (X i) (Y i) + 2 ^ (P.su + 1) := by
    intro i hi
    have e1 : 48 * i % 47 = i := by omega
    have e2 : 48 * i / 47 = i := by omega
    simp only [hd, e1, e2, if_pos hi.le, sg1, if_pos hi]
    unfold mI
    rw [← Int.add_mul_ediv_right _ _ S0.ne']
    congr 1; push_cast; ring
  have h6 := IsPack.compress (F := P.F) (c := P.c) (s := 47) hF h5 (fun i _ => Int.ediv_nonneg (rng _).1 S0.le)
    (fun i _ => lt_of_le_of_lt (Int.ediv_le_self _ (rng _).1) (lt_of_lt_of_le (rng _).2 (by nlinarith))) (by omega)
  exact IsPack.congr h6 val

theorem subMul_row (hP : P.Good) {x y : ℕ} {X Y : ℕ → ℤ} (hx : Row P x X) (hy : Row P y Y) (sX : ∀ l < P.c, Sml P.su (X l)) (sY : ∀ l < P.c, Sml P.su (Y l)) (C : ℕ) :
    Row P (subMul P.con C x y) (fun l => (C : ℤ) - mI P.su (X l) (Y l)) := by
  have m := mulD_row hP hx hy sX sY
  have e : subMul P.con C x y = (C + 2 ^ (P.su + 2)) * rep P.F P.c - mulD P.con x y := rfl
  rw [e]
  have h := (const_pack (Par.Good.F_pos hP) P.c (C + 2 ^ (P.su + 2))).sub m (by
    intro l hl
    have b := mI_bd hP.su_lo (sX l hl) (sY l hl)
    have b' := le_abs_self (mI P.su (X l) (Y l))
    push_cast; rw [pow_succ, pow_add]
    have : (0 : ℤ) ≤ C := Int.natCast_nonneg C
    have : (0 : ℤ) < 2 ^ P.su := by positivity
    linarith)
  refine IsPack.congr h fun l _ => ?_
  push_cast; rw [pow_succ, pow_add]; ring

theorem dblC_row (hP : P.Good) {x : ℕ} {X : ℕ → ℤ} (hx : Row P x X) (sX : ∀ l < P.c, Sml P.su (X l)) : Row P (dblC P.con x) (fun l => dcI P.su (X l)) := by
  have m := (mulD_row hP hx hx sX sX).smul 2
  have e : dblC P.con x = 7 * 2 ^ P.su * rep P.F P.c - 2 * mulD P.con x x := rfl
  rw [e]
  have h := (const_pack (Par.Good.F_pos hP) P.c (7 * 2 ^ P.su)).sub m (by
    intro l hl
    have b := mI_bd hP.su_lo (sX l hl) (sX l hl)
    have b' := le_abs_self (mI P.su (X l) (X l))
    push_cast; rw [pow_succ]
    linarith)
  refine IsPack.congr h fun l _ => ?_
  unfold dcI; push_cast; rw [pow_succ]; ring

theorem dblS_row (hP : P.Good) {x y : ℕ} {X Y : ℕ → ℤ} (hx : Row P x X) (hy : Row P y Y) (sX : ∀ l < P.c, Sml P.su (X l)) (sY : ∀ l < P.c, Sml P.su (Y l))
    (sZ : ∀ l < P.c, Sml P.su (dsI P.su (X l) (Y l))) : Row P (dblS P.con x y) (fun l => dsI P.su (X l) (Y l)) := by
  have m := (mulD_row hP hx hy sX sY).smul 2
  have e : dblS P.con x y = 2 * mulD P.con x y - 2 ^ (P.su + 1) * rep P.F P.c := rfl
  rw [e]
  have h := m.sub (const_pack (Par.Good.F_pos hP) P.c (2 ^ (P.su + 1))) (by
    intro l hl
    have b := sZ l hl
    unfold Sml dsI at b
    have b' := neg_abs_le (2 * mI P.su (X l) (Y l))
    push_cast; rw [pow_succ]
    have : (0 : ℤ) < 2 ^ P.su := by positivity
    linarith)
  refine IsPack.congr h fun l _ => ?_
  unfold dsI; push_cast; rw [pow_succ]; ring

/-- `Re (U² U)` -/
theorem cubC_row (hP : P.Good) {x y x' y' : ℕ} {X Y X' Y' : ℕ → ℤ} (h1 : Row P x X) (h2 : Row P y Y) (h3 : Row P x' X') (h4 : Row P y' Y')
    (s1 : ∀ l < P.c, Sml P.su (X l)) (s2 : ∀ l < P.c, Sml P.su (Y l)) (s3 : ∀ l < P.c, Sml P.su (X' l)) (s4 : ∀ l < P.c, Sml P.su (Y' l))
    (sZ : ∀ l < P.c, Sml P.su (mI P.su (X l) (Y l) - mI P.su (X' l) (Y' l))) :
    Row P (Nat.sub (Nat.add (mulD P.con x y) P.con.b1) (mulD P.con x' y')) (fun l => mI P.su (X l) (Y l) - mI P.su (X' l) (Y' l)) := by
  have h := ((mulD_row hP h1 h2 s1 s2).add (const_pack (Par.Good.F_pos hP) P.c (2 ^ (P.su + 1)))).sub (mulD_row hP h3 h4 s3 s4) (by
    intro l hl
    have b := sZ l hl
    unfold Sml at b
    have b' := neg_abs_le (mI P.su (X l) (Y l) - mI P.su (X' l) (Y' l))
    push_cast; rw [pow_succ]
    have : (0 : ℤ) < 2 ^ P.su := by positivity
    linarith)
  refine IsPack.congr h fun l _ => ?_
  push_cast; ring

/-- `Im (U² U)` -/
theorem cubS_row (hP : P.Good) {x y x' y' : ℕ} {X Y X' Y' : ℕ → ℤ} (h1 : Row P x X) (h2 : Row P y Y) (h3 : Row P x' X') (h4 : Row P y' Y')
    (s1 : ∀ l < P.c, Sml P.su (X l)) (s2 : ∀ l < P.c, Sml P.su (Y l)) (s3 : ∀ l < P.c, Sml P.su (X' l)) (s4 : ∀ l < P.c, Sml P.su (Y' l))
    (sZ : ∀ l < P.c, Sml P.su (mI P.su (X l) (Y l) + mI P.su (X' l) (Y' l))) :
    Row P (Nat.sub (Nat.add (mulD P.con x y) (mulD P.con x' y')) P.con.b1) (fun l => mI P.su (X l) (Y l) + mI P.su (X' l) (Y' l)) := by
  have h := ((mulD_row hP h1 h2 s1 s2).add (mulD_row hP h3 h4 s3 s4)).sub (const_pack (Par.Good.F_pos hP) P.c (2 ^ (P.su + 1))) (by
    intro l hl
    have b := sZ l hl
    unfold Sml at b
    have b' := neg_abs_le (mI P.su (X l) (Y l) + mI P.su (X' l) (Y' l))
    push_cast; rw [pow_succ]
    have : (0 : ℤ) < 2 ^ P.su := by positivity
    linarith)
  refine IsPack.congr h fun l _ => ?_
  push_cast; ring

theorem horner_row (hP : P.Good) {t last : ℕ} {T : ℕ → ℤ} {v : ℤ} (ht : Row P t T) (sT : ∀ l < P.c, Sml P.su (T l)) (hl : Row P last (fun _ => v)) (cs : List ℕ)
    (hc : ∀ k ≤ cs.length, ∀ l < P.c, Sml P.su (hornerI P.su (T l) (cs.drop k) v)) :
    Row P (horner P.con t cs last) (fun l => hornerI P.su (T l) cs v) := by
  induction cs with
  | nil => exact hl
  | cons C cs ih =>
    have i := ih (fun k hk l hl' => by simpa using hc (k + 1) (by simpa using hk) l hl')
    exact subMul_row hP ht i sT (fun l hl' => by simpa using hc 1 (by simp) l hl') C

/-- The rows and coefficients that `powers` uses. -/
structure RowsOK (P : Par) (cs sn : List ℕ) (cl sl one zero : ℕ) (cv sv : ℤ) (M : ℕ) : Prop where
  coef : CoefOK P.su cs sn cv sv M
  cl : Row P cl (fun _ => cv)
  sl : Row P sl (fun _ => sv)
  one : Row P one (fun _ => 2 ^ P.su)
  zero : Row P zero (fun _ => 0)

/-- **All powers of `U`.** -/
theorem powers_row (hP : P.Good) {cs sn : List ℕ} {cl sl one zero : ℕ} {cv sv : ℤ} {M : ℕ} (h : RowsOK P cs sn cl sl one zero cv sv M) {w : ℕ} {W : ℕ → ℤ}
    (hw : Row P w W) (hW : ∀ l < P.c, |(W l : ℝ) / 2 ^ P.su| ≤ 907 / 1000) :
    ∀ k < 5, Row P ((powers P.con cs sn cl sl one zero w).re.getD k 0) (fun l => (powI P.su cs sn cv sv (W l) k).1) ∧
      Row P ((powers P.con cs sn cl sl one zero w).im.getD k 0) (fun l => (powI P.su cs sn cv sv (W l) k).2) := by
  have hs := hP.su_lo
  have co := h.coef
  have sw := fun l hl => (w_sml hs (hW l hl)).1
  have sT := fun l hl => (w_sml hs (hW l hl)).2
  have ht := mulD_row hP hw hw sw sw
  have c0 : Row P (horner P.con (mulD P.con w w) cs cl) (fun l => (lev P.su cs sn cv sv (W l) 0).1) :=
    horner_row hP ht sT h.cl cs fun k hk l hl => horner_sml aC_anti aC_nonneg aC_le hs (hW l hl) cs co.cs' co.cl' hk
  have g0 : Row P (horner P.con (mulD P.con w w) sn sl) (fun l => hornerI P.su (mI P.su (W l) (W l)) sn sv) :=
    horner_row hP ht sT h.sl sn fun k hk l hl => horner_sml aS_anti aS_nonneg aS_le hs (hW l hl) sn co.sn' co.sl' hk
  have s0 : Row P (mulD P.con w (horner P.con (mulD P.con w w) sn sl)) (fun l => (lev P.su cs sn cv sv (W l) 0).2) :=
    mulD_row hP hw g0 sw fun l hl => by simpa using horner_sml aS_anti aS_nonneg aS_le hs (hW l hl) sn co.sn' co.sl' (Nat.zero_le _)
  have step : ∀ {x y k : ℕ}, k < 5 → Row P x (fun l => (lev P.su cs sn cv sv (W l) k).1) → Row P y (fun l => (lev P.su cs sn cv sv (W l) k).2) →
      Row P (dblC P.con y) (fun l => (lev P.su cs sn cv sv (W l) (k + 1)).1) ∧ Row P (dblS P.con y x) (fun l => (lev P.su cs sn cv sv (W l) (k + 1)).2) := by
    intro x y k hk hx hy
    exact ⟨dblC_row hP hy fun l hl => (lev_sml co (hW l hl) hk.le).2,
      dblS_row hP hy hx (fun l hl => (lev_sml co (hW l hl) hk.le).2) (fun l hl => (lev_sml co (hW l hl) hk.le).1) fun l hl => (lev_sml co (hW l hl) (k := k + 1) hk).2⟩
  obtain ⟨c1, s1⟩ := step (by norm_num) c0 s0
  obtain ⟨c2, s2⟩ := step (by norm_num) c1 s1
  obtain ⟨c3, s3⟩ := step (by norm_num) c2 s2
  obtain ⟨c4, s4⟩ := step (by norm_num) c3 s3
  obtain ⟨c5, s5⟩ := step (by norm_num) c4 s4
  have b3 := fun l hl => lev_sml co (hW l hl) (k := 3) (by norm_num)
  have b4 := fun l hl => lev_sml co (hW l hl) (k := 4) (by norm_num)
  have b6 := fun l hl => pow_sml co (hW l hl) (k := 3) (by norm_num)
  intro k hk
  interval_cases k
  · exact ⟨h.one, h.zero⟩
  · exact ⟨c3, s3⟩
  · exact ⟨c4, s4⟩
  · exact ⟨cubC_row hP c4 c3 s4 s3 (fun l hl => (b4 l hl).1) (fun l hl => (b3 l hl).1) (fun l hl => (b4 l hl).2) (fun l hl => (b3 l hl).2) fun l hl => (b6 l hl).1,
      cubS_row hP c4 s3 s4 c3 (fun l hl => (b4 l hl).1) (fun l hl => (b3 l hl).2) (fun l hl => (b4 l hl).2) (fun l hl => (b3 l hl).1) fun l hl => (b6 l hl).2⟩
  · exact ⟨c5, s5⟩

end

end E99Hoop.PairCert.Tab
