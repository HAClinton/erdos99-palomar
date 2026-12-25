module

public import E99Hoop.Cert.EPack

@[expose] public section

/-!
# One chunk of `E`, the chunks of `w`, and the lists of `eTable` (push PAIRCERT, helper C)

`eChunk_row`: the digits of `U^p(θ + 120°)·U^(±q)(θ)`, cut to the scale `2^se`. `wChunks_row`: the digits of `w`. `eTable_getD`: which chunk stands where.
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace E99Hoop.PairCert.Tab

/-- From scale `2^(2 su)` to `2^se`, rounded. -/
def mE (P : Par) (z : ℤ) : ℤ := (z + 2 ^ (2 * P.su - P.se - 1)) / 2 ^ (2 * P.su - P.se)

section

variable {P : Par}

/-- The cut of a sum of products with the constant `kpE`. -/
theorem cut_core (hP : P.Good) {N : ℕ} {g : ℕ → ℤ} (h : IsPack P.F (47 * P.c + 1) N (fun t => ((2 ^ (2 * P.su + 1) + 2 ^ (2 * P.su - P.se - 1) : ℕ) : ℤ) + g t))
    (hg : ∀ t < 47 * P.c + 1, 2 * |g t| ≤ 3 * (2 ^ P.su * 2 ^ P.su)) : IsPack (47 * P.F) P.c (cutE P.con N) (fun l => mE P (g (47 * l)) + 2 ^ (P.se + 1)) := by
  have hF := Par.Good.F_pos hP
  have hc := Par.Good.c_pos hP
  have hs := hP.su_lo
  have h1 := hP.su_hi
  have h2 := hP.se_hi
  have pF := Good.pow_F hP
  have q0 : (0 : ℤ) < 2 ^ (2 * P.su - P.se) := by positivity
  have q1 : (0 : ℤ) < 2 ^ (2 * P.su - P.se - 1) := by positivity
  have q2 : 4 * (2 : ℤ) ^ (2 * P.su - P.se - 1) ≤ 2 ^ P.su * 2 ^ P.su := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
    have := hP.se_lo
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have e1 : (2 : ℤ) ^ (2 * P.su + 1) = 2 * (2 ^ P.su * 2 ^ P.su) := by rw [two_mul, pow_succ, pow_add]; ring
  have e2 : (2 : ℤ) ^ (2 * P.su - P.se + (P.se + 2)) = 4 * (2 ^ P.su * 2 ^ P.su) := by
    rw [show 2 * P.su - P.se + (P.se + 2) = P.su + P.su + 2 by omega, pow_add, pow_add]; ring
  have rng : ∀ t < 47 * P.c + 1, 0 ≤ ((2 ^ (2 * P.su + 1) + 2 ^ (2 * P.su - P.se - 1) : ℕ) : ℤ) + g t ∧
      ((2 ^ (2 * P.su + 1) + 2 ^ (2 * P.su - P.se - 1) : ℕ) : ℤ) + g t < 4 * (2 ^ P.su * 2 ^ P.su) := by
    intro t ht
    have b := hg t ht
    obtain ⟨a1, a2⟩ := abs_le.1 (le_refl |g t|)
    have S0 : (0 : ℤ) < 2 ^ P.su * 2 ^ P.su := by positivity
    push_cast; rw [e1]
    constructor <;> linarith
  have S0 : (0 : ℤ) < 2 ^ P.su * 2 ^ P.su := by positivity
  have h5 := IsPack.pick (k := 47) (c := P.c) (s := 2 * P.su - P.se) (m := P.se + 2) hF (by norm_num) h (fun i hi => (rng i hi).1)
    (fun i hi => lt_of_lt_of_le (rng i hi).2 (by linarith)) (by omega) (by omega) (fun i hi => by rw [e2]; exact (rng _ (by omega)).2)
  have e : cutE P.con N = (N >>> (2 * P.su - P.se)) &&& ((2 ^ (P.se + 2) - 1) * rep (47 * P.F) P.c) := rfl
  rw [e]
  refine IsPack.congr h5 fun i _ => ?_
  unfold mE
  rw [← Int.add_mul_ediv_right _ _ q0.ne']
  congr 1
  push_cast
  rw [show (2 : ℤ) ^ (P.se + 1) * 2 ^ (2 * P.su - P.se) = 2 ^ (2 * P.su + 1) by rw [← pow_add]; congr 1; omega]
  ring

/-- The square of the norm is at most `1.25·2^(2 su)`. -/
def Nrm (su : ℕ) (x y : ℤ) : Prop := 4 * (x ^ 2 + y ^ 2) ≤ 5 * (2 ^ su * 2 ^ su)

theorem nrm_one {su : ℕ} (hs : 24 ≤ su) : Nrm su 1 1 := by
  unfold Nrm
  have : (2 : ℤ) ^ 24 ≤ 2 ^ su := pow_le_pow_right₀ (by norm_num) hs
  nlinarith

theorem nrm_sg1 {su c : ℕ} (hs : 24 ≤ su) {X Y : ℕ → ℤ} (h : ∀ l < c, Nrm su (X l) (Y l)) (t : ℕ) : Nrm su (sg1 c X t) (sg1 c Y t) := by
  unfold sg1; split_ifs with ht
  · exact h t ht
  · exact nrm_one hs

theorem nrm_add {su : ℕ} {a b c d : ℤ} (h : Nrm su a b) (h' : Nrm su c d) : 2 * |a * c + b * d| ≤ 3 * (2 ^ su * 2 ^ su) := by
  unfold Nrm at h h'
  have p : (0 : ℤ) < 2 ^ su * 2 ^ su := by positivity
  rcases abs_cases (a * c + b * d) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
  · nlinarith [sq_nonneg (a - c), sq_nonneg (b - d)]
  · nlinarith [sq_nonneg (a + c), sq_nonneg (b + d)]

theorem nrm_swap {su : ℕ} {a b : ℤ} (h : Nrm su a b) : Nrm su b a := by unfold Nrm at h ⊢; linarith
theorem nrm_neg {su : ℕ} {a b : ℤ} (h : Nrm su a b) : Nrm su a (-b) := by unfold Nrm at h ⊢; rw [neg_sq]; exact h

/-- The digits of a product of a dense row and a row with step 46. -/
def pr (c : ℕ) (U V : ℕ → ℤ) (t : ℕ) : ℤ := if t % 46 ≤ c then U (t % 46) * V (t / 46) else 0

theorem pr_diag {c i : ℕ} (hc : c ≤ 45) (hi : i < c) (X Y : ℕ → ℤ) : pr c (sg1 c X) (sg1 c Y) (47 * i) = X i * Y i := by
  have e1 : 47 * i % 46 = i := by omega
  have e2 : 47 * i / 46 = i := by omega
  simp only [pr, e1, e2, if_pos hi.le, sg1, if_pos hi]

theorem pr_pack (hP : P.Good) {x y : ℕ} {U V : ℕ → ℤ} (h1 : IsPack P.F (P.c + 1) x U) (h2 : IsPack (46 * P.F) (P.c + 1) y V) :
    IsPack P.F (47 * P.c + 1) (x * y) (pr P.c U V) := by
  have c45 := hP.c_hi
  have h3 := IsPack.mulc h1 h2 (by omega : P.c < 46)
  norm_num only at h3
  exact h3

theorem cut_add (hP : P.Good) {x1 x2 y1 y2 : ℕ} {X1 X2 Y1 Y2 : ℕ → ℤ} (h1 : IsPack P.F (P.c + 1) x1 (sg1 P.c X1)) (h2 : IsPack P.F (P.c + 1) x2 (sg1 P.c X2))
    (k1 : IsPack (46 * P.F) (P.c + 1) y1 (sg1 P.c Y1)) (k2 : IsPack (46 * P.F) (P.c + 1) y2 (sg1 P.c Y2)) (nX : ∀ l < P.c, Nrm P.su (X1 l) (X2 l))
    (nY : ∀ l < P.c, Nrm P.su (Y1 l) (Y2 l)) :
    IsPack (47 * P.F) P.c (cutE P.con (Nat.add (Nat.add P.con.kpE (Nat.mul x1 y1)) (Nat.mul x2 y2))) (fun l => mE P (X1 l * Y1 l + X2 l * Y2 l) + 2 ^ (P.se + 1)) := by
  have hF := Par.Good.F_pos hP
  have h := ((const_pack hF (47 * P.c + 1) (2 ^ (2 * P.su + 1) + 2 ^ (2 * P.su - P.se - 1))).add (pr_pack hP h1 k1)).add (pr_pack hP h2 k2)
  have := cut_core hP (N := P.con.kpE + x1 * y1 + x2 * y2) (g := fun t => pr P.c (sg1 P.c X1) (sg1 P.c Y1) t + pr P.c (sg1 P.c X2) (sg1 P.c Y2) t)
    (IsPack.congr h fun t _ => by ring)
    (by
      intro t _
      have b := nrm_add (nrm_sg1 hP.su_lo nX (t % 46)) (nrm_sg1 hP.su_lo nY (t / 46))
      simp only [pr]; split_ifs
      · exact b
      · simp)
  exact IsPack.congr this fun l hl => by simp only [pr_diag hP.c_hi hl]

theorem cut_sub (hP : P.Good) {x1 x2 y1 y2 : ℕ} {X1 X2 Y1 Y2 : ℕ → ℤ} (h1 : IsPack P.F (P.c + 1) x1 (sg1 P.c X1)) (h2 : IsPack P.F (P.c + 1) x2 (sg1 P.c X2))
    (k1 : IsPack (46 * P.F) (P.c + 1) y1 (sg1 P.c Y1)) (k2 : IsPack (46 * P.F) (P.c + 1) y2 (sg1 P.c Y2)) (nX : ∀ l < P.c, Nrm P.su (X1 l) (X2 l))
    (nY : ∀ l < P.c, Nrm P.su (Y1 l) (Y2 l)) :
    IsPack (47 * P.F) P.c (cutE P.con (Nat.sub (Nat.add P.con.kpE (Nat.mul x1 y1)) (Nat.mul x2 y2))) (fun l => mE P (X1 l * Y1 l - X2 l * Y2 l) + 2 ^ (P.se + 1)) := by
  have hF := Par.Good.F_pos hP
  have bd : ∀ t : ℕ, 2 * |pr P.c (sg1 P.c X1) (sg1 P.c Y1) t - pr P.c (sg1 P.c X2) (sg1 P.c Y2) t| ≤ 3 * (2 ^ P.su * 2 ^ P.su) := by
    intro t
    have b := nrm_add (nrm_sg1 hP.su_lo nX (t % 46)) (nrm_neg (nrm_sg1 hP.su_lo nY (t / 46)))
    rw [mul_neg, ← sub_eq_add_neg] at b
    simp only [pr]; split_ifs
    · exact b
    · simp
  have h := ((const_pack hF (47 * P.c + 1) (2 ^ (2 * P.su + 1) + 2 ^ (2 * P.su - P.se - 1))).add (pr_pack hP h1 k1)).sub (pr_pack hP h2 k2) (by
    intro t _
    have b := bd t
    obtain ⟨a1, -⟩ := abs_le.1 (le_refl |pr P.c (sg1 P.c X1) (sg1 P.c Y1) t - pr P.c (sg1 P.c X2) (sg1 P.c Y2) t|)
    have e1 : (2 : ℤ) ^ (2 * P.su + 1) = 2 * (2 ^ P.su * 2 ^ P.su) := by rw [two_mul, pow_succ, pow_add]; ring
    have q1 : (0 : ℤ) < 2 ^ (2 * P.su - P.se - 1) := by positivity
    have S0 : (0 : ℤ) < 2 ^ P.su * 2 ^ P.su := by positivity
    push_cast; rw [e1]; linarith)
  have := cut_core hP (N := P.con.kpE + x1 * y1 - x2 * y2) (g := fun t => pr P.c (sg1 P.c X1) (sg1 P.c Y1) t - pr P.c (sg1 P.c X2) (sg1 P.c Y2) t)
    (IsPack.congr h fun t _ => by ring) (fun t _ => bd t)
  exact IsPack.congr this fun l hl => by simp only [pr_diag hP.c_hi hl]

theorem spreadQ_row (hP : P.Good) {y : ℕ} {Y : ℕ → ℤ} (h : Row P y Y) (hY : ∀ l < P.c, Sml P.su (Y l)) : IsPack (46 * P.F) (P.c + 1) (spreadQ P.con y) (sg1 P.c Y) := by
  have c45 := hP.c_hi
  have h2 := Row.spread hP (k := 45) c45 h hY
  norm_num only at h2
  have e : spreadQ P.con y = (y * P.con.r45 &&& P.con.m46) + P.con.topQ := rfl
  rw [e, Par.con_r45, Par.con_m46, Par.con_topQ]
  exact h2

/-- The digits of one wave from the digits `x` of `U^p` and `y` of `U^q`. -/
def eD (P : Par) (w : Wave) (x y : ℤ × ℤ) : ℤ × ℤ := (mE P (x.1 * y.1 - w.sg * (x.2 * y.2)), mE P (x.2 * y.1 + w.sg * (x.1 * y.2)))

theorem eChunk_row (hP : P.Good) (w : Wave) {xr xi yr yi : ℕ} {X Y : ℕ → ℤ × ℤ} (h1 : Row P xr (fun l => (X l).1)) (h2 : Row P xi (fun l => (X l).2))
    (k1 : Row P yr (fun l => (Y l).1)) (k2 : Row P yi (fun l => (Y l).2)) (sY : ∀ l < P.c, Sml P.su (Y l).1 ∧ Sml P.su (Y l).2)
    (nX : ∀ l < P.c, Nrm P.su (X l).1 (X l).2) (nY : ∀ l < P.c, Nrm P.su (Y l).1 (Y l).2) :
    IsPack (47 * P.F) P.c (eChunk P.con w.up (Nat.add xr P.con.topD) (Nat.add xi P.con.topD) (spreadQ P.con yr) (spreadQ P.con yi)).re (fun l => (eD P w (X l) (Y l)).1 + 2 ^ (P.se + 1)) ∧
      IsPack (47 * P.F) P.c (eChunk P.con w.up (Nat.add xr P.con.topD) (Nat.add xi P.con.topD) (spreadQ P.con yr) (spreadQ P.con yi)).im (fun l => (eD P w (X l) (Y l)).2 + 2 ^ (P.se + 1)) := by
  have a1 := Row.signedD hP h1
  have a2 := Row.signedD hP h2
  have b1 := spreadQ_row hP k1 fun l hl => (sY l hl).1
  have b2 := spreadQ_row hP k2 fun l hl => (sY l hl).2
  have nX' := fun l hl => nrm_swap (nX l hl)
  have nY' := fun l hl => nrm_swap (nY l hl)
  obtain ⟨q, up⟩ := w
  cases up
  · refine ⟨IsPack.congr (cut_add hP a1 a2 b1 b2 nX nY) fun l _ => ?_, IsPack.congr (cut_sub hP a2 a1 b1 b2 nX' nY) fun l _ => ?_⟩
    · simp only [eD, Wave.sg]; norm_num
    · simp only [eD, Wave.sg]; norm_num [sub_eq_add_neg]
  · refine ⟨IsPack.congr (cut_sub hP a1 a2 b1 b2 nX nY) fun l _ => ?_, IsPack.congr (cut_add hP a2 a1 b1 b2 nX' nY) fun l _ => ?_⟩
    · simp only [eD, Wave.sg]; norm_num
    · simp only [eD, Wave.sg]; norm_num

/- ### The digits of `w` -/

/-- The digit of `w` from the digits `f`, `g` of `sin θ_j`, `cos θ_j`. -/
def wD (P : Par) (x1 x2 : ℕ) (f g : ℕ → ℤ) (j : ℕ) : ℤ := (x1 * f j + x2 * g j + 2 ^ (P.su + 1 - 1)) / 2 ^ (P.su + 1)

theorem wChunks_eq (P : Par) (sinT cosT x1 x2 : ℕ) : wChunks P.con sinT cosT x1 x2 = (List.range' 0 P.nc).map fun z : ℕ =>
    ((((P.con.kU + (x1 * sinT + x2 * cosT) - (x1 + x2) * 2 ^ P.su * rep P.F P.n) >>> (P.su + 1)) &&& P.con.mU) >>> (P.F * P.c * z)) &&& (2 ^ (P.F * P.c) - 1) := by
  rw [← iota_eq, ← mapL_eq]; rfl

theorem wChunks_length (P : Par) (sinT cosT x1 x2 : ℕ) : (wChunks P.con sinT cosT x1 x2).length = P.nc := by rw [wChunks_eq]; simp

theorem wChunks_row (hP : P.Good) {sinT cosT x1 x2 : ℕ} {f g : ℕ → ℤ} (hf : IsPack P.F P.n sinT (fun j => f j + 2 ^ P.su)) (hg : IsPack P.F P.n cosT (fun j => g j + 2 ^ P.su))
    (hb : ∀ j < P.n, |(x1 : ℤ) * f j + x2 * g j| ≤ 3 * (2 ^ P.su * 2 ^ P.su)) {z : ℕ} (hz : z < P.nc) :
    Row P ((wChunks P.con sinT cosT x1 x2).getD z 0) (fun l => wD P x1 x2 f g (P.c * z + l)) := by
  have hF := Par.Good.F_pos hP
  have hs := hP.su_lo
  have h1 := hP.su_hi
  have pF := Good.pow_F hP
  have S1 : (2 : ℤ) ^ 24 ≤ 2 ^ P.su := pow_le_pow_right₀ (by norm_num) hs
  have a := ((const_pack hF P.n (2 ^ (P.su + 1) * 2 ^ (P.su + 1) + 2 ^ P.su)).add ((hf.smul x1).add (hg.smul x2))).sub (const_pack hF P.n ((x1 + x2) * 2 ^ P.su)) (by
    intro j hj
    have := neg_le_of_abs_le (hb j hj)
    push_cast; rw [pow_succ]
    nlinarith)
  have a' : IsPack P.F P.n (P.con.kU + (x1 * sinT + x2 * cosT) - (x1 + x2) * 2 ^ P.su * rep P.F P.n)
      (fun j => 4 * (2 ^ P.su * 2 ^ P.su) + 2 ^ P.su + (x1 * f j + x2 * g j)) := by
    refine IsPack.congr a fun j _ => ?_
    push_cast; rw [pow_succ]; ring
  have rng : ∀ j < P.n, 0 ≤ 4 * (2 ^ P.su * 2 ^ P.su) + 2 ^ P.su + ((x1 : ℤ) * f j + x2 * g j) ∧
      4 * (2 ^ P.su * 2 ^ P.su) + 2 ^ P.su + ((x1 : ℤ) * f j + x2 * g j) < 8 * (2 ^ P.su * 2 ^ P.su) := by
    intro j hj
    obtain ⟨b1, b2⟩ := abs_le.1 (hb j hj)
    constructor <;> nlinarith
  have e8 : (2 : ℤ) ^ (P.su + 1 + (P.su + 2)) = 8 * (2 ^ P.su * 2 ^ P.su) := by rw [pow_add, pow_add, pow_add]; ring
  have b := IsPack.mask (s := P.su + 1) (m := P.su + 2) hF a' (fun j hj => (rng j hj).1) (fun j hj => lt_of_lt_of_le (rng j hj).2 pF) (by omega)
    (fun j hj => by rw [e8]; exact (rng j hj).2)
  have q0 : (0 : ℤ) < 2 ^ (P.su + 1) := by positivity
  have b' : IsPack P.F (P.c * P.nc) (((P.con.kU + (x1 * sinT + x2 * cosT) - (x1 + x2) * 2 ^ P.su * rep P.F P.n) >>> (P.su + 1)) &&& P.con.mU)
      (fun j => wD P x1 x2 f g j + 2 ^ (P.su + 1)) := by
    refine IsPack.congr b fun j _ => ?_
    unfold wD
    rw [← Int.add_mul_ediv_right _ _ q0.ne']
    congr 1
    rw [Nat.add_sub_cancel, pow_succ]; ring
  have rng' : ∀ j < P.c * P.nc, 0 ≤ wD P x1 x2 f g j + 2 ^ (P.su + 1) ∧ wD P x1 x2 f g j + 2 ^ (P.su + 1) < 2 ^ P.F := by
    intro j hj
    have e : wD P x1 x2 f g j + 2 ^ (P.su + 1) = (4 * (2 ^ P.su * 2 ^ P.su) + 2 ^ P.su + ((x1 : ℤ) * f j + x2 * g j)) / 2 ^ (P.su + 1) := by
      unfold wD
      rw [← Int.add_mul_ediv_right _ _ q0.ne']
      congr 1
      rw [Nat.add_sub_cancel, pow_succ]; ring
    rw [e]
    exact ⟨Int.ediv_nonneg (rng j hj).1 q0.le, lt_of_le_of_lt (Int.ediv_le_self _ (rng j hj).1) (lt_of_lt_of_le (rng j hj).2 pF)⟩
  have c := IsPack.chunk b' (fun j hj => (rng' j hj).1) (fun j hj => (rng' j hj).2) hz
  rw [wChunks_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' (by simpa using hz)]
  unfold Row
  simpa using c

end

/- ### Lists -/

theorem getD_map' {α β : Type} (f : α → β) (l : List α) {i : ℕ} (hi : i < l.length) (d : β) (e : α) : (l.map f).getD i d = f (l.getD i e) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl

theorem getD_zipWith' {α β γ : Type} (f : α → β → γ) (l : List α) (m : List β) {i : ℕ} (hl : i < l.length) (hm : i < m.length) (d : γ) (e : α) (e' : β) :
    (List.zipWith f l m).getD i d = f (l.getD i e) (m.getD i e') := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hm]

theorem eTable_eq (K : Con) (groups : List (List Wave)) (pw : List Pw) : eTable K groups pw =
    List.zipWith (fun (p : ℕ) (g : List Wave) => g.map fun w : Wave => List.zipWith (fun (a : Pr) (y : Pw) => eChunk K w.up a.re a.im (y.re.getD w.q 0) (y.im.getD w.q 0))
      ((rotL pw K.nc3).map fun y : Pw => Pr.mk (Nat.add (y.re.getD p 0) K.topD) (Nat.add (y.im.getD p 0) K.topD))
      (pw.map fun y : Pw => Pw.mk (y.re.map (spreadQ K)) (y.im.map (spreadQ K)))) (List.range' 0 5) groups := by
  unfold eTable
  simp only [mapL_eq, zipL_eq, nthL_eq, iota_eq]

theorem rotL_length {α : Type} (l : List α) (q : ℕ) (hq : q ≤ l.length) : (rotL l q).length = l.length := by
  rw [rotL_eq, List.length_append, List.length_drop, List.length_take]; omega

/-- Lengths of the table. -/
theorem eTable_length (K : Con) (groups : List (List Wave)) (pw : List Pw) (h5 : groups.length = 5) (hq : K.nc3 ≤ pw.length) : (eTable K groups pw).length = 5 ∧
    ∀ p < 5, ((eTable K groups pw).getD p []).length = (groups.getD p []).length ∧
      ∀ i < (groups.getD p []).length, (((eTable K groups pw).getD p []).getD i []).length = pw.length := by
  rw [eTable_eq]
  refine ⟨by simp [h5], fun p hp => ?_⟩
  rw [getD_zipWith' _ _ _ (by simpa using hp) (by omega) [] 0 []]
  refine ⟨by simp, fun i hi => ?_⟩
  rw [getD_map' _ _ hi [] ⟨0, true⟩]
  simp [rotL_length _ _ hq]

/-- The chunk `z` of the wave `i` of the group `p`. -/
theorem eTable_getD (K : Con) (groups : List (List Wave)) (pw : List Pw) (h5 : groups.length = 5) (hq : K.nc3 ≤ pw.length) (hl : ∀ y ∈ pw, y.re.length = 5 ∧ y.im.length = 5)
    {p i z : ℕ} (hp : p < 5) (hi : i < (groups.getD p []).length) (hz : z < pw.length) (hw : ((groups.getD p []).getD i ⟨0, true⟩).q < 5) (d : Pw) :
    (((eTable K groups pw).getD p []).getD i []).getD z ⟨0, 0⟩ = eChunk K ((groups.getD p []).getD i ⟨0, true⟩).up
      (Nat.add ((pw.getD ((z + K.nc3) % pw.length) d).re.getD p 0) K.topD) (Nat.add ((pw.getD ((z + K.nc3) % pw.length) d).im.getD p 0) K.topD)
      (spreadQ K ((pw.getD z d).re.getD ((groups.getD p []).getD i ⟨0, true⟩).q 0)) (spreadQ K ((pw.getD z d).im.getD ((groups.getD p []).getD i ⟨0, true⟩).q 0)) := by
  have hm : pw.getD z d ∈ pw := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz]; exact List.getElem_mem hz
  rw [eTable_eq, getD_zipWith' _ _ _ (by simpa using hp) (by omega) [] 0 [], getD_map' _ _ hi [] ⟨0, true⟩,
    getD_zipWith' _ _ _ (by simpa [rotL_length _ _ hq] using hz) (by simpa using hz) (⟨0, 0⟩ : Pr) (⟨0, 0⟩ : Pr) (⟨[], []⟩ : Pw),
    getD_map' _ _ (by rwa [rotL_length _ _ hq]) (⟨0, 0⟩ : Pr) d, getD_map' _ _ hz (⟨[], []⟩ : Pw) d,getD_rotL d pw K.nc3 z hq hz]
  have e : (List.range' 0 5).getD p 0 = p := by interval_cases p <;> rfl
  rw [e]
  dsimp only
  rw [getD_map' _ _ (by rw [(hl _ hm).1]; exact hw) 0 0, getD_map' _ _ (by rw [(hl _ hm).2]; exact hw) 0 0]

end E99Hoop.PairCert.Tab
