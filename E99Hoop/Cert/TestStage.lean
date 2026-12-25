module

public import E99Hoop.Cert.TestRows

@[expose] public section

/-!
# Stage 2: from the digits of `X` to the six tests (push PAIRCERT, helper A)

`TestStage` of `Spec.lean` as it stands lacks one hypothesis: `|ct|, |sn| ≤ tt` alone allows `|V|` up to `30·2^sx tt²`, more than the bias `k0 = 16·2^sx tt²`, and a
negative top digit cuts the whole difference to 0, which passes every test. `TestStageR` has the one more hypothesis `TrigSq` (`ct² + sn² ≤ (16/15) tt²`), which follows from
`TrigOK` with `eT ≤ 1` (`trigSq_of_OK`). `testStageR : TestStageR`.
-/

open Real

set_option autoImplicit false

namespace E99Hoop.PairCert

/-- `ct² + sn² ≤ (16/15)·tt²`. -/
def TrigSq (P : Par) (ct sn : ℕ → ℤ) : Prop := ∀ j : ℕ, 15 * (ct j ^ 2 + sn j ^ 2) ≤ 16 * (P.tt : ℤ) ^ 2

theorem trigSq_of_OK {P : Par} (hP : P.Good) {ct sn : ℕ → ℤ} {eT : ℝ} (h : TrigOK P ct sn eT) (he : eT ≤ 1) : TrigSq P ct sn := by
  intro j
  obtain ⟨h1, h2⟩ := h j
  have ht : (1024 : ℝ) ≤ P.tt := by exact_mod_cast hP.tt_lo
  have hcs := Real.cos_sq_add_sin_sq (2 * π * j / 48)
  set C := Real.cos (2 * π * j / 48)
  set S := Real.sin (2 * π * j / 48)
  obtain ⟨a1, a2⟩ := abs_le.1 (h1.trans he)
  obtain ⟨b1, b2⟩ := abs_le.1 (h2.trans he)
  set T : ℝ := (P.tt : ℝ)
  set u := (ct j : ℝ) - T * C
  set v := (sn j : ℝ) - T * S
  have e1 : (ct j : ℝ) = T * C + u := by ring
  have e2 : (sn j : ℝ) = T * S + v := by ring
  have hu : u ^ 2 ≤ 1 := by nlinarith
  have hv : v ^ 2 ≤ 1 := by nlinarith
  have key : (15 : ℝ) * ((ct j : ℝ) ^ 2 + (sn j : ℝ) ^ 2) ≤ 16 * T ^ 2 := by
    have hTT : (T * C) ^ 2 + (T * S) ^ 2 = T ^ 2 := by rw [mul_pow, mul_pow, ← mul_add, hcs, mul_one]
    rw [e1, e2]
    -- `(a + u)² ≤ (31/30) a² + 31 u²`
    have m1 : (T * C + u) ^ 2 ≤ 31 / 30 * (T * C) ^ 2 + 31 * u ^ 2 := by nlinarith [sq_nonneg (T * C - 30 * u)]
    have m2 : (T * S + v) ^ 2 ≤ 31 / 30 * (T * S) ^ 2 + 31 * v ^ 2 := by nlinarith [sq_nonneg (T * S - 30 * v)]
    nlinarith
  have key' : (15 : ℝ) * ((ct j : ℝ) ^ 2 + (sn j : ℝ) ^ 2) ≤ 16 * (P.tt : ℝ) ^ 2 := key
  exact_mod_cast key'

/-- `TestStage` with the hypothesis `TrigSq` added after `TrigBd`; everything else word for word. -/
def TestStageR : Prop :=
  ∀ (P : Par) (groups : List (List Wave)) (tr : Trig) (ct sn : ℕ → ℤ) (xs : List XRow) (c : List (List (List Tr))) (X : ℕ → ℕ → ℕ → ℤ × ℤ) (t : ℕ),
    P.Good → groups.length = 5 → (∀ g ∈ groups, ∀ w ∈ g, w.q < 5) → (∀ g ∈ groups, g.length ≤ 9) → TrigHolds P tr ct sn → TrigBd P ct sn → TrigSq P ct sn → t ≤ 2 * P.k0 →
    XTabHolds P groups c X → XBd P groups X → (∀ xr ∈ xs, ∃ x : ℕ, XHolds P xr ct sn x) →
    (fun Y : List Pr => allL (testX P.con t (Nat.add P.con.topA (Nat.mul t P.con.rA)) (Nat.add P.con.topA (Nat.mul (Nat.mul 6 t) P.con.rA))
        (Nat.mul P.con.tt (sumL (mapL Pr.re Y))) (Nat.mul P.con.tt (sumL (mapL Pr.im Y))) Y) xs) (zipL (groupY P.con tr) groups c) = true →
    ∀ xr ∈ xs, ∀ x : ℕ, XHolds P xr ct sn x → ∀ y < 48, ∀ j < P.n, ∀ σ : ℤ, σ = 1 ∨ σ = -1 →
      Six ((t : ℤ) - P.k0) (Vint groups ct sn X σ x y j) (Vint groups ct sn X σ x y ((j + 1) % P.n)) (Vint groups ct sn X σ x y ((j + 2) % P.n))
        (Vint groups ct sn X σ x y ((j + 3) % P.n))

/- ### Bounds -/

section

variable {P : Par} {groups : List (List Wave)} {ct sn : ℕ → ℤ} {X : ℕ → ℕ → ℕ → ℤ × ℤ}

theorem sg_abs (w : Wave) : w.sg = 1 ∨ w.sg = -1 := by unfold Wave.sg; split <;> simp

theorem Y_bd (hP : P.Good) (hB : TrigBd P ct sn) (hX : XBd P groups X) {p : ℕ} (hp : p < 5) (y : ℕ) {j : ℕ} (hj : j < P.n) :
    |(Yint groups ct sn X p y j).1| < P.kY ∧ |(Yint groups ct sn X p y j).2| < P.kY := by
  have h1 := hX j hj
  have h2 : ∑ i ∈ Finset.range (waveNum groups p), (|(X p i j).1| + |(X p i j).2|) ≤ 15 * 2 ^ P.sx :=
    le_trans (Finset.single_le_sum (f := fun p => ∑ i ∈ Finset.range (waveNum groups p), (|(X p i j).1| + |(X p i j).2|))
      (fun p _ => Finset.sum_nonneg fun i _ => by positivity) (Finset.mem_range.2 hp)) h1
  have ht : (0 : ℤ) < P.tt := by have := hP.tt_lo; exact_mod_cast (by omega : 0 < P.tt)
  have hk : (P.kY : ℤ) = 16 * 2 ^ P.sx * P.tt := by unfold Par.kY; push_cast; rw [pow_add]; ring
  have h3 : (∑ i ∈ Finset.range (waveNum groups p), (|(X p i j).1| + |(X p i j).2|)) * P.tt < P.kY := by
    rw [hk]
    have : (0 : ℤ) < 2 ^ P.sx := by positivity
    nlinarith
  have term : ∀ (a b c d s : ℤ), (s = 1 ∨ s = -1) → |c| ≤ P.tt → |d| ≤ P.tt → |a * c + s * b * d| ≤ (|a| + |b|) * P.tt := fun a b c d s hs hc hd => by
    have e : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    calc |a * c + s * b * d| ≤ |a * c| + |s * b * d| := abs_add_le _ _
      _ = |a| * |c| + |b| * |d| := by rw [abs_mul, abs_mul, abs_mul, e, one_mul]
      _ ≤ |a| * P.tt + |b| * P.tt := add_le_add (mul_le_mul_of_nonneg_left hc (abs_nonneg _)) (mul_le_mul_of_nonneg_left hd (abs_nonneg _))
      _ = _ := by ring
  unfold Yint
  dsimp only
  constructor
  · refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans ?_) h3
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have := term (X p i j).1 (X p i j).2 (ct (((groups.getD p []).getD i ⟨0, true⟩).q * y)) (sn (((groups.getD p []).getD i ⟨0, true⟩).q * y))
      (-((groups.getD p []).getD i ⟨0, true⟩).sg) (by rcases sg_abs ((groups.getD p []).getD i ⟨0, true⟩) with h | h <;> rw [h] <;> simp) (hB _).1 (hB _).2
    rwa [neg_mul, neg_mul, ← sub_eq_add_neg] at this
  · refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans ?_) h3
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have := term (X p i j).2 (X p i j).1 (ct (((groups.getD p []).getD i ⟨0, true⟩).q * y)) (sn (((groups.getD p []).getD i ⟨0, true⟩).q * y))
      ((groups.getD p []).getD i ⟨0, true⟩).sg (sg_abs _) (hB _).1 (hB _).2
    rwa [add_comm (|(X p i j).2|)] at this

/-- `15|a c' …| ≤ 16 tt²·|a|`. -/
theorem trig_term {T c s c' s' a e : ℤ} (h : 15 * (c ^ 2 + s ^ 2) ≤ 16 * T ^ 2) (h' : 15 * (c' ^ 2 + s' ^ 2) ≤ 16 * T ^ 2) (he : e = 1 ∨ e = -1) :
    15 * |a * (c * c' + e * (s * s'))| ≤ 16 * T ^ 2 * |a| := by
  have k : 15 * |c * c' + e * (s * s')| ≤ 16 * T ^ 2 := by
    rw [← abs_of_nonneg (show (0 : ℤ) ≤ 15 by norm_num), ← abs_mul]
    rcases he with rfl | rfl <;> refine abs_le.2 ⟨?_, ?_⟩ <;>
      nlinarith [sq_nonneg (c - c'), sq_nonneg (c + c'), sq_nonneg (s - s'), sq_nonneg (s + s')]
  rw [abs_mul]
  nlinarith [mul_le_mul_of_nonneg_left k (abs_nonneg a)]

theorem V_bd (hB : TrigSq P ct sn) (hX : XBd P groups X) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (x y : ℕ) {j : ℕ} (hj : j < P.n) :
    |Vint groups ct sn X σ x y j| ≤ P.k0 := by
  have hk : (P.k0 : ℤ) = 16 * 2 ^ P.sx * (P.tt : ℤ) ^ 2 := by unfold Par.k0; push_cast; rw [pow_add]; ring
  have h1 := hX j hj
  have key : 15 * |Vint groups ct sn X σ x y j| ≤
      16 * (P.tt : ℤ) ^ 2 * ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range (waveNum groups p), (|(X p i j).1| + |(X p i j).2|) := by
    unfold Vint
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    unfold Yint
    dsimp only
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    set w := (groups.getD p []).getD i ⟨0, true⟩
    set a := (X p i j).1
    set b := (X p i j).2
    have e1 : -(σ * w.sg) = 1 ∨ -(σ * w.sg) = -1 := by rcases hσ with h | h <;> rcases sg_abs w with h' | h' <;> rw [h, h'] <;> simp
    have t1 := trig_term (a := a) (hB (w.q * y)) (hB (p * x)) e1
    have e2 : σ * w.sg = 1 ∨ σ * w.sg = -1 := by rcases hσ with h | h <;> rcases sg_abs w with h' | h' <;> rw [h, h'] <;> simp
    have t2 := trig_term (T := P.tt) (c := ct (w.q * y)) (s := sn (w.q * y)) (c' := sn (p * x)) (s' := ct (p * x)) (a := b) (hB (w.q * y))
      (by have := hB (p * x); linarith) e2
    have sq : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    have e3 : (a * ct (w.q * y) - w.sg * b * sn (w.q * y)) * ct (p * x) - σ * (b * ct (w.q * y) + w.sg * a * sn (w.q * y)) * sn (p * x) =
        a * (ct (w.q * y) * ct (p * x) + -(σ * w.sg) * (sn (w.q * y) * sn (p * x))) +
          -(σ * (b * (ct (w.q * y) * sn (p * x) + σ * w.sg * (sn (w.q * y) * ct (p * x))))) := by
      linear_combination (w.sg * b * sn (w.q * y) * ct (p * x)) * sq
    have aσ : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> simp
    have t3 := abs_add_le (a * (ct (w.q * y) * ct (p * x) + -(σ * w.sg) * (sn (w.q * y) * sn (p * x))))
      (-(σ * (b * (ct (w.q * y) * sn (p * x) + σ * w.sg * (sn (w.q * y) * ct (p * x))))))
    rw [abs_neg, abs_mul σ, aσ, one_mul] at t3
    rw [e3]
    linarith
  rw [hk]
  have : 0 ≤ 16 * (P.tt : ℤ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 this]

end

/- ### The two rows of values -/

def wMinus (P : Par) (C S ka kb Wr Wi : ℕ) : ℕ :=
  (C + S + (P.con.k0 + 10 * (P.con.kY * P.con.tt) - (ka + kb)) * P.con.rA) - (Wr + Wi + (ka + kb - (P.con.k0 + 10 * (P.con.kY * P.con.tt))) * P.con.rA)
def wPlus (P : Par) (C S ka kb Wr Wi : ℕ) : ℕ := (C + Wi + (P.con.k0 + kb - ka) * P.con.rA) - (S + Wr + (ka - (P.con.k0 + kb)) * P.con.rA)

theorem testX_eq (P : Par) (t t1 t6 Wr Wi : ℕ) (Y : List Pr) (x : XRow) : testX P.con t t1 t6 Wr Wi Y x =
    @Bool.rec (fun _ => Bool) false
      (test P.con t t1 t6 (wMinus P (sumL (zipL (fun (a : ℕ) (y : Pr) => a * y.re) x.a Y)) (sumL (zipL (fun (b : ℕ) (y : Pr) => b * y.im) x.b Y))
        (P.con.kY * sumL x.a) (P.con.kY * sumL x.b) Wr Wi))
      (test P.con t t1 t6 (wPlus P (sumL (zipL (fun (a : ℕ) (y : Pr) => a * y.re) x.a Y)) (sumL (zipL (fun (b : ℕ) (y : Pr) => b * y.im) x.b Y))
        (P.con.kY * sumL x.a) (P.con.kY * sumL x.b) Wr Wi)) := rfl

theorem rec_and {a b : Bool} (h : @Bool.rec (fun _ => Bool) false b a = true) : a = true ∧ b = true := by
  cases a <;> simp_all

theorem w_pack {P : Par} (hP : P.Good) {N : ℕ} (hN : N = 48 * (P.n + 3)) {C S ka kb Wr Wi : ℕ} (y1 y2 : ℕ → ℕ → ℤ) (al be : ℕ → ℤ)
    (hC : IsPack P.F N C (fun D => ∑ p ∈ Finset.range 5, (P.tt + al p) * (y1 p D + P.kY)))
    (hS : IsPack P.F N S (fun D => ∑ p ∈ Finset.range 5, (P.tt + be p) * (y2 p D + P.kY)))
    (hr : IsPack P.F N Wr (fun D => P.tt * ∑ p ∈ Finset.range 5, (y1 p D + P.kY)))
    (hi : IsPack P.F N Wi (fun D => P.tt * ∑ p ∈ Finset.range 5, (y2 p D + P.kY)))
    (ha : (ka : ℤ) = P.kY * ∑ p ∈ Finset.range 5, (P.tt + al p)) (hb : (kb : ℤ) = P.kY * ∑ p ∈ Finset.range 5, (P.tt + be p)) :
    ((∀ D < N, 0 ≤ ∑ p ∈ Finset.range 5, (y1 p D * al p - 1 * y2 p D * be p) + P.k0) →
      IsPack P.F N (wPlus P C S ka kb Wr Wi) (fun D => ∑ p ∈ Finset.range 5, (y1 p D * al p - 1 * y2 p D * be p) + P.k0)) ∧
    ((∀ D < N, 0 ≤ ∑ p ∈ Finset.range 5, (y1 p D * al p - -1 * y2 p D * be p) + P.k0) →
      IsPack P.F N (wMinus P C S ka kb Wr Wi) (fun D => ∑ p ∈ Finset.range 5, (y1 p D * al p - -1 * y2 p D * be p) + P.k0)) := by
  have hF := hP.F_pos
  unfold wPlus wMinus
  rw [P.con_rA, P.con_k0, P.con_kY, P.con_tt, ← hN]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hC hS hr hi ha hb ⊢
  constructor
  · intro h0
    obtain ⟨d, hd⟩ : ∃ d, P.k0 + kb - ka = d := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e, ka - (P.k0 + kb) = e := ⟨_, rfl⟩
    have hde : (d : ℤ) - e = P.k0 + kb - ka := by omega
    rw [ha, hb] at hde
    rw [hd, he]
    have q := ((hC.add hi).add (const_pack hF N d)).sub ((hS.add hr).add (const_pack hF N e)) fun D hD => by
      have := h0 D hD
      linear_combination this - hde
    exact q.congr fun D _ => by linear_combination hde
  · intro h0
    obtain ⟨d, hd⟩ : ∃ d, P.k0 + 10 * (P.kY * P.tt) - (ka + kb) = d := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e, ka + kb - (P.k0 + 10 * (P.kY * P.tt)) = e := ⟨_, rfl⟩
    have hde : (d : ℤ) - e = P.k0 + 10 * (P.kY * P.tt) - (ka + kb) := by
      obtain ⟨m, hm⟩ : ∃ m, P.kY * P.tt = m := ⟨_, rfl⟩
      rw [hm] at hd he
      have : (P.kY : ℤ) * P.tt = m := by exact_mod_cast hm
      rw [this]
      omega
    rw [ha, hb] at hde
    rw [hd, he]
    have q := ((hC.add hS).add (const_pack hF N d)).sub ((hr.add hi).add (const_pack hF N e)) fun D hD => by
      have := h0 D hD
      linear_combination this - hde
    exact q.congr fun D _ => by linear_combination hde

/-- **Stage 2.** -/
theorem testStageR : TestStageR := by
  intro P groups tr ct sn xs c X t hP hg hq _ hT hB hB2 ht hX hXB _ h xr hxr x hx y hy j hj σ hσ
  have hn := hP.n_pos
  obtain ⟨la, lb, hx⟩ := hx
  have hcl := hX.1
  set Y := zipL (groupY P.con tr) groups c with hYdef
  have eY : Y = List.zipWith (groupY P.con tr) groups c := zipL_eq _ _ _
  have lY : Y.length = 5 := by rw [eY]; simp [hg, hcl]
  have h' : allL (testX P.con t (P.con.topA + t * P.con.rA) (P.con.topA + 6 * t * P.con.rA) (P.con.tt * sumL (mapL Pr.re Y)) (P.con.tt * sumL (mapL Pr.im Y)) Y) xs = true := h
  rw [allL_eq, List.all_eq_true] at h'
  have h2 := h' xr hxr
  rw [testX_eq] at h2
  obtain ⟨tp, tm⟩ := rec_and h2
  have py : ∀ p < 5, IsPack P.F (48 * (P.n + 3)) (Y.getD p ⟨0, 0⟩).re (fun D => (Yint groups ct sn X p (D % 48) (D / 48 % P.n)).1 + P.kY) ∧
      IsPack P.F (48 * (P.n + 3)) (Y.getD p ⟨0, 0⟩).im (fun D => (Yint groups ct sn X p (D % 48) (D / 48 % P.n)).2 + P.kY) := fun p hp => by
    rw [eY, getD_zipWith' _ _ _ p [] [] _ (by omega) (by omega)]
    exact groupY_pack hP hT hX hq hg hp fun y _ j hj => Y_bd hP hB hXB hp y hj
  have hC : IsPack P.F (48 * (P.n + 3)) (sumL (zipL (fun (a : ℕ) (y : Pr) => a * y.re) xr.a Y))
      (fun D => ∑ p ∈ Finset.range 5, (P.tt + ct (p * x)) * ((Yint groups ct sn X p (D % 48) (D / 48 % P.n)).1 + P.kY)) := by
    refine sum_pack (x := fun p => xr.a.getD p 0 * (Y.getD p ⟨0, 0⟩).re) ?_ fun p hp => ?_
    · rw [sumL_eq, zipL_eq, sum_cast, List.length_zipWith, la, lY, Nat.min_self]
      exact Finset.sum_congr rfl fun p hp => by
        have := Finset.mem_range.1 hp
        rw [getD_zipWith' _ _ _ p 0 ⟨0, 0⟩ _ (by omega) (by omega)]
    · have := (py p hp).1.smul (xr.a.getD p 0)
      rwa [(hx p hp).1] at this
  have hS : IsPack P.F (48 * (P.n + 3)) (sumL (zipL (fun (b : ℕ) (y : Pr) => b * y.im) xr.b Y))
      (fun D => ∑ p ∈ Finset.range 5, (P.tt + sn (p * x)) * ((Yint groups ct sn X p (D % 48) (D / 48 % P.n)).2 + P.kY)) := by
    refine sum_pack (x := fun p => xr.b.getD p 0 * (Y.getD p ⟨0, 0⟩).im) ?_ fun p hp => ?_
    · rw [sumL_eq, zipL_eq, sum_cast, List.length_zipWith, lb, lY, Nat.min_self]
      exact Finset.sum_congr rfl fun p hp => by
        have := Finset.mem_range.1 hp
        rw [getD_zipWith' _ _ _ p 0 ⟨0, 0⟩ _ (by omega) (by omega)]
    · have := (py p hp).2.smul (xr.b.getD p 0)
      rwa [(hx p hp).2] at this
  have hWr : IsPack P.F (48 * (P.n + 3)) (P.con.tt * sumL (mapL Pr.re Y))
      (fun D => P.tt * ∑ p ∈ Finset.range 5, ((Yint groups ct sn X p (D % 48) (D / 48 % P.n)).1 + P.kY)) := by
    refine (sum_pack (x := fun p => (Y.getD p ⟨0, 0⟩).re) ?_ fun p hp => (py p hp).1).smul P.tt
    rw [sumL_eq, mapL_eq, sum_cast, List.length_map, lY]
    exact Finset.sum_congr rfl fun p hp => by rw [getD_map' _ _ p ⟨0, 0⟩ _ (by have := Finset.mem_range.1 hp; omega)]
  have hWi : IsPack P.F (48 * (P.n + 3)) (P.con.tt * sumL (mapL Pr.im Y))
      (fun D => P.tt * ∑ p ∈ Finset.range 5, ((Yint groups ct sn X p (D % 48) (D / 48 % P.n)).2 + P.kY)) := by
    refine (sum_pack (x := fun p => (Y.getD p ⟨0, 0⟩).im) ?_ fun p hp => (py p hp).2).smul P.tt
    rw [sumL_eq, mapL_eq, sum_cast, List.length_map, lY]
    exact Finset.sum_congr rfl fun p hp => by rw [getD_map' _ _ p ⟨0, 0⟩ _ (by have := Finset.mem_range.1 hp; omega)]
  have ha : ((P.con.kY * sumL xr.a : ℕ) : ℤ) = P.kY * ∑ p ∈ Finset.range 5, (P.tt + ct (p * x)) := by
    rw [Nat.cast_mul, sumL_eq, sum_cast, la, P.con_kY]
    congr 1
    exact Finset.sum_congr rfl fun p hp => (hx p (Finset.mem_range.1 hp)).1
  have hb : ((P.con.kY * sumL xr.b : ℕ) : ℤ) = P.kY * ∑ p ∈ Finset.range 5, (P.tt + sn (p * x)) := by
    rw [Nat.cast_mul, sumL_eq, sum_cast, lb, P.con_kY]
    congr 1
    exact Finset.sum_congr rfl fun p hp => (hx p (Finset.mem_range.1 hp)).2
  obtain ⟨wp, wm⟩ := w_pack hP rfl (fun p D => (Yint groups ct sn X p (D % 48) (D / 48 % P.n)).1) (fun p D => (Yint groups ct sn X p (D % 48) (D / 48 % P.n)).2)
    (fun p => ct (p * x)) (fun p => sn (p * x)) hC hS hWr hWi ha hb
  have nn : ∀ σ : ℤ, σ = 1 ∨ σ = -1 → ∀ D : ℕ, 0 ≤ Vint groups ct sn X σ x (D % 48) (D / 48 % P.n) + P.k0 := fun σ hσ D => by
    have := (abs_le.1 (V_bd (P := P) hB2 hXB hσ x (D % 48) (Nat.mod_lt (D / 48) hn))).1
    linarith
  rcases hσ with rfl | rfl
  · exact test_six hP (Vint groups ct sn X 1 x) (wp fun D _ => nn 1 (Or.inl rfl) D) (fun y _ j hj => V_bd hB2 hXB (Or.inl rfl) x y hj) ht tp y hy j hj
  · exact test_six hP (Vint groups ct sn X (-1) x) (wm fun D _ => nn (-1) (Or.inr rfl) D) (fun y _ j hj => V_bd hB2 hXB (Or.inr rfl) x y hj) ht tm y hy j hj

end E99Hoop.PairCert
