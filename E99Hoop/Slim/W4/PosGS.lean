module

public import E99Hoop.Slim.W4.PackG

@[expose] public section

/-!
# The test `posG` is right

* `Ge n x G w lo hi`: `x` is `G` above the blocks with the values `w j y`, each between `lo` and `hi`; sums, multiples, differences;
* `okN_lt`: the check of the top bits; `xOKN_lt`: the 24 positions `x`;
* **`posG_sound`**: if `posG n gs Z a θ` says true, then `Vint … x y j + 32312·a ≤ θ` at every position `(x, y)` and turn `j`, for every pack `Z` whose turns hold the digits
  of the waves side by side (digit `2 w + im` at the bit `1024 j + 32 (2 w + im)`, bias `2^22`, digits from `-2^22` to `2^22 - 1`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

namespace E99Hoop.Slim.W4

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 (lenL slot0 part)
open E99Hoop.Slim.S02.Lev

private theorem andB_iff {a b : Bool} : andB a b = true ↔ a = true ∧ b = true := LPack.and_iff
private theorem allL_mem {α : Type} (f : α → Bool) (l : List α) (h : allL f l = true) : ∀ x ∈ l, f x = true := by
  rw [allL_eq] at h; exact List.all_eq_true.1 h

/- ### 1. The terms of a group -/

theorem fN_c (k : ℕ) (b : Bool) (q y : ℕ) : (fN ⟨k, true, b, q⟩ y).z = if b then -ctv (q * y) else ctv (q * y) := by
  cases b
  · exact cosF_z q y
  · show (negS (cosF q y)).z = _; rw [negS_z, cosF_z]; rfl
theorem fN_s (k : ℕ) (b : Bool) (q y : ℕ) : (fN ⟨k, false, b, q⟩ y).z = if b then -snv (q * y) else snv (q * y) := by
  cases b
  · exact (sinF_z false q y).trans (by simp)
  · show (negS (sinF false q y)).z = _; rw [negS_z, sinF_z]; simp
theorem fN_abs (t : Tn) (y : ℕ) : |(fN t y).z| = (((if t.cs then cosF t.q y else sinF false t.q y) : SI).v : ℤ) := by
  obtain ⟨k, cs, b, q⟩ := t
  cases b <;> cases cs
  · exact SIabs _
  · exact SIabs _
  · show |(negS _).z| = _; rw [negS_z, abs_neg]; exact SIabs _
  · show |(negS _).z| = _; rw [negS_z, abs_neg]; exact SIabs _

theorem tNG_F (φ : Tn → ℤ) : ∀ (g : List PairCert.Wave) (s : ℕ), ((tNG false g s).map φ).sum = gsum (fun s w => φ ⟨2 * s, true, false, w.q⟩ + φ ⟨2 * s + 1, false, w.up, w.q⟩) g s
  | [], _ => rfl
  | w :: g, s => by
    have e : tNG false (w :: g) s = Tn.mk (2 * s) true false w.q :: Tn.mk (2 * s + 1) false w.up w.q :: tNG false g (s + 1) := rfl
    rw [e, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, tNG_F φ g (s + 1), gsum]
    ring
theorem tNG_T (φ : Tn → ℤ) : ∀ (g : List PairCert.Wave) (s : ℕ), ((tNG true g s).map φ).sum = gsum (fun s w => φ ⟨2 * s + 1, true, false, w.q⟩ + φ ⟨2 * s, false, notB w.up, w.q⟩) g s
  | [], _ => rfl
  | w :: g, s => by
    have e : tNG true (w :: g) s = Tn.mk (2 * s + 1) true false w.q :: Tn.mk (2 * s) false (notB w.up) w.q :: tNG true g (s + 1) := rfl
    rw [e, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, tNG_T φ g (s + 1), gsum]
    ring

theorem tNG_mem (im : Bool) : ∀ (g : List PairCert.Wave) (s : ℕ), ∀ t ∈ tNG im g s, t.k < 2 * (s + g.length) ∧ ∃ w ∈ g, t.q = w.q
  | [], s, t, ht => by simp [tNG] at ht
  | w :: g, s, t, ht => by
    have e : tNG im (w :: g) s = tNW im w s (tNG im g (s + 1)) := rfl
    rw [e] at ht
    have hr := tNG_mem im g (s + 1) t
    have hh : t ∈ tNG im g (s + 1) → t.k < 2 * (s + (w :: g).length) ∧ ∃ w' ∈ w :: g, t.q = w'.q := fun h => by
      obtain ⟨h1, w', h2, h3⟩ := hr h
      exact ⟨by simp only [List.length_cons]; omega, w', List.mem_cons_of_mem _ h2, h3⟩
    cases im
    · have ht' : t = Tn.mk (2 * s) true false w.q ∨ t = Tn.mk (2 * s + 1) false w.up w.q ∨ t ∈ tNG false g (s + 1) := by simpa [tNW] using ht
      rcases ht' with h | h | h
      · rw [h]; exact ⟨by show 2 * s < _; simp only [List.length_cons]; omega, w, List.mem_cons_self, rfl⟩
      · rw [h]; exact ⟨by show 2 * s + 1 < _; simp only [List.length_cons]; omega, w, List.mem_cons_self, rfl⟩
      · exact hh h
    · have ht' : t = Tn.mk (2 * s + 1) true false w.q ∨ t = Tn.mk (2 * s) false (notB w.up) w.q ∨ t ∈ tNG true g (s + 1) := by simpa [tNW] using ht
      rcases ht' with h | h | h
      · rw [h]; exact ⟨by show 2 * s + 1 < _; simp only [List.length_cons]; omega, w, List.mem_cons_self, rfl⟩
      · rw [h]; exact ⟨by show 2 * s < _; simp only [List.length_cons]; omega, w, List.mem_cons_self, rfl⟩
      · exact hh h
theorem tNG_len (im : Bool) : ∀ (g : List PairCert.Wave) (s : ℕ), (tNG im g s).length = 2 * g.length
  | [], _ => rfl
  | w :: g, s => by
    have e : tNG im (w :: g) s = tNW im w s (tNG im g (s + 1)) := rfl
    have h := tNG_len im g (s + 1)
    rw [e]
    cases im <;> simp [tNW, h] <;> ring

/-- The scalars of a row at the position `y` together, as `rowsN` counts them. -/
theorem tNG_abs (im : Bool) (y : ℕ) (g : List PairCert.Wave) (s : ℕ) : ((tNG im g s).map fun t => |(fN t y).z|).sum =
    ((sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q y).v (sinF false w.q y).v) g) : ℕ) : ℤ) := by
  have h : ((tNG im g s).map fun t => |(fN t y).z|).sum = gsum (fun _ w => ((cosF w.q y).v : ℤ) + (sinF false w.q y).v) g s := by
    cases im
    · rw [tNG_F]
      congr 1; funext _ w
      simp only [fN_abs, if_true, Bool.false_eq_true, if_false]
    · rw [tNG_T]
      congr 1; funext _ w
      simp only [fN_abs, if_true, Bool.false_eq_true, if_false]
  rw [h]
  clear h
  induction g generalizing s with
  | nil => rfl
  | cons w g ih =>
    rw [gsum, ih (s + 1)]
    show _ = ((Nat.add (Nat.add (cosF w.q y).v (sinF false w.q y).v) (sumL (mapL _ g)) : ℕ) : ℤ)
    rw [Nat.add_eq, Nat.add_eq, Nat.cast_add, Nat.cast_add]

/- ### 2. Numbers above blocks -/

/-- `x = G·2^(1024 n) + Σ w j y·2^(1024 j + 42 y)`, every `w j y` between `lo` and `hi`. -/
structure Ge (n x : ℕ) (G : ℤ) (w : ℕ → ℕ → ℤ) (lo hi : ℤ) : Prop where
  val : (x : ℤ) = G * 2 ^ (1024 * n) + pn n w
  bd : ∀ j < n, ∀ y < 24, lo ≤ w j y ∧ w j y ≤ hi

variable {n x x' : ℕ} {G G' lo hi lo' hi' : ℤ} {w w' : ℕ → ℕ → ℤ}

theorem Ge.mono (h : Ge n x G w lo hi) (hG : G = G') (h1 : lo' ≤ lo) (h2 : hi ≤ hi') (hw : ∀ j < n, ∀ y < 24, w j y = w' j y) : Ge n x G' w' lo' hi' :=
  ⟨by rw [h.val, hG, pn_congr hw], fun j hj y hy => by rw [← hw j hj y hy]; exact ⟨h1.trans (h.bd j hj y hy).1, (h.bd j hj y hy).2.trans h2⟩⟩
theorem Ge.add (h : Ge n x G w lo hi) (h' : Ge n x' G' w' lo' hi') : Ge n (Nat.add x x') (G + G') (fun j y => w j y + w' j y) (lo + lo') (hi + hi') :=
  ⟨by rw [pn_add, Nat.add_eq, Nat.cast_add, h.val, h'.val]; ring,
    fun j hj y hy => ⟨add_le_add (h.bd j hj y hy).1 (h'.bd j hj y hy).1, add_le_add (h.bd j hj y hy).2 (h'.bd j hj y hy).2⟩⟩
theorem Ge.mul (a : ℕ) (h : Ge n x G w lo hi) : Ge n (Nat.mul a x) (a * G) (fun j y => a * w j y) (a * lo) (a * hi) :=
  ⟨by rw [pn_smul, Nat.mul_eq, Nat.cast_mul, h.val]; ring,
    fun j hj y hy => ⟨mul_le_mul_of_nonneg_left (h.bd j hj y hy).1 (by positivity), mul_le_mul_of_nonneg_left (h.bd j hj y hy).2 (by positivity)⟩⟩

theorem Ge.abs (h : Ge n x G w lo hi) (h1 : -2 ^ 42 < lo) (h2 : hi < 2 ^ 42) : |pn n w| < 2 ^ (1024 * n) :=
  abs_pn fun j hj y hy => abs_lt.2 ⟨h1.trans_le (h.bd j hj y hy).1, (h.bd j hj y hy).2.trans_lt h2⟩

theorem Ge.sub (h : Ge n x G w lo hi) (h' : Ge n x' G' w' lo' hi') (hc : G' + 2 ≤ G ∧ -2 ^ 42 < lo ∧ hi < 2 ^ 42 ∧ -2 ^ 42 < lo' ∧ hi' < 2 ^ 42) :
    Ge n (Nat.sub x x') (G - G') (fun j y => w j y - w' j y) (lo - hi') (hi - lo') := by
  obtain ⟨hG, a1, a2, b1, b2⟩ := hc
  have h1 := abs_lt.1 (h.abs a1 a2)
  have h2 := abs_lt.1 (h'.abs b1 b2)
  have hU : (0 : ℤ) < 2 ^ (1024 * n) := by positivity
  have hle : x' ≤ x := by
    have : (x' : ℤ) ≤ x := by rw [h.val, h'.val]; nlinarith [mul_le_mul_of_nonneg_right hG hU.le]
    exact_mod_cast this
  exact ⟨by rw [pn_sub, Nat.sub_eq, Nat.cast_sub hle, h.val, h'.val]; ring,
    fun j hj y hy => ⟨sub_le_sub (h.bd j hj y hy).1 (h'.bd j hj y hy).2, sub_le_sub (h.bd j hj y hy).2 (h'.bd j hj y hy).1⟩⟩

/-- **The check of the top bits.** -/
theorem okN_lt (h : Ge n x G w lo hi) (h0 : 0 ≤ lo) (h1 : hi < 2 ^ 42) (ok : okN (cmOf n) x = true) : ∀ j < n, ∀ y < 24, w j y < 2 ^ 41 := by
  have e0 : x &&& (cmOf n).tp = 0 := Nat.eq_of_beq_eq_true ok
  have htp : (cmOf n).tp = 2 ^ 41 * rep 42 24 * rep 1024 n := by
    show Nat.mul 2199023255552 (Nat.mul (repS 42 24) (repS 1024 n)) = _
    rw [repS_eq, repS_eq]
    show 2199023255552 * (rep 42 24 * rep 1024 n) = _
    rw [mul_assoc, show (2 : ℕ) ^ 41 = 2199023255552 by norm_num]
  have hw : ∀ j < n, ∀ y < 24, 0 ≤ w j y ∧ w j y < 2 ^ 42 := fun j hj y hy => ⟨h0.trans (h.bd j hj y hy).1, (h.bd j hj y hy).2.trans_lt h1⟩
  have hb0 : ∀ j < n, 0 ≤ pz 42 24 (w j) := fun j hj => Finset.sum_nonneg fun y hy => mul_nonneg (hw j hj y (Finset.mem_range.1 hy)).1 (by positivity)
  have hb1 : ∀ j < n, pz 42 24 (w j) < 2 ^ 1024 := fun j hj => by
    have h2 := abs_block fun y hy => abs_lt.2 ⟨by linarith [(hw j hj y hy).1], (hw j hj y hy).2⟩
    have h3 : (2 : ℤ) ^ 1008 ≤ 2 ^ 1024 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith [(abs_le.1 h2).2]
  have hp0 : 0 ≤ pn n w := Finset.sum_nonneg fun j hj => mul_nonneg (hb0 j (Finset.mem_range.1 hj)) (by positivity)
  have hp1 : pn n w < 2 ^ (1024 * n) := (abs_lt.1 (h.abs (by linarith) h1)).2
  have hP : IsPack 1024 n (x % 2 ^ (1024 * n)) (fun j => pz 42 24 (w j)) := by
    show ((x % 2 ^ (1024 * n) : ℕ) : ℤ) = pn n w
    rw [Int.natCast_mod, Nat.cast_pow, Nat.cast_ofNat, h.val, add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hp0 hp1]
  intro j hj y hy
  by_contra hcon
  have hcon : 2 ^ 41 ≤ w j y := not_lt.1 hcon
  have b1 : (1024 * j + (42 * y + 41)) / 1024 = j := by omega
  have b2 : (1024 * j + (42 * y + 41)) % 1024 = 42 * y + 41 := by omega
  have c1 : (42 * y + 41) / 42 = y := by omega
  have c2 : (42 * y + 41) % 42 = 41 := by omega
  have hbn : 1024 * j + (42 * y + 41) < 1024 * n := by omega
  have hpj : IsPack 42 24 (pz 42 24 (w j)).toNat (w j) := Int.toNat_of_nonneg (hb0 j hj)
  have t1 : (x % 2 ^ (1024 * n)).testBit (1024 * j + (42 * y + 41)) = true := by
    rw [hP.testBit (by norm_num) hb0 hb1, b1, b2, hpj.testBit (by norm_num) (fun i hi => (hw j hj i hi).1) (fun i hi => (hw j hj i hi).2), c1, c2]
    have hn1 : 2 ^ 41 ≤ (w j y).toNat := by
      have : ((2 ^ 41 : ℕ) : ℤ) ≤ ((w j y).toNat : ℤ) := by rw [Int.toNat_of_nonneg (hw j hj y hy).1]; exact_mod_cast hcon
      exact_mod_cast this
    have hn2 : (w j y).toNat < 2 ^ (41 + 1) := IsPack.toNat_lt (hw j hj y hy).2
    simp only [hj, hy, decide_true, Bool.true_and]
    exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hn1 hn2
  have t2 : x.testBit (1024 * j + (42 * y + 41)) = true := by
    rw [Nat.testBit_mod_two_pow] at t1
    simpa [hbn] using t1
  have t3 : (2 ^ 41 * rep 42 24 * rep 1024 n).testBit (1024 * j + (42 * y + 41)) = true := by
    have hc : 2 ^ 41 * rep 42 24 < 2 ^ 1024 := by decide +kernel
    rw [(const_pack (w := 1024) (by norm_num) n (2 ^ 41 * rep 42 24)).testBit (by norm_num) (fun _ _ => Int.natCast_nonneg _) (fun _ _ => by exact_mod_cast hc), b1, b2,
      Int.toNat_natCast, (const_pack (w := 42) (by norm_num) 24 (2 ^ 41)).testBit (by norm_num) (fun _ _ => by positivity) (fun _ _ => by norm_num), c1, c2]
    simp only [hj, hy, decide_true, Bool.true_and]
    exact Nat.testBit_two_pow_self
  have t4 : (x &&& (cmOf n).tp).testBit (1024 * j + (42 * y + 41)) = true := by rw [Nat.testBit_and, t2, htp, t3]; rfl
  rw [e0, Nat.zero_testBit] at t4
  exact Bool.false_ne_true t4

/-- Two positions from two numbers. -/
theorem ok2N_lt {A B : ℕ} {GA GB la ha lb hb : ℤ} {u v : ℕ → ℕ → ℤ} (h : Ge n A GA u la ha) (h' : Ge n B GB v lb hb)
    (hc : GB + 2 ≤ GA ∧ -2 ^ 42 < la ∧ ha < 2 ^ 42 ∧ -2 ^ 42 < lb ∧ hb < 2 ^ 42 ∧ 0 ≤ la + lb ∧ ha + hb < 2 ^ 42 ∧ 0 ≤ la - hb ∧ ha - lb < 2 ^ 42)
    (ok : ok2N (cmOf n) A B = true) : ∀ j < n, ∀ y < 24, u j y + v j y < 2 ^ 41 ∧ u j y - v j y < 2 ^ 41 := by
  obtain ⟨c1, c4, c5, c6, c7, c8, c9, c10, c11⟩ := hc
  obtain ⟨o1, o2⟩ := andB_iff.1 ok
  have p := okN_lt (h.add h') c8 c9 o1
  have q := okN_lt (h.sub h' ⟨c1, c4, c5, c6, c7⟩) c10 c11 o2
  exact fun j hj y hy => ⟨p j hj y hy, q j hj y hy⟩

/-- Four positions from four numbers. -/
theorem ok4N_lt {S2 S1 T2 T1 : ℕ} {g2 g1 k2 k1 l2 h2 l1 h1 m2 n2 m1 n1 : ℤ} {s2 s1 t2 t1 : ℕ → ℕ → ℤ}
    (a2 : Ge n S2 g2 s2 l2 h2) (a1 : Ge n S1 g1 s1 l1 h1) (b2 : Ge n T2 k2 t2 m2 n2) (b1 : Ge n T1 k1 t1 m1 n1)
    (hs : g1 + 2 ≤ g2 ∧ -2 ^ 42 < l2 ∧ h2 < 2 ^ 42 ∧ -2 ^ 42 < l1 ∧ h1 < 2 ^ 42) (ht : k1 + 2 ≤ k2 ∧ -2 ^ 42 < m2 ∧ n2 < 2 ^ 42 ∧ -2 ^ 42 < m1 ∧ n1 < 2 ^ 42)
    (hc : k2 + k1 + 2 ≤ g2 + g1 ∧ -2 ^ 42 < l2 + l1 ∧ h2 + h1 < 2 ^ 42 ∧ -2 ^ 42 < m2 + m1 ∧ n2 + n1 < 2 ^ 42 ∧
      0 ≤ l2 + l1 + (m2 + m1) ∧ h2 + h1 + (n2 + n1) < 2 ^ 42 ∧ 0 ≤ l2 + l1 - (n2 + n1) ∧ h2 + h1 - (m2 + m1) < 2 ^ 42)
    (hd : k2 - k1 + 2 ≤ g2 - g1 ∧ -2 ^ 42 < l2 - h1 ∧ h2 - l1 < 2 ^ 42 ∧ -2 ^ 42 < m2 - n1 ∧ n2 - m1 < 2 ^ 42 ∧
      0 ≤ l2 - h1 + (m2 - n1) ∧ h2 - l1 + (n2 - m1) < 2 ^ 42 ∧ 0 ≤ l2 - h1 - (n2 - m1) ∧ h2 - l1 - (m2 - n1) < 2 ^ 42)
    (ok : ok4N (cmOf n) S2 S1 T2 T1 = true) :
    ∀ j < n, ∀ y < 24, (s2 j y + s1 j y + (t2 j y + t1 j y) < 2 ^ 41 ∧ s2 j y + s1 j y - (t2 j y + t1 j y) < 2 ^ 41) ∧
      (s2 j y - s1 j y + (t2 j y - t1 j y) < 2 ^ 41 ∧ s2 j y - s1 j y - (t2 j y - t1 j y) < 2 ^ 41) := by
  obtain ⟨o1, o2⟩ := andB_iff.1 ok
  have p := ok2N_lt (a2.add a1) (b2.add b1) hc o1
  have q := ok2N_lt (a2.sub a1 hs) (b2.sub b1 ht) hd o2
  exact fun j hj y hy => ⟨p j hj y hy, q j hj y hy⟩

set_option maxHeartbeats 2000000 in
/-- **The 24 positions `x`.** -/
theorem xOKN_lt {R R1 R2 R3 I1 I2 I3 : ℕ} {c0 : ℤ} {a0 a1 a2 a3 b1 b2 b3 : ℕ → ℕ → ℤ}
    (hR : Ge n R (32312 * 64) (fun j y => 32312 * a0 j y + c0) (-(32312 * 2097152) + 1099511627776) (32312 * 2097152 + 3298534883328))
    (h1 : Ge n R1 4 a1 (-2097152) 2097152) (h2 : Ge n R2 16 a2 (-2097152) 2097152) (h3 : Ge n R3 1 a3 (-2097152) 2097152)
    (k1 : Ge n I1 4 b1 (-2097152) 2097152) (k2 : Ge n I2 16 b2 (-2097152) 2097152) (k3 : Ge n I3 1 b3 (-2097152) 2097152)
    (ok : xOKN (cmOf n) R R1 R2 R3 I1 I2 I3 = true) {j y : ℕ} (hj : j < n) (hy : y < 24) {x : ℕ} (hx : x < 24) :
    c0 + 32312 * a0 j y + (ctv x * a1 j y + ctv (2 * x) * a2 j y + ctv (3 * x) * a3 j y) - (snv x * b1 j y + snv (2 * x) * b2 j y + snv (3 * x) * b3 j y) < 2 ^ 41 := by
  simp only [xOKN, andB_iff] at ok
  obtain ⟨o0, o6, o1, o2, o3, o4, o5⟩ := ok
  have f0 := ok2N_lt (hR.add (h2.mul 32312)) ((h1.mul 32312).add (h3.mul 32312)) (by norm_num) o0 j hj y hy
  have f6 := ok2N_lt (hR.sub (h2.mul 32312) (by norm_num)) ((k1.mul 32312).sub (k3.mul 32312) (by norm_num)) (by norm_num) o6 j hj y hy
  have f1 := ok4N_lt (hR.add (h2.mul 27983)) ((h1.mul 31211).add (h3.mul 22848)) (k2.mul 16156) ((k1.mul 8363).add (k3.mul 22848)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) o1 j hj y hy
  have f2 := ok4N_lt (hR.add (h2.mul 16156)) (h1.mul 27983) (k2.mul 27983) ((k1.mul 16156).add (k3.mul 32312)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) o2 j hj y hy
  have f3 := ok4N_lt hR ((h1.mul 22848).sub (h3.mul 22848) (by norm_num)) (k2.mul 32312) ((k1.mul 22848).add (k3.mul 22848)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) o3 j hj y hy
  have f4 := ok4N_lt (hR.sub (h2.mul 16156) (by norm_num)) ((h1.mul 16156).sub (h3.mul 32312) (by norm_num)) (k2.mul 27983) (k1.mul 27983) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) o4 j hj y hy
  have f5 := ok4N_lt (hR.sub (h2.mul 27983) (by norm_num)) ((h1.mul 8363).sub (h3.mul 22848) (by norm_num)) (k2.mul 16156) ((k1.mul 31211).sub (k3.mul 22848) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) o5 j hj y hy
  simp only [Nat.cast_ofNat] at f0 f6 f1 f2 f3 f4 f5
  interval_cases x <;> norm_num [ctv, snv] <;> linarith [f0.1, f0.2, f6.1, f6.2, f1.1.1, f1.1.2, f1.2.1, f1.2.2, f2.1.1, f2.1.2, f2.2.1, f2.2.2, f3.1.1, f3.1.2, f3.2.1, f3.2.2,
    f4.1.1, f4.1.2, f4.2.1, f4.2.2, f5.1.1, f5.1.2, f5.2.1, f5.2.2]

/- ### 3. The test -/

section Test

variable {gs : List (List PairCert.Wave)} {Z a θ : ℕ} {u : ℕ → ℤ} {d : ℕ → ℕ → ℤ} {z : ℕ → ℕ → ℕ → ℤ × ℤ}

/-- What `rowsN` says. -/
theorem rowsN_iff (hg : rowsN gs = true) : ∃ g0 g1 g2 g3 : List PairCert.Wave, gs = [g0, g1, g2, g3, []] ∧ g0.length + g1.length + (g2.length + g3.length) ≤ 15 ∧
    ∀ p < 4, (gs.getD p []).length ≤ 8 ∧ (∀ w ∈ gs.getD p [], w.q < 4) ∧
      ∀ y < 24, sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q y).v (sinF false w.q y).v) (gs.getD p [])) ≤ 262143 := by
  obtain ⟨⟨h5, h4, h15⟩, h⟩ := by simpa only [rowsN, andB_iff] using hg
  have h5 : gs.length = 5 := by rw [← lenL_len]; exact Nat.eq_of_beq_eq_true h5
  obtain ⟨g0, g1, g2, g3, g4, rfl⟩ : ∃ a b c d e, gs = [a, b, c, d, e] := by
    match gs, h5 with
    | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
  have h4 : g4 = [] := by
    have : lenL g4 = 0 := Nat.eq_of_beq_eq_true h4
    rw [lenL_len] at this
    exact List.length_eq_zero_iff.1 this
  subst h4
  refine ⟨g0, g1, g2, g3, rfl, ?_, fun p hp => ?_⟩
  · have := Nat.le_of_ble_eq_true h15
    simp only [lenL_len] at this
    exact this
  · have h' := allL_mem _ _ h p (by rw [iota_eq]; exact List.mem_range'.2 ⟨p, hp, by omega⟩)
    obtain ⟨h8, hy⟩ := andB_iff.1 h'
    obtain ⟨h8, hq⟩ := andB_iff.1 h8
    rw [nthL_eq] at h8 hy hq
    refine ⟨by rw [← lenL_len]; exact Nat.le_of_ble_eq_true h8, fun w hw => Nat.lt_succ_of_le (Nat.le_of_ble_eq_true (allL_mem _ _ hq w hw)), fun y hy' => ?_⟩
    exact Nat.le_of_ble_eq_true (allL_mem _ _ hy y (by rw [iota_eq]; exact List.mem_range'.2 ⟨y, hy', by omega⟩))

/-- A cut row: `g` above the blocks with the exact sums, rounded. -/
theorem rN_Ge (hn : 0 < n) (hZ : IsPack 32 (32 * n) Z u) (hu0 : ∀ i < 32 * n, 0 ≤ u i) (hu1 : ∀ i < 32 * n, u i < 2 ^ 23)
    (hd : ∀ k < 30, ∀ j < n, u (32 * j + k) = d k j + 2 ^ 22) {im : Bool} {p st g : ℕ} (hg : 1 ≤ g) (hl : (gs.getD p []).length ≤ 8) (hs : st + (gs.getD p []).length ≤ 15)
    (hq : ∀ w ∈ gs.getD p [], w.q < 4)
    (hy : ∀ y < 24, sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q y).v (sinF false w.q y).v) (gs.getD p [])) ≤ 262143) :
    Ge n (rN (cmOf n) gs Z im p st g) g (fun j y => (rvN d (tNG im (gs.getD p []) st) j y + 2 ^ 18) / 2 ^ 19) (-2097152) 2097152 := by
  have hT : (tNG im (gs.getD p []) st).length ≤ 16 := by rw [tNG_len]; omega
  have hm := tNG_mem im (gs.getD p []) st
  have hk : ∀ t ∈ tNG im (gs.getD p []) st, t.k < 30 := fun t ht => by have := (hm t ht).1; omega
  have hqt : ∀ t ∈ tNG im (gs.getD p []) st, t.q < 4 := fun t ht => by obtain ⟨w, hw, e⟩ := (hm t ht).2; rw [e]; exact hq w hw
  have hdb : ∀ k < 30, ∀ j < n, |d k j| ≤ 2 ^ 22 := fun k hk j hj => by
    have h1 := hu0 (32 * j + k) (by omega)
    have h2 := hu1 (32 * j + k) (by omega)
    rw [hd k hk j hj] at h1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hr : ∀ j < n, ∀ y < 24, |rvN d (tNG im (gs.getD p []) st) j y| ≤ 2 ^ 40 := fun j hj y hy' => by
    have h1 := list_abs (M := 2 ^ 22) (fun t : Tn => d t.k j) (fun t : Tn => (fN t y).z) (tNG im (gs.getD p []) st) (fun t ht => hdb _ (hk t ht) j hj) (by norm_num)
    rw [tNG_abs] at h1
    have h2 : ((sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q y).v (sinF false w.q y).v) (gs.getD p [])) : ℕ) : ℤ) ≤ 262143 := by exact_mod_cast hy y hy'
    calc _ ≤ _ := h1
      _ ≤ 2 ^ 22 * 262143 := by linarith
      _ ≤ 2 ^ 40 := by norm_num
  have hr' : ∀ j < n, ∀ y < 24, |rvN d (tNG im (gs.getD p []) st) j y| ≤ 2 ^ 22 * 262143 := fun j hj y hy' => by
    have h1 := list_abs (M := 2 ^ 22) (fun t : Tn => d t.k j) (fun t : Tn => (fN t y).z) (tNG im (gs.getD p []) st) (fun t ht => hdb _ (hk t ht) j hj) (by norm_num)
    rw [tNG_abs] at h1
    have h2 : ((sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q y).v (sinF false w.q y).v) (gs.getD p [])) : ℕ) : ℤ) ≤ 262143 := by exact_mod_cast hy y hy'
    exact h1.trans (by linarith)
  have e : rN (cmOf n) gs Z im p st g = cutN (cmOf n) g (rowN (cmOf n) Z (tNG im (gs.getD p []) st)) := by rw [rN, nthL_eq]
  refine ⟨?_, fun j hj y hy' => ?_⟩
  · rw [e, cutN_val hn hg hr (rowN_val hn hZ hu0 hu1 hd hT hk hqt)]
  · have h1 := abs_le.1 (hr' j hj y hy')
    norm_num at h1 ⊢
    omega

/-- The cut and the scalars, one term. -/
theorem cut_mulN (r c : ℤ) : r * c ≤ 2 ^ 19 * (((r + 2 ^ 18) / 2 ^ 19) * c) + 2 ^ 18 * |c| := by
  have h1 : -2 ^ 18 ≤ r - 2 ^ 19 * ((r + 2 ^ 18) / 2 ^ 19) ∧ r - 2 ^ 19 * ((r + 2 ^ 18) / 2 ^ 19) ≤ 2 ^ 18 := by norm_num; omega
  have h2 : (r - 2 ^ 19 * ((r + 2 ^ 18) / 2 ^ 19)) * c ≤ 2 ^ 18 * |c| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le.2 h1) (abs_nonneg _))
  nlinarith

theorem rvN_re {p st : ℕ} (hz : ∀ i < waveNum gs p, ∀ j < n, d (2 * (st + i)) j = (z p i j).1 ∧ d (2 * (st + i) + 1) j = (z p i j).2) {y j : ℕ} (hj : j < n) :
    rvN d (tNG false (gs.getD p []) st) j y = (Yint gs (ctN 32312 24) (snN 32312 24) z p y j).1 := by
  rw [rvN, tNG_F, gsum_eq, Yint]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := hz i (Finset.mem_range.1 hi) j hj
  simp only [fN_c, fN_s, h.1, h.2, ctN_eq, snN_eq, Wave.sg, Bool.false_eq_true, if_false]
  split_ifs <;> ring
theorem rvN_im {p st : ℕ} (hz : ∀ i < waveNum gs p, ∀ j < n, d (2 * (st + i)) j = (z p i j).1 ∧ d (2 * (st + i) + 1) j = (z p i j).2) {y j : ℕ} (hj : j < n) :
    rvN d (tNG true (gs.getD p []) st) j y = (Yint gs (ctN 32312 24) (snN 32312 24) z p y j).2 := by
  rw [rvN, tNG_T, gsum_eq, Yint]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := hz i (Finset.mem_range.1 hi) j hj
  simp only [fN_c, fN_s, h.1, h.2, ctN_eq, snN_eq, Wave.sg]
  cases (((gs.getD p []).getD i ⟨0, true⟩).up) <;> simp [notB]

set_option maxHeartbeats 1000000 in
/-- **The faster test is right**, on a pack with the turn slow. -/
theorem posG_sound (hn : 0 < n) (hg : rowsN gs = true) (hZ : IsPack 32 (32 * n) Z u) (hu0 : ∀ i < 32 * n, 0 ≤ u i) (hu1 : ∀ i < 32 * n, u i < 2 ^ 23)
    (hd : ∀ k < 30, ∀ j < n, u (32 * j + k) = d k j + 2 ^ 22)
    (hz : ∀ p < 5, ∀ i < waveNum gs p, ∀ j < n, d (2 * (slot0 gs p + i)) j = (z p i j).1 ∧ d (2 * (slot0 gs p + i) + 1) j = (z p i j).2)
    (h : posG n gs Z a θ = true) :
    ∀ x y j : ℕ, x < 24 → y < 24 → j < n → Vint gs (ctN 32312 24) (snN 32312 24) z 1 x y j + 32312 * a ≤ θ := by
  intro x y j hx hy hj
  obtain ⟨g0, g1, g2, g3, hgs, h15, hrow⟩ := rowsN_iff hg
  have s0 : slot0 gs 0 = 0 := by simp [slot0]
  have s1 : slot0 gs 1 = g0.length := by simp [slot0, hgs]
  have s2 : slot0 gs 2 = g0.length + g1.length := by simp [slot0, hgs]
  have s3 : slot0 gs 3 = g0.length + g1.length + g2.length := by simp [slot0, hgs, add_assoc]
  have d0 : gs.getD 0 [] = g0 := by rw [hgs]; rfl
  have d1 : gs.getD 1 [] = g1 := by rw [hgs]; rfl
  have d2 : gs.getD 2 [] = g2 := by rw [hgs]; rfl
  have d3 : gs.getD 3 [] = g3 := by rw [hgs]; rfl
  have d4 : waveNum gs 4 = 0 := by rw [hgs]; rfl
  have t1 : lenL (nthL List.nil gs 0) = g0.length := by rw [lenL_len, nthL_eq, d0]
  have t2 : Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1)) = g0.length + g1.length := by rw [t1, lenL_len, nthL_eq, d1]; rfl
  have t3 : Nat.add (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))) (lenL (nthL List.nil gs 2)) = g0.length + g1.length + g2.length := by
    rw [t2, lenL_len, nthL_eq, d2]; rfl
  have h' : andB (andB (Nat.ble 1099511627776 (c0N a θ)) (Nat.ble (c0N a θ) 3298534883328))
      (xOKN (cmOf n) (Nat.add (Nat.mul 32312 (rN (cmOf n) gs Z false 0 0 64)) (Nat.mul (c0N a θ) (cmOf n).on)) (rN (cmOf n) gs Z false 1 g0.length 4)
        (rN (cmOf n) gs Z false 2 (g0.length + g1.length) 16) (rN (cmOf n) gs Z false 3 (g0.length + g1.length + g2.length) 1)
        (rN (cmOf n) gs Z true 1 g0.length 4) (rN (cmOf n) gs Z true 2 (g0.length + g1.length) 16) (rN (cmOf n) gs Z true 3 (g0.length + g1.length + g2.length) 1)) = true := by
    rw [← t3, ← t2, ← t1]; exact h
  obtain ⟨hc, hx'⟩ := andB_iff.1 h'
  obtain ⟨hc1, hc2⟩ := andB_iff.1 hc
  have hc1 := Nat.le_of_ble_eq_true hc1
  have hc2 := Nat.le_of_ble_eq_true hc2
  have hK : (2 : ℤ) ^ 19 * (c0N a θ : ℕ) ≥ 1152921547001036800 + 32312 * a - θ - 524287 := by
    have e : c0N a θ = (1152921547001036800 + 32312 * a - θ) / 524288 := by
      show Nat.shiftRight (Nat.sub (Nat.add 1152921547001036800 (Nat.mul 32312 a)) θ) 19 = _
      rw [Nat.shiftRight_eq, Nat.shiftRight_eq_div_pow]; rfl
    rw [e] at hc1 ⊢
    push_cast
    omega
  obtain ⟨w0, q0, y0⟩ := hrow 0 (by norm_num)
  obtain ⟨w1, q1, y1⟩ := hrow 1 (by norm_num)
  obtain ⟨w2, q2, y2⟩ := hrow 2 (by norm_num)
  obtain ⟨w3, q3, y3⟩ := hrow 3 (by norm_num)
  have l0 : (gs.getD 0 []).length = g0.length := by rw [d0]
  have l1 : (gs.getD 1 []).length = g1.length := by rw [d1]
  have l2 : (gs.getD 2 []).length = g2.length := by rw [d2]
  have l3 : (gs.getD 3 []).length = g3.length := by rw [d3]
  have R0 := rN_Ge (Z := Z) (im := false) (p := 0) (st := 0) (g := 64) hn hZ hu0 hu1 hd (by norm_num) w0 (by omega) q0 y0
  have R1 := rN_Ge (Z := Z) (im := false) (p := 1) (st := g0.length) (g := 4) hn hZ hu0 hu1 hd (by norm_num) w1 (by omega) q1 y1
  have R2 := rN_Ge (Z := Z) (im := false) (p := 2) (st := g0.length + g1.length) (g := 16) hn hZ hu0 hu1 hd (by norm_num) w2 (by omega) q2 y2
  have R3 := rN_Ge (Z := Z) (im := false) (p := 3) (st := g0.length + g1.length + g2.length) (g := 1) hn hZ hu0 hu1 hd (by norm_num) w3 (by omega) q3 y3
  have I1 := rN_Ge (Z := Z) (im := true) (p := 1) (st := g0.length) (g := 4) hn hZ hu0 hu1 hd (by norm_num) w1 (by omega) q1 y1
  have I2 := rN_Ge (Z := Z) (im := true) (p := 2) (st := g0.length + g1.length) (g := 16) hn hZ hu0 hu1 hd (by norm_num) w2 (by omega) q2 y2
  have I3 := rN_Ge (Z := Z) (im := true) (p := 3) (st := g0.length + g1.length + g2.length) (g := 1) hn hZ hu0 hu1 hd (by norm_num) w3 (by omega) q3 y3
  have hon : Ge n (Nat.mul (c0N a θ) (cmOf n).on) 0 (fun _ _ => (c0N a θ : ℤ)) (c0N a θ) (c0N a θ) := by
    refine ⟨?_, fun _ _ _ _ => ⟨le_rfl, le_rfl⟩⟩
    have e : (cmOf n).on = rep 42 24 * rep 1024 n := by
      show Nat.mul (repS 42 24) (repS 1024 n) = _
      rw [repS_eq, repS_eq]; rfl
    rw [pn_const, Nat.mul_eq, Nat.cast_mul, e, Nat.cast_mul]; ring
  have hR := ((R0.mul 32312).add hon).mono (G' := 32312 * 64) (w' := fun j y => 32312 * ((rvN d (tNG false (gs.getD 0 []) 0) j y + 2 ^ 18) / 2 ^ 19) + (c0N a θ : ℤ))
    (lo' := -(32312 * 2097152) + 1099511627776) (hi' := 32312 * 2097152 + 3298534883328) (by norm_num)
    (by have : (1099511627776 : ℤ) ≤ (c0N a θ : ℕ) := by exact_mod_cast hc1
        norm_num; linarith)
    (by have : ((c0N a θ : ℕ) : ℤ) ≤ 3298534883328 := by exact_mod_cast hc2
        norm_num; linarith) (fun _ _ _ _ => by norm_num)
  have fin := xOKN_lt hR (R1.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl) (R2.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl)
    (R3.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl) (I1.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl)
    (I2.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl) (I3.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl) hx' hj hy hx
  have z0 := hz 0 (by norm_num)
  have z1 := hz 1 (by norm_num)
  have z2 := hz 2 (by norm_num)
  have z3 := hz 3 (by norm_num)
  rw [s0] at z0; rw [s1] at z1; rw [s2] at z2; rw [s3] at z3
  have V : Vint gs (ctN 32312 24) (snN 32312 24) z 1 x y j =
      rvN d (tNG false (gs.getD 0 []) 0) j y * ctv 0 +
      (rvN d (tNG false (gs.getD 1 []) g0.length) j y * ctv x + rvN d (tNG true (gs.getD 1 []) g0.length) j y * -snv x) +
      (rvN d (tNG false (gs.getD 2 []) (g0.length + g1.length)) j y * ctv (2 * x) + rvN d (tNG true (gs.getD 2 []) (g0.length + g1.length)) j y * -snv (2 * x)) +
      (rvN d (tNG false (gs.getD 3 []) (g0.length + g1.length + g2.length)) j y * ctv (3 * x) +
        rvN d (tNG true (gs.getD 3 []) (g0.length + g1.length + g2.length)) j y * -snv (3 * x)) := by
    rw [rvN_re z0 hj, rvN_re z1 hj, rvN_im z1 hj, rvN_re z2 hj, rvN_im z2 hj, rvN_re z3 hj, rvN_im z3 hj]
    have s00 : snv 0 = 0 := by decide
    have y4 : Yint gs (ctN 32312 24) (snN 32312 24) z 4 y j = (0, 0) := by simp only [Yint, d4, Finset.range_zero, Finset.sum_empty]
    rw [Vint, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, y4]
    simp only [ctN_eq, snN_eq, zero_mul, one_mul, s00]
    ring
  have c0' := cut_mulN (rvN d (tNG false (gs.getD 0 []) 0) j y) (ctv 0)
  have c1 := cut_mulN (rvN d (tNG false (gs.getD 1 []) g0.length) j y) (ctv x)
  have c2 := cut_mulN (rvN d (tNG true (gs.getD 1 []) g0.length) j y) (-snv x)
  have c3 := cut_mulN (rvN d (tNG false (gs.getD 2 []) (g0.length + g1.length)) j y) (ctv (2 * x))
  have c4 := cut_mulN (rvN d (tNG true (gs.getD 2 []) (g0.length + g1.length)) j y) (-snv (2 * x))
  have c5 := cut_mulN (rvN d (tNG false (gs.getD 3 []) (g0.length + g1.length + g2.length)) j y) (ctv (3 * x))
  have c6 := cut_mulN (rvN d (tNG true (gs.getD 3 []) (g0.length + g1.length + g2.length)) j y) (-snv (3 * x))
  have hs := scal_sum x hx
  rw [abs_neg] at c2 c4 c6
  have ct0 : ctv 0 = 32312 := by decide
  rw [V]
  rw [ct0] at c0' hs ⊢
  generalize (rvN d (tNG false (gs.getD 0 []) 0) j y + 2 ^ 18) / 2 ^ 19 = A0 at *
  generalize (rvN d (tNG false (gs.getD 1 []) g0.length) j y + 2 ^ 18) / 2 ^ 19 = A1 at *
  generalize (rvN d (tNG true (gs.getD 1 []) g0.length) j y + 2 ^ 18) / 2 ^ 19 = B1 at *
  generalize (rvN d (tNG false (gs.getD 2 []) (g0.length + g1.length)) j y + 2 ^ 18) / 2 ^ 19 = A2 at *
  generalize (rvN d (tNG true (gs.getD 2 []) (g0.length + g1.length)) j y + 2 ^ 18) / 2 ^ 19 = B2 at *
  generalize (rvN d (tNG false (gs.getD 3 []) (g0.length + g1.length + g2.length)) j y + 2 ^ 18) / 2 ^ 19 = A3 at *
  generalize (rvN d (tNG true (gs.getD 3 []) (g0.length + g1.length + g2.length)) j y + 2 ^ 18) / 2 ^ 19 = B3 at *
  have c0'' : (32312 : ℤ) = |32312| := by norm_num
  rw [← c0''] at hs
  norm_num at c0' c1 c2 c3 c4 c5 c6 fin hK ⊢
  linarith [hs, c0', c1, c2, c3, c4, c5, c6, fin, hK]

end Test

end E99Hoop.Slim.W4
