module

public import E99Hoop.Slim.W4.PackZ

@[expose] public section

/-!
# The faster test `posT` is right

* `Gd N x G w lo hi`: `x` is `G` above `N` lanes of 40 bits with the values `w`, each between `lo` and `hi`; sums, multiples, differences;
* `okT_lt`: the check of the top bits; `xOK_lt`: the 24 positions `x`;
* **`posT_sound`**: if `posT n gs Z a θ` says true, then `Vint … x y j + 32312·a ≤ θ` at every position `(x, y)` and turn `j`, for every pack `Z` of digits below `2^21`
  whose 30 slots a turn hold the digits of the waves.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000

namespace E99Hoop.Slim.W4

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 (lenL slot0 part)
open E99Hoop.Slim.S02.Lev

private theorem andB_iff {a b : Bool} : andB a b = true ↔ a = true ∧ b = true := LPack.and_iff
private theorem allL_mem {α : Type} (f : α → Bool) (l : List α) (h : allL f l = true) : ∀ x ∈ l, f x = true := by
  rw [allL_eq] at h; exact List.all_eq_true.1 h

/- ### 1. The rounded cosines and sines -/

/-- `32312 cos(15° k)`, rounded. -/
def ctv (k : ℕ) : ℤ :=
  if k % 24 = 0 then 32312 else if k % 24 = 1 then 31211 else if k % 24 = 2 then 27983 else if k % 24 = 3 then 22848 else if k % 24 = 4 then 16156 else
  if k % 24 = 5 then 8363 else if k % 24 = 6 then 0 else if k % 24 = 7 then -8363 else if k % 24 = 8 then -16156 else if k % 24 = 9 then -22848 else
  if k % 24 = 10 then -27983 else if k % 24 = 11 then -31211 else if k % 24 = 12 then -32312 else if k % 24 = 13 then -31211 else if k % 24 = 14 then -27983 else
  if k % 24 = 15 then -22848 else if k % 24 = 16 then -16156 else if k % 24 = 17 then -8363 else if k % 24 = 18 then 0 else if k % 24 = 19 then 8363 else
  if k % 24 = 20 then 16156 else if k % 24 = 21 then 22848 else if k % 24 = 22 then 27983 else 31211
/-- `32312 sin(15° k)`, rounded. -/
def snv (k : ℕ) : ℤ := ctv (k + 18)

theorem ctv_mod (k : ℕ) : ctv (k % 24) = ctv k := by simp only [ctv, Nat.mod_mod]
theorem snv_mod (k : ℕ) : snv (k % 24) = snv k := by
  rw [snv, snv, ← ctv_mod (k % 24 + 18), ← ctv_mod (k + 18)]; congr 1; omega

theorem ctN_eq (k : ℕ) : ctN 32312 24 k = ctv k := by
  have h : ∀ r < 24, (csL 32312 24 r).1.z = ctv r := by decide +kernel
  rw [← ctv_mod]; exact h _ (Nat.mod_lt _ (by norm_num))
theorem snN_eq (k : ℕ) : snN 32312 24 k = snv k := by
  have h : ∀ r < 24, (csL 32312 24 r).2.z = snv r := by decide +kernel
  rw [← snv_mod]; exact h _ (Nat.mod_lt _ (by norm_num))

theorem cosF_z (q y : ℕ) : (cosF q y).z = ctv (q * y) := by
  have h : ∀ r < 24, (nthL (SI.mk false 0) cT r).z = ctv r := by decide +kernel
  rw [← ctv_mod]; exact h _ (Nat.mod_lt _ (by norm_num))
theorem sinF_z (b : Bool) (q y : ℕ) : (sinF b q y).z = if b then -snv (q * y) else snv (q * y) := by
  have h : ∀ r < 24, (nthL (SI.mk false 0) sT r).z = snv r := by decide +kernel
  have h2 := h _ (Nat.mod_lt (q * y) (by norm_num))
  rw [snv_mod] at h2
  cases b
  · exact h2
  · show (negS _).z = _; rw [negS_z]; simp only [if_true]; exact congrArg Neg.neg h2
theorem sinF_v (b : Bool) (q y : ℕ) : (sinF b q y).v = (sinF false q y).v := by cases b <;> rfl

theorem ctv_le (k : ℕ) : |ctv k| ≤ 32312 := by
  have h : ∀ r < 24, |ctv r| ≤ 32312 := by decide
  rw [← ctv_mod]; exact h _ (Nat.mod_lt _ (by norm_num))
theorem cosF_le (q y : ℕ) : |(cosF q y).z| ≤ 2 ^ 15 := by rw [cosF_z]; exact (ctv_le _).trans (by norm_num)
theorem sinF_le (b : Bool) (q y : ℕ) : |(sinF b q y).z| ≤ 2 ^ 15 := by
  rw [sinF_z]
  have h : |snv (q * y)| ≤ 2 ^ 15 := (ctv_le _).trans (by norm_num)
  cases b
  · simpa using h
  · simpa using h

/- ### 2. The terms of a group -/

/-- A sum over the waves `w` of a group with their places `s`, counted from `st`. -/
def gsum (F : ℕ → PairCert.Wave → ℤ) : List PairCert.Wave → ℕ → ℤ
  | [], _ => 0
  | w :: g, s => F s w + gsum F g (s + 1)

theorem gsum_eq (F : ℕ → PairCert.Wave → ℤ) : ∀ (g : List PairCert.Wave) (s : ℕ), gsum F g s = ∑ i ∈ Finset.range g.length, F (s + i) (g.getD i ⟨0, true⟩)
  | [], _ => by simp [gsum]
  | w :: g, s => by
    rw [gsum, gsum_eq F g (s + 1), List.length_cons, Finset.sum_range_succ', add_comm]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (by simp)
    rw [List.getD_cons_succ, show s + (i + 1) = s + 1 + i by ring]

theorem tG_sumF (φ : Tb → ℤ) : ∀ (g : List PairCert.Wave) (s : ℕ), ((tG false g s).map φ).sum = gsum (fun s w => φ ⟨2 * s, cosF w.q⟩ + φ ⟨2 * s + 1, sinF w.up w.q⟩) g s
  | [], _ => rfl
  | w :: g, s => by
    have e : tG false (w :: g) s = Tb.mk (2 * s) (cosF w.q) :: Tb.mk (2 * s + 1) (sinF w.up w.q) :: tG false g (s + 1) := rfl
    rw [e, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, tG_sumF φ g (s + 1), gsum]
    ring
theorem tG_sumT (φ : Tb → ℤ) : ∀ (g : List PairCert.Wave) (s : ℕ), ((tG true g s).map φ).sum = gsum (fun s w => φ ⟨2 * s + 1, cosF w.q⟩ + φ ⟨2 * s, sinF (notB w.up) w.q⟩) g s
  | [], _ => rfl
  | w :: g, s => by
    have e : tG true (w :: g) s = Tb.mk (2 * s + 1) (cosF w.q) :: Tb.mk (2 * s) (sinF (notB w.up) w.q) :: tG true g (s + 1) := rfl
    rw [e, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, tG_sumT φ g (s + 1), gsum]
    ring

/-- Every term: its slot and its scalars. -/
theorem tG_mem (im : Bool) : ∀ (g : List PairCert.Wave) (s : ℕ), ∀ t ∈ tG im g s, t.k < 2 * (s + g.length) ∧ ∀ y, |(t.f y).z| ≤ 2 ^ 15
  | [], s, t, ht => by simp [tG] at ht
  | w :: g, s, t, ht => by
    have e : tG im (w :: g) s = tW im w s (tG im g (s + 1)) := rfl
    rw [e] at ht
    have hr := tG_mem im g (s + 1) t
    simp only [List.length_cons]
    cases im
    · have ht' : t = Tb.mk (2 * s) (cosF w.q) ∨ t = Tb.mk (2 * s + 1) (sinF w.up w.q) ∨ t ∈ tG false g (s + 1) := by simpa [tW] using ht
      rcases ht' with h | h | h
      · rw [h]; exact ⟨by show 2 * s < _; omega, fun y => cosF_le _ _⟩
      · rw [h]; exact ⟨by show 2 * s + 1 < _; omega, fun y => sinF_le _ _ _⟩
      · exact ⟨by have := (hr h).1; omega, (hr h).2⟩
    · have ht' : t = Tb.mk (2 * s + 1) (cosF w.q) ∨ t = Tb.mk (2 * s) (sinF (notB w.up) w.q) ∨ t ∈ tG true g (s + 1) := by simpa [tW] using ht
      rcases ht' with h | h | h
      · rw [h]; exact ⟨by show 2 * s + 1 < _; omega, fun y => cosF_le _ _⟩
      · rw [h]; exact ⟨by show 2 * s < _; omega, fun y => sinF_le _ _ _⟩
      · exact ⟨by have := (hr h).1; omega, (hr h).2⟩
theorem tG_len (im : Bool) : ∀ (g : List PairCert.Wave) (s : ℕ), (tG im g s).length = 2 * g.length
  | [], _ => rfl
  | w :: g, s => by
    have e : tG im (w :: g) s = tW im w s (tG im g (s + 1)) := rfl
    have h := tG_len im g (s + 1)
    rw [e]
    cases im <;> simp [tW, h] <;> ring

/-- The scalars of a row at the position `y` together, as `rowsOK` counts them. -/
theorem tG_abs (im : Bool) (y : ℕ) (g : List PairCert.Wave) (s : ℕ) : ((tG im g s).map fun t => |(t.f y).z|).sum =
    ((sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q y).v (sinF false w.q y).v) g) : ℕ) : ℤ) := by
  have h : ((tG im g s).map fun t => |(t.f y).z|).sum = gsum (fun _ w => ((cosF w.q y).v : ℤ) + (sinF false w.q y).v) g s := by
    cases im
    · rw [tG_sumF]
      congr 1; funext _ w
      simp only [SIabs, sinF_v w.up]
    · rw [tG_sumT]
      congr 1; funext _ w
      simp only [SIabs, sinF_v (notB w.up)]
  rw [h]
  clear h
  induction g generalizing s with
  | nil => rfl
  | cons w g ih =>
    rw [gsum, ih (s + 1)]
    show _ = ((Nat.add (Nat.add (cosF w.q y).v (sinF false w.q y).v) (sumL (mapL _ g)) : ℕ) : ℤ)
    rw [Nat.add_eq, Nat.add_eq, Nat.cast_add, Nat.cast_add]

theorem list_abs {α : Type} {M : ℤ} (a b : α → ℤ) : ∀ T : List α, (∀ t ∈ T, |a t| ≤ M) → 0 ≤ M → |(T.map fun t => a t * b t).sum| ≤ M * (T.map fun t => |b t|).sum
  | [], _, _ => by simp
  | t :: T, h, hM => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := list_abs a b T (fun s hs => h s (List.mem_cons_of_mem _ hs)) hM
    have h2 : |a t * b t| ≤ M * |b t| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h t List.mem_cons_self) (abs_nonneg _)
    calc _ ≤ |a t * b t| + |(T.map fun t => a t * b t).sum| := abs_add_le _ _
      _ ≤ _ := by rw [mul_add]; exact add_le_add h2 h1

/- ### 3. Numbers above lanes -/

/-- `x = G·2^(40 N) + Σ_D w D·2^(40 D)`, every `w D` between `lo` and `hi`. -/
structure Gd (N x : ℕ) (G : ℤ) (w : ℕ → ℤ) (lo hi : ℤ) : Prop where
  val : (x : ℤ) = G * 2 ^ (40 * N) + pz 40 N w
  bd : ∀ D < N, lo ≤ w D ∧ w D ≤ hi

variable {N x x' : ℕ} {G G' lo hi lo' hi' : ℤ} {w w' : ℕ → ℤ}

theorem Gd.mono (h : Gd N x G w lo hi) (hG : G = G') (h1 : lo' ≤ lo) (h2 : hi ≤ hi') (hw : ∀ D < N, w D = w' D) : Gd N x G' w' lo' hi' :=
  ⟨by rw [h.val, hG, pz_congr hw], fun D hD => by rw [← hw D hD]; exact ⟨h1.trans (h.bd D hD).1, (h.bd D hD).2.trans h2⟩⟩
theorem Gd.add (h : Gd N x G w lo hi) (h' : Gd N x' G' w' lo' hi') : Gd N (Nat.add x x') (G + G') (fun D => w D + w' D) (lo + lo') (hi + hi') :=
  ⟨by rw [pz_add, Nat.add_eq, Nat.cast_add, h.val, h'.val]; ring, fun D hD => ⟨add_le_add (h.bd D hD).1 (h'.bd D hD).1, add_le_add (h.bd D hD).2 (h'.bd D hD).2⟩⟩
theorem Gd.mul (a : ℕ) (h : Gd N x G w lo hi) : Gd N (Nat.mul a x) (a * G) (fun D => a * w D) (a * lo) (a * hi) :=
  ⟨by rw [pz_smul, Nat.mul_eq, Nat.cast_mul, h.val]; ring, fun D hD => ⟨mul_le_mul_of_nonneg_left (h.bd D hD).1 (by positivity), mul_le_mul_of_nonneg_left (h.bd D hD).2 (by positivity)⟩⟩

theorem Gd.abs (h : Gd N x G w lo hi) (h1 : -2 ^ 40 < lo) (h2 : hi < 2 ^ 40) : |pz 40 N w| < 2 ^ (40 * N) :=
  abs_pz40 fun D hD => abs_lt.2 ⟨h1.trans_le (h.bd D hD).1, (h.bd D hD).2.trans_lt h2⟩

theorem Gd.sub (h : Gd N x G w lo hi) (h' : Gd N x' G' w' lo' hi') (hc : G' + 2 ≤ G ∧ -2 ^ 40 < lo ∧ hi < 2 ^ 40 ∧ -2 ^ 40 < lo' ∧ hi' < 2 ^ 40) :
    Gd N (Nat.sub x x') (G - G') (fun D => w D - w' D) (lo - hi') (hi - lo') := by
  obtain ⟨hG, a1, a2, b1, b2⟩ := hc
  have h1 := abs_lt.1 (h.abs a1 a2)
  have h2 := abs_lt.1 (h'.abs b1 b2)
  have hU : (0 : ℤ) < 2 ^ (40 * N) := by positivity
  have hle : x' ≤ x := by
    have : (x' : ℤ) ≤ x := by rw [h.val, h'.val]; nlinarith [mul_le_mul_of_nonneg_right hG hU.le]
    exact_mod_cast this
  exact ⟨by rw [pz_sub, Nat.sub_eq, Nat.cast_sub hle, h.val, h'.val]; ring,
    fun D hD => ⟨sub_le_sub (h.bd D hD).1 (h'.bd D hD).2, sub_le_sub (h.bd D hD).2 (h'.bd D hD).1⟩⟩

/-- **The check of the top bits.** -/
theorem okT_lt {n : ℕ} (h : Gd (24 * n) x G w lo hi) (hG : 0 ≤ G) (h0 : 0 ≤ lo) (h1 : hi < 2 ^ 40) (ok : okT (cnOf n) x = true) : ∀ D < 24 * n, w D < 2 ^ 39 := by
  have e0 : Nat.land x (cnOf n).tp = 0 := Nat.eq_of_beq_eq_true ok
  have htp : (cnOf n).tp = 2 ^ 39 * rep 40 (24 * n) := by
    show Nat.mul 549755813888 (repS 40 (Nat.mul 24 n)) = _
    rw [repS_eq]; rfl
  have hw : ∀ D < 24 * n, 0 ≤ w D ∧ w D < 2 ^ 40 := fun D hD => ⟨h0.trans (h.bd D hD).1, (h.bd D hD).2.trans_lt h1⟩
  have hp0 : 0 ≤ pz 40 (24 * n) w := Finset.sum_nonneg fun i hi => mul_nonneg (hw i (Finset.mem_range.1 hi)).1 (by positivity)
  have hp1 : pz 40 (24 * n) w < 2 ^ (40 * (24 * n)) := (abs_lt.1 (h.abs (by linarith) h1)).2
  have hP : IsPack 40 (24 * n) (x % 2 ^ (40 * (24 * n))) w := by
    show ((x % 2 ^ (40 * (24 * n)) : ℕ) : ℤ) = pz 40 (24 * n) w
    rw [Int.natCast_mod, Nat.cast_pow, Nat.cast_ofNat, h.val, add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hp0 hp1]
  intro D hD
  by_contra hcon
  have hcon : 2 ^ 39 ≤ w D := not_lt.1 hcon
  have eb : (40 * D + 39) / 40 = D := by omega
  have em : (40 * D + 39) % 40 = 39 := by omega
  have hlt : 40 * D + 39 < 40 * (24 * n) := by omega
  have t1 : (x % 2 ^ (40 * (24 * n))).testBit (40 * D + 39) = true := by
    rw [hP.testBit (by norm_num) (fun i hi => (hw i hi).1) (fun i hi => (hw i hi).2), eb, em]
    have hn1 : 2 ^ 39 ≤ (w D).toNat := by
      have : ((2 ^ 39 : ℕ) : ℤ) ≤ ((w D).toNat : ℤ) := by rw [Int.toNat_of_nonneg (hw D hD).1]; exact_mod_cast hcon
      exact_mod_cast this
    have hn2 : (w D).toNat < 2 ^ (39 + 1) := IsPack.toNat_lt (hw D hD).2
    simp only [hD, decide_true, Bool.true_and]
    exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hn1 hn2
  have t2 : x.testBit (40 * D + 39) = true := by
    rw [Nat.testBit_mod_two_pow] at t1
    simpa [hlt] using t1
  have t3 : (2 ^ 39 * rep 40 (24 * n)).testBit (40 * D + 39) = true := by
    rw [(const_pack (w := 40) (by norm_num) (24 * n) (2 ^ 39)).testBit (by norm_num) (fun _ _ => by positivity) (fun _ _ => by norm_num), eb, em]
    simp only [hD, decide_true, Bool.true_and]
    exact Nat.testBit_two_pow_self
  have t4 : (x &&& (cnOf n).tp).testBit (40 * D + 39) = true := by rw [Nat.testBit_and, t2, htp, t3]; rfl
  have t5 : x &&& (cnOf n).tp = 0 := e0
  rw [t5, Nat.zero_testBit] at t4
  exact Bool.false_ne_true t4

/-- Two positions from two numbers. -/
theorem ok2_lt {n A B : ℕ} {GA GB la ha lb hb : ℤ} {u v : ℕ → ℤ} (h : Gd (24 * n) A GA u la ha) (h' : Gd (24 * n) B GB v lb hb)
    (hc : GB + 2 ≤ GA ∧ 0 ≤ GA + GB ∧ 0 ≤ GA - GB ∧ -2 ^ 40 < la ∧ ha < 2 ^ 40 ∧ -2 ^ 40 < lb ∧ hb < 2 ^ 40 ∧ 0 ≤ la + lb ∧ ha + hb < 2 ^ 40 ∧ 0 ≤ la - hb ∧ ha - lb < 2 ^ 40)
    (ok : ok2 (cnOf n) A B = true) : ∀ D < 24 * n, u D + v D < 2 ^ 39 ∧ u D - v D < 2 ^ 39 := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := hc
  obtain ⟨o1, o2⟩ := andB_iff.1 ok
  have p := okT_lt (h.add h') c2 c8 c9 o1
  have q := okT_lt (h.sub h' ⟨c1, c4, c5, c6, c7⟩) c3 c10 c11 o2
  exact fun D hD => ⟨p D hD, q D hD⟩

/-- Four positions from four numbers. -/
theorem ok4_lt {n S2 S1 T2 T1 : ℕ} {g2 g1 k2 k1 l2 h2 l1 h1 m2 n2 m1 n1 : ℤ} {s2 s1 t2 t1 : ℕ → ℤ}
    (a2 : Gd (24 * n) S2 g2 s2 l2 h2) (a1 : Gd (24 * n) S1 g1 s1 l1 h1) (b2 : Gd (24 * n) T2 k2 t2 m2 n2) (b1 : Gd (24 * n) T1 k1 t1 m1 n1)
    (hs : g1 + 2 ≤ g2 ∧ -2 ^ 40 < l2 ∧ h2 < 2 ^ 40 ∧ -2 ^ 40 < l1 ∧ h1 < 2 ^ 40) (ht : k1 + 2 ≤ k2 ∧ -2 ^ 40 < m2 ∧ n2 < 2 ^ 40 ∧ -2 ^ 40 < m1 ∧ n1 < 2 ^ 40)
    (hc : k2 + k1 + 2 ≤ g2 + g1 ∧ 0 ≤ g2 + g1 + (k2 + k1) ∧ 0 ≤ g2 + g1 - (k2 + k1) ∧ -2 ^ 40 < l2 + l1 ∧ h2 + h1 < 2 ^ 40 ∧ -2 ^ 40 < m2 + m1 ∧ n2 + n1 < 2 ^ 40 ∧
      0 ≤ l2 + l1 + (m2 + m1) ∧ h2 + h1 + (n2 + n1) < 2 ^ 40 ∧ 0 ≤ l2 + l1 - (n2 + n1) ∧ h2 + h1 - (m2 + m1) < 2 ^ 40)
    (hd : k2 - k1 + 2 ≤ g2 - g1 ∧ 0 ≤ g2 - g1 + (k2 - k1) ∧ 0 ≤ g2 - g1 - (k2 - k1) ∧ -2 ^ 40 < l2 - h1 ∧ h2 - l1 < 2 ^ 40 ∧ -2 ^ 40 < m2 - n1 ∧ n2 - m1 < 2 ^ 40 ∧
      0 ≤ l2 - h1 + (m2 - n1) ∧ h2 - l1 + (n2 - m1) < 2 ^ 40 ∧ 0 ≤ l2 - h1 - (n2 - m1) ∧ h2 - l1 - (m2 - n1) < 2 ^ 40)
    (ok : ok4 (cnOf n) S2 S1 T2 T1 = true) :
    ∀ D < 24 * n, (s2 D + s1 D + (t2 D + t1 D) < 2 ^ 39 ∧ s2 D + s1 D - (t2 D + t1 D) < 2 ^ 39) ∧ (s2 D - s1 D + (t2 D - t1 D) < 2 ^ 39 ∧ s2 D - s1 D - (t2 D - t1 D) < 2 ^ 39) := by
  obtain ⟨o1, o2⟩ := andB_iff.1 ok
  have p := ok2_lt (a2.add a1) (b2.add b1) hc o1
  have q := ok2_lt (a2.sub a1 hs) (b2.sub b1 ht) hd o2
  exact fun D hD => ⟨p D hD, q D hD⟩

set_option maxHeartbeats 2000000 in
/-- **The 24 positions `x`.** -/
theorem xOK_lt {n R R1 R2 R3 I1 I2 I3 : ℕ} {c0 : ℤ} {a0 a1 a2 a3 b1 b2 b3 : ℕ → ℤ}
    (hR : Gd (24 * n) R (32312 * 64) (fun D => 32312 * a0 D + c0) (-(32312 * 2097152) + 412316860416) (32312 * 2097152 + 687194767360))
    (h1 : Gd (24 * n) R1 4 a1 (-2097152) 2097152) (h2 : Gd (24 * n) R2 16 a2 (-2097152) 2097152) (h3 : Gd (24 * n) R3 1 a3 (-2097152) 2097152)
    (k1 : Gd (24 * n) I1 4 b1 (-2097152) 2097152) (k2 : Gd (24 * n) I2 16 b2 (-2097152) 2097152) (k3 : Gd (24 * n) I3 1 b3 (-2097152) 2097152)
    (ok : xOK (cnOf n) R R1 R2 R3 I1 I2 I3 = true) {D : ℕ} (hD : D < 24 * n) {x : ℕ} (hx : x < 24) :
    c0 + 32312 * a0 D + (ctv x * a1 D + ctv (2 * x) * a2 D + ctv (3 * x) * a3 D) - (snv x * b1 D + snv (2 * x) * b2 D + snv (3 * x) * b3 D) < 2 ^ 39 := by
  simp only [xOK, andB_iff] at ok
  obtain ⟨o0, o6, o1, o2, o3, o4, o5⟩ := ok
  have f0 := ok2_lt (hR.add (h2.mul 32312)) ((h1.mul 32312).add (h3.mul 32312)) (by norm_num) o0 D hD
  have f6 := ok2_lt (hR.sub (h2.mul 32312) (by norm_num)) ((k1.mul 32312).sub (k3.mul 32312) (by norm_num)) (by norm_num) o6 D hD
  have f1 := ok4_lt (hR.add (h2.mul 27983)) ((h1.mul 31211).add (h3.mul 22848)) (k2.mul 16156) ((k1.mul 8363).add (k3.mul 22848)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) o1 D hD
  have f2 := ok4_lt (hR.add (h2.mul 16156)) (h1.mul 27983) (k2.mul 27983) ((k1.mul 16156).add (k3.mul 32312)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) o2 D hD
  have f3 := ok4_lt hR ((h1.mul 22848).sub (h3.mul 22848) (by norm_num)) (k2.mul 32312) ((k1.mul 22848).add (k3.mul 22848)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) o3 D hD
  have f4 := ok4_lt (hR.sub (h2.mul 16156) (by norm_num)) ((h1.mul 16156).sub (h3.mul 32312) (by norm_num)) (k2.mul 27983) (k1.mul 27983) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) o4 D hD
  have f5 := ok4_lt (hR.sub (h2.mul 27983) (by norm_num)) ((h1.mul 8363).sub (h3.mul 22848) (by norm_num)) (k2.mul 16156) ((k1.mul 31211).sub (k3.mul 22848) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) o5 D hD
  simp only [Nat.cast_ofNat] at f0 f6 f1 f2 f3 f4 f5
  interval_cases x <;> norm_num [ctv, snv] <;> linarith [f0.1, f0.2, f6.1, f6.2, f1.1.1, f1.1.2, f1.2.1, f1.2.2, f2.1.1, f2.1.2, f2.2.1, f2.2.2, f3.1.1, f3.1.2, f3.2.1, f3.2.2,
    f4.1.1, f4.1.2, f4.2.1, f4.2.2, f5.1.1, f5.1.2, f5.2.1, f5.2.2]

/- ### 4. The test -/

theorem lenL_len {α : Type} (l : List α) : lenL l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => show Nat.add (lenL l) 1 = _; rw [ih]; rfl

section Test

variable {n : ℕ} {gs : List (List PairCert.Wave)} {Z a θ : ℕ} {d : ℕ → ℕ → ℤ} {z : ℕ → ℕ → ℕ → ℤ × ℤ}

/-- What `rowsOK` says. -/
theorem rowsOK_iff (hg : rowsOK gs = true) : ∃ g0 g1 g2 g3 : List PairCert.Wave, gs = [g0, g1, g2, g3, []] ∧ g0.length + g1.length + (g2.length + g3.length) ≤ 15 ∧
    ∀ p < 4, (gs.getD p []).length ≤ 8 ∧ ∀ y < 24, sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q y).v (sinF false w.q y).v) (gs.getD p [])) ≤ 262143 := by
  obtain ⟨⟨h5, h4, h15⟩, h⟩ := by simpa only [rowsOK, andB_iff] using hg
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
  · have h' := (allL_mem _ _ h p (by rw [iota_eq]; exact List.mem_range'.2 ⟨p, hp, by omega⟩))
    obtain ⟨h8, hy⟩ := andB_iff.1 h'
    rw [nthL_eq] at h8 hy
    refine ⟨by rw [← lenL_len]; exact Nat.le_of_ble_eq_true h8, fun y hy' => ?_⟩
    exact Nat.le_of_ble_eq_true (allL_mem _ _ hy y (by rw [iota_eq]; exact List.mem_range'.2 ⟨y, hy', by omega⟩))

/-- A cut row: one `G` above lanes with the exact sums, rounded. -/
theorem rG_Gd (hn : 0 < n) (hZ : IsPack 32 (30 * n) Z (fun D => d (D % 30) (D / 30) + 2 ^ 21)) (hd : ∀ k < 30, ∀ j < n, -2 ^ 21 ≤ d k j ∧ d k j < 2 ^ 21)
    {im : Bool} {p st g : ℕ} (hg : 1 ≤ g) (hl : (gs.getD p []).length ≤ 8) (hs : st + (gs.getD p []).length ≤ 15)
    (hy : ∀ y < 24, sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q y).v (sinF false w.q y).v) (gs.getD p [])) ≤ 262143) :
    Gd (24 * n) (rG (cnOf n) gs Z im p st g) g (fun D => (rv d (tG im (gs.getD p []) st) D + 2 ^ 17) / 2 ^ 18) (-2097152) 2097152 := by
  have hT : (tG im (gs.getD p []) st).length ≤ 16 := by rw [tG_len]; omega
  have hm := tG_mem im (gs.getD p []) st
  have hk : ∀ t ∈ tG im (gs.getD p []) st, t.k < 30 := fun t ht => by have := (hm t ht).1; omega
  have hr : ∀ D < 24 * n, |rv d (tG im (gs.getD p []) st) D| ≤ 2 ^ 39 - 2 ^ 21 := fun D hD => by
    have h1 := list_abs (M := 2 ^ 21) (fun t : Tb => d t.k (D / 24)) (fun t : Tb => (t.f (D % 24)).z) (tG im (gs.getD p []) st)
      (fun t ht => abs_le.2 ⟨(hd _ (hk t ht) _ (by omega)).1, (hd _ (hk t ht) _ (by omega)).2.le⟩) (by norm_num)
    rw [tG_abs] at h1
    have h2 : ((sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q (D % 24)).v (sinF false w.q (D % 24)).v) (gs.getD p [])) : ℕ) : ℤ) ≤ 262143 := by
      exact_mod_cast hy (D % 24) (Nat.mod_lt _ (by norm_num))
    calc _ ≤ _ := h1
      _ ≤ 2 ^ 21 * 262143 := by linarith
      _ = 2 ^ 39 - 2 ^ 21 := by norm_num
  have e : rG (cnOf n) gs Z im p st g = cutT (cnOf n) g (rowT (cnOf n) Z (tG im (gs.getD p []) st)) := by rw [rG, nthL_eq]
  refine ⟨?_, fun D hD => ?_⟩
  · rw [e, cutT_val hn hg hr (rowT_val hn hZ hd hT hk fun t ht => (hm t ht).2)]
  · have h1 := abs_le.1 (hr D hD)
    norm_num at h1 ⊢
    omega

/-- The cut and the scalars, one term. -/
theorem cut_mul (r c : ℤ) : r * c ≤ 2 ^ 18 * (((r + 2 ^ 17) / 2 ^ 18) * c) + 2 ^ 17 * |c| := by
  have h1 : -2 ^ 17 ≤ r - 2 ^ 18 * ((r + 2 ^ 17) / 2 ^ 18) ∧ r - 2 ^ 18 * ((r + 2 ^ 17) / 2 ^ 18) ≤ 2 ^ 17 := by norm_num; omega
  have h2 : (r - 2 ^ 18 * ((r + 2 ^ 17) / 2 ^ 18)) * c ≤ 2 ^ 17 * |c| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le.2 h1) (abs_nonneg _))
  nlinarith

/-- The real row of a group is the first coordinate of `Yint`, the imaginary one the second. -/
theorem rv_re {p st : ℕ} (hz : ∀ i < waveNum gs p, ∀ j < n, d (2 * (st + i)) j = (z p i j).1 ∧ d (2 * (st + i) + 1) j = (z p i j).2) {y j : ℕ} (hj : j < n) (hy : y < 24) :
    rv d (tG false (gs.getD p []) st) (24 * j + y) = (Yint gs (ctN 32312 24) (snN 32312 24) z p y j).1 := by
  have e1 : (24 * j + y) / 24 = j := by omega
  have e2 : (24 * j + y) % 24 = y := by omega
  rw [rv, tG_sumF, gsum_eq, Yint]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := hz i (Finset.mem_range.1 hi) j hj
  simp only [e1, e2, cosF_z, sinF_z, h.1, h.2, ctN_eq, snN_eq, Wave.sg]
  split_ifs <;> ring
theorem rv_im {p st : ℕ} (hz : ∀ i < waveNum gs p, ∀ j < n, d (2 * (st + i)) j = (z p i j).1 ∧ d (2 * (st + i) + 1) j = (z p i j).2) {y j : ℕ} (hj : j < n) (hy : y < 24) :
    rv d (tG true (gs.getD p []) st) (24 * j + y) = (Yint gs (ctN 32312 24) (snN 32312 24) z p y j).2 := by
  have e1 : (24 * j + y) / 24 = j := by omega
  have e2 : (24 * j + y) % 24 = y := by omega
  rw [rv, tG_sumT, gsum_eq, Yint]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := hz i (Finset.mem_range.1 hi) j hj
  simp only [e1, e2, cosF_z, sinF_z, h.1, h.2, ctN_eq, snN_eq, Wave.sg]
  cases (((gs.getD p []).getD i ⟨0, true⟩).up) <;> simp [notB] <;> ring

theorem scal_sum : ∀ x < 24, |ctv 0| + (|ctv x| + |snv x| + (|ctv (2 * x)| + |snv (2 * x)|) + (|ctv (3 * x)| + |snv (3 * x)|)) ≤ 161721 := by decide

set_option maxHeartbeats 1000000 in
/-- **The faster test is right.** `Z` holds the digits `z` (all below `2^21` in absolute value) in the order turn, wave, part; `rowsOK gs` is one check for the table of waves. -/
theorem posT_sound (hn : 0 < n) (hg : rowsOK gs = true) (hZ : IsPack 32 (30 * n) Z (fun D => d (D % 30) (D / 30) + 2 ^ 21))
    (hd : ∀ k < 30, ∀ j < n, -2 ^ 21 ≤ d k j ∧ d k j < 2 ^ 21)
    (hz : ∀ p < 5, ∀ i < waveNum gs p, ∀ j < n, d (2 * (slot0 gs p + i)) j = (z p i j).1 ∧ d (2 * (slot0 gs p + i) + 1) j = (z p i j).2)
    (h : posT n gs Z a θ = true) :
    ∀ x y j : ℕ, x < 24 → y < 24 → j < n → Vint gs (ctN 32312 24) (snN 32312 24) z 1 x y j + 32312 * a ≤ θ := by
  intro x y j hx hy hj
  obtain ⟨g0, g1, g2, g3, hgs, h15, hrow⟩ := rowsOK_iff hg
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
  have h' : andB (andB (Nat.ble 412316860416 (c0Of a θ)) (Nat.ble (c0Of a θ) 687194767360))
      (xOK (cnOf n) (Nat.add (Nat.mul 32312 (rG (cnOf n) gs Z false 0 0 64)) (Nat.mul (c0Of a θ) (cnOf n).on)) (rG (cnOf n) gs Z false 1 g0.length 4)
        (rG (cnOf n) gs Z false 2 (g0.length + g1.length) 16) (rG (cnOf n) gs Z false 3 (g0.length + g1.length + g2.length) 1)
        (rG (cnOf n) gs Z true 1 g0.length 4) (rG (cnOf n) gs Z true 2 (g0.length + g1.length) 16) (rG (cnOf n) gs Z true 3 (g0.length + g1.length + g2.length) 1)) = true := by
    rw [← t3, ← t2, ← t1]; exact h
  obtain ⟨hc, hx'⟩ := andB_iff.1 h'
  obtain ⟨hc1, hc2⟩ := andB_iff.1 hc
  have hc1 := Nat.le_of_ble_eq_true hc1
  have hc2 := Nat.le_of_ble_eq_true hc2
  -- the constant
  have hK : (2 : ℤ) ^ 18 * (c0Of a θ : ℕ) ≥ 144115209272950784 + 32312 * a - θ - 262143 := by
    have e : c0Of a θ = (144115209272950784 + 32312 * a - θ) / 262144 := by
      show Nat.shiftRight (Nat.sub (Nat.add 144115209272950784 (Nat.mul 32312 a)) θ) 18 = _
      rw [Nat.shiftRight_eq, Nat.shiftRight_eq_div_pow]; rfl
    rw [e] at hc1 ⊢
    push_cast
    omega
  -- the rows
  obtain ⟨w0, y0⟩ := hrow 0 (by norm_num)
  obtain ⟨w1, y1⟩ := hrow 1 (by norm_num)
  obtain ⟨w2, y2⟩ := hrow 2 (by norm_num)
  obtain ⟨w3, y3⟩ := hrow 3 (by norm_num)
  have l0 : (gs.getD 0 []).length = g0.length := by rw [d0]
  have l1 : (gs.getD 1 []).length = g1.length := by rw [d1]
  have l2 : (gs.getD 2 []).length = g2.length := by rw [d2]
  have l3 : (gs.getD 3 []).length = g3.length := by rw [d3]
  have R0 := rG_Gd (Z := Z) (im := false) (p := 0) (st := 0) (g := 64) hn hZ hd (by norm_num) w0 (by omega) y0
  have R1 := rG_Gd (Z := Z) (im := false) (p := 1) (st := g0.length) (g := 4) hn hZ hd (by norm_num) w1 (by omega) y1
  have R2 := rG_Gd (Z := Z) (im := false) (p := 2) (st := g0.length + g1.length) (g := 16) hn hZ hd (by norm_num) w2 (by omega) y2
  have R3 := rG_Gd (Z := Z) (im := false) (p := 3) (st := g0.length + g1.length + g2.length) (g := 1) hn hZ hd (by norm_num) w3 (by omega) y3
  have I1 := rG_Gd (Z := Z) (im := true) (p := 1) (st := g0.length) (g := 4) hn hZ hd (by norm_num) w1 (by omega) y1
  have I2 := rG_Gd (Z := Z) (im := true) (p := 2) (st := g0.length + g1.length) (g := 16) hn hZ hd (by norm_num) w2 (by omega) y2
  have I3 := rG_Gd (Z := Z) (im := true) (p := 3) (st := g0.length + g1.length + g2.length) (g := 1) hn hZ hd (by norm_num) w3 (by omega) y3
  have hon : Gd (24 * n) (Nat.mul (c0Of a θ) (cnOf n).on) 0 (fun _ => (c0Of a θ : ℤ)) (c0Of a θ) (c0Of a θ) := by
    refine ⟨?_, fun D _ => ⟨le_rfl, le_rfl⟩⟩
    have e : (cnOf n).on = rep 40 (24 * n) := repS_eq 40 (24 * n)
    rw [pz_const (by norm_num), Nat.mul_eq, Nat.cast_mul, e]; ring
  have hR := ((R0.mul 32312).add hon).mono (G' := 32312 * 64) (w' := fun D => 32312 * ((rv d (tG false (gs.getD 0 []) 0) D + 2 ^ 17) / 2 ^ 18) + (c0Of a θ : ℤ))
    (lo' := -(32312 * 2097152) + 412316860416) (hi' := 32312 * 2097152 + 687194767360) (by norm_num)
    (by have : (412316860416 : ℤ) ≤ (c0Of a θ : ℕ) := by exact_mod_cast hc1
        norm_num; linarith)
    (by have : ((c0Of a θ : ℕ) : ℤ) ≤ 687194767360 := by exact_mod_cast hc2
        norm_num; linarith) (fun D _ => by norm_num)
  have hD : 24 * j + y < 24 * n := by omega
  have fin := xOK_lt hR (R1.mono (by norm_num) le_rfl le_rfl fun _ _ => rfl) (R2.mono (by norm_num) le_rfl le_rfl fun _ _ => rfl) (R3.mono (by norm_num) le_rfl le_rfl fun _ _ => rfl)
    (I1.mono (by norm_num) le_rfl le_rfl fun _ _ => rfl) (I2.mono (by norm_num) le_rfl le_rfl fun _ _ => rfl) (I3.mono (by norm_num) le_rfl le_rfl fun _ _ => rfl) hx' hD hx
  -- the exact value
  have z0 := hz 0 (by norm_num)
  have z1 := hz 1 (by norm_num)
  have z2 := hz 2 (by norm_num)
  have z3 := hz 3 (by norm_num)
  rw [s0] at z0; rw [s1] at z1; rw [s2] at z2; rw [s3] at z3
  have V : Vint gs (ctN 32312 24) (snN 32312 24) z 1 x y j =
      rv d (tG false (gs.getD 0 []) 0) (24 * j + y) * ctv 0 +
      (rv d (tG false (gs.getD 1 []) g0.length) (24 * j + y) * ctv x + rv d (tG true (gs.getD 1 []) g0.length) (24 * j + y) * -snv x) +
      (rv d (tG false (gs.getD 2 []) (g0.length + g1.length)) (24 * j + y) * ctv (2 * x) +
        rv d (tG true (gs.getD 2 []) (g0.length + g1.length)) (24 * j + y) * -snv (2 * x)) +
      (rv d (tG false (gs.getD 3 []) (g0.length + g1.length + g2.length)) (24 * j + y) * ctv (3 * x) +
        rv d (tG true (gs.getD 3 []) (g0.length + g1.length + g2.length)) (24 * j + y) * -snv (3 * x)) := by
    rw [rv_re z0 hj hy, rv_re z1 hj hy, rv_im z1 hj hy, rv_re z2 hj hy, rv_im z2 hj hy, rv_re z3 hj hy, rv_im z3 hj hy]
    have s00 : snv 0 = 0 := by decide
    have y4 : Yint gs (ctN 32312 24) (snN 32312 24) z 4 y j = (0, 0) := by simp only [Yint, d4, Finset.range_zero, Finset.sum_empty]
    rw [Vint, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, y4]
    simp only [ctN_eq, snN_eq, zero_mul, one_mul, s00]
    ring
  have c0' := cut_mul (rv d (tG false (gs.getD 0 []) 0) (24 * j + y)) (ctv 0)
  have c1 := cut_mul (rv d (tG false (gs.getD 1 []) g0.length) (24 * j + y)) (ctv x)
  have c2 := cut_mul (rv d (tG true (gs.getD 1 []) g0.length) (24 * j + y)) (-snv x)
  have c3 := cut_mul (rv d (tG false (gs.getD 2 []) (g0.length + g1.length)) (24 * j + y)) (ctv (2 * x))
  have c4 := cut_mul (rv d (tG true (gs.getD 2 []) (g0.length + g1.length)) (24 * j + y)) (-snv (2 * x))
  have c5 := cut_mul (rv d (tG false (gs.getD 3 []) (g0.length + g1.length + g2.length)) (24 * j + y)) (ctv (3 * x))
  have c6 := cut_mul (rv d (tG true (gs.getD 3 []) (g0.length + g1.length + g2.length)) (24 * j + y)) (-snv (3 * x))
  have hs := scal_sum x hx
  rw [abs_neg] at c2 c4 c6
  have ct0 : ctv 0 = 32312 := by decide
  rw [V]
  rw [ct0] at c0' hs ⊢
  generalize (rv d (tG false (gs.getD 0 []) 0) (24 * j + y) + 2 ^ 17) / 2 ^ 18 = A0 at *
  generalize (rv d (tG false (gs.getD 1 []) g0.length) (24 * j + y) + 2 ^ 17) / 2 ^ 18 = A1 at *
  generalize (rv d (tG true (gs.getD 1 []) g0.length) (24 * j + y) + 2 ^ 17) / 2 ^ 18 = B1 at *
  generalize (rv d (tG false (gs.getD 2 []) (g0.length + g1.length)) (24 * j + y) + 2 ^ 17) / 2 ^ 18 = A2 at *
  generalize (rv d (tG true (gs.getD 2 []) (g0.length + g1.length)) (24 * j + y) + 2 ^ 17) / 2 ^ 18 = B2 at *
  generalize (rv d (tG false (gs.getD 3 []) (g0.length + g1.length + g2.length)) (24 * j + y) + 2 ^ 17) / 2 ^ 18 = A3 at *
  generalize (rv d (tG true (gs.getD 3 []) (g0.length + g1.length + g2.length)) (24 * j + y) + 2 ^ 17) / 2 ^ 18 = B3 at *
  have c0'' : (32312 : ℤ) = |32312| := by norm_num
  rw [← c0''] at hs
  linarith [hs, c0', c1, c2, c3, c4, c5, c6, fin, hK]

/-- The same in the words of S02's levels: the conclusion of `Lev.PosStmt`. -/
theorem posT_Vz {l : LP} (hH : l.H = 12) (htt : l.tt = 32312) (hn : 0 < n) (hg : rowsOK gs = true) (hZ : IsPack 32 (30 * n) Z (fun D => d (D % 30) (D / 30) + 2 ^ 21))
    (hd : ∀ k < 30, ∀ j < n, -2 ^ 21 ≤ d k j ∧ d k j < 2 ^ 21)
    (hz : ∀ p < 5, ∀ i < waveNum gs p, ∀ j < n, d (2 * (slot0 gs p + i)) j = (z p i j).1 ∧ d (2 * (slot0 gs p + i) + 1) j = (z p i j).2)
    (h : posT n gs Z a θ = true) : ∀ x y j : ℕ, x < 2 * l.H → y < 2 * l.H → j < n → Vz l gs z x y j + l.tt * a ≤ θ := by
  intro x y j hx hy hj
  rw [Vz, htt, hH] at *
  exact posT_sound hn hg hZ hd hz h x y j hx hy hj

end Test

end E99Hoop.Slim.W4
