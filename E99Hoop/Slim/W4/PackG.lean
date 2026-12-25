module

public import E99Hoop.Slim.W4.PosGF
public import E99Hoop.Slim.W4.PosS

@[expose] public section

/-!
# The faster test `posG`: blocks of 1024 bits, one row, one cut

* `pn n w`: the number with the values `w j y`, of any sign, at the bits `1024 j + 42 y` (`y < 24`);
* `rowN_val`: a sum over the waves of a group at all positions `y` and turns; `cutN_val`: the same cut by `2^19` to the nearest integer.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

namespace E99Hoop.Slim.W4

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S02.Lev

/- ### 1. Blocks -/

/-- The number with the values `w j y`, of any sign, at the bits `1024 j + 42 y`. -/
def pn (n : ℕ) (w : ℕ → ℕ → ℤ) : ℤ := pz 1024 n fun j => pz 42 24 (w j)

theorem pn_congr {n : ℕ} {w w' : ℕ → ℕ → ℤ} (h : ∀ j < n, ∀ y < 24, w j y = w' j y) : pn n w = pn n w' := pz_congr fun j hj => pz_congr (h j hj)
theorem pn_add (n : ℕ) (w w' : ℕ → ℕ → ℤ) : pn n (fun j y => w j y + w' j y) = pn n w + pn n w' := by
  unfold pn; rw [← pz_add]; exact pz_congr fun j _ => pz_add _ _ _ _
theorem pn_sub (n : ℕ) (w w' : ℕ → ℕ → ℤ) : pn n (fun j y => w j y - w' j y) = pn n w - pn n w' := by
  unfold pn; rw [← pz_sub]; exact pz_congr fun j _ => pz_sub _ _ _ _
theorem pn_smul (n : ℕ) (a : ℤ) (w : ℕ → ℕ → ℤ) : pn n (fun j y => a * w j y) = a * pn n w := by
  unfold pn; rw [← pz_smul]; exact pz_congr fun j _ => pz_smul _ _ _ _
theorem pn_const (n : ℕ) (a : ℤ) : pn n (fun _ _ => a) = a * ((rep 42 24 : ℕ) * (rep 1024 n : ℕ)) := by
  have h : pn n (fun _ _ => a) = pz 1024 n (fun _ => a * ((rep 42 24 : ℕ) : ℤ)) := pz_congr fun j _ => pz_const (by norm_num) _ _
  rw [h, pz_const (by norm_num)]; ring

theorem rep42 : ((rep 42 24 : ℕ) : ℤ) * (2 ^ 42 - 1) = 2 ^ 1008 - 1 := rep_mul (w := 42) (by norm_num) 24
theorem rep1024 (n : ℕ) : ((rep 1024 n : ℕ) : ℤ) * (2 ^ 1024 - 1) = 2 ^ (1024 * n) - 1 := rep_mul (w := 1024) (by norm_num) n

theorem abs_block {w : ℕ → ℤ} (h : ∀ y < 24, |w y| < 2 ^ 42) : |pz 42 24 w| ≤ 2 ^ 1008 - 1 := by
  have h1 := abs_pz_le (w := 42) (by norm_num) (M := 2 ^ 42 - 1) fun y hy => Int.le_sub_one_of_lt (h y hy)
  have h2 : ((2 : ℤ) ^ 42 - 1) * (rep 42 24 : ℕ) = 2 ^ 1008 - 1 := by rw [← rep42]; ring
  linarith
theorem abs_pn {n : ℕ} {w : ℕ → ℕ → ℤ} (h : ∀ j < n, ∀ y < 24, |w j y| < 2 ^ 42) : |pn n w| < 2 ^ (1024 * n) := by
  have hb : ∀ j < n, |pz 42 24 (w j)| ≤ 2 ^ 1024 - 1 := fun j hj => by
    have h3 : (2 : ℤ) ^ 1008 ≤ 2 ^ 1024 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith [abs_block (h j hj)]
  have h1 := abs_pz_le (w := 1024) (by norm_num) hb
  have h2 : ((2 : ℤ) ^ 1024 - 1) * (rep 1024 n : ℕ) = 2 ^ (1024 * n) - 1 := by rw [← rep1024]; ring
  show |pz 1024 n fun j => pz 42 24 (w j)| < _
  linarith

/- ### 2. The terms -/

theorem cosC_ok : ∀ q < 4, (nthL (SI.mk false 0) cosC q).z = pz 42 24 (fun y => (cosF q y).z) := by decide +kernel
theorem sinC_ok : ∀ q < 4, (nthL (SI.mk false 0) sinC q).z = pz 42 24 (fun y => (sinF false q y).z) := by decide +kernel
theorem pz_neg (w n : ℕ) (f : ℕ → ℤ) : pz w n (fun i => -f i) = -pz w n f := by simp only [pz, neg_mul, Finset.sum_neg_distrib]

theorem cN_z (t : Tn) (hq : t.q < 4) : (cN t).z = pz 42 24 (fun y => (fN t y).z) := by
  obtain ⟨k, cs, b, q⟩ := t
  cases b <;> cases cs
  · exact sinC_ok q hq
  · exact cosC_ok q hq
  · show (negS (nthL (SI.mk false 0) sinC q)).z = pz 42 24 (fun y => (negS (sinF false q y)).z)
    simp only [negS_z, pz_neg]; rw [sinC_ok q hq]
  · show (negS (nthL (SI.mk false 0) cosC q)).z = pz 42 24 (fun y => (negS (cosF q y)).z)
    simp only [negS_z, pz_neg]; rw [cosC_ok q hq]
theorem fN_le (t : Tn) (y : ℕ) : |(fN t y).z| ≤ 2 ^ 15 := by
  obtain ⟨k, cs, b, q⟩ := t
  cases b <;> cases cs
  · exact sinF_le _ _ _
  · exact cosF_le _ _
  · show |(negS (sinF false q y)).z| ≤ _; rw [negS_z, abs_neg]; exact sinF_le _ _ _
  · show |(negS (cosF q y)).z| ≤ _; rw [negS_z, abs_neg]; exact cosF_le _ _
theorem fN_flip (t : Tn) (y : ℕ) : (fN (flipT t) y).z = -(fN t y).z := by
  obtain ⟨k, cs, b, q⟩ := t
  cases b
  · show (negS _).z = _; rw [negS_z]; rfl
  · show _ = -(negS _).z; rw [negS_z, neg_neg]; rfl

theorem shl_z (s : SI) (e : ℕ) : (SI.mk s.ng (Nat.shiftLeft s.v e)).z = s.z * 2 ^ e := by
  rcases s with ⟨_ | _, v⟩ <;> simp [SI.z, Nat.shiftLeft_eq]
theorem teN_m (m0 : ℕ) (t : Tn) : (teN m0 t).m = Nat.shiftLeft m0 (Nat.mul 32 t.k) := by simp only [teN]
theorem teN_c (m0 : ℕ) (t : Tn) : (teN m0 t).c = SI.mk (cN t).ng (Nat.shiftLeft (cN t).v (Nat.sub 1024 (Nat.mul 32 t.k))) := by simp only [teN]

theorem land_slotN {n k x : ℕ} (hn : 0 < n) {u : ℕ → ℤ} (hx : IsPack 32 (32 * n) x u) (h0 : ∀ i < 32 * n, 0 ≤ u i) (h1 : ∀ i < 32 * n, u i < 2 ^ 32) (hk : k < 32) :
    ((Nat.land x (Nat.shiftLeft (cmOf n).m0 (Nat.mul 32 k)) : ℕ) : ℤ) = 2 ^ (32 * k) * pz 1024 n (fun j => u (32 * j + k)) := by
  have e : Nat.land x (Nat.shiftLeft (cmOf n).m0 (Nat.mul 32 k)) = 2 ^ (32 * k) * ((x >>> (32 * k)) &&& ((2 ^ 32 - 1) * rep (32 * 32) n)) := by
    show x &&& ((4294967295 * repS 1024 n) <<< (32 * k)) = _
    rw [repS_eq, Nat.shiftLeft_eq, mul_comm _ (2 ^ (32 * k)), LPack.and_shift]
    norm_num
  have h2 := hx.drop h0 h1 k
  have h3 := h2.pick (k := 32) (s := 0) (m := 32) (c := n) (by norm_num) (by norm_num) (fun i hi => h0 _ (by omega)) (fun i hi => h1 _ (by omega)) (by omega) (by norm_num)
    (fun i hi => by simpa using h1 (k + 32 * i) (by omega))
  rw [Nat.shiftRight_zero] at h3
  unfold IsPack at h3
  rw [e, Nat.cast_mul, h3, Nat.cast_pow, Nat.cast_ofNat, pz]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  show u (k + 32 * i) / 2 ^ 0 * _ = _
  rw [pow_zero, Int.ediv_one, add_comm k (32 * i)]

theorem te_valN {n : ℕ} (hn : 0 < n) {x : ℕ} {u : ℕ → ℤ} (hx : IsPack 32 (32 * n) x u) (h0 : ∀ i < 32 * n, 0 ≤ u i) (h1 : ∀ i < 32 * n, u i < 2 ^ 32) {t : Tn}
    (hk : t.k < 32) (hq : t.q < 4) : ((Nat.land x (teN (cmOf n).m0 t).m : ℕ) : ℤ) * (teN (cmOf n).m0 t).c.z =
      2 ^ 1024 * pn n (fun j y => u (32 * j + t.k) * (fN t y).z) := by
  rw [teN_m, teN_c, land_slotN hn hx h0 h1 hk, shl_z, cN_z t hq, Nat.sub_eq, Nat.mul_eq]
  have h : pn n (fun j y => u (32 * j + t.k) * (fN t y).z) = pz 42 24 (fun y => (fN t y).z) * pz 1024 n (fun j => u (32 * j + t.k)) := by
    rw [← pz_smul]
    exact pz_congr fun j _ => by rw [pz_smul, mul_comm]
  rw [h, show (2 : ℤ) ^ 1024 = 2 ^ (32 * t.k) * 2 ^ (1024 - 32 * t.k) by rw [← pow_add]; congr 1; omega]
  ring

/-- A term is small beside the guard. -/
theorem te_leN {n : ℕ} (hn : 0 < n) {x : ℕ} {u : ℕ → ℤ} (hx : IsPack 32 (32 * n) x u) (h0 : ∀ i < 32 * n, 0 ≤ u i) (h1 : ∀ i < 32 * n, u i < 2 ^ 23) {t : Tn}
    (hk : t.k < 32) (hq : t.q < 4) : Nat.land x (teN (cmOf n).m0 t).m * (teN (cmOf n).m0 t).c.v ≤ 2 ^ 1024 * (2 ^ 1005 * rep 1024 n) := by
  have h := te_valN hn hx h0 (fun i hi => (h1 i hi).trans (by norm_num)) hk hq
  have h2 : (((Nat.land x (teN (cmOf n).m0 t).m * (teN (cmOf n).m0 t).c.v : ℕ)) : ℤ) = |((Nat.land x (teN (cmOf n).m0 t).m : ℕ) : ℤ) * (teN (cmOf n).m0 t).c.z| := by
    rw [abs_mul, SIabs, abs_of_nonneg (Int.natCast_nonneg _), Nat.cast_mul]
  have hr : 2 ^ 38 * rep 42 24 ≤ 2 ^ 1005 := by decide +kernel
  have hr' : (2 : ℤ) ^ 38 * (rep 42 24 : ℕ) ≤ 2 ^ 1005 := by exact_mod_cast hr
  have h3 : |pn n (fun j y => u (32 * j + t.k) * (fN t y).z)| ≤ 2 ^ 1005 * (rep 1024 n : ℕ) := by
    refine abs_pz_le (w := 1024) (by norm_num) fun j hj => ?_
    have hj' : 32 * j + t.k < 32 * n := by omega
    refine (abs_pz_le (w := 42) (by norm_num) (M := 2 ^ 38) fun y _ => ?_).trans hr'
    rw [abs_mul, abs_of_nonneg (h0 _ hj')]
    calc u (32 * j + t.k) * |(fN t y).z| ≤ 2 ^ 23 * 2 ^ 15 := mul_le_mul (h1 _ hj').le (fN_le _ _) (abs_nonneg _) (by positivity)
      _ = 2 ^ 38 := by norm_num
  have h4 : (((Nat.land x (teN (cmOf n).m0 t).m * (teN (cmOf n).m0 t).c.v : ℕ)) : ℤ) ≤ ((2 ^ 1024 * (2 ^ 1005 * rep 1024 n) : ℕ) : ℤ) := by
    rw [h2, h, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ 1024), Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  exact_mod_cast h4

/- ### 3. A row -/

/-- The digits times the scalars, summed over the terms, at the turn `j` and the position `y`. -/
def rvN (d : ℕ → ℕ → ℤ) (T : List Tn) (j y : ℕ) : ℤ := (T.map fun t : Tn => d t.k j * (fN t y).z).sum

variable {n Z : ℕ} {u : ℕ → ℤ} {d : ℕ → ℕ → ℤ} {T : List Tn}

theorem zb_pack (hn : 0 < n) : IsPack 32 (32 * n) (cmOf n).zb (fun D => if D % 32 < 30 then 2 ^ 22 else 0) := by
  have h1 := rep_pack (w := 32 * 32) (by norm_num) n
  have h2 := (const_pack (w := 32) (by norm_num) 30 4194304).pad (m := 32) (by norm_num)
  have h3 := h1.nest h2
  have e : (cmOf n).zb = rep (32 * 32) n * (4194304 * rep 32 30) := by
    show Nat.mul 4194304 (Nat.mul (repS 32 30) (repS 1024 n)) = _
    rw [repS_eq, repS_eq]; show 4194304 * (rep 32 30 * rep 1024 n) = rep 1024 n * (4194304 * rep 32 30); ring
  rw [e]
  refine h3.congr fun D _ => ?_
  simp only [one_mul]
  split_ifs <;> norm_num

theorem a0_val (n : ℕ) : ((cmOf n).a0 : ℤ) = 2 ^ 1024 * (64 * 2 ^ (1024 * n) + (2 ^ 41 + 2 ^ 18) * ((rep 42 24 : ℕ) * (rep 1024 n : ℕ))) := by
  have e : (cmOf n).a0 = (64 * 2 ^ (1024 * n) + 2199023517696 * (rep 42 24 * rep 1024 n)) * 2 ^ 1024 := by
    show Nat.shiftLeft (Nat.add (Nat.mul 64 (Nat.shiftLeft 1 (Nat.mul 1024 n))) (Nat.mul 2199023517696 (Nat.mul (repS 42 24) (repS 1024 n)))) 1024 = _
    rw [repS_eq, repS_eq]
    show ((64 * (1 <<< (1024 * n)) + 2199023517696 * (rep 42 24 * rep 1024 n)) <<< 1024 : ℕ) = _
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
  rw [e]
  generalize rep 42 24 = o
  generalize rep 1024 n = R
  generalize 1024 * n = m
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, mul_comm]
  norm_num

/-- The guard is more than 32 terms. -/
theorem a0_ge (n : ℕ) : 32 * (2 ^ 1024 * (2 ^ 1005 * rep 1024 n)) ≤ (cmOf n).a0 := by
  have h1 := rep1024 n
  have hRp : (0 : ℤ) ≤ (rep 1024 n : ℕ) := Int.natCast_nonneg _
  have hop : (0 : ℤ) ≤ (rep 42 24 : ℕ) := Int.natCast_nonneg _
  have h2 := a0_val n
  have key : ((32 * (2 ^ 1024 * (2 ^ 1005 * rep 1024 n)) : ℕ) : ℤ) ≤ ((cmOf n).a0 : ℤ) := by
    rw [h2, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    clear h2
    generalize ((rep 1024 n : ℕ) : ℤ) = R at *
    generalize ((rep 42 24 : ℕ) : ℤ) = o at *
    generalize (2 : ℤ) ^ (1024 * n) = U at *
    have h3 : (0 : ℤ) ≤ (2 ^ 41 + 2 ^ 18) * (o * R) := mul_nonneg (by norm_num) (mul_nonneg hop hRp)
    have h4 : (32 * 2 ^ 1005 : ℤ) ≤ 64 * (2 ^ 1024 - 1) := by norm_num
    have h5 : (32 * 2 ^ 1005 : ℤ) * R ≤ 64 * (2 ^ 1024 - 1) * R := mul_le_mul_of_nonneg_right h4 hRp
    have h6 : 64 * ((2 : ℤ) ^ 1024 - 1) * R = 64 * (U - 1) := by rw [← h1]; ring
    have h7 : (32 * 2 ^ 1005 : ℤ) * R ≤ 64 * U + (2 ^ 41 + 2 ^ 18) * (o * R) := by linarith
    calc 32 * ((2 : ℤ) ^ 1024 * (2 ^ 1005 * R)) = 2 ^ 1024 * (32 * 2 ^ 1005 * R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h7 (pow_nonneg (by norm_num) _)
  exact_mod_cast key

theorem pn_list (n : ℕ) (S : List Tn) (h : Tn → ℕ → ℕ → ℤ) : (S.map fun t => pn n (h t)).sum = pn n fun j y => (S.map fun t => h t j y).sum := by
  induction S with
  | nil => simp [pn, pz]
  | cons t S ih => simp only [List.map_cons, List.sum_cons]; rw [ih, ← pn_add]

/-- The bias taken away, term by term. -/
theorem row_neg (hn : 0 < n) (hk : ∀ t ∈ T, t.k < 30) (hq : ∀ t ∈ T, t.q < 4) :
    ((T.map flipT).map (teN (cmOf n).m0)).map (fun t => ((Nat.land (cmOf n).zb t.m : ℕ) : ℤ) * t.c.z) = T.map fun t => 2 ^ 1024 * pn n (fun _ y => -(2 ^ 22 * (fN t y).z)) := by
  have hzb := zb_pack hn
  have hzb0 : ∀ i < 32 * n, (0 : ℤ) ≤ (if i % 32 < 30 then 2 ^ 22 else 0) := fun i _ => by split_ifs <;> norm_num
  have hzb1 : ∀ i < 32 * n, (if i % 32 < 30 then (2 : ℤ) ^ 22 else 0) < 2 ^ 32 := fun i _ => by split_ifs <;> norm_num
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun t ht => ?_
  have hk' : (flipT t).k < 30 := hk t ht
  have h3 : ((Nat.land (cmOf n).zb (teN (cmOf n).m0 (flipT t)).m : ℕ) : ℤ) * (teN (cmOf n).m0 (flipT t)).c.z =
      2 ^ 1024 * pn n (fun j y => (if (32 * j + (flipT t).k) % 32 < 30 then 2 ^ 22 else 0) * (fN (flipT t) y).z) :=
    te_valN hn hzb hzb0 hzb1 (hk'.trans (by norm_num)) (hq t ht)
  have key : pn n (fun j y => (if (32 * j + (flipT t).k) % 32 < 30 then 2 ^ 22 else 0) * (fN (flipT t) y).z) = pn n (fun _ y => -(2 ^ 22 * (fN t y).z)) :=
    pn_congr fun j _ y _ => by rw [if_pos (by omega), fN_flip]; ring
  simp only [Function.comp_apply]
  rw [h3, key]
/-- The digits with their bias, term by term. -/
theorem row_pos (hn : 0 < n) (hZ : IsPack 32 (32 * n) Z u) (hu0 : ∀ i < 32 * n, 0 ≤ u i) (hu1 : ∀ i < 32 * n, u i < 2 ^ 23)
    (hd : ∀ k < 30, ∀ j < n, u (32 * j + k) = d k j + 2 ^ 22) (hk : ∀ t ∈ T, t.k < 30) (hq : ∀ t ∈ T, t.q < 4) :
    (T.map (teN (cmOf n).m0)).map (fun t => ((Nat.land Z t.m : ℕ) : ℤ) * t.c.z) = T.map fun t => 2 ^ 1024 * pn n (fun j y => (d t.k j + 2 ^ 22) * (fN t y).z) := by
  rw [List.map_map]
  refine List.map_congr_left fun t ht => ?_
  have h3 := te_valN hn hZ hu0 (fun i hi => (hu1 i hi).trans (by norm_num)) ((hk t ht).trans (by norm_num)) (hq t ht)
  have key : pn n (fun j y => u (32 * j + t.k) * (fN t y).z) = pn n (fun j y => (d t.k j + 2 ^ 22) * (fN t y).z) :=
    pn_congr fun j hj y _ => by rw [hd _ (hk t ht) j hj]
  simp only [Function.comp_apply]
  rw [h3, key]

/-- Both sums run: no step of either goes below zero. -/
theorem row_acc (hn : 0 < n) (hZ : IsPack 32 (32 * n) Z u) (hu0 : ∀ i < 32 * n, 0 ≤ u i) (hu1 : ∀ i < 32 * n, u i < 2 ^ 23) (hT : T.length ≤ 16) (hk : ∀ t ∈ T, t.k < 30)
    (hq : ∀ t ∈ T, t.q < 4) : ((rowN (cmOf n) Z T : ℕ) : ℤ) = ((cmOf n).a0 : ℤ) + (((T.map flipT).map (teN (cmOf n).m0)).map (fun t => ((Nat.land (cmOf n).zb t.m : ℕ) : ℤ) * t.c.z)).sum +
      ((T.map (teN (cmOf n).m0)).map (fun t => ((Nat.land Z t.m : ℕ) : ℤ) * t.c.z)).sum := by
  have hzb := zb_pack hn
  have hzb0 : ∀ i < 32 * n, (0 : ℤ) ≤ (if i % 32 < 30 then 2 ^ 22 else 0) := fun i _ => by split_ifs <;> norm_num
  have hzb1 : ∀ i < 32 * n, (if i % 32 < 30 then (2 : ℤ) ^ 22 else 0) < 2 ^ 23 := fun i _ => by split_ifs <;> norm_num
  have l1 : ∀ t ∈ (T.map flipT).map (teN (cmOf n).m0), Nat.land (cmOf n).zb t.m * t.c.v ≤ 2 ^ 1024 * (2 ^ 1005 * rep 1024 n) := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
    exact te_leN hn hzb hzb0 hzb1 (t := flipT s') ((hk s' hs').trans (by norm_num)) (hq s' hs')
  have l2 : ∀ t ∈ T.map (teN (cmOf n).m0), Nat.land Z t.m * t.c.v ≤ 2 ^ 1024 * (2 ^ 1005 * rep 1024 n) := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact te_leN hn hZ hu0 hu1 ((hk s hs).trans (by norm_num)) (hq s hs)
  have hB32 := a0_ge n
  have e : rowN (cmOf n) Z T = accT Z (T.map (teN (cmOf n).m0)) (accT (cmOf n).zb ((T.map flipT).map (teN (cmOf n).m0)) (cmOf n).a0) := by
    unfold rowN
    rw [mapL_eq, mapL_eq, mapL_eq]
  have n1 : ((T.map flipT).map (teN (cmOf n).m0)).length = T.length := by rw [List.length_map, List.length_map]
  have n2 : (T.map (teN (cmOf n).m0)).length = T.length := List.length_map _
  rw [e]
  generalize 2 ^ 1024 * (2 ^ 1005 * rep 1024 n) = B at l1 l2 hB32
  generalize (T.map flipT).map (teN (cmOf n).m0) = L1 at l1 n1 ⊢
  generalize T.map (teN (cmOf n).m0) = L2 at l2 n2 ⊢
  generalize (cmOf n).a0 = a0 at hB32 ⊢
  have h16 : T.length * B ≤ 16 * B := Nat.mul_le_mul_right _ hT
  have h1 := accT_int (Z := (cmOf n).zb) (B := B) L1 a0 l1 (by rw [n1]; omega)
  have h1' := h1.2
  rw [n1] at h1'
  have h2 := accT_int (Z := Z) (B := B) L2 (accT (cmOf n).zb L1 a0) l2 (by
    rw [n2]
    generalize accT (cmOf n).zb L1 a0 = acc1 at h1' ⊢
    generalize T.length * B = TB at h1' h16 ⊢
    omega)
  rw [h2.1, h1.1]

/-- **A row**: 64 above the blocks with the sums over the waves, all shifted by one turn. -/
theorem rowN_val (hn : 0 < n) (hZ : IsPack 32 (32 * n) Z u) (hu0 : ∀ i < 32 * n, 0 ≤ u i) (hu1 : ∀ i < 32 * n, u i < 2 ^ 23)
    (hd : ∀ k < 30, ∀ j < n, u (32 * j + k) = d k j + 2 ^ 22) (hT : T.length ≤ 16) (hk : ∀ t ∈ T, t.k < 30) (hq : ∀ t ∈ T, t.q < 4) :
    ((rowN (cmOf n) Z T : ℕ) : ℤ) = 2 ^ 1024 * (64 * 2 ^ (1024 * n) + pn n (fun j y => 2 ^ 41 + 2 ^ 18 + rvN d T j y)) := by
  have hc := pn_const n (2 ^ 41 + 2 ^ 18)
  have hsum : pn n (fun j y => (T.map fun t => -(2 ^ 22 * (fN t y).z)).sum) + pn n (fun j y => (T.map fun t => (d t.k j + 2 ^ 22) * (fN t y).z).sum) = pn n (rvN d T) := by
    rw [← pn_add]
    refine pn_congr fun j _ y _ => ?_
    rw [rvN, ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    ring
  rw [row_acc hn hZ hu0 hu1 hT hk hq, a0_val, row_neg hn hk hq, row_pos hn hZ hu0 hu1 hd hk hq, list_mul_sum, list_mul_sum, pn_list, pn_list, pn_add, hc]
  generalize (2 : ℤ) ^ 1024 = Q
  linear_combination Q * hsum

/- ### 4. The cut -/

/-- A mask in every block after a shift by 19 bits. -/
theorem cut_blocks {n Y μ : ℕ} (hμ : μ < 2 ^ 1005) {B : ℕ → ℤ} (hY : IsPack 1024 n Y B) (h0 : ∀ j < n, 0 ≤ B j) (h1 : ∀ j < n, B j < 2 ^ 1024) :
    IsPack 1024 n ((Y >>> 19) &&& (μ * rep 1024 n)) (fun j => (((B j).toNat >>> 19 &&& μ : ℕ) : ℤ)) := by
  have hμ' : μ < 2 ^ 1024 := hμ.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
  have hN := natsum_pack 1024 n fun j => (B j).toNat >>> 19 &&& μ
  have e : (Y >>> 19) &&& (μ * rep 1024 n) = ∑ i ∈ Finset.range n, ((B i).toNat >>> 19 &&& μ) * 2 ^ (1024 * i) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, natsum_bit (by norm_num) _ n (fun j _ => Nat.and_le_right.trans_lt hμ'),
      (const_pack (w := 1024) (by norm_num) n μ).testBit (by norm_num) (fun _ _ => Int.natCast_nonneg _) (fun _ _ => by exact_mod_cast hμ'), Nat.testBit_and,
      Nat.testBit_shiftRight, Int.toNat_natCast]
    by_cases hb : μ.testBit (i % 1024) = true
    · have hr : i % 1024 < 1005 := by
        by_contra hc
        rw [Nat.testBit_lt_two_pow (hμ.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hc)))] at hb
        exact Bool.false_ne_true hb
      rw [hY.testBit (by norm_num) h0 h1, show (19 + i) / 1024 = i / 1024 by omega, show (19 + i) % 1024 = 19 + i % 1024 by omega, hb]
      simp only [Bool.and_true]
      generalize decide (i / 1024 < n) = p
      generalize (B (i / 1024)).toNat.testBit (19 + i % 1024) = q
      cases p <;> cases q <;> rfl
    · have hb' : μ.testBit (i % 1024) = false := by simpa using hb
      rw [hb']; simp only [Bool.and_false]
  rw [e]
  exact hN

theorem cutN_val (hn : 0 < n) {g : ℕ} (hg : 1 ≤ g) {x : ℕ} {r : ℕ → ℕ → ℤ} (hr : ∀ j < n, ∀ y < 24, |r j y| ≤ 2 ^ 40)
    (hx : (x : ℤ) = 2 ^ 1024 * (64 * 2 ^ (1024 * n) + pn n (fun j y => 2 ^ 41 + 2 ^ 18 + r j y))) :
    ((cutN (cmOf n) g x : ℕ) : ℤ) = g * 2 ^ (1024 * n) + pn n (fun j y => (r j y + 2 ^ 18) / 2 ^ 19) := by
  set e : ℕ → ℕ → ℤ := fun j y => 2 ^ 41 + 2 ^ 18 + r j y with he
  have he0 : ∀ j < n, ∀ y < 24, 0 ≤ e j y ∧ e j y < 2 ^ 42 := fun j hj y hy => by
    have := abs_le.1 (hr j hj y hy)
    simp only [he]
    constructor <;> linarith [this.1, this.2]
  -- the blocks: n turns and one more with 64
  set B : ℕ → ℤ := fun j => if j < n then pz 42 24 (e j) else 64 with hB
  have hb0 : ∀ j < n, 0 ≤ pz 42 24 (e j) := fun j hj => Finset.sum_nonneg fun y hy => mul_nonneg (he0 j hj y (Finset.mem_range.1 hy)).1 (by positivity)
  have hb1 : ∀ j < n, pz 42 24 (e j) < 2 ^ 1024 := fun j hj => by
    have h1 := abs_block fun y hy => abs_lt.2 ⟨by linarith [(he0 j hj y hy).1], (he0 j hj y hy).2⟩
    have h2 : (2 : ℤ) ^ 1008 ≤ 2 ^ 1024 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith [(abs_le.1 h1).2]
  have hB0 : ∀ j < n + 1, 0 ≤ B j := fun j hj => by
    by_cases h : j < n
    · simp only [hB, if_pos h]; exact hb0 j h
    · simp only [hB, if_neg h]; norm_num
  have hB1 : ∀ j < n + 1, B j < 2 ^ 1024 := fun j hj => by
    by_cases h : j < n
    · simp only [hB, if_pos h]; exact hb1 j h
    · simp only [hB, if_neg h]; norm_num
  have hY : pz 1024 (n + 1) B = 64 * 2 ^ (1024 * n) + pn n e := by
    rw [pz, Finset.sum_range_succ, ← pz, add_comm]
    congr 1
    · simp only [hB, lt_irrefl, if_false]
    · exact pz_congr fun j hj => by simp only [hB, if_pos hj]
  have hY0 : 0 ≤ pz 1024 (n + 1) B := Finset.sum_nonneg fun i hi => mul_nonneg (hB0 i (Finset.mem_range.1 hi)) (by positivity)
  obtain ⟨Y, hYn⟩ := Int.eq_ofNat_of_zero_le hY0
  have hxY : x = 2 ^ 1024 * Y := by
    have : (x : ℤ) = ((2 ^ 1024 * Y : ℕ) : ℤ) := by rw [hx, ← hY, hYn, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact_mod_cast this
  have hYp : IsPack 1024 (n + 1) Y B := hYn.symm
  have hsh : x >>> 1043 = Y >>> 19 := by
    rw [hxY, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, show 2 ^ 1043 = 2 ^ 1024 * 2 ^ 19 by rw [← pow_add], Nat.mul_div_mul_left _ _ (by positivity)]
  have hu1 : rep 1024 (n + 1) = rep 1024 n + 2 ^ (1024 * n) := by
    have h1 := rep_pack (w := 1024) (by norm_num) (n + 1)
    have h2 := rep_pack (w := 1024) (by norm_num) n
    unfold IsPack at h1 h2
    have : ((rep 1024 (n + 1) : ℕ) : ℤ) = ((rep 1024 n + 2 ^ (1024 * n) : ℕ) : ℤ) := by
      rw [h1, Finset.sum_range_succ, ← h2]; push_cast; ring
    exact_mod_cast this
  have hml : (cmOf n).ml = 8388607 * rep 42 24 * rep 1024 (n + 1) := by
    show Nat.mul 8388607 (Nat.mul (repS 42 24) (Nat.add (repS 1024 n) (Nat.shiftLeft 1 (Nat.mul 1024 n)))) = _
    rw [repS_eq, repS_eq, hu1]
    show 8388607 * (rep 42 24 * (rep 1024 n + 1 <<< (1024 * n))) = _
    rw [Nat.shiftLeft_eq, one_mul]; ring
  have hm := cut_blocks (n := n + 1) (μ := 8388607 * rep 42 24) (by decide +kernel) hYp hB0 hB1
  -- every block
  have hbl : ∀ j < n, (((B j).toNat >>> 19 &&& (8388607 * rep 42 24) : ℕ) : ℤ) = pz 42 24 (fun y => e j y / 2 ^ 19) := fun j hj => by
    have hp : IsPack 42 24 (B j).toNat (e j) := by
      show (((B j).toNat : ℕ) : ℤ) = pz 42 24 (e j)
      rw [Int.toNat_of_nonneg (hB0 j (by omega))]; simp only [hB, if_pos hj]
    have h2 := hp.mask (s := 19) (m := 23) (by norm_num) (fun y hy => (he0 j hj y hy).1) (fun y hy => (he0 j hj y hy).2) (by norm_num) (fun y hy => (he0 j hj y hy).2)
    exact h2
  have hlast : (((B n).toNat >>> 19 &&& (8388607 * rep 42 24) : ℕ) : ℤ) = 0 := by
    have h64 : (B n).toNat = 64 := by simp only [hB, lt_irrefl, if_false]; rfl
    rw [h64, show 64 >>> 19 = 0 from rfl, Nat.zero_and]; rfl
  have hR := rep1024 n
  have hkf : (((cmOf n).kf g : ℕ) : ℤ) = g * 2 ^ (1024 * n) - 2 ^ 22 * ((rep 42 24 : ℕ) * (rep 1024 n : ℕ)) := by
    have e1 : (cmOf n).kf g = g * 2 ^ (1024 * n) - 4194304 * (rep 42 24 * rep 1024 n) := by
      show Nat.sub (Nat.mul g (Nat.shiftLeft 1 (Nat.mul 1024 n))) (Nat.mul 4194304 (Nat.mul (repS 42 24) (repS 1024 n))) = _
      rw [repS_eq, repS_eq]
      show g * (1 <<< (1024 * n)) - 4194304 * (rep 42 24 * rep 1024 n) = _
      rw [Nat.shiftLeft_eq, one_mul]
    have hle : 4194304 * (rep 42 24 * rep 1024 n) ≤ g * 2 ^ (1024 * n) := by
      have hr : 4194304 * rep 42 24 ≤ 2 ^ 1024 - 1 := by decide +kernel
      have h3 : ((4194304 * (rep 42 24 * rep 1024 n) : ℕ) : ℤ) ≤ ((g * 2 ^ (1024 * n) : ℕ) : ℤ) := by
        have h4 : ((4194304 * rep 42 24 : ℕ) : ℤ) ≤ 2 ^ 1024 - 1 := by
          have := (Nat.cast_le (α := ℤ)).2 hr
          rw [Nat.cast_sub (Nat.one_le_two_pow)] at this
          exact_mod_cast this
        have h5 : ((4194304 * rep 42 24 : ℕ) : ℤ) * (rep 1024 n : ℕ) ≤ (2 ^ 1024 - 1) * (rep 1024 n : ℕ) := mul_le_mul_of_nonneg_right h4 (Int.natCast_nonneg _)
        have h6 : (2 : ℤ) ^ (1024 * n) ≤ g * 2 ^ (1024 * n) := by
          have : (1 : ℤ) ≤ g := by exact_mod_cast hg
          nlinarith [(by positivity : (0 : ℤ) < 2 ^ (1024 * n))]
        have h7 : ((2 : ℤ) ^ 1024 - 1) * (rep 1024 n : ℕ) = 2 ^ (1024 * n) - 1 := by rw [← hR]; ring
        push_cast at h5 ⊢
        linarith
      exact_mod_cast h3
    rw [e1, Nat.cast_sub hle]
    push_cast; ring
  have e1 : cutN (cmOf n) g x = ((Y >>> 19) &&& (8388607 * rep 42 24 * rep 1024 (n + 1))) + (cmOf n).kf g := by
    show ((x >>> 1043) &&& (cmOf n).ml) + (cmOf n).kf g = _
    rw [hsh, hml]
  have hc := pn_const n (2 ^ 22)
  unfold IsPack at hm
  rw [e1, Nat.cast_add, hkf, hm, Finset.sum_range_succ]
  beta_reduce
  rw [hlast, zero_mul, add_zero]
  have e2 : ∑ j ∈ Finset.range n, (((B j).toNat >>> 19 &&& (8388607 * rep 42 24) : ℕ) : ℤ) * 2 ^ (1024 * j) = pn n (fun j y => e j y / 2 ^ 19) :=
    Finset.sum_congr rfl fun j hj => by rw [hbl j (Finset.mem_range.1 hj)]
  have e3 : pn n (fun j y => e j y / 2 ^ 19) = pn n (fun j y => (r j y + 2 ^ 18) / 2 ^ 19) + pn n (fun _ _ => 2 ^ 22) := by
    rw [← pn_add]
    refine pn_congr fun j hj y hy => ?_
    simp only [he]
    rw [show (2 : ℤ) ^ 41 + 2 ^ 18 + r j y = r j y + 2 ^ 18 + 2 ^ 22 * 2 ^ 19 by ring, Int.add_mul_ediv_right _ _ (by positivity)]
  rw [e2, e3, hc]
  ring

end E99Hoop.Slim.W4
