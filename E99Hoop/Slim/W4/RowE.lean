module

public import E99Hoop.Slim.W4.PosEF
public import E99Hoop.Slim.W4.PosHS

@[expose] public section

/-!
# The rows of the test with short products

`rowE_val`: a row is 64 above the blocks with `2^41 +` the exact sum over the waves of the group of a digit times its scalars `clE` (cosines in the lanes 0 … 12, sines in the lanes 13 … 23).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

namespace E99Hoop.Slim.W4.E

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S02.Lev
open E99Hoop.Slim.W4.H

/- ### 1. Sums of products -/

theorem SI_pos (v : ℕ) : (SI.mk false v).z = (v : ℤ) := by simp [SI.z]
theorem SI_neg (v : ℕ) : (SI.mk true v).z = -(v : ℤ) := by simp [SI.z]

theorem stepX_int {t : Tx} {acc : ℕ} (h : t.x * t.c.v ≤ acc) : ((stepX acc t : ℕ) : ℤ) = acc + (t.x : ℤ) * t.c.z := by
  obtain ⟨x, ⟨ng, v⟩⟩ := t
  cases ng
  · show ((acc + x * v : ℕ) : ℤ) = acc + (x : ℤ) * (SI.mk false v).z
    rw [SI_pos, Nat.cast_add, Nat.cast_mul]
  · show ((acc - x * v : ℕ) : ℤ) = acc + (x : ℤ) * (SI.mk true v).z
    rw [SI_neg, Nat.cast_sub h, Nat.cast_mul]; ring

theorem accX_int {B : ℕ} : ∀ (T : List Tx) (acc : ℕ), (∀ t ∈ T, t.x * t.c.v ≤ B) → T.length * B ≤ acc →
    ((accX T acc : ℕ) : ℤ) = acc + (T.map fun t : Tx => (t.x : ℤ) * t.c.z).sum ∧ acc ≤ accX T acc + T.length * B
  | [], acc, _, _ => by simp [accX]
  | t :: T, acc, h, hl => by
    have ht := h t List.mem_cons_self
    simp only [List.length_cons, Nat.succ_mul] at hl
    have hs := stepX_int (t := t) (acc := acc) (ht.trans (by omega))
    have hz : |(t.x : ℤ) * t.c.z| ≤ (B : ℤ) := by
      rw [abs_mul, SIabs, abs_of_nonneg (Int.natCast_nonneg _)]
      exact_mod_cast ht
    have hz' := abs_le.1 hz
    have h1 : T.length * B ≤ stepX acc t := by
      have h5 : ((T.length * B : ℕ) : ℤ) ≤ ((stepX acc t : ℕ) : ℤ) := by
        rw [hs]
        have h6 : ((T.length * B + B : ℕ) : ℤ) ≤ acc := by exact_mod_cast hl
        rw [Nat.cast_add] at h6; linarith
      exact_mod_cast h5
    have ih := accX_int T (stepX acc t) (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')) h1
    have e : accX (t :: T) acc = accX T (stepX acc t) := rfl
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [ih.1, hs, List.map_cons, List.sum_cons]; ring
    · have h2 := ih.2
      have h3 : (acc : ℤ) ≤ ((stepX acc t : ℕ) : ℤ) + B := by rw [hs]; linarith [hz'.1]
      have h4 : acc ≤ stepX acc t + B := by exact_mod_cast h3
      simp only [List.length_cons, Nat.succ_mul]
      omega

/- ### 2. One digit, its scalars -/

variable {n Z : ℕ} {u : ℕ → ℤ} {d : ℕ → ℕ → ℤ}

theorem digE_val (hn : 0 < n) (hx : IsPack 32 (32 * n) Z u) (h0 : ∀ i < 32 * n, 0 ≤ u i) (h1 : ∀ i < 32 * n, u i < 2 ^ 32) {k : ℕ} (hk : k < 32) :
    ((digE (ceOf n).m0 Z k : ℕ) : ℤ) = pz 1024 n (fun j => u (32 * j + k)) := by
  have e : digE (ceOf n).m0 Z k = (Z >>> (32 * k)) &&& ((2 ^ 32 - 1) * rep (32 * 32) n) := by
    show (Z >>> (32 * k)) &&& (4294967295 * repR n n) = _
    rw [repR_eq]
    norm_num
  have h2 := hx.drop h0 h1 k
  have h3 := h2.pick (k := 32) (s := 0) (m := 32) (c := n) (by norm_num) (by norm_num) (fun i hi => h0 _ (by omega)) (fun i hi => h1 _ (by omega)) (by omega) (by norm_num)
    (fun i hi => by simpa using h1 (k + 32 * i) (by omega))
  rw [Nat.shiftRight_zero] at h3
  unfold IsPack at h3
  rw [e, h3, pz]
  refine Finset.sum_congr rfl fun i _ => ?_
  show u (k + 32 * i) / 2 ^ 0 * _ = _
  rw [pow_zero, Int.ediv_one, add_comm k (32 * i)]

/-- The scalar of a wave in the lane `l`. -/
def clE (w : PairCert.Wave) (l : ℕ) : ℤ := if l ≤ 12 then ctv (w.q * l) else if w.up = true then snv (w.q * (l - 12)) else -snv (w.q * (l - 12))

theorem cE_z {w : PairCert.Wave} (hq : w.q < 4) : (cE w).z = pz 42 24 (clE w) := by
  obtain ⟨q, up⟩ := w
  have h : ∀ q < 4, (cE ⟨q, true⟩).z = pz 42 24 (clE ⟨q, true⟩) ∧ (cE ⟨q, false⟩).z = pz 42 24 (clE ⟨q, false⟩) := by decide +kernel
  cases up
  · exact (h q hq).2
  · exact (h q hq).1
theorem clE_le (w : PairCert.Wave) (l : ℕ) : |clE w l| ≤ 2 ^ 15 := by
  unfold clE
  split_ifs
  · exact (ctv_le _).trans (by norm_num)
  · exact (ctv_le _).trans (by norm_num)
  · rw [abs_neg]; exact (ctv_le _).trans (by norm_num)

theorem dig_mul {D : ℕ} {v : ℕ → ℤ} (hD : (D : ℤ) = pz 1024 n v) {c : SI} {f : ℕ → ℤ} (hc : c.z = pz 42 24 f) : (D : ℤ) * c.z = pn n fun j l => v j * f l := by
  have h : pn n (fun j l => v j * f l) = pz 42 24 f * pz 1024 n v := by
    rw [← pz_smul]
    exact pz_congr fun j _ => by rw [pz_smul, mul_comm]
  rw [hD, hc, h, mul_comm]
theorem dig_le {D : ℕ} {v : ℕ → ℤ} (hD : (D : ℤ) = pz 1024 n v) (h0 : ∀ j < n, 0 ≤ v j ∧ v j < 2 ^ 23) {c : SI} {f : ℕ → ℤ} (hc : c.z = pz 42 24 f) (hf : ∀ l, |f l| ≤ 2 ^ 15) :
    D * c.v ≤ 2 ^ 1005 * rep 1024 n := by
  have h := dig_mul hD hc
  have h2 : ((D * c.v : ℕ) : ℤ) = |(D : ℤ) * c.z| := by rw [abs_mul, SIabs, abs_of_nonneg (Int.natCast_nonneg _), Nat.cast_mul]
  have hr : 2 ^ 38 * rep 42 24 ≤ 2 ^ 1005 := by decide +kernel
  have hr' : (2 : ℤ) ^ 38 * (rep 42 24 : ℕ) ≤ 2 ^ 1005 := by exact_mod_cast hr
  have h3 : |pn n (fun j l => v j * f l)| ≤ 2 ^ 1005 * (rep 1024 n : ℕ) := by
    refine abs_pz_le (w := 1024) (by norm_num) fun j hj => ?_
    refine (abs_pz_le (w := 42) (by norm_num) (M := 2 ^ 38) fun y _ => ?_).trans hr'
    rw [abs_mul, abs_of_nonneg (h0 j hj).1]
    calc v j * |f y| ≤ 2 ^ 23 * 2 ^ 15 := mul_le_mul (h0 j hj).2.le (hf _) (abs_nonneg _) (by positivity)
      _ = 2 ^ 38 := by norm_num
  have h4 : ((D * c.v : ℕ) : ℤ) ≤ ((2 ^ 1005 * rep 1024 n : ℕ) : ℤ) := by rw [h2, h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; exact h3
  exact_mod_cast h4

/- ### 3. Sums over the waves of a group -/

theorem gsum_congr {F G : ℕ → PairCert.Wave → ℤ} : ∀ (g : List PairCert.Wave) (s : ℕ), (∀ i w, w ∈ g → s ≤ i → i < s + g.length → F i w = G i w) → gsum F g s = gsum G g s
  | [], _, _ => rfl
  | w :: g, s, h => by
    rw [gsum, gsum, h s w List.mem_cons_self le_rfl (by simp only [List.length_cons]; omega),
      gsum_congr g (s + 1) fun i w' hw h1 h2 => h i w' (List.mem_cons_of_mem _ hw) (by omega) (by simp only [List.length_cons]; omega)]
theorem gsum_add (F G : ℕ → PairCert.Wave → ℤ) : ∀ (g : List PairCert.Wave) (s : ℕ), gsum (fun i w => F i w + G i w) g s = gsum F g s + gsum G g s
  | [], _ => by simp [gsum]
  | w :: g, s => by rw [gsum, gsum, gsum, gsum_add F G g (s + 1)]; ring
theorem gsum_sub (F G : ℕ → PairCert.Wave → ℤ) : ∀ (g : List PairCert.Wave) (s : ℕ), gsum (fun i w => F i w - G i w) g s = gsum F g s - gsum G g s
  | [], _ => by simp [gsum]
  | w :: g, s => by rw [gsum, gsum, gsum, gsum_sub F G g (s + 1)]; ring
theorem pn_gsum (n : ℕ) (h : ℕ → PairCert.Wave → ℕ → ℕ → ℤ) : ∀ (g : List PairCert.Wave) (s : ℕ), gsum (fun i w => pn n (h i w)) g s = pn n fun j l => gsum (fun i w => h i w j l) g s
  | [], _ => by simp [gsum, pn, pz]
  | w :: g, s => by
    rw [gsum, pn_gsum n h g (s + 1), ← pn_add]; rfl
theorem map_gsum (φ : PairCert.Wave → ℤ) : ∀ (g : List PairCert.Wave) (s : ℕ), (g.map φ).sum = gsum (fun _ w => φ w) g s
  | [], _ => rfl
  | w :: g, s => by rw [List.map_cons, List.sum_cons, gsum, map_gsum φ g (s + 1)]

theorem txG_cons (m0 Z e : ℕ) (w : PairCert.Wave) (g : List PairCert.Wave) (s : ℕ) : txG m0 Z e (w :: g) s = Tx.mk (digE m0 Z (2 * s + e)) (cE w) :: txG m0 Z e g (s + 1) := rfl
theorem txG_sum (m0 Z e : ℕ) (φ : Tx → ℤ) : ∀ (g : List PairCert.Wave) (s : ℕ), ((txG m0 Z e g s).map φ).sum = gsum (fun i w => φ ⟨digE m0 Z (2 * i + e), cE w⟩) g s
  | [], _ => rfl
  | w :: g, s => by rw [txG_cons, List.map_cons, List.sum_cons, gsum, txG_sum m0 Z e φ g (s + 1)]
theorem txG_len (m0 Z e : ℕ) : ∀ (g : List PairCert.Wave) (s : ℕ), (txG m0 Z e g s).length = g.length
  | [], _ => rfl
  | w :: g, s => by rw [txG_cons, List.length_cons, List.length_cons, txG_len m0 Z e g (s + 1)]
theorem txG_mem (m0 Z e : ℕ) : ∀ (g : List PairCert.Wave) (s : ℕ), ∀ t ∈ txG m0 Z e g s, ∃ i, ∃ w ∈ g, i < s + g.length ∧ t = ⟨digE m0 Z (2 * i + e), cE w⟩
  | [], _, t, ht => by simp [txG] at ht
  | w :: g, s, t, ht => by
    rw [txG_cons] at ht
    rcases List.mem_cons.1 ht with h | h
    · exact ⟨s, w, List.mem_cons_self, by simp only [List.length_cons]; omega, h⟩
    · obtain ⟨i, w', h1, h2, h3⟩ := txG_mem m0 Z e g (s + 1) t h
      exact ⟨i, w', List.mem_cons_of_mem _ h1, by simp only [List.length_cons]; omega, h3⟩

/- ### 4. The row -/

theorem a0E_val (n : ℕ) : ((ceOf n).a0 : ℤ) = 64 * 2 ^ (1024 * n) + 2 ^ 41 * ((rep 42 24 : ℕ) * (rep 1024 n : ℕ)) := by
  have e : (ceOf n).a0 = 64 * 2 ^ (1024 * n) + 2199023255552 * rep 42 24 * rep 1024 n := by
    show Nat.add (Nat.mul 64 (Nat.shiftLeft 1 (Nat.mul 1024 n))) (Nat.mul (Nat.mul 2199023255552 (repS 42 24)) (repR n n)) = _
    rw [repR_eq, repS_eq]
    show 64 * (1 <<< (1024 * n)) + 2199023255552 * rep 42 24 * rep 1024 n = _
    rw [Nat.shiftLeft_eq, one_mul]
  rw [e]
  generalize rep 42 24 = o
  generalize rep 1024 n = R
  generalize 1024 * n = m
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat]
  ring
theorem a0E_ge (n : ℕ) : 32 * (2 ^ 1005 * rep 1024 n) ≤ (ceOf n).a0 := by
  have h1 := rep1024 n
  have hRp : (0 : ℤ) ≤ (rep 1024 n : ℕ) := Int.natCast_nonneg _
  have hop : (0 : ℤ) ≤ (rep 42 24 : ℕ) := Int.natCast_nonneg _
  have h2 := a0E_val n
  have key : ((32 * (2 ^ 1005 * rep 1024 n) : ℕ) : ℤ) ≤ ((ceOf n).a0 : ℤ) := by
    rw [h2, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    clear h2
    generalize ((rep 1024 n : ℕ) : ℤ) = R at *
    generalize ((rep 42 24 : ℕ) : ℤ) = o at *
    generalize (2 : ℤ) ^ (1024 * n) = U at *
    have h3 : (0 : ℤ) ≤ 2 ^ 41 * (o * R) := mul_nonneg (by norm_num) (mul_nonneg hop hRp)
    have h4 : (32 * 2 ^ 1005 : ℤ) ≤ 64 * (2 ^ 1024 - 1) := by norm_num
    have h5 : (32 * 2 ^ 1005 : ℤ) * R ≤ 64 * (2 ^ 1024 - 1) * R := mul_le_mul_of_nonneg_right h4 hRp
    have h6 : 64 * ((2 : ℤ) ^ 1024 - 1) * R = 64 * (U - 1) := by rw [← h1]; ring
    have h7 : (32 : ℤ) * (2 ^ 1005 * R) = 32 * 2 ^ 1005 * R := by ring
    rw [h7]; linarith
  exact_mod_cast key

/-- The exact row: a digit of every wave of the group times its scalars. -/
def rowX (d : ℕ → ℕ → ℤ) (e : ℕ) (g : List PairCert.Wave) (st j l : ℕ) : ℤ := gsum (fun i w => d (2 * i + e) j * clE w l) g st

theorem rowE_val (hn : 0 < n) (hZ : IsPack 32 (32 * n) Z u) (hu0 : ∀ i < 32 * n, 0 ≤ u i) (hu1 : ∀ i < 32 * n, u i < 2 ^ 23)
    (hd : ∀ k < 30, ∀ j < n, u (32 * j + k) = d k j + 2 ^ 22) {e st : ℕ} {g : List PairCert.Wave} (he : e < 2) (hl : g.length ≤ 8) (hs : st + g.length ≤ 15) (hq : ∀ w ∈ g, w.q < 4) :
    ((rowE (ceOf n) Z e g st : ℕ) : ℤ) = 64 * 2 ^ (1024 * n) + pn n (fun j l => 2 ^ 41 + rowX d e g st j l) := by
  have hbz : (((ceOf n).bz : ℕ) : ℤ) = pz 1024 n (fun _ => 2 ^ 22) := by
    have h : (ceOf n).bz = 4194304 * rep 1024 n := by
      show Nat.mul 4194304 (repR n n) = _
      rw [repR_eq]; rfl
    rw [h, pz_const (by norm_num), Nat.cast_mul]; norm_num
  have hdig : ∀ k < 30, ((digE (ceOf n).m0 Z k : ℕ) : ℤ) = pz 1024 n (fun j => u (32 * j + k)) := fun k hk =>
    digE_val hn hZ hu0 (fun i hi => (hu1 i hi).trans (by norm_num)) (by omega)
  have hng : ∀ w ∈ g, (negS (cE w)).z = pz 42 24 (fun l => -clE w l) := fun w hw => by rw [negS_z, cE_z (hq w hw), pz_neg]
  -- the start
  have e1 : stE (ceOf n) g = accX (g.map fun w : PairCert.Wave => Tx.mk (ceOf n).bz (negS (cE w))) (ceOf n).a0 := by unfold stE; rw [mapL_eq]
  have l1 : ∀ t ∈ g.map (fun w : PairCert.Wave => Tx.mk (ceOf n).bz (negS (cE w))), t.x * t.c.v ≤ 2 ^ 1005 * rep 1024 n := fun t ht => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ht
    exact dig_le hbz (fun _ _ => ⟨by norm_num, by norm_num⟩) (hng w hw) (fun l => by rw [abs_neg]; exact clE_le w l)
  have l2 : ∀ t ∈ txG (ceOf n).m0 Z e g st, t.x * t.c.v ≤ 2 ^ 1005 * rep 1024 n := fun t ht => by
    obtain ⟨i, w, hw, hi, rfl⟩ := txG_mem _ _ _ g st t ht
    exact dig_le (hdig _ (by omega)) (fun j hj => ⟨hu0 _ (by omega), hu1 _ (by omega)⟩) (cE_z (hq w hw)) (clE_le w)
  have n1 : (g.map fun w : PairCert.Wave => Tx.mk (ceOf n).bz (negS (cE w))).length = g.length := List.length_map _
  have n2 := txG_len (ceOf n).m0 Z e g st
  have ha := a0E_ge n
  have hsum : ((rowE (ceOf n) Z e g st : ℕ) : ℤ) = ((ceOf n).a0 : ℤ) + ((g.map fun w : PairCert.Wave => Tx.mk (ceOf n).bz (negS (cE w))).map fun t : Tx => (t.x : ℤ) * t.c.z).sum +
      ((txG (ceOf n).m0 Z e g st).map fun t : Tx => (t.x : ℤ) * t.c.z).sum := by
    show ((accX (txG (ceOf n).m0 Z e g st) (stE (ceOf n) g) : ℕ) : ℤ) = _
    rw [e1]
    generalize 2 ^ 1005 * rep 1024 n = B at l1 l2 ha
    generalize (g.map fun w : PairCert.Wave => Tx.mk (ceOf n).bz (negS (cE w))) = L1 at l1 n1 ⊢
    generalize txG (ceOf n).m0 Z e g st = L2 at l2 n2 ⊢
    generalize (ceOf n).a0 = a0 at ha ⊢
    have h8 : g.length * B ≤ 8 * B := Nat.mul_le_mul_right _ hl
    have h1 := accX_int (B := B) L1 a0 l1 (by rw [n1]; omega)
    have h1' := h1.2
    rw [n1] at h1'
    have h2 := accX_int (B := B) L2 (accX L1 a0) l2 (by
      rw [n2]
      generalize accX L1 a0 = acc1 at h1' ⊢
      generalize g.length * B = TB at h1' h8 ⊢
      omega)
    rw [h2.1, h1.1]
  have s1 : ((g.map fun w : PairCert.Wave => Tx.mk (ceOf n).bz (negS (cE w))).map fun t : Tx => (t.x : ℤ) * t.c.z).sum = pn n fun _ l => gsum (fun _ w => 2 ^ 22 * -clE w l) g st := by
    rw [List.map_map, map_gsum _ g st, ← pn_gsum]
    exact gsum_congr g st fun i w hw _ _ => dig_mul hbz (hng w hw)
  have s2 : ((txG (ceOf n).m0 Z e g st).map fun t : Tx => (t.x : ℤ) * t.c.z).sum = pn n fun j l => gsum (fun i w => u (32 * j + (2 * i + e)) * clE w l) g st := by
    rw [txG_sum, ← pn_gsum]
    exact gsum_congr g st fun i w hw _ hi => dig_mul (hdig _ (by omega)) (cE_z (hq w hw))
  have hc := pn_const n (2 ^ 41)
  rw [hsum, s1, s2, a0E_val, pn_add, hc, add_assoc, add_assoc, ← pn_add]
  refine congrArg (fun t : ℤ => 64 * 2 ^ (1024 * n) + (2 ^ 41 * ((rep 42 24 : ℕ) * (rep 1024 n : ℕ)) + t)) ?_
  refine pn_congr fun j hj l _ => ?_
  rw [← gsum_add]
  refine gsum_congr g st fun i w _ _ hi => ?_
  rw [hd _ (by omega) j hj]; ring

end E99Hoop.Slim.W4.E
