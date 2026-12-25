module

public import E99Hoop.Slim.W4.PosF
public import E99Hoop.Slim.S02.LPack

@[expose] public section

/-!
# The faster test `posT`: numbers with signed digits, one row of the transform

* `pz w n f`: the number with the digits `f` (any signs) in `n` lanes of `w` bits;
* `land_slot`: one digit of every turn, left in its place; `te_val`: that times a scalar for every position `y`;
* `rowT_val`: a sum over the waves of a group at all positions `y` and turns; `cutT_val`: the same cut by `2^18` to the nearest integer.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000

namespace E99Hoop.Slim.W4

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S02.Lev

/- ### 1. Numbers with signed digits -/

/-- The number with the digits `f`, of any sign, in `n` lanes of `w` bits. -/
def pz (w n : ℕ) (f : ℕ → ℤ) : ℤ := ∑ i ∈ Finset.range n, f i * 2 ^ (w * i)

theorem pz_congr {w n : ℕ} {f g : ℕ → ℤ} (h : ∀ i < n, f i = g i) : pz w n f = pz w n g :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]
theorem pz_add (w n : ℕ) (f g : ℕ → ℤ) : pz w n (fun i => f i + g i) = pz w n f + pz w n g := by
  simp only [pz, add_mul, Finset.sum_add_distrib]
theorem pz_sub (w n : ℕ) (f g : ℕ → ℤ) : pz w n (fun i => f i - g i) = pz w n f - pz w n g := by
  simp only [pz, sub_mul, Finset.sum_sub_distrib]
theorem pz_smul (w n : ℕ) (a : ℤ) (f : ℕ → ℤ) : pz w n (fun i => a * f i) = a * pz w n f := by
  simp only [pz, Finset.mul_sum, mul_assoc]
theorem pz_const {w : ℕ} (hw : 0 < w) (n : ℕ) (a : ℤ) : pz w n (fun _ => a) = a * rep w n := by
  have h := rep_pack hw n
  unfold IsPack at h
  rw [h, pz, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem rep_mul {w : ℕ} (hw : 0 < w) (n : ℕ) : (rep w n : ℤ) * (2 ^ w - 1) = 2 ^ (w * n) - 1 := by
  have h := rep_pack hw n
  unfold IsPack at h
  have h2 := geom_sum_mul ((2 : ℤ) ^ w) n
  rw [h, pow_mul, ← h2]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by show (1 : ℤ) * _ = _; rw [one_mul, pow_mul]
theorem abs_pz_le {w : ℕ} (hw : 0 < w) {n : ℕ} {f : ℕ → ℤ} {M : ℤ} (h : ∀ i < n, |f i| ≤ M) : |pz w n f| ≤ M * rep w n := by
  rw [← pz_const hw n M, pz, pz]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ (w * i))]
  exact mul_le_mul_of_nonneg_right (h i (Finset.mem_range.1 hi)) (by positivity)
theorem pz_nest (F : ℕ) {k : ℕ} (hk : 0 < k) (c : ℕ) (f g : ℕ → ℤ) :
    pz (k * F) c f * pz F k g = pz F (k * c) (fun D => f (D / k) * g (D % k)) := by
  rw [pz, pz, pz, sum_range_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hi, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, show F * (k * j + i) = k * F * j + F * i by ring, pow_add]
  ring
theorem pz_list (w n : ℕ) {α : Type} (T : List α) (h : α → ℕ → ℤ) : (T.map fun t => pz w n (h t)).sum = pz w n fun D => (T.map fun t => h t D).sum := by
  induction T with
  | nil => simp [pz]
  | cons t T ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, ← pz_add]
theorem list_mul_sum {α : Type} (c : ℤ) (T : List α) (h : α → ℤ) : (T.map fun t => c * h t).sum = c * (T.map h).sum := by
  induction T with
  | nil => simp
  | cons t T ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring

theorem rep40 (N : ℕ) : (rep 40 N : ℤ) * 1099511627775 = 2 ^ (40 * N) - 1 := by
  have h := rep_mul (w := 40) (by norm_num) N
  norm_num at h ⊢
  exact h
theorem abs_pz40 {N : ℕ} {w : ℕ → ℤ} (h : ∀ D < N, |w D| < 2 ^ 40) : |pz 40 N w| < 2 ^ (40 * N) := by
  have h1 := abs_pz_le (w := 40) (by norm_num) (M := 2 ^ 40 - 1) fun D hD => Int.le_sub_one_of_lt (h D hD)
  have h2 := rep40 N
  have h3 : ((2 : ℤ) ^ 40 - 1) * rep 40 N = 2 ^ (40 * N) - 1 := by rw [← h2]; ring
  linarith

/- ### 2. Scalars -/

theorem SIabs (s : SI) : |s.z| = (s.v : ℤ) := by
  rcases s with ⟨_ | _, v⟩ <;> simp [SI.z, abs_neg]
theorem negS_z (s : SI) : (negS s).z = -s.z := by
  rcases s with ⟨_ | _, v⟩ <;> simp [negS, notB, SI.z]
theorem negS_v (s : SI) : (negS s).v = s.v := rfl

theorem mapL_iota_getD (g : ℕ → ℕ) {i : ℕ} (hi : i < 24) : (mapL g (iota 0 24)).getD i 0 = g i := by
  interval_cases i <;> rfl
theorem mapL_iota_len (g : ℕ → ℕ) : (mapL g (iota 0 24)).length = 24 := rfl
theorem catL_pz (l : List ℕ) : ((catL 40 l : ℕ) : ℤ) = pz 40 l.length (fun i => (l.getD i 0 : ℤ)) := by
  have h := catL_pack (w := 40) (c := 1) (f := fun i => ((l.getD i 0 : ℕ) : ℤ)) l fun z _ => by simp [IsPack]
  simpa [IsPack, pz] using h

/-- The number of the scalars `f` at the positions `y`, times `2^k`, with its sign. -/
theorem numC_z (f : ℕ → SI) (k : ℕ) : (numC f k).z = pz 40 24 (fun y => (f y).z) * 2 ^ k := by
  have e : ((posN f : ℕ) : ℤ) - ((negN f : ℕ) : ℤ) = pz 40 24 (fun y => (f y).z) := by
    rw [posN, negN, catL_pz, catL_pz, mapL_iota_len, mapL_iota_len, ← pz_sub]
    refine pz_congr fun y hy => ?_
    rw [mapL_iota_getD _ hy, mapL_iota_getD _ hy]
    cases h : (f y).ng <;> simp [SI.z, h]
  rw [← e]
  by_cases hb : negN f ≤ posN f
  · have hb' : Nat.ble (negN f) (posN f) = true := Nat.ble_eq_true_of_le hb
    have h1 : numC f k = SI.mk false (Nat.shiftLeft (Nat.sub (posN f) (negN f)) k) := by unfold numC; beta_reduce; rw [hb']
    rw [h1]
    show (((posN f - negN f) <<< k : ℕ) : ℤ) = _
    rw [Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_sub hb, Nat.cast_pow, Nat.cast_ofNat]
  · have hb' : Nat.ble (negN f) (posN f) = false := by
      rcases h : Nat.ble (negN f) (posN f) with _ | _
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true h) hb
    have h1 : numC f k = SI.mk true (Nat.shiftLeft (Nat.sub (negN f) (posN f)) k) := by unfold numC; beta_reduce; rw [hb']
    rw [h1]
    show -((((negN f - posN f) <<< k : ℕ) : ℤ)) = _
    rw [Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat]
    ring

/- ### 3. A sum over terms -/

theorem stepT_int {Z : ℕ} {t : Te} {acc : ℕ} (h : Nat.land Z t.m * t.c.v ≤ acc) :
    ((stepT Z t acc : ℕ) : ℤ) = acc + ((Nat.land Z t.m : ℕ) : ℤ) * t.c.z := by
  obtain ⟨m, ⟨ng, v⟩⟩ := t
  cases v with
  | zero => cases ng <;> simp [stepT, SI.z]
  | succ v =>
    cases ng
    · show ((acc + Nat.land Z m * (v + 1) : ℕ) : ℤ) = _
      simp [SI.z]
    · show ((acc - Nat.land Z m * (v + 1) : ℕ) : ℤ) = _
      rw [Nat.cast_sub h]
      simp only [SI.z, if_true, Nat.cast_mul]
      ring

theorem accT_int {Z B : ℕ} : ∀ (T : List Te) (acc : ℕ), (∀ t ∈ T, Nat.land Z t.m * t.c.v ≤ B) → T.length * B ≤ acc →
    ((accT Z T acc : ℕ) : ℤ) = acc + (T.map fun t => ((Nat.land Z t.m : ℕ) : ℤ) * t.c.z).sum ∧ acc ≤ accT Z T acc + T.length * B
  | [], acc, _, _ => by simp [accT]
  | t :: T, acc, h, hl => by
    have ht := h t List.mem_cons_self
    simp only [List.length_cons, Nat.succ_mul] at hl
    have hs := stepT_int (Z := Z) (t := t) (acc := acc) (ht.trans (by omega))
    have hb : Nat.land Z t.m * t.c.v ≤ B := ht
    have hz : |((Nat.land Z t.m : ℕ) : ℤ) * t.c.z| ≤ (B : ℤ) := by
      rw [abs_mul, SIabs, abs_of_nonneg (by positivity)]
      exact_mod_cast hb
    have hz' := abs_le.1 hz
    have h1 : T.length * B ≤ stepT Z t acc := by
      have : ((T.length * B : ℕ) : ℤ) ≤ ((stepT Z t acc : ℕ) : ℤ) := by
        rw [hs]; push_cast
        have : ((T.length * B + B : ℕ) : ℤ) ≤ acc := by exact_mod_cast hl
        push_cast at this; linarith
      exact_mod_cast this
    have ih := accT_int T (stepT Z t acc) (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')) h1
    have e : accT Z (t :: T) acc = accT Z T (stepT Z t acc) := rfl
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [ih.1, hs, List.map_cons, List.sum_cons]; ring
    · have h2 := ih.2
      have h3 : (acc : ℤ) ≤ ((stepT Z t acc : ℕ) : ℤ) + B := by rw [hs]; linarith [hz'.1]
      have h4 : acc ≤ stepT Z t acc + B := by exact_mod_cast h3
      simp only [List.length_cons, Nat.succ_mul]
      omega

/- ### 4. One digit of every turn -/

theorem land_slot {n k x : ℕ} (hn : 0 < n) {u : ℕ → ℤ} (hx : IsPack 32 (30 * n) x u) (h0 : ∀ i < 30 * n, 0 ≤ u i) (h1 : ∀ i < 30 * n, u i < 2 ^ 32) (hk : k < 30) :
    ((Nat.land x (Nat.shiftLeft (cnOf n).m0 (Nat.mul 32 k)) : ℕ) : ℤ) = 2 ^ (32 * k) * pz 960 n (fun j => u (30 * j + k)) := by
  have e : Nat.land x (Nat.shiftLeft (cnOf n).m0 (Nat.mul 32 k)) = 2 ^ (32 * k) * ((x >>> (32 * k)) &&& ((2 ^ 32 - 1) * rep (30 * 32) n)) := by
    show x &&& ((4294967295 * repS 960 n) <<< (32 * k)) = _
    rw [repS_eq, Nat.shiftLeft_eq, mul_comm _ (2 ^ (32 * k)), LPack.and_shift]
    norm_num
  have h2 := hx.drop h0 h1 k
  have h3 := h2.pick (k := 30) (s := 0) (m := 32) (c := n) (by norm_num) (by norm_num) (fun i hi => h0 _ (by omega)) (fun i hi => h1 _ (by omega)) (by omega) (by norm_num)
    (fun i hi => by simpa using h1 (k + 30 * i) (by omega))
  rw [Nat.shiftRight_zero] at h3
  unfold IsPack at h3
  rw [e, Nat.cast_mul, h3, Nat.cast_pow, Nat.cast_ofNat, pz]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  show u (k + 30 * i) / 2 ^ 0 * _ = _
  rw [pow_zero, Int.ediv_one, add_comm k (30 * i)]

theorem teOf_m (m0 : ℕ) (t : Tb) : (teOf m0 t).m = Nat.shiftLeft m0 (Nat.mul 32 t.k) := by simp only [teOf]
theorem teOf_c (m0 : ℕ) (t : Tb) : (teOf m0 t).c = numC t.f (Nat.sub 960 (Nat.mul 32 t.k)) := by simp only [teOf]

theorem te_val {n : ℕ} (hn : 0 < n) {x : ℕ} {u : ℕ → ℤ} (hx : IsPack 32 (30 * n) x u) (h0 : ∀ i < 30 * n, 0 ≤ u i) (h1 : ∀ i < 30 * n, u i < 2 ^ 32) {t : Tb}
    (hk : t.k < 30) : ((Nat.land x (teOf (cnOf n).m0 t).m : ℕ) : ℤ) * (teOf (cnOf n).m0 t).c.z =
      2 ^ 960 * pz 40 (24 * n) (fun D => u (30 * (D / 24) + t.k) * (t.f (D % 24)).z) := by
  rw [teOf_m, teOf_c, land_slot hn hx h0 h1 hk, numC_z, Nat.sub_eq, Nat.mul_eq]
  have h := pz_nest 40 (k := 24) (by norm_num) n (fun j => u (30 * j + t.k)) (fun y => (t.f y).z)
  rw [show 24 * 40 = 960 from rfl] at h
  rw [← h, show (2 : ℤ) ^ 960 = 2 ^ (32 * t.k) * 2 ^ (960 - 32 * t.k) by rw [← pow_add]; congr 1; omega]
  ring

/-- A term is small beside the number `B`. -/
theorem te_le {n : ℕ} (hn : 0 < n) {x : ℕ} {u : ℕ → ℤ} (hx : IsPack 32 (30 * n) x u) (h0 : ∀ i < 30 * n, 0 ≤ u i) (h1 : ∀ i < 30 * n, u i < 2 ^ 22) {t : Tb}
    (hk : t.k < 30) (hf : ∀ y, |(t.f y).z| ≤ 2 ^ 15) :
    Nat.land x (teOf (cnOf n).m0 t).m * (teOf (cnOf n).m0 t).c.v ≤ 2 ^ 960 * (2 ^ 37 * rep 40 (24 * n)) := by
  have h := te_val hn hx h0 (fun i hi => (h1 i hi).trans (by norm_num)) hk
  have h2 : (((Nat.land x (teOf (cnOf n).m0 t).m * (teOf (cnOf n).m0 t).c.v : ℕ)) : ℤ) = |((Nat.land x (teOf (cnOf n).m0 t).m : ℕ) : ℤ) * (teOf (cnOf n).m0 t).c.z| := by
    rw [abs_mul, SIabs, abs_of_nonneg (Int.natCast_nonneg _), Nat.cast_mul]
  have h3 : |pz 40 (24 * n) (fun D => u (30 * (D / 24) + t.k) * (t.f (D % 24)).z)| ≤ 2 ^ 37 * rep 40 (24 * n) := by
    refine abs_pz_le (by norm_num) fun D hD => ?_
    have hD' : 30 * (D / 24) + t.k < 30 * n := by omega
    rw [abs_mul, abs_of_nonneg (h0 _ hD')]
    calc u (30 * (D / 24) + t.k) * |(t.f (D % 24)).z| ≤ 2 ^ 22 * 2 ^ 15 :=
          mul_le_mul (h1 _ hD').le (hf _) (abs_nonneg _) (by positivity)
      _ = 2 ^ 37 := by norm_num
  have h4 : (((Nat.land x (teOf (cnOf n).m0 t).m * (teOf (cnOf n).m0 t).c.v : ℕ)) : ℤ) ≤ ((2 ^ 960 * (2 ^ 37 * rep 40 (24 * n)) : ℕ) : ℤ) := by
    rw [h2, h, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ 960)]
    push_cast
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  exact_mod_cast h4

/- ### 5. A row -/

/-- The digits times the scalars, summed over the terms, at the lane `D = 24 j + y`. -/
def rv (d : ℕ → ℕ → ℤ) (T : List Tb) (D : ℕ) : ℤ := (T.map fun t : Tb => d t.k (D / 24) * (t.f (D % 24)).z).sum

variable {n Z : ℕ} {d : ℕ → ℕ → ℤ} {T : List Tb}

set_option maxHeartbeats 1000000 in
theorem rowT_val (hn : 0 < n) (hZ : IsPack 32 (30 * n) Z (fun D => d (D % 30) (D / 30) + 2 ^ 21)) (hd : ∀ k < 30, ∀ j < n, -2 ^ 21 ≤ d k j ∧ d k j < 2 ^ 21)
    (hT : T.length ≤ 16) (hk : ∀ t ∈ T, t.k < 30) (hf : ∀ t ∈ T, ∀ y, |(t.f y).z| ≤ 2 ^ 15) :
    ((rowT (cnOf n) Z T : ℕ) : ℤ) = 2 ^ 960 * (64 * 2 ^ (40 * (24 * n)) + pz 40 (24 * n) (fun D => 2 ^ 39 + 2 ^ 17 + rv d T D)) := by
  set N := 24 * n with hN
  set R := rep 40 N with hR
  have hR2 := rep40 N
  rw [← hR] at hR2
  set B := 2 ^ 960 * (2 ^ 37 * R) with hB
  have hz0 : ∀ i < 30 * n, 0 ≤ d (i % 30) (i / 30) + 2 ^ 21 ∧ d (i % 30) (i / 30) + 2 ^ 21 < 2 ^ 22 := fun i hi => by
    have := hd (i % 30) (Nat.mod_lt _ (by norm_num)) (i / 30) (by omega)
    constructor <;> linarith [this.1, this.2]
  have hzb : IsPack 32 (30 * n) (cnOf n).zb (fun _ => 2 ^ 21) := by
    have h := const_pack (w := 32) (by norm_num) (30 * n) (2 ^ 21)
    have e : (cnOf n).zb = 2 ^ 21 * rep 32 (30 * n) := by
      show Nat.mul 2097152 (repS 32 (Nat.mul 30 n)) = _
      rw [repS_eq]; rfl
    rw [e]; exact_mod_cast h
  have ha0 : ((cnOf n).a0 : ℤ) = 2 ^ 960 * (64 * 2 ^ (40 * N) + (2 ^ 39 + 2 ^ 17) * R) := by
    have e : (cnOf n).a0 = (64 * 2 ^ (960 * n) + 549755944960 * rep 40 (24 * n)) * 2 ^ 960 := by
      show Nat.shiftLeft (Nat.add (Nat.mul 64 (Nat.shiftLeft 1 (Nat.mul 960 n))) (Nat.mul 549755944960 (repS 40 (Nat.mul 24 n)))) 960 = _
      rw [repS_eq]
      show ((64 * (1 <<< (960 * n)) + 549755944960 * rep 40 (24 * n)) <<< 960 : ℕ) = _
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
    rw [e]; push_cast
    rw [show 40 * N = 960 * n by rw [hN]; ring, hR, hN]; ring
  have hB32 : 32 * B ≤ (cnOf n).a0 := by
    have h1 : (32 * 2 ^ 37 * R : ℤ) ≤ 64 * 2 ^ (40 * N) + (2 ^ 39 + 2 ^ 17) * R := by nlinarith [hR2]
    have h2 : ((32 * B : ℕ) : ℤ) ≤ ((cnOf n).a0 : ℤ) := by
      rw [ha0, hB]; push_cast
      calc 32 * (2 ^ 960 * (2 ^ 37 * (R : ℤ))) = 2 ^ 960 * (32 * 2 ^ 37 * R) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    exact_mod_cast h2
  -- the bias pack first
  have hneg : ∀ t ∈ T.map negT, t.k < 30 ∧ ∀ y, |(t.f y).z| ≤ 2 ^ 15 := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact ⟨hk s hs, fun y => by show |(negS (s.f y)).z| ≤ _; rw [negS_z, abs_neg]; exact hf s hs y⟩
  have h1 := accT_int (Z := (cnOf n).zb) (B := B) ((T.map negT).map (teOf (cnOf n).m0)) (cnOf n).a0 (fun t ht => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact te_le hn hzb (fun _ _ => by positivity) (fun _ _ => by norm_num) (hneg s hs).1 (hneg s hs).2)
    (by simp only [List.length_map]; calc T.length * B ≤ 16 * B := Nat.mul_le_mul_right _ hT
      _ ≤ (cnOf n).a0 := by omega)
  set acc1 := accT (cnOf n).zb ((T.map negT).map (teOf (cnOf n).m0)) (cnOf n).a0 with hacc1
  have h2 := accT_int (Z := Z) (B := B) (T.map (teOf (cnOf n).m0)) acc1 (fun t ht => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact te_le hn hZ (fun i hi => (hz0 i hi).1) (fun i hi => (hz0 i hi).2) (hk s hs) (hf s hs))
    (by
      have h3 := h1.2
      simp only [List.length_map] at h3 ⊢
      have h4 : T.length * B ≤ 16 * B := Nat.mul_le_mul_right _ hT
      omega)
  have e : rowT (cnOf n) Z T = accT Z (T.map (teOf (cnOf n).m0)) acc1 := by
    unfold rowT
    rw [mapL_eq, mapL_eq, mapL_eq]
  rw [e, h2.1, h1.1, ha0]
  have hs1 : ((T.map negT).map (teOf (cnOf n).m0)).map (fun t => ((Nat.land (cnOf n).zb t.m : ℕ) : ℤ) * t.c.z) =
      T.map fun t => 2 ^ 960 * pz 40 N (fun D => -(2 ^ 21 * (t.f (D % 24)).z)) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun t ht => ?_
    have h3 : ((Nat.land (cnOf n).zb (teOf (cnOf n).m0 (negT t)).m : ℕ) : ℤ) * (teOf (cnOf n).m0 (negT t)).c.z =
        2 ^ 960 * pz 40 (24 * n) (fun D => 2 ^ 21 * ((negT t).f (D % 24)).z) :=
      te_val hn hzb (fun _ _ => by positivity) (fun _ _ => by norm_num) (hneg _ (List.mem_map_of_mem ht)).1
    have key : pz 40 (24 * n) (fun D => 2 ^ 21 * ((negT t).f (D % 24)).z) = pz 40 N (fun D => -(2 ^ 21 * (t.f (D % 24)).z)) := pz_congr fun D _ => by
      show 2 ^ 21 * (negS (t.f (D % 24))).z = _
      rw [negS_z]; ring
    simp only [Function.comp_apply]
    rw [h3, key]
  have hs2 : (T.map (teOf (cnOf n).m0)).map (fun t => ((Nat.land Z t.m : ℕ) : ℤ) * t.c.z) =
      T.map fun t => 2 ^ 960 * pz 40 N (fun D => (d t.k (D / 24) + 2 ^ 21) * (t.f (D % 24)).z) := by
    rw [List.map_map]
    refine List.map_congr_left fun t ht => ?_
    have h3 : ((Nat.land Z (teOf (cnOf n).m0 t).m : ℕ) : ℤ) * (teOf (cnOf n).m0 t).c.z =
        2 ^ 960 * pz 40 (24 * n) (fun D => (d ((30 * (D / 24) + t.k) % 30) ((30 * (D / 24) + t.k) / 30) + 2 ^ 21) * (t.f (D % 24)).z) :=
      te_val hn hZ (fun i hi => (hz0 i hi).1) (fun i hi => (hz0 i hi).2.trans (by norm_num)) (hk t ht)
    have key : pz 40 (24 * n) (fun D => (d ((30 * (D / 24) + t.k) % 30) ((30 * (D / 24) + t.k) / 30) + 2 ^ 21) * (t.f (D % 24)).z) =
        pz 40 N (fun D => (d t.k (D / 24) + 2 ^ 21) * (t.f (D % 24)).z) := pz_congr fun D hD => by
      have e1 : (30 * (D / 24) + t.k) % 30 = t.k := by have := hk t ht; omega
      have e2 : (30 * (D / 24) + t.k) / 30 = D / 24 := by have := hk t ht; omega
      rw [e1, e2]
    simp only [Function.comp_apply]
    rw [h3, key]
  rw [hs1, hs2, list_mul_sum, list_mul_sum, pz_list, pz_list]
  have hc := pz_const (w := 40) (by norm_num) N (2 ^ 39 + 2 ^ 17)
  rw [← hR] at hc
  have hsum : pz 40 N (fun D => (T.map fun t => -(2 ^ 21 * (t.f (D % 24)).z)).sum) + pz 40 N (fun D => (T.map fun t => (d t.k (D / 24) + 2 ^ 21) * (t.f (D % 24)).z).sum) =
      pz 40 N (rv d T) := by
    rw [← pz_add]
    refine pz_congr fun D _ => ?_
    rw [rv, ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    ring
  rw [pz_add, hc]
  linear_combination 2 ^ 960 * hsum

theorem cutT_val (hn : 0 < n) {g : ℕ} (hg : 1 ≤ g) {x : ℕ} {r : ℕ → ℤ} (hr : ∀ D < 24 * n, |r D| ≤ 2 ^ 39 - 2 ^ 21)
    (hx : (x : ℤ) = 2 ^ 960 * (64 * 2 ^ (40 * (24 * n)) + pz 40 (24 * n) (fun D => 2 ^ 39 + 2 ^ 17 + r D))) :
    ((cutT (cnOf n) g x : ℕ) : ℤ) = g * 2 ^ (40 * (24 * n)) + pz 40 (24 * n) (fun D => (r D + 2 ^ 17) / 2 ^ 18) := by
  set N := 24 * n with hN
  have hR2 := rep40 N
  set e : ℕ → ℤ := fun D => if D < N then 2 ^ 39 + 2 ^ 17 + r D else 64 with he
  have he0 : ∀ D < N + 1, 0 ≤ e D ∧ e D < 2 ^ 40 := fun D hD => by
    by_cases h : D < N
    · have := abs_le.1 (hr D h)
      simp only [he, if_pos h]
      constructor <;> linarith [this.1, this.2]
    · simp only [he, if_neg h]; norm_num
  have hY : pz 40 (N + 1) e = 64 * 2 ^ (40 * N) + pz 40 N (fun D => 2 ^ 39 + 2 ^ 17 + r D) := by
    rw [pz, Finset.sum_range_succ, ← pz, add_comm]
    congr 1
    · simp only [he, lt_irrefl, if_false]
    · exact pz_congr fun D hD => by simp only [he, if_pos hD]
  have hY0 : 0 ≤ pz 40 (N + 1) e := Finset.sum_nonneg fun i hi => mul_nonneg (he0 i (Finset.mem_range.1 hi)).1 (by positivity)
  obtain ⟨Y, hYn⟩ := Int.eq_ofNat_of_zero_le hY0
  have hxY : x = 2 ^ 960 * Y := by
    have : (x : ℤ) = ((2 ^ 960 * Y : ℕ) : ℤ) := by rw [hx, ← hY, hYn]; push_cast; rfl
    exact_mod_cast this
  have hYp : IsPack 40 (N + 1) Y e := hYn.symm
  have hm := hYp.mask (s := 18) (m := 22) (by norm_num) (fun i hi => (he0 i hi).1) (fun i hi => (he0 i hi).2) (by norm_num) (fun i hi => (he0 i hi).2)
  have hsh : x >>> 978 = Y >>> 18 := by
    rw [hxY, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, show 2 ^ 978 = 2 ^ 960 * 2 ^ 18 by rw [← pow_add],
      Nat.mul_div_mul_left _ _ (by positivity)]
  have hml : (cnOf n).ml = (2 ^ 22 - 1) * rep 40 (N + 1) := by
    show Nat.mul 4194303 (repS 40 (Nat.succ (Nat.mul 24 n))) = _
    rw [repS_eq]; rfl
  have hR3 : ((2097152 * rep 40 N : ℕ) : ℤ) ≤ ((g * 2 ^ (40 * N) : ℕ) : ℤ) := by
    push_cast
    have hg' : (1 : ℤ) ≤ g := by exact_mod_cast hg
    nlinarith [hR2, (by positivity : (0 : ℤ) < 2 ^ (40 * N)), (by positivity : (0 : ℤ) ≤ rep 40 N)]
  have hkf : (((cnOf n).kf g : ℕ) : ℤ) = g * 2 ^ (40 * N) - 2 ^ 21 * rep 40 N := by
    have e1 : (cnOf n).kf g = g * 2 ^ (40 * N) - 2097152 * rep 40 N := by
      show Nat.sub (Nat.mul g (Nat.shiftLeft 1 (Nat.mul 960 n))) (Nat.mul 2097152 (repS 40 (Nat.mul 24 n))) = _
      rw [repS_eq, show 40 * N = 960 * n by rw [hN]; ring, hN]
      show g * (1 <<< (960 * n)) - 2097152 * rep 40 (24 * n) = _
      rw [Nat.shiftLeft_eq, one_mul]
    rw [e1, Nat.cast_sub (by exact_mod_cast hR3)]
    push_cast; ring
  have e1 : cutT (cnOf n) g x = ((Y >>> 18) &&& ((2 ^ 22 - 1) * rep 40 (N + 1))) + (cnOf n).kf g := by
    show ((x >>> 978) &&& (cnOf n).ml) + (cnOf n).kf g = _
    rw [hsh, hml]
  have hc := pz_const (w := 40) (by norm_num) N (2 ^ 21)
  rw [e1, Nat.cast_add, hkf]
  unfold IsPack at hm
  rw [hm, ← pz, pz, Finset.sum_range_succ, ← pz]
  have e2 : pz 40 N (fun i => e i / 2 ^ 18) = pz 40 N (fun D => (r D + 2 ^ 17) / 2 ^ 18) + pz 40 N (fun _ => 2 ^ 21) := by
    rw [← pz_add]
    refine pz_congr fun D hD => ?_
    simp only [he, if_pos hD]
    rw [show (2 : ℤ) ^ 39 + 2 ^ 17 + r D = r D + 2 ^ 17 + 2 ^ 21 * 2 ^ 18 by ring, Int.add_mul_ediv_right _ _ (by positivity)]
  have e3 : e N / 2 ^ 18 = 0 := by simp only [he, lt_irrefl, if_false]; norm_num
  rw [e2, e3, hc]
  ring

end E99Hoop.Slim.W4
