module

public import E99Hoop.Slim.S18.XCut
public import E99Hoop.Slim.S02.LNum

@[expose] public section

/-!
# The transform, first half: the rows of one group of waves (for S02's `XStmt`)

* `csStmt : CsStmt`: the integer cosines and sines of the positions;
* `groupStmt (hC : CsStmt) : GroupStmt`: `groupZ` makes the rows `Y_p` of a group at all positions `y`.

Lemmas in `XGr`: `catP_eq` (joining by halves), `sadd_pack`, `dot_pack` (sums with signed scalars), `split_sum`, `split_mem`, `split_len` (the waves with even and odd `q`),
`exT_pack`, `row_pack` (the rows of a wave), `V_pack` (one parity at one `y`), `X_eq`, `Sg_even`, `Sg_odd` (both parities; the step from `y` to `y + H`).
-/

set_option autoImplicit false

namespace E99Hoop.Slim.S18

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 E99Hoop.Slim.S02.Lev

noncomputable section

namespace XGr

/- ### 1. The cosines and sines -/

theorem csGo_zero : ∀ tab : List Cs, csGo tab 0 = ⟨2 ^ 160, 0⟩
  | [] => rfl
  | t :: l => by
    have e : csGo (t :: l) 0 = csGo l 0 := rfl
    rw [e]
    exact csGo_zero l

theorem rdT_one (tt : ℕ) : rdT tt (2 ^ 160) = tt := by
  have e : rdT tt (2 ^ 160) = (tt * 2 ^ 160 + 2 ^ 159) >>> 160 := rfl
  rw [e, Nat.shiftRight_eq_div_pow]
  omega

theorem rdT_zero (tt : ℕ) : rdT tt 0 = 0 := by
  have e : rdT tt 0 = (tt * 0 + 2 ^ 159) >>> 160 := rfl
  rw [e, Nat.shiftRight_eq_div_pow]
  omega

theorem qd_two (c s : ℕ) : (Num.qd c s 2).1.z = -(Num.qd c s 0).1.z ∧ (Num.qd c s 2).2.z = -(Num.qd c s 0).2.z := ⟨rfl, rfl⟩
theorem qd_three (c s : ℕ) : (Num.qd c s 3).1.z = -(Num.qd c s 1).1.z ∧ (Num.qd c s 3).2.z = -(Num.qd c s 1).2.z := ⟨(neg_neg (s : ℤ)).symm, rfl⟩

theorem csL_shift (tt : ℕ) {M m : ℕ} (hM : 0 < M) (hm : m < 2 * M) :
    (csL tt (2 * (2 * M)) (m + 2 * M)).1.z = -(csL tt (2 * (2 * M)) m).1.z ∧ (csL tt (2 * (2 * M)) (m + 2 * M)).2.z = -(csL tt (2 * (2 * M)) m).2.z := by
  have e : 2 * (2 * M) / 4 = M := by omega
  have hq : m / M < 2 := Nat.div_lt_of_lt_mul (by omega)
  rw [Num.csL_qd, Num.csL_qd, e, show m + 2 * M = m + M * 2 by ring, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hM]
  generalize rdT tt (csU (m % M * (12582912 / (2 * (2 * M))))).c = c
  generalize rdT tt (csU (m % M * (12582912 / (2 * (2 * M))))).s = s
  generalize m / M = q at *
  obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
  · exact qd_two c s
  · exact qd_three c s

theorem cs_shift (tt : ℕ) {M : ℕ} (hM : 0 < M) (k : ℕ) : ctN tt (2 * (2 * M)) (k + 2 * M) = -ctN tt (2 * (2 * M)) k ∧
    snN tt (2 * (2 * M)) (k + 2 * M) = -snN tt (2 * (2 * M)) k := by
  have h0 := Nat.div_add_mod k (2 * (2 * M))
  have h1 : k % (2 * (2 * M)) < 2 * (2 * M) := Nat.mod_lt _ (by omega)
  unfold ctN snN
  generalize hm : k % (2 * (2 * M)) = m at *
  generalize k / (2 * (2 * M)) = u at *
  rcases Nat.lt_or_ge m (2 * M) with h | h
  · have e : (k + 2 * M) % (2 * (2 * M)) = m + 2 * M := by
      rw [← h0, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [e]
    exact csL_shift tt hM h
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h
    have e : (k + 2 * M) % (2 * (2 * M)) = r := by
      rw [← h0, show 2 * (2 * M) * u + (r + 2 * M) + 2 * M = 2 * (2 * M) * (u + 1) + r by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [e]
    obtain ⟨a, b⟩ := csL_shift tt hM (by omega : r < 2 * M)
    rw [a, b, neg_neg, neg_neg]
    exact ⟨rfl, rfl⟩

/- ### 2. Lists: joining by halves -/

/-- `pairsL` with its accumulator. -/
def pA (w : ℕ) (l : List ℕ) (b : Bool) (a : ℕ) : List ℕ :=
  @List.rec Nat (fun _ => Bool → Nat → List Nat) (fun b a => @Bool.rec (fun _ => List Nat) List.nil [a] b)
    (fun x _ ih b a => @Bool.rec (fun _ => List Nat) (ih true x) (List.cons (Nat.add a (Nat.shiftLeft x w)) (ih false 0)) b) l b a

theorem pA_cat (w : ℕ) (l : List ℕ) : (∀ a, catL (2 * w) (pA w l false a) = catL w l ∧ (pA w l false a).length = (l.length + 1) / 2) ∧
    ∀ a, catL (2 * w) (pA w l true a) = a + catL w l * 2 ^ w ∧ (pA w l true a).length = (l.length + 2) / 2 := by
  induction l with
  | nil =>
    refine ⟨fun a => ⟨rfl, rfl⟩, fun a => ⟨?_, rfl⟩⟩
    show catL (2 * w) [a] = _
    rw [catL_cons, catL_nil, catL_nil, Nat.zero_mul, Nat.zero_mul]
  | cons x l ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun a => ⟨?_, ?_⟩, fun a => ⟨?_, ?_⟩⟩
    · show catL (2 * w) (pA w l true x) = _
      rw [(ih2 x).1, catL_cons]
    · show (pA w l true x).length = _
      rw [(ih2 x).2, List.length_cons]
    · show catL (2 * w) ((a + x <<< w) :: pA w l false 0) = _
      rw [catL_cons, (ih1 0).1, catL_cons, Nat.shiftLeft_eq, two_mul, pow_add]
      ring
    · show ((a + x <<< w) :: pA w l false 0).length = _
      rw [List.length_cons, (ih1 0).2, List.length_cons]
      omega

theorem catP_eq (k : ℕ) : ∀ (w : ℕ) (l : List ℕ), l.length ≤ 2 ^ k → catP k w l = catL w l := by
  induction k with
  | zero =>
    intro w l hl
    match l, hl with
    | [], _ => rfl
    | [a], _ =>
      show a = _
      rw [catL_cons, catL_nil, Nat.zero_mul, Nat.add_zero]
    | a :: b :: l, hl =>
      simp only [List.length_cons, pow_zero] at hl
      omega
  | succ k ih =>
    intro w l hl
    have h := (pA_cat w l).1 0
    show catP k (2 * w) (pA w l false 0) = _
    rw [ih _ _ (by rw [h.2]; rw [pow_succ] at hl; omega), h.1]

/-- `2H` rows joined, those of `y < H` and those of `y + H`. -/
theorem cat_two {F R H ld : ℕ} (hld : 2 * H ≤ 2 ^ ld) (f g : ℕ → ℕ) (φ : ℕ → ℕ → ℤ) (hf : ∀ y < H, IsPack F R (f y) (φ y))
    (hg : ∀ y < H, IsPack F R (g y) (φ (y + H))) :
    IsPack F (2 * H * R) (catP ld (F * R) ((List.range H).map f ++ (List.range H).map g)) (fun D => φ (D / R) (D % R)) := by
  have hl : ((List.range H).map f ++ (List.range H).map g).length = 2 * H := by
    rw [List.length_append, List.length_map, List.length_map, List.length_range, two_mul]
  rw [catP_eq _ _ _ (by rw [hl]; exact hld)]
  have k := catL_pack (w := F) (c := R) (f := fun D => φ (D / R) (D % R)) ((List.range H).map f ++ (List.range H).map g) fun z hz => by
    rw [hl] at hz
    have key : ∀ N : ℕ, IsPack F R N (φ z) → IsPack F R N (fun t => φ ((R * z + t) / R) ((R * z + t) % R)) := fun N h => h.congr fun t ht => by
      obtain ⟨d1, d2⟩ := PackW.divmod_unique ht (rfl : R * z + t = R * z + t)
      rw [d1, d2]
    refine key _ ?_
    rw [PackW.getD_app, List.length_map, List.length_range]
    by_cases h : z < H
    · rw [if_pos h, PackW.getD_range_map f 0 H z h]
      exact hf z h
    · rw [if_neg h, PackW.getD_range_map g 0 H (z - H) (by omega)]
      have := hg (z - H) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
  rw [hl, Nat.mul_comm] at k
  exact k

/-- The lists of `groupZ`. -/
theorem list_form {α : Type} (f₁ f₂ : ℕ × ℕ → ℕ) (h : α → ℕ × ℕ) (k : ℕ → α) (H : ℕ) :
    appL (mapL f₁ (mapL h (mapL k (iota 0 H)))) (mapL f₂ (mapL h (mapL k (iota 0 H)))) =
      (List.range H).map (fun y => f₁ (h (k y))) ++ (List.range H).map fun y => f₂ (h (k y)) := by
  simp only [mapL_eq, appL_eq, iota_eq, List.map_map, List.range_eq_range']
  rfl

/- ### 3. Sums with signed scalars -/

theorem sadd_pack {F m acc x : ℕ} {f g : ℕ → ℤ} (s : SI) (ha : IsPack F m acc f) (hx : IsPack F m x g) (h : ∀ i < m, 0 ≤ f i + s.z * g i) :
    IsPack F m (sadd acc s x) (fun i => f i + s.z * g i) := by
  obtain ⟨ng, v⟩ := s
  cases v with
  | zero =>
    have e : (SI.mk ng 0).z = 0 := by cases ng <;> rfl
    show IsPack F m acc _
    exact ha.congr fun i _ => by rw [e, zero_mul, add_zero]
  | succ v =>
    cases ng with
    | false =>
      show IsPack F m (acc + (v + 1) * x) _
      exact (ha.add (hx.smul (v + 1))).congr fun i _ => rfl
    | true =>
      have e : (SI.mk true (v + 1)).z = -((v + 1 : ℕ) : ℤ) := rfl
      show IsPack F m (acc - (v + 1) * x) _
      refine (ha.sub (hx.smul (v + 1)) fun i hi => ?_).congr fun i _ => ?_
      · have h1 := h i hi
        rw [e, neg_mul] at h1
        linarith only [h1]
      · rw [e, neg_mul, sub_eq_add_neg]

theorem dot_pack {ι : Type} {F m : ℕ} {Q : ℤ} (r : ι → Pr) (s : ι → SP) (g g' : ι → ℕ → ℤ) (L : List ι) :
    (∀ e ∈ L, IsPack F m (r e).re (g e) ∧ IsPack F m (r e).im (g' e) ∧ ∀ i < m, |(s e).c.z * g e i| ≤ Q ∧ |(s e).s.z * g' e i| ≤ Q) →
    ∀ (acc : ℕ) (f : ℕ → ℤ), IsPack F m acc f → (∀ i < m, 2 * Q * (L.length : ℤ) ≤ f i) →
      IsPack F m (dotS (L.map r) (L.map s) acc) (fun i => f i + (L.map fun e => (s e).c.z * g e i + (s e).s.z * g' e i).sum) := by
  induction L with
  | nil =>
    intro _ acc f h _
    exact h.congr fun i _ => by rw [List.map_nil, List.sum_nil, add_zero]
  | cons e L ih =>
    intro h acc f ha hf
    obtain ⟨h1, h2, h3⟩ := h e List.mem_cons_self
    have hb : ∀ i < m, 2 * Q * (L.length : ℤ) + 2 * Q ≤ f i ∧ 0 ≤ Q * (L.length : ℤ) := fun i hi => by
      have hQ : 0 ≤ Q := (abs_nonneg _).trans (h3 i hi).1
      have h4 := hf i hi
      rw [List.length_cons, Nat.cast_add, Nat.cast_one] at h4
      exact ⟨by linarith only [h4], mul_nonneg hQ (Int.natCast_nonneg _)⟩
    have k1 := sadd_pack (s e).c ha h1 fun i hi => by
      have b1 := (abs_le.1 (h3 i hi).1).1
      have b2 := (abs_nonneg _).trans (h3 i hi).1
      linarith only [b1, b2, (hb i hi).1, (hb i hi).2]
    have k2 := sadd_pack (s e).s k1 h2 fun i hi => by
      have b1 := (abs_le.1 (h3 i hi).1).1
      have b2 := (abs_le.1 (h3 i hi).2).1
      linarith only [b1, b2, (hb i hi).1, (hb i hi).2]
    show IsPack F m (dotS (L.map r) (L.map s) (sadd (sadd acc (s e).c (r e).re) (s e).s (r e).im)) _
    refine (ih (fun e' he' => h e' (List.mem_cons_of_mem _ he')) _ _ k2 fun i hi => ?_).congr fun i _ => ?_
    · have b1 := (abs_le.1 (h3 i hi).1).1
      have b2 := (abs_le.1 (h3 i hi).2).1
      linarith only [b1, b2, (hb i hi).1]
    · simp only [List.map_cons, List.sum_cons]
      ring

theorem abs_sum_le {ι : Type} (φ : ι → ℤ) (Q : ℤ) (L : List ι) (h : ∀ e ∈ L, |φ e| ≤ Q) : |(L.map φ).sum| ≤ Q * (L.length : ℤ) := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have h1 := h e List.mem_cons_self
    have h2 := ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
    have h3 := abs_add_le (φ e) (L.map φ).sum
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [h1, h2, h3]

theorem neg_sum {ι : Type} (φ : ι → ℤ) (L : List ι) : (L.map fun e => -φ e).sum = -(L.map φ).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/- ### 4. The waves with even and with odd `q` -/

theorem split_cons (w : PairCert.Wave) (g : List PairCert.Wave) (k : ℕ) :
    (w.q % 2 = 0 ∧ splitQ false (w :: g) k = (k, w) :: splitQ false g (k + 1) ∧ splitQ true (w :: g) k = splitQ true g (k + 1)) ∨
      (w.q % 2 = 1 ∧ splitQ false (w :: g) k = splitQ false g (k + 1) ∧ splitQ true (w :: g) k = (k, w) :: splitQ true g (k + 1)) := by
  have e0 : splitQ false (w :: g) k = @Bool.rec (fun _ => List (Prod Nat PairCert.Wave)) (splitQ false g (k + 1)) ((k, w) :: splitQ false g (k + 1))
      (Nat.beq (w.q % 2) 0) := rfl
  have e1 : splitQ true (w :: g) k = @Bool.rec (fun _ => List (Prod Nat PairCert.Wave)) (splitQ true g (k + 1)) ((k, w) :: splitQ true g (k + 1))
      (Nat.beq (w.q % 2) 1) := rfl
  rw [e0, e1]
  rcases Nat.mod_two_eq_zero_or_one w.q with h | h
  · rw [h]
    exact Or.inl ⟨rfl, rfl, rfl⟩
  · rw [h]
    exact Or.inr ⟨rfl, rfl, rfl⟩

theorem split_sum (φ : ℕ × PairCert.Wave → ℤ) (g : List PairCert.Wave) : ∀ k : ℕ, ((splitQ false g k).map φ).sum + ((splitQ true g k).map φ).sum =
    ∑ i ∈ Finset.range g.length, φ (k + i, g.getD i ⟨0, true⟩) := by
  induction g with
  | nil => exact fun _ => rfl
  | cons w g ih =>
    intro k
    have h1 : ∑ i ∈ Finset.range (w :: g).length, φ (k + i, (w :: g).getD i ⟨0, true⟩) =
        ∑ i ∈ Finset.range g.length, φ (k + 1 + i, g.getD i ⟨0, true⟩) + φ (k, w) := by
      rw [List.length_cons, Finset.sum_range_succ']
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
      rw [List.getD_cons_succ, show k + (i + 1) = k + 1 + i by omega]
    rw [h1, ← ih (k + 1)]
    rcases split_cons w g k with ⟨-, e0, e1⟩ | ⟨-, e0, e1⟩
    · rw [e0, e1, List.map_cons, List.sum_cons]
      ring
    · rw [e0, e1, List.map_cons, List.sum_cons]
      ring

theorem split_mem (g : List PairCert.Wave) : ∀ (k : ℕ) (e : ℕ × PairCert.Wave), (e ∈ splitQ false g k → (∃ i < g.length, e.1 = k + i) ∧ e.2.q % 2 = 0) ∧
    (e ∈ splitQ true g k → (∃ i < g.length, e.1 = k + i) ∧ e.2.q % 2 = 1) := by
  induction g with
  | nil => exact fun _ e => ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h List.not_mem_nil⟩
  | cons w g ih =>
    intro k e
    obtain ⟨i0, i1⟩ := ih (k + 1) e
    have up : (∃ i < g.length, e.1 = k + 1 + i) → ∃ i < (w :: g).length, e.1 = k + i := fun ⟨i, hi, he⟩ =>
      ⟨i + 1, by rw [List.length_cons]; omega, by omega⟩
    rcases split_cons w g k with ⟨hq, e0, e1⟩ | ⟨hq, e0, e1⟩
    · rw [e0, e1]
      refine ⟨fun h => ?_, fun h => ⟨up (i1 h).1, (i1 h).2⟩⟩
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨⟨0, by rw [List.length_cons]; omega, rfl⟩, hq⟩
      · exact ⟨up (i0 h).1, (i0 h).2⟩
    · rw [e0, e1]
      refine ⟨fun h => ⟨up (i0 h).1, (i0 h).2⟩, fun h => ?_⟩
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨⟨0, by rw [List.length_cons]; omega, rfl⟩, hq⟩
      · exact ⟨up (i1 h).1, (i1 h).2⟩

theorem split_len (g : List PairCert.Wave) : ∀ k : ℕ, (splitQ false g k).length = (g.filter fun w : PairCert.Wave => decide (w.q % 2 = 0)).length ∧
    (splitQ true g k).length = (g.filter fun w : PairCert.Wave => decide (w.q % 2 = 1)).length := by
  induction g with
  | nil => exact fun _ => ⟨rfl, rfl⟩
  | cons w g ih =>
    intro k
    obtain ⟨i0, i1⟩ := ih (k + 1)
    rcases split_cons w g k with ⟨hq, e0, e1⟩ | ⟨hq, e0, e1⟩
    · rw [e0, e1]
      constructor
      · rw [List.filter_cons_of_pos (by simp [hq]), List.length_cons, List.length_cons, i0]
      · rw [List.filter_cons_of_neg (by simp [hq]), i1]
    · rw [e0, e1]
      constructor
      · rw [List.filter_cons_of_neg (by simp [hq]), i0]
      · rw [List.filter_cons_of_pos (by simp [hq]), List.length_cons, List.length_cons, i1]

theorem split_mem' (od : Bool) (g : List PairCert.Wave) (k : ℕ) (e : ℕ × PairCert.Wave) (h : e ∈ splitQ od g k) : ∃ i < g.length, e.1 = k + i := by
  cases od with
  | false => exact ((split_mem g k e).1 h).1
  | true => exact ((split_mem g k e).2 h).1

theorem split_len' {groups : List (List PairCert.Wave)} (hg : GrpOK groups) (od : Bool) {p : ℕ} (hp : p < 5) (k : ℕ) :
    (splitQ od (groups.getD p []) k).length ≤ 4 := by
  have hm : groups.getD p [] ∈ groups := by
    have h : p < groups.length := by rw [hg.len]; exact hp
    rw [List.getD_eq_getElem _ _ h]
    exact List.getElem_mem h
  cases od with
  | false => rw [(split_len _ k).1]; exact hg.even _ hm
  | true => rw [(split_len _ k).2]; exact hg.odd _ hm

/- ### 5. The rows of a wave -/

theorem exT_pack {F n ext x : ℕ} {f : ℕ → ℤ} (C : ConT) (he : C.ext = ext) (hl : C.lowE = 2 ^ (F * ext) - 1) (hf : C.fn = F * n) (hx : IsPack F n x f)
    (h0 : ∀ i < n, 0 ≤ f i) (h1 : ∀ i < n, f i < 2 ^ F) (hm : ext ≤ n) : IsPack F (n + ext) (exT C x) (fun t => f (t % n)) := by
  unfold exT
  rw [he]
  cases ext with
  | zero =>
    show IsPack F n x _
    exact hx.congr fun t ht => by rw [Nat.mod_eq_of_lt ht]
  | succ e =>
    show IsPack F (n + (e + 1)) (x + (x &&& C.lowE) <<< C.fn) _
    rw [hl, hf, Nat.shiftLeft_eq]
    refine (hx.append (hx.take h0 h1 hm)).congr fun t ht => ?_
    by_cases h : t < n
    · simp only [if_pos h, Nat.mod_eq_of_lt h]
    · simp only [if_neg h]
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The digits of the wave that stands at the slot `σ`. -/
def zs (groups : List (List PairCert.Wave)) (z : ℕ → ℕ → ℕ → ℤ × ℤ) (σ j : ℕ) : ℤ × ℤ := z (waveAt2 groups σ).1 (waveAt2 groups σ).2 j

/-- The digits of the rows of a wave. -/
def dR (l : LP) (n R : ℕ) (v : ℕ → ℤ × ℤ) (t : ℕ) : ℤ := if t < R then (v (t % n)).1 + 2 ^ l.bw else (v ((t - R) % n)).2 + 2 ^ l.bw
def dI (l : LP) (n R : ℕ) (v : ℕ → ℤ × ℤ) (t : ℕ) : ℤ := if t < R then 2 ^ l.bw - (v (t % n)).2 else (v ((t - R) % n)).1 + 2 ^ l.bw

variable {P : Par} {groups : List (List PairCert.Wave)} {l : LP} {Z ext : ℕ} {z : ℕ → ℕ → ℕ → ℤ × ℤ}

theorem zs_bd (hg : groups.length = 5) (hZ : ZHolds P l groups Z z) {σ j : ℕ} (hσ : σ < kwOf groups) (hj : j < P.n) :
    (-2 ^ l.bw ≤ (zs groups z σ j).1 ∧ (zs groups z σ j).1 < 2 ^ l.bw) ∧ -2 ^ l.bw ≤ (zs groups z σ j).2 ∧ (zs groups z σ j).2 < 2 ^ l.bw := by
  obtain ⟨a, b, -⟩ := (slotStmt groups).2.1 σ hσ
  rw [hg] at a
  exact ⟨hZ.2 _ a _ b j hj false, hZ.2 _ a _ b j hj true⟩

theorem row_pack (hP : P.Good) (hg : groups.length = 5) (hr : 4096 * (2 : ℤ) ^ l.bw ≤ 2 ^ P.F) (he : ext ≤ P.n) (hZ : ZHolds P l groups Z z) {σ : ℕ}
    (hσ : σ < kwOf groups) :
    IsPack P.F ((P.n + ext) + (P.n + ext)) (rowsZ (cT P l (kwOf groups) ext) Z (P.F * P.n * σ)).re (dR l P.n (P.n + ext) (zs groups z σ)) ∧
      IsPack P.F ((P.n + ext) + (P.n + ext)) (rowsZ (cT P l (kwOf groups) ext) Z (P.F * P.n * σ)).im (dI l P.n (P.n + ext) (zs groups z σ)) := by
  have hF := hP.F_pos
  have hn := hP.n_pos
  have hB : (0 : ℤ) < 2 ^ l.bw := by positivity
  have hK : 0 < kwOf groups := by omega
  have hZ1 : IsPack P.F (P.n * (2 * kwOf groups)) Z (wd groups P.n fun im p i j => part im (z p i j) + 2 ^ l.bw) := by
    rw [mul_comm P.n]
    exact hZ.1
  have dig : ∀ (im : Bool) (σ' j : ℕ), σ' < kwOf groups → j < P.n → ∀ D : ℕ, D / P.n = (if im then kwOf groups + σ' else σ') → D % P.n = j →
      wd groups P.n (fun im p i j => part im (z p i j) + 2 ^ l.bw) D = part im (zs groups z σ' j) + 2 ^ l.bw := by
    intro im σ' j hs hj D h1 h2
    have e : wd groups P.n (fun im p i j => part im (z p i j) + 2 ^ l.bw) D =
        part (decide (kwOf groups ≤ D / P.n)) (z (waveAt2 groups (D / P.n % kwOf groups)).1 (waveAt2 groups (D / P.n % kwOf groups)).2 (D % P.n)) + 2 ^ l.bw := rfl
    rw [e, h1, h2]
    cases im with
    | false =>
      have a1 : (if false = true then kwOf groups + σ' else σ') = σ' := rfl
      rw [a1, decide_eq_false (by omega), Nat.mod_eq_of_lt hs]
      rfl
    | true =>
      have a1 : (if true = true then kwOf groups + σ' else σ') = kwOf groups + σ' := rfl
      rw [a1, decide_eq_true (by omega), Nat.add_mod_left, Nat.mod_eq_of_lt hs]
      rfl
  have hb : ∀ D < P.n * (2 * kwOf groups), 0 ≤ wd groups P.n (fun im p i j => part im (z p i j) + 2 ^ l.bw) D ∧
      wd groups P.n (fun im p i j => part im (z p i j) + 2 ^ l.bw) D < 2 ^ P.F := by
    intro D hD
    have hj : D % P.n < P.n := Nat.mod_lt _ hn
    have hd : D / P.n < 2 * kwOf groups := Nat.div_lt_of_lt_mul hD
    by_cases h : D / P.n < kwOf groups
    · rw [dig false (D / P.n) (D % P.n) h hj D rfl rfl]
      have := (zs_bd hg hZ h hj).1
      rw [PackW.part_false]
      constructor
      · linarith only [this.1]
      · linarith only [this.2, hr, hB]
    · rw [dig true (D / P.n - kwOf groups) (D % P.n) (by omega) hj D (by show D / P.n = kwOf groups + (D / P.n - kwOf groups); omega) rfl]
      have := (zs_bd hg hZ (by omega : D / P.n - kwOf groups < kwOf groups) hj).2
      rw [PackW.part_true]
      constructor
      · linarith only [this.1]
      · linarith only [this.2, hr, hB]
  have c1 := (hZ1.chunk (z := σ) (fun D hD => (hb D hD).1) (fun D hD => (hb D hD).2) (by omega)).congr (g := fun j => (zs groups z σ j).1 + 2 ^ l.bw)
    fun j hj => by
      obtain ⟨d1, d2⟩ := PackW.divmod_unique hj (rfl : P.n * σ + j = P.n * σ + j)
      exact dig false σ j hσ hj _ d1 d2
  have c2 := (hZ1.chunk (z := kwOf groups + σ) (fun D hD => (hb D hD).1) (fun D hD => (hb D hD).2) (by omega)).congr
    (g := fun j => (zs groups z σ j).2 + 2 ^ l.bw) fun j hj => by
      obtain ⟨d1, d2⟩ := PackW.divmod_unique hj (rfl : P.n * (kwOf groups + σ) + j = P.n * (kwOf groups + σ) + j)
      exact dig true σ j hσ hj _ d1 d2
  have lE : (cT P l (kwOf groups) ext).lowE = 2 ^ (P.F * ext) - 1 := congrArg (fun z : ℕ => z - 1) (one_shl (P.F * ext))
  have x1 : IsPack P.F (P.n + ext) (exT (cT P l (kwOf groups) ext) ((Z >>> (P.F * P.n * σ)) &&& (2 ^ (P.F * P.n) - 1)))
      (fun t => (zs groups z σ (t % P.n)).1 + 2 ^ l.bw) := exT_pack (cT P l (kwOf groups) ext) rfl lE rfl c1 (fun j hj => by linarith only [(zs_bd hg hZ hσ hj).1.1])
    (fun j hj => by linarith only [(zs_bd hg hZ hσ hj).1.2, hr, hB]) he
  have x2 : IsPack P.F (P.n + ext) (exT (cT P l (kwOf groups) ext) ((Z >>> (P.F * P.n * (kwOf groups + σ))) &&& (2 ^ (P.F * P.n) - 1)))
      (fun t => (zs groups z σ (t % P.n)).2 + 2 ^ l.bw) := exT_pack (cT P l (kwOf groups) ext) rfl lE rfl c2 (fun j hj => by linarith only [(zs_bd hg hZ hσ hj).2.1])
    (fun j hj => by linarith only [(zs_bd hg hZ hσ hj).2.2, hr, hB]) he
  have hc : IsPack P.F (P.n + ext) (cT P l (kwOf groups) ext).cC (fun _ => ((2 ^ (l.bw + 1) : ℕ) : ℤ)) := by
    have e : (cT P l (kwOf groups) ext).cC = 2 ^ (l.bw + 1) * rep P.F (P.n + ext) := congrArg (fun z : ℕ => 2 ^ (l.bw + 1) * z) (repS_eq P.F (P.n + ext))
    rw [e]
    exact const_pack hF _ _
  have e2 : ((2 ^ (l.bw + 1) : ℕ) : ℤ) = 2 * 2 ^ l.bw := by push_cast; ring
  have x3 := hc.sub x2 fun t _ => by
    have := (zs_bd hg hZ hσ (Nat.mod_lt t hn)).2.2
    rw [e2]
    linarith only [this]
  have hl : (cT P l (kwOf groups) ext).lown = 2 ^ (P.F * P.n) - 1 := congrArg (fun z : ℕ => z - 1) (one_shl (P.F * P.n))
  have ho : P.F * P.n * σ + (cT P l (kwOf groups) ext).hk = P.F * P.n * (kwOf groups + σ) := by
    show P.F * P.n * σ + P.F * P.n * kwOf groups = _
    ring
  have hre : (rowsZ (cT P l (kwOf groups) ext) Z (P.F * P.n * σ)).re = exT (cT P l (kwOf groups) ext) ((Z >>> (P.F * P.n * σ)) &&& (2 ^ (P.F * P.n) - 1)) +
      exT (cT P l (kwOf groups) ext) ((Z >>> (P.F * P.n * (kwOf groups + σ))) &&& (2 ^ (P.F * P.n) - 1)) * 2 ^ (P.F * (P.n + ext)) := by
    rw [← ho, ← hl, ← Nat.shiftLeft_eq]
    rfl
  have him : (rowsZ (cT P l (kwOf groups) ext) Z (P.F * P.n * σ)).im = ((cT P l (kwOf groups) ext).cC -
      exT (cT P l (kwOf groups) ext) ((Z >>> (P.F * P.n * (kwOf groups + σ))) &&& (2 ^ (P.F * P.n) - 1))) +
      exT (cT P l (kwOf groups) ext) ((Z >>> (P.F * P.n * σ)) &&& (2 ^ (P.F * P.n) - 1)) * 2 ^ (P.F * (P.n + ext)) := by
    rw [← ho, ← hl, ← Nat.shiftLeft_eq]
    rfl
  rw [hre, him]
  constructor
  · exact (x1.append x2).congr fun t _ => rfl
  · refine (x3.append x1).congr fun t _ => ?_
    by_cases ht : t < P.n + ext
    · simp only [dI, if_pos ht]
      rw [e2]
      ring
    · simp only [dI, if_neg ht]

/- ### 6. One parity at one position -/

/-- What one wave brings to the row at `y`, with its bias. -/
def tm (l : LP) (im : Bool) (w : PairCert.Wave) (y : ℕ) (v : ℤ × ℤ) : ℤ :=
  if im then ctN l.tt (2 * l.H) (w.q * y) * (v.2 + 2 ^ l.bw) + w.sg * snN l.tt (2 * l.H) (w.q * y) * (v.1 + 2 ^ l.bw)
  else ctN l.tt (2 * l.H) (w.q * y) * (v.1 + 2 ^ l.bw) + w.sg * snN l.tt (2 * l.H) (w.q * y) * (2 ^ l.bw - v.2)

theorem tm_f (l : LP) (w : PairCert.Wave) (y : ℕ) (v : ℤ × ℤ) : tm l false w y v =
    ctN l.tt (2 * l.H) (w.q * y) * (v.1 + 2 ^ l.bw) + w.sg * snN l.tt (2 * l.H) (w.q * y) * (2 ^ l.bw - v.2) := rfl
theorem tm_t (l : LP) (w : PairCert.Wave) (y : ℕ) (v : ℤ × ℤ) : tm l true w y v =
    ctN l.tt (2 * l.H) (w.q * y) * (v.2 + 2 ^ l.bw) + w.sg * snN l.tt (2 * l.H) (w.q * y) * (v.1 + 2 ^ l.bw) := rfl

/-- The sum over the waves of one parity. -/
def Sg (l : LP) (groups : List (List PairCert.Wave)) (z : ℕ → ℕ → ℕ → ℤ × ℤ) (p : ℕ) (od im : Bool) (y j : ℕ) : ℤ :=
  ((splitQ od (groups.getD p []) (slot0 groups p)).map fun e : ℕ × PairCert.Wave => tm l im e.2 y (zs groups z e.1 j)).sum

/-- The scalars of a wave, as `scY` makes them. -/
def sF (l : LP) (y : ℕ) (e : ℕ × PairCert.Wave) : SP :=
  SP.mk (nthL (SI.mk false 0) (cosL l.tt (Nat.mul 2 l.H)) (Nat.mod (Nat.mul e.2.q y) (Nat.mul 2 l.H)))
    (flipS (@Bool.rec (fun _ => Bool) true false e.2.up) (nthL (SI.mk false 0) (sinL l.tt (Nat.mul 2 l.H)) (Nat.mod (Nat.mul e.2.q y) (Nat.mul 2 l.H))))

theorem flip_sg (w : PairCert.Wave) (s : SI) : (flipS (@Bool.rec (fun _ => Bool) true false w.up) s).z = w.sg * s.z := by
  obtain ⟨q, up⟩ := w
  obtain ⟨ng, v⟩ := s
  cases up <;> cases ng
  · show -(v : ℤ) = -1 * (v : ℤ)
    ring
  · show (v : ℤ) = -1 * -(v : ℤ)
    ring
  · show (v : ℤ) = 1 * (v : ℤ)
    ring
  · show -(v : ℤ) = 1 * -(v : ℤ)
    ring

theorem sg_abs (w : PairCert.Wave) (x : ℤ) : |w.sg * x| = |x| := by
  obtain ⟨q, up⟩ := w
  cases up
  · show |(-1 : ℤ) * x| = |x|
    rw [neg_one_mul, abs_neg]
  · show |(1 : ℤ) * x| = |x|
    rw [one_mul]

/-- The sum over the waves of one parity, as `groupZ` makes it. -/
def VV (P : Par) (l : LP) (groups : List (List PairCert.Wave)) (Z ext p : ℕ) (od : Bool) (y : ℕ) : ℕ :=
  dotS (mapL (rowsZ (cT P l (kwOf groups) ext) Z) (mapL (fun w : ℕ × PairCert.Wave => Nat.mul (Nat.mul P.F (Nat.mul P.c P.nc)) w.1)
      (splitQ od (groups.getD p []) (slot0 groups p))))
    (scY (cosL l.tt (Nat.mul 2 l.H)) (sinL l.tt (Nat.mul 2 l.H)) (Nat.mul 2 l.H) y (splitQ od (groups.getD p []) (slot0 groups p))) (cT P l (kwOf groups) ext).y1

theorem kY_cast (l : LP) : (kY l : ℤ) = 16 * (2 ^ l.bw * l.tt) := by
  unfold kY
  push_cast
  ring

theorem room_z (hT : TransRoom P l) : (1 : ℤ) ≤ l.tt ∧ 4096 * ((2 : ℤ) ^ l.bw * l.tt) ≤ 2 ^ P.F ∧ 4096 * (2 : ℤ) ^ l.bw ≤ 2 ^ P.F := by
  have h1 : (1 : ℤ) ≤ l.tt := by exact_mod_cast hT.tt_pos
  have hB : (0 : ℤ) < 2 ^ l.bw := by positivity
  have h2 : (2 : ℤ) ^ (l.bw + 12) * (l.tt : ℤ) ^ 2 ≤ 2 ^ P.F := by exact_mod_cast hT.room
  have h3 : (2 : ℤ) ^ l.bw * 1 ≤ 2 ^ l.bw * l.tt := mul_le_mul_of_nonneg_left h1 hB.le
  have h4 : (2 : ℤ) ^ l.bw * l.tt * 1 ≤ 2 ^ l.bw * l.tt * l.tt := mul_le_mul_of_nonneg_left h1 (by positivity)
  have e : (2 : ℤ) ^ (l.bw + 12) * (l.tt : ℤ) ^ 2 = 4096 * (2 ^ l.bw * l.tt * l.tt) := by ring
  rw [e] at h2
  exact ⟨h1, by linarith only [h2, h4], by linarith only [h2, h3, h4]⟩

theorem slot_lt (hg : groups.length = 5) (od : Bool) {p : ℕ} (hp : p < 5) {e : ℕ × PairCert.Wave} (h : e ∈ splitQ od (groups.getD p []) (slot0 groups p)) :
    e.1 < kwOf groups := by
  obtain ⟨i, hi, he⟩ := split_mem' od _ _ _ h
  rw [he]
  exact ((slotStmt groups).1 p (by rw [hg]; exact hp) i hi).1

theorem Sg_bd (hC : CsStmt) (hg : GrpOK groups) (hT : TransRoom P l) (ht : l.tt ≤ 2 ^ 140) (hZ : ZHolds P l groups Z z) {p : ℕ} (hp : p < 5) (od im : Bool)
    (y : ℕ) {j : ℕ} (hj : j < P.n) : |Sg l groups z p od im y j| ≤ kY l := by
  have hc := (hC l.tt l.H hT.H_pos hT.H_even hT.H_dvd ht).2.2.1
  have hT0 : (0 : ℤ) ≤ l.tt := Int.natCast_nonneg _
  have hB : (0 : ℤ) < 2 ^ l.bw := by positivity
  have k := abs_sum_le (fun e : ℕ × PairCert.Wave => tm l im e.2 y (zs groups z e.1 j)) (l.tt * (2 * 2 ^ l.bw) + l.tt * (2 * 2 ^ l.bw))
    (splitQ od (groups.getD p []) (slot0 groups p)) fun e he => by
      obtain ⟨⟨a1, a2⟩, b1, b2⟩ := zs_bd hg.len hZ (slot_lt hg.len od hp he) hj
      obtain ⟨c1, c2, -⟩ := hc (e.2.q * y)
      have q1 : |(zs groups z e.1 j).1 + 2 ^ l.bw| ≤ 2 * 2 ^ l.bw := abs_le.2 ⟨by linarith only [a1, hB], by linarith only [a2]⟩
      have q2 : |(zs groups z e.1 j).2 + 2 ^ l.bw| ≤ 2 * 2 ^ l.bw := abs_le.2 ⟨by linarith only [b1, hB], by linarith only [b2]⟩
      have q3 : |2 ^ l.bw - (zs groups z e.1 j).2| ≤ 2 * 2 ^ l.bw := abs_le.2 ⟨by linarith only [b2, hB], by linarith only [b1]⟩
      cases im with
      | false =>
        rw [tm_f]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_mul c1 q1 (abs_nonneg _) hT0
        · rw [abs_mul, sg_abs]
          exact mul_le_mul c2 q3 (abs_nonneg _) hT0
      | true =>
        rw [tm_t]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_mul c1 q2 (abs_nonneg _) hT0
        · rw [abs_mul, sg_abs]
          exact mul_le_mul c2 q1 (abs_nonneg _) hT0
  have hl : ((splitQ od (groups.getD p []) (slot0 groups p)).length : ℤ) ≤ 4 := by exact_mod_cast split_len' hg od hp _
  have k2 := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (l.tt : ℤ) * (2 * 2 ^ l.bw) + l.tt * (2 * 2 ^ l.bw))
  rw [kY_cast]
  exact k.trans (by linarith only [k2])

theorem V_pack (hC : CsStmt) (hP : P.Good) (hg : GrpOK groups) (hT : TransRoom P l) (ht : l.tt ≤ 2 ^ 140) (he : ext ≤ P.n) (hZ : ZHolds P l groups Z z) {p : ℕ}
    (hp : p < 5) (od : Bool) (y : ℕ) :
    IsPack P.F ((P.n + ext) + (P.n + ext)) (VV P l groups Z ext p od y)
      (fun t => if t < P.n + ext then (kY l : ℤ) + Sg l groups z p od false y (t % P.n) else (kY l : ℤ) + Sg l groups z p od true y ((t - (P.n + ext)) % P.n)) := by
  obtain ⟨-, -, hc, hs⟩ := hC l.tt l.H hT.H_pos hT.H_even hT.H_dvd ht
  have hn := hP.n_pos
  have hT0 : (0 : ℤ) ≤ l.tt := Int.natCast_nonneg _
  have hB : (0 : ℤ) < 2 ^ l.bw := by positivity
  have hr := (room_z hT).2.2
  have sc : ∀ e : ℕ × PairCert.Wave, (sF l y e).c.z = ctN l.tt (2 * l.H) (e.2.q * y) := fun e => (hs (e.2.q * y)).1
  have ss : ∀ e : ℕ × PairCert.Wave, (sF l y e).s.z = e.2.sg * snN l.tt (2 * l.H) (e.2.q * y) := fun e =>
    (flip_sg e.2 _).trans (congrArg (fun x : ℤ => e.2.sg * x) (hs (e.2.q * y)).2)
  have e1 : mapL (rowsZ (cT P l (kwOf groups) ext) Z) (mapL (fun w : ℕ × PairCert.Wave => Nat.mul (Nat.mul P.F (Nat.mul P.c P.nc)) w.1)
      (splitQ od (groups.getD p []) (slot0 groups p))) =
      (splitQ od (groups.getD p []) (slot0 groups p)).map fun e : ℕ × PairCert.Wave => rowsZ (cT P l (kwOf groups) ext) Z (P.F * P.n * e.1) := by
    simp only [mapL_eq, List.map_map]
    rfl
  have e2 : scY (cosL l.tt (Nat.mul 2 l.H)) (sinL l.tt (Nat.mul 2 l.H)) (Nat.mul 2 l.H) y (splitQ od (groups.getD p []) (slot0 groups p)) =
      (splitQ od (groups.getD p []) (slot0 groups p)).map (sF l y) := mapL_eq _ _
  have hy : IsPack P.F ((P.n + ext) + (P.n + ext)) (cT P l (kwOf groups) ext).y1 (fun _ => (kY l : ℤ)) := by
    have e : (cT P l (kwOf groups) ext).y1 = kY l * rep P.F ((P.n + ext) + (P.n + ext)) := by
      rw [← two_mul]
      exact congrArg (fun z : ℕ => kY l * z) (repS_eq P.F (2 * (P.n + ext)))
    rw [e]
    exact const_pack hP.F_pos _ _
  have hl : ((splitQ od (groups.getD p []) (slot0 groups p)).length : ℤ) ≤ 4 := by exact_mod_cast split_len' hg od hp _
  unfold VV
  rw [e1, e2]
  refine (dot_pack (Q := l.tt * (2 * 2 ^ l.bw)) (fun e : ℕ × PairCert.Wave => rowsZ (cT P l (kwOf groups) ext) Z (P.F * P.n * e.1)) (sF l y)
    (fun e => dR l P.n (P.n + ext) (zs groups z e.1)) (fun e => dI l P.n (P.n + ext) (zs groups z e.1)) _ (fun e he' => ?_) _ (fun _ => (kY l : ℤ)) hy
    (fun _ _ => ?_)).congr fun t _ => ?_
  · have hσ := slot_lt hg.len od hp he'
    obtain ⟨r1, r2⟩ := row_pack hP hg.len hr he hZ hσ
    refine ⟨r1, r2, fun t _ => ?_⟩
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := zs_bd hg.len hZ hσ (Nat.mod_lt t hn)
    obtain ⟨⟨a3, a4⟩, b3, b4⟩ := zs_bd hg.len hZ hσ (Nat.mod_lt (t - (P.n + ext)) hn)
    obtain ⟨c1, c2, -⟩ := hc (e.2.q * y)
    have q1 : |dR l P.n (P.n + ext) (zs groups z e.1) t| ≤ 2 * 2 ^ l.bw := by
      unfold dR
      split_ifs
      · exact abs_le.2 ⟨by linarith only [a1, hB], by linarith only [a2]⟩
      · exact abs_le.2 ⟨by linarith only [b3, hB], by linarith only [b4]⟩
    have q2 : |dI l P.n (P.n + ext) (zs groups z e.1) t| ≤ 2 * 2 ^ l.bw := by
      unfold dI
      split_ifs
      · exact abs_le.2 ⟨by linarith only [b2, hB], by linarith only [b1]⟩
      · exact abs_le.2 ⟨by linarith only [a3, hB], by linarith only [a4]⟩
    constructor
    · rw [sc, abs_mul]
      exact mul_le_mul c1 q1 (abs_nonneg _) hT0
    · rw [ss, abs_mul, sg_abs]
      exact mul_le_mul c2 q2 (abs_nonneg _) hT0
  · have k := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2 * ((l.tt : ℤ) * (2 * 2 ^ l.bw)))
    rw [kY_cast]
    exact k.trans (by linarith only)
  · by_cases ht' : t < P.n + ext
    · rw [if_pos ht']
      refine congrArg (fun L : List ℤ => (kY l : ℤ) + L.sum) (List.map_congr_left fun e _ => ?_)
      rw [sc, ss, tm_f]
      simp only [dR, dI, if_pos ht']
    · rw [if_neg ht']
      refine congrArg (fun L : List ℤ => (kY l : ℤ) + L.sum) (List.map_congr_left fun e _ => ?_)
      rw [sc, ss, tm_t]
      simp only [dR, dI, if_neg ht']

/- ### 7. Both parities, and `y + H` -/

theorem X_eq (hg : groups.length = 5) {p : ℕ} (hp : p < 5) (im : Bool) (y j : ℕ) :
    Sg l groups z p false im y j + Sg l groups z p true im y j = part im (Yz l groups z p y j) + bY l groups p y := by
  unfold Sg
  rw [split_sum]
  have e : ∀ i ∈ Finset.range (groups.getD p []).length, tm l im ((groups.getD p []).getD i ⟨0, true⟩) y (zs groups z (slot0 groups p + i) j) =
      tm l im ((groups.getD p []).getD i ⟨0, true⟩) y (z p i j) := fun i hi => by
    unfold zs
    rw [((slotStmt groups).1 p (by rw [hg]; exact hp) i (Finset.mem_range.1 hi)).2]
  refine (Finset.sum_congr rfl e).trans ?_
  cases im with
  | false =>
    show _ = (Yint groups (ctN l.tt (2 * l.H)) (snN l.tt (2 * l.H)) z p y j).1 + bY l groups p y
    simp only [Yint, bY, waveNum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tm_f]
    ring
  | true =>
    show _ = (Yint groups (ctN l.tt (2 * l.H)) (snN l.tt (2 * l.H)) z p y j).2 + bY l groups p y
    simp only [Yint, bY, waveNum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tm_t]
    ring

theorem per_two {f : ℕ → ℤ} {H : ℕ} (h : ∀ k, f (k + H) = -f k) (u k : ℕ) : f (k + 2 * u * H) = f k := by
  induction u with
  | zero => rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
  | succ u ih => rw [show k + 2 * (u + 1) * H = k + 2 * u * H + H + H by ring, h, h, neg_neg, ih]

theorem Sg_even {p : ℕ} (hs : ∀ k : ℕ, ctN l.tt (2 * l.H) (k + l.H) = -ctN l.tt (2 * l.H) k ∧ snN l.tt (2 * l.H) (k + l.H) = -snN l.tt (2 * l.H) k) (im : Bool)
    (y j : ℕ) : Sg l groups z p false im (y + l.H) j = Sg l groups z p false im y j := by
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  have hq := ((split_mem _ _ e).1 he).2
  have e1 : e.2.q * (y + l.H) = e.2.q * y + 2 * (e.2.q / 2) * l.H := by
    rw [show 2 * (e.2.q / 2) = e.2.q by omega]
    ring
  have h1 := per_two (fun k => (hs k).1) (e.2.q / 2) (e.2.q * y)
  have h2 := per_two (fun k => (hs k).2) (e.2.q / 2) (e.2.q * y)
  cases im with
  | false => rw [tm_f, tm_f, e1, h1, h2]
  | true => rw [tm_t, tm_t, e1, h1, h2]

theorem Sg_odd {p : ℕ} (hs : ∀ k : ℕ, ctN l.tt (2 * l.H) (k + l.H) = -ctN l.tt (2 * l.H) k ∧ snN l.tt (2 * l.H) (k + l.H) = -snN l.tt (2 * l.H) k) (im : Bool)
    (y j : ℕ) : Sg l groups z p true im (y + l.H) j = -Sg l groups z p true im y j := by
  unfold Sg
  rw [← neg_sum]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  have hq := ((split_mem _ _ e).2 he).2
  have e1 : e.2.q * (y + l.H) = e.2.q * y + 2 * (e.2.q / 2) * l.H + l.H := by
    have e3 : e.2.q = 2 * (e.2.q / 2) + 1 := by omega
    calc e.2.q * (y + l.H) = e.2.q * y + e.2.q * l.H := by ring
      _ = e.2.q * y + (2 * (e.2.q / 2) + 1) * l.H := by rw [← e3]
      _ = _ := by ring
  have h1 := per_two (fun k => (hs k).1) (e.2.q / 2) (e.2.q * y)
  have h2 := per_two (fun k => (hs k).2) (e.2.q / 2) (e.2.q * y)
  cases im with
  | false =>
    rw [tm_f, tm_f, e1, (hs _).1, (hs _).2, h1, h2]
    ring
  | true =>
    rw [tm_t, tm_t, e1, (hs _).1, (hs _).2, h1, h2]
    ring

/-- The two halves of a double row. -/
theorem halves {F R x : ℕ} {a b : ℕ → ℤ} (h : IsPack F (R + R) x (fun t => if t < R then a t else b (t - R))) (ha : ∀ t < R, 0 ≤ a t ∧ a t < 2 ^ F)
    (hb : ∀ t < R, 0 ≤ b t ∧ b t < 2 ^ F) : IsPack F R (x &&& (2 ^ (F * R) - 1)) a ∧ IsPack F R (x >>> (F * R)) b := by
  have h2 : ∀ t < R + R, 0 ≤ (if t < R then a t else b (t - R)) ∧ (if t < R then a t else b (t - R)) < 2 ^ F := fun t ht => by
    by_cases h' : t < R
    · rw [if_pos h']
      exact ha t h'
    · rw [if_neg h']
      exact hb _ (by omega)
  constructor
  · exact (h.take (fun t ht => (h2 t ht).1) (fun t ht => (h2 t ht).2) (Nat.le_add_left R R)).congr fun t ht => if_pos ht
  · have k := h.drop (fun t ht => (h2 t ht).1) (fun t ht => (h2 t ht).2) R
    rw [Nat.add_sub_cancel] at k
    refine k.congr fun t _ => ?_
    rw [if_neg (by omega), Nat.add_sub_cancel_left]

end XGr

open XGr

/-- **The integer cosines and sines of the positions.** -/
theorem csStmt : CsStmt := by
  intro tt H hH h2 hN ht
  obtain ⟨M, rfl⟩ := h2
  have hM : 0 < M := by omega
  have h0 : 0 < 2 * (2 * M) := by omega
  have z0 : csL tt (2 * (2 * M)) 0 = (SI.mk false tt, SI.mk false 0) := by
    have e : csU (0 % (2 * (2 * M) / 4) * (12582912 / (2 * (2 * M)))) = ⟨2 ^ 160, 0⟩ := by
      rw [Nat.zero_mod, Nat.zero_mul]
      exact csGo_zero _
    rw [Num.csL_qd, e]
    show Num.qd (rdT tt (2 ^ 160)) (rdT tt 0) (0 / (2 * (2 * M) / 4)) = _
    rw [Nat.zero_div, rdT_one, rdT_zero]
    rfl
  have tr : TrigN tt (2 * (2 * M)) (ctN tt (2 * (2 * M))) (snN tt (2 * (2 * M))) (3 / 4) := by
    refine trigN_half ⟨M, by ring⟩ hN h0 ?_
    have h1 : (tt : ℝ) ≤ 2 ^ 140 := by exact_mod_cast ht
    have h3 : (tt : ℝ) * 512 / 2 ^ 160 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      calc (tt : ℝ) * 512 ≤ 2 ^ 140 * 512 := mul_le_mul_of_nonneg_right h1 (by norm_num)
        _ ≤ 1 / 4 * 2 ^ 160 := by norm_num
    linarith only [h3]
  refine ⟨?_, ?_, fun k => ?_, fun k => ?_⟩
  · show (csL tt (2 * (2 * M)) (0 % (2 * (2 * M)))).1.z = _
    rw [Nat.zero_mod, z0]
    rfl
  · show (csL tt (2 * (2 * M)) (0 % (2 * (2 * M)))).2.z = _
    rw [Nat.zero_mod, z0]
    rfl
  · obtain ⟨b1, b2⟩ := trigN_le tr (by norm_num) k
    obtain ⟨s1, s2⟩ := cs_shift tt hM k
    exact ⟨b1, b2, s1, s2⟩
  · have hk : k % (2 * (2 * M)) < 2 * (2 * M) := Nat.mod_lt _ h0
    have key : ∀ f : ℕ → SI, nthL (SI.mk false 0) (mapL f (iota 0 (2 * (2 * M)))) (k % (2 * (2 * M))) = f (k % (2 * (2 * M))) := fun f => by
      rw [nthL_eq, mapL_eq, iota_eq, ← List.range_eq_range']
      exact PackW.getD_range_map f _ _ _ hk
    exact ⟨congrArg SI.z (key fun k : ℕ => (csL tt (2 * (2 * M)) k).1), congrArg SI.z (key fun k : ℕ => (csL tt (2 * (2 * M)) k).2)⟩

/-- **The rows of one group at all positions.** -/
theorem groupStmt (hC : CsStmt) : GroupStmt := by
  intro P groups l Z ext z hP hg hT ht he hZ p hp
  have hs : ∀ k : ℕ, ctN l.tt (2 * l.H) (k + l.H) = -ctN l.tt (2 * l.H) k ∧ snN l.tt (2 * l.H) (k + l.H) = -snN l.tt (2 * l.H) k := fun k =>
    ((hC l.tt l.H hT.H_pos hT.H_even hT.H_dvd ht).2.2.1 k).2.2
  have hn := hP.n_pos
  obtain ⟨t1, r1, r2⟩ := room_z hT
  have hBT : (0 : ℤ) < 2 ^ l.bw * l.tt := by positivity
  have hk := kY_cast l
  have bd := fun (od im : Bool) (y j : ℕ) (hj : j < P.n) => abs_le.1 (Sg_bd hC hg hT ht hZ hp od im y hj)
  have xb : ∀ (im : Bool) (y j : ℕ), j < P.n → |part im (Yz l groups z p y j) + bY l groups p y| ≤ 2 * kY l := fun im y j hj => by
    rw [← X_eq hg.len hp im y j]
    obtain ⟨a1, a2⟩ := bd false im y j hj
    obtain ⟨b1, b2⟩ := bd true im y j hj
    exact abs_le.2 ⟨by linarith only [a1, b1], by linarith only [a2, b2]⟩
  -- the digits of the rows
  have db : ∀ (im : Bool) (y t : ℕ), 0 ≤ part im (Yz l groups z p y (t % P.n)) + bY l groups p y + 2 * kY l ∧
      part im (Yz l groups z p y (t % P.n)) + bY l groups p y + 2 * kY l < 2 ^ P.F := fun im y t => by
    obtain ⟨a1, a2⟩ := abs_le.1 (xb im y (t % P.n) (Nat.mod_lt t hn))
    exact ⟨by linarith only [a1], by linarith only [a2, hk, r1, hBT]⟩
  have hy2 : IsPack P.F ((P.n + ext) + (P.n + ext)) (cT P l (kwOf groups) ext).y2 (fun _ => 2 * (kY l : ℤ)) := by
    have e : (cT P l (kwOf groups) ext).y2 = 2 * kY l * rep P.F ((P.n + ext) + (P.n + ext)) := by
      rw [← two_mul]
      exact congrArg (fun z : ℕ => 2 * kY l * z) (repS_eq P.F (2 * (P.n + ext)))
    rw [e]
    exact (const_pack hP.F_pos _ _).congr fun _ _ => by push_cast; ring
  have w0 : ∀ y : ℕ, IsPack P.F ((P.n + ext) + (P.n + ext)) (VV P l groups Z ext p false y + VV P l groups Z ext p true y)
      (fun t => if t < P.n + ext then part false (Yz l groups z p y (t % P.n)) + bY l groups p y + 2 * kY l
        else part true (Yz l groups z p y ((t - (P.n + ext)) % P.n)) + bY l groups p y + 2 * kY l) := fun y => by
    refine ((V_pack hC hP hg hT ht he hZ hp false y).add (V_pack hC hP hg hT ht he hZ hp true y)).congr fun t _ => ?_
    by_cases h : t < P.n + ext
    · simp only [if_pos h]
      rw [← X_eq hg.len hp]
      ring
    · simp only [if_neg h]
      rw [← X_eq hg.len hp]
      ring
  have w1 : ∀ y : ℕ, IsPack P.F ((P.n + ext) + (P.n + ext)) (VV P l groups Z ext p false y + (cT P l (kwOf groups) ext).y2 - VV P l groups Z ext p true y)
      (fun t => if t < P.n + ext then part false (Yz l groups z p (y + l.H) (t % P.n)) + bY l groups p (y + l.H) + 2 * kY l
        else part true (Yz l groups z p (y + l.H) ((t - (P.n + ext)) % P.n)) + bY l groups p (y + l.H) + 2 * kY l) := fun y => by
    refine (((V_pack hC hP hg hT ht he hZ hp false y).add hy2).sub (V_pack hC hP hg hT ht he hZ hp true y) fun t _ => ?_).congr fun t _ => ?_
    · by_cases h : t < P.n + ext
      · simp only [if_pos h]
        linarith only [(bd false false y (t % P.n) (Nat.mod_lt t hn)).1, (bd true false y (t % P.n) (Nat.mod_lt t hn)).2]
      · simp only [if_neg h]
        linarith only [(bd false true y ((t - (P.n + ext)) % P.n) (Nat.mod_lt _ hn)).1, (bd true true y ((t - (P.n + ext)) % P.n) (Nat.mod_lt _ hn)).2]
    · by_cases h : t < P.n + ext
      · simp only [if_pos h]
        rw [← X_eq hg.len hp, Sg_even hs, Sg_odd hs]
        ring
      · simp only [if_neg h]
        rw [← X_eq hg.len hp, Sg_even hs, Sg_odd hs]
        ring
  have h0 := fun y : ℕ => halves (w0 y) (fun t _ => db false y t) (fun t _ => db true y t)
  have h1 := fun y : ℕ => halves (w1 y) (fun t _ => db false (y + l.H) t) (fun t _ => db true (y + l.H) t)
  have hl : (cT P l (kwOf groups) ext).lowR = 2 ^ (P.F * (P.n + ext)) - 1 := congrArg (fun z : ℕ => z - 1) (one_shl (P.F * (P.n + ext)))
  have ere : (groupZ (cT P l (kwOf groups) ext) Z (gdP P l groups p)).re = catP l.ld (P.F * (P.n + ext))
      ((List.range l.H).map (fun y => (VV P l groups Z ext p false y + VV P l groups Z ext p true y) &&& (2 ^ (P.F * (P.n + ext)) - 1)) ++
        (List.range l.H).map fun y => (VV P l groups Z ext p false y + (cT P l (kwOf groups) ext).y2 - VV P l groups Z ext p true y) &&& (2 ^ (P.F * (P.n + ext)) - 1)) := by
    rw [← hl]
    exact congrArg (catP l.ld (P.F * (P.n + ext))) (list_form
      (fun v : ℕ × ℕ => Nat.land (Nat.add v.1 v.2) (cT P l (kwOf groups) ext).lowR)
      (fun v : ℕ × ℕ => Nat.land (Nat.sub (Nat.add v.1 (cT P l (kwOf groups) ext).y2) v.2) (cT P l (kwOf groups) ext).lowR)
      (fun s : List SP × List SP => Prod.mk
        (dotS (mapL (rowsZ (cT P l (kwOf groups) ext) Z) (gdP P l groups p).ev) s.1 (cT P l (kwOf groups) ext).y1)
        (dotS (mapL (rowsZ (cT P l (kwOf groups) ext) Z) (gdP P l groups p).od) s.2 (cT P l (kwOf groups) ext).y1))
      (fun y : ℕ => Prod.mk
        (scY (cosL l.tt (Nat.mul 2 l.H)) (sinL l.tt (Nat.mul 2 l.H)) (Nat.mul 2 l.H) y (splitQ false (groups.getD p []) (slot0 groups p)))
        (scY (cosL l.tt (Nat.mul 2 l.H)) (sinL l.tt (Nat.mul 2 l.H)) (Nat.mul 2 l.H) y (splitQ true (groups.getD p []) (slot0 groups p)))) l.H)
  have eim : (groupZ (cT P l (kwOf groups) ext) Z (gdP P l groups p)).im = catP l.ld (P.F * (P.n + ext))
      ((List.range l.H).map (fun y => (VV P l groups Z ext p false y + VV P l groups Z ext p true y) >>> (P.F * (P.n + ext))) ++
        (List.range l.H).map fun y => (VV P l groups Z ext p false y + (cT P l (kwOf groups) ext).y2 - VV P l groups Z ext p true y) >>> (P.F * (P.n + ext))) :=
    congrArg (catP l.ld (P.F * (P.n + ext))) (list_form
      (fun v : ℕ × ℕ => Nat.shiftRight (Nat.add v.1 v.2) (cT P l (kwOf groups) ext).fR)
      (fun v : ℕ × ℕ => Nat.shiftRight (Nat.sub (Nat.add v.1 (cT P l (kwOf groups) ext).y2) v.2) (cT P l (kwOf groups) ext).fR)
      (fun s : List SP × List SP => Prod.mk
        (dotS (mapL (rowsZ (cT P l (kwOf groups) ext) Z) (gdP P l groups p).ev) s.1 (cT P l (kwOf groups) ext).y1)
        (dotS (mapL (rowsZ (cT P l (kwOf groups) ext) Z) (gdP P l groups p).od) s.2 (cT P l (kwOf groups) ext).y1))
      (fun y : ℕ => Prod.mk
        (scY (cosL l.tt (Nat.mul 2 l.H)) (sinL l.tt (Nat.mul 2 l.H)) (Nat.mul 2 l.H) y (splitQ false (groups.getD p []) (slot0 groups p)))
        (scY (cosL l.tt (Nat.mul 2 l.H)) (sinL l.tt (Nat.mul 2 l.H)) (Nat.mul 2 l.H) y (splitQ true (groups.getD p []) (slot0 groups p)))) l.H)
  refine ⟨?_, ?_, fun y _ j hj => ⟨xb false y j hj, xb true y j hj⟩⟩
  · rw [ere]
    exact cat_two hT.ld _ _ (fun y t => (Yz l groups z p y (t % P.n)).1 + bY l groups p y + 2 * kY l) (fun y _ => (h0 y).1) (fun y _ => (h1 y).1)
  · rw [eim]
    exact cat_two hT.ld _ _ (fun y t => (Yz l groups z p y (t % P.n)).2 + bY l groups p y + 2 * kY l) (fun y _ => (h0 y).2) (fun y _ => (h1 y).2)

end

end E99Hoop.Slim.S18
