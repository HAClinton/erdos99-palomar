module

public import E99Hoop.Slim.S02.LevS
public import E99Hoop.Slim.S03.PackW

@[expose] public section

/-!
# The kernel function for a level: the table of a recipe

`tabStmt : XStmt → TabStmt`. The digit of a lane is `2^(F-1) + w`, `w = V + tt·a + K`; the test of a block says `0 ≤ w < 2^(m2 + h - 3)`, `h = F/2` (`top_hi`); the cut
gives `w / 2^m2` (`cut`); the blocks joined by halves are the blocks joined (`catP_eq`).
-/

set_option autoImplicit false

namespace E99Hoop.Slim.S02.Lev

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03
open E99Hoop.Slim.S03.PackW (divmod_unique)

namespace LTab

theorem and_iff {a b : Bool} : andB a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [andB]

/- ### Joined by halves -/

/-- `pairsL` with its state. -/
def go (w : ℕ) (l : List ℕ) : Bool → ℕ → List ℕ :=
  @List.rec Nat (fun _ => Bool → Nat → List Nat) (fun b a => @Bool.rec (fun _ => List Nat) List.nil [a] b)
    (fun x _ ih b a => @Bool.rec (fun _ => List Nat) (ih true x) (List.cons (Nat.add a (Nat.shiftLeft x w)) (ih false 0)) b) l

theorem go_eq (w : ℕ) (l : List ℕ) :
    (catL (2 * w) (go w l false 0) = catL w l ∧ (go w l false 0).length = (l.length + 1) / 2) ∧
      ∀ a : ℕ, catL (2 * w) (go w l true a) = a + catL w l * 2 ^ w ∧ (go w l true a).length = l.length / 2 + 1 := by
  induction l with
  | nil =>
    refine ⟨⟨rfl, rfl⟩, fun a => ⟨?_, rfl⟩⟩
    show catL (2 * w) [a] = _
    rw [catL_cons, catL_nil, catL_nil, zero_mul, zero_mul]
  | cons x l ih =>
    obtain ⟨⟨h1, h2⟩, h3⟩ := ih
    refine ⟨⟨?_, ?_⟩, fun a => ⟨?_, ?_⟩⟩
    · show catL (2 * w) (go w l true x) = _
      rw [(h3 x).1, catL_cons]
    · show (go w l true x).length = _
      rw [(h3 x).2, List.length_cons]
      omega
    · show catL (2 * w) ((a + x <<< w) :: go w l false 0) = _
      rw [catL_cons, h1, catL_cons, Nat.shiftLeft_eq, two_mul, pow_add]
      ring
    · show ((a + x <<< w) :: go w l false 0).length = _
      rw [List.length_cons, h2, List.length_cons]

theorem catP_eq (k : ℕ) : ∀ (w : ℕ) (l : List ℕ), l.length ≤ 2 ^ k → catP k w l = catL w l := by
  induction k with
  | zero =>
    intro w l hl
    match l, hl with
    | [], _ => rfl
    | [a], _ =>
      show a = _
      rw [catL_cons, catL_nil, zero_mul, add_zero]
    | _ :: _ :: _, hl => simp at hl
  | succ k ih =>
    intro w l hl
    have h := (go_eq w l).1
    show catP k (2 * w) (go w l false 0) = _
    rw [ih _ _ (by rw [h.2]; rw [pow_succ] at hl; omega), h.1]

/- ### Masks -/

variable {F N x : ℕ} {f : ℕ → ℤ}

/-- Bits `s … s + m - 1` of every digit; nothing is asked of the bits above. -/
theorem cut {s m : ℕ} (hF : 0 < F) (h : IsPack F N x f) (h0 : ∀ i < N, 0 ≤ f i) (h1 : ∀ i < N, f i < 2 ^ F) (hs : s + m ≤ F) :
    IsPack F N ((x >>> s) &&& ((2 ^ m - 1) * rep F N)) (fun i => f i / 2 ^ s % 2 ^ m) := by
  have hmF : 2 ^ m ≤ 2 ^ F := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp : 0 < 2 ^ m := Nat.two_pow_pos m
  have hc : (((2 ^ m - 1 : ℕ) : ℤ)) < 2 ^ F := by
    have : 2 ^ m - 1 < 2 ^ F := by omega
    exact_mod_cast this
  have e : (x >>> s) &&& ((2 ^ m - 1) * rep F N) = ∑ i ∈ Finset.range N, ((f i).toNat / 2 ^ s % 2 ^ m) * 2 ^ (F * i) := by
    refine Nat.eq_of_testBit_eq fun b => ?_
    rw [Nat.testBit_and, Nat.testBit_shiftRight, h.testBit hF h0 h1, (const_pack hF N (2 ^ m - 1)).testBit hF (fun _ _ => Int.natCast_nonneg _) (fun _ _ => hc),
      natsum_bit hF (fun i => (f i).toNat / 2 ^ s % 2 ^ m) N (fun i _ => (Nat.mod_lt _ hp).trans_le hmF) b, Int.toNat_natCast, Nat.testBit_two_pow_sub_one,
      Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hb : b % F < m
    · obtain ⟨e1, e2⟩ := divmod_unique (n := F) (D := s + b) (q := b / F) (j := s + b % F) (by omega) (by have := Nat.div_add_mod b F; omega)
      rw [e1, e2, add_comm s (b % F)]
      by_cases hN : b / F < N <;> simp [hb, hN]
    · simp [hb]
  rw [e]
  refine (natsum_pack F N _).congr fun i hi => ?_
  push_cast
  rw [Int.toNat_of_nonneg (h0 i hi)]

theorem and_shift (x s M : ℕ) : ((x >>> s) &&& M) <<< s = x &&& (M <<< s) := by
  refine Nat.eq_of_testBit_eq fun b => ?_
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hb : s ≤ b
  · simp [hb, Nat.add_sub_cancel' hb]
  · simp [hb]

/-- **The test of a block:** the bits from `s` on of every digit are the top bit alone. -/
theorem top_hi {s : ℕ} (hs : s < F) (h : IsPack F N x f) (h0 : ∀ i < N, 0 ≤ f i) (h1 : ∀ i < N, f i < 2 ^ F)
    (ht : x &&& ((2 ^ F - 2 ^ s) * rep F N) = 2 ^ (F - 1) * rep F N) : ∀ i < N, 2 ^ (F - 1) ≤ f i ∧ f i < 2 ^ (F - 1) + 2 ^ s := by
  have hF : 0 < F := by omega
  have hy := h.mask hF h0 h1 (s := s) (m := F - s) (by omega) fun i hi => by rw [Nat.add_sub_cancel' hs.le]; exact h1 i hi
  have q1 : 2 ^ (F - s) * 2 ^ s = 2 ^ F := by rw [← pow_add, Nat.sub_add_cancel hs.le]
  have q2 : 2 ^ (F - 1 - s) * 2 ^ s = 2 ^ (F - 1) := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have e : (x >>> s) &&& ((2 ^ (F - s) - 1) * rep F N) = 2 ^ (F - 1 - s) * rep F N := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos s) ?_
    rw [← Nat.shiftLeft_eq, and_shift, Nat.shiftLeft_eq, mul_right_comm, Nat.sub_mul, q1, one_mul, ht, mul_right_comm, q2]
  rw [e] at hy
  have hp : (0 : ℤ) < 2 ^ s := by positivity
  have hc : (((2 ^ (F - 1 - s) : ℕ) : ℤ)) < 2 ^ F := by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (by omega)
  intro i hi
  have h2 := (hy.digit (fun i hi => Int.ediv_nonneg (h0 i hi) hp.le) (fun i hi => (Int.ediv_le_self _ (h0 i hi)).trans_lt (h1 i hi)) hi).symm.trans
    ((const_pack hF N (2 ^ (F - 1 - s))).digit (fun _ _ => Int.natCast_nonneg _) (fun _ _ => hc) hi)
  have h3 := Int.emod_add_mul_ediv (f i) (2 ^ s)
  have h4 := Int.emod_nonneg (f i) hp.ne'
  have h5 := Int.emod_lt_of_pos (f i) hp
  have q3 : (2 : ℤ) ^ s * ((2 ^ (F - 1 - s) : ℕ) : ℤ) = 2 ^ (F - 1) := by
    rw [mul_comm]
    exact_mod_cast q2
  rw [h2, q3] at h3
  constructor <;> linarith

/-- **A block:** the digits are `2^(F-1) + w`; the test bounds `w`, and the cut gives `w / 2^m2`. -/
theorem half {h m2 : ℕ} {w : ℕ → ℤ} (hh : 8 ≤ h) (hF : F = 2 * h) (hm : m2 ≤ h + 2) (hx : IsPack F N x fun D => w D + 2 ^ (F - 1))
    (hw : ∀ D < N, -2 ^ (F - 1) ≤ w D ∧ w D < 2 ^ (F - 1)) (ht : x &&& ((2 ^ F - 2 ^ (m2 + h - 3)) * rep F N) = 2 ^ (F - 1) * rep F N) :
    (∀ D < N, 0 ≤ w D ∧ w D / 2 ^ m2 < 2 ^ (h - 3)) ∧ IsPack F N ((x >>> m2) &&& ((2 ^ (h - 3) - 1) * rep F N)) (fun D => w D / 2 ^ m2) := by
  have q : (2 : ℤ) ^ F = 2 ^ (F - 1) + 2 ^ (F - 1) := by
    rw [← two_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]
  have h0 : ∀ D < N, 0 ≤ w D + 2 ^ (F - 1) := fun D hD => by linarith [(hw D hD).1]
  have h1 : ∀ D < N, w D + 2 ^ (F - 1) < 2 ^ F := fun D hD => by linarith [(hw D hD).2]
  have hp : (0 : ℤ) < 2 ^ m2 := by positivity
  have h2 : ∀ D < N, 0 ≤ w D ∧ w D / 2 ^ m2 < 2 ^ (h - 3) := fun D hD => by
    obtain ⟨a, b⟩ := top_hi (by omega) hx h0 h1 ht D hD
    refine ⟨by linarith, Int.ediv_lt_of_lt_mul hp ?_⟩
    rw [← pow_add, show h - 3 + m2 = m2 + h - 3 by omega]
    linarith
  refine ⟨h2, (cut (by omega) hx h0 h1 (by omega)).congr fun D hD => ?_⟩
  have e : (2 : ℤ) ^ (F - 1) = 2 ^ m2 * (2 ^ (h - 3) * 2 ^ (F - 1 - m2 - (h - 3))) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [e, Int.add_mul_ediv_left _ _ hp.ne', Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (Int.ediv_nonneg (h2 D hD).1 hp.le) (h2 D hD).2

end LTab

open LTab

theorem tabStmt (hX : XStmt) : TabStmt := by
  intro P groups l Z a θ ac z hP hG hT hB hZ ha
  obtain ⟨h, hh⟩ := hB.F_even
  have hF16 := hB.F_lo
  have hh2 : P.F / 2 = h := by omega
  have hm2 : l.m2 ≤ h + 2 := by have := hB.m2; omega
  have hR : 0 < P.n + l.ext := Nat.add_pos_left hP.n_pos _
  -- sizes
  have hta : l.tt * a ≤ 2 ^ (P.F - 3) := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hT.tt_pos).1 ha
  have hK : 2 ^ (l.m2 + h - 5) ≤ 2 ^ (P.F - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨e0, he0⟩ : ∃ e0, e0 = 5 * 2 ^ (P.F - 3) + 2 ^ (l.m2 + h - 5) := ⟨_, rfl⟩
  have he : Nat.add (Nat.mul 5 (Nat.pow 2 (Nat.sub P.F 3))) (Nat.pow 2 (Nat.sub (Nat.add l.m2 (cB P l θ ac).h) 5)) = e0 := by
    rw [he0, ← hh2]
    rfl
  rw [he]
  show allL _ _ = true → _
  have z1 := Nat.zero_le (2 ^ (l.m2 + h - 5))
  have z2 := Nat.zero_le (2 ^ (P.F - 3))
  obtain ⟨hV, hlen, hp⟩ := hX P groups l Z a l.ext e0 z hP hG hT hT.ext (by rw [he0]; linarith) (by rw [he0]; linarith) hta hZ
  generalize posL (cT P l (kwOf groups) l.ext) (dT P l groups l.ext e0) Z a = ts at hlen hp
  intro hall
  rw [allL_eq, List.all_eq_true] at hall
  -- the numbers of the blocks
  obtain ⟨n2, hn2⟩ : ∃ n2, n2 = 2 * l.H * (P.n + l.ext) := ⟨_, rfl⟩
  have c1 : (cB P l θ ac).hi = (2 ^ P.F - 2 ^ (l.m2 + h - 3)) * rep P.F n2 := by
    rw [hn2, ← hh2, ← repS_eq]
    rfl
  have c2 : (cB P l θ ac).lo = (2 ^ (h - 3) - 1) * rep P.F n2 := by
    rw [hn2, ← hh2, ← repS_eq]
    rfl
  have c3 : (cT P l (kwOf groups) l.ext).top = 2 ^ (P.F - 1) * rep P.F n2 := by
    rw [hn2, ← repS_eq]
    rfl
  have c4 : (cB P l θ ac).h = h := hh2
  have c5 : (cB P l θ ac).bl = P.F * n2 := by
    rw [hn2, mul_comm (2 * l.H), ← mul_assoc]
    rfl
  have c6 : (cB P l θ ac).m2 = l.m2 := rfl
  let w (x D : ℕ) : ℤ := Vz l groups z x (D / (P.n + l.ext)) (D % (P.n + l.ext) % P.n) + l.tt * a + 2 ^ (l.m2 + h - 5)
  have q8 : (2 : ℤ) ^ (P.F - 1) = 8 * 2 ^ (P.F - 4) := by
    rw [show P.F - 1 = 3 + (P.F - 4) by omega, pow_add]
    norm_num
  have q4 : (2 : ℤ) ^ (P.F - 3) = 2 * 2 ^ (P.F - 4) := by
    rw [show P.F - 3 = 1 + (P.F - 4) by omega, pow_add]
    norm_num
  have hta' : (l.tt : ℤ) * a ≤ 2 ^ (P.F - 3) := by exact_mod_cast hta
  have hta0 : (0 : ℤ) ≤ (l.tt : ℤ) * a := by positivity
  have hK' : (2 : ℤ) ^ (l.m2 + h - 5) ≤ 2 ^ (P.F - 3) := by exact_mod_cast hK
  have hK0 : (0 : ℤ) < 2 ^ (l.m2 + h - 5) := by positivity
  have hq : (0 : ℤ) < 2 ^ (P.F - 4) := by positivity
  have hw : ∀ x < 2 * l.H, ∀ D < n2, -2 ^ (P.F - 1) ≤ w x D ∧ w x D < 2 ^ (P.F - 1) := fun x hx D hD => by
    have hy : D / (P.n + l.ext) < 2 * l.H := (Nat.div_lt_iff_lt_mul hR).2 (hn2 ▸ hD)
    have h1 := abs_le.1 (hV x hx _ hy (D % (P.n + l.ext) % P.n) (Nat.mod_lt _ hP.n_pos))
    simp only [w]
    constructor <;> linarith [h1.1, h1.2]
  have he0' : ∀ v : ℤ, v + l.tt * a + e0 - 2 ^ (P.F - 3) = v + l.tt * a + 2 ^ (l.m2 + h - 5) + 2 ^ (P.F - 1) := fun v => by
    rw [he0]
    push_cast
    linarith
  -- a block
  have hb : ∀ x < l.H, ((∀ D < n2, 0 ≤ w x D ∧ w x D / 2 ^ l.m2 < 2 ^ (h - 3)) ∧ ∀ D < n2, 0 ≤ w (x + l.H) D ∧ w (x + l.H) D / 2 ^ l.m2 < 2 ^ (h - 3)) ∧
      IsPack P.F n2 (blkN (cB P l θ ac) (ts.getD x (0, 0))) (fun D => w x D / 2 ^ l.m2 + 2 ^ h * (w (x + l.H) D / 2 ^ l.m2)) := by
    intro x hx
    have hxl : x < ts.length := hlen ▸ hx
    have hm : ts.getD x (0, 0) ∈ ts := by
      rw [List.getD_eq_getElem _ _ hxl]
      exact List.getElem_mem hxl
    obtain ⟨t1, t2⟩ := and_iff.1 (hall _ hm)
    have t1 := Nat.eq_of_beq_eq_true t1
    have t2 := Nat.eq_of_beq_eq_true t2
    rw [c1, c3] at t1 t2
    obtain ⟨p1, p2⟩ := hp x hx
    rw [← hn2] at p1 p2
    obtain ⟨a1, a2⟩ := half (by omega) hh hm2 (p1.congr fun D _ => he0' _) (hw x (by omega)) t1
    obtain ⟨b1, b2⟩ := half (by omega) hh hm2 (p2.congr fun D _ => he0' _) (hw (x + l.H) (by omega)) t2
    refine ⟨⟨a1, b1⟩, ?_⟩
    have e : blkN (cB P l θ ac) (ts.getD x (0, 0)) = (((ts.getD x (0, 0)).1 >>> l.m2) &&& ((2 ^ (h - 3) - 1) * rep P.F n2)) +
        2 ^ h * (((ts.getD x (0, 0)).2 >>> l.m2) &&& ((2 ^ (h - 3) - 1) * rep P.F n2)) := by
      rw [mul_comm (2 ^ h), ← Nat.shiftLeft_eq, ← c2, ← c4, ← c6]
      rfl
    rw [e]
    exact (a2.add (b2.smul (2 ^ h))).congr fun D _ => by push_cast; rfl
  -- all blocks
  let f (x y r : ℕ) : ℤ := (Vz l groups z x y (r % P.n) + l.tt * a + 2 ^ (l.m2 + h - 5)) / 2 ^ l.m2
  have hcat : catP (cT P l (kwOf groups) l.ext).ld (cB P l θ ac).bl (mapL (blkN (cB P l θ ac)) ts) = catL (P.F * n2) (ts.map (blkN (cB P l θ ac))) := by
    rw [mapL_eq, c5]
    refine catP_eq _ _ _ ?_
    rw [List.length_map, hlen]
    exact le_trans (by omega) hT.ld
  have hn0 : 0 < n2 := by
    rw [hn2]
    exact Nat.mul_pos (Nat.mul_pos two_pos hT.H_pos) hR
  have hall' : IsPack P.F (n2 * (ts.map (blkN (cB P l θ ac))).length) (catL (P.F * n2) (ts.map (blkN (cB P l θ ac))))
      (fun D => f (D / n2) (D / (P.n + l.ext) % (2 * l.H)) (D % (P.n + l.ext)) + 2 ^ h * f (D / n2 + l.H) (D / (P.n + l.ext) % (2 * l.H)) (D % (P.n + l.ext))) := by
    refine catL_pack _ fun x hx => ?_
    rw [List.length_map] at hx
    have e : (ts.map (blkN (cB P l θ ac))).getD x 0 = blkN (cB P l θ ac) (ts.getD x (0, 0)) := by
      rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map, List.getD_eq_getElem _ _ hx]
    rw [e]
    refine (hb x (hlen ▸ hx)).2.congr fun t ht => ?_
    obtain ⟨d1, -⟩ := divmod_unique ht (rfl : n2 * x + t = n2 * x + t)
    have hy : t / (P.n + l.ext) < 2 * l.H := (Nat.div_lt_iff_lt_mul hR).2 (hn2 ▸ ht)
    obtain ⟨d2, d3⟩ := divmod_unique (n := P.n + l.ext) (D := n2 * x + t) (q := 2 * l.H * x + t / (P.n + l.ext)) (j := t % (P.n + l.ext)) (Nat.mod_lt _ hR) (by
      have := Nat.div_add_mod t (P.n + l.ext)
      calc n2 * x + t = n2 * x + ((P.n + l.ext) * (t / (P.n + l.ext)) + t % (P.n + l.ext)) := by rw [this]
        _ = _ := by rw [hn2]; ring)
    have d4 : (2 * l.H * x + t / (P.n + l.ext)) % (2 * l.H) = t / (P.n + l.ext) := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
    simp only [d1, d2, d3, d4]
    rfl
  rw [hcat]
  rw [List.length_map, hlen, mul_comm n2] at hall'
  refine ⟨f, fun x y r => f (x + l.H) y r, ?_, ?_⟩
  · rw [hh2, ← hn2]
    exact hall'
  · intro x hx y hy r hr
    rw [hh2]
    have hD : (P.n + l.ext) * y + r < n2 := by
      rw [hn2]
      calc (P.n + l.ext) * y + r < (P.n + l.ext) * (y + 1) := by rw [mul_add, mul_one]; omega
        _ ≤ (P.n + l.ext) * (2 * l.H) := Nat.mul_le_mul_left _ hy
        _ = _ := mul_comm _ _
    obtain ⟨d1, d2⟩ := divmod_unique hr (rfl : (P.n + l.ext) * y + r = (P.n + l.ext) * y + r)
    obtain ⟨⟨a1, a2⟩, -⟩ := hb x hx
    have a1 := a1 _ hD
    have a2 := a2 _ hD
    simp only [w, d1, d2] at a1 a2
    have hp2 : (0 : ℤ) < 2 ^ l.m2 := by positivity
    have fl (v : ℤ) : v < 2 ^ l.m2 * (v / 2 ^ l.m2 + 1) := by
      have h1 := Int.emod_add_mul_ediv v (2 ^ l.m2)
      have h2 := Int.emod_lt_of_pos v hp2
      linarith
    exact ⟨⟨Int.ediv_nonneg a1.1 hp2.le, a1.2, Int.ediv_nonneg a2.1 hp2.le, a2.2⟩, fl _, fl _⟩

end E99Hoop.Slim.S02.Lev
