module

public import E99Hoop.Slim.S18.XCut
public import E99Hoop.Slim.S03.PackW

@[expose] public section

/-!
# The transform over the positions, second half (for S02's `XStmt`)

`xStmt (hC : CsStmt) (hG : GroupStmt) : XStmt`: from the rows of each group (`GroupStmt`) to the two numbers of every `x < H`.

* `spG_*`, `splitP_*`: the groups with even and with odd `p`: every entry is `(p, slot0 p, the group p)`; sums over them;
* `sadd_pack`, `dotS_pack`: a sum of products of rows and signed scalars, no subtraction cut off;
* `half`: the same sum for the digits `z` and for the bias alone, the second one taken off in the start constant;
* `yz_le`, `bY_le`: `|Y_p| ≤ kY`, `|bY| ≤ kY`, so the room `2^(bw+12) tt² ≤ 2^F` is enough.
-/

set_option autoImplicit false

namespace E99Hoop.Slim.S18

open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 E99Hoop.Slim.S02.Lev

noncomputable section

namespace XPo

/- ### The groups with even and with odd `p` -/

/-- An entry of `splitP`: `p`, the first slot, the waves. -/
abbrev En : Type := ℕ × ℕ × List PairCert.Wave

/-- `splitP` from the group number `p` and the slot `st` on. -/
def spG (od : Bool) (gs : List (List PairCert.Wave)) (p st : ℕ) : List En :=
  @List.rec (List PairCert.Wave) (fun _ => Nat → Nat → List (Prod Nat (Prod Nat (List PairCert.Wave)))) (fun _ _ => List.nil)
    (fun g _ ih p st => @Bool.rec (fun _ => List (Prod Nat (Prod Nat (List PairCert.Wave)))) (ih (Nat.succ p) (Nat.add st (lenL g)))
      (List.cons (Prod.mk p (Prod.mk st g)) (ih (Nat.succ p) (Nat.add st (lenL g))))
      (andB (@Bool.rec (fun _ => Bool) (Nat.beq (Nat.mod p 2) 0) (Nat.beq (Nat.mod p 2) 1) od) (Nat.ble 1 (lenL g)))) gs p st

theorem splitP_eq (od : Bool) (gs : List (List PairCert.Wave)) : splitP od gs = spG od gs 0 0 := rfl

theorem andB_iff' {a b : Bool} : andB a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> decide

theorem par_iff (od : Bool) (k : ℕ) : (@Bool.rec (fun _ => Bool) (Nat.beq k 0) (Nat.beq k 1) od) = true ↔ k = od.toNat := by
  cases od
  · exact ⟨fun h => Nat.eq_of_beq_eq_true h, fun h => by rw [h]; rfl⟩
  · exact ⟨fun h => Nat.eq_of_beq_eq_true h, fun h => by rw [h]; rfl⟩

theorem spG_cons (od : Bool) (g : List PairCert.Wave) (gs : List (List PairCert.Wave)) (p st : ℕ) : spG od (g :: gs) p st =
    if p % 2 = od.toNat ∧ 1 ≤ g.length then (p, st, g) :: spG od gs (p + 1) (st + g.length) else spG od gs (p + 1) (st + g.length) := by
  have h0 : spG od (g :: gs) p st = @Bool.rec (fun _ => List En) (spG od gs (p + 1) (st + lenL g)) ((p, st, g) :: spG od gs (p + 1) (st + lenL g))
      (andB (@Bool.rec (fun _ => Bool) (Nat.beq (Nat.mod p 2) 0) (Nat.beq (Nat.mod p 2) 1) od) (Nat.ble 1 (lenL g))) := rfl
  rw [h0, PackW.lenL_eq]
  by_cases h : p % 2 = od.toNat ∧ 1 ≤ g.length
  · have e : andB (@Bool.rec (fun _ => Bool) (Nat.beq (Nat.mod p 2) 0) (Nat.beq (Nat.mod p 2) 1) od) (Nat.ble 1 g.length) = true :=
      andB_iff'.2 ⟨(par_iff od _).2 h.1, Nat.ble_eq_true_of_le h.2⟩
    rw [if_pos h]
    exact congrArg (fun b : Bool => @Bool.rec (fun _ => List En) (spG od gs (p + 1) (st + g.length)) ((p, st, g) :: spG od gs (p + 1) (st + g.length)) b) e
  · have e : andB (@Bool.rec (fun _ => Bool) (Nat.beq (Nat.mod p 2) 0) (Nat.beq (Nat.mod p 2) 1) od) (Nat.ble 1 g.length) = false :=
      Bool.eq_false_iff.2 fun h' => h ⟨(par_iff od _).1 (andB_iff'.1 h').1, Nat.le_of_ble_eq_true (andB_iff'.1 h').2⟩
    rw [if_neg h]
    exact congrArg (fun b : Bool => @Bool.rec (fun _ => List En) (spG od gs (p + 1) (st + g.length)) ((p, st, g) :: spG od gs (p + 1) (st + g.length)) b) e

theorem spG_mem (od : Bool) (gs : List (List PairCert.Wave)) (p st : ℕ) (e : En) (he : e ∈ spG od gs p st) :
    ∃ i < gs.length, e = (p + i, st + ((gs.take i).map List.length).sum, gs.getD i []) := by
  induction gs generalizing p st with
  | nil =>
    have h : spG od [] p st = [] := rfl
    rw [h] at he
    exact absurd he List.not_mem_nil
  | cons g gs ih =>
    have h : e = (p, st, g) ∨ e ∈ spG od gs (p + 1) (st + g.length) := by
      rw [spG_cons] at he
      split_ifs at he
      · exact List.mem_cons.1 he
      · exact Or.inr he
    rcases h with rfl | h
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨i, hi, rfl⟩ := ih _ _ h
      refine ⟨i + 1, by rw [List.length_cons]; omega, ?_⟩
      rw [List.take_succ_cons, List.map_cons, List.sum_cons, List.getD_cons_succ, ← Nat.add_assoc st, show p + 1 + i = p + (i + 1) by omega]

theorem spG_len (od : Bool) (gs : List (List PairCert.Wave)) (p st : ℕ) : (spG od gs p st).length ≤ gs.length := by
  induction gs generalizing p st with
  | nil => exact Nat.le_refl 0
  | cons g gs ih =>
    have h := ih (p + 1) (st + g.length)
    rw [spG_cons, List.length_cons]
    split_ifs
    · rw [List.length_cons]
      omega
    · omega

/-- A sum over the entries is the sum over all `p` with the parity, if empty groups bring nothing. -/
theorem spG_sum (od : Bool) (t : ℕ → ℤ) (gs : List (List PairCert.Wave)) (p st : ℕ) (ht : ∀ i < gs.length, (gs.getD i []).length = 0 → t (p + i) = 0) :
    ((spG od gs p st).map fun e : En => t e.1).sum = ∑ i ∈ Finset.range gs.length, if (p + i) % 2 = od.toNat then t (p + i) else 0 := by
  induction gs generalizing p st with
  | nil => rfl
  | cons g gs ih =>
    have ih' := ih (p + 1) (st + g.length) fun i hi h0 => by
      have h := ht (i + 1) (by rw [List.length_cons]; omega) (by rw [List.getD_cons_succ]; exact h0)
      rwa [show p + 1 + i = p + (i + 1) by omega]
    have e1 : (∑ i ∈ Finset.range gs.length, if (p + (i + 1)) % 2 = od.toNat then t (p + (i + 1)) else 0) =
        ((spG od gs (p + 1) (st + g.length)).map fun e : En => t e.1).sum := by
      rw [ih']
      exact Finset.sum_congr rfl fun i _ => by rw [show p + (i + 1) = p + 1 + i by omega]
    rw [spG_cons, List.length_cons, Finset.sum_range_succ', e1, show p + 0 = p from rfl]
    by_cases h1 : p % 2 = od.toNat
    · by_cases h2 : 1 ≤ g.length
      · rw [if_pos ⟨h1, h2⟩, if_pos h1, List.map_cons, List.sum_cons]
        exact add_comm _ _
      · have h := ht 0 (by rw [List.length_cons]; omega) (by rw [List.getD_cons_zero]; omega)
        rw [Nat.add_zero] at h
        rw [if_neg fun h' => h2 h'.2, if_pos h1, h, add_zero]
    · rw [if_neg fun h' => h1 h'.1, if_neg h1, add_zero]

theorem splitP_mem {groups : List (List PairCert.Wave)} (h5 : groups.length = 5) {od : Bool} {e : En} (he : e ∈ splitP od groups) :
    e.1 < 5 ∧ e.2.1 = slot0 groups e.1 ∧ e.2.2 = groups.getD e.1 [] := by
  obtain ⟨i, hi, rfl⟩ := spG_mem od groups 0 0 e he
  rw [h5] at hi
  refine ⟨by show 0 + i < 5; omega, ?_, ?_⟩
  · show 0 + ((groups.take i).map List.length).sum = ((groups.take (0 + i)).map List.length).sum
    rw [Nat.zero_add, Nat.zero_add]
  · show groups.getD i [] = groups.getD (0 + i) []
    rw [Nat.zero_add]

theorem splitP_even {groups : List (List PairCert.Wave)} (h5 : groups.length = 5) (t : ℕ → ℤ) (ht : ∀ p < 5, (groups.getD p []).length = 0 → t p = 0) :
    ((splitP false groups).map fun e : En => t e.1).sum = t 0 + t 2 + t 4 := by
  rw [splitP_eq, spG_sum false t groups 0 0 fun i hi h => by rw [Nat.zero_add]; exact ht i (h5 ▸ hi) h, h5]
  simp [Finset.sum_range_succ]

theorem splitP_odd {groups : List (List PairCert.Wave)} (h5 : groups.length = 5) (t : ℕ → ℤ) (ht : ∀ p < 5, (groups.getD p []).length = 0 → t p = 0) :
    ((splitP true groups).map fun e : En => t e.1).sum = t 1 + t 3 := by
  rw [splitP_eq, spG_sum true t groups 0 0 fun i hi h => by rw [Nat.zero_add]; exact ht i (h5 ▸ hi) h, h5]
  simp [Finset.sum_range_succ]

theorem splitP_head {groups : List (List PairCert.Wave)} (h : 1 ≤ (groups.getD 0 []).length) :
    ∃ (e₀ : En) (r : List En), splitP false groups = e₀ :: r ∧ e₀.1 = 0 ∧ ∀ e ∈ r, e.1 ≠ 0 := by
  cases groups with
  | nil => simp at h
  | cons g gs =>
    rw [List.getD_cons_zero] at h
    refine ⟨(0, 0, g), spG false gs (0 + 1) (0 + g.length), ?_, rfl, fun e he => ?_⟩
    · rw [splitP_eq, spG_cons, if_pos ⟨rfl, h⟩]
    · obtain ⟨i, -, rfl⟩ := spG_mem _ _ _ _ _ he
      show 0 + 1 + i ≠ 0
      omega

/- ### Sums of products -/

theorem sadd_pack {F M acc x : ℕ} {g A : ℕ → ℤ} (s : SI) (hg : IsPack F M acc g) (hx : IsPack F M x A) (h0 : ∀ D < M, 0 ≤ g D + s.z * A D) :
    IsPack F M (sadd acc s x) (fun D => g D + s.z * A D) := by
  obtain ⟨ng, v⟩ := s
  cases v with
  | zero =>
    have ez : SI.z ⟨ng, 0⟩ = 0 := by cases ng <;> rfl
    have e : sadd acc ⟨ng, 0⟩ x = acc := rfl
    rw [e]
    exact hg.congr fun D _ => by rw [ez, zero_mul, add_zero]
  | succ v =>
    cases ng with
    | false =>
      have ez : SI.z ⟨false, v + 1⟩ = ((v + 1 : ℕ) : ℤ) := rfl
      have e : sadd acc ⟨false, v + 1⟩ x = acc + (v + 1) * x := rfl
      rw [e]
      exact (hg.add (hx.smul (v + 1))).congr fun D _ => by rw [ez]
    | true =>
      have ez : SI.z ⟨true, v + 1⟩ = -((v + 1 : ℕ) : ℤ) := rfl
      have e : sadd acc ⟨true, v + 1⟩ x = acc - (v + 1) * x := rfl
      rw [e]
      refine (hg.sub (hx.smul (v + 1)) fun D hD => ?_).congr fun D _ => by rw [ez]; ring
      have h := h0 D hD
      rw [ez, neg_mul] at h
      linarith only [h]

/-- `m e` is what the entry `e` may take away at most. -/
theorem dotS_pack {F M : ℕ} {ι : Type} (ρ : ι → Pr) (σ : ι → SP) (A B m : ι → ℕ → ℤ) (l : List ι) (acc : ℕ) (g : ℕ → ℤ) (hg : IsPack F M acc g)
    (he : ∀ e ∈ l, IsPack F M (ρ e).re (A e) ∧ IsPack F M (ρ e).im (B e) ∧
      ∀ D < M, 0 ≤ m e D ∧ 0 ≤ m e D + (σ e).c.z * A e D ∧ 0 ≤ m e D + (σ e).c.z * A e D + (σ e).s.z * B e D)
    (hm : ∀ D < M, (l.map fun e : ι => m e D).sum ≤ g D) :
    IsPack F M (dotS (l.map ρ) (l.map σ) acc) (fun D => g D + (l.map fun e : ι => (σ e).c.z * A e D + (σ e).s.z * B e D).sum) := by
  induction l generalizing acc g with
  | nil => exact hg.congr fun D _ => by rw [List.map_nil, List.sum_nil, add_zero]
  | cons e l ih =>
    obtain ⟨pA, pB, pm⟩ := he e List.mem_cons_self
    have hr : ∀ D < M, 0 ≤ (l.map fun e : ι => m e D).sum := fun D hD => List.sum_nonneg fun x hx => by
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 hx
      exact ((he e' (List.mem_cons_of_mem _ he')).2.2 D hD).1
    have hm' : ∀ D < M, m e D + (l.map fun e : ι => m e D).sum ≤ g D := fun D hD => by
      have h := hm D hD
      rwa [List.map_cons, List.sum_cons] at h
    have h1 := sadd_pack (σ e).c hg pA fun D hD => by
      have a1 := (pm D hD).2.1
      have a2 := hr D hD
      have a3 := hm' D hD
      linarith only [a1, a2, a3]
    have h2 := sadd_pack (σ e).s h1 pB fun D hD => by
      have a1 := (pm D hD).2.2
      have a2 := hr D hD
      have a3 := hm' D hD
      show 0 ≤ g D + (σ e).c.z * A e D + (σ e).s.z * B e D
      linarith only [a1, a2, a3]
    have h3 := ih _ _ h2 (fun e' he' => he e' (List.mem_cons_of_mem _ he')) fun D hD => by
      have a1 := (pm D hD).2.2
      have a3 := hm' D hD
      show _ ≤ g D + (σ e).c.z * A e D + (σ e).s.z * B e D
      linarith only [a1, a3]
    have e1 : dotS ((e :: l).map ρ) ((e :: l).map σ) acc = dotS (l.map ρ) (l.map σ) (sadd (sadd acc (σ e).c (ρ e).re) (σ e).s (ρ e).im) := rfl
    rw [e1]
    refine h3.congr fun D _ => ?_
    rw [List.map_cons, List.sum_cons]
    ring

theorem sum_le_len {ι : Type} (l : List ι) (f : ι → ℤ) (c : ℤ) (h : ∀ e ∈ l, f e ≤ c) : (l.map f).sum ≤ (l.length : ℤ) * c := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have h1 := h e List.mem_cons_self
    have h2 := ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith only [h1, h2]

theorem sum_split {ι : Type} (l : List ι) (f g h : ι → ℤ) (H : ∀ e : ι, f e = g e + h e) : (l.map f).sum = (l.map g).sum + (l.map h).sum := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons, ih, H e]
    ring

theorem sum_const (ι : Type) (l : List ι) (c : ℤ) : (l.map fun _ : ι => c).sum = (l.length : ℤ) * c := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

/-- **Half of the transform at one `x`:** what the bias `W` brings is taken off in the start constant. `6κ` bounds what one group takes away. -/
theorem half {ι : Type} {F M acc₀ top : ℕ} (q : List ι) (ρ₀ ρ₁ : ι → Pr) (σ : ι → SP) (W Y₁ Y₂ : ι → ℕ → ℤ) (κ S G : ℤ)
    (h0 : IsPack F M acc₀ (fun _ => S)) (h1 : IsPack F M top (fun _ => G + S))
    (hρ : ∀ e ∈ q, IsPack F M (ρ₀ e).re (W e) ∧ IsPack F M (ρ₀ e).im (W e) ∧ IsPack F M (ρ₁ e).re (fun D => Y₁ e D + W e D) ∧
      IsPack F M (ρ₁ e).im (fun D => Y₂ e D + W e D))
    (hb : ∀ e ∈ q, ∀ D < M, (-(3 * κ) ≤ (σ e).c.z * W e D ∧ (σ e).c.z * W e D ≤ 3 * κ) ∧ (-(3 * κ) ≤ (σ e).s.z * W e D ∧ (σ e).s.z * W e D ≤ 3 * κ) ∧
      -κ ≤ (σ e).c.z * Y₁ e D ∧ -κ ≤ (σ e).s.z * Y₂ e D)
    (hκ : 0 ≤ κ) (hS : (q.length : ℤ) * (6 * κ) ≤ S) (hG : (q.length : ℤ) * (6 * κ) ≤ G) :
    IsPack F M (dotS (q.map ρ₁) (q.map σ) (top - dotS (q.map ρ₀) (q.map σ) acc₀))
      (fun D => G + (q.map fun e : ι => (σ e).c.z * Y₁ e D + (σ e).s.z * Y₂ e D).sum) := by
  have d0 := dotS_pack ρ₀ σ W W (fun _ _ => 6 * κ) q acc₀ _ h0
    (fun e he => ⟨(hρ e he).1, (hρ e he).2.1, fun D hD => by
      obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, -, -⟩ := hb e he D hD
      exact ⟨by linarith only [hκ], by linarith only [hκ, a1], by linarith only [a1, a3]⟩⟩)
    (fun D _ => by rw [sum_const]; exact hS)
  have hle : ∀ D < M, (q.map fun e : ι => (σ e).c.z * W e D + (σ e).s.z * W e D).sum ≤ (q.length : ℤ) * (6 * κ) := fun D hD =>
    sum_le_len q _ _ fun e he => by
      obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, -, -⟩ := hb e he D hD
      linarith only [a2, a4]
  have d1 := h1.sub d0 fun D hD => by
    have h := hle D hD
    show S + (q.map fun e : ι => (σ e).c.z * W e D + (σ e).s.z * W e D).sum ≤ G + S
    linarith only [h, hG]
  refine (dotS_pack ρ₁ σ (fun e D => Y₁ e D + W e D) (fun e D => Y₂ e D + W e D) (fun e D => 6 * κ - ((σ e).c.z * W e D + (σ e).s.z * W e D)) q _ _ d1
    (fun e he => ⟨(hρ e he).2.2.1, (hρ e he).2.2.2, fun D hD => ?_⟩) fun D _ => ?_).congr fun D _ => ?_
  · obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := hb e he D hD
    refine ⟨?_, ?_, ?_⟩
    · linarith only [a2, a4]
    · show 0 ≤ 6 * κ - ((σ e).c.z * W e D + (σ e).s.z * W e D) + (σ e).c.z * (Y₁ e D + W e D)
      rw [mul_add]
      linarith only [a4, a5, hκ]
    · show 0 ≤ 6 * κ - ((σ e).c.z * W e D + (σ e).s.z * W e D) + (σ e).c.z * (Y₁ e D + W e D) + (σ e).s.z * (Y₂ e D + W e D)
      rw [mul_add, mul_add]
      linarith only [a5, a6, hκ]
  · have h := sum_split q (fun _ : ι => 6 * κ) (fun e : ι => 6 * κ - ((σ e).c.z * W e D + (σ e).s.z * W e D)) (fun e : ι => (σ e).c.z * W e D + (σ e).s.z * W e D)
      fun e => by ring
    rw [sum_const] at h
    show (q.map fun e : ι => 6 * κ - ((σ e).c.z * W e D + (σ e).s.z * W e D)).sum ≤ G + S - (S + (q.map fun e : ι => (σ e).c.z * W e D + (σ e).s.z * W e D).sum)
    linarith only [h, hG]
  · have h := sum_split q (fun e : ι => (σ e).c.z * (Y₁ e D + W e D) + (σ e).s.z * (Y₂ e D + W e D)) (fun e : ι => (σ e).c.z * Y₁ e D + (σ e).s.z * Y₂ e D)
      (fun e : ι => (σ e).c.z * W e D + (σ e).s.z * W e D) fun e => by ring
    show G + S - (S + (q.map fun e : ι => (σ e).c.z * W e D + (σ e).s.z * W e D).sum) +
        (q.map fun e : ι => (σ e).c.z * (Y₁ e D + W e D) + (σ e).s.z * (Y₂ e D + W e D)).sum = _
    rw [h]
    ring

/- ### Bounds -/

theorem pm {u v U V : ℤ} (hu : |u| ≤ U) (hv : |v| ≤ V) : -(U * V) ≤ u * v ∧ u * v ≤ U * V := by
  have h : |u * v| ≤ U * V := by
    rw [abs_mul]
    exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
  exact abs_le.1 h

theorem sg_pm (w : PairCert.Wave) : w.sg = 1 ∨ w.sg = -1 := by
  unfold PairCert.Wave.sg
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem term_le {U t a b c s g : ℤ} (ha : |a| ≤ U) (hb : |b| ≤ U) (hc : |c| ≤ t) (hs : |s| ≤ t) (hg : g = 1 ∨ g = -1) :
    |a * c - g * b * s| ≤ 2 * (U * t) ∧ |b * c + g * a * s| ≤ 2 * (U * t) := by
  obtain ⟨p1, p2⟩ := pm ha hc
  obtain ⟨p3, p4⟩ := pm hb hs
  obtain ⟨p5, p6⟩ := pm hb hc
  obtain ⟨p7, p8⟩ := pm ha hs
  rcases hg with rfl | rfl
  · rw [one_mul, one_mul]
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · rw [neg_one_mul, neg_one_mul, neg_mul, neg_mul]
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem sum8 (N : ℕ) (f : ℕ → ℤ) (c : ℤ) (hN : N ≤ 8) (hc : 0 ≤ c) (h : ∀ i < N, |f i| ≤ c) : |∑ i ∈ Finset.range N, f i| ≤ 8 * c := by
  have h1 : ∀ k ≤ N, |∑ i ∈ Finset.range k, f i| ≤ (k : ℤ) * c := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have a1 := ih (by omega)
      have a2 := h k (by omega)
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (abs_add_le _ _).trans (add_le_add a1 a2)
  have hN' : (N : ℤ) ≤ 8 := by exact_mod_cast hN
  exact (h1 N le_rfl).trans (mul_le_mul_of_nonneg_right hN' hc)

theorem len_le (g : List PairCert.Wave) : g.length ≤ (g.filter fun w : PairCert.Wave => decide (w.q % 2 = 0)).length +
    (g.filter fun w : PairCert.Wave => decide (w.q % 2 = 1)).length := by
  induction g with
  | nil => simp
  | cons w g ih =>
    rcases Nat.mod_two_eq_zero_or_one w.q with h | h
    · have a1 : (w :: g).filter (fun w : PairCert.Wave => decide (w.q % 2 = 0)) = w :: g.filter (fun w : PairCert.Wave => decide (w.q % 2 = 0)) :=
        List.filter_cons_of_pos (by simp [h])
      have a2 : (w :: g).filter (fun w : PairCert.Wave => decide (w.q % 2 = 1)) = g.filter (fun w : PairCert.Wave => decide (w.q % 2 = 1)) :=
        List.filter_cons_of_neg (by simp [h])
      rw [a1, a2, List.length_cons, List.length_cons]
      omega
    · have a1 : (w :: g).filter (fun w : PairCert.Wave => decide (w.q % 2 = 0)) = g.filter (fun w : PairCert.Wave => decide (w.q % 2 = 0)) :=
        List.filter_cons_of_neg (by simp [h])
      have a2 : (w :: g).filter (fun w : PairCert.Wave => decide (w.q % 2 = 1)) = w :: g.filter (fun w : PairCert.Wave => decide (w.q % 2 = 1)) :=
        List.filter_cons_of_pos (by simp [h])
      rw [a1, a2, List.length_cons, List.length_cons]
      omega

theorem wn_le {groups : List (List PairCert.Wave)} (hG : GrpOK groups) {p : ℕ} (hp : p < 5) : waveNum groups p ≤ 8 := by
  have hl : p < groups.length := by rw [hG.len]; exact hp
  have hm : groups.getD p [] ∈ groups := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
    exact List.getElem_mem hl
  have h1 := len_le (groups.getD p [])
  have h2 := hG.even _ hm
  have h3 := hG.odd _ hm
  unfold waveNum
  omega

theorem kY_cast (l : LP) : ((kY l : ℕ) : ℤ) = 16 * (2 ^ l.bw * (l.tt : ℤ)) := by
  unfold kY
  push_cast
  ring

theorem yz_le {n : ℕ} {l : LP} {groups : List (List PairCert.Wave)} {z : ℕ → ℕ → ℕ → ℤ × ℤ} (hG : GrpOK groups)
    (hcs : ∀ k : ℕ, |ctN l.tt (2 * l.H) k| ≤ l.tt ∧ |snN l.tt (2 * l.H) k| ≤ l.tt)
    (hz : ∀ p < 5, ∀ i < waveNum groups p, ∀ j < n, ∀ im : Bool, -2 ^ l.bw ≤ part im (z p i j) ∧ part im (z p i j) < 2 ^ l.bw) {p j : ℕ} (hp : p < 5) (hj : j < n)
    (y : ℕ) : |(Yz l groups z p y j).1| ≤ kY l ∧ |(Yz l groups z p y j).2| ≤ kY l := by
  have hU : ∀ i < waveNum groups p, |(z p i j).1| ≤ 2 ^ l.bw ∧ |(z p i j).2| ≤ 2 ^ l.bw := fun i hi =>
    ⟨abs_le.2 ⟨(hz p hp i hi j hj false).1, (hz p hp i hi j hj false).2.le⟩, abs_le.2 ⟨(hz p hp i hi j hj true).1, (hz p hp i hi j hj true).2.le⟩⟩
  have h0 : (0 : ℤ) ≤ 2 * (2 ^ l.bw * (l.tt : ℤ)) := by positivity
  have key : ∀ i < waveNum groups p, _ := fun i hi =>
    term_le (hU i hi).1 (hU i hi).2 (hcs (((groups.getD p []).getD i ⟨0, true⟩).q * y)).1 (hcs (((groups.getD p []).getD i ⟨0, true⟩).q * y)).2
      (sg_pm ((groups.getD p []).getD i ⟨0, true⟩))
  have a1 := sum8 (waveNum groups p) _ _ (wn_le hG hp) h0 fun i hi => (key i hi).1
  have a2 := sum8 (waveNum groups p) _ _ (wn_le hG hp) h0 fun i hi => (key i hi).2
  rw [kY_cast]
  exact ⟨le_trans a1 (le_of_eq (by ring)), le_trans a2 (le_of_eq (by ring))⟩

theorem bY_le {l : LP} {groups : List (List PairCert.Wave)} (hG : GrpOK groups) (hcs : ∀ k : ℕ, |ctN l.tt (2 * l.H) k| ≤ l.tt ∧ |snN l.tt (2 * l.H) k| ≤ l.tt)
    {p : ℕ} (hp : p < 5) (y : ℕ) : |bY l groups p y| ≤ kY l := by
  have h0 : (0 : ℤ) ≤ 2 * (1 * (l.tt : ℤ)) := by positivity
  have key : ∀ i < waveNum groups p, |ctN l.tt (2 * l.H) (((groups.getD p []).getD i ⟨0, true⟩).q * y) +
      ((groups.getD p []).getD i ⟨0, true⟩).sg * snN l.tt (2 * l.H) (((groups.getD p []).getD i ⟨0, true⟩).q * y)| ≤ 2 * (1 * (l.tt : ℤ)) := fun i _ => by
    have h := (term_le (U := 1) (a := 1) (b := 1) (by simp) (by simp) (hcs (((groups.getD p []).getD i ⟨0, true⟩).q * y)).1
      (hcs (((groups.getD p []).getD i ⟨0, true⟩).q * y)).2 (sg_pm ((groups.getD p []).getD i ⟨0, true⟩))).2
    rwa [one_mul, mul_one] at h
  have a1 := sum8 (waveNum groups p) _ _ (wn_le hG hp) h0 key
  have hp2 : (0 : ℤ) ≤ 2 ^ l.bw := by positivity
  rw [kY_cast]
  unfold bY
  rw [abs_mul, abs_of_nonneg hp2]
  exact (mul_le_mul_of_nonneg_left a1 hp2).trans (le_of_eq (by ring))

/- ### The two halves -/

/-- What the group `p` brings to `Vint`. -/
def tx (l : LP) (groups : List (List PairCert.Wave)) (z : ℕ → ℕ → ℕ → ℤ × ℤ) (x y j p : ℕ) : ℤ :=
  (Yz l groups z p y j).1 * ctN l.tt (2 * l.H) (p * x) - 1 * (Yz l groups z p y j).2 * snN l.tt (2 * l.H) (p * x)

theorem Vz_tx (l : LP) (groups : List (List PairCert.Wave)) (z : ℕ → ℕ → ℕ → ℤ × ℤ) (x y j : ℕ) :
    Vz l groups z x y j = tx l groups z x y j 0 + tx l groups z x y j 1 + tx l groups z x y j 2 + tx l groups z x y j 3 + tx l groups z x y j 4 := by
  have h : Vz l groups z x y j = ∑ p ∈ Finset.range 5, tx l groups z x y j p := rfl
  rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

/-- An empty group brings nothing. -/
theorem tx_empty (l : LP) (groups : List (List PairCert.Wave)) (z : ℕ → ℕ → ℕ → ℤ × ℤ) (x y j p : ℕ) (h : (groups.getD p []).length = 0) :
    tx l groups z x y j p = 0 := by
  have h1 : waveNum groups p = 0 := h
  have h2 : Yz l groups z p y j = (0, 0) := by
    unfold Yz Yint
    rw [h1, Finset.sum_range_zero, Finset.sum_range_zero]
  unfold tx
  rw [h2]
  ring

theorem tx_le {n : ℕ} {l : LP} {groups : List (List PairCert.Wave)} {z : ℕ → ℕ → ℕ → ℤ × ℤ} (hG : GrpOK groups)
    (hcs : ∀ k : ℕ, |ctN l.tt (2 * l.H) k| ≤ l.tt ∧ |snN l.tt (2 * l.H) k| ≤ l.tt)
    (hz : ∀ p < 5, ∀ i < waveNum groups p, ∀ j < n, ∀ im : Bool, -2 ^ l.bw ≤ part im (z p i j) ∧ part im (z p i j) < 2 ^ l.bw) {p j : ℕ} (hp : p < 5) (hj : j < n)
    (x y : ℕ) : -(2 * ((kY l : ℤ) * l.tt)) ≤ tx l groups z x y j p ∧ tx l groups z x y j p ≤ 2 * ((kY l : ℤ) * l.tt) := by
  obtain ⟨h1, h2⟩ := yz_le hG hcs hz hp hj y
  obtain ⟨a1, a2⟩ := pm h1 (hcs (p * x)).1
  obtain ⟨a3, a4⟩ := pm h2 (hcs (p * x)).2
  unfold tx
  rw [one_mul]
  constructor <;> linarith only [a1, a2, a3, a4]

/-- At `x + H` the groups with odd `p` change their sign. -/
theorem flip5 (f : ℕ → ℤ) (H : ℕ) (hf : ∀ k : ℕ, f (k + H) = -f k) (x : ℕ) : f (0 * (x + H)) = f (0 * x) ∧ f (1 * (x + H)) = -f (1 * x) ∧
    f (2 * (x + H)) = f (2 * x) ∧ f (3 * (x + H)) = -f (3 * x) ∧ f (4 * (x + H)) = f (4 * x) := by
  refine ⟨by rw [Nat.zero_mul, Nat.zero_mul], ?_, ?_, ?_, ?_⟩
  · rw [show 1 * (x + H) = 1 * x + H by ring, hf]
  · rw [show 2 * (x + H) = 2 * x + H + H by ring, hf, hf, neg_neg]
  · rw [show 3 * (x + H) = 3 * x + H + H + H by ring, hf, hf, hf, neg_neg]
  · rw [show 4 * (x + H) = 4 * x + H + H + H + H by ring, hf, hf, hf, hf, neg_neg, neg_neg]

theorem Vz_flip (l : LP) (groups : List (List PairCert.Wave)) (z : ℕ → ℕ → ℕ → ℤ × ℤ)
    (hf : ∀ k : ℕ, ctN l.tt (2 * l.H) (k + l.H) = -ctN l.tt (2 * l.H) k ∧ snN l.tt (2 * l.H) (k + l.H) = -snN l.tt (2 * l.H) k) (x y j : ℕ) :
    Vz l groups z (x + l.H) y j = tx l groups z x y j 0 - tx l groups z x y j 1 + tx l groups z x y j 2 - tx l groups z x y j 3 + tx l groups z x y j 4 := by
  obtain ⟨c0, c1, c2, c3, c4⟩ := flip5 (ctN l.tt (2 * l.H)) l.H (fun k => (hf k).1) x
  obtain ⟨s0, s1, s2, s3, s4⟩ := flip5 (snN l.tt (2 * l.H)) l.H (fun k => (hf k).2) x
  rw [Vz_tx]
  unfold tx
  rw [c0, c1, c2, c3, c4, s0, s1, s2, s3, s4]
  ring

/-- The data of the groups of a list. -/
def gdL (P : Par) (l : LP) (q : List En) : List GD :=
  mapL (fun g : En => gdOf (Nat.mul P.F (Nat.mul P.c P.nc)) l.H (cosL l.tt (Nat.mul 2 l.H)) (sinL l.tt (Nat.mul 2 l.H)) g.2.2 g.2.1) q
/-- The scalars of a list of groups at `x`. -/
def sX (l : LP) (x : ℕ) (q : List En) : List SP := scX (cosL l.tt (Nat.mul 2 l.H)) (sinL l.tt (Nat.mul 2 l.H)) (Nat.mul 2 l.H) x q
/-- The scalars of one group at `x`. -/
def sc1 (l : LP) (x : ℕ) (e : En) : SP :=
  SP.mk (nthL (SI.mk false 0) (cosL l.tt (Nat.mul 2 l.H)) (Nat.mod (Nat.mul e.1 x) (Nat.mul 2 l.H)))
    (flipS true (nthL (SI.mk false 0) (sinL l.tt (Nat.mul 2 l.H)) (Nat.mod (Nat.mul e.1 x) (Nat.mul 2 l.H))))
/-- The pack of the bias alone. -/
def Z0 (P : Par) (l : LP) (groups : List (List PairCert.Wave)) : ℕ := Nat.mul (Nat.pow 2 l.bw) (conW P (kwOf groups)).d2
/-- What the bias brings at `x`, over `2^(F-2)`. -/
def bi (P : Par) (l : LP) (groups : List (List PairCert.Wave)) (ext x : ℕ) (q : List En) : ℕ :=
  dotS (mapL (groupZ (cT P l (kwOf groups) ext) (Z0 P l groups)) (gdL P l q)) (sX l x q) (Nat.mul (Nat.pow 2 (Nat.sub P.F 2)) (cT P l (kwOf groups) ext).one)
/-- The sum over the groups with even `p` at `x`. -/
def vE (P : Par) (l : LP) (groups : List (List PairCert.Wave)) (ext e0 Z a x : ℕ) : ℕ :=
  dotS (addH (cT P l (kwOf groups) ext) a (mapL (groupZ (cT P l (kwOf groups) ext) Z) (gdL P l (splitP false groups)))) (sX l x (splitP false groups))
    (Nat.sub (Nat.mul e0 (cT P l (kwOf groups) ext).one) (bi P l groups ext x (splitP false groups)))
/-- The sum over the groups with odd `p` at `x`. -/
def vO (P : Par) (l : LP) (groups : List (List PairCert.Wave)) (ext Z x : ℕ) : ℕ :=
  dotS (mapL (groupZ (cT P l (kwOf groups) ext) Z) (gdL P l (splitP true groups))) (sX l x (splitP true groups))
    (Nat.sub (Nat.mul (Nat.mul 3 (Nat.pow 2 (Nat.sub P.F 3))) (cT P l (kwOf groups) ext).one) (bi P l groups ext x (splitP true groups)))

theorem mapL_two {α β : Type} (f : α → β) (g : ℕ → α) (n : ℕ) : mapL f (mapL g (iota 0 n)) = (List.range n).map fun x : ℕ => f (g x) := by
  rw [mapL_eq, mapL_eq, List.map_map, iota_eq, ← List.range_eq_range']
  rfl

theorem posL_list (P : Par) (l : LP) (groups : List (List PairCert.Wave)) (ext e0 Z a : ℕ) :
    posL (cT P l (kwOf groups) ext) (dT P l groups ext e0) Z a = (List.range l.H).map fun x : ℕ =>
      ((vE P l groups ext e0 Z a x + vO P l groups ext Z x, vE P l groups ext e0 Z a x + (cT P l (kwOf groups) ext).x2 - vO P l groups ext Z x) : ℕ × ℕ) := by
  have h : posL (cT P l (kwOf groups) ext) (dT P l groups ext e0) Z a =
      mapL (fun x : XD => (fun v : Prod Nat Nat => Prod.mk (Nat.add v.1 v.2) (Nat.sub (Nat.add v.1 (cT P l (kwOf groups) ext).x2) v.2))
          (sumX (addH (cT P l (kwOf groups) ext) a (mapL (groupZ (cT P l (kwOf groups) ext) Z) (gdL P l (splitP false groups))))
            (mapL (groupZ (cT P l (kwOf groups) ext) Z) (gdL P l (splitP true groups))) x))
        (mapL (fun x : ℕ => XD.mk (sX l x (splitP false groups)) (sX l x (splitP true groups))
            (Nat.sub (Nat.mul e0 (cT P l (kwOf groups) ext).one) (bi P l groups ext x (splitP false groups)))
            (Nat.sub (Nat.mul (Nat.mul 3 (Nat.pow 2 (Nat.sub P.F 3))) (cT P l (kwOf groups) ext).one) (bi P l groups ext x (splitP true groups)))) (iota 0 l.H)) := rfl
  exact h.trans (mapL_two _ _ _)

theorem rows_eq {P : Par} {l : LP} {groups : List (List PairCert.Wave)} (h5 : groups.length = 5) (C : ConT) (Z : ℕ) (od : Bool) :
    mapL (groupZ C Z) (gdL P l (splitP od groups)) = (splitP od groups).map fun e : En => groupZ C Z (gdP P l groups e.1) := by
  unfold gdL
  rw [mapL_eq, mapL_eq, List.map_map]
  refine List.map_congr_left fun e he => ?_
  obtain ⟨-, h1, h2⟩ := splitP_mem h5 he
  show groupZ C Z (gdOf _ _ _ _ e.2.2 e.2.1) = groupZ C Z (gdOf _ _ _ _ (groups.getD e.1 []) (slot0 groups e.1))
  rw [h1, h2]

theorem sX_eq (l : LP) (x : ℕ) (q : List En) : sX l x q = q.map (sc1 l x) := mapL_eq _ _

theorem flip_z (s : SI) : (flipS true s).z = -s.z := by
  obtain ⟨ng, v⟩ := s
  cases ng
  · rfl
  · exact (neg_neg _).symm

theorem cT_one (P : Par) (l : LP) (kw ext : ℕ) : (cT P l kw ext).one = rep P.F (2 * l.H * (P.n + ext)) := repS_eq _ _
theorem cT_x2 (P : Par) (l : LP) (kw ext : ℕ) : (cT P l kw ext).x2 = 2 ^ (P.F - 2) * rep P.F (2 * l.H * (P.n + ext)) :=
  congrArg (fun k : ℕ => 2 ^ (P.F - 2) * k) (repS_eq P.F (2 * l.H * (P.n + ext)))

/-- The pack of the bias alone holds the digits `z = 0`. -/
theorem zero_holds {P : Par} (hP : P.Good) (l : LP) (groups : List (List PairCert.Wave)) : ZHolds P l groups (Z0 P l groups) (fun _ _ _ => (0, 0)) := by
  constructor
  · have h := const_pack hP.F_pos (2 * kwOf groups * P.n) (2 ^ l.bw)
    have e : Z0 P l groups = 2 ^ l.bw * rep P.F (2 * kwOf groups * P.n) := congrArg (fun k : ℕ => 2 ^ l.bw * k) (conW_d2 P (kwOf groups))
    rw [e]
    refine h.congr fun D _ => ?_
    unfold wd part
    push_cast
    split_ifs <;> simp
  · intro p _ i _ j _ im
    have h2 : (0 : ℤ) < 2 ^ l.bw := by positivity
    have h3 : part im ((0 : ℤ), (0 : ℤ)) = 0 := by cases im <;> rfl
    show -2 ^ l.bw ≤ part im ((0 : ℤ), (0 : ℤ)) ∧ part im ((0 : ℤ), (0 : ℤ)) < 2 ^ l.bw
    rw [h3]
    exact ⟨by linarith only [h2], h2⟩

theorem Yz_zero (l : LP) (groups : List (List PairCert.Wave)) (p y j : ℕ) : Yz l groups (fun _ _ _ => (0, 0)) p y j = (0, 0) := by
  unfold Yz Yint
  simp

/-- **One half at one `x`**, for any rows `ρ₁` that hold `Y_p + α p` and the bias. -/
theorem side_run (hC : CsStmt) (hGr : GroupStmt) {P : Par} {groups : List (List PairCert.Wave)} {l : LP} {ext : ℕ} {z : ℕ → ℕ → ℕ → ℤ × ℤ} (hP : P.Good) (hG : GrpOK groups)
    (hT : TransRoom P l) (hext : ext ≤ P.n)
    (hz : ∀ p < 5, ∀ i < waveNum groups p, ∀ j < P.n, ∀ im : Bool, -2 ^ l.bw ≤ part im (z p i j) ∧ part im (z p i j) < 2 ^ l.bw)
    (od : Bool) (x : ℕ) (ρ₁ : En → Pr) (α : ℕ → ℤ) (hα : ∀ p : ℕ, 0 ≤ ctN l.tt (2 * l.H) (p * x) * α p)
    (hρ : ∀ e ∈ splitP od groups,
      IsPack P.F (2 * l.H * (P.n + ext)) (ρ₁ e).re (fun D => (Yz l groups z e.1 (D / (P.n + ext)) (D % (P.n + ext) % P.n)).1 + α e.1 +
        (bY l groups e.1 (D / (P.n + ext)) + 2 * kY l)) ∧
      IsPack P.F (2 * l.H * (P.n + ext)) (ρ₁ e).im (fun D => (Yz l groups z e.1 (D / (P.n + ext)) (D % (P.n + ext) % P.n)).2 +
        (bY l groups e.1 (D / (P.n + ext)) + 2 * kY l)))
    (top : ℕ) (G : ℤ) (hκ : 32 * ((kY l : ℤ) * l.tt) ≤ G) (hκ2 : 32 * ((kY l : ℤ) * l.tt) ≤ 2 ^ (P.F - 2))
    (htop : IsPack P.F (2 * l.H * (P.n + ext)) top (fun _ => G + 2 ^ (P.F - 2))) :
    IsPack P.F (2 * l.H * (P.n + ext)) (dotS ((splitP od groups).map ρ₁) (sX l x (splitP od groups)) (top - bi P l groups ext x (splitP od groups)))
      (fun D => G + ((splitP od groups).map fun e : En =>
        tx l groups z x (D / (P.n + ext)) (D % (P.n + ext) % P.n) e.1 + ctN l.tt (2 * l.H) (e.1 * x) * α e.1).sum) := by
  obtain ⟨-, -, hk, hn⟩ := hC l.tt l.H hT.H_pos hT.H_even hT.H_dvd hT.tt_hi
  have hcs : ∀ k : ℕ, |ctN l.tt (2 * l.H) k| ≤ l.tt ∧ |snN l.tt (2 * l.H) k| ≤ l.tt := fun k => ⟨(hk k).1, (hk k).2.1⟩
  have hF := hP.F_pos
  have hκ0 : 0 ≤ (kY l : ℤ) * l.tt := by positivity
  have hlen : ((splitP od groups).length : ℤ) ≤ 5 := by
    have h := spG_len od groups 0 0
    rw [hG.len] at h
    exact_mod_cast h
  have hl6 := mul_le_mul_of_nonneg_right hlen (by linarith only [hκ0] : 0 ≤ 6 * ((kY l : ℤ) * l.tt))
  have hc : ∀ e : En, (sc1 l x e).c.z = ctN l.tt (2 * l.H) (e.1 * x) := fun e => (hn (e.1 * x)).1
  have hs : ∀ e : En, (sc1 l x e).s.z = -snN l.tt (2 * l.H) (e.1 * x) := fun e => (flip_z _).trans (congrArg Neg.neg (hn (e.1 * x)).2)
  have h0 : IsPack P.F (2 * l.H * (P.n + ext)) (Nat.mul (Nat.pow 2 (Nat.sub P.F 2)) (cT P l (kwOf groups) ext).one) (fun _ => (2 : ℤ) ^ (P.F - 2)) := by
    rw [cT_one]
    exact (const_pack hF _ (2 ^ (P.F - 2))).congr fun D _ => by push_cast; rfl
  unfold bi
  rw [rows_eq hG.len, sX_eq]
  refine (half (splitP od groups) (fun e : En => groupZ (cT P l (kwOf groups) ext) (Z0 P l groups) (gdP P l groups e.1)) ρ₁ (sc1 l x)
    (fun e D => bY l groups e.1 (D / (P.n + ext)) + 2 * kY l) (fun e D => (Yz l groups z e.1 (D / (P.n + ext)) (D % (P.n + ext) % P.n)).1 + α e.1)
    (fun e D => (Yz l groups z e.1 (D / (P.n + ext)) (D % (P.n + ext) % P.n)).2) ((kY l : ℤ) * l.tt) (2 ^ (P.F - 2)) G h0 htop (fun e he => ?_) (fun e he D _ => ?_) hκ0
    (by linarith only [hl6, hκ2, hκ0]) (by linarith only [hl6, hκ, hκ0])).congr fun D _ => ?_
  · obtain ⟨hp, -, -⟩ := splitP_mem hG.len he
    obtain ⟨a1, a2, -⟩ := hGr P groups l (Z0 P l groups) ext _ hP hG hT hT.tt_hi hext (zero_holds hP l groups) e.1 hp
    refine ⟨a1.congr fun D _ => ?_, a2.congr fun D _ => ?_, (hρ e he).1, (hρ e he).2⟩
    · rw [Yz_zero, zero_add]
    · rw [Yz_zero, zero_add]
  · obtain ⟨hp, -, -⟩ := splitP_mem hG.len he
    have hj : D % (P.n + ext) % P.n < P.n := Nat.mod_lt _ hP.n_pos
    obtain ⟨y1, y2⟩ := yz_le hG hcs hz hp hj (D / (P.n + ext))
    have hb := abs_le.1 (bY_le hG hcs hp (D / (P.n + ext)))
    have hW : |bY l groups e.1 (D / (P.n + ext)) + 2 * (kY l : ℤ)| ≤ 3 * (kY l : ℤ) := abs_le.2 ⟨by linarith only [hb.1, hb.2], by linarith only [hb.1, hb.2]⟩
    have hs' : |-snN l.tt (2 * l.H) (e.1 * x)| ≤ l.tt := by rw [abs_neg]; exact (hcs _).2
    obtain ⟨b1, b2⟩ := pm (hcs (e.1 * x)).1 hW
    obtain ⟨b3, b4⟩ := pm hs' hW
    obtain ⟨b5, -⟩ := pm (hcs (e.1 * x)).1 y1
    obtain ⟨b6, -⟩ := pm hs' y2
    have b7 := hα e.1
    have e1 : (l.tt : ℤ) * (3 * (kY l : ℤ)) = 3 * ((kY l : ℤ) * l.tt) := by ring
    have e2 : (l.tt : ℤ) * (kY l : ℤ) = (kY l : ℤ) * l.tt := mul_comm _ _
    rw [e1] at b1 b2 b3 b4
    rw [e2] at b5 b6
    rw [hc, hs]
    refine ⟨⟨b1, b2⟩, ⟨b3, b4⟩, ?_, b6⟩
    rw [mul_add]
    linarith only [b5, b7]
  · refine congrArg (fun k : ℤ => G + k) (congrArg List.sum (List.map_congr_left fun e _ => ?_))
    rw [hc, hs]
    unfold tx
    ring

/-- `a` added to the row of the group `p = 0`. -/
def rA (C : ConT) (a : ℕ) (ρ : En → Pr) (e : En) : Pr := if e.1 = 0 then Pr.mk (Nat.add (ρ e).re (Nat.mul a C.one)) (ρ e).im else ρ e

theorem addH_map (C : ConT) (a : ℕ) (ρ : En → Pr) {groups : List (List PairCert.Wave)} (h : 1 ≤ (groups.getD 0 []).length) :
    addH C a ((splitP false groups).map ρ) = (splitP false groups).map (rA C a ρ) := by
  obtain ⟨e₀, r, hq, h0, hr⟩ := splitP_head h
  have e1 : r.map ρ = r.map (rA C a ρ) := List.map_congr_left fun e he => (if_neg (hr e he)).symm
  have e2 : rA C a ρ e₀ = Pr.mk (Nat.add (ρ e₀).re (Nat.mul a C.one)) (ρ e₀).im := if_pos h0
  rw [hq, List.map_cons, List.map_cons, e2, ← e1]
  rfl

end XPo

open XPo

/-- **The transform over the positions**, from its two halves. -/
theorem xStmt (hC : CsStmt) (hGr : GroupStmt) : XStmt := by
  intro P groups l Z a ext e0 z hP hG hT hext he0 he1 ha hZ
  obtain ⟨c0, -, hk, -⟩ := hC l.tt l.H hT.H_pos hT.H_even hT.H_dvd hT.tt_hi
  have hcs : ∀ k : ℕ, |ctN l.tt (2 * l.H) k| ≤ l.tt ∧ |snN l.tt (2 * l.H) k| ≤ l.tt := fun k => ⟨(hk k).1, (hk k).2.1⟩
  have hz := hZ.2
  have hF := hP.F_pos
  have hn := hP.n_pos
  -- the room
  have hF4 := hT.F_lo
  have p3 : (2 : ℤ) ^ (P.F - 3) = 2 * 2 ^ (P.F - 4) := by rw [show P.F - 3 = P.F - 4 + 1 by omega, pow_succ]; ring
  have p2 : (2 : ℤ) ^ (P.F - 2) = 4 * 2 ^ (P.F - 4) := by rw [show P.F - 2 = P.F - 4 + 2 by omega, pow_add]; ring
  have hroom : 16 * ((kY l : ℤ) * l.tt) ≤ 2 ^ (P.F - 4) := by
    have h : ((2 ^ (l.bw + 12) * l.tt ^ 2 : ℕ) : ℤ) ≤ ((2 ^ P.F : ℕ) : ℤ) := by exact_mod_cast hT.room
    have h2 : (2 : ℤ) ^ P.F = 16 * 2 ^ (P.F - 4) := by
      conv_lhs => rw [show P.F = P.F - 4 + 4 by omega]
      rw [pow_add]
      ring
    push_cast at h
    rw [h2] at h
    have h3 : (2 : ℤ) ^ (l.bw + 12) * (l.tt : ℤ) ^ 2 = 256 * ((kY l : ℤ) * l.tt) := by
      rw [kY_cast]
      ring
    rw [h3] at h
    linarith only [h]
  have hκ0 : 0 ≤ (kY l : ℤ) * l.tt := by positivity
  have he0' : 3 * (2 : ℤ) ^ (P.F - 3) ≤ (e0 : ℤ) := by exact_mod_cast he0
  have hgt : ∀ (x y j p : ℕ), p < 5 → j < P.n → -(2 * ((kY l : ℤ) * l.tt)) ≤ tx l groups z x y j p ∧ tx l groups z x y j p ≤ 2 * ((kY l : ℤ) * l.tt) :=
    fun x y j p hp hj => tx_le hG hcs hz hp hj x y
  refine ⟨fun x _ y _ j hj => ?_, by rw [posL_list, List.length_map, List.length_range], fun x hx => ?_⟩
  · rw [Vz_tx]
    obtain ⟨a0, b0⟩ := hgt x y j 0 (by norm_num) hj
    obtain ⟨a1, b1⟩ := hgt x y j 1 (by norm_num) hj
    obtain ⟨a2, b2⟩ := hgt x y j 2 (by norm_num) hj
    obtain ⟨a3, b3⟩ := hgt x y j 3 (by norm_num) hj
    obtain ⟨a4, b4⟩ := hgt x y j 4 (by norm_num) hj
    exact abs_le.2 ⟨by linarith only [a0, a1, a2, a3, a4, hroom, hκ0], by linarith only [b0, b1, b2, b3, b4, hroom, hκ0]⟩
  have hgrp := hGr P groups l Z ext z hP hG hT hT.tt_hi hext hZ
  have hone : ∀ k : ℕ, IsPack P.F (2 * l.H * (P.n + ext)) (Nat.mul k (cT P l (kwOf groups) ext).one) (fun _ => (k : ℤ)) := fun k => by
    rw [cT_one]
    exact const_pack hF _ k
  -- the groups with even `p`
  have hE : IsPack P.F (2 * l.H * (P.n + ext)) (vE P l groups ext e0 Z a x) (fun D => (e0 : ℤ) - 2 ^ (P.F - 2) +
      (tx l groups z x (D / (P.n + ext)) (D % (P.n + ext) % P.n) 0 + tx l groups z x (D / (P.n + ext)) (D % (P.n + ext) % P.n) 2 +
        tx l groups z x (D / (P.n + ext)) (D % (P.n + ext) % P.n) 4 + l.tt * a)) := by
    unfold vE
    rw [rows_eq hG.len, addH_map _ _ _ hG.first]
    have hα : ∀ p : ℕ, ctN l.tt (2 * l.H) (p * x) * (if p = 0 then (a : ℤ) else 0) = if p = 0 then (l.tt : ℤ) * a else 0 := by
      intro p
      by_cases h : p = 0
      · rw [if_pos h, if_pos h, h, Nat.zero_mul, c0]
      · rw [if_neg h, if_neg h, mul_zero]
    refine (side_run hC hGr hP hG hT hext hz false x _ (fun p : ℕ => if p = 0 then (a : ℤ) else 0) (fun p => ?_) (fun e he => ?_)
      (Nat.mul e0 (cT P l (kwOf groups) ext).one) ((e0 : ℤ) - 2 ^ (P.F - 2)) (by linarith only [he0', p2, p3, hroom]) (by linarith only [p2, hroom, hκ0])
      ((hone e0).congr fun D _ => by ring)).congr fun D _ => ?_
    · show 0 ≤ ctN l.tt (2 * l.H) (p * x) * (if p = 0 then (a : ℤ) else 0)
      rw [hα]
      split_ifs
      · positivity
      · exact le_rfl
    · obtain ⟨hp, -, -⟩ := splitP_mem hG.len he
      obtain ⟨g1, g2, -⟩ := hgrp e.1 hp
      by_cases h : e.1 = 0
      · have e2 : rA (cT P l (kwOf groups) ext) a (fun e : En => groupZ (cT P l (kwOf groups) ext) Z (gdP P l groups e.1)) e = _ := if_pos h
        rw [e2]
        refine ⟨(g1.add (hone a)).congr fun D _ => ?_, g2.congr fun D _ => ?_⟩
        · rw [if_pos h]
          ring
        · ring
      · have e2 : rA (cT P l (kwOf groups) ext) a (fun e : En => groupZ (cT P l (kwOf groups) ext) Z (gdP P l groups e.1)) e = _ := if_neg h
        rw [e2]
        refine ⟨g1.congr fun D _ => ?_, g2.congr fun D _ => ?_⟩
        · rw [if_neg h]
          ring
        · ring
    · refine congrArg (fun k : ℤ => (e0 : ℤ) - 2 ^ (P.F - 2) + k) ?_
      refine (splitP_even hG.len (fun p : ℕ => tx l groups z x (D / (P.n + ext)) (D % (P.n + ext) % P.n) p + ctN l.tt (2 * l.H) (p * x) * (if p = 0 then (a : ℤ) else 0))
        fun p _ h => ?_).trans ?_
      · have hp0 : p ≠ 0 := by
          rintro rfl
          have h1 := hG.first
          omega
        show tx l groups z x _ _ p + ctN l.tt (2 * l.H) (p * x) * (if p = 0 then (a : ℤ) else 0) = 0
        rw [tx_empty l groups z x _ _ p h, if_neg hp0, mul_zero, add_zero]
      · show tx l groups z x _ _ 0 + ctN l.tt (2 * l.H) (0 * x) * (if 0 = 0 then (a : ℤ) else 0) + (tx l groups z x _ _ 2 + ctN l.tt (2 * l.H) (2 * x) * (if 2 = 0 then (a : ℤ) else 0)) +
          (tx l groups z x _ _ 4 + ctN l.tt (2 * l.H) (4 * x) * (if 4 = 0 then (a : ℤ) else 0)) = _
        rw [hα, hα, hα, if_pos rfl, if_neg (by norm_num), if_neg (by norm_num)]
        ring
  -- the groups with odd `p`
  have hO : IsPack P.F (2 * l.H * (P.n + ext)) (vO P l groups ext Z x) (fun D => 2 ^ (P.F - 3) +
      (tx l groups z x (D / (P.n + ext)) (D % (P.n + ext) % P.n) 1 + tx l groups z x (D / (P.n + ext)) (D % (P.n + ext) % P.n) 3)) := by
    unfold vO
    rw [rows_eq hG.len]
    refine (side_run hC hGr hP hG hT hext hz true x _ (fun _ : ℕ => 0) (fun p => by rw [mul_zero]) (fun e he => ?_)
      (Nat.mul (Nat.mul 3 (Nat.pow 2 (Nat.sub P.F 3))) (cT P l (kwOf groups) ext).one) (2 ^ (P.F - 3)) (by linarith only [p3, hroom]) (by linarith only [p2, hroom, hκ0])
      ((hone (3 * 2 ^ (P.F - 3))).congr fun D _ => ?_)).congr fun D _ => ?_
    · obtain ⟨hp, -, -⟩ := splitP_mem hG.len he
      obtain ⟨g1, g2, -⟩ := hgrp e.1 hp
      exact ⟨g1.congr fun D _ => by ring, g2.congr fun D _ => by ring⟩
    · push_cast
      linarith only [p2, p3]
    · refine congrArg (fun k : ℤ => (2 : ℤ) ^ (P.F - 3) + k) ?_
      refine (splitP_odd hG.len (fun p : ℕ => tx l groups z x (D / (P.n + ext)) (D % (P.n + ext) % P.n) p + ctN l.tt (2 * l.H) (p * x) * 0) fun p _ h => ?_).trans ?_
      · show tx l groups z x _ _ p + ctN l.tt (2 * l.H) (p * x) * 0 = 0
        rw [tx_empty l groups z x _ _ p h, mul_zero, add_zero]
      · show tx l groups z x _ _ 1 + ctN l.tt (2 * l.H) (1 * x) * 0 + (tx l groups z x _ _ 3 + ctN l.tt (2 * l.H) (3 * x) * 0) = _
        ring
  have hx2 : IsPack P.F (2 * l.H * (P.n + ext)) (cT P l (kwOf groups) ext).x2 (fun _ => (2 : ℤ) ^ (P.F - 2)) := by
    rw [cT_x2]
    exact (const_pack hF _ (2 ^ (P.F - 2))).congr fun D _ => by push_cast; rfl
  rw [posL_list, PackW.getD_range_map _ _ _ _ hx]
  constructor
  · refine (hE.add hO).congr fun D _ => ?_
    rw [Vz_tx]
    linarith only [p2, p3]
  · refine ((hE.add hx2).sub hO fun D _ => ?_).congr fun D _ => ?_
    · have hj : D % (P.n + ext) % P.n < P.n := Nat.mod_lt _ hn
      obtain ⟨a0, -⟩ := hgt x (D / (P.n + ext)) _ 0 (by norm_num) hj
      obtain ⟨-, b1⟩ := hgt x (D / (P.n + ext)) _ 1 (by norm_num) hj
      obtain ⟨a2, -⟩ := hgt x (D / (P.n + ext)) _ 2 (by norm_num) hj
      obtain ⟨-, b3⟩ := hgt x (D / (P.n + ext)) _ 3 (by norm_num) hj
      obtain ⟨a4, -⟩ := hgt x (D / (P.n + ext)) _ 4 (by norm_num) hj
      have h7 : (0 : ℤ) ≤ (l.tt : ℤ) * a := by positivity
      linarith only [a0, b1, a2, b3, a4, h7, he0', p2, p3, hroom, hκ0]
    · rw [Vz_flip l groups z (fun k => ⟨(hk k).2.2.1, (hk k).2.2.2⟩)]
      linarith only [p2, p3]

end

end E99Hoop.Slim.S18
