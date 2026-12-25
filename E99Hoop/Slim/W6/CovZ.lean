module

public import E99Hoop.Slim.S04.Ray

@[expose] public section

/-!
# One covering from three kinds of knowledge

* records (`Rec.Claim`): a level has a margin on a rectangle;
* zones (`Zn.Ok`): on a box of shapes the sum less the excess bends by at most `M/64` along the a-lines;
* boxes that are covered already (`Zn.Known`): what is proved about a corner of the domain goes in as a hypothesis.
`covZ` checks with natural numbers that they cover a box. A strip inside a zone needs no bound of a derivative; the leaf `c` still evaluates S04's closed bound, so that
today's coverings are special cases (their two corners: `known_of_zeroR`, `known_of_raysB`). No table of waves stands in this file.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound

set_option autoImplicit false

namespace E99Hoop.Slim.W6

open E99Hoop.Slim.S04

noncomputable section

/-- A box of shapes (`α = 30° + ang a`, `b₁ = ang u`, `b₂ = ang v`) with a number. -/
structure Zn where
  a₀ : ℕ
  a₁ : ℕ
  u₀ : ℕ
  u₁ : ℕ
  v₀ : ℕ
  v₁ : ℕ
  M : ℕ

/-- **A zone:** for shapes of the box, `b₁` and `b₂` fixed, two claims on an a-line give the claim between them, with the loss of a second derivative `M/64`. -/
def Zn.Ok (Φ : ℝ² → ℝ² → ℝ) (z : Zn) : Prop :=
  ∀ p q y t m₀ m₁ : ℝ, ang z.a₀ ≤ p → p < q → q ≤ ang z.a₁ → ang z.u₀ ≤ y → y ≤ ang z.u₁ → ang z.v₀ ≤ t → t ≤ ang z.v₁ → 3 * q + y + t ≤ π / 2 →
    Tree_.RClaim Φ p y t m₀ → Tree_.RClaim Φ q y t m₁ → ∀ x : ℝ, p ≤ x → x ≤ q →
    Tree_.RClaim Φ x y t (((q - x) * m₀ + (x - p) * m₁) / (q - p) - (z.M : ℝ) / 64 * ((x - p) * (q - x)) / 2)

/-- **A box that is covered already** (the number isn't used). -/
def Zn.Known (Φ : ℝ² → ℝ² → ℝ) (z : Zn) : Prop := Cov Φ z.a₀ z.a₁ z.u₀ z.u₁ z.v₀ z.v₁

/- ### The kernel functions -/

/-- The tree of cuts. `o`: no sorted shape; `g i`: inside the covered box number `i`; `q i k`: a strip inside the zone number `i`, the margins `k²A/4096` at `a₀` and
`(128 - k)²A/4096` at `a₁`; `c k`: the same with S04's closed bound, evaluated for this strip (`Cov_.stripQ`); `a`, `u`, `v`: cuts at the number `x`. -/
inductive ZT where
  | o : ZT
  | g (i : Nat) : ZT
  | q (i k : Nat) : ZT
  | c (k : Nat) : ZT
  | a (x : Nat) (l r : ZT) : ZT
  | u (x : Nat) (l r : ZT) : ZT
  | v (x : Nat) (l r : ZT) : ZT

/-- The box lies in the `i`-th box of the list, and `f` holds of that box's number. -/
def inZ (a₀ a₁ u₀ u₁ v₀ v₁ : Nat) (f : Nat → Bool) (L : List Zn) : Nat → Bool :=
  @List.rec Zn (fun _ => Nat → Bool) (fun _ => false)
    (fun z _ ih i => @Nat.rec (fun _ => Bool)
      (andB (andB (andB (Nat.ble z.a₀ a₀) (Nat.ble a₁ z.a₁)) (andB (andB (Nat.ble z.u₀ u₀) (Nat.ble u₁ z.u₁)) (andB (Nat.ble z.v₀ v₀) (Nat.ble v₁ z.v₁)))) (f z.M))
      (fun j _ => ih j) i) L

/-- What a strip of the width `d` loses in the middle, in units `2^-60`. -/
def lossZ (d M : Nat) : Nat := cmN (Nat.mul 34270 M) 1000000 (Nat.mul (Nat.mul d d) 16384)

def stripZ (Z : List Zn) (S : Cov_.RT) (i k a₀ a₁ u₀ u₁ v₀ v₁ : Nat) : Bool :=
  andB (andB (Nat.ble k 128) (andB (Nat.ble (Nat.succ a₀) a₁) (Nat.ble (Nat.add (Nat.add (Nat.mul 3 a₁) u₁) v₁) 3145728)))
    (inZ a₀ a₁ u₀ u₁ v₀ v₁ (fun M : Nat => letN (lossZ (Nat.sub a₁ a₀) M) (fun A : Nat =>
      andB (Cov_.hasT S a₀ u₀ u₁ v₀ v₁ (cmN (Nat.mul k k) 4096 A)) (Cov_.hasT S a₁ u₀ u₁ v₀ v₁ (cmN (Nat.mul (Nat.sub 128 k) (Nat.sub 128 k)) 4096 A)))) Z i)

/-- **The check of a box** with the constants `K` (only the leaf `c` uses them), the zones `Z`, the covered boxes `G`, the records in the search tree `S` and the tree of cuts `T`. -/
def covZ (K : LConst) (Z G : List Zn) (S : Cov_.RT) (T : ZT) : Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  @ZT.rec (fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (fun a₀ _ u₀ _ v₀ v₁ => outB a₀ u₀ v₀ v₁)
    (fun i a₀ a₁ u₀ u₁ v₀ v₁ => inZ a₀ a₁ u₀ u₁ v₀ v₁ (fun _ => true) G i)
    (fun i k => stripZ Z S i k)
    (fun k => Cov_.stripQ K S k)
    (fun x _ _ il ir a₀ a₁ u₀ u₁ v₀ v₁ => andB (il a₀ x u₀ u₁ v₀ v₁) (ir x a₁ u₀ u₁ v₀ v₁))
    (fun x _ _ il ir a₀ a₁ u₀ u₁ v₀ v₁ => andB (il a₀ a₁ u₀ x v₀ v₁) (ir a₀ a₁ x u₁ v₀ v₁))
    (fun x _ _ il ir a₀ a₁ u₀ u₁ v₀ v₁ => andB (il a₀ a₁ u₀ u₁ v₀ x) (ir a₀ a₁ u₀ u₁ x v₁)) T

/- ### They are right -/

section right

open Tree_

variable {Φ : ℝ² → ℝ² → ℝ}

theorem inZ_ok {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} {f : ℕ → Bool} : ∀ (L : List Zn) (i : ℕ), inZ a₀ a₁ u₀ u₁ v₀ v₁ f L i = true →
    ∃ z ∈ L, ((z.a₀ ≤ a₀ ∧ a₁ ≤ z.a₁) ∧ (z.u₀ ≤ u₀ ∧ u₁ ≤ z.u₁) ∧ z.v₀ ≤ v₀ ∧ v₁ ≤ z.v₁) ∧ f z.M = true
  | [], _, h => Bool.noConfusion h
  | z :: _, 0, h => by
    obtain ⟨h1, h2⟩ := andB_iff.1 h
    obtain ⟨h3, h4⟩ := andB_iff.1 h1
    obtain ⟨h5, h6⟩ := andB_iff.1 h3
    obtain ⟨h7, h8⟩ := andB_iff.1 h4
    obtain ⟨h9, h10⟩ := andB_iff.1 h7
    obtain ⟨h11, h12⟩ := andB_iff.1 h8
    exact ⟨z, List.mem_cons_self, ⟨⟨ble_iff.1 h5, ble_iff.1 h6⟩, ⟨ble_iff.1 h9, ble_iff.1 h10⟩, ble_iff.1 h11, ble_iff.1 h12⟩, h2⟩
  | _ :: L, i + 1, h => by
    obtain ⟨z, hz, h'⟩ := inZ_ok L i h
    exact ⟨z, List.mem_cons_of_mem _ hz, h'⟩

theorem lossZ_ok (d M : ℕ) : ang d ^ 2 / 8 * ((M : ℝ) / 64) ≤ ((lossZ d M : ℕ) : ℝ) / 2 ^ 60 := by
  have h1 := succ_div (Nat.mul (Nat.mul 34270 M) (Nat.mul (Nat.mul d d) 16384)) 1000000 (by norm_num)
  have e1 : ((Nat.mul (Nat.mul 34270 M) (Nat.mul (Nat.mul d d) 16384) : ℕ) : ℝ) = 34270 * M * ((d : ℝ) * d * 16384) := by
    have e : Nat.mul (Nat.mul 34270 M) (Nat.mul (Nat.mul d d) 16384) = 34270 * M * (d * d * 16384) := rfl
    rw [e]
    push_cast
    ring
  rw [e1] at h1
  have h2 : 34270 * (M : ℝ) * ((d : ℝ) * d * 16384) / 1000000 ≤ ((lossZ d M : ℕ) : ℝ) := by exact_mod_cast h1
  have hp : π ^ 2 ≤ 9.86976 := by nlinarith [Real.pi_lt_d6, Real.pi_pos]
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ h2
  have h0 : (0 : ℝ) ≤ (M : ℝ) * ((d : ℝ) * d) := by positivity
  calc ang d ^ 2 / 8 * ((M : ℝ) / 64) * 2 ^ 60 = π ^ 2 * ((M : ℝ) * ((d : ℝ) * d)) * (16384 / 288) := by
        unfold ang
        ring
    _ ≤ 9.86976 * ((M : ℝ) * ((d : ℝ) * d)) * (16384 / 288) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp h0) (by norm_num)
    _ = 34270 * (M : ℝ) * ((d : ℝ) * d * 16384) / 1000000 := by ring

/-- A smaller box. -/
theorem cov_sub {a₀ a₁ u₀ u₁ v₀ v₁ p₀ p₁ q₀ q₁ r₀ r₁ : ℕ} (h : Cov Φ p₀ p₁ q₀ q₁ r₀ r₁) (h1 : p₀ ≤ a₀ ∧ a₁ ≤ p₁) (h2 : q₀ ≤ u₀ ∧ u₁ ≤ q₁) (h3 : r₀ ≤ v₀ ∧ v₁ ≤ r₁) :
    Cov Φ a₀ a₁ u₀ u₁ v₀ v₁ := by
  have low : ∀ {m n : ℕ} {x : ℝ}, m ≤ n → (n = 0 ∨ ang n < x) → (m = 0 ∨ ang m < x) := by
    intro m n x hmn h
    rcases h with rfl | h
    · exact .inl (Nat.le_zero.1 hmn)
    · exact .inr ((ang_mono hmn).trans_lt h)
  exact fun x y z hm hx hy hyz hzb => h x y z ⟨hm.x1.trans (ang_mono h1.2), hm.y1.trans (ang_mono h2.2), hm.z1.trans (ang_mono h3.2), low h1.1 hm.x0, low h2.1 hm.y0,
    low h3.1 hm.z0⟩ hx hy hyz hzb

theorem stripZ_ok {Z : List Zn} (hZ : ∀ z ∈ Z, z.Ok Φ) {S : Cov_.RT} (hS : Cov_.RAll (fun r : Rec => r.Claim Φ) S) {i k a₀ a₁ u₀ u₁ v₀ v₁ : ℕ}
    (h : stripZ Z S i k a₀ a₁ u₀ u₁ v₀ v₁ = true) : Cov Φ a₀ a₁ u₀ u₁ v₀ v₁ := by
  obtain ⟨h1, h2⟩ := andB_iff.1 h
  obtain ⟨hk, h3⟩ := andB_iff.1 h1
  obtain ⟨h4, h5⟩ := andB_iff.1 h3
  have hk' : k ≤ 128 := ble_iff.1 hk
  have ha : a₀ < a₁ := ble_iff.1 h4
  have hs : 3 * a₁ + u₁ + v₁ ≤ 3 * 2 ^ 20 := by
    have h6 : 3 * a₁ + u₁ + v₁ ≤ 3145728 := ble_iff.1 h5
    omega
  obtain ⟨z, hz, ⟨⟨za0, za1⟩, ⟨zu0, zu1⟩, zv0, zv1⟩, hf⟩ := inZ_ok Z i h2
  simp only [letN_eq] at hf
  obtain ⟨c0, c1⟩ := andB_iff.1 hf
  have r0 := Cov_.hasT_ok hS c0
  have r1 := Cov_.hasT_ok hS c1
  have hs' := ang_mono hs
  rw [ang_add, ang_add, ang_mul, ang_mul, Tree_.ang_full] at hs'
  push_cast at hs'
  intro x y t hm hx hy hyt _
  have hx0 : ang a₀ ≤ x := lower hx hm.x0
  have hy0 : ang u₀ ≤ y := lower hy hm.y0
  have ht0 : ang v₀ ≤ t := lower (hy.trans hyt) hm.z0
  have hx1 : x ≤ ang a₁ := hm.x1
  have hy1 : y ≤ ang u₁ := hm.y1
  have ht1 : t ≤ ang v₁ := hm.z1
  have haa : ang a₀ < ang a₁ := by
    unfold ang
    have : (a₀ : ℝ) < a₁ := by exact_mod_cast ha
    have hp := Real.pi_pos
    gcongr
  have s1 : 3 * ang a₁ + y + t ≤ π / 2 := by linarith
  have k0 : RClaim Φ (ang a₀) y t _ := r0 y t hy0 hy1 ht0 ht1 (by change 3 * ang a₀ + y + t ≤ π / 2; linarith)
  have k1 : RClaim Φ (ang a₁) y t _ := r1 y t hy0 hy1 ht0 ht1 s1
  have key := hZ z hz (ang a₀) (ang a₁) y t _ _ (ang_mono za0) haa (ang_mono za1) ((ang_mono zu0).trans hy0) (hy1.trans (ang_mono zu1)) ((ang_mono zv0).trans ht0)
    (ht1.trans (ang_mono zv1)) s1 k0 k1 x hx0 hx1
  refine RClaim.mono key ?_
  have hL : (ang a₁ - ang a₀) ^ 2 / 8 * ((z.M : ℝ) / 64) ≤ ((lossZ (Nat.sub a₁ a₀) z.M : ℕ) : ℝ) / 2 ^ 60 := by
    have := lossZ_ok (a₁ - a₀) z.M
    rw [ang_sub ha.le] at this
    exact this
  refine Cov_.bend (κ := (k : ℝ) / 64) haa hx0 hx1 (by positivity) hL (le_trans (le_of_eq ?_) (Cov_.cmN_ge _ _)) (le_trans (le_of_eq ?_) (Cov_.cmN_ge _ _))
  · have e : ((Nat.mul k k : ℕ) : ℝ) = (k : ℝ) * k := Nat.cast_mul k k
    rw [e]
    ring
  · have e1 : ((Nat.sub 128 k : ℕ) : ℝ) = 128 - k := by
      have e2 : ((128 - k : ℕ) : ℝ) = ((128 : ℕ) : ℝ) - k := Nat.cast_sub hk'
      rw [Nat.cast_ofNat] at e2
      exact e2
    have e : ((Nat.mul (Nat.sub 128 k) (Nat.sub 128 k) : ℕ) : ℝ) = (128 - k) * (128 - k) := by
      have e3 : ((Nat.mul (Nat.sub 128 k) (Nat.sub 128 k) : ℕ) : ℝ) = ((Nat.sub 128 k : ℕ) : ℝ) * ((Nat.sub 128 k : ℕ) : ℝ) := Nat.cast_mul _ _
      rw [e3, e1]
    rw [e]
    ring

/-- **What `covZ` accepts is covered.** `hc`: S04's strips are right for `Φ`. -/
theorem covZ_ok {K : LConst} {Z G : List Zn} (hZ : ∀ z ∈ Z, z.Ok Φ) (hG : ∀ z ∈ G, z.Known Φ) {S : Cov_.RT} (hS : Cov_.RAll (fun r : Rec => r.Claim Φ) S)
    (hc : ∀ k a₀ a₁ u₀ u₁ v₀ v₁ : ℕ, Cov_.stripQ K S k a₀ a₁ u₀ u₁ v₀ v₁ = true → Cov Φ a₀ a₁ u₀ u₁ v₀ v₁) :
    ∀ (T : ZT) (a₀ a₁ u₀ u₁ v₀ v₁ : ℕ), covZ K Z G S T a₀ a₁ u₀ u₁ v₀ v₁ = true → Cov Φ a₀ a₁ u₀ u₁ v₀ v₁
  | .o, _, _, _, _, _, _, h => Cov_.outB_ok h
  | .g i, a₀, a₁, u₀, u₁, v₀, v₁, h => by
    have h' : inZ a₀ a₁ u₀ u₁ v₀ v₁ (fun _ => true) G i = true := h
    obtain ⟨z, hz, ⟨h1, h2, h3⟩, _⟩ := inZ_ok G i h'
    exact cov_sub (hG z hz) h1 h2 h3
  | .q _ _, _, _, _, _, _, _, h => stripZ_ok hZ hS h
  | .c k, _, _, _, _, _, _, h => hc k _ _ _ _ _ _ h
  | .a x T₁ T₂, _, _, _, _, _, _, h =>
    have h' := andB_iff.1 h
    Cov.a x (covZ_ok hZ hG hS hc T₁ _ _ _ _ _ _ h'.1) (covZ_ok hZ hG hS hc T₂ _ _ _ _ _ _ h'.2)
  | .u x T₁ T₂, _, _, _, _, _, _, h =>
    have h' := andB_iff.1 h
    Cov.u x (covZ_ok hZ hG hS hc T₁ _ _ _ _ _ _ h'.1) (covZ_ok hZ hG hS hc T₂ _ _ _ _ _ _ h'.2)
  | .v x T₁ T₂, _, _, _, _, _, _, h =>
    have h' := andB_iff.1 h
    Cov.v x (covZ_ok hZ hG hS hc T₁ _ _ _ _ _ _ h'.1) (covZ_ok hZ hG hS hc T₂ _ _ _ _ _ _ h'.2)

/- ### For a table -/

variable {ws : List WaveCoef} {C : StepConst} {K : LConst}

/-- **The certificate of a table** from zones, covered boxes and records. -/
theorem sorted_of_covZ (hK : K.Is C) (hC : StepBounds ws C) (hg : Good C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) {Z G : List Zn}
    (hZ : ∀ z ∈ Z, z.Ok (tablePhi ws)) (hG : ∀ z ∈ G, z.Known (tablePhi ws)) {R : List Rec} (hR : ∀ r ∈ R, r.Claim (tablePhi ws)) {T : ZT}
    (h : covZ K Z G (Cov_.insRecs R) T 0 1048576 0 1572864 0 1572864 = true) : SortedCert (tablePhi ws) :=
  have hS := Cov_.insRecs_all R hR
  sortedCert_of_cov (covZ_ok hZ hG hS
    (fun _ _ _ _ _ _ _ h' => Cov_.stripQ_ok hK hC (StepBounds.four_self hC hws) (lineALemma hC hws hg) hS h') T _ _ _ _ _ _ h)

/-- A covered box in the form of the leaf `g`. -/
theorem known_of_cov {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} (h : Cov Φ a₀ a₁ u₀ u₁ v₀ v₁) : Zn.Known Φ ⟨a₀, a₁, u₀, u₁, v₀, v₁, 0⟩ := h

/-- The box at the unit triangle from S04's rays. -/
theorem known_of_raysB (hK : K.Is C) (hC : StepBounds ws C) {R : List Rec} (hR : ∀ r ∈ R, r.Claim (tablePhi ws)) {w : ℕ} (hw : 0 < w) {l : List (ℕ × ℕ)}
    (h : raysB K R w l = true) : Zn.Known (tablePhi ws) ⟨Nat.sub 1048576 w, 1048576, 0, 1572864, 0, 1572864, 0⟩ := cov_of_raysB hK hC hR hw h _ _ _ _ _

/-- The box at the zero shape from S04's seven points. -/
theorem known_of_zeroR (hK : K.Is C) (hC : StepBounds ws C) (hg : Good C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) {R : List Rec}
    (hR : ∀ r ∈ R, r.Claim (tablePhi ws)) {a u v : ℕ} (h : Cov_.zeroR K (Cov_.insRecs R) 0 a 0 u 0 v = true) : Zn.Known (tablePhi ws) ⟨0, a, 0, u, 0, v, 0⟩ :=
  Cov_.zeroR_ok hK hC (StepBounds.four_self hC hws) (lineBLemma hC) (lineALemma hC hws hg) (Cov_.insRecs_all R hR) h

end right

end

end E99Hoop.Slim.W6
