module

public import E99Hoop.Slim.W3.ZeroQ

@[expose] public section

/-!
# The zero shape by rays: the trees and the boxes of the covering

* the test with fractions; in this package the kernel evaluates `zeroN` (`ZeroN.lean`), which implies `zeroB` here;
* `ZT`: a tree of cuts of a face; `coneT` (the face `a = W`), `wallT` (the face `b₂ = V`), each with its meaning;
* **`cov_of_cone`**: the box `[W₀, W] × [0, V']²`, from records at the level `W` and the tiny box or records at a level at most `W₀`;
* **`cov_of_corner`**: the box `[0, W] × [0, V]²`, from the tiny box and the margin 0 on the faces `a = W` and `b₂ = V`.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04

set_option autoImplicit false

namespace E99Hoop.Slim.W3

noncomputable section

/- ### The kernel functions -/

/-- A tree of cuts of a face. The leaves: `o` no sorted shape; `t` the rays start at the tiny box and end where the margin 0 is given; `r k` they start at the tiny box and end at a
record; `q k w` they start at a record of the level `w` and end at a record. -/
inductive ZT where
  | o : ZT
  | t : ZT
  | r (k : ℕ) : ZT
  | q (k w : ℕ) : ZT
  | u (x : ℕ) (a b : ZT) : ZT
  | v (x : ℕ) (a b : ZT) : ZT

/-- The tiny box's margin for the rays that end in `{W} × [u₀, u₁] × [v₀, v₁]`. -/
def fromX (t : Tiny) (W u₀ u₁ v₀ v₁ : ℕ) : ℚ :=
  let c : ℚ := (t.xa : ℚ) / ((W : ℚ) * (t.xv : ℚ))
  inX t ((u₀ : ℚ) * c) ((u₁ : ℚ) * c) ((v₀ : ℚ) * c) ((v₁ : ℚ) * c)

/-- The tiny box's margin for the rays that end in `[x₀, x₁] × [y₀, y₁] × {V}`. -/
def fromZ (t : Tiny) (V x₀ x₁ y₀ y₁ : ℕ) : ℚ :=
  let c : ℚ := (t.xv : ℚ) / ((V : ℚ) * (t.xa : ℚ))
  inZ t ((y₀ : ℚ) / (V : ℚ)) ((y₁ : ℚ) / (V : ℚ)) ((x₀ : ℚ) * c) ((x₁ : ℚ) * c)

/-- The rays into `{W} × [u₀, u₁] × [v₀, v₁]` meet the face `a = xa` of the tiny box. -/
def meetX (t : Tiny) (W u₁ v₁ : ℕ) : Bool := decide (t.xa < W) && decide (u₁ * t.xa ≤ W * t.xv) && decide (v₁ * t.xa ≤ W * t.xv)

/-- **The face `a = W`**: the rays into it have the margin 0 from the level `W₀` on. -/
def coneT (K : K3 ℚ) (S : Cov_.RT) (t : Tiny) (W₀ W : ℕ) : ZT → ℕ → ℕ → ℕ → ℕ → Bool
  | .o, u₀, _, _, v₁ => decide (v₁ < u₀)
  | .t, u₀, u₁, v₀, v₁ => halfZ W W u₀ u₁ v₀ v₁ && meetX t W u₁ v₁ && decide (t.xa ≤ W₀) &&
      decide (4 * lossZ K ((t.xa : ℚ) / (W : ℚ)) W W u₀ u₁ v₀ v₁ * ((t.xa : ℚ) / (W : ℚ)) ≤ fromX t W u₀ u₁ v₀ v₁)
  | .r k, u₀, u₁, v₀, v₁ => halfZ W W u₀ u₁ v₀ v₁ && meetX t W u₁ v₁ && decide (t.xa ≤ W₀) &&
      decide (((k : ℚ) / 64) ^ 2 * lossZ K ((t.xa : ℚ) / (W : ℚ)) W W u₀ u₁ v₀ v₁ * ((t.xa : ℚ) / (W : ℚ)) ≤ fromX t W u₀ u₁ v₀ v₁) &&
      Cov_.hasT S W u₀ u₁ v₀ v₁ (upN ((2 - (k : ℚ) / 64) ^ 2 * lossZ K ((t.xa : ℚ) / (W : ℚ)) W W u₀ u₁ v₀ v₁ * 2 ^ 60))
  | .q k w, u₀, u₁, v₀, v₁ => halfZ W W u₀ u₁ v₀ v₁ && decide (0 < w) && decide (w < W) && decide (w ≤ W₀) &&
      Cov_.hasT S w (u₀ * w / W) (cdN (u₁ * w) W) (v₀ * w / W) (cdN (v₁ * w) W)
        (upN (((k : ℚ) / 64) ^ 2 * lossZ K ((w : ℚ) / (W : ℚ)) W W u₀ u₁ v₀ v₁ * ((w : ℚ) / (W : ℚ)) * 2 ^ 60)) &&
      Cov_.hasT S W u₀ u₁ v₀ v₁ (upN ((2 - (k : ℚ) / 64) ^ 2 * lossZ K ((w : ℚ) / (W : ℚ)) W W u₀ u₁ v₀ v₁ * 2 ^ 60))
  | .u x a b, u₀, u₁, v₀, v₁ => coneT K S t W₀ W a u₀ x v₀ v₁ && coneT K S t W₀ W b x u₁ v₀ v₁
  | .v x a b, u₀, u₁, v₀, v₁ => coneT K S t W₀ W a u₀ u₁ v₀ x && coneT K S t W₀ W b u₀ u₁ x v₁

/-- **The face `b₂ = V`**, cut in `a` (`u`) and in `b₁` (`v`). -/
def wallT (K : K3 ℚ) (t : Tiny) (V : ℕ) : ZT → ℕ → ℕ → ℕ → ℕ → Bool
  | .o, _, _, _, _ => false
  | .t, x₀, x₁, y₀, y₁ => halfZ x₀ x₁ y₀ y₁ V V && decide (t.xv < V) && decide (y₁ ≤ V) && decide (x₁ * t.xv ≤ V * t.xa) &&
      decide (4 * lossZ K ((t.xv : ℚ) / (V : ℚ)) x₀ x₁ y₀ y₁ V V * ((t.xv : ℚ) / (V : ℚ)) ≤ fromZ t V x₀ x₁ y₀ y₁)
  | .r _, _, _, _, _ => false
  | .q _ _, _, _, _, _ => false
  | .u x a b, x₀, x₁, y₀, y₁ => wallT K t V a x₀ x y₀ y₁ && wallT K t V b x x₁ y₀ y₁
  | .v x a b, x₀, x₁, y₀, y₁ => wallT K t V a x₀ x₁ y₀ x && wallT K t V b x₀ x₁ x y₁

/- ### Their meaning -/

/-- All rays that end in a box of the face `a = W`, `b₂ ≤ VV`, have the margin 0 from the part `s₀` on. -/
def RaysX (Φ : ℝ² → ℝ² → ℝ) (s₀ : ℝ) (W VV u₀ u₁ v₀ v₁ : ℕ) : Prop := ∀ Y Z : ℝ, ang u₀ ≤ Y → Y ≤ ang u₁ → ang v₀ ≤ Z → Z ≤ ang v₁ → 0 ≤ Y → Y ≤ Z →
  Z ≤ ang VV → ∀ s : ℝ, s₀ ≤ s → s ≤ 1 → Tree_.RClaim Φ (ang W * s) (Y * s) (Z * s) 0

/-- The same for the face `b₂ = V`. -/
def RaysZ (Φ : ℝ² → ℝ² → ℝ) (s₀ : ℝ) (V x₀ x₁ y₀ y₁ : ℕ) : Prop := ∀ X Y : ℝ, ang x₀ ≤ X → X ≤ ang x₁ → ang y₀ ≤ Y → Y ≤ ang y₁ → 0 ≤ X → 0 ≤ Y → X * s₀ ≤ X →
  (∀ m : ℝ, m = 0 → Tree_.RClaim Φ X Y (ang V) m) → ∀ s : ℝ, s₀ ≤ s → s ≤ 1 → Tree_.RClaim Φ (X * s) (Y * s) (ang V * s) 0

section

variable {ws : List WaveCoef} {C : StepConst} {K : K3 ℚ} {S : Cov_.RT} {t : Tiny}

theorem ratio {a b : ℕ} (ha : 0 < a) (hab : a < b) : (0 : ℚ) < (a : ℚ) / (b : ℚ) ∧ (a : ℚ) / (b : ℚ) < 1 ∧ (((a : ℚ) / (b : ℚ) : ℚ) : ℝ) = (a : ℝ) / (b : ℝ) ∧
    ang b * ((a : ℝ) / (b : ℝ)) = ang a ∧ (0 : ℝ) < (a : ℝ) / (b : ℝ) := by
  have h1 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have h2 : (0 : ℚ) < (b : ℚ) := by exact_mod_cast ha.trans hab
  have h3 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast ha.trans hab
  have h4 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  refine ⟨div_pos h1 h2, (div_lt_one h2).2 (by exact_mod_cast hab), by push_cast; rfl, ?_, div_pos h4 h3⟩
  rw [ang_eq b, ang_eq a]
  field_simp

/-- The margin of the tiny box at the start of a ray into the face `a = W`. -/
theorem fromX_ok (hC : StepBounds ws C) (ht : t.Ok ws C) {W u₀ u₁ v₀ v₁ : ℕ} (hm : meetX t W u₁ v₁ = true) {Y Z : ℝ} (y0 : ang u₀ ≤ Y) (y1 : Y ≤ ang u₁)
    (z0 : ang v₀ ≤ Z) (z1 : Z ≤ ang v₁) : Tree_.RClaim (tablePhi ws) (ang W * ((t.xa : ℝ) / (W : ℝ))) (Y * ((t.xa : ℝ) / (W : ℝ))) (Z * ((t.xa : ℝ) / (W : ℝ)))
      ((fromX t W u₀ u₁ v₀ v₁ : ℚ) : ℝ) := by
  simp only [meetX, Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨⟨h1, h2⟩, h3⟩ := hm
  obtain ⟨-, -, -, e, l0⟩ := ratio ht.xa h1
  have hW : (0 : ℝ) < (W : ℝ) := by exact_mod_cast ht.xa.trans h1
  have hv : (0 : ℝ) < (t.xv : ℝ) := by exact_mod_cast ht.xv
  have h2' : (u₁ : ℝ) * (t.xa : ℝ) ≤ (W : ℝ) * (t.xv : ℝ) := by exact_mod_cast h2
  have h3' : (v₁ : ℝ) * (t.xa : ℝ) ≤ (W : ℝ) * (t.xv : ℝ) := by exact_mod_cast h3
  have key : ∀ n : ℕ, (((n : ℚ) * ((t.xa : ℚ) / ((W : ℚ) * (t.xv : ℚ))) : ℚ) : ℝ) * ang t.xv = ang n * ((t.xa : ℝ) / (W : ℝ)) := fun n => by
    rw [ang_eq t.xv, ang_eq n]
    push_cast
    field_simp
  have top : ∀ n : ℕ, (n : ℝ) * (t.xa : ℝ) ≤ (W : ℝ) * (t.xv : ℝ) → ang n * ((t.xa : ℝ) / (W : ℝ)) ≤ ang t.xv := fun n hn => by
    rw [ang_eq t.xv, ang_eq n, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ang1_pos.le
    rw [← mul_div_assoc, div_le_iff₀ hW]
    linarith
  rw [e, fromX]
  exact inX_ok hC ht (mul_nonneg ((Tree_.ang_nonneg _).trans y0) l0.le) ((mul_le_mul_of_nonneg_right y1 l0.le).trans (top _ h2'))
    (mul_nonneg ((Tree_.ang_nonneg _).trans z0) l0.le) ((mul_le_mul_of_nonneg_right z1 l0.le).trans (top _ h3'))
    (by rw [key]; exact mul_le_mul_of_nonneg_right y0 l0.le) (by rw [key]; exact mul_le_mul_of_nonneg_right y1 l0.le)
    (by rw [key]; exact mul_le_mul_of_nonneg_right z0 l0.le) (by rw [key]; exact mul_le_mul_of_nonneg_right z1 l0.le)

/-- The margin of the tiny box at the start of a ray into the face `b₂ = V`. -/
theorem fromZ_ok (hC : StepBounds ws C) (hG : Good C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) (ht : t.Ok ws C) {V x₀ x₁ y₀ y₁ : ℕ} (h1 : t.xv < V)
    (h2 : y₁ ≤ V) (h3 : x₁ * t.xv ≤ V * t.xa) {X Y : ℝ} (x0 : ang x₀ ≤ X) (x1 : X ≤ ang x₁) (y0 : ang y₀ ≤ Y) (y1 : Y ≤ ang y₁) :
    Tree_.RClaim (tablePhi ws) (X * ((t.xv : ℝ) / (V : ℝ))) (Y * ((t.xv : ℝ) / (V : ℝ))) (ang V * ((t.xv : ℝ) / (V : ℝ)))
      ((fromZ t V x₀ x₁ y₀ y₁ : ℚ) : ℝ) := by
  obtain ⟨-, -, -, e, l0⟩ := ratio ht.xv h1
  have hV : (0 : ℝ) < (V : ℝ) := by exact_mod_cast ht.xv.trans h1
  have ha : (0 : ℝ) < (t.xa : ℝ) := by exact_mod_cast ht.xa
  have h2' : (y₁ : ℝ) ≤ (V : ℝ) := by exact_mod_cast h2
  have h3' : (x₁ : ℝ) * (t.xv : ℝ) ≤ (V : ℝ) * (t.xa : ℝ) := by exact_mod_cast h3
  have k1 : ∀ n : ℕ, (((n : ℚ) / (V : ℚ) : ℚ) : ℝ) * ang t.xv = ang n * ((t.xv : ℝ) / (V : ℝ)) := fun n => by
    rw [ang_eq t.xv, ang_eq n]
    push_cast
    field_simp
  have k2 : ∀ n : ℕ, (((n : ℚ) * ((t.xv : ℚ) / ((V : ℚ) * (t.xa : ℚ))) : ℚ) : ℝ) * ang t.xa = ang n * ((t.xv : ℝ) / (V : ℝ)) := fun n => by
    rw [ang_eq t.xa, ang_eq n]
    push_cast
    field_simp
  have m1 : ang y₁ * ((t.xv : ℝ) / (V : ℝ)) ≤ ang t.xv := by
    rw [ang_eq t.xv, ang_eq y₁, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ang1_pos.le
    rw [← mul_div_assoc, div_le_iff₀ hV]
    nlinarith [Nat.cast_nonneg (α := ℝ) t.xv]
  have m2 : ang x₁ * ((t.xv : ℝ) / (V : ℝ)) ≤ ang t.xa := by
    rw [ang_eq t.xa, ang_eq x₁, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ang1_pos.le
    rw [← mul_div_assoc, div_le_iff₀ hV]
    linarith
  rw [e, fromZ]
  exact inZ_ok hC hG hws ht (mul_nonneg ((Tree_.ang_nonneg _).trans y0) l0.le) ((mul_le_mul_of_nonneg_right y1 l0.le).trans m1)
    (mul_nonneg ((Tree_.ang_nonneg _).trans x0) l0.le) ((mul_le_mul_of_nonneg_right x1 l0.le).trans m2)
    (by rw [k1]; exact mul_le_mul_of_nonneg_right y0 l0.le) (by rw [k1]; exact mul_le_mul_of_nonneg_right y1 l0.le)
    (by rw [k2]; exact mul_le_mul_of_nonneg_right x0 l0.le) (by rw [k2]; exact mul_le_mul_of_nonneg_right x1 l0.le)

theorem ang_room {W V : ℕ} (h : 3 * W + 2 * V ≤ 3 * 2 ^ 20) : 3 * ang W + 2 * ang V ≤ π / 2 := by
  have h1 : 3 * (W : ℝ) + 2 * (V : ℝ) ≤ 3 * 2 ^ 20 := by exact_mod_cast h
  have h2 := mul_le_mul_of_nonneg_left h1 ang1_pos.le
  have h3 : ang 1 * (3 * 2 ^ 20) = π / 2 := by
    rw [ang]
    push_cast
    ring
  rw [ang_eq W, ang_eq V]
  linarith

theorem up60 (q : ℚ) : ((q : ℚ) : ℝ) ≤ ((upN (q * 2 ^ 60) : ℕ) : ℝ) / 2 ^ 60 := by
  have h1 := upN_ge (q * 2 ^ 60)
  push_cast at h1
  rwa [le_div_iff₀ (by positivity)]

theorem coneT_ok (hK : Three ws K.cast) (hC : StepBounds ws C) (hS : Cov_.RAll (fun r : Rec => r.Claim (tablePhi ws)) S) (ht : t.Ok ws C) {W₀ W VV : ℕ}
    (hsum : 3 * W + 2 * VV ≤ 3 * 2 ^ 20) (hg : ∀ Y Z : ℝ, 0 ≤ Y → Y ≤ Z → Z ≤ ang VV → Tree_.RClaim (tablePhi ws) (ang W) Y Z 0) :
    ∀ (T : ZT) (u₀ u₁ v₀ v₁ : ℕ), coneT K S t W₀ W T u₀ u₁ v₀ v₁ = true → RaysX (tablePhi ws) ((W₀ : ℝ) / (W : ℝ)) W VV u₀ u₁ v₀ v₁
  | .o, u₀, u₁, v₀, v₁, h => by
    intro Y Z y0 y1 z0 z1 _ hyz
    simp only [coneT, decide_eq_true_eq] at h
    have := Tree_.ang_lt h
    linarith
  | .t, u₀, u₁, v₀, v₁, h => by
    intro Y Z y0 y1 z0 z1 hy hyz hz s s0 s1
    simp only [coneT, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have h2' := h2
    simp only [meetX, Bool.and_eq_true, decide_eq_true_eq] at h2'
    obtain ⟨l0, l1, el, -, -⟩ := ratio ht.xa h2'.1.1
    have hW : (0 : ℝ) < (W : ℝ) := by exact_mod_cast ht.xa.trans h2'.1.1
    have h3' : (t.xa : ℝ) ≤ (W₀ : ℝ) := by exact_mod_cast h3
    refine zero_num hK (κ := 2) h1 le_rfl le_rfl y0 y1 z0 z1 l0 l1 (m₀ := ((fromX t W u₀ u₁ v₀ v₁ : ℚ) : ℝ)) (m₁ := 0) ?_ ?_ ?_ (hg Y Z hy hyz hz) ?_ s1
    · exact q_le (le_trans (le_of_eq (by ring)) h4)
    · push_cast
      exact le_of_eq (by ring)
    · rw [el]
      exact fromX_ok hC ht h2 y0 y1 z0 z1
    · rw [el]
      exact le_trans (by gcongr) s0
  | .r k, u₀, u₁, v₀, v₁, h => by
    intro Y Z y0 y1 z0 z1 hy hyz hz s s0 s1
    simp only [coneT, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have h2' := h2
    simp only [meetX, Bool.and_eq_true, decide_eq_true_eq] at h2'
    obtain ⟨l0, l1, el, -, -⟩ := ratio ht.xa h2'.1.1
    have hW : (0 : ℝ) < (W : ℝ) := by exact_mod_cast ht.xa.trans h2'.1.1
    have h3' : (t.xa : ℝ) ≤ (W₀ : ℝ) := by exact_mod_cast h3
    have hs := ang_room hsum
    refine zero_num hK (κ := (k : ℚ) / 64) h1 le_rfl le_rfl y0 y1 z0 z1 l0 l1 (m₀ := ((fromX t W u₀ u₁ v₀ v₁ : ℚ) : ℝ)) (q_le h4) (up60 _) ?_
      (Cov_.hasT_ok hS h5 Y Z y0 y1 z0 z1 (by show 3 * ang W + Y + Z ≤ π / 2; linarith)) ?_ s1
    · rw [el]
      exact fromX_ok hC ht h2 y0 y1 z0 z1
    · rw [el]
      exact le_trans (by gcongr) s0
  | .q k w, u₀, u₁, v₀, v₁, h => by
    intro Y Z y0 y1 z0 z1 hy hyz hz s s0 s1
    simp only [coneT, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    obtain ⟨l0, l1, el, ew, l0'⟩ := ratio h2 h3
    have hW : (0 : ℝ) < (W : ℝ) := by exact_mod_cast h2.trans h3
    have h4' : (w : ℝ) ≤ (W₀ : ℝ) := by exact_mod_cast h4
    have hs := ang_room hsum
    have l1' : (w : ℝ) / (W : ℝ) ≤ 1 := (div_le_one hW).2 (by exact_mod_cast h3.le)
    obtain ⟨j1, -⟩ := ang_scale (n := u₀) (w₀ := w) (h2.trans h3)
    obtain ⟨-, j2⟩ := ang_scale (n := u₁) (w₀ := w) (h2.trans h3)
    obtain ⟨j3, -⟩ := ang_scale (n := v₀) (w₀ := w) (h2.trans h3)
    obtain ⟨-, j4⟩ := ang_scale (n := v₁) (w₀ := w) (h2.trans h3)
    refine zero_num hK (κ := (k : ℚ) / 64) h1 le_rfl le_rfl y0 y1 z0 z1 l0 l1 (up60 _) (up60 _) ?_
      (Cov_.hasT_ok hS h6 Y Z y0 y1 z0 z1 (by show 3 * ang W + Y + Z ≤ π / 2; linarith)) ?_ s1
    · rw [el, ew]
      refine Cov_.hasT_ok hS h5 _ _ (j1.trans (mul_le_mul_of_nonneg_right y0 l0'.le)) ((mul_le_mul_of_nonneg_right y1 l0'.le).trans j2)
        (j3.trans (mul_le_mul_of_nonneg_right z0 l0'.le)) ((mul_le_mul_of_nonneg_right z1 l0'.le).trans j4) ?_
      show 3 * ang w + _ + _ ≤ π / 2
      have q1 : Y * ((w : ℝ) / (W : ℝ)) ≤ Y := mul_le_of_le_one_right hy l1'
      have q2 : Z * ((w : ℝ) / (W : ℝ)) ≤ Z := mul_le_of_le_one_right (hy.trans hyz) l1'
      have q3 := Tree_.ang_mono h3.le
      linarith
    · rw [el]
      exact le_trans (by gcongr) s0
  | .u x a b, u₀, u₁, v₀, v₁, h => by
    simp only [coneT, Bool.and_eq_true] at h
    intro Y Z y0 y1 z0 z1 hy hyz hz
    rcases le_total Y (ang x) with hx | hx
    · exact coneT_ok hK hC hS ht hsum hg a _ _ _ _ h.1 Y Z y0 hx z0 z1 hy hyz hz
    · exact coneT_ok hK hC hS ht hsum hg b _ _ _ _ h.2 Y Z hx y1 z0 z1 hy hyz hz
  | .v x a b, u₀, u₁, v₀, v₁, h => by
    simp only [coneT, Bool.and_eq_true] at h
    intro Y Z y0 y1 z0 z1 hy hyz hz
    rcases le_total Z (ang x) with hx | hx
    · exact coneT_ok hK hC hS ht hsum hg a _ _ _ _ h.1 Y Z y0 y1 z0 hx hy hyz hz
    · exact coneT_ok hK hC hS ht hsum hg b _ _ _ _ h.2 Y Z y0 y1 hx z1 hy hyz hz

theorem wallT_ok (hK : Three ws K.cast) (hC : StepBounds ws C) (hG : Good C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) (ht : t.Ok ws C) {V : ℕ} :
    ∀ (T : ZT) (x₀ x₁ y₀ y₁ : ℕ), wallT K t V T x₀ x₁ y₀ y₁ = true → ∀ X Y : ℝ, ang x₀ ≤ X → X ≤ ang x₁ → ang y₀ ≤ Y → Y ≤ ang y₁ →
      Tree_.RClaim (tablePhi ws) X Y (ang V) 0 → ∀ s : ℝ, (t.xv : ℝ) / (V : ℝ) ≤ s → s ≤ 1 → Tree_.RClaim (tablePhi ws) (X * s) (Y * s) (ang V * s) 0
  | .o, _, _, _, _, h => by simp [wallT] at h
  | .r _, _, _, _, _, h => by simp [wallT] at h
  | .q _ _, _, _, _, _, h => by simp [wallT] at h
  | .t, x₀, x₁, y₀, y₁, h => by
    intro X Y i0 i1 j0 j1 hg s s0 s1
    simp only [wallT, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    obtain ⟨l0, l1, el, -, -⟩ := ratio ht.xv h2
    refine zero_num hK (κ := 2) h1 i0 i1 j0 j1 le_rfl le_rfl l0 l1 (m₀ := ((fromZ t V x₀ x₁ y₀ y₁ : ℚ) : ℝ)) (m₁ := 0) ?_ ?_ ?_ hg ?_ s1
    · exact q_le (le_trans (le_of_eq (by ring)) h5)
    · push_cast
      exact le_of_eq (by ring)
    · rw [el]
      exact fromZ_ok hC hG hws ht h2 h3 h4 i0 i1 j0 j1
    · rwa [el]
  | .u x a b, x₀, x₁, y₀, y₁, h => by
    simp only [wallT, Bool.and_eq_true] at h
    intro X Y i0 i1 j0 j1 hg
    rcases le_total X (ang x) with hx | hx
    · exact wallT_ok hK hC hG hws ht a _ _ _ _ h.1 X Y i0 hx j0 j1 hg
    · exact wallT_ok hK hC hG hws ht b _ _ _ _ h.2 X Y hx i1 j0 j1 hg
  | .v x a b, x₀, x₁, y₀, y₁, h => by
    simp only [wallT, Bool.and_eq_true] at h
    intro X Y i0 i1 j0 j1 hg
    rcases le_total Y (ang x) with hx | hx
    · exact wallT_ok hK hC hG hws ht a _ _ _ _ h.1 X Y i0 i1 j0 hx hg
    · exact wallT_ok hK hC hG hws ht b _ _ _ _ h.2 X Y i0 i1 hx j1 hg

/- ### Boxes of the covering -/

/-- The check of the box `[W₀, W] × [0, V']²`. -/
def coneB (K : K3 ℚ) (S : Cov_.RT) (t : Tiny) (W₀ W V' VV : ℕ) (T : ZT) : Bool :=
  decide (0 < W₀) && decide (3 * W + 2 * VV ≤ 3 * 2 ^ 20) && decide (V' * W ≤ VV * W₀) && coneT K S t W₀ W T 0 VV 0 VV

/-- **A box of the covering by rays into its face `a = W`**, when the margin 0 is known on that face up to `b₂ ≤ VV`. -/
theorem cov_of_cone (hK : Three ws K.cast) (hC : StepBounds ws C) (hS : Cov_.RAll (fun r : Rec => r.Claim (tablePhi ws)) S) (ht : t.Ok ws C) {W₀ W V' VV : ℕ} {T : ZT}
    (h : coneB K S t W₀ W V' VV T = true) (hg : ∀ Y Z : ℝ, 0 ≤ Y → Y ≤ Z → Z ≤ ang VV → Tree_.RClaim (tablePhi ws) (ang W) Y Z 0) :
    Cov (tablePhi ws) W₀ W 0 V' 0 V' := by
  simp only [coneB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  have hr := coneT_ok hK hC hS ht h1 hg T _ _ _ _ h3
  intro x y z hm hx hy hyz _
  have x0 : ang W₀ ≤ x := Tree_.lower hx hm.x0
  have x1 : x ≤ ang W := hm.x1
  have z1 : z ≤ ang V' := hm.z1
  have a0 : ang 0 = 0 := by simp [ang]
  have w0 : 0 < ang W₀ := ang_eq W₀ ▸ mul_pos ang1_pos (by exact_mod_cast h0)
  have xp : 0 < x := w0.trans_le x0
  have hW : 0 < ang W := xp.trans_le x1
  have hWn : (0 : ℝ) < (W : ℝ) := by
    rw [ang_eq] at hW
    exact (mul_pos_iff_of_pos_left ang1_pos).1 hW
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = x / ang W := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; exact div_pos xp hW
  have s1 : s ≤ 1 := by rw [hs, div_le_one hW]; exact x1
  have ex : ang W * s = x := by rw [hs]; field_simp
  have ey : y / s * s = y := by field_simp
  have ez : z / s * s = z := by field_simp
  have sl : (W₀ : ℝ) / (W : ℝ) ≤ s := by
    rw [hs, div_le_div_iff₀ hWn hW, ang_eq W]
    have := mul_le_mul_of_nonneg_right x0 hWn.le
    rw [ang_eq W₀] at this
    linarith
  have zz : z / s ≤ ang VV := by
    rw [div_le_iff₀ s0]
    have h2' : (V' : ℝ) * (W : ℝ) ≤ (VV : ℝ) * (W₀ : ℝ) := by exact_mod_cast h2
    have k1 : ang V' * (W : ℝ) ≤ ang VV * (W₀ : ℝ) := by
      rw [ang_eq V', ang_eq VV, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left h2' ang1_pos.le
    have k2 : ang VV * ((W₀ : ℝ) / (W : ℝ)) ≤ ang VV * s := mul_le_mul_of_nonneg_left sl (Tree_.ang_nonneg _)
    refine z1.trans (le_trans ?_ k2)
    rw [← mul_div_assoc, le_div_iff₀ hWn]
    exact k1
  have hy' : 0 ≤ y / s := by positivity
  have hyz' : y / s ≤ z / s := by gcongr
  have := hr (y / s) (z / s) (by rw [a0]; exact hy') (hyz'.trans zz) (by rw [a0]; exact hy'.trans hyz') zz hy' hyz' zz s sl s1
  rwa [ex, ey, ez] at this

/-- The check of the box `[0, W] × [0, V]²`: the two faces of its border. -/
def cornerB (K : K3 ℚ) (S : Cov_.RT) (t : Tiny) (W V : ℕ) (T₁ T₂ : ZT) : Bool :=
  decide (t.xa < W) && decide (t.xv < V) && decide (W * t.xv = V * t.xa) && decide (W + V ≤ 2 ^ 20) && coneT K S t t.xa W T₁ 0 V 0 V && wallT K t V T₂ 0 W 0 V

/-- **The box at the shape `(1, 1, √3)`** from the seven points of the tiny box and the margin 0 on its two outer faces `a = W` and `b₂ = V`. -/
theorem cov_of_corner (hK : Three ws K.cast) (hC : StepBounds ws C) (hG : Good C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4)
    (hS : Cov_.RAll (fun r : Rec => r.Claim (tablePhi ws)) S) (ht : t.Ok ws C) {W V : ℕ} {T₁ T₂ : ZT} (h : cornerB K S t W V T₁ T₂ = true)
    (g1 : ∀ Y Z : ℝ, 0 ≤ Y → Y ≤ Z → Z ≤ ang V → Tree_.RClaim (tablePhi ws) (ang W) Y Z 0)
    (g2 : ∀ X Y : ℝ, 0 ≤ X → X ≤ ang W → 0 ≤ Y → Y ≤ ang V → Tree_.RClaim (tablePhi ws) X Y (ang V) 0) : Cov (tablePhi ws) 0 W 0 V 0 V := by
  simp only [cornerB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have a0 : ang 0 = 0 := by simp [ang]
  replace h4 : 3 * W + 2 * V ≤ 3 * 2 ^ 20 := by omega
  have hs := ang_room h4
  have hWn : (0 : ℝ) < (W : ℝ) := by exact_mod_cast ht.xa.trans h1
  have hVn : (0 : ℝ) < (V : ℝ) := by exact_mod_cast ht.xv.trans h2
  have h3' : (W : ℝ) * (t.xv : ℝ) = (V : ℝ) * (t.xa : ℝ) := by exact_mod_cast h3
  have pW : 0 < ang W := ang_eq W ▸ mul_pos ang1_pos hWn
  have pV : 0 < ang V := ang_eq V ▸ mul_pos ang1_pos hVn
  have r1 := coneT_ok hK hC hS ht h4 g1 T₁ _ _ _ _ h5
  have r2 := wallT_ok hK hC hG hws ht T₂ _ _ _ _ h6
  intro x y z hm hx hy hyz hzb
  have x1 : x ≤ ang W := hm.x1
  have z1 : z ≤ ang V := hm.z1
  have hz : 0 ≤ z := hy.trans hyz
  by_cases hin : x ≤ ang t.xa ∧ z ≤ ang t.xv
  · exact ht.cov x y z ⟨hin.1, hyz.trans hin.2, hin.2, .inl rfl, .inl rfl, .inl rfl⟩ hx hy hyz hzb
  have pr : ang t.xa * ang V = ang W * ang t.xv := by
    rw [ang_eq t.xa, ang_eq V, ang_eq W, ang_eq t.xv]
    linear_combination (-(ang 1) ^ 2) * h3'
  rcases le_total (z * ang W) (x * ang V) with hc | hc
  · -- the ray leaves the box through the face `a = W`
    have xa : ang t.xa < x := by
      by_contra hn
      push_neg at hn
      refine hin ⟨hn, ?_⟩
      have k1 : z * ang W ≤ ang t.xv * ang W := by
        refine hc.trans (le_trans (mul_le_mul_of_nonneg_right hn pV.le) (le_of_eq ?_))
        rw [pr]
        ring
      exact le_of_mul_le_mul_right k1 pW
    have xp : 0 < x := (Tree_.ang_nonneg _).trans_lt xa
    obtain ⟨s, hs'⟩ : ∃ s : ℝ, s = x / ang W := ⟨_, rfl⟩
    have s0 : 0 < s := by rw [hs']; exact div_pos xp pW
    have s1 : s ≤ 1 := by rw [hs', div_le_one pW]; exact x1
    have ex : ang W * s = x := by rw [hs']; field_simp
    have ey : y / s * s = y := by field_simp
    have ez : z / s * s = z := by field_simp
    have sl : (t.xa : ℝ) / (W : ℝ) ≤ s := by
      rw [hs', div_le_div_iff₀ hWn pW, ang_eq W]
      have := mul_le_mul_of_nonneg_right xa.le hWn.le
      rw [ang_eq t.xa] at this
      linarith
    have zz : z / s ≤ ang V := by
      rw [div_le_iff₀ s0, hs', ← mul_div_assoc, le_div_iff₀ pW]
      linarith
    have hy' : 0 ≤ y / s := by positivity
    have hyz' : y / s ≤ z / s := by gcongr
    have := r1 (y / s) (z / s) (by rw [a0]; exact hy') (hyz'.trans zz) (by rw [a0]; exact hy'.trans hyz') zz hy' hyz' zz s sl s1
    rwa [ex, ey, ez] at this
  · -- through the face `b₂ = V`
    have za : ang t.xv < z := by
      by_contra hn
      push_neg at hn
      refine hin ⟨?_, hn⟩
      have k1 : x * ang V ≤ ang t.xa * ang V := by
        refine hc.trans (le_trans (mul_le_mul_of_nonneg_right hn pW.le) (le_of_eq ?_))
        rw [pr]
        ring
      exact le_of_mul_le_mul_right k1 pV
    have zp : 0 < z := (Tree_.ang_nonneg _).trans_lt za
    obtain ⟨s, hs'⟩ : ∃ s : ℝ, s = z / ang V := ⟨_, rfl⟩
    have s0 : 0 < s := by rw [hs']; exact div_pos zp pV
    have s1 : s ≤ 1 := by rw [hs', div_le_one pV]; exact z1
    have ez : ang V * s = z := by rw [hs']; field_simp
    have ey : y / s * s = y := by field_simp
    have ex : x / s * s = x := by field_simp
    have sl : (t.xv : ℝ) / (V : ℝ) ≤ s := by
      rw [hs', div_le_div_iff₀ hVn pV, ang_eq V]
      have := mul_le_mul_of_nonneg_right za.le hVn.le
      rw [ang_eq t.xv] at this
      linarith
    have xx : x / s ≤ ang W := by
      rw [div_le_iff₀ s0, hs', ← mul_div_assoc, le_div_iff₀ pV]
      linarith
    have yy : y / s ≤ ang V := by
      rw [div_le_iff₀ s0, ez]
      exact hyz
    have hy' : 0 ≤ y / s := by positivity
    have hx' : 0 ≤ x / s := by positivity
    have := r2 (x / s) (y / s) (by rw [a0]; exact hx') xx (by rw [a0]; exact hy') yy (g2 _ _ hx' xx hy' yy) s sl s1
    rwa [ex, ey, ez] at this

/- ### The margin 0 on the two outer faces, by S04's strips -/

/-- A strip `[a₀, a₁] × [0, u₁] × [v₀, v₁]` with its weight. -/
structure Strip where
  a₀ : ℕ
  a₁ : ℕ
  u₁ : ℕ
  v₀ : ℕ
  v₁ : ℕ
  k : ℕ

def Strip.B (KL : LConst) (S : Cov_.RT) (s : Strip) : Bool := Cov_.stripQ KL S s.k s.a₀ s.a₁ 0 s.u₁ s.v₀ s.v₁

/-- The strips cover the face `a = W`, from `b₂ = v` to `b₂ = V`. -/
def faceA (KL : LConst) (S : Cov_.RT) (W V : ℕ) : ℕ → List Strip → Bool
  | v, [] => decide (V ≤ v)
  | v, s :: l => s.B KL S && decide (s.a₀ < W) && decide (W ≤ s.a₁) && decide (s.v₀ ≤ v) && decide (min s.v₁ V ≤ s.u₁) && faceA KL S W V s.v₁ l

/-- The strips cover the face `b₂ = V`, from `a = x` to `a = W`. -/
def faceV (KL : LConst) (S : Cov_.RT) (W V : ℕ) : ℕ → List Strip → Bool
  | x, [] => decide (W ≤ x)
  | x, s :: l => s.B KL S && decide (s.v₀ < V) && decide (V ≤ s.v₁) && decide (s.a₀ ≤ x) && decide (V ≤ s.u₁) && faceV KL S W V s.a₁ l

section faces

variable {KL : LConst} (hKL : KL.Is C) (hC : StepBounds ws C) (hG : Good C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4)
  (hS : Cov_.RAll (fun r : Rec => r.Claim (tablePhi ws)) S)

include hKL hC hG hws hS

theorem Strip.ok {s : Strip} (h : s.B KL S = true) : Cov (tablePhi ws) s.a₀ s.a₁ 0 s.u₁ s.v₀ s.v₁ :=
  Cov_.stripQ_ok hKL hC (StepBounds.four_self hC hws) (lineALemma hC hws hG) hS h

theorem faceA_ok {W V : ℕ} (hV : 0 < V) (hr : 3 * ang W + 3 * ang V ≤ π / 2) : ∀ (l : List Strip) (v : ℕ), faceA KL S W V v l = true → ∀ Y Z : ℝ, 0 ≤ Y → Y ≤ Z →
    Z ≤ ang V → (v = 0 ∨ ang v < Z) → Tree_.RClaim (tablePhi ws) (ang W) Y Z 0
  | [], v, h => by
    intro Y Z y0 yz zV hv
    simp only [faceA, decide_eq_true_eq] at h
    have hVv := Tree_.ang_mono h
    rcases hv with rfl | hv
    · omega
    · linarith
  | s :: l, v, h => by
    intro Y Z y0 yz zV hv
    simp only [faceA, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    rcases le_or_gt Z (ang s.v₁) with hz | hz
    · have hc := Strip.ok hKL hC hG hws hS h1
      refine hc (ang W) Y Z ⟨Tree_.ang_mono h3, yz.trans ?_, hz, .inr (Tree_.ang_lt h2), .inl rfl, ?_⟩ (Tree_.ang_nonneg _) y0 yz (by linarith)
      · rcases le_total s.v₁ V with hv1 | hv1
        · exact hz.trans (Tree_.ang_mono (by rwa [min_eq_left hv1] at h5))
        · exact zV.trans (Tree_.ang_mono (by rwa [min_eq_right hv1] at h5))
      · rcases hv with rfl | hv
        · exact .inl (Nat.le_zero.1 h4)
        · exact .inr ((Tree_.ang_mono h4).trans_lt hv)
    · exact faceA_ok hV hr l s.v₁ h6 Y Z y0 yz zV (.inr hz)

theorem faceV_ok {W V : ℕ} (hW : 0 < W) (hr : 3 * ang W + 3 * ang V ≤ π / 2) : ∀ (l : List Strip) (x : ℕ), faceV KL S W V x l = true → ∀ X Y : ℝ, 0 ≤ X → X ≤ ang W →
    0 ≤ Y → Y ≤ ang V → (x = 0 ∨ ang x < X) → Tree_.RClaim (tablePhi ws) X Y (ang V) 0
  | [], x, h => by
    intro X Y x0 xW y0 yV hx
    simp only [faceV, decide_eq_true_eq] at h
    have hWx := Tree_.ang_mono h
    rcases hx with rfl | hx
    · omega
    · linarith
  | s :: l, x, h => by
    intro X Y x0 xW y0 yV hx
    simp only [faceV, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    rcases le_or_gt X (ang s.a₁) with hz | hz
    · have hc := Strip.ok hKL hC hG hws hS h1
      refine hc X Y (ang V) ⟨hz, yV.trans (Tree_.ang_mono h5), Tree_.ang_mono h3, ?_, .inl rfl, .inr (Tree_.ang_lt h2)⟩ x0 y0 yV (by linarith)
      rcases hx with rfl | hx
      · exact .inl (Nat.le_zero.1 h4)
      · exact .inr ((Tree_.ang_mono h4).trans_lt hx)
    · exact faceV_ok hW hr l s.a₁ h6 X Y x0 xW y0 yV (.inr hz)

end faces

/-- The check of the corner box from records alone: the tiny box, the two faces of the border, the rays. -/
def zeroB (KL : LConst) (K : K3 ℚ) (S : Cov_.RT) (t : Tiny) (W V : ℕ) (T₁ T₂ : ZT) (l₁ l₂ : List Strip) : Bool :=
  t.B KL S && cornerB K S t W V T₁ T₂ && faceA KL S W V 0 l₁ && faceV KL S W V 0 l₂

/-- **The box `[0, W] × [0, V]²` at the shape `(1, 1, √3)` from records.** -/
theorem cov_of_zeroB (hK : Three ws K.cast) {KL : LConst} (hKL : KL.Is C) (hC : StepBounds ws C) (hG : Good C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4)
    {R : List Rec} (hR : ∀ r ∈ R, r.Claim (tablePhi ws)) {W V : ℕ} {T₁ T₂ : ZT} {l₁ l₂ : List Strip} (h : zeroB KL K (Cov_.insRecs R) t W V T₁ T₂ l₁ l₂ = true) :
    Cov (tablePhi ws) 0 W 0 V 0 V := by
  simp only [zeroB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hS := Cov_.insRecs_all R hR
  have ht := Tiny.ok hKL hC hG hws hS h1
  have h2' := h2
  simp only [cornerB, Bool.and_eq_true, decide_eq_true_eq] at h2'
  obtain ⟨⟨⟨⟨⟨i1, i2⟩, -⟩, i4⟩, -⟩, -⟩ := h2'
  have hr : 3 * ang W + 3 * ang V ≤ π / 2 := by
    have h5 := Tree_.ang_mono i4
    rw [Tree_.ang_add, show (2 : ℕ) ^ 20 = 1048576 by norm_num, ang_30] at h5
    linarith
  exact cov_of_corner hK hC hG hws hS ht h2 (fun Y Z y0 yz zV => faceA_ok hKL hC hG hws hS (ht.xv.trans i2) hr l₁ 0 h3 Y Z y0 yz zV (.inl rfl))
    (fun X Y x0 xW y0 yV => faceV_ok hKL hC hG hws hS (ht.xa.trans i1) hr l₂ 0 h4 X Y x0 xW y0 yV (.inl rfl))

end

end

end E99Hoop.Slim.W3
