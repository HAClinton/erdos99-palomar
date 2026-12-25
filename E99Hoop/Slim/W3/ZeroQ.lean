module

public import E99Hoop.Slim.W3.RayZero
public import E99Hoop.Slim.W3.RayQ

@[expose] public section

/-!
# The zero shape by rays: the test with fractions

In this package the kernel evaluates `zeroN` (`ZeroN.lean`), the same test with whole numbers; if it passes, then `zeroB` of `ZeroCov.lean` does.

* `Tiny`: the box `[0, xa] × [0, xv]²` with the margins at its seven other corners and its losses; `Tiny.B`, `Tiny.Ok`; `inX`, `inZ`: the least margin on a part of its faces;
* `coneT`: a tree of cuts of the face `a = W`; the leaves: `t` from the tiny box to a border where the margin 0 is given, `r k` from the tiny box to a record, `q k w` from a record
  at the level `w`; `wallT`: the face `b₂ = V`;
* **`cov_of_cone`**: a box `[W₀, W] × [0, V']²`; **`cov_of_corner`**: the box `[0, W] × [0, V]²` from the margin 0 on its border.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Sound.Tree_ E99Hoop.Slim.S04

set_option autoImplicit false

namespace E99Hoop.Slim.W3

noncomputable section

/- ### Casts -/

theorem shortZ_cast (S D b : ℚ) : (shortZ S D b).cast = shortZ (S : ℝ) (D : ℝ) (b : ℝ) := by
  rw [shortZ, mkSB_cast, shortZ]
  push_cast
  rfl

theorem farZ_cast (S D t l : ℚ) : (farZ S D t l).cast = farZ (S : ℝ) (D : ℝ) (t : ℝ) (l : ℝ) := by
  rw [farZ, mkSB_cast, farZ]
  push_cast
  rfl

theorem shortZ_U (S D b : ℚ) : (((shortZ S D b).U : ℚ) : ℝ) = (shortZ (S : ℝ) (D : ℝ) (b : ℝ)).U := congrArg SB.U (shortZ_cast S D b)
theorem farZ_U (S D t l : ℚ) : (((farZ S D t l).U : ℚ) : ℝ) = (farZ (S : ℝ) (D : ℝ) (t : ℝ) (l : ℝ)).U := congrArg SB.U (farZ_cast S D t l)

theorem sZ_cast (D b : ℚ) : (sZ D b).cast = sZ (D : ℝ) (b : ℝ) := by
  have h := shortZ_U 1 D b
  rw [Rat.cast_one] at h
  rw [sZ, shortZ_cast, slow_cast, h, sZ]
  push_cast
  rfl

theorem fZ_cast (D t l : ℚ) : (fZ D t l).cast = fZ (D : ℝ) (t : ℝ) (l : ℝ) := by
  have h := farZ_U 1 D t l
  rw [Rat.cast_one] at h
  rw [fZ, farZ_cast, slow_cast, h, fZ]
  push_cast
  rfl

theorem rnZ_cast (θ x₀ x₁ y₀ y₁ z₀ z₁ : ℚ) :
    (rnZ θ x₀ x₁ y₀ y₁ z₀ z₁).cast = rnZ (θ : ℝ) (x₀ : ℝ) (x₁ : ℝ) (y₀ : ℝ) (y₁ : ℝ) (z₀ : ℝ) (z₁ : ℝ) := by
  simp only [rnZ, RN.cast, sZ_cast, fZ_cast]
  push_cast
  rfl

theorem seg_cast (m₀ m₁ L t₀ t₁ : ℚ) : ((seg m₀ m₁ L t₀ t₁ : ℚ) : ℝ) = seg (m₀ : ℝ) (m₁ : ℝ) (L : ℝ) (t₀ : ℝ) (t₁ : ℝ) := by
  simp only [seg]
  push_cast
  rfl

/- ### One box of rays -/

/-- `(1 - l)²/24` of the bound of the third derivative over the rays into a box. -/
def lossZ (K : K3 ℚ) (l : ℚ) (x₀ x₁ y₀ y₁ z₀ z₁ : ℕ) : ℚ :=
  (1 - l) ^ 2 / 24 * rayP K (rnZ θq (x₀ : ℚ) (x₁ : ℚ) (y₀ : ℚ) (y₁ : ℚ) (z₀ : ℚ) (z₁ : ℚ))

/-- The box is small and the half lengths stay below 1. -/
def halfZ (x₀ x₁ y₀ y₁ z₀ z₁ : ℕ) : Bool :=
  decide (θq * (x₁ : ℚ) ≤ 1 / 20) && decide (θq * (y₁ : ℚ) ≤ 1 / 20) && decide (θq * (z₁ : ℚ) ≤ 1 / 20) &&
    decide ((shortZ 1 (θq * (x₁ : ℚ)) (θq * (y₁ : ℚ))).U < 1) && decide ((shortZ 1 (θq * (x₁ : ℚ)) (θq * (z₁ : ℚ))).U < 1) &&
    decide ((farZ 1 (θq * (x₁ : ℚ)) (θq * ((y₁ : ℚ) + (z₁ : ℚ)))
      (θq * max |(y₀ : ℚ) + (z₀ : ℚ) - (x₁ : ℚ)| |(y₁ : ℚ) + (z₁ : ℚ) - (x₀ : ℚ)|)).U < 1)

theorem q_le {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
theorem q_lt {a b : ℚ} (h : a < b) : (a : ℝ) < (b : ℝ) := by exact_mod_cast h

section

variable {ws : List WaveCoef} {K : K3 ℚ} {S : Cov_.RT}

theorem zero_num (hK : Three ws K.cast) {x₀ x₁ y₀ y₁ z₀ z₁ : ℕ} (h : halfZ x₀ x₁ y₀ y₁ z₀ z₁ = true) {l κ : ℚ} {m₀ m₁ X Y Z : ℝ} (i0 : ang x₀ ≤ X)
    (i1 : X ≤ ang x₁) (j0 : ang y₀ ≤ Y) (j1 : Y ≤ ang y₁) (k0 : ang z₀ ≤ Z) (k1 : Z ≤ ang z₁) (l0 : 0 < l) (l1 : l < 1)
    (e0 : ((κ ^ 2 * lossZ K l x₀ x₁ y₀ y₁ z₀ z₁ * l : ℚ) : ℝ) ≤ m₀) (e1 : (((2 - κ) ^ 2 * lossZ K l x₀ x₁ y₀ y₁ z₀ z₁ : ℚ) : ℝ) ≤ m₁)
    (c0 : RClaim (tablePhi ws) (X * (l : ℝ)) (Y * (l : ℝ)) (Z * (l : ℝ)) m₀) (c1 : RClaim (tablePhi ws) X Y Z m₁) {s : ℝ} (s0 : (l : ℝ) ≤ s) (s1 : s ≤ 1) :
    RClaim (tablePhi ws) (X * s) (Y * s) (Z * s) 0 := by
  simp only [halfZ, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := h
  have f1 := q_le g1
  have f2 := q_le g2
  have f3 := q_le g3
  have f4 := q_lt g4
  have f5 := q_lt g5
  have f6 := q_lt g6
  rw [shortZ_U] at f4 f5
  rw [farZ_U] at f6
  push_cast at f1 f2 f3 f4 f5 f6
  have eL : ((lossZ K l x₀ x₁ y₀ y₁ z₀ z₁ : ℚ) : ℝ) =
      (1 - (l : ℝ)) ^ 2 / 24 * rayP K.cast (rnZ ((θq : ℚ) : ℝ) (x₀ : ℝ) (x₁ : ℝ) (y₀ : ℝ) (y₁ : ℝ) (z₀ : ℝ) (z₁ : ℝ)) := by
    rw [lossZ]
    push_cast [rayP_cast, rnZ_cast]
    rfl
  push_cast at e0 e1
  exact zero_box hK (κ := (κ : ℝ)) ang1_pos ang1_le (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by rwa [← ang_eq]) (by rwa [← ang_eq])
    (by rwa [← ang_eq]) (by rwa [← ang_eq]) (by rwa [← ang_eq]) (by rwa [← ang_eq]) f1 f2 f3 f4 f5 f6 (by exact_mod_cast l0) (by exact_mod_cast l1) eL.symm.le e0 e1
    c0 c1 s0 s1

/- ### The tiny box -/

/-- The box `[0, xa] × [0, xv]²`: the margins at its corners (first index `a`, then `b₁`, `b₂`) and its losses, in units of `2^-60`. -/
structure Tiny where
  xa : ℕ
  xv : ℕ
  m001 : ℕ
  m010 : ℕ
  m011 : ℕ
  m100 : ℕ
  m101 : ℕ
  m110 : ℕ
  m111 : ℕ
  A : ℕ
  U : ℕ
  V : ℕ

/-- The check of the tiny box: S04's covering of it, its losses and its corners. -/
def Tiny.B (KL : LConst) (S : Cov_.RT) (t : Tiny) : Bool :=
  decide (0 < t.xa) && decide (0 < t.xv) && Cov_.zeroR KL S 0 t.xa 0 t.xv 0 t.xv &&
    withLoss KL 0 t.xa 0 t.xv 0 t.xv (fun A U V : ℕ => decide (A ≤ t.A) && decide (U ≤ t.U) && decide (V ≤ t.V)) &&
    Cov_.hasT S 0 0 0 t.xv t.xv t.m001 && Cov_.hasT S 0 t.xv t.xv 0 0 t.m010 && Cov_.hasT S 0 t.xv t.xv t.xv t.xv t.m011 &&
    Cov_.hasT S t.xa 0 0 0 0 t.m100 && Cov_.hasT S t.xa 0 0 t.xv t.xv t.m101 && Cov_.hasT S t.xa t.xv t.xv 0 0 t.m110 && Cov_.hasT S t.xa t.xv t.xv t.xv t.xv t.m111

/-- What the check gives. -/
structure Tiny.Ok (ws : List WaveCoef) (C : StepConst) (t : Tiny) : Prop where
  xa : 0 < t.xa
  xv : 0 < t.xv
  cov : Cov (tablePhi ws) 0 t.xa 0 t.xv 0 t.xv
  sum : 3 * ang t.xa + (ang t.xv + ang t.xv) ≤ π / 2
  v3 : ang t.xv < π / 3
  A : ang t.xa ^ 2 / 8 * boundA C (π / 6) (π / 6 + ang t.xa) (ang t.xv) (ang t.xv) 0 (ang t.xv + ang t.xv) ≤ (t.A : ℝ) / 2 ^ 60
  U0 : ang t.xv ^ 2 / 8 * boundB C (circR (π / 6 + 0)) ≤ (t.U : ℝ) / 2 ^ 60
  U1 : ang t.xv ^ 2 / 8 * boundB C (circR (π / 6 + ang t.xa)) ≤ (t.U : ℝ) / 2 ^ 60
  V1 : ang t.xv ^ 2 / 8 * boundB C (circR (π / 6 + ang t.xa)) ≤ (t.V : ℝ) / 2 ^ 60
  c001 : RClaim (tablePhi ws) 0 0 (ang t.xv) ((t.m001 : ℝ) / 2 ^ 60)
  c011 : RClaim (tablePhi ws) 0 (ang t.xv) (ang t.xv) ((t.m011 : ℝ) / 2 ^ 60)
  c100 : RClaim (tablePhi ws) (ang t.xa) 0 0 ((t.m100 : ℝ) / 2 ^ 60)
  c101 : RClaim (tablePhi ws) (ang t.xa) 0 (ang t.xv) ((t.m101 : ℝ) / 2 ^ 60)
  c110 : RClaim (tablePhi ws) (ang t.xa) (ang t.xv) 0 ((t.m110 : ℝ) / 2 ^ 60)
  c111 : RClaim (tablePhi ws) (ang t.xa) (ang t.xv) (ang t.xv) ((t.m111 : ℝ) / 2 ^ 60)

theorem Tiny.ok {C : StepConst} {KL : LConst} (hKL : KL.Is C) (hC : StepBounds ws C) (hG : Good C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4)
    (hS : Cov_.RAll (fun r : Rec => r.Claim (tablePhi ws)) S) {t : Tiny} (h : t.B KL S = true) : t.Ok ws C := by
  simp only [Tiny.B, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, c001⟩, -⟩, c011⟩, c100⟩, c101⟩, c110⟩, c111⟩ := h
  obtain ⟨hin, A, U, V, hf, hA, hU, hV⟩ := withLoss_ok hKL h4
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨fA, fU⟩, fV⟩ := hf
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := inside_real hin
  have a0 : ang 0 = 0 := by simp [ang]
  simp only [a0] at w1 w2 w3 w4 w5 w6
  have up : ∀ {m n : ℕ} {x : ℝ}, x ≤ (m : ℝ) / 2 ^ 60 → m ≤ n → x ≤ (n : ℝ) / 2 ^ 60 := fun {m n x} i1 i2 => by
    have i3 : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast i2
    exact i1.trans (by gcongr)
  have pt : ∀ {a u v m : ℕ}, Cov_.hasT S a u u v v m = true → 3 * ang a + ang u + ang v ≤ π / 2 → RClaim (tablePhi ws) (ang a) (ang u) (ang v) ((m : ℝ) / 2 ^ 60) :=
    fun {a u v m} i1 i2 => Cov_.hasT_ok hS i1 (ang u) (ang v) le_rfl le_rfl le_rfl le_rfl i2
  have f0 : boundB C (circR (π / 6 + ang 0)) ≤ Box.faceB C ⟨0, t.xa, 0, t.xv, 0, t.xv⟩ := le_max_left _ _
  have f1 : boundB C (circR (π / 6 + ang t.xa)) ≤ Box.faceB C ⟨0, t.xa, 0, t.xv, 0, t.xv⟩ := le_max_right _ _
  have hU' := up hU fU
  have hV' := up hV fV
  have hA' := up hA fA
  rw [Box.lossU] at hU'
  rw [Box.lossV] at hV'
  rw [Box.lossA] at hA'
  simp only [Nat.sub_zero, a0, add_zero] at hU' hV' hA' f0
  have g : ∀ {b F x : ℝ}, b ≤ F → ang t.xv ^ 2 / 8 * F ≤ x → ang t.xv ^ 2 / 8 * b ≤ x := fun {b F x} i1 i2 =>
    (mul_le_mul_of_nonneg_left i1 (by positivity)).trans i2
  refine ⟨h1, h2, Cov_.zeroR_ok hKL hC (StepBounds.four_self hC hws) (lineBLemma hC) (lineALemma hC hws hG) hS h3, by linarith, by linarith, hA', ?_, g f1 hU', g f1 hV', ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [add_zero]
    exact g f0 hU'
  · simpa only [a0] using pt c001 (by rw [a0]; linarith)
  · simpa only [a0] using pt c011 (by rw [a0]; linarith)
  · simpa only [a0] using pt c100 (by rw [a0]; linarith)
  · simpa only [a0] using pt c101 (by rw [a0]; linarith)
  · simpa only [a0] using pt c110 (by rw [a0]; linarith)
  · exact pt c111 (by linarith)

/-- The least margin on the face `a = xa` over `b₁ ∈ xv·[t₀, t₁]`, `b₂ ∈ xv·[r₀, r₁]`. -/
def inX (t : Tiny) (t₀ t₁ r₀ r₁ : ℚ) : ℚ :=
  seg (seg ((t.m100 : ℚ) / 2 ^ 60) ((t.m110 : ℚ) / 2 ^ 60) ((t.U : ℚ) / 2 ^ 60) t₀ t₁) (seg ((t.m101 : ℚ) / 2 ^ 60) ((t.m111 : ℚ) / 2 ^ 60) ((t.U : ℚ) / 2 ^ 60) t₀ t₁)
    ((t.V : ℚ) / 2 ^ 60) r₀ r₁

/-- The least margin on the face `b₂ = xv` over `b₁ ∈ xv·[t₀, t₁]`, `a ∈ xa·[r₀, r₁]`. -/
def inZ (t : Tiny) (t₀ t₁ r₀ r₁ : ℚ) : ℚ :=
  seg (seg ((t.m001 : ℚ) / 2 ^ 60) ((t.m011 : ℚ) / 2 ^ 60) ((t.U : ℚ) / 2 ^ 60) t₀ t₁) (seg ((t.m101 : ℚ) / 2 ^ 60) ((t.m111 : ℚ) / 2 ^ 60) ((t.U : ℚ) / 2 ^ 60) t₀ t₁)
    ((t.A : ℚ) / 2 ^ 60) r₀ r₁

theorem inX_ok {C : StepConst} (hC : StepBounds ws C) {t : Tiny} (ht : t.Ok ws C) {t₀ t₁ r₀ r₁ : ℚ} {y z : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ ang t.xv) (z0 : 0 ≤ z)
    (z1 : z ≤ ang t.xv) (a0 : (t₀ : ℝ) * ang t.xv ≤ y) (a1 : y ≤ (t₁ : ℝ) * ang t.xv) (b0 : (r₀ : ℝ) * ang t.xv ≤ z) (b1 : z ≤ (r₁ : ℝ) * ang t.xv) :
    RClaim (tablePhi ws) (ang t.xa) y z ((inX t t₀ t₁ r₀ r₁ : ℚ) : ℝ) := by
  have p1 := Tree_.ang_nonneg t.xa
  have p2 : 0 < ang t.xv := ang_eq t.xv ▸ mul_pos ang1_pos (by exact_mod_cast ht.xv)
  have s := ht.sum
  rw [inX, seg_cast, seg_cast, seg_cast]
  push_cast
  exact segV hC (lineBLemma hC) p1 p2 y0 (by linarith) ht.V1 (segU hC (lineBLemma hC) p1 p2 le_rfl (by linarith) ht.U1 ht.c100 ht.c110 a0 a1 y0 y1)
    (segU hC (lineBLemma hC) p1 p2 p2.le (by linarith) ht.U1 ht.c101 ht.c111 a0 a1 y0 y1) b0 b1 z0 z1

theorem inZ_ok {C : StepConst} (hC : StepBounds ws C) (hG : Good C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) {t : Tiny} (ht : t.Ok ws C) {t₀ t₁ r₀ r₁ : ℚ}
    {x y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ ang t.xv) (x0 : 0 ≤ x) (x1 : x ≤ ang t.xa) (a0 : (t₀ : ℝ) * ang t.xv ≤ y) (a1 : y ≤ (t₁ : ℝ) * ang t.xv)
    (b0 : (r₀ : ℝ) * ang t.xa ≤ x) (b1 : x ≤ (r₁ : ℝ) * ang t.xa) : RClaim (tablePhi ws) x y (ang t.xv) ((inZ t t₀ t₁ r₀ r₁ : ℚ) : ℝ) := by
  have p1 : 0 < ang t.xa := ang_eq t.xa ▸ mul_pos ang1_pos (by exact_mod_cast ht.xa)
  have p2 : 0 < ang t.xv := ang_eq t.xv ▸ mul_pos ang1_pos (by exact_mod_cast ht.xv)
  have s := ht.sum
  rw [inZ, seg_cast, seg_cast, seg_cast]
  push_cast
  exact segA hC (StepBounds.four_self hC hws) (lineALemma hC hws hG) p1 y0 y1 p2.le le_rfl s ht.v3 ht.A
    (segU hC (lineBLemma hC) le_rfl p2 p2.le (by linarith) ht.U0 ht.c001 ht.c011 a0 a1 y0 y1)
    (segU hC (lineBLemma hC) p1.le p2 p2.le (by linarith) ht.U1 ht.c101 ht.c111 a0 a1 y0 y1) b0 b1 x0 x1

end

end

end E99Hoop.Slim.W3
