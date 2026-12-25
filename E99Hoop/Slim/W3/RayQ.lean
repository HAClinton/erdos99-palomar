module

public import E99Hoop.Slim.W3.RayUnit

@[expose] public section

/-!
# The unit triangle by rays: the test with fractions

In this package the kernel evaluates `unitN` (`RayN.lean`), the same test with whole numbers; if it passes, then `unitB` here does.

* `rayP_cast`, `rnU_cast`: the numbers computed in `ℚ` are those of the real statement;
* `BT`, `unitT`: a tree of cuts of a level's box; a leaf `l k` looks up two records, on its box at the outer level `w₁` with the margin `(2 - k/64)²L` and on the shrunken box
  at the inner level `w₀` with `(k/64)²L·w₀/w₁`, where `L` is `(1 - w₀/w₁)²/24` of the bound of the third derivative; `o`: no sorted shape;
* **`unit_step`**: from all shapes within `w₀` of the unit triangle to all within `w₁`; `cov_of_top`: as a box of the covering.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04

set_option autoImplicit false

namespace E99Hoop.Slim.W3

noncomputable section

/- ### Casts -/

def SB.cast (n : SB ℚ) : SB ℝ := ⟨n.U, n.H1, n.H2, n.H3, n.e2, n.e3⟩
def RN.cast (x : RN ℚ) : RN ℝ := ⟨x.n1.cast, x.n2.cast, x.n3.cast, x.q1, x.q2, x.q3, x.l3, x.t1p, x.t1m, x.t2p, x.t2m⟩

theorem sq_cast (x y : ℚ) : ((sq x y : ℚ) : ℝ) = sq (x : ℝ) (y : ℝ) := by
  simp only [sq]
  push_cast
  rfl

theorem slow_cast (r U : ℚ) : ((slow r U : ℚ) : ℝ) = slow (r : ℝ) (U : ℝ) := by
  simp only [slow]
  push_cast
  rfl

theorem mkSB_cast (S u0 y1 y2 H3 z2 : ℚ) : (mkSB S u0 y1 y2 H3 z2).cast = mkSB (S : ℝ) (u0 : ℝ) (y1 : ℝ) (y2 : ℝ) (H3 : ℝ) (z2 : ℝ) := by
  simp only [mkSB, SB.cast, e3F]
  push_cast
  rfl

theorem sideU_cast (S W b g : ℚ) : (sideU S W b g).cast = sideU (S : ℝ) (W : ℝ) (b : ℝ) (g : ℝ) := by
  rw [sideU, mkSB_cast, sideU]
  push_cast
  rfl

theorem sideU_U (S W b g : ℚ) : (((sideU S W b g).U : ℚ) : ℝ) = (sideU (S : ℝ) (W : ℝ) (b : ℝ) (g : ℝ)).U := congrArg SB.U (sideU_cast S W b g)

theorem sU_cast (W b g : ℚ) : (sU W b g).cast = sU (W : ℝ) (b : ℝ) (g : ℝ) := by
  have h := sideU_U 1 W b g
  rw [Rat.cast_one] at h
  rw [sU, sideU_cast, slow_cast, h, sU]
  push_cast
  rfl

theorem pr_cast (K : K3 ℚ) (T b a r e2 e3 C2 C3 : ℚ) :
    ((pr K T b a r e2 e3 C2 C3 : ℚ) : ℝ) = pr K.cast (T : ℝ) (b : ℝ) (a : ℝ) (r : ℝ) (e2 : ℝ) (e3 : ℝ) (C2 : ℝ) (C3 : ℝ) := by
  simp only [pr, K3.cast]
  push_cast
  rfl

theorem sideP_cast (K : K3 ℚ) (n o : SB ℚ) (q tp tm : ℚ) : ((sideP K n o q tp tm : ℚ) : ℝ) = sideP K.cast n.cast o.cast (q : ℝ) (tp : ℝ) (tm : ℝ) := by
  simp only [sideP, SB.cast]
  push_cast [pr_cast, sq_cast]
  rfl

theorem x3F_cast (m n : SB ℚ) (q : ℚ) : ((x3F m n q : ℚ) : ℝ) = x3F m.cast n.cast (q : ℝ) := by
  simp only [x3F, SB.cast]
  push_cast
  rfl

theorem rayP_cast (K : K3 ℚ) (x : RN ℚ) : ((rayP K x : ℚ) : ℝ) = rayP K.cast x.cast := by
  simp only [rayP]
  push_cast [pr_cast, sideP_cast, x3F_cast]
  rfl

theorem rnU_cast (θ w u₀ u₁ v₀ v₁ : ℚ) : (rnU θ w u₀ u₁ v₀ v₁).cast = rnU (θ : ℝ) (w : ℝ) (u₀ : ℝ) (u₁ : ℝ) (v₀ : ℝ) (v₁ : ℝ) := by
  simp only [rnU, RN.cast, sU_cast]
  push_cast
  rfl

/- ### Angles -/

/-- One unit of the angle from above. -/
def θq : ℚ := 3141593 / 6291456000000

theorem ang_eq (n : ℕ) : ang n = ang 1 * (n : ℝ) := by
  rw [ang, ang]
  push_cast
  ring

theorem ang1_pos : 0 < ang 1 := by
  have := Real.pi_pos
  rw [ang]
  positivity

theorem ang1_le : ang 1 ≤ ((θq : ℚ) : ℝ) := by
  have := Real.pi_lt_d6
  rw [ang, θq]
  push_cast
  linarith

/-- A natural number at least `q`. -/
def upN (q : ℚ) : ℕ := q.num.toNat / q.den + 1

theorem upN_ge (q : ℚ) : (q : ℝ) ≤ (upN q : ℝ) := by
  have hd : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have h1 : q.num.toNat < (q.num.toNat / q.den + 1) * q.den := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) q.den_pos
  have h2 : (q.num : ℝ) ≤ (q.num.toNat : ℝ) := by exact_mod_cast Int.self_le_toNat q.num
  have h3 : (q.num.toNat : ℝ) < ((q.num.toNat / q.den + 1 : ℕ) : ℝ) * (q.den : ℝ) := by exact_mod_cast h1
  have h4 : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by exact_mod_cast (Rat.num_div_den q).symm
  rw [h4, upN, div_le_iff₀ hd]
  linarith

/- ### The kernel function -/

/-- The tree of cuts of a level's box; a leaf holds the weight `k` and the place `x` where two records of the inner level meet. -/
inductive BT where
  | o : BT
  | l (k x : ℕ) : BT
  | u (x : ℕ) (a b : BT) : BT
  | v (x : ℕ) (a b : BT) : BT

/-- `2^60·(1 - w₀/w₁)²/24` of the bound of the third derivative over a box of rays. -/
def lossU (K : K3 ℚ) (w₀ w₁ u₀ u₁ v₀ v₁ : ℕ) : ℚ :=
  (1 - (w₀ : ℚ) / (w₁ : ℚ)) ^ 2 / 24 * rayP K (rnU θq (w₁ : ℚ) (u₀ : ℚ) (u₁ : ℚ) (v₀ : ℚ) (v₁ : ℚ)) * 2 ^ 60

/-- The half lengths stay below 1. -/
def halfU (w₁ u₀ u₁ v₀ v₁ : ℕ) : Bool :=
  decide ((sideU 1 (θq * (w₁ : ℚ)) (θq * (u₁ : ℚ)) (θq * (3 * (w₁ : ℚ) - (u₀ : ℚ)))).U < 1) &&
    decide ((sideU 1 (θq * (w₁ : ℚ)) (θq * (v₁ : ℚ)) (θq * (3 * (w₁ : ℚ) - (v₀ : ℚ)))).U < 1) &&
    decide ((sideU 1 (θq * (w₁ : ℚ)) (θq * (3 * (w₁ : ℚ) - (u₀ : ℚ) - (v₀ : ℚ))) (θq * ((u₁ : ℚ) + (v₁ : ℚ)))).U < 1)

/-- `n / d` rounded up. -/
def cdN (n d : ℕ) : ℕ := (n + d - 1) / d

/-- A box of a level with the margin `m`: in one record, or in two that meet at `x`. -/
def twoT (S : Cov_.RT) (a u₀ u₁ v₀ v₁ m x : ℕ) : Bool :=
  Cov_.hasT S a u₀ u₁ v₀ v₁ m || (Cov_.hasT S a u₀ u₁ v₀ x m && Cov_.hasT S a u₀ u₁ x v₁ m)

def leafU (K : K3 ℚ) (S : Cov_.RT) (w₀ w₁ k x u₀ u₁ v₀ v₁ : ℕ) : Bool :=
  halfU w₁ u₀ u₁ v₀ v₁ && Cov_.hasT S (1048576 - w₁) u₀ u₁ v₀ v₁ (upN ((2 - (k : ℚ) / 64) ^ 2 * lossU K w₀ w₁ u₀ u₁ v₀ v₁)) &&
    twoT S (1048576 - w₀) (u₀ * w₀ / w₁) (cdN (u₁ * w₀) w₁) (v₀ * w₀ / w₁) (cdN (v₁ * w₀) w₁)
      (upN (((k : ℚ) / 64) ^ 2 * lossU K w₀ w₁ u₀ u₁ v₀ v₁ * ((w₀ : ℚ) / (w₁ : ℚ)))) x

def unitT (K : K3 ℚ) (S : Cov_.RT) (w₀ w₁ : ℕ) : BT → ℕ → ℕ → ℕ → ℕ → Bool
  | .o, u₀, _, v₀, v₁ => decide (v₁ < u₀) || decide (3 * w₁ < u₀ + 2 * v₀)
  | .l k x, u₀, u₁, v₀, v₁ => leafU K S w₀ w₁ k x u₀ u₁ v₀ v₁
  | .u x a b, u₀, u₁, v₀, v₁ => unitT K S w₀ w₁ a u₀ x v₀ v₁ && unitT K S w₀ w₁ b x u₁ v₀ v₁
  | .v x a b, u₀, u₁, v₀, v₁ => unitT K S w₀ w₁ a u₀ u₁ v₀ x && unitT K S w₀ w₁ b u₀ u₁ x v₁

/-- **The check of one step** of the rays, from the level `w₀` to the level `w₁`. -/
def unitB (K : K3 ℚ) (S : Cov_.RT) (w₀ w₁ : ℕ) (T : BT) : Bool :=
  decide (0 < w₀) && decide (w₀ < w₁) && decide (θq * (w₁ : ℚ) ≤ 1 / 25) && unitT K S w₀ w₁ T 0 w₁ 0 (Ray_.hw w₁)

/- ### Its meaning -/

/-- All rays that end in a box of the level `w₁` have the margin 0 from the level `w₀` on. -/
def Rays (Φ : ℝ² → ℝ² → ℝ) (w₀ w₁ u₀ u₁ v₀ v₁ : ℕ) : Prop := ∀ β₁ β₂ : ℝ, ang u₀ ≤ β₁ → β₁ ≤ ang u₁ → ang v₀ ≤ β₂ → β₂ ≤ ang v₁ → β₁ ≤ β₂ →
  β₁ + 2 * β₂ ≤ 3 * ang w₁ → ∀ s : ℝ, (w₀ : ℝ) / (w₁ : ℝ) ≤ s → s ≤ 1 →
    Claim Φ (π / 3 + -ang w₁ * s) (π / 3 + (β₁ - ang w₁) * s) (π / 3 + (β₂ - ang w₁) * s) 0

section

variable {ws : List WaveCoef} {K : K3 ℚ} {S : Cov_.RT}

theorem cdN_ge (n : ℕ) {d : ℕ} (h : 0 < d) : n ≤ cdN n d * d := by
  have h1 := Nat.div_add_mod (n + d - 1) d
  have h2 := Nat.mod_lt (n + d - 1) h
  rw [cdN, Nat.mul_comm]
  omega

theorem twoT_ok (hS : Cov_.RAll (fun r : Rec => r.Claim (tablePhi ws)) S) {a u₀ u₁ v₀ v₁ m x : ℕ} (h : twoT S a u₀ u₁ v₀ v₁ m x = true) :
    Rec.Claim (tablePhi ws) ⟨a, u₀, u₁, v₀, v₁, m⟩ := by
  simp only [twoT, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨h1, h2⟩
  · exact Cov_.hasT_ok hS h
  · intro y z y0 y1 z0 z1 hs
    rcases le_total z (ang x) with hz | hz
    · exact Cov_.hasT_ok hS h1 y z y0 y1 z0 hz hs
    · exact Cov_.hasT_ok hS h2 y z y0 y1 hz z1 hs

theorem ang_scale {n w₀ w₁ : ℕ} (h : 0 < w₁) : ang (n * w₀ / w₁) ≤ ang n * ((w₀ : ℝ) / (w₁ : ℝ)) ∧ ang n * ((w₀ : ℝ) / (w₁ : ℝ)) ≤ ang (cdN (n * w₀) w₁) := by
  have h1 := ang1_pos
  have hw : (0 : ℝ) < (w₁ : ℝ) := by exact_mod_cast h
  rw [ang_eq (n * w₀ / w₁), ang_eq n, ang_eq (cdN (n * w₀) w₁), mul_assoc]
  have e : (n : ℝ) * ((w₀ : ℝ) / (w₁ : ℝ)) = ((n * w₀ : ℕ) : ℝ) / (w₁ : ℝ) := by
    push_cast
    ring
  rw [e]
  refine ⟨mul_le_mul_of_nonneg_left Nat.cast_div_le h1.le, mul_le_mul_of_nonneg_left ?_ h1.le⟩
  rw [div_le_iff₀ hw]
  exact_mod_cast cdN_ge (n * w₀) h

theorem ang_low {w : ℕ} (h : w ≤ 1048576) : ang (1048576 - w) = π / 6 - ang w := by
  rw [Tree_.ang_sub h, ang_30]

theorem leafU_ok (hK : Three ws K.cast) (hS : Cov_.RAll (fun r : Rec => r.Claim (tablePhi ws)) S) {w₀ w₁ k x u₀ u₁ v₀ v₁ : ℕ} (h0 : 0 < w₀) (h01 : w₀ < w₁)
    (hw : w₁ ≤ 1048576) (hW : θq * (w₁ : ℚ) ≤ 1 / 25) (h : leafU K S w₀ w₁ k x u₀ u₁ v₀ v₁ = true) : Rays (tablePhi ws) w₀ w₁ u₀ u₁ v₀ v₁ := by
  simp only [leafU, halfU, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, r1⟩, r0⟩ := h
  have c1 := Cov_.hasT_ok hS r1
  have c0 := twoT_ok hS r0
  intro β₁ β₂ y0 y1 z0 z1 hyz hb s s0 s1
  have hw1 : (0 : ℝ) < (w₁ : ℝ) := by exact_mod_cast h0.trans h01
  have hw0 : (0 : ℝ) < (w₀ : ℝ) := by exact_mod_cast h0
  have l0 : (0 : ℝ) < (w₀ : ℝ) / (w₁ : ℝ) := div_pos hw0 hw1
  have l1 : (w₀ : ℝ) / (w₁ : ℝ) < 1 := (div_lt_one hw1).2 (by exact_mod_cast h01)
  have a1 := Tree_.ang_nonneg u₀
  have a2 := Tree_.ang_nonneg v₀
  have a3 := Tree_.ang_nonneg w₁
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (1 - (w₀ : ℝ) / (w₁ : ℝ)) ^ 2 / 24 * rayP K.cast (rnU ((θq : ℚ) : ℝ) (w₁ : ℝ) (u₀ : ℝ) (u₁ : ℝ) (v₀ : ℝ) (v₁ : ℝ)) := ⟨_, rfl⟩
  have eL : ((lossU K w₀ w₁ u₀ u₁ v₀ v₁ : ℚ) : ℝ) = L * 2 ^ 60 := by
    rw [lossU, hL]
    push_cast [rayP_cast, rnU_cast]
    ring
  have m1 := upN_ge ((2 - (k : ℚ) / 64) ^ 2 * lossU K w₀ w₁ u₀ u₁ v₀ v₁)
  have m0 := upN_ge (((k : ℚ) / 64) ^ 2 * lossU K w₀ w₁ u₀ u₁ v₀ v₁ * ((w₀ : ℚ) / (w₁ : ℚ)))
  push_cast at m1 m0
  rw [eL] at m1 m0
  have f1 : (((sideU 1 (θq * (w₁ : ℚ)) (θq * (u₁ : ℚ)) (θq * (3 * (w₁ : ℚ) - (u₀ : ℚ)))).U : ℚ) : ℝ) < 1 := by exact_mod_cast g1
  have f2 : (((sideU 1 (θq * (w₁ : ℚ)) (θq * (v₁ : ℚ)) (θq * (3 * (w₁ : ℚ) - (v₀ : ℚ)))).U : ℚ) : ℝ) < 1 := by exact_mod_cast g2
  have f3 : (((sideU 1 (θq * (w₁ : ℚ)) (θq * (3 * (w₁ : ℚ) - (u₀ : ℚ) - (v₀ : ℚ))) (θq * ((u₁ : ℚ) + (v₁ : ℚ)))).U : ℚ) : ℝ) < 1 := by exact_mod_cast g3
  rw [sideU_U] at f1 f2 f3
  push_cast at f1 f2 f3
  have fW : ((θq : ℚ) : ℝ) * (w₁ : ℝ) ≤ 1 / 25 := by
    have h := (Rat.cast_le (K := ℝ)).2 hW
    push_cast at h
    exact h
  have e1 := ang_eq w₁
  rw [e1]
  refine unit_box hK (θ' := ang 1) (θ := ((θq : ℚ) : ℝ)) (w := (w₁ : ℝ)) (u₀ := (u₀ : ℝ)) (u₁ := (u₁ : ℝ)) (v₀ := (v₀ : ℝ)) (v₁ := (v₁ : ℝ)) (l := (w₀ : ℝ) / (w₁ : ℝ))
    (κ := (k : ℝ) / 64) (L := L) ang1_pos ang1_le hw1.le fW (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by rwa [← ang_eq]) (by rwa [← ang_eq]) (by rwa [← ang_eq])
    (by rwa [← ang_eq]) (by rw [← ang_eq]; linarith) f1 f2 f3 l0 l1 hL.symm.le
    (m₀ := ((upN (((k : ℚ) / 64) ^ 2 * lossU K w₀ w₁ u₀ u₁ v₀ v₁ * ((w₀ : ℚ) / (w₁ : ℚ))) : ℕ) : ℝ) / 2 ^ 60)
    (m₁ := ((upN ((2 - (k : ℚ) / 64) ^ 2 * lossU K w₀ w₁ u₀ u₁ v₀ v₁) : ℕ) : ℝ) / 2 ^ 60) ?_ ?_ ?_ ?_ s0 s1
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [← e1]
    obtain ⟨i1, -⟩ := ang_scale (n := u₀) (w₀ := w₀) (h0.trans h01)
    obtain ⟨-, i2⟩ := ang_scale (n := u₁) (w₀ := w₀) (h0.trans h01)
    obtain ⟨i3, -⟩ := ang_scale (n := v₀) (w₀ := w₀) (h0.trans h01)
    obtain ⟨-, i4⟩ := ang_scale (n := v₁) (w₀ := w₀) (h0.trans h01)
    have ew : ang w₁ * ((w₀ : ℝ) / (w₁ : ℝ)) = ang w₀ := by
      rw [ang_eq w₁, ang_eq w₀]
      field_simp
    have k0 := c0 (β₁ * ((w₀ : ℝ) / (w₁ : ℝ))) (β₂ * ((w₀ : ℝ) / (w₁ : ℝ))) (i1.trans (mul_le_mul_of_nonneg_right y0 l0.le))
      ((mul_le_mul_of_nonneg_right y1 l0.le).trans i2) (i3.trans (mul_le_mul_of_nonneg_right z0 l0.le)) ((mul_le_mul_of_nonneg_right z1 l0.le).trans i4) (by
        show 3 * ang (1048576 - w₀) + _ + _ ≤ _
        rw [ang_low (h01.le.trans hw), ← ew]
        nlinarith)
    simp only at k0
    rw [Tree_.RClaim, ang_low (h01.le.trans hw), ← ew] at k0
    rw [show π / 3 + -ang w₁ * ((w₀ : ℝ) / (w₁ : ℝ)) = π / 6 + (π / 6 - ang w₁ * ((w₀ : ℝ) / (w₁ : ℝ))) by ring,
      show π / 3 + (β₁ - ang w₁) * ((w₀ : ℝ) / (w₁ : ℝ)) = π / 6 + (π / 6 - ang w₁ * ((w₀ : ℝ) / (w₁ : ℝ))) + β₁ * ((w₀ : ℝ) / (w₁ : ℝ)) by ring,
      show π / 3 + (β₂ - ang w₁) * ((w₀ : ℝ) / (w₁ : ℝ)) = π / 6 + (π / 6 - ang w₁ * ((w₀ : ℝ) / (w₁ : ℝ))) + β₂ * ((w₀ : ℝ) / (w₁ : ℝ)) by ring]
    exact k0
  · rw [← e1]
    have k1 := c1 β₁ β₂ y0 y1 z0 z1 (by
      show 3 * ang (1048576 - w₁) + _ + _ ≤ _
      rw [ang_low hw]
      linarith)
    simp only at k1
    rw [Tree_.RClaim, ang_low hw] at k1
    rw [show π / 3 + -ang w₁ * 1 = π / 6 + (π / 6 - ang w₁) by ring, show π / 3 + (β₁ - ang w₁) * 1 = π / 6 + (π / 6 - ang w₁) + β₁ by ring,
      show π / 3 + (β₂ - ang w₁) * 1 = π / 6 + (π / 6 - ang w₁) + β₂ by ring]
    exact k1

theorem unitT_ok (hK : Three ws K.cast) (hS : Cov_.RAll (fun r : Rec => r.Claim (tablePhi ws)) S) {w₀ w₁ : ℕ} (h0 : 0 < w₀) (h01 : w₀ < w₁) (hw : w₁ ≤ 1048576)
    (hW : θq * (w₁ : ℚ) ≤ 1 / 25) : ∀ (T : BT) (u₀ u₁ v₀ v₁ : ℕ), unitT K S w₀ w₁ T u₀ u₁ v₀ v₁ = true → Rays (tablePhi ws) w₀ w₁ u₀ u₁ v₀ v₁
  | .o, u₀, u₁, v₀, v₁, h => by
    intro β₁ β₂ y0 y1 z0 z1 hyz hb
    exfalso
    simp only [unitT, Bool.or_eq_true, decide_eq_true_eq] at h
    have h1 := ang1_pos
    rcases h with h | h
    · have h2 := Tree_.ang_lt h
      linarith
    · have h2 := Tree_.ang_lt h
      rw [ang_eq (3 * w₁), ang_eq (u₀ + 2 * v₀)] at h2
      rw [ang_eq u₀] at y0
      rw [ang_eq v₀] at z0
      rw [ang_eq w₁] at hb
      push_cast at h2
      nlinarith
  | .l k x, u₀, u₁, v₀, v₁, h => leafU_ok hK hS h0 h01 hw hW h
  | .u x a b, u₀, u₁, v₀, v₁, h => by
    simp only [unitT, Bool.and_eq_true] at h
    intro β₁ β₂ y0 y1 z0 z1 hyz hb
    rcases le_total β₁ (ang x) with hx | hx
    · exact unitT_ok hK hS h0 h01 hw hW a _ _ _ _ h.1 β₁ β₂ y0 hx z0 z1 hyz hb
    · exact unitT_ok hK hS h0 h01 hw hW b _ _ _ _ h.2 β₁ β₂ hx y1 z0 z1 hyz hb
  | .v x a b, u₀, u₁, v₀, v₁, h => by
    simp only [unitT, Bool.and_eq_true] at h
    intro β₁ β₂ y0 y1 z0 z1 hyz hb
    rcases le_total β₂ (ang x) with hx | hx
    · exact unitT_ok hK hS h0 h01 hw hW a _ _ _ _ h.1 β₁ β₂ y0 y1 z0 hx hyz hb
    · exact unitT_ok hK hS h0 h01 hw hW b _ _ _ _ h.2 β₁ β₂ y0 y1 hx z1 hyz hb

/-- **One step of the rays:** all shapes within `w₀` of the unit triangle and the two levels give all shapes within `w₁`. -/
theorem unit_step (hK : Three ws K.cast) {R : List Rec} (hR : ∀ r ∈ R, r.Claim (tablePhi ws)) {w₀ w₁ : ℕ} {T : BT} (h : unitB K (Cov_.insRecs R) w₀ w₁ T = true)
    (ht : Ray_.Top (tablePhi ws) w₀) : Ray_.Top (tablePhi ws) w₁ := by
  simp only [unitB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, h01⟩, hW⟩, hT⟩ := h
  have hw1 : (0 : ℝ) < (w₁ : ℝ) := by exact_mod_cast h0.trans h01
  have hw : w₁ ≤ 1048576 := by
    have h1 : (w₁ : ℚ) ≤ 1048576 := by
      rw [θq] at hW
      linarith
    exact_mod_cast h1
  have hr := unitT_ok hK (Cov_.insRecs_all R hR) h0 h01 hw hW T _ _ _ _ hT
  intro x y z hx hxw hy hyz hzb
  by_cases hin : π / 6 - ang w₀ ≤ x
  · exact ht x y z hx hin hy hyz hzb
  have hin' : x < π / 6 - ang w₀ := not_le.1 hin
  have hW0 : 0 < ang w₁ := by
    rw [ang_eq]
    exact mul_pos ang1_pos hw1
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (π / 6 - x) / ang w₁ := ⟨_, rfl⟩
  have hsW : ang w₁ * s = π / 6 - x := by
    rw [hs]
    field_simp
  have hw0' := Tree_.ang_nonneg w₀
  have s0 : 0 < s := by
    rw [hs]
    exact div_pos (by linarith) hW0
  have s1 : s ≤ 1 := by
    rw [hs, div_le_one hW0]
    linarith
  have sl : (w₀ : ℝ) / (w₁ : ℝ) ≤ s := by
    rw [div_le_iff₀ hw1]
    have e1 : ang 1 * (w₀ : ℝ) ≤ ang 1 * (s * (w₁ : ℝ)) := by
      rw [← ang_eq w₀, show ang 1 * (s * (w₁ : ℝ)) = ang 1 * (w₁ : ℝ) * s by ring, ← ang_eq w₁, hsW]
      linarith
    exact le_of_mul_le_mul_left e1 ang1_pos
  have ey : y / s * s = y := by field_simp
  have ez : z / s * s = z := by field_simp
  have hz0 : 0 ≤ z := hy.trans hyz
  have b1 : 0 ≤ y / s := by positivity
  have b12 : y / s ≤ z / s := by gcongr
  have b3 : y / s + 2 * (z / s) ≤ 3 * ang w₁ := by
    have k : (y / s + 2 * (z / s)) * s ≤ 3 * ang w₁ * s := by
      rw [add_mul, mul_assoc, ey, ez, mul_assoc, hsW]
      linarith
    exact le_of_mul_le_mul_right k s0
  have eh : 3 / 2 * ang w₁ ≤ ang (Ray_.hw w₁) := by
    have i1 : 3 * w₁ ≤ 2 * Ray_.hw w₁ := by
      change 3 * w₁ ≤ 2 * ((3 * w₁ + 1) / 2)
      omega
    have i2 := Tree_.ang_mono i1
    rw [ang_eq (3 * w₁), ang_eq (2 * Ray_.hw w₁)] at i2
    rw [ang_eq w₁, ang_eq (Ray_.hw w₁)]
    push_cast at i2
    linarith
  have a0 : ang 0 = 0 := by simp [ang]
  have h1 := hr (y / s) (z / s) (by rw [a0]; exact b1) (by linarith) (by rw [a0]; linarith) (by linarith) b12 b3 s sl s1
  have e1 : π / 3 + -ang w₁ * s = π / 6 + x := by
    rw [neg_mul, hsW]
    ring
  have e2 : ∀ t : ℝ, t / s * s = t → π / 3 + (t / s - ang w₁) * s = π / 6 + x + t := fun t ht => by
    rw [sub_mul, ht, hsW]
    ring
  rw [e1, e2 y ey, e2 z ez] at h1
  exact h1

/-- The innermost shapes, by the rays of second order. -/
theorem top_of_raysB {C : StepConst} {KL : LConst} (hKL : KL.Is C) (hC : StepBounds ws C) {R : List Rec} (hR : ∀ r ∈ R, r.Claim (tablePhi ws)) {w : ℕ} (hw : 0 < w)
    {l : List (ℕ × ℕ)} (h : raysB KL R w l = true) : Ray_.Top (tablePhi ws) w := by
  obtain ⟨h1, h2⟩ := andB_iff.1 h
  exact (Ray_.raysT_ok hKL hC (Cov_.insRecs_all R hR) l w (ble_iff.1 h1) h2).resolve_right hw.ne'

/-- As a box of the covering. -/
theorem cov_of_top {Φ : ℝ² → ℝ² → ℝ} {w : ℕ} (hw : w ≤ 1048576) (ht : Ray_.Top Φ w) (a₁ u₀ u₁ v₀ v₁ : ℕ) : Cov Φ (1048576 - w) a₁ u₀ u₁ v₀ v₁ := by
  intro x y z hm hx hy hyz hzb
  have hx0 : ang (1048576 - w) ≤ x := Tree_.lower hx hm.x0
  rw [ang_low hw] at hx0
  exact ht x y z hx hx0 hy hyz hzb

end

end

end E99Hoop.Slim.W3
