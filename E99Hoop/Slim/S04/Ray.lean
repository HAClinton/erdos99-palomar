module

public import E99Hoop.Slim.S04.Cover

@[expose] public section

/-!
# The level design: rays from the unit triangle

Round the unit triangle a box can't step further than a ninth of `σ = 90° - 3a` in the level, since its corner must stay a triangle. Along a ray (`b₁ = σ t₁`, `b₂ = σ t₂`)
there is no such limit:

* `rayLine`: a line between two shapes of a ray, `σ₀ ≤ σ ≤ σ₁ ≤ 1/1000` (`tipLineLemma` is the case `σ₀ = 0`);
* `raysB K R w l`: levels `2^20 - w`, `w` falling along the list `l` of pairs (next `w`, weight `k`); each level needs one record over `[0, w] × [0, 3w/2]`; the last
  one also pays for the way to the unit triangle itself;
* `cov_of_raysB`: all sorted shapes with `a ≥ 2^20 - w`, `w ≤ 666`. **`sortedCert_of_rays`**: `covB` up to that level and the rays from there; `tipRB` isn't needed.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound

set_option autoImplicit false

namespace E99Hoop.Slim.S04

noncomputable section

namespace Ray_

open Tree_

/- ### The kernel function -/

/-- `3w/2` from above. -/
def hw (w : Nat) : Nat := Nat.div (Nat.succ (Nat.mul 3 w)) 2

/-- A record over the sorted shapes of the level `2^20 - w`. -/
def lev (S : Cov_.RT) (w m : Nat) : Bool := Cov_.hasT S (Nat.sub 1048576 w) 0 w 0 (hw w) m

/-- The loss along a ray between `w₀` and `w₁`. -/
def lossR (K : LConst) (d : Nat) : Nat := sqN d (Nat.mul 9 (cmN K.tip 1000000 DD))

def raysT (K : LConst) (S : Cov_.RT) (l : List (Nat × Nat)) : Nat → Bool :=
  @List.rec (Nat × Nat) (fun _ => Nat → Bool) (fun w => lev S w (Nat.mul 4 (lossR K w)))
    (fun p _ ih w => andB (andB (Nat.ble p.1 w) (Nat.ble p.2 128)) (andB
      (letN (lossR K (Nat.sub w p.1)) (fun A : Nat => andB (lev S w (cmN (Nat.mul p.2 p.2) 4096 A))
        (lev S p.1 (cmN (Nat.mul (Nat.sub 128 p.2) (Nat.sub 128 p.2)) 4096 A))))
      (ih p.1))) l

end Ray_

/-- **The check of the rays** from the level `2^20 - w` to the unit triangle. -/
def raysB (K : LConst) (R : List Rec) (w : Nat) (l : List (Nat × Nat)) : Bool := andB (Nat.ble w 666) (Ray_.raysT K (Cov_.insRecs R) l w)

namespace Ray_

open Tree_ TipH

variable {ws : List WaveCoef} {C : StepConst} {K : LConst} {S : Cov_.RT}

/- ### One line -/

/-- **Between two shapes of a ray from the unit triangle.** -/
theorem rayLine (hC : StepBounds ws C) {σ₀ σ₁ t₁ t₂ m₀ m₁ : ℝ} (h0 : 0 ≤ σ₀) (h01 : σ₀ < σ₁) (hσ1 : σ₁ ≤ 1 / 1000) (h1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂)
    (h23 : t₂ ≤ 1 - t₁ - t₂) (c0 : Claim (tablePhi ws) (π / 3 - σ₀ / 3) (π / 3 - σ₀ / 3 + σ₀ * t₁) (π / 3 - σ₀ / 3 + σ₀ * t₂) m₀)
    (c1 : Claim (tablePhi ws) (π / 3 - σ₁ / 3) (π / 3 - σ₁ / 3 + σ₁ * t₁) (π / 3 - σ₁ / 3 + σ₁ * t₂) m₁) {σ : ℝ} (s0 : σ₀ ≤ σ) (s1 : σ ≤ σ₁) :
    Claim (tablePhi ws) (π / 3 - σ / 3) (π / 3 - σ / 3 + σ * t₁) (π / 3 - σ / 3 + σ * t₂)
      (((σ₁ - σ) * m₀ + (σ - σ₀) * m₁) / (σ₁ - σ₀) - boundTip C * ((σ - σ₀) * (σ₁ - σ)) / 2) := by
  intro O ω
  have h2 : 0 ≤ t₂ := h1.trans h12
  have h3 : t₁ + t₂ ≤ 1 := by linarith
  have hsub : ∀ s ∈ Set.Icc σ₀ σ₁, s ∈ Ip := fun s hs => ⟨h0.trans hs.1, hs.2.trans hσ1⟩
  have hs : σ ∈ Ip := hsub σ ⟨s0, s1⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = π - (π / 3 - σ / 3 + σ * t₁) - (π / 3 - σ / 3 + σ * t₂) := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ, ψ = ω + A := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ², M = O + (circR (π / 3 - σ / 3) * Real.cos A) • e ψ := ⟨_, rfl⟩
  obtain ⟨S1, S2, hS, bS⟩ := walk_path hC M ψ h1 h12 h23
  have hcont : ContinuousOn (walk ws M ψ t₁ t₂) (Set.Icc σ₀ σ₁) := fun s hs' =>
    (hS.d1 s (hsub s hs')).continuousAt.continuousWithinAt
  have h := Path2.le_interp h01 hcont (hS.mono fun s hs' => hsub s (Set.Ioo_subset_Icc_self hs'))
    (fun s hs' => bS s (hsub s (Set.Ioo_subset_Icc_self hs'))) σ s0 s1
  have w0 : walk ws M ψ t₁ t₂ σ₀ ≤ -m₀ := by
    rw [← walk_eq ws M ψ (hsub σ₀ ⟨le_refl σ₀, h01.le⟩) h1 h2 h3]
    linarith [c0 (M - (circR (π / 3 - σ₀ / 3) * Real.cos (π - (π / 3 - σ₀ / 3 + σ₀ * t₁) - (π / 3 - σ₀ / 3 + σ₀ * t₂))) • e ψ)
      (ψ - (π - (π / 3 - σ₀ / 3 + σ₀ * t₁) - (π / 3 - σ₀ / 3 + σ₀ * t₂)))]
  have w1 : walk ws M ψ t₁ t₂ σ₁ ≤ -m₁ := by
    rw [← walk_eq ws M ψ (hsub σ₁ ⟨h01.le, le_refl σ₁⟩) h1 h2 h3]
    linarith [c1 (M - (circR (π / 3 - σ₁ / 3) * Real.cos (π - (π / 3 - σ₁ / 3 + σ₁ * t₁) - (π / 3 - σ₁ / 3 + σ₁ * t₂))) • e ψ)
      (ψ - (π - (π / 3 - σ₁ / 3 + σ₁ * t₁) - (π / 3 - σ₁ / 3 + σ₁ * t₂)))]
  have w2 := walk_eq ws M ψ hs h1 h2 h3
  rw [← hA] at w2 ⊢
  rw [show M - (circR (π / 3 - σ / 3) * Real.cos A) • e ψ = O by rw [hM, add_sub_cancel_right], show ψ - A = ω by rw [hψ]; ring] at w2
  have hd : 0 < σ₁ - σ₀ := by linarith
  have h4 : ((σ₁ - σ) * walk ws M ψ t₁ t₂ σ₀ + (σ - σ₀) * walk ws M ψ t₁ t₂ σ₁) / (σ₁ - σ₀) ≤ -(((σ₁ - σ) * m₀ + (σ - σ₀) * m₁) / (σ₁ - σ₀)) := by
    rw [← neg_div, div_le_div_iff_of_pos_right hd]
    have k1 := mul_le_mul_of_nonneg_left w0 (sub_nonneg.2 s1)
    have k2 := mul_le_mul_of_nonneg_left w1 (sub_nonneg.2 s0)
    linarith
  linarith

/- ### Two levels -/

theorem ang_666 {w : ℕ} (hw : w ≤ 666) : 3 * ang w ≤ 1 / 1000 := by
  have h1 := ang_mono hw
  have h2 : ang 666 = π / 6 * (666 / 1048576) := by
    rw [ang]
    norm_num
  rw [h2] at h1
  linarith [Real.pi_lt_d4]

/-- What is shown for the levels from `2^20 - w` on. -/
def Top (Φ : ℝ² → ℝ² → ℝ) (w : ℕ) : Prop :=
  ∀ x y z : ℝ, 0 ≤ x → π / 6 - ang w ≤ x → 0 ≤ y → y ≤ z → z ≤ π / 2 - 3 * x - y - z → RClaim Φ x y z 0

/-- The margins of a level at every ray: a record for `w > 0`, the unit triangle for `w = 0`. -/
def Lev (Φ : ℝ² → ℝ² → ℝ) (w : ℕ) (m : ℝ) : Prop := ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 1 - t₁ - t₂ →
  Claim Φ (π / 3 - 3 * ang w / 3) (π / 3 - 3 * ang w / 3 + 3 * ang w * t₁) (π / 3 - 3 * ang w / 3 + 3 * ang w * t₂) m

theorem lev_zero : Lev (tablePhi ws) 0 0 := by
  intro t₁ t₂ _ _ _
  rw [ang_zero, mul_zero, zero_div, sub_zero, zero_mul, zero_mul, add_zero]
  exact claim_unit ws

theorem lev_ok {Φ : ℝ² → ℝ² → ℝ} (hS : Cov_.RAll (fun r : Rec => r.Claim Φ) S) {w m : ℕ} (hw' : w ≤ 666) (h : lev S w m = true) :
    Lev Φ w ((m : ℝ) / 2 ^ 60) := by
  intro t₁ t₂ h1 h12 h23
  have hw := Tree_.ang_nonneg w
  have hc := Cov_.hasT_ok hS h
  have e0 : ang (Nat.sub 1048576 w) = π / 6 - ang w := by
    have e : ang (1048576 - w) = ang 1048576 - ang w := ang_sub (hw'.trans (by norm_num))
    rw [ang_30] at e
    exact e
  have eh : 3 / 2 * ang w ≤ ang (Ray_.hw w) := by
    have i1 : 3 * w ≤ 2 * Ray_.hw w := by
      change 3 * w ≤ 2 * ((3 * w + 1) / 2)
      omega
    have i2 := ang_mono i1
    rw [ang_mul, ang_mul] at i2
    push_cast at i2
    linarith
  have b1 : 3 * ang w * t₁ ≤ ang w := by nlinarith
  have b2 : 3 * ang w * t₂ ≤ 3 / 2 * ang w := by nlinarith
  have b3 : 3 * ang w * (t₁ + t₂) ≤ 3 * ang w * 1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : 0 ≤ t₂ := h1.trans h12
  have k : RClaim Φ (ang (Nat.sub 1048576 w)) (3 * ang w * t₁) (3 * ang w * t₂) ((m : ℝ) / 2 ^ 60) := by
    refine hc _ _ ?_ b1 ?_ (b2.trans eh) ?_
    · change ang 0 ≤ _
      rw [ang_zero]
      positivity
    · change ang 0 ≤ _
      rw [ang_zero]
      positivity
    · change 3 * ang (Nat.sub 1048576 w) + _ + _ ≤ _
      rw [e0]
      linarith
  rw [RClaim, e0] at k
  rw [show π / 3 - 3 * ang w / 3 = π / 6 + (π / 6 - ang w) by ring]
  exact k

/-- **From two levels to everything between them.** -/
theorem top_step (hC : StepBounds ws C) {w₀ w₁ : ℕ} (hlt : w₁ < w₀) (hw : w₀ ≤ 666) {L κ m₀ m₁ : ℝ} (hL : 9 * (ang (w₀ - w₁) ^ 2 / 8 * boundTip C) ≤ L)
    (e0 : κ ^ 2 * L ≤ m₀) (e1 : (2 - κ) ^ 2 * L ≤ m₁) (c0 : Lev (tablePhi ws) w₀ m₀) (c1 : Lev (tablePhi ws) w₁ m₁) (ht : Top (tablePhi ws) w₁ ∨ w₁ = 0) :
    Top (tablePhi ws) w₀ := by
  intro x y z hx hxw hy hyz hzb
  have hlt' := ang_lt hlt
  have hn := Tree_.ang_nonneg w₁
  have hs3 := ang_666 hw
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = π / 2 - 3 * x := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := hy.trans hyz
  have hσ0 : 0 ≤ σ := by linarith
  by_cases hin : π / 6 - ang w₁ ≤ x
  · rcases ht with ht | ht
    · exact ht x y z hx hin hy hyz hzb
    · -- the unit triangle itself
      rw [ht, ang_zero, sub_zero] at hin
      have ex : x = π / 6 := by linarith
      have ey : y = 0 := by linarith
      have ez : z = 0 := by linarith
      subst ex ey ez
      have h1 := claim_unit ws
      rw [RClaim, show π / 6 + π / 6 = π / 3 by ring, add_zero]
      exact h1
  · have hin' : x < π / 6 - ang w₁ := not_le.1 hin
    have hσp : 0 < σ := by linarith
    have hσne : σ ≠ 0 := hσp.ne'
    have t1 : σ * (y / σ) = y := by field_simp
    have t2 : σ * (z / σ) = z := by field_simp
    have b0 : 0 ≤ y / σ := by positivity
    have b1 : y / σ ≤ z / σ := by gcongr
    have b2 : z / σ ≤ 1 - y / σ - z / σ := by
      have h1 : z / σ ≤ (σ - y - z) / σ := by
        gcongr
        linarith
      rwa [sub_div, sub_div, div_self hσne] at h1
    have h := rayLine hC (by linarith : 0 ≤ 3 * ang w₁) (by linarith : 3 * ang w₁ < 3 * ang w₀) hs3 b0 b1 b2 (c1 _ _ b0 b1 b2) (c0 _ _ b0 b1 b2)
      (by linarith : 3 * ang w₁ ≤ σ) (by linarith : σ ≤ 3 * ang w₀)
    rw [t1, t2, show π / 3 - σ / 3 = π / 6 + x by rw [hσ]; ring] at h
    refine E99Hoop.PairCert.Claim.mono h ?_
    refine Cov_.bend (L := L) (κ := 2 - κ) (by linarith) (by linarith) (by linarith) (boundTip_nonneg hC) (le_trans (le_of_eq ?_) hL) e1
      (by rw [show 2 - (2 - κ) = κ by ring]; exact e0)
    rw [ang_sub hlt.le]
    ring

/- ### Down the list -/

theorem lossR_ok (hK : K.Is C) (d : ℕ) : 9 * (ang d ^ 2 / 8 * boundTip C) ≤ ((lossR K d : ℕ) : ℝ) / 2 ^ 60 := by
  have hT : Up (cmN K.tip 1000000 DD) (boundTip C) := by
    have := up_one.cm (c := K.tip) (d := 1000000) (q := boundTip C) (by norm_num) (by rw [hK.tip]; norm_num)
    rwa [mul_one] at this
  have h := sqN_ok (x := d) (hT.nat 9)
  refine le_trans (le_of_eq ?_) h
  push_cast
  ring

theorem raysT_ok (hK : K.Is C) (hC : StepBounds ws C) (hS : Cov_.RAll (fun r : Rec => r.Claim (tablePhi ws)) S) :
    ∀ (l : List (ℕ × ℕ)) (w : ℕ), w ≤ 666 → raysT K S l w = true → Top (tablePhi ws) w ∨ w = 0
  | [], w, hw, h => by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · exact Or.inr h0
    · have h' : lev S w (Nat.mul 4 (lossR K w)) = true := h
      have hL : 9 * (ang (w - 0) ^ 2 / 8 * boundTip C) ≤ ((lossR K w : ℕ) : ℝ) / 2 ^ 60 := by
        rw [Nat.sub_zero]
        exact lossR_ok hK w
      have e0 : (2 : ℝ) ^ 2 * (((lossR K w : ℕ) : ℝ) / 2 ^ 60) ≤ ((Nat.mul 4 (lossR K w) : ℕ) : ℝ) / 2 ^ 60 := by
        rw [Cov_.cast_mul4]
        exact le_of_eq (by ring)
      have e1 : (2 - 2 : ℝ) ^ 2 * (((lossR K w : ℕ) : ℝ) / 2 ^ 60) ≤ 0 := le_of_eq (by ring)
      exact Or.inl (top_step hC h0 hw hL e0 e1 (lev_ok hS hw h') lev_zero (Or.inr rfl))
  | p :: l, w, hw, h => by
    have h' : andB (andB (Nat.ble p.1 w) (Nat.ble p.2 128)) (andB
        (letN (lossR K (Nat.sub w p.1)) (fun A : ℕ => andB (lev S w (cmN (Nat.mul p.2 p.2) 4096 A))
          (lev S p.1 (cmN (Nat.mul (Nat.sub 128 p.2) (Nat.sub 128 p.2)) 4096 A)))) (raysT K S l p.1)) = true := h
    rw [letN_eq] at h'
    obtain ⟨h1, h2⟩ := andB_iff.1 h'
    obtain ⟨h3, h4⟩ := andB_iff.1 h1
    obtain ⟨h5, h6⟩ := andB_iff.1 h2
    obtain ⟨c0, c1⟩ := andB_iff.1 h5
    have hle : p.1 ≤ w := ble_iff.1 h3
    have hk : p.2 ≤ 128 := ble_iff.1 h4
    have hr := raysT_ok hK hC hS l p.1 (hle.trans hw) h6
    rcases Nat.eq_or_lt_of_le hle with he | hlt
    · rwa [he] at hr
    · refine Or.inl (top_step hC hlt hw (κ := (p.2 : ℝ) / 64) (lossR_ok hK (w - p.1)) (le_trans (le_of_eq ?_) (Cov_.cmN_ge _ _))
        (le_trans (le_of_eq ?_) (Cov_.cmN_ge _ _)) (lev_ok hS hw c0) (lev_ok hS (hle.trans hw) c1) hr)
      · have e : ((Nat.mul p.2 p.2 : ℕ) : ℝ) = (p.2 : ℝ) * p.2 := Nat.cast_mul _ _
        rw [e]
        have e' : lossR K (Nat.sub w p.1) = lossR K (w - p.1) := rfl
        rw [e']
        ring
      · have e1 : ((Nat.sub 128 p.2 : ℕ) : ℝ) = 128 - (p.2 : ℝ) := by
          have e2 : ((128 - p.2 : ℕ) : ℝ) = ((128 : ℕ) : ℝ) - p.2 := Nat.cast_sub hk
          rw [Nat.cast_ofNat] at e2
          exact e2
        have e : ((Nat.mul (Nat.sub 128 p.2) (Nat.sub 128 p.2) : ℕ) : ℝ) = (128 - (p.2 : ℝ)) * (128 - p.2) := by
          have e3 : ((Nat.mul (Nat.sub 128 p.2) (Nat.sub 128 p.2) : ℕ) : ℝ) = ((Nat.sub 128 p.2 : ℕ) : ℝ) * ((Nat.sub 128 p.2 : ℕ) : ℝ) := Nat.cast_mul _ _
          rw [e3, e1]
        have e' : lossR K (Nat.sub w p.1) = lossR K (w - p.1) := rfl
        rw [e, e']
        ring

end Ray_

section main

open Tree_

variable {ws : List WaveCoef} {C : StepConst} {K : LConst}

/-- **All sorted shapes from the level `2^20 - w` on**, `w > 0`. -/
theorem cov_of_raysB (hK : K.Is C) (hC : StepBounds ws C) {R : List Rec} (hR : ∀ r ∈ R, r.Claim (tablePhi ws)) {w : ℕ} (hw : 0 < w) {l : List (ℕ × ℕ)}
    (h : raysB K R w l = true) (a₁ u₀ u₁ v₀ v₁ : ℕ) : Cov (tablePhi ws) (Nat.sub 1048576 w) a₁ u₀ u₁ v₀ v₁ := by
  obtain ⟨h1, h2⟩ := andB_iff.1 h
  have h1' : w ≤ 666 := ble_iff.1 h1
  have ht := (Ray_.raysT_ok hK hC (Cov_.insRecs_all R hR) l w h1' h2).resolve_right hw.ne'
  intro x y z hm hx hy hyz hzb
  have hx0 : ang (Nat.sub 1048576 w) ≤ x := lower hx hm.x0
  have e : ang (1048576 - w) = ang 1048576 - ang w := ang_sub (h1'.trans (by norm_num))
  rw [ang_30] at e
  have hx1 : π / 6 - ang w ≤ x := by
    rw [← e]
    exact hx0
  exact ht x y z hx hx1 hy hyz hzb

/-- The leaf `t` isn't used below the rays: `covT` with `w = 0` has it only at `a₀ = 2^20`, where the unit triangle is the one sorted shape. -/
theorem Ray_.covT_ok (hK : K.Is C) (hC : StepBounds ws C) (hF : FourBounds ws C) (hB : LineBLemma ws C) (hA : LineALemma ws C) {S : Cov_.RT}
    (hS : Cov_.RAll (fun r : Rec => r.Claim (tablePhi ws)) S) :
    ∀ (T : LvT) (a₀ a₁ u₀ u₁ v₀ v₁ : ℕ), Cov_.covT K 0 S T a₀ a₁ u₀ u₁ v₀ v₁ = true → Cov (tablePhi ws) a₀ a₁ u₀ u₁ v₀ v₁
  | .o, _, _, _, _, _, _, h => Cov_.outB_ok h
  | .t, a₀, _, _, _, _, _, h => by
    have h0 : 1048576 ≤ a₀ := ble_iff.1 h
    have h1 := ang_mono h0
    rw [ang_30] at h1
    intro x y z hm hx hy hyz hzb
    have hx0 : ang a₀ ≤ x := lower hx hm.x0
    have ex : x = π / 6 := by linarith
    have ey : y = 0 := by linarith
    have ez : z = 0 := by linarith
    subst ex ey ez
    have h2 := claim_unit ws
    rw [RClaim, show π / 6 + π / 6 = π / 3 by ring, add_zero]
    exact h2
  | .l, _, _, _, _, _, _, h => Cov_.leafR_ok hK hC hF hB hA hS h
  | .s, _, _, _, _, _, _, h => Cov_.stripS_ok hK hC hF hA hS h
  | .y, _, _, _, _, _, _, h => Cov_.stripY_ok hK hC hF hA hS h
  | .z, _, _, _, _, _, _, h => Cov_.zeroR_ok hK hC hF hB hA hS h
  | .q _, _, _, _, _, _, _, h => Cov_.stripQ_ok hK hC hF hA hS h
  | .a x T₁ T₂, _, _, _, _, _, _, h =>
    have h' := andB_iff.1 h
    Cov.a x (Ray_.covT_ok hK hC hF hB hA hS T₁ _ _ _ _ _ _ h'.1) (Ray_.covT_ok hK hC hF hB hA hS T₂ _ _ _ _ _ _ h'.2)
  | .u x T₁ T₂, _, _, _, _, _, _, h =>
    have h' := andB_iff.1 h
    Cov.u x (Ray_.covT_ok hK hC hF hB hA hS T₁ _ _ _ _ _ _ h'.1) (Ray_.covT_ok hK hC hF hB hA hS T₂ _ _ _ _ _ _ h'.2)
  | .v x T₁ T₂, _, _, _, _, _, _, h =>
    have h' := andB_iff.1 h
    Cov.v x (Ray_.covT_ok hK hC hF hB hA hS T₁ _ _ _ _ _ _ h'.1) (Ray_.covT_ok hK hC hF hB hA hS T₂ _ _ _ _ _ _ h'.2)

/-- One box without the leaf `t`: `covB` with `w = 0`. -/
theorem cov_of_covB0 (hK : K.Is C) (hC : StepBounds ws C) (hG : Good C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) {R : List Rec}
    (hR : ∀ r ∈ R, r.Claim (tablePhi ws)) {T : LvT} {a₀ a₁ u₀ u₁ v₀ v₁ : ℕ} (h : covB K 0 R T a₀ a₁ u₀ u₁ v₀ v₁ = true) : Cov (tablePhi ws) a₀ a₁ u₀ u₁ v₀ v₁ :=
  Ray_.covT_ok hK hC (StepBounds.four_self hC hws) (lineBLemma hC) (lineALemma hC hws hG) (Cov_.insRecs_all R hR) T _ _ _ _ _ _ h

/-- **Records cover all sorted shapes**, with rays in the place of the leaf `t`: neither `tipRB` nor the mirror symmetry of the table is needed. -/
theorem sortedCert_of_rays (hK : K.Is C) (hC : StepBounds ws C) (hG : Good C) (hws : ∀ w ∈ ws, w.p.natAbs ≤ 4 ∧ w.q.natAbs ≤ 4) {R : List Rec}
    (hR : ∀ r ∈ R, r.Claim (tablePhi ws)) {w : ℕ} (hw : 0 < w) {l : List (ℕ × ℕ)} (hl : raysB K R w l = true) {T : LvT}
    (h : covB K 0 R T 0 (Nat.sub 1048576 w) 0 1572864 0 1572864 = true) : SortedCert (tablePhi ws) :=
  sortedCert_of_cov (Cov.a (Nat.sub 1048576 w) (cov_of_covB0 hK hC hG hws hR h) (cov_of_raysB hK hC hR hw hl _ _ _ _ _))

end main

end

end E99Hoop.Slim.S04
