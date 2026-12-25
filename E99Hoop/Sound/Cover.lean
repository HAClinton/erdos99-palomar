module

public import E99Hoop.Sound.CoverBase

@[expose] public section

/-!
# The tree of boxes covers all sorted shapes (push HSOUND, helper TREE; `cert/CERT_READY.md`, 7 and 11)

* `box_claim`: from the eight corners of a box to its points: two faces, then the a-line between them;
* `leaf_claim`, `zero_claim`, `tip_claim`: the three kinds of leaves that say something;
* `tree_claim`: the induction down the tree; a point belongs to the left part of a cut when its coordinate is `≤` the cut, so that the lower
  ends are strict unless they are 0;
* **`sortedCert_of_lemmas`**: `SortedCert` from the certificate and the line lemmas.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert

namespace E99Hoop.Sound

noncomputable section

namespace Tree_

/-- `Box.Inside` in radians. -/
theorem inside_real {B : Box} (h : B.Inside) : ang B.a₀ < ang B.a₁ ∧ ang B.u₀ < ang B.u₁ ∧ ang B.v₀ < ang B.v₁ ∧
    3 * ang B.a₁ + ang B.u₁ + ang B.v₁ ≤ π / 2 ∧ ang B.a₀ + ang B.u₁ < π / 3 ∧ ang B.a₀ + ang B.v₁ < π / 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have k4 := ang_mono h4
  have k5 := ang_lt h5
  have k6 := ang_lt h6
  rw [ang_mul, ang_full] at k4 k5 k6
  rw [ang_add] at k5 k6
  rw [ang_add, ang_add, ang_mul] at k4
  push_cast at k4 k5 k6
  exact ⟨ang_lt h1, ang_lt h2, ang_lt h3, by linarith, by linarith, by linarith⟩

/-- **A box:** the claims at its eight corners give the claim with margin 0 at each of its points. -/
theorem box_claim {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hF : FourBounds ws C) (hB : LineBLemma ws C)
    (hA : LineALemma ws C) {B : Box} (hin : B.Inside) {x y z : ℝ}
    {p₀ p₁ n₀₀ n₀₁ n₁₀ n₁₁ m₀₀₀ m₀₁₀ m₀₀₁ m₀₁₁ m₁₀₀ m₁₁₀ m₁₀₁ m₁₁₁ : ℝ}
    (e : Ends 0 p₀ p₁ (B.lossA C)) (f0 : Ends p₀ n₀₀ n₀₁ (B.lossV C)) (f1 : Ends p₁ n₁₀ n₁₁ (B.lossV C))
    (g00 : Ends n₀₀ m₀₀₀ m₀₁₀ (B.lossU C)) (g01 : Ends n₀₁ m₀₀₁ m₀₁₁ (B.lossU C))
    (g10 : Ends n₁₀ m₁₀₀ m₁₁₀ (B.lossU C)) (g11 : Ends n₁₁ m₁₀₁ m₁₁₁ (B.lossU C))
    (c000 : NClaim (tablePhi ws) B.a₀ B.u₀ B.v₀ m₀₀₀) (c010 : NClaim (tablePhi ws) B.a₀ B.u₁ B.v₀ m₀₁₀)
    (c001 : NClaim (tablePhi ws) B.a₀ B.u₀ B.v₁ m₀₀₁) (c011 : NClaim (tablePhi ws) B.a₀ B.u₁ B.v₁ m₀₁₁)
    (c100 : NClaim (tablePhi ws) B.a₁ B.u₀ B.v₀ m₁₀₀) (c110 : NClaim (tablePhi ws) B.a₁ B.u₁ B.v₀ m₁₁₀)
    (c101 : NClaim (tablePhi ws) B.a₁ B.u₀ B.v₁ m₁₀₁) (c111 : NClaim (tablePhi ws) B.a₁ B.u₁ B.v₁ m₁₁₁)
    (hx0 : ang B.a₀ ≤ x) (hx1 : x ≤ ang B.a₁) (hy0 : ang B.u₀ ≤ y) (hy1 : y ≤ ang B.u₁) (hz0 : ang B.v₀ ≤ z) (hz1 : z ≤ ang B.v₁) :
    RClaim (tablePhi ws) x y z 0 := by
  have hpi := Real.pi_pos
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := inside_real hin
  have a0 := ang_nonneg B.a₀
  have u0 := ang_nonneg B.u₀
  have v0 := ang_nonneg B.v₀
  have hLU : ∀ M : ℝ, M ≤ B.faceB C → (ang B.u₁ - ang B.u₀) ^ 2 / 8 * M ≤ B.lossU C := by
    intro M hM
    rw [Box.lossU, ang_sub hin.2.1.le]
    exact mul_le_mul_of_nonneg_left hM (by positivity)
  have hLV : ∀ M : ℝ, M ≤ B.faceB C → (ang B.v₁ - ang B.v₀) ^ 2 / 8 * M ≤ B.lossV C := by
    intro M hM
    rw [Box.lossV, ang_sub hin.2.2.1.le]
    exact mul_le_mul_of_nonneg_left hM (by positivity)
  have m0 : boundB C (circR (π / 6 + ang B.a₀)) ≤ B.faceB C := le_max_left _ _
  have m1 : boundB C (circR (π / 6 + ang B.a₁)) ≤ B.faceB C := le_max_right _ _
  have r0 : RClaim (tablePhi ws) (ang B.a₀) y z p₀ :=
    face hC hB a0 u0 w2 v0 w3 (by linarith) (hLU _ m0) (hLV _ m0) g00 g01 f0 c000 c010 c001 c011 hy0 hy1 hz0 hz1
  have r1 : RClaim (tablePhi ws) (ang B.a₁) y z p₁ :=
    face hC hB (by linarith) u0 w2 v0 w3 (by linarith) (hLU _ m1) (hLV _ m1) g10 g11 f1 c100 c110 c101 c111 hy0 hy1 hz0 hz1
  have h := hA (π / 6 + ang B.a₀) (π / 6 + ang B.a₁) y z (ang B.u₁) (ang B.v₁) (ang B.u₀ + ang B.v₀) (ang B.u₁ + ang B.v₁) p₀ p₁
    (by linarith) (by linarith) (by linarith) hy1 (by linarith) hz1 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) r0 r1 (π / 6 + x) (by linarith) (by linarith)
  refine E99Hoop.PairCert.Claim.mono h ?_
  refine e.le (by linarith) (by linarith) (by linarith) (boundA_nonneg hC hF (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)) (le_of_eq ?_)
  rw [Box.lossA, ang_sub hin.1.le, show π / 6 + ang B.a₁ - (π / 6 + ang B.a₀) = ang B.a₁ - ang B.a₀ by ring]

/-- The point lies in the box; the lower ends are strict unless they are 0. -/
structure Mem (B : Box) (x y z : ℝ) : Prop where
  x1 : x ≤ ang B.a₁
  y1 : y ≤ ang B.u₁
  z1 : z ≤ ang B.v₁
  x0 : B.a₀ = 0 ∨ ang B.a₀ < x
  y0 : B.u₀ = 0 ∨ ang B.u₀ < y
  z0 : B.v₀ = 0 ∨ ang B.v₀ < z

theorem lower {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : n = 0 ∨ ang n < x) : ang n ≤ x := by
  rcases h with rfl | h
  · rwa [ang_zero]
  · exact h.le

/-- A leaf that is out holds no sorted shape. -/
theorem out_false {B : Box} {x y z : ℝ} (h : B.Outside) (hm : Mem B x y z) (hx : 0 ≤ x) (hy : 0 ≤ y) (hyz : y ≤ z)
    (hzb : z ≤ π / 2 - 3 * x - y - z) : False := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 := hm.y0.resolve_left h1.ne'
    linarith [ang_mono h2, hm.z1]
  · have h3 := hm.z0.resolve_left h1.ne'
    have h4 := ang_mono h2
    rw [ang_add, ang_add, ang_mul, ang_mul, ang_mul, ang_full] at h4
    push_cast at h4
    linarith [lower hx hm.x0, lower hy hm.y0]

theorem leaf_claim {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hF : FourBounds ws C) (hB : LineBLemma ws C)
    (hA : LineALemma ws C) {B : Box} {w : ℕ} (h : Tree.leaf.OK (NClaim (tablePhi ws)) C w B) {x y z : ℝ} (hm : Mem B x y z) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) : RClaim (tablePhi ws) x y z 0 := by
  obtain ⟨hin, hc⟩ := h
  have c : ∀ a u v : ℕ, (a = B.a₀ ∨ a = B.a₁) → (u = B.u₀ ∨ u = B.u₁) → (v = B.v₀ ∨ v = B.v₁) →
      NClaim (tablePhi ws) a u v (B.lossA C + B.lossU C + B.lossV C) := fun a u v ha hu hv =>
    hc a (by simpa using ha) u (by simpa using hu) v (by simpa using hv)
  have e1 : Ends 0 (B.lossA C) (B.lossA C) (B.lossA C) := Or.inl ⟨by linarith, by linarith⟩
  have e2 : Ends (B.lossA C) (B.lossA C + B.lossV C) (B.lossA C + B.lossV C) (B.lossV C) := Or.inl ⟨le_rfl, le_rfl⟩
  have e3 : Ends (B.lossA C + B.lossV C) (B.lossA C + B.lossU C + B.lossV C) (B.lossA C + B.lossU C + B.lossV C) (B.lossU C) :=
    Or.inl ⟨by linarith, by linarith⟩
  exact box_claim hC hF hB hA hin e1 e2 e2 e3 e3 e3 e3 (c _ _ _ (.inl rfl) (.inl rfl) (.inl rfl)) (c _ _ _ (.inl rfl) (.inr rfl) (.inl rfl))
    (c _ _ _ (.inl rfl) (.inl rfl) (.inr rfl)) (c _ _ _ (.inl rfl) (.inr rfl) (.inr rfl)) (c _ _ _ (.inr rfl) (.inl rfl) (.inl rfl))
    (c _ _ _ (.inr rfl) (.inr rfl) (.inl rfl)) (c _ _ _ (.inr rfl) (.inl rfl) (.inr rfl)) (c _ _ _ (.inr rfl) (.inr rfl) (.inr rfl))
    (lower hx hm.x0) hm.x1 (lower hy hm.y0) hm.y1 (lower hz hm.z0) hm.z1

theorem zero_claim {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hF : FourBounds ws C) (hB : LineBLemma ws C)
    (hA : LineALemma ws C) {B : Box} {w : ℕ} (h : Tree.zero.OK (NClaim (tablePhi ws)) C w B) {x y z : ℝ} (hm : Mem B x y z) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) : RClaim (tablePhi ws) x y z 0 := by
  obtain ⟨hin, ha, hu, hv, c100, c010, c001, c110, c101, c011, c111⟩ := h
  have c000 : NClaim (tablePhi ws) 0 0 0 0 := by
    have h := claim_rhomb ws
    rw [NClaim, ang_zero]
    simpa only [add_zero] using h
  have d000 : NClaim (tablePhi ws) B.a₀ B.u₀ B.v₀ 0 := by rw [ha, hu, hv]; exact c000
  have d010 : NClaim (tablePhi ws) B.a₀ B.u₁ B.v₀ (4 * B.lossU C) := by rw [ha, hv]; exact c010
  have d001 : NClaim (tablePhi ws) B.a₀ B.u₀ B.v₁ (4 * B.lossV C) := by rw [ha, hu]; exact c001
  have d011 : NClaim (tablePhi ws) B.a₀ B.u₁ B.v₁ (4 * (B.lossU C + B.lossV C)) := by rw [ha]; exact c011
  have d100 : NClaim (tablePhi ws) B.a₁ B.u₀ B.v₀ (4 * B.lossA C) := by rw [hu, hv]; exact c100
  have d110 : NClaim (tablePhi ws) B.a₁ B.u₁ B.v₀ (4 * (B.lossA C + B.lossU C)) := by rw [hv]; exact c110
  have d101 : NClaim (tablePhi ws) B.a₁ B.u₀ B.v₁ (4 * (B.lossA C + B.lossV C)) := by rw [hu]; exact c101
  have hx0 := lower hx hm.x0
  have hy0 := lower hy hm.y0
  have hz0 := lower hz hm.z0
  refine box_claim hC hF hB hA hin (p₀ := 0) (p₁ := 4 * B.lossA C) (n₀₀ := 0) (n₀₁ := 4 * B.lossV C) (n₁₀ := 4 * B.lossA C)
    (n₁₁ := 4 * (B.lossA C + B.lossV C)) (m₀₀₀ := 0) (m₀₁₀ := 4 * B.lossU C) (m₀₀₁ := 4 * B.lossV C) (m₀₁₁ := 4 * (B.lossU C + B.lossV C))
    (m₁₀₀ := 4 * B.lossA C) (m₁₁₀ := 4 * (B.lossA C + B.lossU C)) (m₁₀₁ := 4 * (B.lossA C + B.lossV C))
    (m₁₁₁ := 4 * (B.lossA C + B.lossU C + B.lossV C)) (.inr ⟨?_, ?_⟩) (.inr ⟨?_, ?_⟩) (.inr ⟨?_, ?_⟩) (.inr ⟨?_, ?_⟩) (.inr ⟨?_, ?_⟩)
    (.inr ⟨?_, ?_⟩) (.inr ⟨?_, ?_⟩) d000 d010 d001 d011 d100 d110 d101 c111 hx0 hm.x1 hy0 hm.y1 hz0 hm.z1
  all_goals linarith

/-- **Round the unit triangle:** the two squares on the last level, then the ray to the unit triangle. -/
theorem tip_claim {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hs : ClaimSymm (tablePhi ws)) (hB : LineBLemma ws C)
    (hT : TipLineLemma ws C) {w : ℕ} (h : TipOK (NClaim (tablePhi ws)) C w) {x y z : ℝ} (hx : 0 ≤ x) (hxw : π / 6 - ang w ≤ x) (hy : 0 ≤ y)
    (hyz : y ≤ z) (hzb : z ≤ π / 2 - 3 * x - y - z) : RClaim (tablePhi ws) x y z 0 := by
  have hpi := Real.pi_pos
  obtain ⟨hw, hw8, c0, c1, c2⟩ := h
  have hd := ang_pos hw
  have hle : w ≤ 2 ^ 20 := hw8.trans (by norm_num)
  have hd8 : 3 * ang w ≤ 1 / 1000 := by
    have h1 := ang_mono hw8
    have h2 : ang (2 ^ 8) = π / 6 / 4096 := by
      rw [ang]
      norm_num
      ring
    rw [h2] at h1
    linarith [Real.pi_lt_four]
  have hlev : ang (2 ^ 20 - w) = π / 6 - ang w := by rw [ang_sub hle, ang_full]
  rcases eq_or_lt_of_le (show 0 ≤ π / 2 - 3 * x by linarith) with h0 | h0
  · -- the unit triangle itself
    have ex : x = π / 6 := by linarith
    have ey : y = 0 := by linarith
    have ez : z = 0 := by linarith
    subst ex ey ez
    have h1 := claim_unit ws
    rw [RClaim, show π / 6 + π / 6 = π / 3 by ring, add_zero]
    exact h1
  -- the level
  set d := ang w with hdd
  have hxl : 0 ≤ π / 6 - d := by linarith [Real.pi_gt_three]
  have L : ∀ p q : ℝ, 0 ≤ p → p ≤ d → 0 ≤ q → q ≤ 2 * d →
      RClaim (tablePhi ws) (π / 6 - d) p q ((3 * d) ^ 2 * (boundTip C / 2)) := by
    intro p q hp0 hp1 hq0 hq1
    set M := boundB C (circR (π / 6 + (π / 6 - d))) with hM
    set m := (3 * d) ^ 2 * (boundTip C / 2) with hm
    have need : tipNeed C w = m + d ^ 2 / 8 * M + d ^ 2 / 8 * M := by
      rw [tipNeed, hlev, ← hdd, ← hM, hm]
      ring
    have k00 : RClaim (tablePhi ws) (π / 6 - d) 0 0 (m + d ^ 2 / 8 * M + d ^ 2 / 8 * M) := by
      rw [← need, ← hlev, ← ang_zero]
      exact c0
    have k01 : RClaim (tablePhi ws) (π / 6 - d) 0 d (m + d ^ 2 / 8 * M + d ^ 2 / 8 * M) := by
      rw [← need, ← hlev, ← ang_zero]
      exact c1
    have k11 : RClaim (tablePhi ws) (π / 6 - d) d d (m + d ^ 2 / 8 * M + d ^ 2 / 8 * M) := by
      rw [← need, ← hlev]
      exact c2
    have k10 : RClaim (tablePhi ws) (π / 6 - d) d 0 (m + d ^ 2 / 8 * M + d ^ 2 / 8 * M) := hs _ _ _ _ k01
    have k02 : RClaim (tablePhi ws) (π / 6 - d) 0 (2 * d) (m + d ^ 2 / 8 * M + d ^ 2 / 8 * M) := by
      have h1 := E99Hoop.PairCert.Claim.rot k10
      rwa [show π - (π / 6 + (π / 6 - d) + d) - (π / 6 + (π / 6 - d) + 0) = π / 6 + (π / 6 - d) + 2 * d by ring] at h1
    have k12 : RClaim (tablePhi ws) (π / 6 - d) d (2 * d) (m + d ^ 2 / 8 * M + d ^ 2 / 8 * M) := by
      have h1 := E99Hoop.PairCert.Claim.rot k01
      rwa [show π - (π / 6 + (π / 6 - d) + 0) - (π / 6 + (π / 6 - d) + d) = π / 6 + (π / 6 - d) + 2 * d by ring] at h1
    have e1 : Ends m (m + d ^ 2 / 8 * M) (m + d ^ 2 / 8 * M) (d ^ 2 / 8 * M) := .inl ⟨le_rfl, le_rfl⟩
    have e2 : Ends (m + d ^ 2 / 8 * M) (m + d ^ 2 / 8 * M + d ^ 2 / 8 * M) (m + d ^ 2 / 8 * M + d ^ 2 / 8 * M) (d ^ 2 / 8 * M) :=
      .inl ⟨le_rfl, le_rfl⟩
    have l1 : (d - 0) ^ 2 / 8 * M ≤ d ^ 2 / 8 * M := by rw [sub_zero]
    have l2 : (2 * d - d) ^ 2 / 8 * M ≤ d ^ 2 / 8 * M := by rw [show 2 * d - d = d by ring]
    rcases le_total q d with hqd | hqd
    · exact face hC hB hxl le_rfl hd le_rfl hd (by linarith) l1 l1 e2 e2 e1 k00 k10 k01 k11 hp0 hp1 hq0 hqd
    · exact face hC hB hxl le_rfl hd hd.le (by linarith : d < 2 * d) (by linarith) l1 l2 e2 e2 e1 k01 k11 k02 k12 hp0 hp1 hqd hq1
  -- the ray
  set σ := π / 2 - 3 * x with hσ
  have hσ0 : σ ≠ 0 := h0.ne'
  have t1 : σ * (y / σ) = y := by field_simp
  have t2 : σ * (z / σ) = z := by field_simp
  have b0 : 0 ≤ y / σ := by positivity
  have b1 : y / σ ≤ z / σ := by gcongr
  have b2 : z / σ ≤ 1 - y / σ - z / σ := by
    have h1 : z / σ ≤ (σ - y - z) / σ := by gcongr
    rwa [sub_div, sub_div, div_self hσ0] at h1
  have key := L (3 * d * (y / σ)) (3 * d * (z / σ)) (by positivity) (by nlinarith) (mul_nonneg (by linarith) (b0.trans b1)) (by nlinarith)
  have h2 := hT (3 * d) (y / σ) (z / σ) ((3 * d) ^ 2 * (boundTip C / 2)) (by linarith) hd8 b0 b1 b2
    (by
      rw [show π / 3 - 3 * d / 3 = π / 6 + (π / 6 - d) by ring]
      exact key) σ h0.le (by linarith)
  rw [t1, t2, show π / 3 - σ / 3 = π / 6 + x by rw [hσ]; ring] at h2
  refine E99Hoop.PairCert.Claim.mono h2 ?_
  have h3 : σ / (3 * d) * ((3 * d) ^ 2 * (boundTip C / 2)) = σ * (3 * d) * boundTip C / 2 := by
    field_simp
  rw [h3]
  nlinarith [mul_nonneg (boundTip_nonneg hC) (sq_nonneg σ)]

/-- **Down the tree.** -/
theorem tree_claim {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hF : FourBounds ws C) (hs : ClaimSymm (tablePhi ws))
    (hB : LineBLemma ws C) (hA : LineALemma ws C) (hT : TipLineLemma ws C) {w : ℕ} (htip : TipOK (NClaim (tablePhi ws)) C w) {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hyz : y ≤ z) (hzb : z ≤ π / 2 - 3 * x - y - z) :
    ∀ (T : Tree) (B : Box), T.OK (NClaim (tablePhi ws)) C w B → Mem B x y z → RClaim (tablePhi ws) x y z 0 := by
  intro T
  induction T with
  | out => exact fun B h hm => (out_false h hm hx hy hyz hzb).elim
  | tip =>
    intro B h hm
    have h1 := ang_mono (show 2 ^ 20 ≤ B.a₀ + w from h)
    rw [ang_add, ang_full] at h1
    exact tip_claim hC hs hB hT htip hx (by linarith [lower hx hm.x0]) hy hyz hzb
  | leaf => exact fun B h hm => leaf_claim hC hF hB hA h hm hx hy (hy.trans hyz)
  | zero => exact fun B h hm => zero_claim hC hF hB hA h hm hx hy (hy.trans hyz)
  | cutA c l r hl hr =>
    intro B h hm
    rcases le_or_gt x (ang c) with h1 | h1
    · exact hl _ h.1 ⟨h1, hm.y1, hm.z1, hm.x0, hm.y0, hm.z0⟩
    · exact hr _ h.2 ⟨hm.x1, hm.y1, hm.z1, .inr h1, hm.y0, hm.z0⟩
  | cutU c l r hl hr =>
    intro B h hm
    rcases le_or_gt y (ang c) with h1 | h1
    · exact hl _ h.1 ⟨hm.x1, h1, hm.z1, hm.x0, hm.y0, hm.z0⟩
    · exact hr _ h.2 ⟨hm.x1, hm.y1, hm.z1, hm.x0, .inr h1, hm.z0⟩
  | cutV c l r hl hr =>
    intro B h hm
    rcases le_or_gt z (ang c) with h1 | h1
    · exact hl _ h.1 ⟨hm.x1, hm.y1, h1, hm.x0, hm.y0, hm.z0⟩
    · exact hr _ h.2 ⟨hm.x1, hm.y1, hm.z1, hm.x0, hm.y0, .inr h1⟩

/-- The tree with one kind of claim is the tree with another, when the second follows for the admissible shapes. -/
theorem ok_mono {cl cl' : ℕ → ℕ → ℕ → ℝ → Prop} {C : StepConst} {w : ℕ}
    (hg : ∀ (a b₁ b₂ : ℕ) (m : ℝ), 3 * a + b₁ + b₂ ≤ 3 * 2 ^ 20 → cl a b₁ b₂ m → cl' a b₁ b₂ m) :
    ∀ (T : Tree) (B : Box), T.OK cl C w B → T.OK cl' C w B := by
  intro T
  induction T with
  | out => exact fun B h => h
  | tip => exact fun B h => h
  | leaf =>
    rintro B ⟨hin, h⟩
    refine ⟨hin, fun a ha u hu v hv => hg _ _ _ _ ?_ (h a ha u hu v hv)⟩
    obtain ⟨h1, h2, h3, h4, -, -⟩ := hin
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hu hv
    omega
  | zero =>
    rintro B ⟨hin, ha, hu, hv, c1, c2, c3, c4, c5, c6, c7⟩
    refine ⟨hin, ha, hu, hv, hg _ _ _ _ ?_ c1, hg _ _ _ _ ?_ c2, hg _ _ _ _ ?_ c3, hg _ _ _ _ ?_ c4, hg _ _ _ _ ?_ c5, hg _ _ _ _ ?_ c6,
      hg _ _ _ _ ?_ c7⟩
    all_goals
      obtain ⟨h1, h2, h3, h4, -, -⟩ := hin
      omega
  | cutA c l r hl hr => exact fun B h => ⟨hl _ h.1, hr _ h.2⟩
  | cutU c l r hl hr => exact fun B h => ⟨hl _ h.1, hr _ h.2⟩
  | cutV c l r hl hr => exact fun B h => ⟨hl _ h.1, hr _ h.2⟩

end Tree_

open Tree_ in
/-- **All sorted shapes** from the certificate, the grid lemma `hg` and the three line lemmas. -/
theorem sortedCert_of_lemmas {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hF : FourBounds ws C) (hs : ClaimSymm (tablePhi ws))
    (hg : ∀ (a b₁ b₂ : ℕ) (m : ℝ), 3 * a + b₁ + b₂ ≤ 3 * 2 ^ 20 → GridMargin ws C a b₁ b₂ m → NClaim (tablePhi ws) a b₁ b₂ m)
    (hB : LineBLemma ws C) (hA : LineALemma ws C) (hT : TipLineLemma ws C) (hc : Certificate ws C) : SortedCert (tablePhi ws) := by
  obtain ⟨w, T, ⟨hw, hw8, c0, c1, c2⟩, hOK⟩ := hc
  have hw20 : w ≤ 2 ^ 20 := hw8.trans (by norm_num)
  have htip : TipOK (NClaim (tablePhi ws)) C w :=
    ⟨hw, hw8, hg _ _ _ _ (by omega) c0, hg _ _ _ _ (by omega) c1, hg _ _ _ _ (by omega) c2⟩
  intro x y ω α A₁ A₂ A₃ _ _ _ _ _ _ hsh h12 h23
  obtain ⟨h0, h1, h2, h3, hsum⟩ := hsh
  have e3 : A₃ = π - A₁ - A₂ := by linarith
  subst e3
  have hroot : Mem root (α - π / 6) (A₁ - α) (A₂ - α) := by
    have r1 : ang (3 * 2 ^ 19) = π / 4 := by
      rw [ang]
      norm_num
      ring
    refine ⟨?_, ?_, ?_, .inl rfl, .inl rfl, .inl rfl⟩
    · change α - π / 6 ≤ ang (2 ^ 20)
      rw [ang_full]
      linarith
    · change A₁ - α ≤ ang (3 * 2 ^ 19)
      rw [r1]
      linarith
    · change A₂ - α ≤ ang (3 * 2 ^ 19)
      rw [r1]
      linarith
  have h := tree_claim hC hF hs hB hA hT htip (by linarith) (by linarith) (by linarith) (by linarith) T root (ok_mono hg T root hOK) hroot
  rw [RClaim, show π / 6 + (α - π / 6) = α by ring, show α + (A₁ - α) = A₁ by ring, show α + (A₂ - α) = A₂ by ring] at h
  have h4 := h (x • e 0 + y • e (π / 3)) ω
  rwa [sub_zero, excess] at h4

end

end E99Hoop.Sound
