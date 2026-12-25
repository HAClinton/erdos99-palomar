module

public import E99Hoop.Slim.S04.PanRec
public import E99Hoop.Slim.S04.Tip5Def
public import E99Hoop.Slim.S18.CellLe

@[expose] public section

/-!
# From the tests of a panel near a tip to its record

* `cellT`: `cellLe` with a bound of the fourth derivative of `fL` in the turn at the point itself (`TurnB`) in the place of `C.d4tot`;
* `TPan_.cell_claimT`: `Pan_.cell_claim` with it;
* **`panStmtT`**: `panStmt` with the turn error `K.bd` of a tip (`TipK.Ok` is a hypothesis; no `CellLe` needed).
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound

set_option autoImplicit false

namespace E99Hoop.Slim.S04.Tip5

noncomputable section

/-- The tensor step with a bound of the fourth derivative in the turn at the point, step `d`. -/
theorem TPan_.cell_step {ws : List WaveCoef} {O : ℝ²} {α ω₀ d m B M₁ M₃ : ℝ} {n : ℕ} {rx ry : List Row} {p q Kx νx p' q' Ky νy : ℝ} {lx hx ly hy : ℤ}
    (hn : 0 < n) (Rx : Rule rx p q Kx νx lx hx) (Ry : Rule ry p' q' Ky νy ly hy) (hν : 0 ≤ νx) (hM₁ : 0 ≤ M₁) (hM₃ : 0 ≤ M₃) (hd : 0 ≤ d)
    (h1 : SideFour ws O (circR α) (2 * α + d * min (lx : ℝ) (ly : ℝ)) (2 * α + d * max (hx : ℝ) (hy : ℝ)) M₁)
    (h3 : SideFour ws O (circR α) (2 * π - 4 * α - d * ((hx : ℝ) + (hy : ℝ))) (2 * π - 4 * α - d * ((lx : ℝ) + (ly : ℝ))) M₃)
    (ht : ∀ ρ ∈ rx, ∀ σ ∈ ry, ∀ t : ℤ, ((Row.ctl t).app fun i : ℤ => ρ.app fun j : ℤ => σ.app fun k : ℤ =>
      fL ws O α (ω₀ + 2 * π / (n : ℝ) * (i : ℝ)) (d * (j : ℝ)) (d * (k : ℝ))) ≤ -m)
    {x y : ℝ} (x0 : p ≤ x) (x1 : x ≤ q) (y0 : p' ≤ y) (y1 : y ≤ q') (hB : TurnB ws α (d * x / 2) (d * y / 2) B) (t : ℝ) :
    fL ws O α t (d * x) (d * y) ≤ -m + errT B (M₁ + M₃) n d Kx νx Ky := by
  have hpi := Real.pi_pos
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hη : 0 < 2 * π / (n : ℝ) := by positivity
  have core : ∀ i : ℤ, ((Row.ctl i).app fun i' : ℤ => fL ws O α (ω₀ + 2 * π / (n : ℝ) * (i' : ℝ)) (d * x) (d * y)) ≤
      -m + 5 / 3 * (Kx + νx * Ky) * d ^ 4 * (M₁ + M₃) := fun i => E99Hoop.Slim.S18.cell_core Rx Ry hν hM₁ hM₃ hd h1 h3 ht x0 x1 y0 y1 i
  obtain ⟨F1, F2, F3, F4, hc, hb⟩ := hB O
  have e : ∀ s : ℝ, fL ws O α s (d * x) (d * y) = fL ws O α s (2 * (d * x / 2)) (2 * (d * y / 2)) := by
    intro s
    rw [show 2 * (d * x / 2) = d * x by ring, show 2 * (d * y / 2) = d * y by ring]
  have hc2 := hc.congr e
  have hsp : E99Hoop.Slim.S01.SplineLE (fun j : ℤ => fL ws O α (ω₀ + 2 * π / (n : ℝ) * (j : ℝ)) (d * x) (d * y))
      (-m + 5 / 3 * (Kx + νx * Ky) * d ^ 4 * (M₁ + M₃)) := by
    intro j
    have k := core j
    rw [E99Hoop.Slim.S18.cellCtl_app] at k
    exact k
  refine (E99Hoop.Slim.S01.le_of_splineLE hc2 hb ω₀ _ hη hsp t).trans (le_of_eq ?_)
  unfold errT
  ring

/-- **The analysis of one rectangle near a tip**: `CellLe` with a bound `B` of the fourth derivative of `fL` in the turn at the point. -/
theorem cellT {ws : List WaveCoef} {O : ℝ²} {α ω₀ m B M₁ M₃ : ℝ} {n g : ℕ} {rx ry : List Row} {p q Kx νx p' q' Ky νy : ℝ} {lx hx ly hy : ℤ}
    (hn : 0 < n) (Rx : Rule rx p q Kx νx lx hx) (Ry : Rule ry p' q' Ky νy ly hy) (hν : 0 ≤ νx) (hM₁ : 0 ≤ M₁) (hM₃ : 0 ≤ M₃)
    (h1 : SideFour ws O (circR α) (2 * α + 2 * ang g * min (lx : ℝ) (ly : ℝ)) (2 * α + 2 * ang g * max (hx : ℝ) (hy : ℝ)) M₁)
    (h3 : SideFour ws O (circR α) (2 * π - 4 * α - 2 * ang g * ((hx : ℝ) + (hy : ℝ))) (2 * π - 4 * α - 2 * ang g * ((lx : ℝ) + (ly : ℝ))) M₃)
    (ht : ∀ ρ ∈ rx, ∀ σ ∈ ry, ∀ t : ℤ, testVal ws O α ω₀ n g ρ σ t ≤ -m)
    {x y : ℝ} (x0 : p ≤ x) (x1 : x ≤ q) (y0 : p' ≤ y) (y1 : y ≤ q') (hB : TurnB ws α (2 * ang g * x / 2) (2 * ang g * y / 2) B) (t : ℝ) :
    fL ws O α t (2 * ang g * x) (2 * ang g * y) ≤ -m + errT B (M₁ + M₃) n (2 * ang g) Kx νx Ky :=
  TPan_.cell_step hn Rx Ry hν hM₁ hM₃ (by linarith [Tree_.ang_nonneg g]) h1 h3 ht x0 x1 y0 y1 hB t

namespace TPan_

/- ### Monotony -/

theorem TurnB.mono {ws : List WaveCoef} {α b₁ b₂ B B' : ℝ} (h : TurnB ws α b₁ b₂ B) (hB : B ≤ B') : TurnB ws α b₁ b₂ B' := by
  intro O
  obtain ⟨F1, F2, F3, F4, hc, hb⟩ := h O
  exact ⟨F1, F2, F3, F4, hc, fun t => (hb t).trans hB⟩

theorem reg_mono {K : TipK} {α s s' : ℝ} (h : K.Reg α s) (hs : s' ≤ s) : K.Reg α s' := by
  unfold TipK.Reg at h ⊢
  by_cases hz : K.zero = true
  · rw [if_pos hz] at h ⊢
    exact ⟨h.1, hs.trans h.2⟩
  · rw [if_neg hz] at h ⊢
    exact h

theorem bd_mono (K : TipK) (α : ℝ) {s s' : ℝ} (hs : s' ≤ s) : K.bd α s' ≤ K.bd α s := by
  unfold TipK.bd
  have := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) K.kb)
  linarith

theorem errT_mono (B : ℝ) {M d K K' ν ν' L L' : ℝ} (n : ℕ) (hM : 0 ≤ M) (hν0 : 0 ≤ ν) (hL0 : 0 ≤ L) (hK : K ≤ K') (hν : ν ≤ ν') (hL : L ≤ L') :
    errT B M n d K ν L ≤ errT B M n d K' ν' L' := by
  have h1 : K + ν * L ≤ K' + ν' * L' := add_le_add hK (mul_le_mul hν hL hL0 (hν0.trans hν))
  have h2 : 5 / 3 * (K + ν * L) ≤ 5 / 3 * (K' + ν' * L') := mul_le_mul_of_nonneg_left h1 (by norm_num)
  have h3 : 5 / 3 * (K + ν * L) * d ^ 4 * M ≤ 5 / 3 * (K' + ν' * L') * d ^ 4 * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) hM
  unfold errT
  linarith

/- ### One cell -/

/-- **One cell of a panel:** two rules whose rows, nodes and constants lie within those of the panel give the claim at every point they govern; `B` bounds the
fourth derivative in the turn at this point. -/
theorem cell_claimT (hP : PosStmt) {ws : List WaveCoef} {s : List ℤ} {N D : ℕ} (hN : s.length + D ≤ N)
    (hs : ∀ i ≤ D, 0 < kb s i) (hD : ∀ w ∈ ws, w.p.natAbs ≤ D ∧ w.q.natAbs ≤ D) {p : Pan} {m' : ℕ}
    (hH : p.Holds (ws.map (chg s)) N) (hn : 0 < p.n) {α : ℝ} (hα : π / 6 + ang p.a = α) {B M₁ M₃ : ℝ} (hM₁ : 0 ≤ M₁) (hM₃ : 0 ≤ M₃)
    (S1 : ∀ O : ℝ², SideFour (ws.map (chg s)) O (circR α) (2 * α + 2 * ang p.g * min (p.lx : ℝ) (p.ly : ℝ))
      (2 * α + 2 * ang p.g * max (p.hx : ℝ) (p.hy : ℝ)) M₁)
    (S3 : ∀ O : ℝ², SideFour (ws.map (chg s)) O (circR α) (2 * π - 4 * α - 2 * ang p.g * ((p.hx : ℝ) + (p.hy : ℝ)))
      (2 * π - 4 * α - 2 * ang p.g * ((p.lx : ℝ) + (p.ly : ℝ))) M₃)
    (hE : (m' : ℝ) / 2 ^ 60 + errT B (M₁ + M₃) p.n (2 * ang p.g) ((p.Kx : ℝ) / 1152) ((p.νx : ℝ) / 9) ((p.Ky : ℝ) / 1152) ≤ (p.m : ℝ) / 2 ^ 60)
    {rx ry : List Row} {P Q Kx νx P' Q' Ky νy : ℝ} {lx hx ly hy : ℤ} (Rx : Rule rx P Q Kx νx lx hx) (Ry : Rule ry P' Q' Ky νy ly hy)
    (kx0 : 0 ≤ Kx) (kx : Kx ≤ (p.Kx : ℝ) / 1152) (nx0 : 0 ≤ νx) (nx : νx ≤ (p.νx : ℝ) / 9) (ky0 : 0 ≤ Ky) (ky : Ky ≤ (p.Ky : ℝ) / 1152)
    (ilx : (p.lx : ℤ) ≤ lx) (ihx : hx ≤ (p.hx : ℤ)) (ily : (p.ly : ℤ) ≤ ly) (ihy : hy ≤ (p.hy : ℤ))
    (hrx : ∀ ρ ∈ rx, ρ ∈ p.rx) (hry : ∀ σ ∈ ry, σ ∈ p.ry) {X Y b₁ b₂ : ℝ} (X0 : P ≤ X) (X1 : X ≤ Q) (Y0 : P' ≤ Y) (Y1 : Y ≤ Q')
    (e1 : ang p.g * X = b₁) (e2 : ang p.g * Y = b₂) (hsh : AngleShape α (α + b₁) (α + b₂) (π - (α + b₁) - (α + b₂)))
    (hB : TurnB (ws.map (chg s)) α b₁ b₂ B) :
    Tree_.RClaim (tablePhi ws) (ang p.a) b₁ b₂ ((m' : ℝ) / 2 ^ 60) := by
  rw [Tree_.RClaim, Claim, hα]
  rw [Pan.Holds, LevelTests, hα] at hH
  obtain ⟨ω₀, hT⟩ := hH
  intro O ω
  refine hP s N D hN hs ws hD _ _ _ ω _ (fun x y hx0 hy0 => ?_) O
  have ht := hT x y hx0 hy0
  have hd : 0 ≤ 2 * ang p.g := by linarith [Tree_.ang_nonneg p.g]
  have jlx : (p.lx : ℝ) ≤ (lx : ℝ) := by exact_mod_cast ilx
  have jhx : (hx : ℝ) ≤ (p.hx : ℝ) := by exact_mod_cast ihx
  have jly : (p.ly : ℝ) ≤ (ly : ℝ) := by exact_mod_cast ily
  have jhy : (hy : ℝ) ≤ (p.hy : ℝ) := by exact_mod_cast ihy
  have q1 := mul_le_mul_of_nonneg_left (min_le_min jlx jly) hd
  have q2 := mul_le_mul_of_nonneg_left (max_le_max jhx jhy) hd
  have q3 := mul_le_mul_of_nonneg_left (add_le_add jhx jhy) hd
  have q4 := mul_le_mul_of_nonneg_left (add_le_add jlx jly) hd
  have hB' : TurnB (ws.map (chg s)) α (2 * ang p.g * X / 2) (2 * ang p.g * Y / 2) B := by
    rw [show 2 * ang p.g * X / 2 = b₁ by linarith, show 2 * ang p.g * Y / 2 = b₂ by linarith]
    exact hB
  have k := cellT (ws := ws.map (chg s)) (O := gridN N x y) (ω₀ := ω₀) (m := (p.m : ℝ) / 2 ^ 60) hn Rx Ry nx0
    hM₁ hM₃ (Pan_.SideFour.mono (S1 _) (by linarith) (by linarith)) (Pan_.SideFour.mono (S3 _) (by linarith) (by linarith))
    (fun ρ hρ σ hσ t => ht (ρ, σ) (Pan_.mem_L p (hrx ρ hρ) (hry σ hσ)) t) X0 X1 Y0 Y1 hB' (ω - 2 * α - 2 * b₂)
  have f := flStmt (ws.map (chg s)) (gridN N x y) α b₁ b₂ (ω - 2 * α - 2 * b₂) hsh
  rw [show ω - 2 * α - 2 * b₂ + 2 * α + 2 * b₂ = ω by ring] at f
  rw [show 2 * ang p.g * X = 2 * b₁ by linarith, show 2 * ang p.g * Y = 2 * b₂ by linarith, f] at k
  have hm := errT_mono B (d := 2 * ang p.g) p.n (add_nonneg hM₁ hM₃) nx0 ky0 kx nx ky
  linarith

end TPan_

/-- **From the kernel's tests of a panel to its record, near a tip:** `panStmt` with the turn error `K.bd`. -/
theorem panStmtT (hS : SideFourStmt) (hP : PosStmt) (h0 : Rule (rowsOf 0) 0 1 (1 / 24) 2 0 3)
    (h1 : Rule (rowsOf 1) 1 2 (35 / 1152) 2 0 4)
    (h2 : ∀ j : ℕ, 2 ≤ j → Rule (rowsOf j) j (j + 1) (35 / 1152) (5 / 3) (j - 2) (j + 3)) {ws : List WaveCoef} {C : StepConst}
    {s : List ℤ} {N D : ℕ} (hN : s.length + D ≤ N) (hs : ∀ i ≤ D, 0 < kb s i) (hD : ∀ w ∈ ws, w.p.natAbs ≤ D ∧ w.q.natAbs ≤ D)
    (hk : ∀ w ∈ ws, 2 / √3 ≤ ‖w.k‖) (hF : FourBounds (ws.map (chg s)) C) {K : TipK} (hK : K.Ok (ws.map (chg s))) :
    ∀ (p : Pan) (m' : ℕ), p.Holds (ws.map (chg s)) N → p.ErrT C K m' → (p.toRec m').Claim (tablePhi ws) := by
  intro p m' hH hE
  obtain ⟨hn, hg, ha, hj, hk', hle, hreg, M₁, M₃, hM₁, hM₃, L1, L3, hm⟩ := hE
  intro y z hy0 hy1 hz0 hz1 hsum
  have ra : (p.toRec m').a = p.a := by
    unfold Pan.toRec
    split_ifs <;> rfl
  have rm : (p.toRec m').m = m' := by
    unfold Pan.toRec
    split_ifs <;> rfl
  rw [ra] at hsum ⊢
  rw [rm]
  have y0 : 0 ≤ y := (Tree_.ang_nonneg _).trans hy0
  have z0 : 0 ≤ z := (Tree_.ang_nonneg _).trans hz0
  have a0 := Tree_.ang_nonneg p.a
  have g0 : 0 < ang p.g := Tree_.ang_pos hg
  have hpi := Real.pi_pos
  obtain ⟨α, hα⟩ : ∃ α : ℝ, π / 6 + ang p.a = α := ⟨_, rfl⟩
  have hsh : AngleShape α (α + y) (α + z) (π - (α + y) - (α + z)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨-, -, hR, hR1, -, -, -, -⟩ := hsh.basic
  rw [hα] at L1 L3 hm hreg
  have hyz : y + z ≤ ang (sTop p) := by
    have eu : (p.toRec m').u₁ = (p.toRec 0).u₁ := by
      unfold Pan.toRec
      split_ifs <;> rfl
    have ev : (p.toRec m').v₁ = (p.toRec 0).v₁ := by
      unfold Pan.toRec
      split_ifs <;> rfl
    rw [eu] at hy1
    rw [ev] at hz1
    unfold sTop
    rw [Tree_.ang_add]
    exact add_le_add hy1 hz1
  have hB : TurnB (ws.map (chg s)) α y z (K.bd α (ang (sTop p))) := TPan_.TurnB.mono (hK α y z hsh (TPan_.reg_mono hreg hyz)) (TPan_.bd_mono K α hyz)
  have hkw : ∀ w ∈ ws.map (chg s), 2 / √3 ≤ ‖w.k‖ := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    exact hk v hv
  have hlx : p.lx ≤ p.hx := by
    unfold Pan.lx Pan.hx
    split_ifs <;> omega
  have hly : p.ly ≤ p.hy := by
    unfold Pan.ly Pan.hy
    split_ifs <;> omega
  have hle' : 2 * p.a + p.g * (p.lx + p.ly) ≤ 4 * 2 ^ 20 :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left p.g (Nat.add_le_add hlx hly)) _).trans hle
  have u1 : ∀ k : ℕ, 2 * ang (2 ^ 20 + p.a + p.g * k) = 2 * α + 2 * ang p.g * (k : ℝ) := by
    intro k
    rw [Tree_.ang_add, Tree_.ang_add, Tree_.ang_full, Pan_.ang_mul', ← hα]
    ring
  have u3 : ∀ k l : ℕ, 2 * p.a + p.g * (k + l) ≤ 4 * 2 ^ 20 →
      2 * ang (4 * 2 ^ 20 - (2 * p.a + p.g * (k + l))) = 2 * π - 4 * α - 2 * ang p.g * ((k : ℝ) + (l : ℝ)) := by
    intro k l h
    rw [Tree_.ang_sub h, Tree_.ang_mul 4, Tree_.ang_full, Tree_.ang_add, Tree_.ang_mul 2, Pan_.ang_mul', ← hα]
    push_cast
    ring
  have S1 : ∀ O : ℝ², SideFour (ws.map (chg s)) O (circR α) (2 * α + 2 * ang p.g * min (p.lx : ℝ) (p.ly : ℝ))
      (2 * α + 2 * ang p.g * max (p.hx : ℝ) (p.hy : ℝ)) M₁ := by
    intro O
    have h := hS _ C hF hkw O _ _ _ M₁ hR hR1 L1
    rw [u1, u1, Nat.cast_min, Nat.cast_max] at h
    exact h
  have S3 : ∀ O : ℝ², SideFour (ws.map (chg s)) O (circR α) (2 * π - 4 * α - 2 * ang p.g * ((p.hx : ℝ) + (p.hy : ℝ)))
      (2 * π - 4 * α - 2 * ang p.g * ((p.lx : ℝ) + (p.ly : ℝ))) M₃ := by
    intro O
    have h := hS _ C hF hkw O _ _ _ M₃ hR hR1 L3
    rw [u3 _ _ hle, u3 _ _ hle'] at h
    exact h
  have ex : ang p.g * (y / ang p.g) = y := mul_div_cancel₀ _ g0.ne'
  have ez : ang p.g * (z / ang p.g) = z := mul_div_cancel₀ _ g0.ne'
  have lo : ∀ {k : ℕ} {x : ℝ}, ang (p.g * k) ≤ x → (k : ℝ) ≤ x / ang p.g := by
    intro k x h
    rw [Pan_.ang_mul'] at h
    rw [le_div_iff₀ g0]
    linarith
  have up : ∀ {k : ℕ} {x : ℝ}, x ≤ ang (p.g * k) → x / ang p.g ≤ (k : ℝ) := by
    intro k x h
    rw [Pan_.ang_mul'] at h
    rw [div_le_iff₀ g0]
    linarith
  by_cases k0 : p.kind = 0
  · rw [Pan.toRec, if_pos k0] at hy0 hy1 hz0 hz1
    have y1 := up hy1
    have z1 := up hz1
    rw [Nat.cast_add, Nat.cast_one] at y1 z1
    obtain ⟨rx, P, Q, Kx, νx, lx, hx, Rx, kx0, kx, nx0, nx, ilx, ihx, hrx, X0, X1⟩ := Pan_.cellRule h0 h1 h2 hj (lo hy0) y1
    obtain ⟨ry, P', Q', Ky, νy, ly, hy, Ry, ky0, ky, -, -, ily, ihy, hry, Y0, Y1⟩ := Pan_.cellRule h0 h1 h2 hk' (lo hz0) z1
    refine TPan_.cell_claimT hP hN hs hD hH hn hα hM₁ hM₃ S1 S3 hm Rx Ry kx0 ?_ nx0 ?_ ky0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ X0 X1 Y0 Y1 ex ez hsh hB
    · rw [Pan.Kx, if_pos k0]
      exact kx
    · rw [Pan.νx, if_pos k0]
      exact nx
    · rw [Pan.Ky, if_pos k0]
      exact ky
    · rw [Pan.lx, if_pos k0]
      exact ilx
    · rw [Pan.hx, if_pos k0]
      exact ihx
    · rw [Pan.ly, if_pos k0]
      exact ily
    · rw [Pan.hy, if_pos k0]
      exact ihy
    · rw [Pan.rx, if_pos k0]
      exact hrx
    · rw [Pan.ry, if_pos k0]
      exact hry
  · by_cases k1 : p.kind = 1
    · rw [Pan.toRec, if_neg k0, if_pos k1] at hy0 hy1 hz0 hz1
      have y1 := up hy1
      have z1 := up hz1
      rw [Nat.cast_ofNat] at y1 z1
      refine TPan_.cell_claimT hP hN hs hD hH hn hα hM₁ hM₃ S1 S3 hm rule_T2 rule_T3 (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_ ?_ ?_ ?_ ?_
        ?_ ?_ (div_nonneg y0 g0.le) y1 (div_nonneg z0 g0.le) z1 ex ez hsh hB
      · rw [Pan.Kx, if_neg k0, if_pos k1]
        norm_num
      · rw [Pan.νx, if_neg k0, if_pos k1]
        norm_num
      · rw [Pan.Ky, if_neg k0, if_pos k1]
        norm_num
      · rw [Pan.lx, if_neg k0, if_pos k1]
        norm_num
      · rw [Pan.hx, if_neg k0, if_pos k1]
        norm_num
      · rw [Pan.ly, if_neg k0, if_pos k1]
        norm_num
      · rw [Pan.hy, if_neg k0, if_pos k1]
        norm_num
      · rw [Pan.rx, if_neg k0, if_pos k1]
        exact fun _ h => h
      · rw [Pan.ry, if_neg k0, if_pos k1]
        exact fun _ h => h
    · rw [Pan.toRec, if_neg k0, if_neg k1] at hy0 hy1 hz0 hz1
      refine TPan_.cell_claimT hP hN hs hD hH hn hα hM₁ hM₃ S1 S3 hm (rule_raw (p.j₀ : ℤ)) (rule_raw (p.k₀ : ℤ)) (le_refl _) ?_ zero_le_one ?_
        (le_refl _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ex ez hsh hB
      · positivity
      · rw [Pan.νx, if_neg k0, if_neg k1]
        norm_num
      · positivity
      · rw [Pan.lx, if_neg k0, if_neg k1]
      · rw [Pan.hx, if_neg k0, if_neg k1]
      · rw [Pan.ly, if_neg k0, if_neg k1]
      · rw [Pan.hy, if_neg k0, if_neg k1]
      · rw [Pan.rx, if_neg k0, if_neg k1]
        exact fun _ h => h
      · rw [Pan.ry, if_neg k0, if_neg k1]
        exact fun _ h => h
      · rw [Int.cast_natCast]
        exact lo hy0
      · rw [Int.cast_natCast]
        exact up hy1
      · rw [Int.cast_natCast]
        exact lo hz0
      · rw [Int.cast_natCast]
        exact up hz1

end

end E99Hoop.Slim.S04.Tip5
