module

public import E99Hoop.Slim.S04.PanRule

@[expose] public section

/-!
# From the tests of a panel to its record

* **`flStmt`**: `fL` is the sum round the triangle less the excess;
* `Pan_.cell_claim`: one cell of a panel (two rules whose rows, nodes and constants lie within those of the panel), from `CellLe` and `PosStmt`;
* `Pan_.cellRule`: the cell `[j, j + 1]` that holds a point, with its rule;
* **`panStmt`**: `PanStmt` from `CellLe`, `SideFourStmt`, `PosStmt` and the rules of `rowsOf`.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound

set_option autoImplicit false

namespace E99Hoop.Slim.S04

noncomputable section

namespace Pan_

/- ### `fL` is `F - ex` -/

theorem Bs_ok {R A : ℝ} (hR : R ≤ 1) (hA : 0 < A) (hA' : A < π) (h0 : 1 / 2 ≤ R * Real.sin A) (h1 : R * Real.sin A ≤ 1) :
    |Bs R A| < π / 2 ∧ Real.cos (Bs R A) = R * Real.sin A := by
  by_cases h : R < 1
  · rw [Bs, if_pos h]
    exact (arccos_side h0 h1).2.2
  · have e : R = 1 := le_antisymm hR (not_lt.1 h)
    subst e
    rw [Bs, if_neg h, one_mul, Real.cos_pi_div_two_sub]
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, rfl⟩

theorem stepU_two_pi (ws : List WaveCoef) (t : ℝ) (y : ℝ²) : stepU ws (t + 2 * π) y = stepU ws t y := by
  rw [stepU, stepU, e_add_two_pi]

/-- A side of the circle, its middle turned once round. -/
theorem sideVal_turn (ws : List WaveCoef) (O : ℝ²) (r ψ B : ℝ) :
    sideVal ws (O + r • e (ψ + 2 * π)) (ψ + 2 * π + π / 2) B = sideVal ws (O + r • e ψ) (ψ + π / 2) B := by
  rw [sideVal, sideVal, show ψ + 2 * π + π / 2 + B = ψ + π / 2 + B + 2 * π by ring, show ψ + 2 * π + π / 2 - B = ψ + π / 2 - B + 2 * π by ring]
  simp only [stepU_two_pi, e_add_two_pi]

theorem gs_eq (ws : List WaveCoef) (O : ℝ²) (R : ℝ) {u v ψ A : ℝ} (hu : u = ψ - A) (hv : v = ψ + A) :
    Gs ws O R u v = sideVal ws (O + (R * Real.cos A) • e ψ) (ψ + π / 2) (Bs R A) - R ^ 2 / 2 * Real.sin (2 * A) + √3 / 12 := by
  subst hu hv
  rw [Gs, show (ψ + A - (ψ - A)) / 2 = A by ring, show (ψ - A + (ψ + A)) / 2 = ψ by ring, show ψ + A - (ψ - A) = 2 * A by ring]

theorem sin_sum (A₁ A₂ : ℝ) : Real.sin (2 * A₁) + Real.sin (2 * A₂) + Real.sin (2 * (π - A₁ - A₂)) =
    4 * (Real.sin A₁ * Real.sin A₂ * Real.sin (π - A₁ - A₂)) := by
  have h1 := Real.sin_sq_add_cos_sq A₁
  have h2 := Real.sin_sq_add_cos_sq A₂
  have e1 : Real.sin (π - A₁ - A₂) = Real.sin A₁ * Real.cos A₂ + Real.cos A₁ * Real.sin A₂ := by
    rw [show π - A₁ - A₂ = π - (A₁ + A₂) by ring, Real.sin_pi_sub, Real.sin_add]
  have e2 : Real.cos (π - A₁ - A₂) = -(Real.cos A₁ * Real.cos A₂ - Real.sin A₁ * Real.sin A₂) := by
    rw [show π - A₁ - A₂ = π - (A₁ + A₂) by ring, Real.cos_pi_sub, Real.cos_add]
  rw [Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul, e1, e2]
  linear_combination (-2 * Real.sin A₂ * Real.cos A₂) * h1 + (-2 * Real.sin A₁ * Real.cos A₁) * h2

end Pan_

/-- **`fL` is `F - ex`.** -/
theorem flStmt : FLStmt := by
  intro ws O α b₁ b₂ t h
  obtain ⟨-, -, hR, hR1, -, -, -, -⟩ := h.basic
  obtain ⟨⟨s1, s1'⟩, ⟨s2, s2'⟩, s3, s3'⟩ := h.side
  obtain ⟨h0, h1, h2, h3, hs⟩ := h
  have hpi := Real.pi_pos
  obtain ⟨a1, c1⟩ := Pan_.Bs_ok hR1 (by linarith) (by linarith) s1 s1'
  obtain ⟨a2, c2⟩ := Pan_.Bs_ok hR1 (by linarith) (by linarith) s2 s2'
  obtain ⟨a3, c3⟩ := Pan_.Bs_ok hR1 (by linarith) (by linarith) s3 s3'
  have g2 := Pan_.gs_eq ws O (circR α) (u := t) (v := t + 2 * α + 2 * b₂) (ψ := t + (α + b₂)) (A := α + b₂) (by ring) (by ring)
  have g3 := Pan_.gs_eq ws O (circR α) (u := t + 2 * α + 2 * b₂) (v := t - 2 * α - 2 * b₁ + 2 * π) (ψ := t + b₂ - b₁ + π)
    (A := π - (α + b₁) - (α + b₂)) (by ring) (by ring)
  have g1 := Pan_.gs_eq ws O (circR α) (u := t - 2 * α - 2 * b₁) (v := t) (ψ := t - (α + b₁)) (A := α + b₁) (by ring) (by ring)
  have hc := circSum_sides ws O (t + 2 * α + 2 * b₂) α hs a1 a2 a3 c1 c2 c3
  rw [show t + 2 * α + 2 * b₂ + (π - (α + b₁) - (α + b₂)) = t + b₂ - b₁ + π by ring,
    show t + 2 * α + 2 * b₂ + 2 * (π - (α + b₁) - (α + b₂)) + (α + b₁) = t - (α + b₁) + 2 * π by ring,
    show t + 2 * α + 2 * b₂ + 2 * (π - (α + b₁) - (α + b₂)) + 2 * (α + b₁) + (α + b₂) = t + (α + b₂) + 2 * π by ring,
    Pan_.sideVal_turn, Pan_.sideVal_turn] at hc
  have hx := Pan_.sin_sum (α + b₁) (α + b₂)
  rw [fL, g1, g2, g3, hc, excess]
  linear_combination (-(circR α ^ 2 / 2)) * hx

namespace Pan_

/- ### Monotony -/

theorem LocalFour.mono {f : ℝ → ℝ} {p q p' q' M : ℝ} (h : LocalFour f p q M) (hp : p ≤ p') (hq : q' ≤ q) : LocalFour f p' q' M := by
  obtain ⟨F1, F2, F3, F4, hc, hb⟩ := h
  exact ⟨F1, F2, F3, F4, hc, fun s h1 h2 => hb s (hp.trans h1) (h2.trans hq)⟩

theorem SideFour.mono {ws : List WaveCoef} {O : ℝ²} {R lo hi lo' hi' M : ℝ} (h : SideFour ws O R lo hi M) (h1 : lo ≤ lo') (h2 : hi' ≤ hi) :
    SideFour ws O R lo' hi' M :=
  ⟨fun u => LocalFour.mono (h.1 u) (by linarith) (by linarith), fun v => LocalFour.mono (h.2 v) (by linarith) (by linarith)⟩

theorem errL_mono (C : StepConst) {M α d K K' ν ν' L L' : ℝ} (n : ℕ) (hM : 0 ≤ M) (hν0 : 0 ≤ ν) (hL0 : 0 ≤ L) (hK : K ≤ K') (hν : ν ≤ ν') (hL : L ≤ L') :
    errL C M α n d K ν L ≤ errL C M α n d K' ν' L' := by
  have h1 : K + ν * L ≤ K' + ν' * L' := add_le_add hK (mul_le_mul hν hL hL0 (hν0.trans hν))
  have h2 : 5 / 3 * (K + ν * L) ≤ 5 / 3 * (K' + ν' * L') := mul_le_mul_of_nonneg_left h1 (by norm_num)
  have h3 : 5 / 3 * (K + ν * L) * d ^ 4 * M ≤ 5 / 3 * (K' + ν' * L') * d ^ 4 * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) hM
  rw [errL, errL]
  linarith

theorem mem_L (p : Pan) {ρ σ : Row} (h1 : ρ ∈ p.rx) (h2 : σ ∈ p.ry) : (ρ, σ) ∈ p.L := by
  rw [Pan.L, List.mem_flatMap]
  exact ⟨ρ, h1, List.mem_map.2 ⟨σ, h2, rfl⟩⟩

/- ### One cell -/

/-- **One cell of a panel:** two rules whose rows, nodes and constants lie within those of the panel give the claim at every point they govern. -/
theorem cell_claim (hC : CellLe) (hP : PosStmt) {ws : List WaveCoef} {C : StepConst} {s : List ℤ} {N D : ℕ} (hN : s.length + D ≤ N)
    (hs : ∀ i ≤ D, 0 < kb s i) (hD : ∀ w ∈ ws, w.p.natAbs ≤ D ∧ w.q.natAbs ≤ D) (hF : FourBounds (ws.map (chg s)) C) {p : Pan} {m' : ℕ}
    (hH : p.Holds (ws.map (chg s)) N) (hn : 0 < p.n) {α : ℝ} (hα : π / 6 + ang p.a = α) {M₁ M₃ : ℝ} (hM₁ : 0 ≤ M₁) (hM₃ : 0 ≤ M₃)
    (S1 : ∀ O : ℝ², SideFour (ws.map (chg s)) O (circR α) (2 * α + 2 * ang p.g * min (p.lx : ℝ) (p.ly : ℝ))
      (2 * α + 2 * ang p.g * max (p.hx : ℝ) (p.hy : ℝ)) M₁)
    (S3 : ∀ O : ℝ², SideFour (ws.map (chg s)) O (circR α) (2 * π - 4 * α - 2 * ang p.g * ((p.hx : ℝ) + (p.hy : ℝ)))
      (2 * π - 4 * α - 2 * ang p.g * ((p.lx : ℝ) + (p.ly : ℝ))) M₃)
    (hE : (m' : ℝ) / 2 ^ 60 + errL C (M₁ + M₃) α p.n (2 * ang p.g) ((p.Kx : ℝ) / 1152) ((p.νx : ℝ) / 9) ((p.Ky : ℝ) / 1152) ≤ (p.m : ℝ) / 2 ^ 60)
    {rx ry : List Row} {P Q Kx νx P' Q' Ky νy : ℝ} {lx hx ly hy : ℤ} (Rx : Rule rx P Q Kx νx lx hx) (Ry : Rule ry P' Q' Ky νy ly hy)
    (kx0 : 0 ≤ Kx) (kx : Kx ≤ (p.Kx : ℝ) / 1152) (nx0 : 0 ≤ νx) (nx : νx ≤ (p.νx : ℝ) / 9) (ky0 : 0 ≤ Ky) (ky : Ky ≤ (p.Ky : ℝ) / 1152)
    (ilx : (p.lx : ℤ) ≤ lx) (ihx : hx ≤ (p.hx : ℤ)) (ily : (p.ly : ℤ) ≤ ly) (ihy : hy ≤ (p.hy : ℤ))
    (hrx : ∀ ρ ∈ rx, ρ ∈ p.rx) (hry : ∀ σ ∈ ry, σ ∈ p.ry) {X Y b₁ b₂ : ℝ} (X0 : P ≤ X) (X1 : X ≤ Q) (Y0 : P' ≤ Y) (Y1 : Y ≤ Q')
    (e1 : ang p.g * X = b₁) (e2 : ang p.g * Y = b₂) (hsh : AngleShape α (α + b₁) (α + b₂) (π - (α + b₁) - (α + b₂))) :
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
  have hsh' : AngleShape α (α + 2 * ang p.g * X / 2) (α + 2 * ang p.g * Y / 2) (π - (α + 2 * ang p.g * X / 2) - (α + 2 * ang p.g * Y / 2)) := by
    rw [show 2 * ang p.g * X / 2 = b₁ by linarith, show 2 * ang p.g * Y / 2 = b₂ by linarith]
    exact hsh
  have k := hC (ws.map (chg s)) C hF α (gridN N x y) ω₀ ((p.m : ℝ) / 2 ^ 60) M₁ M₃ p.n p.g rx ry P Q Kx νx P' Q' Ky νy lx hx ly hy hn Rx Ry kx0 nx0 ky0
    hM₁ hM₃ (SideFour.mono (S1 _) (by linarith) (by linarith)) (SideFour.mono (S3 _) (by linarith) (by linarith))
    (fun ρ hρ σ hσ t => ht (ρ, σ) (mem_L p (hrx ρ hρ) (hry σ hσ)) t) (ω - 2 * α - 2 * b₂) X Y X0 X1 Y0 Y1 hsh'
  have f := flStmt (ws.map (chg s)) (gridN N x y) α b₁ b₂ (ω - 2 * α - 2 * b₂) hsh
  rw [show ω - 2 * α - 2 * b₂ + 2 * α + 2 * b₂ = ω by ring] at f
  rw [show 2 * ang p.g * X = 2 * b₁ by linarith, show 2 * ang p.g * Y = 2 * b₂ by linarith, f] at k
  have hm := errL_mono C (α := α) (d := 2 * ang p.g) p.n (add_nonneg hM₁ hM₃) nx0 ky0 kx nx ky
  linarith

/- ### The cell of a point -/

theorem mem_raw {j₀ j₁ : ℕ} (h : j₀ = 0) : Row.raw 0 ∈ rowsR j₀ j₁ := by
  rw [rowsR, if_pos h]
  exact List.mem_append_left _ List.mem_cons_self

theorem mem_clamp {j₀ j₁ : ℕ} (h : j₀ = 0 ∨ j₀ = 1) : Row.clamp ∈ rowsR j₀ j₁ := by
  rcases h with rfl | rfl
  · rw [rowsR, if_pos rfl]
    exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rw [rowsR, if_neg one_ne_zero, if_pos rfl]
    exact List.mem_append_left _ List.mem_cons_self

theorem mem_ctl {j₀ j₁ : ℕ} {z : ℤ} (h1 : 1 ≤ z) (h2 : (j₀ : ℤ) ≤ z + 1) (h3 : z ≤ (j₁ : ℤ) + 2) : Row.ctl z ∈ rowsR j₀ j₁ := by
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ z)
  rw [rowsR]
  refine List.mem_append_right _ (List.mem_map.2 ⟨i - max 1 (j₀ - 1), List.mem_range.2 (by omega), ?_⟩)
  have e : max 1 (j₀ - 1) + (i - max 1 (j₀ - 1)) = i := by omega
  simp only [e]

/-- **The cell that holds a point,** with its rule: rows, nodes and constants lie within those of the cells `[j₀, j₁ + 1]`. -/
theorem cellRule (h0 : Rule (rowsOf 0) 0 1 (1 / 24) 2 0 3) (h1 : Rule (rowsOf 1) 1 2 (35 / 1152) 2 0 4)
    (h2 : ∀ j : ℕ, 2 ≤ j → Rule (rowsOf j) j (j + 1) (35 / 1152) (5 / 3) (j - 2) (j + 3)) {j₀ j₁ : ℕ} (hj : j₀ ≤ j₁) {X : ℝ}
    (hX0 : (j₀ : ℝ) ≤ X) (hX1 : X ≤ (j₁ : ℝ) + 1) :
    ∃ (rows : List Row) (P Q K ν : ℝ) (lo hi : ℤ), Rule rows P Q K ν lo hi ∧ 0 ≤ K ∧ K ≤ ((if j₀ = 0 then 48 else 35 : ℕ) : ℝ) / 1152 ∧ 0 ≤ ν ∧
      ν ≤ ((if j₀ ≤ 1 then 18 else 15 : ℕ) : ℝ) / 9 ∧ ((j₀ - 2 : ℕ) : ℤ) ≤ lo ∧ hi ≤ ((j₁ + 3 : ℕ) : ℤ) ∧ (∀ r ∈ rows, r ∈ rowsR j₀ j₁) ∧
      P ≤ X ∧ X ≤ Q := by
  have hXn : 0 ≤ X := (Nat.cast_nonneg j₀).trans hX0
  obtain ⟨j, a0, a1, x0, x1⟩ : ∃ j : ℕ, j₀ ≤ j ∧ j ≤ j₁ ∧ (j : ℝ) ≤ X ∧ X ≤ (j : ℝ) + 1 := by
    rcases le_total ⌊X⌋₊ j₁ with h | h
    · exact ⟨⌊X⌋₊, Nat.le_floor hX0, h, Nat.floor_le hXn, (Nat.lt_floor_add_one X).le⟩
    · exact ⟨j₁, hj, le_refl _, (Nat.cast_le.2 h).trans (Nat.floor_le hXn), hX1⟩
  obtain rfl | rfl | j2 : j = 0 ∨ j = 1 ∨ 2 ≤ j := by omega
  · obtain rfl : j₀ = 0 := by omega
    refine ⟨_, _, _, _, _, _, _, h0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by omega, ?_, by simpa using x0, by simpa using x1⟩
    intro r hr
    rw [rowsOf, if_pos rfl] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact mem_raw rfl
    · exact mem_clamp (Or.inl rfl)
    · exact mem_ctl (by omega) (by omega) (by omega)
    · exact mem_ctl (by omega) (by omega) (by omega)
  · have x1' : X ≤ 2 := by
      push_cast at x1
      linarith
    refine ⟨_, _, _, _, _, _, _, h1, by norm_num, by split_ifs <;> norm_num, by norm_num, by rw [if_pos a0]; norm_num, by omega, by omega, ?_,
      by simpa using x0, x1'⟩
    intro r hr
    rw [rowsOf, if_neg one_ne_zero, if_pos rfl] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact mem_clamp (by omega)
    · exact mem_ctl (by omega) (by omega) (by omega)
    · exact mem_ctl (by omega) (by omega) (by omega)
    · exact mem_ctl (by omega) (by omega) (by omega)
  · refine ⟨_, _, _, _, _, _, _, h2 j j2, by norm_num, by split_ifs <;> norm_num, by norm_num, by split_ifs <;> norm_num, by omega, by omega, ?_, x0, x1⟩
    intro r hr
    rw [rowsOf, if_neg (show ¬j = 0 by omega), if_neg (show ¬j = 1 by omega)] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact mem_ctl (by omega) (by omega) (by omega)
    · exact mem_ctl (by omega) (by omega) (by omega)
    · exact mem_ctl (by omega) (by omega) (by omega)
    · exact mem_ctl (by omega) (by omega) (by omega)

theorem ang_mul' (g k : ℕ) : ang (g * k) = ang g * (k : ℝ) := by rw [mul_comm g, Tree_.ang_mul, mul_comm]

end Pan_

/-- **From the kernel's tests of a panel to its record.** -/
theorem panStmt (hC : CellLe) (hS : SideFourStmt) (hP : PosStmt) (h0 : Rule (rowsOf 0) 0 1 (1 / 24) 2 0 3)
    (h1 : Rule (rowsOf 1) 1 2 (35 / 1152) 2 0 4)
    (h2 : ∀ j : ℕ, 2 ≤ j → Rule (rowsOf j) j (j + 1) (35 / 1152) (5 / 3) (j - 2) (j + 3)) : PanStmt := by
  intro ws C s N D hN hs hD hk hF p m' hH hE
  obtain ⟨hn, hg, ha, hj, hk', hle, M₁, M₃, hM₁, hM₃, L1, L3, hm⟩ := hE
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
  rw [hα] at L1 L3 hm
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
    refine Pan_.cell_claim hC hP hN hs hD hF hH hn hα hM₁ hM₃ S1 S3 hm Rx Ry kx0 ?_ nx0 ?_ ky0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ X0 X1 Y0 Y1 ex ez hsh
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
      refine Pan_.cell_claim hC hP hN hs hD hF hH hn hα hM₁ hM₃ S1 S3 hm rule_T2 rule_T3 (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_ ?_ ?_ ?_ ?_
        ?_ ?_ (div_nonneg y0 g0.le) y1 (div_nonneg z0 g0.le) z1 ex ez hsh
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
      refine Pan_.cell_claim hC hP hN hs hD hF hH hn hα hM₁ hM₃ S1 S3 hm (rule_raw (p.j₀ : ℤ)) (rule_raw (p.k₀ : ℤ)) (le_refl _) ?_ zero_le_one ?_
        (le_refl _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ex ez hsh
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

end E99Hoop.Slim.S04
