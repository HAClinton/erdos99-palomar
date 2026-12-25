module

public import E99Hoop.Sound.LineABounds
public import E99Hoop.Sound.LineAMotion

@[expose] public section

/-!
# The a-lines: the walk (push HSOUND, helper LINEA)

* `LongSide ws C`: the statement of `long_side` (Long.lean);
* `sumA`: the sum round the triangle less the excess, along the motion in which side 3 keeps its midpoint `m₃` and its direction `ψ + 90°`;
  `sumA_eq`: it is `circSum - excess` for the centre `m₃ - R·cos A₃·e(ψ)` and the turn `ψ - A₃`;
* `sumA_path`: its second derivative is at least `-boundA`; `sumA_cont`: it is continuous up to the ends;
* `lineA_of_long`: `LongSide ws C` gives `LineALemma ws C`.
-/

open scoped EuclideanGeometry
open Real E99Hoop.PairCert

namespace E99Hoop.Sound.LineAH

noncomputable section

/-- The statement of `long_side`. -/
def LongSide (ws : List WaveCoef) (C : StepConst) : Prop :=
  ∀ (m : ℝ²) (t : ℝ) {I : Set ℝ}, IsOpen I → ∀ {c c1 c2 : ℝ → ℝ}, Path2 I c c1 c2 → (∀ s ∈ I, 1 / 2 ≤ c s) → (∀ s ∈ I, c s < 1) →
    ∃ F1 F2 : ℝ → ℝ, Path2 I (fun s : ℝ => sideVal ws m t (Real.arccos (c s))) F1 F2 ∧
      ∀ s ∈ I, ∀ c₀ P Q : ℝ, c s ≤ c₀ → |c1 s| ≤ P → |c2 s| ≤ Q → |F2 s| ≤ longCost C c₀ P Q

/-- The sum round the triangle less the excess, along the motion. -/
def sumA (ws : List WaveCoef) (m₃ : ℝ²) (ψ b₁ b₂ a : ℝ) : ℝ :=
  sideVal ws m₃ (ψ + π / 2) (Real.arccos (cL (b₁ + b₂) a)) +
    sideVal ws (m₃ + (-1 * cS b₂ a) • e (ψ + 3 * π / 2 + b₁ + 1 * a)) (ψ + 3 * π / 2 - b₂ + -1 * a) (Real.arccos (cS b₁ a)) +
    sideVal ws (m₃ + (1 * cS b₁ a) • e (ψ + 3 * π / 2 - b₂ + -1 * a)) (ψ + 3 * π / 2 + b₁ + 1 * a) (Real.arccos (cS b₂ a)) -
    (2 * (cS b₁ a * cS b₂ a * Real.sin (b₁ + b₂ + 2 * a)) - √3 / 4)

theorem shape {a b₁ b₂ : ℝ} (h0 : π / 6 ≤ a) (h1 : 0 ≤ b₁) (h2 : 0 ≤ b₂) (h3 : 3 * a + (b₁ + b₂) ≤ π) :
    AngleShape a (a + b₁) (a + b₂) (π - (a + b₁) - (a + b₂)) :=
  ⟨h0, by linarith, by linarith, by linarith, by ring⟩

theorem sin_third (a b₁ b₂ : ℝ) : Real.sin (π - (a + b₁) - (a + b₂)) = Real.sin (2 * a + (b₁ + b₂)) := by
  rw [← Real.sin_pi_sub]
  congr 1
  ring

theorem sumA_eq (ws : List WaveCoef) (m₃ : ℝ²) (ψ : ℝ) {a b₁ b₂ : ℝ} (h0 : π / 6 ≤ a) (h1 : 0 ≤ b₁) (h2 : 0 ≤ b₂)
    (h3 : 3 * a + (b₁ + b₂) ≤ π) :
    circSum (tablePhi ws) (m₃ - (circR a * Real.cos (π - (a + b₁) - (a + b₂))) • e ψ) (ψ - (π - (a + b₁) - (a + b₂))) a (a + b₁)
      (π - (a + b₁) - (a + b₂)) - excess a (a + b₁) (a + b₂) = sumA ws m₃ ψ b₁ b₂ a := by
  have hs := shape h0 h1 h2 h3
  obtain ⟨-, p, -⟩ := hs.basic
  have p0 : 0 < Real.sin a := by linarith
  obtain ⟨⟨u1, u2⟩, ⟨v1, v2⟩, w1, w2⟩ := hs.side
  have e3 : circR a * Real.sin (π - (a + b₁) - (a + b₂)) = cL (b₁ + b₂) a := by rw [cL_eq _ p0, sin_third]
  rw [e3] at w1 w2
  obtain ⟨-, -, x1, y1⟩ := arccos_side u1 u2
  obtain ⟨-, -, x2, y2⟩ := arccos_side v1 v2
  obtain ⟨-, -, x3, y3⟩ := arccos_side w1 w2
  rw [circSum_sides ws _ _ a hs.2.2.2.2 x1 x2 x3 y1 y2 (y3.trans e3.symm), sumA]
  have k3 : m₃ - (circR a * Real.cos (π - (a + b₁) - (a + b₂))) • e ψ + (circR a * Real.cos (π - (a + b₁) - (a + b₂))) •
      e (ψ - (π - (a + b₁) - (a + b₂)) + (π - (a + b₁) - (a + b₂))) = m₃ := by
    rw [sub_add_cancel, sub_add_cancel]
  have t3 : ψ - (π - (a + b₁) - (a + b₂)) + (π - (a + b₁) - (a + b₂)) + π / 2 = ψ + π / 2 := by ring
  have t1 : ψ - (π - (a + b₁) - (a + b₂)) + 2 * (π - (a + b₁) - (a + b₂)) + (a + b₁) + π / 2 = ψ + 3 * π / 2 - b₂ + -1 * a := by ring
  have t2 : ψ - (π - (a + b₁) - (a + b₂)) + 2 * (π - (a + b₁) - (a + b₂)) + 2 * (a + b₁) + (a + b₂) + π / 2 =
      ψ + 3 * π / 2 + b₁ + 1 * a := by ring
  have c3 : Real.cos (π - (a + b₁) - (a + b₂)) = Real.sin (a + b₁) * Real.sin (a + b₂) - Real.cos (a + b₁) * Real.cos (a + b₂) := by
    rw [show π - (a + b₁) - (a + b₂) = π - ((a + b₁) + (a + b₂)) by ring, Real.cos_pi_sub, Real.cos_add]
    ring
  have d1 : ψ - (π - (a + b₁) - (a + b₂)) + 2 * (π - (a + b₁) - (a + b₂)) + (a + b₁) = ψ + (π - (a + b₂)) := by ring
  have d2 : ψ - (π - (a + b₁) - (a + b₂)) + 2 * (π - (a + b₁) - (a + b₂)) + 2 * (a + b₁) + (a + b₂) = ψ + (a + b₁ + π) := by ring
  have g1 : ψ + 3 * π / 2 + b₁ + 1 * a = ψ + (a + b₁ + π + π / 2) := by ring
  have g2 : ψ + 3 * π / 2 - b₂ + -1 * a = ψ + (π - (a + b₂) + π / 2) := by ring
  have k1 : m₃ - (circR a * Real.cos (π - (a + b₁) - (a + b₂))) • e ψ + (circR a * Real.cos (a + b₁)) •
      e (ψ - (π - (a + b₁) - (a + b₂)) + 2 * (π - (a + b₁) - (a + b₂)) + (a + b₁)) =
      m₃ + (-1 * cS b₂ a) • e (ψ + 3 * π / 2 + b₁ + 1 * a) := by
    rw [d1, g1, c3, cS]
    apply ext2
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_add ψ, Real.cos_pi_sub, Real.sin_pi_sub,
        Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add_pi, Real.sin_add_pi]
      ring
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add ψ, Real.cos_pi_sub, Real.sin_pi_sub,
        Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add_pi, Real.sin_add_pi]
      ring
  have k2 : m₃ - (circR a * Real.cos (π - (a + b₁) - (a + b₂))) • e ψ + (circR a * Real.cos (a + b₂)) •
      e (ψ - (π - (a + b₁) - (a + b₂)) + 2 * (π - (a + b₁) - (a + b₂)) + 2 * (a + b₁) + (a + b₂)) =
      m₃ + (1 * cS b₁ a) • e (ψ + 3 * π / 2 - b₂ + -1 * a) := by
    rw [d2, g2, c3, cS]
    apply ext2
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_add ψ, Real.cos_pi_sub, Real.sin_pi_sub,
        Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add_pi, Real.sin_add_pi]
      ring
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add ψ, Real.cos_pi_sub, Real.sin_pi_sub,
        Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add_pi, Real.sin_add_pi]
      ring
  rw [k1, k2, k3, t1, t2, t3, excess, sin_third, show b₁ + b₂ + 2 * a = 2 * a + (b₁ + b₂) by ring]
  simp only [cS]
  ring

theorem sumA_cont (ws : List WaveCoef) (m₃ : ℝ²) (ψ b₁ b₂ : ℝ) {J' : Set ℝ} (hJ : ∀ a ∈ J', 0 < Real.sin a) :
    ContinuousOn (sumA ws m₃ ψ b₁ b₂) J' := by
  have hS : ∀ b : ℝ, ContinuousOn (cS b) J' := fun b a ha => ((cS_path b hJ).d1 a ha).continuousAt.continuousWithinAt
  have hL : ContinuousOn (cL (b₁ + b₂)) J' := fun a ha => ((cL_path (b₁ + b₂) hJ).d1 a ha).continuousAt.continuousWithinAt
  have hl : ∀ x y : ℝ, ContinuousOn (fun a : ℝ => x + y * a) J' := fun x y => by fun_prop
  have he : ∀ x y : ℝ, ContinuousOn (fun a : ℝ => e (x + y * a)) J' := fun x y => continuous_e'.comp_continuousOn (hl x y)
  have hm : ∀ r b x y : ℝ, ContinuousOn (fun a : ℝ => m₃ + (r * cS b a) • e (x + y * a)) J' := fun r b x y =>
    continuousOn_const.add ((continuousOn_const.mul (hS b)).smul (he x y))
  have hv := continuous_sideVal ws
  have k3 := hv.comp_continuousOn ((continuousOn_const (c := m₃)).prodMk
    ((continuousOn_const (c := ψ + π / 2)).prodMk (Real.continuous_arccos.comp_continuousOn hL)))
  have k1 := hv.comp_continuousOn ((hm (-1) b₂ (ψ + 3 * π / 2 + b₁) 1).prodMk
    ((hl (ψ + 3 * π / 2 - b₂) (-1)).prodMk (Real.continuous_arccos.comp_continuousOn (hS b₁))))
  have k2 := hv.comp_continuousOn ((hm 1 b₁ (ψ + 3 * π / 2 - b₂) (-1)).prodMk
    ((hl (ψ + 3 * π / 2 + b₁) 1).prodMk (Real.continuous_arccos.comp_continuousOn (hS b₂))))
  have kx : ContinuousOn (fun a : ℝ => 2 * (cS b₁ a * cS b₂ a * Real.sin (b₁ + b₂ + 2 * a)) - √3 / 4) J' :=
    (continuousOn_const.mul (((hS b₁).mul (hS b₂)).mul (Real.continuous_sin.comp_continuousOn (hl _ _)))).sub continuousOn_const
  exact ((k3.add k1).add k2).sub kx

theorem sumA_path {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hL : LongSide ws C) (m₃ : ℝ²) (ψ : ℝ)
    {α₀ α₁ b₁ b₂ u v s₀ s₁ : ℝ} (h0 : π / 6 ≤ α₀) (hb₁ : 0 ≤ b₁) (hu : b₁ ≤ u) (hb₂ : 0 ≤ b₂) (hv : b₂ ≤ v) (hs : 0 ≤ s₀)
    (hs0 : s₀ ≤ b₁ + b₂) (hs1 : b₁ + b₂ ≤ s₁) (hau : α₀ + u < π / 2) (hav : α₀ + v < π / 2) (h3 : 3 * α₁ + s₁ ≤ π) :
    ∃ F1 F2 : ℝ → ℝ, Path2 (Set.Ioo α₀ α₁) (sumA ws m₃ ψ b₁ b₂) F1 F2 ∧ ∀ a ∈ Set.Ioo α₀ α₁, -boundA C α₀ α₁ u v s₀ s₁ ≤ F2 a := by
  have hpi := Real.pi_pos
  have i1 : ∀ a ∈ Set.Ioo α₀ α₁, a ≤ π / 3 := fun a ha => by linarith [ha.2]
  have hI : ∀ a ∈ Set.Ioo α₀ α₁, 0 < Real.sin a := fun a ha => (base h0 ha.1.le (i1 a ha)).1
  rcases (Set.Ioo α₀ α₁).eq_empty_or_nonempty with hE | ⟨x, hx⟩
  · rw [hE]
    exact ⟨fun _ => 0, fun _ => 0, ⟨fun s hs => absurd hs (Set.notMem_empty s), fun s hs => absurd hs (Set.notMem_empty s)⟩,
      fun s hs => absurd hs (Set.notMem_empty s)⟩
  have p1 := cS_path b₁ hI
  have p2 := cS_path b₂ hI
  have c1 := fun a (ha : a ∈ Set.Ioo α₀ α₁) => cS_le h0 ha.1.le (i1 a ha) hb₁ hu hau
  have c2 := fun a (ha : a ∈ Set.Ioo α₀ α₁) => cS_le h0 ha.1.le (i1 a ha) hb₂ hv hav
  have q1 := fun a (ha : a ∈ Set.Ioo α₀ α₁) => cH_le h0 ha.1.le (i1 a ha) hb₁ hu hau
  have q2 := fun a (ha : a ∈ Set.Ioo α₀ α₁) => cH_le h0 ha.1.le (i1 a ha) hb₂ hv hav
  have r1 := fun a (ha : a ∈ Set.Ioo α₀ α₁) => cK_le h0 ha.1.le (i1 a ha) hb₁ hu hau
  have r2 := fun a (ha : a ∈ Set.Ioo α₀ α₁) => cK_le h0 ha.1.le (i1 a ha) hb₂ hv hav
  have l1 := cS_lt h0 hx.1.le (i1 x hx) hb₁ hu hau
  have l2 := cS_lt h0 hx.1.le (i1 x hx) hb₂ hv hav
  have n1 : ∀ a ∈ Set.Ioo α₀ α₁, |-cH b₁ a| ≤ 2 * circR α₀ ^ 2 * Real.sin u := fun a ha => by
    rw [abs_neg, abs_of_nonneg (q1 a ha).1]
    exact (q1 a ha).2
  have n2 : ∀ a ∈ Set.Ioo α₀ α₁, |-cH b₂ a| ≤ 2 * circR α₀ ^ 2 * Real.sin v := fun a ha => by
    rw [abs_neg, abs_of_nonneg (q2 a ha).1]
    exact (q2 a ha).2
  obtain ⟨F1, F2, hF, bF⟩ := short_side hC m₃ (ρ := -1) (σ := -1) (τ := 1) (by norm_num) (by norm_num) (by norm_num)
    (ψ + 3 * π / 2 - b₂) (ψ + 3 * π / 2 + b₁) p1 p2 l1 c1 n1 r1 c2 n2 r2
  obtain ⟨G1, G2, hG, bG⟩ := short_side hC m₃ (ρ := 1) (σ := 1) (τ := -1) (by norm_num) (by norm_num) (by norm_num)
    (ψ + 3 * π / 2 + b₁) (ψ + 3 * π / 2 - b₂) p2 p1 l2 c2 n2 r2 c1 n1 r1
  have hside : ∀ a ∈ Set.Ioo α₀ α₁, 1 / 2 ≤ cL (b₁ + b₂) a ∧ cL (b₁ + b₂) a < 1 := by
    intro a ha
    have hs' := shape (a := a) (h0.trans ha.1.le) hb₁ hb₂ (by linarith [ha.2])
    have e3 : circR a * Real.sin (π - (a + b₁) - (a + b₂)) = cL (b₁ + b₂) a := by rw [cL_eq _ (hI a ha), sin_third]
    refine ⟨e3 ▸ hs'.side.2.2.1, ?_⟩
    rw [cL_eq _ (hI a ha)]
    have g1 : circR a < 1 := by
      have g2 : 1 / 2 < Real.sin a := by
        rw [← Real.sin_pi_div_six]
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith [i1 a ha]) (h0.trans_lt ha.1)
      rw [circR, div_lt_one (by linarith)]
      linarith
    have g3 := mul_le_mul_of_nonneg_left (Real.sin_le_one (2 * a + (b₁ + b₂))) (circR_pos (hI a ha)).le
    linarith
  obtain ⟨L1, L2, hL', bL⟩ := hL m₃ (ψ + π / 2) isOpen_Ioo (cL_path (b₁ + b₂) hI) (fun a ha => (hside a ha).1) fun a ha => (hside a ha).2
  obtain ⟨X1, X2, hX, bX⟩ := excess_path (b₁ + b₂) p1 p2 (μ := Real.cos (2 * α₁ + s₁)) c1 q1 r1 c2 q2 r2
    (fun a ha => Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ha.1]) (by linarith [ha.1, ha.2]))
    (fun a ha => Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [ha.1]) (by linarith [ha.1, ha.2]) (by linarith [ha.2]))
  refine ⟨_, _, ((hL'.add hF).add hG).sub hX, fun a ha => ?_⟩
  have z1 := neg_le_of_abs_le (bF a ha)
  have z2 := neg_le_of_abs_le (bG a ha)
  have z3 := neg_le_of_abs_le (bL a ha _ _ _ (cL_le h0 ha.1.le ha.2.le hs hs0 hs1 h3) (cP_le h0 ha.1.le ha.2.le hs hs0 hs1 h3)
    (cQ_le h0 ha.1.le ha.2.le hs hs0 hs1 h3))
  have z4 := bX a ha
  simp only [boundA]
  linarith

/-- **a-lines**, from the longest side. -/
theorem lineA_of_long {ws : List WaveCoef} {C : StepConst} (hC : StepBounds ws C) (hL : LongSide ws C) : LineALemma ws C := by
  intro α₀ α₁ b₁ b₂ u v s₀ s₁ m₀ m₁ h0 h01 hb₁ hu hb₂ hv hs hs0 hs1 hau hav h3 H0 H1 α ha0 ha1 O ω
  have hpi := Real.pi_pos
  set A₃ : ℝ := π - (α + b₁) - (α + b₂) with hA
  set ψ : ℝ := ω + A₃ with hψ
  set m₃ : ℝ² := O + (circR α * Real.cos A₃) • e ψ with hm
  have hI : ∀ a ∈ Set.Icc α₀ α₁, 0 < Real.sin a := fun a ha => (base h0 ha.1 (by linarith [ha.2])).1
  obtain ⟨F1, F2, hF, bF⟩ := sumA_path (α₁ := α₁) hC hL m₃ ψ h0 hb₁ hu hb₂ hv hs hs0 hs1 hau hav h3
  have key := Path2.le_interp h01 (sumA_cont ws m₃ ψ b₁ b₂ hI) hF bF α ha0 ha1
  have e := sumA_eq ws m₃ ψ (h0.trans ha0) hb₁ hb₂ (by linarith : 3 * α + (b₁ + b₂) ≤ π)
  have e0 := sumA_eq ws m₃ ψ h0 hb₁ hb₂ (by linarith : 3 * α₀ + (b₁ + b₂) ≤ π)
  have e1 := sumA_eq ws m₃ ψ (h0.trans h01.le) hb₁ hb₂ (by linarith : 3 * α₁ + (b₁ + b₂) ≤ π)
  rw [← hA, show ψ - A₃ = ω by rw [hψ]; ring, show m₃ - (circR α * Real.cos A₃) • E99Hoop.e ψ = O by rw [hm, add_sub_cancel_right]] at e
  have k0 : sumA ws m₃ ψ b₁ b₂ α₀ ≤ -m₀ := by
    rw [← e0]
    linarith [H0 (m₃ - (circR α₀ * Real.cos (π - (α₀ + b₁) - (α₀ + b₂))) • E99Hoop.e ψ) (ψ - (π - (α₀ + b₁) - (α₀ + b₂)))]
  have k1 : sumA ws m₃ ψ b₁ b₂ α₁ ≤ -m₁ := by
    rw [← e1]
    linarith [H1 (m₃ - (circR α₁ * Real.cos (π - (α₁ + b₁) - (α₁ + b₂))) • E99Hoop.e ψ) (ψ - (π - (α₁ + b₁) - (α₁ + b₂)))]
  have hd : 0 < α₁ - α₀ := by linarith
  have k2 : ((α₁ - α) * sumA ws m₃ ψ b₁ b₂ α₀ + (α - α₀) * sumA ws m₃ ψ b₁ b₂ α₁) / (α₁ - α₀) ≤
      -(((α₁ - α) * m₀ + (α - α₀) * m₁) / (α₁ - α₀)) := by
    rw [← neg_div]
    refine div_le_div_of_nonneg_right ?_ hd.le
    have w0 := mul_le_mul_of_nonneg_left k0 (by linarith : 0 ≤ α₁ - α)
    have w1 := mul_le_mul_of_nonneg_left k1 (by linarith : 0 ≤ α - α₀)
    linarith
  rw [← e] at key
  linarith

end

end E99Hoop.Sound.LineAH
