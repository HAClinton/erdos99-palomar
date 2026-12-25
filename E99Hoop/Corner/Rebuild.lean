module

public import E99Hoop.Corner.Count
public import E99Hoop.Corner.GlueDiam

@[expose] public section

/-!
# E99Hoop, Section 1.9: the layer is laid again (Lean push HCORNER)

* `block_sum`: the sum of the numbers of new points over the good blocks against the number of points taken away, block by block.
* `final_numbers`: the arithmetic of the gain: with `B` large, then the thickening of `Z` small, then `R` large, the zigzag rows win.
* `rebuild : Rebuild`.
-/

open scoped EuclideanGeometry
open scoped Classical

namespace E99Hoop.Corner

open E99Hoop.SecOne E99Hoop.Close

namespace Rebuild

open Corner.Count Rows

/-- Block by block: `r i ≤ K` points are taken away at side `i`; over a good block of constant `r` at least `r (B - 6)` points come back, and `g` more over a top block. -/
theorem block_sum {p B K : ℕ} {r : ℕ → ℕ} (hr : ∀ i, r i ≤ K) (hB : 6 ≤ B) {T Top : Finset ℕ} {c : ℕ → ℕ} {g : ℝ}
    (hT : T ⊆ Finset.range (p / B)) (hconst : ∀ t ∈ T, ∀ j < B, r (t * B + j) = r (t * B))
    (hc : ∀ t ∈ T, (r (t * B) : ℝ) * ((B : ℝ) - 6) + (if t ∈ Top then g else 0) ≤ c t) :
    ((∑ i ∈ Finset.range p, r i : ℕ) : ℝ) + g * (T ∩ Top).card ≤
      ((∑ t ∈ T, c t : ℕ) : ℝ) + 6 * K * (p / B : ℕ) + ((Finset.range (p / B) \ T).card * (B * K) : ℝ) + B * K := by
  have h1 : ∑ i ∈ Finset.range p, r i ≤ ∑ t ∈ Finset.range (p / B), ∑ j ∈ Finset.range B, r (t * B + j) + B * K := by
    conv_lhs => rw [← Nat.div_add_mod' p B, Finset.sum_range_add, sum_blocks]
    refine Nat.add_le_add_left ?_ _
    calc ∑ x ∈ Finset.range (p % B), r (p / B * B + x) ≤ ∑ _x ∈ Finset.range (p % B), K := Finset.sum_le_sum fun x _ => hr _
      _ = p % B * K := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ B * K := Nat.mul_le_mul_right _ (Nat.mod_lt _ (by omega)).le
  have h2 : ∑ t ∈ Finset.range (p / B), ∑ j ∈ Finset.range B, r (t * B + j) =
      ∑ t ∈ Finset.range (p / B) \ T, ∑ j ∈ Finset.range B, r (t * B + j) + ∑ t ∈ T, ∑ j ∈ Finset.range B, r (t * B + j) :=
    (Finset.sum_sdiff hT).symm
  have h3 : ∑ t ∈ Finset.range (p / B) \ T, ∑ j ∈ Finset.range B, r (t * B + j) ≤ (Finset.range (p / B) \ T).card * (B * K) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun t _ => ?_
    calc ∑ j ∈ Finset.range B, r (t * B + j) ≤ ∑ _j ∈ Finset.range B, K := Finset.sum_le_sum fun x _ => hr _
      _ = B * K := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h4 : ∑ t ∈ T, ∑ j ∈ Finset.range B, r (t * B + j) = ∑ t ∈ T, B * r (t * B) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.sum_congr rfl (fun j hj => hconst t ht j (Finset.mem_range.1 hj)), Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h5 : ((∑ i ∈ Finset.range p, r i : ℕ) : ℝ) ≤ ((Finset.range (p / B) \ T).card * (B * K) : ℝ) + ∑ t ∈ T, (B : ℝ) * r (t * B) + B * K := by
    have h6 : ∑ i ∈ Finset.range p, r i ≤ (Finset.range (p / B) \ T).card * (B * K) + ∑ t ∈ T, B * r (t * B) + B * K := by omega
    exact_mod_cast h6
  have h7 : ∑ t ∈ T, (B : ℝ) * r (t * B) + g * (T ∩ Top).card ≤ ((∑ t ∈ T, c t : ℕ) : ℝ) + 6 * K * (p / B : ℕ) := by
    have e1 : g * (T ∩ Top).card = ∑ t ∈ T, (if t ∈ Top then g else 0) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter, mul_comm]
    have e2 : ∑ t ∈ T, (6 : ℝ) * K ≤ 6 * K * (p / B : ℕ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have h8 : T.card ≤ p / B := (Finset.card_le_card hT).trans (Finset.card_range _).le
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h8) (by positivity)
    refine le_trans ?_ (add_le_add_right e2 _)
    rw [e1, ← Finset.sum_add_distrib]
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht => ?_
    have h8 := hc t ht
    have h9 : (r (t * B) : ℝ) ≤ K := by exact_mod_cast hr (t * B)
    linarith
  linarith

/-- The arithmetic of the gain. `b` = the number of bad blocks, `t` = the number of blocks with a normal in `I₀`, `N` = the number of blocks. -/
theorem final_numbers {K B z g₀ ω η R b t N : ℝ} (hK : 1 ≤ K) (hB : 12 ≤ B) (hz : 0 ≤ z) (hg0 : 0 < g₀) (hg1 : g₀ ≤ 1) (hω : 0 < ω) (hR : 0 < R)
    (hB1 : 1344 * K ≤ g₀ * ω * B) (hη0 : 0 ≤ η) (hη : 128 * (z + 1) * B * (K + 1) * η ≤ g₀ * ω)
    (hR1 : 32 * ((K + z) * (B * (K + 1)) + B * K + K + g₀ * B) ≤ g₀ * ω * R) (hR2 : 4 * B ≤ ω * R)
    (hb0 : 0 ≤ b) (hb : b ≤ K + z * (4 * η * R + 1)) (ht : ω * R / (4 * B) - 1 ≤ t) (hN : N * B ≤ 7 * R) :
    6 * K * N + b * (B * K) + B * K + K ≤ g₀ * (B - 6) * (t - b) := by
  have hB0 : 0 < B := by linarith
  have a1 : 6 * K * N ≤ g₀ * ω * R / 32 := by
    have h1 : N ≤ 7 * R / B := by rwa [le_div_iff₀ hB0]
    have h2 : 6 * K * N ≤ 6 * K * (7 * R / B) := mul_le_mul_of_nonneg_left h1 (by linarith)
    refine h2.trans ?_
    rw [show 6 * K * (7 * R / B) = 42 * K * R / B by ring, div_le_iff₀ hB0]
    have h3 := mul_le_mul_of_nonneg_right hB1 hR.le
    linarith
  have a2 : b * (B * (K + 1)) ≤ (K + z) * (B * (K + 1)) + g₀ * ω * R / 32 := by
    have h1 := mul_le_mul_of_nonneg_right hb (show 0 ≤ B * (K + 1) by positivity)
    have h2 := mul_le_mul_of_nonneg_right hη hR.le
    have h3 : 0 ≤ B * (K + 1) * η * R := by positivity
    linarith
  have a3 : g₀ * (B / 2) * (ω * R / (4 * B) - 1) ≤ g₀ * (B - 6) * t := by
    have h1 : 0 ≤ ω * R / (4 * B) - 1 := by
      rw [sub_nonneg, le_div_iff₀ (by positivity)]
      linarith
    have h2 : g₀ * (B / 2) ≤ g₀ * (B - 6) := mul_le_mul_of_nonneg_left (by linarith) hg0.le
    exact mul_le_mul h2 ht h1 (mul_nonneg hg0.le (by linarith))
  have a4 : g₀ * (B / 2) * (ω * R / (4 * B) - 1) = g₀ * ω * R / 8 - g₀ * B / 2 := by
    field_simp
    ring
  have a5 : g₀ * (B - 6) * b ≤ B * b := by
    have h1 : g₀ * (B - 6) ≤ B := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 hb0
  have a6 : 0 ≤ g₀ * B := by positivity
  have a7 : 0 ≤ g₀ * ω * R := by positivity
  linarith

end Rebuild

open Corner.Count Rows Rebuild

set_option maxHeartbeats 1600000 in
/-- **Section 1.9 for one large set near the limit.** -/
theorem rebuild : Rebuild := by
  intro N m α a b H Z S L K₀
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hpi4 : Real.pi < 3.15 := Real.pi_lt_d2
  obtain ⟨hh1, hh2, -⟩ := h_facts
  obtain ⟨θ₀, ω, z, τ, f, sh⟩ := exists_shift N m α a b H Z S L.fin L.Zper L.ab L.lo L.hi L.ends L.cont L.per L.mem L.ne L.eq L.N_le L.m_le
  set K : ℕ := K₀ + 1 with hKdef
  have hK1 : (1 : ℝ) ≤ K := by rw [hKdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) K₀]
  have hτ0 := sh.τ_pos
  have hτ1 := sh.τ_lt
  have hω0 := sh.w_pos
  set g₀ := τ ^ 2 / 2 with hg₀
  have hg0 : 0 < g₀ := by positivity
  have hg1 : g₀ ≤ 1 := by nlinarith
  -- the length of the blocks
  obtain ⟨B, hBB⟩ : ∃ B : ℕ, max 12 (1344 * K / (g₀ * ω)) ≤ B := exists_nat_ge _
  have hB12 : (12 : ℝ) ≤ B := (le_max_left _ _).trans hBB
  have hB1 : 1344 * (K : ℝ) ≤ g₀ * ω * B := by
    have h1 := (le_max_right _ _).trans hBB
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have hB12' : 12 ≤ B := by exact_mod_cast hB12
  have hB0 : (0 : ℝ) < B := by linarith
  -- the window of Z
  have hθ₀ : θ₀ ∉ Z := (sh.J_disj θ₀ ⟨by linarith, by linarith⟩).1
  obtain ⟨j₀, -⟩ := L.ne θ₀ hθ₀
  have hZne : Z.Nonempty := ⟨a j₀, (L.ends j₀).1⟩
  set F : Finset ℝ := (finite_window L.fin L.Zper).toFinset with hF
  have hFmem : ∀ x ∈ Z, -1 ≤ x → x ≤ 14 → x ∈ F := fun x hx h1 h2 => (Set.Finite.mem_toFinset _).2 ⟨hx, h1, h2⟩
  set δ₀ := min (1 / 2) (g₀ * ω / (128 * (F.card + 1) * B * (K + 1))) with hδ₀
  have hδ₀0 : 0 < δ₀ := by positivity
  obtain ⟨O, ηO, τ', hηO, hO, -, hZO, hOper, hOI, hOvol, -, hτ'0, hτ'1, hroom⟩ :=
    exists_choices sh L.fin L.Zper L.lo L.hi L.ends L.cont L.per L.mem L.ne L.eq hδ₀0
  have hηδ : ηO ≤ δ₀ := eta_le L.Zper hZne hηO ((min_le_left _ _).trans_lt (by norm_num)) (by rw [← hO]; exact hOvol)
  have hηO1 : ηO ≤ 1 := hηδ.trans ((min_le_left _ _).trans (by norm_num))
  have hηO2 : 128 * ((F.card : ℝ) + 1) * B * (K + 1) * ηO ≤ g₀ * ω := by
    have h1 := hηδ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  -- the heights
  set ρ := τ' / (K + 1) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρK : ρ * (K + 1) = τ' := by rw [hρ]; field_simp
  set Y := ((K : ℝ) + 1) * (√3 / 2 + ρ) + 3 + ρ with hY
  have hH : ∀ θ, τ' ≤ H θ + f θ := fun θ => by
    have h1 := sh.H_add_ge L.fin L.Zper L.lo L.hi L.ends L.cont L.per L.mem L.ne L.eq θ
    linarith
  obtain ⟨ηg, hηg, Rg, hglue⟩ := glue H f L.cont L.per sh.b_cont sh.b_per sh.b_odd τ' hτ'0 hH B Y ρ hρ0
  -- the errors
  set η := min (min ηg (ηO / 4)) (ω / 24) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ ηg := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ ηO / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η ≤ ω / 24 := min_le_right _ _
  set R₁ := 32 * (((K : ℝ) + F.card) * (B * (K + 1)) + B * K + K + g₀ * B) / (g₀ * ω) with hR₁
  refine ⟨η, hη0, max (max Rg 1) (max R₁ (max (4 * B / ηO) (8 * B / ω))), fun A X o R v φ r hM hR hnear hfar => ?_⟩
  obtain ⟨q1, q2⟩ := max_le_iff.1 hR
  obtain ⟨hRg, hR1⟩ := max_le_iff.1 q1
  obtain ⟨hR2, q3⟩ := max_le_iff.1 q2
  obtain ⟨hR3, hR4⟩ := max_le_iff.1 q3
  have hR0 : 0 < R := by linarith
  have w := hM.walk
  rw [hR₁, div_le_iff₀ (by positivity)] at hR2
  rw [div_le_iff₀ hηO] at hR3
  rw [div_le_iff₀ hω0] at hR4
  have hBR1 : (B : ℝ) / R ≤ ηO / 4 := by
    rw [div_le_iff₀ hR0]
    linarith
  have hBR2 : (B : ℝ) / R ≤ ω / 8 := by
    rw [div_le_iff₀ hR0]
    linarith
  have hr : ∀ i, r i ≤ K := fun i => (hM.r_le i).trans (Nat.le_succ _)
  have hp : (X.card : ℝ) ≤ 7 * R := by
    have h1 := (abs_le.1 (card_near w)).1
    have h2 : (X.card : ℝ) / R ≤ 7 := by
      have h3 : ω < Real.pi / 4 := sh.w_lt
      linarith
    rwa [div_le_iff₀ hR0] at h2
  -- good sides, good blocks, top blocks
  have hOfar : ∀ i, φ i ∉ O → ∀ x ∈ Z, ηO ≤ |φ i - x| := by
    intro i hi x hx
    by_contra hc
    push Not at hc
    exact hi (by rw [hO]; exact Metric.mem_thickening_iff.2 ⟨x, hx, by rwa [Real.dist_eq]⟩)
  have hrS : ∀ i, r i ≠ 0 → φ i ∉ O → r i = (S (φ i)).card := fun i h1 h2 =>
    hfar i h1 fun x hx => (hη2.trans (by linarith)).trans (hOfar i h2 x hx)
  set Good : ℕ → Prop := fun t => ∀ j < B, r (t * B + j) ≠ 0 ∧ φ (t * B + j) ∉ O with hGood
  set T := (Finset.range (X.card / B)).filter Good with hT
  set Top := (Finset.range (X.card / B)).filter
    (fun t => ∃ k : ℤ, φ (t * B) + k * (2 * Real.pi) ∈ Set.Icc (θ₀ - ω / 2) (θ₀ + ω / 2)) with hTop
  set Q : ℕ → Finset (ℝ × ℝ) := fun t => if t ∈ Top then plainRows B (r (t * B) - 1) ρ ∪ lastRow B (r (t * B) - 1) ρ τ else plainRows B (r (t * B)) ρ with hQ
  have hTmem : ∀ t ∈ T, (t + 1) * B ≤ X.card ∧ Good t := by
    intro t ht
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    exact ⟨(Nat.le_div_iff_mul_le (by omega)).1 (Finset.mem_range.1 h1), h2⟩
  have hBX : ∀ t ∈ T, B ≤ X.card := fun t ht => le_trans (by nlinarith) (hTmem t ht).1
  have hzero : ∀ t ∈ T, r (t * B) ≠ 0 ∧ φ (t * B) ∉ O := fun t ht => by
    have h1 := (hTmem t ht).2 0 (by omega)
    rwa [add_zero] at h1
  have hconst : ∀ t ∈ T, ∀ j < B, r (t * B + j) = r (t * B) := by
    intro t ht j hj
    obtain ⟨h1, h2⟩ := (hTmem t ht).2 j hj
    obtain ⟨h3, h4⟩ := hzero t ht
    rw [hrS _ h1 h2, hrS _ h3 h4]
    have h5 := Glue.turn_le w hR0 hj.le (hBX t ht) (t * B)
    have h6 : |φ (t * B + j) - φ (t * B)| < ηO := by linarith
    refine congrArg Finset.card (S_eq_of_gap L.Zper L.ends L.mem fun x hx hxZ => ?_)
    have h7 := hOfar _ h4 x hxZ
    have h8 : |x - φ (t * B)| ≤ |φ (t * B + j) - φ (t * B)| := by
      rw [Set.uIcc_comm] at hx
      exact Set.abs_sub_left_of_mem_uIcc hx
    rw [abs_sub_comm] at h7
    linarith
  have hr1 : ∀ t ∈ T, ((r (t * B) - 1 : ℕ) : ℝ) = (r (t * B) : ℝ) - 1 := fun t ht => by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (hzero t ht).1), Nat.cast_one]
  have hrK : ∀ t, (r (t * B) : ℝ) ≤ K := fun t => by exact_mod_cast hr (t * B)
  have hrρ : ∀ t, ρ * (r (t * B) : ℝ) ≤ τ' := fun t => by
    rw [← hρK]
    exact mul_le_mul_of_nonneg_left (by linarith [hrK t]) hρ0.le
  have hhρ : 0 < √3 / 2 + ρ := by linarith
  have hpat : ∀ t ∈ T, Pattern B Y ρ (Q t) := by
    intro t ht
    have h2 := mul_le_mul_of_nonneg_right (hrK t) hhρ.le
    simp only [hQ]
    split_ifs with h1
    · apply top_pattern hτ0 hτ1 (by omega) hρ0
      rw [hr1 t ht, hY]
      linarith
    · apply plain_pattern hρ0
      rw [hY]
      linarith
  have hheight : ∀ t ∈ T, ∀ c ∈ Q t, c.2 ≤ H (φ (t * B)) + f (φ (t * B)) - τ' := by
    intro t ht c hc
    obtain ⟨h3, h4⟩ := hzero t ht
    have hS := hrS _ h3 h4
    have hZ' : φ (t * B) ∉ Z := fun hx => h4 (hZO hx)
    simp only [hQ] at hc
    split_ifs at hc with h1
    · obtain ⟨-, k, hk⟩ := Finset.mem_filter.1 h1
      have hJ : φ (t * B) + k * (2 * Real.pi) ∈ Set.Icc (θ₀ - ω) (θ₀ + ω) := ⟨by linarith [hk.1], by linarith [hk.2]⟩
      have e1 := sh.room _ hJ
      have e2 : H (φ (t * B) + k * (2 * Real.pi)) = H (φ (t * B)) := L.per.int_mul k _
      have e3 : f (φ (t * B) + k * (2 * Real.pi)) = f (φ (t * B)) := sh.b_per.int_mul k _
      have e4 := S_add_int_mul L.Zper L.mem hZ' k
      have e5 := sh.b_eq _ hk
      rw [e2, e4, ← hS] at e1
      rw [e3] at e5
      have e6 := height_last (r := (r (t * B) : ℝ)) (ε := ρ) hτ'1 (hrρ t) e1
      have e7 : c.2 ≤ ((r (t * B) : ℝ) - 1) * (√3 / 2 + ρ) + 1 + ρ + τ := by
        rcases Finset.mem_union.1 hc with hc | hc
        · have h5 := (plain_place hρ0 hc).2.2.2.1
          rw [hr1 t ht] at h5
          linarith
        · have h5 := (last_place hτ0 hτ1 (by omega) hc).2.2.2
          rwa [hr1 t ht] at h5
      rw [e5]
      linarith
    · obtain ⟨s, hs, hcs⟩ := plain_height hc
      have e1 := hroom _ h4
      rw [← hS] at e1
      have hs' : (s : ℝ) + 1 ≤ r (t * B) := by exact_mod_cast hs
      have e2 := height_theta hρ0 hs' (hrρ t) e1
      rw [hcs]
      linarith
  obtain ⟨A', hcard, hsep, hdiam⟩ := hglue A X o R K₀ v φ r (hM.mono_error hη1) hRg (fun θ => (hnear θ).trans hη1) T Q
    (fun t ht => (hTmem t ht).1) hpat hheight
  refine ⟨A', ?_, hsep, hdiam⟩
  -- the count
  have hQcard : ∀ t ∈ T, (r (t * B) : ℝ) * ((B : ℝ) - 6) + (if t ∈ Top then g₀ * ((B : ℝ) - 6) else 0) ≤ ((Q t).card : ℕ) := by
    intro t ht
    simp only [hQ]
    split_ifs with h1
    · have h2 := card_top hτ0 hτ1 (show 6 ≤ B by omega) (r := r (t * B) - 1) hρ0
      rw [hr1 t ht] at h2
      refine le_trans (le_of_eq ?_) h2
      rw [hg₀]
      ring
    · rw [card_plainRows hρ0]
      push_cast
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith
  have hsum := block_sum (p := X.card) (Top := Top) hr (show 6 ≤ B by omega) (Finset.filter_subset _ _) hconst hQcard
  have hbadN : (Finset.range (X.card / B) \ T).card ≤ ((Finset.range X.card).filter (fun i => r i = 0)).card +
      ((Finset.range X.card).filter (fun i => φ i ∈ Metric.thickening ηO Z)).card := by
    rw [← hO]
    refine le_trans ?_ (Finset.card_union_le _ _)
    refine le_trans (Finset.card_le_card (t := ((Finset.range X.card).filter (fun i => r i = 0) ∪
      (Finset.range X.card).filter (fun i => φ i ∈ O)).image (fun i => i / B)) ?_) Finset.card_image_le
    intro t ht
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ht
    have h3 : ¬ Good t := fun hg => h2 (Finset.mem_filter.2 ⟨h1, hg⟩)
    simp only [hGood] at h3
    push Not at h3
    obtain ⟨j, hj, h4⟩ := h3
    have h5 : (t + 1) * B ≤ X.card := (Nat.le_div_iff_mul_le (by omega)).1 (Finset.mem_range.1 h1)
    have h6 : t * B + j ∈ Finset.range X.card := Finset.mem_range.2 (by nlinarith)
    refine Finset.mem_image.2 ⟨t * B + j, ?_, ?_⟩
    · by_cases h7 : r (t * B + j) = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h6, h7⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h6, h4 h7⟩)
    · rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]
  have hbad : ((Finset.range (X.card / B) \ T).card : ℝ) ≤ K + F.card * (4 * ηO * R + 1) := by
    have h1 := card_near_le w hR0 hη0.le hFmem hηO hηO1
    have h2 : (((Finset.range X.card).filter (fun i => r i = 0)).card : ℝ) ≤ K := by
      have h3 := hM.few.trans (Nat.le_succ K₀)
      exact_mod_cast h3
    have h3 : ((Finset.range (X.card / B) \ T).card : ℝ) ≤ (((Finset.range X.card).filter (fun i => r i = 0)).card : ℝ) +
        (((Finset.range X.card).filter (fun i => φ i ∈ Metric.thickening ηO Z)).card : ℝ) := by exact_mod_cast hbadN
    have h4 : (F.card : ℝ) * (2 * (ηO + η) * R + 1) ≤ F.card * (4 * ηO * R + 1) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have h5 : 2 * (ηO + η) * R ≤ 4 * ηO * R := mul_le_mul_of_nonneg_right (by linarith) hR0.le
      linarith
    linarith
  have htop := card_window_ge w hR0 hη0.le (show 0 < B by omega) (θ₀ := θ₀) hω0 sh.w_lt (by linarith)
  have hinter : (Top.card : ℝ) - (Finset.range (X.card / B) \ T).card ≤ (T ∩ Top).card := by
    have h1 : Top ⊆ (T ∩ Top) ∪ (Finset.range (X.card / B) \ T) := by
      intro t ht
      by_cases h2 : t ∈ T
      · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨h2, ht⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨(Finset.mem_filter.1 ht).1, h2⟩)
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h3 : (Top.card : ℝ) ≤ (T ∩ Top).card + (Finset.range (X.card / B) \ T).card := by exact_mod_cast h2
    linarith
  have hN : ((X.card / B : ℕ) : ℝ) * B ≤ 7 * R := by
    have h1 : ((X.card / B * B : ℕ) : ℝ) ≤ X.card := by exact_mod_cast Nat.div_mul_le_self _ _
    push_cast at h1
    linarith
  have hfin := final_numbers hK1 hB12 (Nat.cast_nonneg F.card) hg0 hg1 hω0 hR0 hB1 hηO.le hηO2 (by linarith) (by linarith)
    (Nat.cast_nonneg _) hbad htop hN
  have hg6 : 0 ≤ g₀ * ((B : ℝ) - 6) := mul_nonneg hg0.le (by linarith)
  have hint := mul_le_mul_of_nonneg_left hinter hg6
  have hout : ((A.filter (fun x => x ∉ convexHull ℝ (X : Set ℝ²))).card : ℝ) ≤ ((∑ i ∈ Finset.range X.card, r i : ℕ) : ℝ) + K := by
    have h1 := hM.count.trans (Nat.add_le_add_left (Nat.le_succ K₀) _)
    exact_mod_cast h1
  have hge : (A.filter (fun x => x ∉ convexHull ℝ (X : Set ℝ²))).card ≤ ∑ t ∈ T, (Q t).card := by
    have h1 : ((A.filter (fun x => x ∉ convexHull ℝ (X : Set ℝ²))).card : ℝ) ≤ ((∑ t ∈ T, (Q t).card : ℕ) : ℝ) := by linarith
    exact_mod_cast h1
  rw [hcard, ← Finset.card_filter_add_card_filter_not (s := A) (fun x => x ∈ convexHull ℝ (X : Set ℝ²))]
  exact Nat.add_le_add_left hge _

end E99Hoop.Corner
