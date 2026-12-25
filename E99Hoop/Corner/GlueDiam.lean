module

public import E99Hoop.Corner.GlueSep

@[expose] public section

/-!
# E99Hoop, Proposition 1.31, piece GLUE: the diameter of the new set, and `glue` (Lean push HCORNER)

The diameter is bounded by widths: every point `x` of the new set has `⟪x, e θ⟫ ≤ h_F(θ) + f θ - ε₀ / 2` for every `θ`, where `h_F` is the support
function of the diametral points of `A`; as `f` is odd under the half turn, every width of the new set is at most `diam A - ε₀`.

* `new_near`: a new point rises at most by its height over the hull of the cell.
* `new_far`, `support_ge`: far from its normal a new point is far below the support function of the cell.
* `glue`: the statement `Glue`.
-/

open scoped EuclideanGeometry
open scoped Classical
open Erdos99Lean (IsSide InConvexPosition diamPoints supportFn)

namespace E99Hoop.Corner

namespace Glue

open E99Hoop.SecOne E99Hoop.Close

noncomputable section

/- ### Periodic functions and angles -/

theorem unif {g : ℝ → ℝ} (hg : Continuous g) (hp : Function.Periodic g (2 * Real.pi)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ω > (0 : ℝ), ∀ x y, |x - y| < ω → |g x - g y| < ε := by
  have h1 : UniformContinuousOn g (Set.Icc (-1) (2 * Real.pi + 1)) := isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨d, hd, h2⟩ := Metric.uniformContinuousOn_iff.1 h1 ε hε
  refine ⟨min d 1, lt_min hd one_pos, ?_⟩
  intro x y hxy
  obtain ⟨n, ⟨hn1, hn2⟩, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos x 0
  have hxy1 := lt_of_lt_of_le hxy (min_le_left _ _)
  have hxy2 := abs_lt.1 (lt_of_lt_of_le hxy (min_le_right _ _))
  have h3 := h2 (x + n • (2 * Real.pi)) ⟨by linarith, by linarith⟩ (y + n • (2 * Real.pi)) ⟨by linarith, by linarith⟩
    (by rw [Real.dist_eq, add_sub_add_right_eq_sub]; exact hxy1)
  have h4 := hp.zsmul n x
  have h5 := hp.zsmul n y
  rw [h4, h5, Real.dist_eq] at h3
  exact h3

theorem bdd {g : ℝ → ℝ} (hg : Continuous g) (hp : Function.Periodic g (2 * Real.pi)) : ∃ G : ℝ, 0 ≤ G ∧ ∀ x, |g x| ≤ G := by
  obtain ⟨G, hG⟩ := isBounded_iff_forall_norm_le.1 (hp.isBounded_of_continuous Real.two_pi_pos.ne' hg)
  have h : ∀ x, |g x| ≤ G := fun x => hG _ ⟨x, rfl⟩
  exact ⟨G, (abs_nonneg _).trans (h 0), h⟩

theorem near_or_cos_le {ω : ℝ} (hω : 0 ≤ ω) (t : ℝ) : (∃ k : ℤ, |t + k * (2 * Real.pi)| < ω) ∨ Real.cos t ≤ Real.cos ω := by
  obtain ⟨n, ⟨hn1, hn2⟩, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t (-Real.pi)
  rw [zsmul_eq_mul] at hn1 hn2
  rcases lt_or_ge |t + n * (2 * Real.pi)| ω with h | h
  · exact Or.inl ⟨n, h⟩
  · right
    rw [← Real.cos_add_int_mul_two_pi t n, ← Real.cos_abs]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hω (abs_le.2 ⟨hn1, by linarith⟩) h

theorem one_sub_abs_le_cos (t : ℝ) : 1 - |t| ≤ Real.cos t := by
  rcases le_or_gt |t| 2 with h | h
  · have h1 := Real.one_sub_sq_div_two_le_cos (x := t)
    rw [← sq_abs t] at h1
    nlinarith [abs_nonneg t]
  · linarith [Real.neg_one_le_cos t]

/- ### The support function of the cell -/

variable {X : Finset ℝ²} {o : ℝ²} {R ε : ℝ} {v : ℕ → ℝ²} {φ : ℕ → ℝ}

theorem inner_le_support_of_hull {X : Finset ℝ²} {z : ℝ²} (hz : z ∈ convexHull ℝ (X : Set ℝ²)) (u : ℝ²) :
    inner ℝ z u ≤ supportFn (X : Set ℝ²) u := by
  have hlin : IsLinearMap ℝ (fun z : ℝ² => inner ℝ z u) :=
    ⟨fun x y => inner_add_left x y u, fun c x => by rw [real_inner_smul_left, smul_eq_mul]⟩
  have h : convexHull ℝ (X : Set ℝ²) ⊆ {z : ℝ² | inner ℝ z u ≤ supportFn (X : Set ℝ²) u} :=
    convexHull_min (fun x hx => Erdos99Lean.inner_le_supportFn X.finite_toSet.isBounded hx u) (convex_halfSpace_le hlin _)
  exact h hz

theorem corner_le_support (w : Walk X o R ε v φ) (i : ℕ) (u : ℝ²) : inner ℝ (v i) u ≤ supportFn (X : Set ℝ²) u :=
  Erdos99Lean.inner_le_supportFn X.finite_toSet.isBounded (Finset.mem_coe.2 (v_mem w i)) u

/-- Every direction is near the normal of a side. -/
theorem near_angle (w : Walk X o R ε v φ) (hR : 0 < R) (θ : ℝ) : ∃ j, ∃ k : ℤ, |θ + k * (2 * Real.pi) - φ j| ≤ 1 / R + ε := by
  have hcard : 1 ≤ X.card := Finset.card_pos.2 ⟨_, v_mem w 0⟩
  obtain ⟨n, ⟨hn1, hn2⟩, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos θ (φ 0)
  rw [zsmul_eq_mul] at hn1 hn2
  have hex : ∃ j, θ + n * (2 * Real.pi) < φ j := ⟨0 + X.card, by rw [w.per_φ]; exact hn2⟩
  have h1 := Nat.find_spec hex
  have h2 : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at h1
    linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h2
  have h3 : φ j ≤ θ + n * (2 * Real.pi) := not_lt.1 (Nat.find_min hex (by omega))
  rw [hj] at h1
  have h4 := turn_le w hR (le_refl 1) hcard j
  rw [Nat.cast_one] at h4
  refine ⟨j, n, ?_⟩
  rw [abs_of_nonneg (by linarith)]
  have h5 := (abs_le.1 h4).2
  have h6 : φ (j + 1) = φ j.succ := rfl
  linarith

theorem inner_place (w : Walk X o R ε v φ) (i : ℕ) (θ : ℝ) :
    |inner ℝ (v i) (e θ) - (inner ℝ o (e θ) + R * Real.cos (θ - φ i))| ≤ ε * R := by
  have h1 : inner ℝ (v i) (e θ) - (inner ℝ o (e θ) + R * Real.cos (θ - φ i)) = inner ℝ (v i - o - R • e (φ i)) (e θ) := by
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, inner_e_e, ← Real.cos_neg (φ i - θ), neg_sub]
    ring
  rw [h1]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_e, mul_one]
  exact w.pos i

/-- The support function of the cell is at least about `R` in every direction. -/
theorem support_ge (w : Walk X o R ε v φ) (hR : 0 < R) (θ : ℝ) :
    inner ℝ o (e θ) + R - 1 - 2 * ε * R ≤ supportFn (X : Set ℝ²) (e θ) := by
  obtain ⟨j, k, hj⟩ := near_angle w hR θ
  have h1 := (abs_le.1 (inner_place w j θ)).1
  have h2 := one_sub_abs_le_cos (θ + k * (2 * Real.pi) - φ j)
  have h3 : Real.cos (θ + k * (2 * Real.pi) - φ j) = Real.cos (θ - φ j) := by
    rw [← Real.cos_add_int_mul_two_pi (θ - φ j) k]
    congr 1
    ring
  rw [h3] at h2
  have h4 : R * (1 - (1 / R + ε)) ≤ R * Real.cos (θ - φ j) := mul_le_mul_of_nonneg_left (by linarith) hR.le
  have h5 : R * (1 - (1 / R + ε)) = R - 1 - ε * R := by
    field_simp
    ring
  have h6 := corner_le_support w j (e θ)
  linarith

/-- A new point rises at most by its height over the hull of the cell. -/
theorem new_near (w : Walk X o R ε v φ) (hR : 0 < R) (hε : 0 ≤ ε) {B : ℕ} (hB : B ≤ X.card) {σ : ℝ} (hσ : B * (B / R + ε) ≤ σ) (i : ℕ)
    {c : ℝ × ℝ} (h0 : 0 ≤ c.1) (h1 : c.1 + 1 ≤ B) (h2 : 0 ≤ c.2) (θ : ℝ) :
    inner ℝ (pt v φ i c) (e θ) ≤ supportFn (X : Set ℝ²) (e θ) + σ + c.2 := by
  have hj1 := Nat.floor_le h0
  have hj2 := Nat.lt_floor_add_one c.1
  have hjB : ⌊c.1⌋₊ + 1 ≤ B := by
    have : ((⌊c.1⌋₊ + 1 : ℕ) : ℝ) ≤ B := by push_cast; linarith
    exact_mod_cast this
  have key : ∀ j ≤ B, inner ℝ (v i) (e θ) + j * inner ℝ (J (e (φ i))) (e θ) ≤ supportFn (X : Set ℝ²) (e θ) + σ := by
    intro j hj
    have h3 := foot' w hR hε hB hσ i hj
    have h4' := abs_real_inner_le_norm (v (i + j) - v i - (j : ℝ) • J (e (φ i))) (e θ)
    rw [norm_e, mul_one] at h4'
    have h4 := (abs_le.1 (h4'.trans h3)).1
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left] at h4
    have h5 := corner_le_support w (i + j) (e θ)
    linarith
  have k1 := key ⌊c.1⌋₊ (by omega)
  have k2 := key (⌊c.1⌋₊ + 1) hjB
  push_cast at k2
  have h6 : inner ℝ (pt v φ i c) (e θ) = inner ℝ (v i) (e θ) + c.1 * inner ℝ (J (e (φ i))) (e θ) + c.2 * Real.cos (φ i - θ) := by
    unfold pt
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_e_e]
  have h7 : c.2 * Real.cos (φ i - θ) ≤ c.2 := mul_le_of_le_one_right h2 (Real.cos_le_one _)
  rw [h6]
  generalize inner ℝ (J (e (φ i))) (e θ) = q at *
  generalize inner ℝ (v i) (e θ) = p at *
  have h8 := mul_le_mul_of_nonneg_left k1 (by linarith : 0 ≤ (⌊c.1⌋₊ : ℝ) + 1 - c.1)
  have h9 := mul_le_mul_of_nonneg_left k2 (by linarith : 0 ≤ c.1 - (⌊c.1⌋₊ : ℝ))
  have h10 : p + c.1 * q ≤ supportFn (X : Set ℝ²) (e θ) + σ := by linarith
  linarith

theorem new_far (w : Walk X o R ε v φ) (i : ℕ) (c : ℝ × ℝ) (θ : ℝ) :
    inner ℝ (pt v φ i c) (e θ) ≤ inner ℝ o (e θ) + R * Real.cos (θ - φ i) + ε * R + (|c.1| + |c.2|) := by
  have h1 := (abs_le.1 (inner_place w i θ)).2
  have h2 := real_inner_le_norm (pt v φ i c - v i) (e θ)
  have h3 := norm_pt_sub_le v φ i c
  rw [norm_e, mul_one, inner_sub_left] at h2
  linarith

/- ### Widths and the diameter -/

theorem diamPoints_nonempty {A : Finset ℝ²} (hA : A.Nonempty) : (diamPoints A).Nonempty := by
  obtain ⟨p, hp, q, hq, h⟩ := Erdos99Lean.exists_dist_eq_diam A hA
  exact ⟨p, (Erdos99Lean.mem_diamPoints A p).2 ⟨hp, q, hq, h⟩⟩

/-- If all support values of `A'` stay `ε₀ / 2` below `h_F + f`, `f` odd under the half turn, then `A'` has a smaller diameter. -/
theorem diam_lt_of_support {A A' : Finset ℝ²} (hA : A.Nonempty) {f : ℝ → ℝ} (hf : ∀ θ, f (θ + Real.pi) = -f θ) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hD : ε₀ ≤ Metric.diam (A : Set ℝ²))
    (h : ∀ x ∈ A', ∀ θ, inner ℝ x (e θ) ≤ supportFn (diamPoints A : Set ℝ²) (e θ) + f θ - ε₀ / 2) :
    Metric.diam (A' : Set ℝ²) < Metric.diam (A : Set ℝ²) := by
  have hF : (diamPoints A : Set ℝ²).Nonempty := Finset.coe_nonempty.2 (diamPoints_nonempty hA)
  have hFb : Bornology.IsBounded (diamPoints A : Set ℝ²) := (diamPoints A).finite_toSet.isBounded
  have hFA : Metric.diam (diamPoints A : Set ℝ²) ≤ Metric.diam (A : Set ℝ²) :=
    Metric.diam_mono (Finset.coe_subset.2 (Erdos99Lean.diamPoints_subset A)) A.finite_toSet.isBounded
  suffices hle : Metric.diam (A' : Set ℝ²) ≤ Metric.diam (A : Set ℝ²) - ε₀ by linarith
  refine Metric.diam_le_of_forall_dist_le (by linarith) ?_
  intro x hx y hy
  rcases eq_or_ne x y with rfl | hne
  · rw [dist_self]
    linarith
  have hd : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨θ, -, hθ⟩ := exists_e_eq (v := ‖x - y‖⁻¹ • (x - y)) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hd.ne'])
  have h1 : inner ℝ (x - y) (e θ) = ‖x - y‖ := by
    rw [← hθ, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [inner_sub_left] at h1
  have h2 := h x hx θ
  have h3 := h y hy (θ + Real.pi)
  rw [e_add_pi, inner_neg_right, hf] at h3
  have h4 := Erdos99Lean.dirWidth_le_diam hF hFb (norm_e θ)
  rw [Erdos99Lean.dirWidth_eq_supportFn_add hF hFb] at h4
  rw [dist_eq_norm]
  linarith

end

end Glue

open Glue in
/-- **Section 1.9, separation and diameter**: the statement `Glue`. -/
theorem glue : Glue := by
  intro H f hH hHp hf hfp hodd ε₀ hε₀ hHf B Y ρ hρ
  obtain ⟨ω₁, hω₁, hu₁⟩ := unif hH hHp (by linarith : 0 < ε₀ / 8)
  obtain ⟨ω₂, hω₂, hu₂⟩ := unif hf hfp (by linarith : 0 < ε₀ / 8)
  obtain ⟨G₁, hG₁, hb₁⟩ := bdd hH hHp
  obtain ⟨G₂, hG₂, hb₂⟩ := bdd hf hfp
  obtain ⟨ω, hω, hω1, hωa, hωb⟩ : ∃ ω : ℝ, 0 < ω ∧ ω ≤ 1 ∧ ω ≤ ω₁ ∧ ω ≤ ω₂ :=
    ⟨min 1 (min ω₁ ω₂), lt_min one_pos (lt_min hω₁ hω₂), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hcos : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < 1 - Real.cos t := by
    intro t ht ht1
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith [Real.pi_gt_three]) ht
    rw [Real.cos_zero] at this
    linarith
  have hBpos : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  obtain ⟨ψ, hψ0, hψ1, hψB⟩ : ∃ ψ : ℝ, 0 < ψ ∧ ψ ≤ 1 ∧ ((B : ℝ) + 3) * ψ ^ 2 ≤ 10 := by
    have h1 : 1 / ((B : ℝ) + 3) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    refine ⟨1 / ((B : ℝ) + 3), by positivity, h1, ?_⟩
    have : ((B : ℝ) + 3) * (1 / ((B : ℝ) + 3)) ^ 2 = 1 / ((B : ℝ) + 3) := by field_simp
    rw [this]
    linarith
  have hc₀ := hcos ω hω hω1
  have hc₁ := hcos ψ hψ0 hψ1
  set c₀ := 1 - Real.cos ω with hc₀def
  set c₁ := 1 - Real.cos ψ with hc₁def
  obtain ⟨σ, hσ0, hσ1, hσρ, hσε⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 20 ∧ σ ≤ ρ ∧ σ ≤ ε₀ / 8 :=
    ⟨min (1 / 20) (min ρ (ε₀ / 8)), lt_min (by norm_num) (lt_min hρ (by linarith)), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨η, hη0, hη1, hη2, hη3, hη4⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ σ / (2 * (B + 1)) ∧ η ≤ ε₀ / 8 ∧ η ≤ c₀ / 8 ∧ η ≤ c₁ / 4 :=
    ⟨min (σ / (2 * (B + 1))) (min (ε₀ / 8) (min (c₀ / 8) (c₁ / 4))),
      lt_min (by positivity) (lt_min (by linarith) (lt_min (by linarith) (by linarith))), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hYpos := abs_nonneg Y
  have hR1 : 0 ≤ 2 * ((B : ℝ) + 1) ^ 2 / σ := by positivity
  have hR2 : 0 ≤ 2 * (1 + 2 * ((B : ℝ) + |Y|)) / c₁ := by positivity
  have hR3 : 0 ≤ 2 * (4 + B + |Y| + G₁ + G₂ + 2 * ε₀) / c₀ := by positivity
  refine ⟨η, hη0, 1 + ε₀ + 2 * ((B : ℝ) + 1) ^ 2 / σ + 2 * (1 + 2 * ((B : ℝ) + |Y|)) / c₁ + 2 * (4 + B + |Y| + G₁ + G₂ + 2 * ε₀) / c₀, ?_⟩
  intro A X o R K v φ r hM hR hthick T Q hT hQ hQh
  have hRpos : 0 < R := by linarith
  have w := hM.walk
  have hσB : B * (B / R + η) ≤ σ := by
    have h1 : 2 * ((B : ℝ) + 1) ^ 2 ≤ R * σ := by
      rw [← div_le_iff₀ hσ0]
      linarith
    have h2 : (B : ℝ) * (B / R) ≤ σ / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hRpos]
      nlinarith
    have h3 : (B : ℝ) * η ≤ σ / 2 := by
      rw [le_div_iff₀ (by positivity)] at hη1
      nlinarith
    linarith
  have hbig : 1 + 2 * ((B : ℝ) + |Y|) ≤ R * (1 - Real.cos ψ - 2 * η) := by
    have h1 : 2 * (1 + 2 * ((B : ℝ) + |Y|)) ≤ R * c₁ := by
      rw [← div_le_iff₀ hc₁]
      linarith
    have h2 : R * (c₁ / 2) ≤ R * (1 - Real.cos ψ - 2 * η) := mul_le_mul_of_nonneg_left (by linarith) hRpos.le
    linarith
  have hfar : 4 + B + |Y| + G₁ + G₂ + 2 * ε₀ ≤ R * (c₀ - 3 * η) := by
    have h1 : 2 * (4 + B + |Y| + G₁ + G₂ + 2 * ε₀) ≤ R * c₀ := by
      rw [← div_le_iff₀ hc₀]
      linarith
    have h2 : R * (c₀ / 2) ≤ R * (c₀ - 3 * η) := mul_le_mul_of_nonneg_left (by linarith) hRpos.le
    linarith
  obtain ⟨A', hcard, hsep, hmem⟩ :=
    exists_newSet w hRpos hη0.le hM.sub hM.sep hσB hσ1 hσρ hρ hψ0.le hψ1 hψB hbig T Q hT hQ
  refine ⟨A', hcard, hsep, ?_⟩
  refine diam_lt_of_support ⟨_, hM.sub (v_mem w 0)⟩ hodd hε₀ (by rw [hM.diam]; linarith) ?_
  intro x hx θ
  have hS : supportFn (X : Set ℝ²) (e θ) ≤ supportFn (diamPoints A : Set ℝ²) (e θ) - H θ + η := by
    have h1 := (abs_le.1 (hthick θ)).1
    unfold thick at h1
    linarith
  have hHfθ := hHf θ
  rcases hmem x hx with hx | ⟨t, ht, c, hc, rfl⟩
  · have h1 := inner_le_support_of_hull hx (e θ)
    linarith
  · obtain ⟨h1, h2, h3, h4, -⟩ := (hQ t ht).1 c hc
    have h5 := hQh t ht c hc
    have hs3 : 0 ≤ √3 := Real.sqrt_nonneg _
    have h6 : 0 ≤ c.2 := by linarith
    have hBX : B ≤ X.card := le_trans (by nlinarith) (hT t ht)
    rcases near_or_cos_le hω.le (θ - φ (t * B)) with ⟨k, hk⟩ | hk
    · have h7 := new_near w hRpos hη0.le hBX hσB (t * B) (by linarith) (by linarith) h6 θ
      have h8 : θ - φ (t * B) + k * (2 * Real.pi) = θ + k * (2 * Real.pi) - φ (t * B) := by ring
      rw [h8] at hk
      have h9 := (abs_lt.1 (hu₁ _ _ (lt_of_lt_of_le hk hωa))).1
      have h10 := (abs_lt.1 (hu₂ _ _ (lt_of_lt_of_le hk hωb))).1
      have h11 : H (θ + k * (2 * Real.pi)) = H θ := hHp.int_mul k θ
      have h12 : f (θ + k * (2 * Real.pi)) = f θ := hfp.int_mul k θ
      rw [h11] at h9
      rw [h12] at h10
      linarith
    · have h7 := new_far w (t * B) c θ
      have h8 := support_ge w hRpos θ
      have h9 : R * Real.cos (θ - φ (t * B)) ≤ R * Real.cos ω := mul_le_mul_of_nonneg_left hk hRpos.le
      have h10 : |c.1| + |c.2| ≤ B + |Y| := by
        rw [abs_of_nonneg h6, abs_of_nonneg (by linarith : 0 ≤ c.1)]
        linarith [le_abs_self Y]
      have h11 := (abs_le.1 (hb₁ θ)).1
      have h12 := (abs_le.1 (hb₂ θ)).1
      have h13 : R * (c₀ - 3 * η) = R - R * Real.cos ω - 3 * (η * R) := by
        rw [hc₀def]
        ring
      rw [h13] at hfar
      have h14 : η ≤ 1 := by
        have : σ / (2 * ((B : ℝ) + 1)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        linarith
      linarith

end E99Hoop.Corner
