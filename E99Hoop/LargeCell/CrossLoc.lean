module

public import E99Hoop.LargeCell.PhaseOn

@[expose] public section

/-!
# E99Hoop, Section 1: the local crossing lemma for two directions (Lean push HLARGE, piece PHASE)

`ph_cross`: two strips whose edge vectors `u₁`, `u₂` satisfy `|⟨u₁, u₂⟩| ≤ 1/2 - η` and that pass within `ηN/40` of each other, with at
least `7N` steps on both sides of these places, have a rhombus in common. Over the bisector `c` of the two normals one strip falls with a
slope at least `η/4` and the other one rises (`ph_axis`).
-/

open scoped EuclideanGeometry
open scoped Classical
open Set
open E99Hoop.SecOne

namespace E99Hoop.LargeC

noncomputable section

/-- The numbers behind `ph_axis`. -/
theorem ph_axis_num {η k m x y N : ℝ} (hη : 0 < η) (hk0 : 0 ≤ k) (hk1 : k ≤ 1 / 2 - η) (hm : 0 < m) (hkm : k ^ 2 + m ^ 2 = 1)
    (hN : 0 < N) (hN2 : N ^ 2 = 2 * (1 + k)) (hx : |x| < 1 / 2) (hy : √3 / 2 < y) :
    N / 5 ≤ y * (1 + k) - m * x ∧ η / 4 * N ≤ (1 + k) * x + m * y := by
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : 0 < √3 := by positivity
  have h3a : 1.73 < √3 := by nlinarith
  have h3b : √3 < 1.74 := by nlinarith
  have hm1 : m ≤ 1 := by nlinarith
  have hNle : N ≤ 1.42 * (1 + k) := by
    by_contra hno
    push Not at hno
    have : (1.42 * (1 + k)) ^ 2 < N ^ 2 := by gcongr
    nlinarith
  constructor
  · have h1 : √3 / 2 * (1 + k) ≤ y * (1 + k) := mul_le_mul_of_nonneg_right hy.le (by linarith)
    have h2 : m * x ≤ 1 * (1 / 2) := by nlinarith
    nlinarith
  · have h1 : m * (√3 / 2) ≤ m * y := mul_le_mul_of_nonneg_left hy.le hm.le
    have h2 : -((1 + k) * (1 / 2)) ≤ (1 + k) * x := by nlinarith
    -- (√3 m)² - (1 + k)² = (1 + k)(2 - 4k)
    have h4 : (√3 * m - (1 + k)) * (√3 * m + (1 + k)) = (1 + k) * (2 - 4 * k) := by
      have : (√3 * m) ^ 2 = 3 * (1 - k ^ 2) := by rw [mul_pow, h3]; linarith
      nlinarith
    have h5 : (1 + k) * (4 * η) ≤ (1 + k) * (2 - 4 * k) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h6 : √3 * m + (1 + k) ≤ 3.3 := by nlinarith
    have h7 : 0 < √3 * m + (1 + k) := by positivity
    have h8 : 0 < √3 * m - (1 + k) := by
      by_contra hno
      push Not at hno
      have : (√3 * m - (1 + k)) * (√3 * m + (1 + k)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hno h7.le
      have : 0 < (1 + k) * (4 * η) := by positivity
      linarith
    have h9 : (1 + k) * (4 * η) ≤ (√3 * m - (1 + k)) * 3.3 := by
      have : (√3 * m - (1 + k)) * (√3 * m + (1 + k)) ≤ (√3 * m - (1 + k)) * 3.3 := mul_le_mul_of_nonneg_left h6 h8.le
      linarith
    have h10 : η / 4 * N ≤ η / 4 * (1.42 * (1 + k)) := mul_le_mul_of_nonneg_left hNle (by linarith)
    have h11 : 0 < η * (1 + k) := by positivity
    nlinarith

/-- The axis over which the steps of the first strip fall and those of the second one rise. -/
theorem ph_axis {u₁ u₂ : ℝ²} (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) {η : ℝ} (hη : 0 < η) (hk0 : 0 ≤ inner ℝ u₁ u₂)
    (hk1 : inner ℝ u₁ u₂ ≤ 1 / 2 - η) (hm : 0 < cross u₁ u₂) :
    ∃ c : ℝ², ‖c‖ = 1 ∧
      (∀ w, ‖w‖ = 1 → |inner ℝ u₁ w| < 1 / 2 → √3 / 2 < cross u₁ w →
        1 / 5 ≤ inner ℝ c w ∧ cross c w ≤ -(η / 4 * inner ℝ c w)) ∧
      (∀ w, ‖w‖ = 1 → |inner ℝ u₂ w| < 1 / 2 → √3 / 2 < cross u₂ w →
        1 / 5 ≤ inner ℝ c w ∧ η / 4 * inner ℝ c w ≤ cross c w) := by
  have e1 : u₁ 0 ^ 2 + u₁ 1 ^ 2 = 1 := by rw [← norm_sq_eq, h1]; norm_num
  have e2 : u₂ 0 ^ 2 + u₂ 1 ^ 2 = 1 := by rw [← norm_sq_eq, h2]; norm_num
  have hkm : (inner ℝ u₁ u₂ : ℝ) ^ 2 + cross u₁ u₂ ^ 2 = 1 := by
    rw [inner_eq]
    unfold cross
    linear_combination (u₂ 0 ^ 2 + u₂ 1 ^ 2) * e1 + e2
  set k : ℝ := inner ℝ u₁ u₂ with hk
  set m : ℝ := cross u₁ u₂ with hmdef
  have hN2 : ‖J (u₁ + u₂)‖ ^ 2 = 2 * (1 + k) := by
    rw [norm_J, norm_sq_eq, hk, inner_eq]
    simp only [PiLp.add_apply]
    linear_combination e1 + e2
  have hN : 0 < ‖J (u₁ + u₂)‖ := by
    rcases (norm_nonneg (J (u₁ + u₂))).lt_or_eq with h | h
    · exact h
    · rw [← h] at hN2
      nlinarith
  set N := ‖J (u₁ + u₂)‖ with hNdef
  have hcn : ‖N⁻¹ • J (u₁ + u₂)‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hN.le, ← hNdef, inv_mul_cancel₀ hN.ne']
  have hle : ∀ w : ℝ², ‖w‖ = 1 → inner ℝ (N⁻¹ • J (u₁ + u₂)) w ≤ 1 := by
    intro w hw
    have := real_inner_le_norm (N⁻¹ • J (u₁ + u₂)) w
    rwa [hcn, hw, one_mul] at this
  have hin : ∀ w : ℝ², inner ℝ (N⁻¹ • J (u₁ + u₂)) w = (cross u₁ w + cross u₂ w) / N := by
    intro w
    rw [real_inner_smul_left, inner_J_left, cross_add_left]
    ring
  have hcr : ∀ w : ℝ², cross (N⁻¹ • J (u₁ + u₂)) w = -((inner ℝ u₁ w + inner ℝ u₂ w) / N) := by
    intro w
    rw [cross_smul_left, ← inner_J_left, J_J, inner_neg_left, inner_add_left]
    ring
  refine ⟨N⁻¹ • J (u₁ + u₂), hcn, fun w hw hx hy => ?_, fun w hw hx hy => ?_⟩
  · obtain ⟨a1, a2⟩ := ph_axis_num hη hk0 hk1 hm hkm hN hN2 hx hy
    have f1 : cross u₂ w = k * cross u₁ w - m * inner ℝ u₁ w := by
      rw [hk, hmdef, inner_eq, inner_eq]
      unfold cross
      linear_combination -(u₂ 0 * w 1 - u₂ 1 * w 0) * e1
    have f2 : inner ℝ u₂ w = k * inner ℝ u₁ w + m * cross u₁ w := by
      rw [hk, hmdef, inner_eq, inner_eq, inner_eq]
      unfold cross
      linear_combination -(u₂ 0 * w 0 + u₂ 1 * w 1) * e1
    constructor
    · rw [hin, f1, le_div_iff₀ hN]
      linarith
    · have b1 : η / 4 ≤ (inner ℝ u₁ w + inner ℝ u₂ w) / N := by
        rw [f2, le_div_iff₀ hN]
        linarith
      have b2 : η / 4 * inner ℝ (N⁻¹ • J (u₁ + u₂)) w ≤ η / 4 * 1 := mul_le_mul_of_nonneg_left (hle w hw) (by linarith)
      rw [hcr]
      linarith
  · have hx' : |-(inner ℝ u₂ w : ℝ)| < 1 / 2 := by rwa [abs_neg]
    obtain ⟨a1, a2⟩ := ph_axis_num hη hk0 hk1 hm hkm hN hN2 hx' hy
    have f1 : cross u₁ w = k * cross u₂ w + m * inner ℝ u₂ w := by
      rw [hk, hmdef, inner_eq, inner_eq]
      unfold cross
      linear_combination -(u₁ 0 * w 1 - u₁ 1 * w 0) * e2
    have f2 : inner ℝ u₁ w = k * inner ℝ u₂ w - m * cross u₂ w := by
      rw [hk, hmdef, inner_eq, inner_eq, inner_eq]
      unfold cross
      linear_combination -(u₁ 0 * w 0 + u₁ 1 * w 1) * e2
    constructor
    · rw [hin, f1, le_div_iff₀ hN]
      linarith
    · have b1 : (inner ℝ u₁ w + inner ℝ u₂ w) / N ≤ -(η / 4) := by
        rw [f2, div_le_iff₀ hN]
        linarith
      have b2 : η / 4 * inner ℝ (N⁻¹ • J (u₁ + u₂)) w ≤ η / 4 * 1 := mul_le_mul_of_nonneg_left (hle w hw) (by linarith)
      rw [hcr]
      linarith

/-- Steps add up. -/
theorem ph_steps (z : ℕ → ℝ²) (c : ℝ²) {a : ℝ} {L : ℕ} (h : ∀ k < L, a ≤ inner ℝ c (z (k + 1) - z k)) (i n : ℕ) (hin : i + n ≤ L) :
    a * n ≤ inner ℝ c (z (i + n)) - inner ℝ c (z i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 := h (i + n) (by omega)
    rw [inner_sub_right] at h2
    push_cast
    rw [← add_assoc]
    linarith

section
variable {X : Finset ℝ²} (hX : Erdos99.IsSeparated X) (htri : ¬ Erdos99.HasUnitTriangle X)
include hX htri

theorem ph_cross_aux {p q : ℝ² × ℝ²} (hp : IsStrip X p) (hq : IsStrip X q) {η : ℝ} (hη : 0 < η) (hk0 : 0 ≤ inner ℝ (edir p) (edir q))
    (hk1 : inner ℝ (edir p) (edir q) ≤ 1 / 2 - η) (hm : 0 < cross (edir p) (edir q)) {N i j : ℕ} (hN : 1 ≤ N) (hi : 7 * N ≤ i)
    (hi' : i + 7 * N ≤ hopLen X p) (hj : 7 * N ≤ j) (hj' : j + 7 * N ≤ hopLen X q) {d : ℝ} (hd : ‖mids X p i - mids X q j‖ ≤ d)
    (hdN : d ≤ η * N / 40) : ShareRhombus (dart X p) (hopLen X p) (dart X q) (hopLen X q) := by
  obtain ⟨c, hc, h1, h2⟩ := ph_axis (hp.norm_dir hX htri) (hq.norm_dir hX htri) hη hk0 hk1 hm
  have hη1 : η ≤ 1 / 2 := by linarith
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have sp : ∀ k < hopLen X p, _ := fun k hk => (let ⟨a, b, c⟩ := mids_step hX htri hk; h1 _ a b c)
  have sq : ∀ k < hopLen X q, _ := fun k hk => (let ⟨a, b, c⟩ := mids_step hX htri hk; h2 _ a b c)
  -- the functionals `±⟨J c, ·⟩ - (η/8)⟨c, ·⟩`
  have ef : ∀ (σ a : ℝ) (v : ℝ²), inner ℝ (σ • J c + a • c) v = σ * cross c v + a * inner ℝ c v := by
    intro σ a v
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_J_left]
  have tp := strictMonoOn_midline c (dart X p) (hopLen X p) (fun k hk => lt_of_lt_of_le (by norm_num) (sp k hk).1)
  have tq := strictMonoOn_midline c (dart X q) (hopLen X q) (fun k hk => lt_of_lt_of_le (by norm_num) (sq k hk).1)
  have gp := strictMonoOn_midline ((-1 : ℝ) • J c + (-(η / 8)) • c) (dart X p) (hopLen X p) (fun k hk => by
    obtain ⟨a1, a2⟩ := sp k hk
    rw [ef]
    unfold mids at a1 a2
    nlinarith)
  have gq := strictMonoOn_midline ((1 : ℝ) • J c + (-(η / 8)) • c) (dart X q) (hopLen X q) (fun k hk => by
    obtain ⟨a1, a2⟩ := sq k hk
    rw [ef]
    unfold mids at a1 a2
    nlinarith)
  simp only [ef] at gp gq
  have mp : ∀ k : ℕ, midline (dart X p) (k : ℝ) = mids X p k := fun k => curve_natCast _ k
  have mq : ∀ k : ℕ, midline (dart X q) (k : ℝ) = mids X q k := fun k => curve_natCast _ k
  -- the whole numbers involved
  obtain ⟨a, rfl⟩ : ∃ a, i = a + N := ⟨i - N, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, j = b + 7 * N := ⟨j - 7 * N, by omega⟩
  have ip : ∀ k : ℕ, k ≤ hopLen X p → (k : ℝ) ∈ Icc (0 : ℝ) (hopLen X p) := fun k hk => ⟨k.cast_nonneg, Nat.cast_le.2 hk⟩
  have iq : ∀ k : ℕ, k ≤ hopLen X q → (k : ℝ) ∈ Icc (0 : ℝ) (hopLen X q) := fun k hk => ⟨k.cast_nonneg, Nat.cast_le.2 hk⟩
  have P1 := ph_steps (mids X p) c (fun k hk => (sp k hk).1) a N (by omega)
  have P2 := ph_steps (mids X p) c (fun k hk => (sp k hk).1) (a + N) N (by omega)
  have Q1 := ph_steps (mids X q) c (fun k hk => (sq k hk).1) b (7 * N) (by omega)
  have Q2 := ph_steps (mids X q) c (fun k hk => (sq k hk).1) (b + 7 * N) (7 * N) (by omega)
  have up : ∀ k < hopLen X p, -1 ≤ inner ℝ (-c) (mids X p (k + 1) - mids X p k) := by
    intro k hk
    have h3 := real_inner_le_norm c (mids X p (k + 1) - mids X p k)
    rw [hc, (mids_step hX htri hk).1, one_mul] at h3
    rw [inner_neg_left]
    linarith
  have P3 := ph_steps (mids X p) (-c) up a N (by omega)
  have P4 := ph_steps (mids X p) (-c) up (a + N) N (by omega)
  rw [inner_neg_left, inner_neg_left] at P3 P4
  push_cast at Q1 Q2
  have d1 : |inner ℝ c (mids X p (a + N)) - inner ℝ c (mids X q (b + 7 * N))| ≤ d := by
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rwa [hc, one_mul]
  have d2 : |cross c (mids X p (a + N)) - cross c (mids X q (b + 7 * N))| ≤ d := by
    rw [← inner_J_left, ← inner_J_left, ← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rwa [norm_J, hc, one_mul]
  obtain ⟨d1a, d1b⟩ := abs_le.1 d1
  obtain ⟨d2a, d2b⟩ := abs_le.1 d2
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  have hηN : 0 < η * N := by positivity
  have hηN' : η * N ≤ 1 / 2 * N := mul_le_mul_of_nonneg_right hη1 (by linarith)
  have hηd : η * d ≤ 1 / 2 * d := mul_le_mul_of_nonneg_right hη1 hd0
  have ap : a ≤ hopLen X p := by omega
  have ap1 : a + N ≤ hopLen X p := by omega
  have ap2 : a + N + N ≤ hopLen X p := by omega
  have bq : b ≤ hopLen X q := by omega
  have bq1 : b + 7 * N ≤ hopLen X q := by omega
  have bq2 : b + 7 * N + 7 * N ≤ hopLen X q := by omega
  have hNpos : 0 < N := hN
  refine IsStrip.share_of_over hX htri hq (σ₀ := (a : ℕ)) (σ₁ := (a + N + N : ℕ)) (τ₀ := (b : ℕ)) (τ₁ := (b + 7 * N + 7 * N : ℕ))
    a.cast_nonneg (Nat.cast_le.2 (by omega)) (Nat.cast_le.2 ap2) b.cast_nonneg (Nat.cast_le.2 (by omega)) (Nat.cast_le.2 bq2) hc
    (tq.mono (Icc_subset_Icc b.cast_nonneg (Nat.cast_le.2 bq2))) ?_ ?_ ?_
  · intro σ hσ
    have hσ' : σ ∈ Icc (0 : ℝ) (hopLen X p) := ⟨a.cast_nonneg.trans hσ.1, hσ.2.trans (Nat.cast_le.2 ap2)⟩
    have h3 := tp.monotoneOn (ip a ap) hσ' hσ.1
    have h4 := tp.monotoneOn hσ' (ip _ ap2) hσ.2
    simp only [mp] at h3 h4
    rw [mq, mq]
    constructor
    · linarith
    · linarith
  · intro τ hτ he
    have hτ' : τ ∈ Icc (0 : ℝ) (hopLen X q) := ⟨b.cast_nonneg.trans hτ.1, hτ.2.trans (Nat.cast_le.2 bq2)⟩
    rw [mp] at he ⊢
    have h3 : τ < (b + 7 * N : ℕ) := by
      by_contra hno
      push Not at hno
      have := tq.monotoneOn (iq _ bq1) hτ' hno
      simp only [mq] at this
      linarith
    have h4 := gq hτ' (iq _ bq1) h3
    have h5 := gp (ip a ap) (ip _ ap1) (Nat.cast_lt.2 (by omega : a < a + N))
    simp only [mp, mq, he] at h4 h5
    nlinarith
  · intro τ hτ he
    have hτ' : τ ∈ Icc (0 : ℝ) (hopLen X q) := ⟨b.cast_nonneg.trans hτ.1, hτ.2.trans (Nat.cast_le.2 bq2)⟩
    rw [mp] at he ⊢
    have h3 : (b + 7 * N : ℕ) < τ := by
      by_contra hno
      push Not at hno
      have := tq.monotoneOn hτ' (iq _ bq1) hno
      simp only [mq] at this
      linarith
    have h4 := gq (iq _ bq1) hτ' h3
    have h5 := gp (ip _ ap1) (ip _ ap2) (Nat.cast_lt.2 (by omega : a + N < a + N + N))
    simp only [mp, mq, he] at h4 h5
    nlinarith

/-- A rhombus of the reversed strip is a rhombus of the strip. -/
theorem phOn_of_rev {q : ℝ² × ℝ²} (hq : IsStrip X q) {Q : Finset ℝ²} (h : phOn X (revDart (hopEnd X q)) Q) : phOn X q Q := by
  obtain ⟨k, hk, rfl⟩ := h
  rw [hq.hopLen_rev hX htri] at hk
  refine ⟨hopLen X q - (k + 1), by omega, ?_⟩
  rw [hq.dart_rev hX htri hk.le, hq.dart_rev hX htri hk, rhomb_rev, show hopLen X q - (k + 1) + 1 = hopLen X q - k by omega]

theorem ph_share_on {p q : ℝ² × ℝ²} (h : ShareRhombus (dart X p) (hopLen X p) (dart X q) (hopLen X q)) :
    ∃ Q, phOn X p Q ∧ phOn X q Q := by
  obtain ⟨k, hk, l, hl, e⟩ := h
  exact ⟨_, ⟨k, hk, rfl⟩, ⟨l, hl, e⟩⟩

theorem ph_cross_pos {p q : ℝ² × ℝ²} (hp : IsStrip X p) (hq : IsStrip X q) {η : ℝ} (hη : 0 < η)
    (hk0 : 0 ≤ inner ℝ (edir p) (edir q)) (hk1 : inner ℝ (edir p) (edir q) ≤ 1 / 2 - η) {N i j : ℕ} (hN : 1 ≤ N) (hi : 7 * N ≤ i)
    (hi' : i + 7 * N ≤ hopLen X p) (hj : 7 * N ≤ j) (hj' : j + 7 * N ≤ hopLen X q) {d : ℝ} (hd : ‖mids X p i - mids X q j‖ ≤ d)
    (hdN : d ≤ η * N / 40) : ∃ Q, phOn X p Q ∧ phOn X q Q := by
  rcases lt_trichotomy (cross (edir p) (edir q)) 0 with h | h | h
  · obtain ⟨Q, h1, h2⟩ := ph_share_on hX htri (ph_cross_aux hX htri hq hp hη (by rwa [real_inner_comm]) (by rwa [real_inner_comm])
      (by rw [cross_swap]; linarith) hN hj hj' hi hi' (by rwa [norm_sub_rev]) hdN)
    exact ⟨Q, h2, h1⟩
  · exfalso
    have h1 : ‖edir p‖ ^ 2 = 1 := by rw [show ‖edir p‖ = 1 from hp.norm_dir hX htri]; norm_num
    have h2 : ‖edir q‖ ^ 2 = 1 := by rw [show ‖edir q‖ = 1 from hq.norm_dir hX htri]; norm_num
    rw [norm_sq_eq] at h1 h2
    have h3 : (inner ℝ (edir p) (edir q) : ℝ) ^ 2 + cross (edir p) (edir q) ^ 2 = 1 := by
      rw [inner_eq]
      unfold cross
      linear_combination (edir q 0 ^ 2 + edir q 1 ^ 2) * h1 + h2
    rw [h] at h3
    nlinarith
  · exact ph_share_on hX htri (ph_cross_aux hX htri hp hq hη hk0 hk1 h hN hi hi' hj hj' hd hdN)

/-- **The local crossing lemma for two directions.** -/
theorem ph_cross {p q : ℝ² × ℝ²} (hp : IsStrip X p) (hq : IsStrip X q) {η : ℝ} (hη : 0 < η)
    (hk : |inner ℝ (edir p) (edir q)| ≤ 1 / 2 - η) {N i j : ℕ} (hN : 1 ≤ N) (hi : 7 * N ≤ i)
    (hi' : i + 7 * N ≤ hopLen X p) (hj : 7 * N ≤ j) (hj' : j + 7 * N ≤ hopLen X q) {d : ℝ} (hd : ‖mids X p i - mids X q j‖ ≤ d)
    (hdN : d ≤ η * N / 40) : ∃ Q, phOn X p Q ∧ phOn X q Q := by
  obtain ⟨k1, k2⟩ := abs_le.1 hk
  rcases le_total 0 (inner ℝ (edir p) (edir q) : ℝ) with h | h
  · exact ph_cross_pos hX htri hp hq hη h k2 hN hi hi' hj hj' hd hdN
  · have e : edir (revDart (hopEnd X q)) = -edir q := by rw [ph_edir_rev, edir_hopEnd]
    have hl := hq.hopLen_rev hX htri
    obtain ⟨Q, h1, h2⟩ := ph_cross_pos hX htri hp hq.rev hη (by rw [e, inner_neg_right]; linarith)
      (by rw [e, inner_neg_right]; linarith) hN hi hi' (j := hopLen X q - j) (by omega) (by rw [hl]; omega) (d := d)
      (by rw [hq.mids_rev hX htri (Nat.sub_le _ _), Nat.sub_sub_self (by omega)]; exact hd) hdN
    exact ⟨Q, h1, phOn_of_rev hX htri hq h2⟩

end

end

end E99Hoop.LargeC
