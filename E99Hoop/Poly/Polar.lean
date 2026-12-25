module

public import E99Hoop.Poly.Round

@[expose] public section

/-!
# The polygon of a bare hoop 5: seen from the centre the sides are evenly spaced (Lean push HPOLY)

`D ≥ 400` the diameter, `R = D / 2`, `RoundAt A o`, `α` the directions of the sides (`IsAngles`). `IsPolar A v α o φ`: `φ : ℤ → ℝ` holds the
polar angles of the corners round `o`, in one increasing sequence with `φ (i + k) = φ i + 2π`, near the outward normals:
`|φ i - (α i - π/2)| ≤ 3.3 / D^(1/4)`, and one side takes the angle `(1/R)(1 ± 9 / √D)`.
* `RoundAt.exists_polar`: there is such a `φ` (**N3**, first part).
* `IsPolar.abs_sum_sub_le`: `n` consecutive sides take the angle `(n/R)(1 ± 9 / √D)`; `IsPolar.le_card`: `k ≥ πD - 9π√D`.
* `IsPolar.count_polar`: a polar interval of length `x ≤ 2π` holds `R x ± 30 √D` corners.
* `IsPolar.count_directions` (**N3**): an interval of length `x ≤ 2π` holds the directions of `R x ± 10 D^(3/4)` sides. The outward normals are the
  directions less `π/2`, so the same holds for them. The sides counted are consecutive: `m, …, n - 1`.
* `card_directions`: `n - m` is the number of these sides on the polygon, counted in `ZMod k`.
`D^(3/4)` is written `D / √√D`.
-/

open scoped EuclideanGeometry
open scoped Classical
open Real Set

namespace E99Hoop

theorem eq_of_e_eq {a b : ℝ} (h : e a = e b) (hab : |a - b| < 2 * π) : a = b := by
  have h1 : Real.cos (a - b) = 1 := by rw [← inner_e_e, h, real_inner_self_eq_norm_sq, norm_e, one_pow]
  have h2 := abs_lt.1 hab
  have := (Real.cos_eq_one_iff_of_lt_of_lt h2.1 h2.2).1 h1
  linarith

theorem cross_e_right (w : ℝ²) (a : ℝ) : cross w (e a) = inner ℝ w (e (a - π / 2)) := by
  rw [inner_eq]
  simp only [cross, e_zero_coord, e_one_coord, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
  ring

/-- The numbers of N2: `3.3 / D^(1/4) ≤ 3/4`. -/
theorem delta_le {D : ℝ} (hD : 400 ≤ D) : 33 / 10 / √√D ≤ 3 / 4 := by
  obtain ⟨h1, -⟩ := sqrt_facts hD
  have h2 : (4.4 : ℝ) ≤ √√D := Real.le_sqrt_of_sq_le (by linarith)
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- The numbers of one side: `s = √D`. -/
theorem step_number {s ρ ρ' p Δ : ℝ} (hs : 20 ≤ s) (h1 : s ^ 2 / 2 - 11 / 10 * s ≤ ρ) (h2 : ρ ≤ s ^ 2 / 2 + 11 / 10 * s)
    (h1' : s ^ 2 / 2 - 11 / 10 * s ≤ ρ') (h2' : ρ' ≤ s ^ 2 / 2 + 11 / 10 * s) (hp1 : s ^ 2 / 2 - 11 / 10 * s ≤ p)
    (hp2 : p ≤ s ^ 2 / 2 + 11 / 10 * s) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 3 / 2) (hp : p = ρ * ρ' * Real.sin Δ) :
    |s ^ 2 / 2 * Δ - 1| ≤ 9 / s := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d4
  have hs0 : 0 < s := by linarith
  have hS0 : 0 < Real.sin Δ := Real.sin_pos_of_pos_of_lt_pi hΔ0 (by linarith)
  have hS1 : Real.sin Δ ≤ Δ := (Real.sin_lt hΔ0).le
  have hS2 := Real.sin_ge_sub_cube hΔ0.le
  have hS3 := Real.mul_le_sin hΔ0.le (by linarith)
  set S := Real.sin Δ
  have hr0 : 0 < s ^ 2 / 2 - 11 / 10 * s := by nlinarith
  have m1 : (s ^ 2 / 2 - 11 / 10 * s) * (s ^ 2 / 2 - 11 / 10 * s) ≤ ρ * ρ' := mul_le_mul h1 h1' hr0.le (hr0.le.trans h1)
  have m2 : ρ * ρ' ≤ (s ^ 2 / 2 + 11 / 10 * s) * (s ^ 2 / 2 + 11 / 10 * s) := mul_le_mul h2 h2' (hr0.le.trans h1') (by positivity)
  have m3 := mul_le_mul_of_nonneg_right m1 hS0.le
  have m4 := mul_le_mul_of_nonneg_right m2 hS0.le
  obtain ⟨T, hT⟩ : ∃ T, T = s ^ 2 / 2 * S := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; positivity
  -- `T (s - 2.2)² ≤ s (s + 2.2)` and `s (s - 2.2) ≤ T (s + 2.2)²`
  have t1 : (s * T) * (s - 11 / 5) ^ 2 ≤ s ^ 2 * (s + 11 / 5) := by
    have e1 : s / 2 * ((s * T) * (s - 11 / 5) ^ 2) = s ^ 2 * ((s ^ 2 / 2 - 11 / 10 * s) * (s ^ 2 / 2 - 11 / 10 * s) * S) := by
      rw [hT]; ring
    have e2 : s / 2 * (s ^ 2 * (s + 11 / 5)) = s ^ 2 * (s ^ 2 / 2 + 11 / 10 * s) := by ring
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < s / 2)
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have t2 : s ^ 2 * (s - 11 / 5) ≤ (s * T) * (s + 11 / 5) ^ 2 := by
    have e1 : s / 2 * ((s * T) * (s + 11 / 5) ^ 2) = s ^ 2 * ((s ^ 2 / 2 + 11 / 10 * s) * (s ^ 2 / 2 + 11 / 10 * s) * S) := by
      rw [hT]; ring
    have e2 : s / 2 * (s ^ 2 * (s - 11 / 5)) = s ^ 2 * (s ^ 2 / 2 - 11 / 10 * s) := by ring
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < s / 2)
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have t3 : s * T ≤ s + 41 / 5 := by
    have e3 : s ^ 2 * (s + 11 / 5) ≤ (s + 41 / 5) * (s - 11 / 5) ^ 2 := by nlinarith
    have e4 : 0 < (s - 11 / 5) ^ 2 := by
      have : 0 < s - 11 / 5 := by linarith
      positivity
    exact le_of_mul_le_mul_right (t1.trans e3) e4
  have t4 : s - 33 / 5 ≤ s * T := by
    have e3 : (s - 33 / 5) * (s + 11 / 5) ^ 2 ≤ s ^ 2 * (s - 11 / 5) := by nlinarith
    exact le_of_mul_le_mul_right (e3.trans t2) (by positivity)
  obtain ⟨U, hU⟩ : ∃ U, U = s ^ 2 / 2 * Δ := ⟨_, rfl⟩
  have hU0 : 0 < U := by rw [hU]; positivity
  have u1 : T ≤ U := by rw [hT, hU]; exact mul_le_mul_of_nonneg_left hS1 (by positivity)
  have hT2 : T ≤ 3 / 2 := by
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.1 hc) hs0
    linarith
  have u2 : U ≤ 8 / 5 * T := by
    have e5 : Δ ≤ 8 / 5 * S := by
      have e6 : 5 / 8 * Δ ≤ 2 / π * Δ := by
        apply mul_le_mul_of_nonneg_right _ hΔ0.le
        rw [le_div_iff₀ Real.pi_pos]
        linarith
      linarith
    rw [hT, hU]
    linarith [mul_le_mul_of_nonneg_left e5 (by positivity : 0 ≤ s ^ 2 / 2)]
  have u3 : U ≤ 12 / 5 := by linarith
  -- the cubic term
  have u4 : U ≤ T + U * Δ ^ 2 / 6 := by
    have e7 := mul_le_mul_of_nonneg_left hS2 (by positivity : 0 ≤ s ^ 2 / 2)
    have e8 : s ^ 2 / 2 * (Δ - Δ ^ 3 / 6) = U - U * Δ ^ 2 / 6 := by rw [hU]; ring
    rw [e8, ← hT] at e7
    linarith
  have u5 : s * Δ ≤ 6 / 25 := by
    have e9 : s * (s * Δ) ≤ 24 / 5 := by
      have : s * (s * Δ) = 2 * U := by rw [hU]; ring
      linarith
    have e10 := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ s * Δ)
    linarith
  have u6 : Δ ≤ 3 / 250 := by linarith [mul_le_mul_of_nonneg_right hs hΔ0.le]
  have u7 : s * (U * Δ ^ 2 / 6) ≤ 4 / 5 := by
    have e11 : s * (U * Δ ^ 2 / 6) = U * ((s * Δ) * Δ) / 6 := by ring
    rw [e11]
    have e12 : (s * Δ) * Δ ≤ 6 / 25 * (3 / 250) := mul_le_mul u5 u6 hΔ0.le (by norm_num)
    have e13 : U * ((s * Δ) * Δ) ≤ 12 / 5 * (6 / 25 * (3 / 250)) := mul_le_mul u3 e12 (by positivity) (by norm_num)
    linarith
  have u8 : s * U ≤ s + 9 := by
    have := mul_le_mul_of_nonneg_left u4 hs0.le
    rw [mul_add] at this
    linarith
  have u9 : s - 9 ≤ s * U := by
    have := mul_le_mul_of_nonneg_left u1 hs0.le
    linarith
  rw [← hU, abs_le]
  constructor
  · have : 0 ≤ (s * U - s + 9) / s := div_nonneg (by linarith) hs0.le
    have e14 : (s * U - s + 9) / s = U - 1 + 9 / s := by field_simp
    linarith
  · have : 0 ≤ (s + 9 - s * U) / s := div_nonneg (by linarith) hs0.le
    have e14 : (s + 9 - s * U) / s = 1 + 9 / s - U := by field_simp
    linarith

/-- The polar angles of the corners round `o`. -/
structure IsPolar (A : Finset ℝ²) {k : ℕ} (v : ZMod k → ℝ²) (α : ℤ → ℝ) (o : ℝ²) (φ : ℤ → ℝ) : Prop where
  polar : ∀ i : ℤ, v (i : ZMod k) - o = ‖v (i : ZMod k) - o‖ • e (φ i)
  near : ∀ i, |φ i - (α i - π / 2)| ≤ 33 / 10 / √√(Metric.diam (A : Set ℝ²))
  near_next : ∀ i, |φ (i + 1) - (α i - π / 2)| ≤ 33 / 10 / √√(Metric.diam (A : Set ℝ²))
  period : ∀ i, φ (i + k) = φ i + 2 * π
  step : ∀ i, |Metric.diam (A : Set ℝ²) / 2 * (φ (i + 1) - φ i) - 1| ≤ 9 / √(Metric.diam (A : Set ℝ²))

variable {A : Finset ℝ²} {k : ℕ} {v : ZMod k → ℝ²} {α φ : ℤ → ℝ} {o : ℝ²}

theorem Hoop.normal_side_int (h : Hoop A k v) (hα : IsAngles k v α) (i : ℤ) {x : ℝ²}
    (hx : x ∈ segment ℝ (v (i : ZMod k)) (v ((i + 1 : ℤ) : ZMod k))) :
    ∀ y ∈ convexHull ℝ (A : Set ℝ²), inner ℝ (y - x) (e (α i - π / 2)) ≤ 0 := by
  have h2 := hα.dir i
  rw [Int.cast_add, Int.cast_one] at hx h2
  have h1 := h.normal_side hx
  rwa [h2, neg_J_e] at h1

/-- **N3**, first part: the polar angles, and the angle of one side. -/
theorem RoundAt.exists_polar (ho : RoundAt A o) (h : Hoop A k v) (hα : IsAngles k v α) (hD : 400 ≤ Metric.diam (A : Set ℝ²)) :
    ∃ φ, IsPolar A v α o φ := by
  obtain ⟨hs1, hs2⟩ := sqrt_facts hD
  have hδ := delta_le hD
  have hpi := Real.pi_gt_three
  have hmem : ∀ i, v i ∈ convexHull ℝ (A : Set ℝ²) := fun i => subset_convexHull ℝ _ (Finset.mem_coe.2 (h.mem i))
  have hlow : ∀ i, Metric.diam (A : Set ℝ²) / 2 - 11 / 10 * √(Metric.diam (A : Set ℝ²)) ≤ ‖v i - o‖ := fun i => by
    rw [← dist_eq_norm]
    exact ho.le_dist_frontier (h.segment_subset_frontier i (left_mem_segment ℝ _ _))
  have hup : ∀ i, ‖v i - o‖ ≤ Metric.diam (A : Set ℝ²) / 2 + 11 / 10 * √(Metric.diam (A : Set ℝ²)) := fun i => by
    rw [← dist_eq_norm]
    exact ho.outer _ (hmem i)
  have hpos : ∀ i, 0 < ‖v i - o‖ := fun i => lt_of_lt_of_le (by nlinarith) (hlow i)
  choose φ hφ1 hφ2 using fun i : ℤ => ho.normal_near hD (hmem (i : ZMod k)) (h.normal_side_int hα i (left_mem_segment ℝ _ _))
  choose ψ hψ1 hψ2 using fun i : ℤ =>
    ho.normal_near hD (hmem ((i + 1 : ℤ) : ZMod k)) (h.normal_side_int hα i (right_mem_segment ℝ _ _))
  have hinj : ∀ (i : ZMod k) (a b : ℝ), v i - o = ‖v i - o‖ • e a → v i - o = ‖v i - o‖ • e b → e a = e b := by
    intro i a b ha hb
    rw [ha] at hb
    rw [← ha] at hb
    exact smul_right_injective _ (hpos i).ne' (ha.symm.trans hb)
  have hψφ : ∀ i, φ (i + 1) = ψ i := by
    intro i
    apply eq_of_e_eq (hinj _ _ _ (hφ2 (i + 1)) (hψ2 i))
    have h1 := abs_le.1 ((hφ1 (i + 1)).trans hδ)
    have h2 := abs_le.1 ((hψ1 i).trans hδ)
    have h3 := hα.lo i
    have h4 := hα.hi i
    rw [abs_lt]
    constructor <;> linarith
  have hnext : ∀ i, |φ (i + 1) - (α i - π / 2)| ≤ 33 / 10 / √√(Metric.diam (A : Set ℝ²)) := fun i => by
    rw [hψφ]
    exact hψ1 i
  refine ⟨φ, hφ2, hφ1, hnext, ?_, ?_⟩
  · intro i
    have h1 := hφ2 (i + k)
    rw [show ((i + k : ℤ) : ZMod k) = (i : ZMod k) by push_cast; simp] at h1
    apply eq_of_e_eq
    · rw [e_add_two_pi]
      exact hinj _ _ _ h1 (hφ2 i)
    · have h2 := abs_le.1 ((hφ1 (i + k)).trans hδ)
      have h3 := abs_le.1 ((hφ1 i).trans hδ)
      rw [hα.period] at h2
      rw [abs_lt]
      constructor <;> linarith
  · intro i
    set D := Metric.diam (A : Set ℝ²)
    have h1 := abs_le.1 ((hφ1 i).trans hδ)
    have h2 := abs_le.1 ((hnext i).trans hδ)
    -- the distance of `o` from the line of the side, in two ways
    obtain ⟨p, hp⟩ : ∃ p, p = inner ℝ (v (i : ZMod k) - o) (e (α i - π / 2)) := ⟨_, rfl⟩
    have hp1 : D / 2 - 11 / 10 * √D ≤ p := by
      rw [hp]
      exact ho.le_inner_normal hD (norm_e _) (h.normal_side_int hα i (left_mem_segment ℝ _ _))
    have hp2 : p ≤ D / 2 + 11 / 10 * √D := by
      have h3 := real_inner_le_norm (v (i : ZMod k) - o) (e (α i - π / 2))
      rw [norm_e, mul_one, ← hp] at h3
      exact h3.trans (hup _)
    have hp3 : p = ‖v (i : ZMod k) - o‖ * ‖v ((i + 1 : ℤ) : ZMod k) - o‖ * Real.sin (φ (i + 1) - φ i) := by
      have h3 : cross (v (i : ZMod k) - o) (v ((i + 1 : ℤ) : ZMod k) - o) = p := by
        rw [show v ((i + 1 : ℤ) : ZMod k) - o = (v ((i + 1 : ℤ) : ZMod k) - v (i : ZMod k)) + (v (i : ZMod k) - o) by abel, hα.dir,
          cross_add_right, cross_self, add_zero, cross_e_right, hp]
      rw [← h3]
      conv_lhs => rw [hφ2 i, hφ2 (i + 1), cross_smul_left, cross_smul_right, cross_e_e]
      ring
    have hp0 : 0 < p := lt_of_lt_of_le (by nlinarith) hp1
    have hΔ0 : 0 < φ (i + 1) - φ i := by
      by_contra hneg
      have h4 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hneg) (by linarith)
      have h5 := mul_nonpos_of_nonneg_of_nonpos (mul_pos (hpos (i : ZMod k)) (hpos ((i + 1 : ℤ) : ZMod k))).le h4
      linarith
    have h6 := hlow (i : ZMod k)
    have h7 := hup (i : ZMod k)
    have h8 := hlow ((i + 1 : ℤ) : ZMod k)
    have h9 := hup ((i + 1 : ℤ) : ZMod k)
    rw [← hs2] at hp1 hp2 h6 h7 h8 h9 ⊢
    simp only [Real.sqrt_sq (by linarith : 0 ≤ √D)] at hp1 hp2 h6 h7 h8 h9 ⊢
    exact step_number hs1 h6 h7 h8 h9 hp1 hp2 hΔ0 (by linarith) hp3

/- ### Sequences that gain `2π` in `k` steps -/

section Shift

variable {f : ℤ → ℝ}

theorem shift_int (hp : ∀ i, f (i + k) = f i + 2 * π) (i q : ℤ) : f (i + k * q) = f i + 2 * π * q := by
  induction q using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show i + (k : ℤ) * (n + 1) = i + k * n + k by ring, hp, ih]
    push_cast
    ring
  | pred n ih =>
    have h1 := hp (i + k * (-n - 1))
    rw [show i + (k : ℤ) * (-n - 1) + k = i + k * -n by ring, ih] at h1
    push_cast at h1 ⊢
    linarith

/-- The first place where `f` reaches `a`. -/
theorem exists_first (hf : StrictMono f) (hp : ∀ i, f (i + k) = f i + 2 * π) (a : ℝ) : ∃ m, f (m - 1) < a ∧ a ≤ f m := by
  have hpi : 0 < 2 * π := by positivity
  obtain ⟨q, hq⟩ := exists_int_gt ((a - f 0) / (2 * π))
  obtain ⟨q', hq'⟩ := exists_int_lt ((a - f 0) / (2 * π))
  rw [div_lt_iff₀ hpi] at hq
  rw [lt_div_iff₀ hpi] at hq'
  obtain ⟨m, hm1, hm2⟩ := Int.exists_least_of_bdd (P := fun m => a ≤ f m)
    ⟨0 + k * q', fun z hz => by
      by_contra hlt
      have h1 := hf (not_le.1 hlt)
      rw [shift_int hp] at h1
      linarith⟩
    ⟨0 + k * q, by rw [shift_int hp]; linarith⟩
  refine ⟨m, ?_, hm1⟩
  by_contra hge
  have := hm2 (m - 1) (not_lt.1 hge)
  omega

/-- The places where `f` is in `[a, b)` are consecutive. -/
theorem exists_run (hf : StrictMono f) (hp : ∀ i, f (i + k) = f i + 2 * π) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ a + 2 * π) :
    ∃ m n : ℤ, m ≤ n ∧ n ≤ m + k ∧ (∀ i, (a ≤ f i ∧ f i < b) ↔ (m ≤ i ∧ i < n)) ∧
      f (m - 1) < a ∧ a ≤ f m ∧ f (n - 1) < b ∧ b ≤ f n := by
  obtain ⟨m, hm1, hm2⟩ := exists_first hf hp a
  obtain ⟨n, hn1, hn2⟩ := exists_first hf hp b
  refine ⟨m, n, ?_, ?_, ?_, hm1, hm2, hn1, hn2⟩
  · have := hf.lt_iff_lt.1 (hm1.trans_le (hab.trans hn2))
    omega
  · have h1 : f (n - 1) < f (m + k) := by
      rw [hp]
      linarith
    have := hf.lt_iff_lt.1 h1
    omega
  · intro i
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := hf.lt_iff_lt.1 (hm1.trans_le h1)
      have h4 := hf.lt_iff_lt.1 (h2.trans_le hn2)
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨hm2.trans (hf.monotone h1), (hf.monotone (by omega : i ≤ n - 1)).trans_lt hn1⟩

end Shift

namespace IsPolar

theorem strictMono (hφ : IsPolar A v α o φ) (hD : 400 ≤ Metric.diam (A : Set ℝ²)) : StrictMono φ := by
  obtain ⟨hs1, -⟩ := sqrt_facts hD
  refine strictMono_int_of_lt_succ fun i => ?_
  have h1 := (abs_le.1 (hφ.step i)).1
  have h2 : 9 / √(Metric.diam (A : Set ℝ²)) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have h3 : 0 < Metric.diam (A : Set ℝ²) / 2 * (φ (i + 1) - φ i) := by linarith
  have := pos_of_mul_pos_right h3 (by linarith)
  linarith

/-- `n` consecutive sides, seen from `o`. -/
theorem abs_sum_sub_le (hφ : IsPolar A v α o φ) (i : ℤ) (n : ℕ) :
    |Metric.diam (A : Set ℝ²) / 2 * (φ (i + n) - φ i) - n| ≤ n * (9 / √(Metric.diam (A : Set ℝ²))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := hφ.step (i + n)
    rw [show (i + (n + 1 : ℕ) : ℤ) = i + n + 1 by push_cast; ring]
    rw [abs_le] at *
    push_cast
    constructor <;> linarith

theorem abs_sum_sub_le' (hφ : IsPolar A v α o φ) {i j : ℤ} (hij : i ≤ j) :
    |Metric.diam (A : Set ℝ²) / 2 * (φ j - φ i) - ((j : ℝ) - i)| ≤ ((j : ℝ) - i) * (9 / √(Metric.diam (A : Set ℝ²))) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = i + n := ⟨(j - i).toNat, by omega⟩
  have h1 := hφ.abs_sum_sub_le i n
  push_cast
  rwa [add_sub_cancel_left]

/-- The number of sides from below; `Hoop.card_le_pi_mul_diam` has `k ≤ πD`. -/
theorem le_card (hφ : IsPolar A v α o φ) (h : Hoop A k v) (hD : 400 ≤ Metric.diam (A : Set ℝ²)) :
    π * Metric.diam (A : Set ℝ²) - 9 * π * √(Metric.diam (A : Set ℝ²)) ≤ k := by
  obtain ⟨hs1, hs2⟩ := sqrt_facts hD
  have h1 := (abs_le.1 (hφ.abs_sum_sub_le 0 k)).2
  have h2 := h.card_le_pi_mul_diam
  rw [hφ.period, add_sub_cancel_left] at h1
  have hs0 : 0 < √(Metric.diam (A : Set ℝ²)) := by linarith
  have h3 : (k : ℝ) * (9 / √(Metric.diam (A : Set ℝ²))) ≤ 9 * π * √(Metric.diam (A : Set ℝ²)) := by
    rw [← mul_div_assoc, div_le_iff₀ hs0]
    have : 9 * π * √(Metric.diam (A : Set ℝ²)) * √(Metric.diam (A : Set ℝ²)) = 9 * (π * Metric.diam (A : Set ℝ²)) := by
      rw [mul_assoc, ← sq, hs2]
      ring
    linarith
  linarith

/-- The error term of a run of at most `k + 1` sides. -/
theorem err_le (h : Hoop A k v) (hD : 400 ≤ Metric.diam (A : Set ℝ²)) {x : ℝ} (hx : x ≤ k + 1) :
    x * (9 / √(Metric.diam (A : Set ℝ²))) ≤ 28.3 * √(Metric.diam (A : Set ℝ²)) + 1 / 2 := by
  obtain ⟨hs1, hs2⟩ := sqrt_facts hD
  have h2 := h.card_le_pi_mul_diam
  have hpi := Real.pi_lt_d4
  set s := √(Metric.diam (A : Set ℝ²))
  have hs0 : 0 < s := by linarith
  rw [← hs2] at h2
  rw [← mul_div_assoc, div_le_iff₀ hs0]
  nlinarith

/-- **N3**, polar form: the corners seen from `o` in a polar interval `[a, b)`. -/
theorem count_polar (hφ : IsPolar A v α o φ) (h : Hoop A k v) (hD : 400 ≤ Metric.diam (A : Set ℝ²)) {a b : ℝ} (hab : a ≤ b)
    (hb : b ≤ a + 2 * π) : ∃ m n : ℤ, m ≤ n ∧ n ≤ m + k ∧ (∀ i, (a ≤ φ i ∧ φ i < b) ↔ (m ≤ i ∧ i < n)) ∧
      |((n : ℝ) - m) - Metric.diam (A : Set ℝ²) / 2 * (b - a)| ≤ 30 * √(Metric.diam (A : Set ℝ²)) := by
  obtain ⟨hs1, hs2⟩ := sqrt_facts hD
  obtain ⟨m, n, h1, h2, h3, h4, h5, h6, h7⟩ := exists_run (hφ.strictMono hD) hφ.period hab hb
  refine ⟨m, n, h1, h2, h3, ?_⟩
  have h2' : (n : ℝ) ≤ m + k := by exact_mod_cast h2
  have hR : 0 ≤ Metric.diam (A : Set ℝ²) / 2 := by linarith
  have low := (abs_le.1 (hφ.abs_sum_sub_le' (by omega : m - 1 ≤ n))).2
  have low2 := err_le h hD (x := (n : ℝ) - ((m - 1 : ℤ) : ℝ)) (by push_cast; linarith)
  have low3 := mul_le_mul_of_nonneg_left (by linarith : b - a ≤ φ n - φ (m - 1)) hR
  push_cast at low low2
  rw [abs_le]
  refine ⟨by linarith, ?_⟩
  rcases h1.eq_or_lt with rfl | hlt
  · have := mul_nonneg hR (sub_nonneg.2 hab)
    linarith
  · have up := (abs_le.1 (hφ.abs_sum_sub_le' (by omega : m ≤ n - 1))).1
    have up2 := err_le h hD (x := ((n - 1 : ℤ) : ℝ) - m) (by push_cast; linarith)
    have up3 := mul_le_mul_of_nonneg_left (by linarith : φ (n - 1) - φ m ≤ b - a) hR
    push_cast at up up2
    linarith

/-- **N3.** The sides with directions in `[a, b)` are consecutive, and there are `R (b - a) ± 10 D^(3/4)` of them. -/
theorem count_directions (hφ : IsPolar A v α o φ) (h : Hoop A k v) (hα : IsAngles k v α) (hD : 400 ≤ Metric.diam (A : Set ℝ²)) {a b : ℝ}
    (hab : a ≤ b) (hb : b ≤ a + 2 * π) : ∃ m n : ℤ, m ≤ n ∧ n ≤ m + k ∧ (∀ i, (a ≤ α i ∧ α i < b) ↔ (m ≤ i ∧ i < n)) ∧
      |((n : ℝ) - m) - Metric.diam (A : Set ℝ²) / 2 * (b - a)| ≤
        10 * (Metric.diam (A : Set ℝ²) / √√(Metric.diam (A : Set ℝ²))) := by
  obtain ⟨hs1, hs2⟩ := sqrt_facts hD
  obtain ⟨m, n, h1, h2, h3, h4, h5, h6, h7⟩ := exists_run hα.strictMono hα.period hab hb
  refine ⟨m, n, h1, h2, h3, ?_⟩
  have h2' : (n : ℝ) ≤ m + k := by exact_mod_cast h2
  have near := fun i => abs_le.1 (hφ.near i)
  have low := (abs_le.1 (hφ.abs_sum_sub_le' (by omega : m - 1 ≤ n))).2
  have low2 := err_le h hD (x := (n : ℝ) - ((m - 1 : ℤ) : ℝ)) (by push_cast; linarith)
  -- the numbers, in `t = D^(1/4)`
  set D := Metric.diam (A : Set ℝ²)
  have hR : 0 ≤ D / 2 := by linarith
  have ht : (4.47 : ℝ) ≤ √√D := Real.le_sqrt_of_sq_le (by linarith)
  have ht2 : √√D ^ 2 = √D := Real.sq_sqrt (by linarith)
  set t := √√D
  have ht0 : 0 < t := by linarith
  have hDt : D / t = t ^ 3 := by
    rw [div_eq_iff ht0.ne', ← hs2, ← ht2]
    ring
  have hδ : D / 2 * (2 * (33 / 10 / t)) = 33 / 10 * t ^ 3 := by
    rw [← hDt]
    ring
  have hnum : 28.3 * √D + 2 ≤ 67 / 10 * t ^ 3 := by
    rw [← ht2]
    nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg t)]
  rw [hDt]
  have low3 := mul_le_mul_of_nonneg_left
    (by linarith [(near n).1, (near (m - 1)).2] : b - a - 2 * (33 / 10 / t) ≤ φ n - φ (m - 1)) hR
  rw [mul_sub, hδ] at low3
  push_cast at low low2
  have ht3 : 0 < t ^ 3 := by positivity
  rw [abs_le]
  refine ⟨by linarith, ?_⟩
  rcases h1.eq_or_lt with rfl | hlt
  · have := mul_nonneg hR (sub_nonneg.2 hab)
    linarith
  · have up := (abs_le.1 (hφ.abs_sum_sub_le' (by omega : m ≤ n - 1))).1
    have up2 := err_le h hD (x := ((n - 1 : ℤ) : ℝ) - m) (by push_cast; linarith)
    have up3 := mul_le_mul_of_nonneg_left
      (by linarith [(near (n - 1)).2, (near m).1] : φ (n - 1) - φ m ≤ b - a + 2 * (33 / 10 / t)) hR
    rw [mul_add, hδ] at up3
    push_cast at up up2
    linarith

end IsPolar

/-- The sides of a run `m, …, n - 1` with `n ≤ m + k`, counted on the polygon itself. -/
theorem card_directions [NeZero k] (hα : IsAngles k v α) {a b : ℝ} {m n : ℤ} (hn : n ≤ m + k)
    (hmn : ∀ i, (a ≤ α i ∧ α i < b) ↔ (m ≤ i ∧ i < n)) :
    (Finset.univ.filter fun i : ZMod k => ∃ β, a ≤ β ∧ β < b ∧ v (i + 1) - v i = e β).card = (n - m).toNat := by
  rw [← Int.card_Ico, ← Finset.card_image_of_injOn (s := Finset.Ico m n) (f := fun i : ℤ => (i : ZMod k))]
  · congr 1
    ext i
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨-, β, h1, h2, h3⟩
      obtain ⟨j, rfl⟩ := ZMod.intCast_surjective i
      have h4 := hα.dir j
      rw [Int.cast_add, Int.cast_one, h3] at h4
      have h5 : Real.cos (α j - β) = 1 := by rw [← inner_e_e, h4, real_inner_self_eq_norm_sq, norm_e, one_pow]
      obtain ⟨q, hq⟩ := (Real.cos_eq_one_iff _).1 h5
      have h6 := shift_int hα.period j (-q)
      have h7 : α (j + k * -q) = β := by
        rw [h6]
        push_cast
        linarith
      refine ⟨j + k * -q, Finset.mem_Ico.2 ((hmn _).1 (by rw [h7]; exact ⟨h1, h2⟩)), ?_⟩
      push_cast
      simp
    · rintro ⟨j, hj, rfl⟩
      have h1 := (hmn j).2 (Finset.mem_Ico.1 hj)
      refine ⟨Finset.mem_univ _, α j, h1.1, h1.2, ?_⟩
      rw [← hα.dir, Int.cast_add, Int.cast_one]
  · intro i hi j hj hij
    have h1 := Finset.mem_Ico.1 (Finset.mem_coe.1 hi)
    have h2 := Finset.mem_Ico.1 (Finset.mem_coe.1 hj)
    have h3 := (ZMod.intCast_eq_intCast_iff_dvd_sub i j k).1 hij
    have h4 := Int.eq_zero_of_abs_lt_dvd h3 (by rw [abs_lt]; constructor <;> omega)
    omega

end E99Hoop
