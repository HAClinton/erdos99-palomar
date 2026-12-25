module

public import E99Hoop.Exchange.Setup
public import E99Hoop.Delaunay.Adm

@[expose] public section

/-!
# The blocks of the rim: half planes and cover (Lean push HEXCH, helper D)

Two of the four parts of `BlockGeometry`, each for every small `β`:
* `block_below`: the hull lies below the line `y = η` in the frame of every block (true for every `N`, `η`, `β`: `cov_below`);
* `block_cover`: a point `z` of the hull at distance `≤ 1` from a point that is not inside lies over a flat block, near its first side or under it, or
  within `N + 2` of the first corner of a block that is not flat or of the rest. It holds for `β ≤ 1 / N` and every diameter (`cov_cover`).

In the frame of the block `j`, with `γ = bd α N j`: `bf z = (N - ⟨z - v, e γ⟩, η - ⟨z - v, e (γ + π/2)⟩)` (`cov_bf_zero`, `cov_bf_one`).

Credit: `Hoop.left_nonneg`, `Hoop.hull_left`, `Hoop.frontier_hull` (`Poly/Hoop.lean`), `IsAngles.le_inner_chord` (`Poly/Angles.lean`), push HPOLY;
`exists_frontier` (`Delaunay/Adm.lean`), push HDEL.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Exchange

noncomputable section

variable {A : Finset ℝ²} {k : ℕ} {v : ZMod k → ℝ²} {α : ℤ → ℝ}

/- ### Coordinates in the frame of a block -/

theorem cov_bf_zero (v : ZMod k → ℝ²) (α : ℤ → ℝ) (N : ℕ) (η : ℝ) (j : ℕ) (z : ℝ²) :
    bf v α N η j z 0 = N - inner ℝ (z - bv v N j) (e (bd α N j)) := by
  have h := Real.sin_sq_add_cos_sq (bd α N j)
  rw [inner_eq]
  simp only [bf, fr, rot, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, e_zero_coord, e_one_coord, Real.cos_neg,
    Real.sin_neg, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  linear_combination (N : ℝ) * h

theorem cov_bf_one (v : ZMod k → ℝ²) (α : ℤ → ℝ) (N : ℕ) (η : ℝ) (j : ℕ) (z : ℝ²) :
    bf v α N η j z 1 = η - inner ℝ (z - bv v N j) (e (bd α N j + π / 2)) := by
  have h := Real.sin_sq_add_cos_sq (bd α N j)
  rw [inner_eq]
  simp only [bf, fr, rot, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, J_one_coord, e_zero_coord, e_one_coord, Real.cos_neg,
    Real.sin_neg, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  linear_combination η * h

/- ### The half plane of a block -/

/-- The hull lies below the line `y = η` of every block. -/
theorem cov_below (h : Hoop A k v) (hα : IsAngles k v α) (N : ℕ) (η : ℝ) (j : ℕ) {z : ℝ²} (hz : z ∈ convexHull ℝ (A : Set ℝ²)) :
    bf v α N η j z 1 ≤ η := by
  have h1 := h.hull_left (((j * N : ℕ) : ℤ) : ZMod k) hz
  have h2 := hα.dir ((j * N : ℕ) : ℤ)
  rw [Int.cast_add, Int.cast_one] at h2
  rw [h2, ← inner_J_left, J_e, real_inner_comm] at h1
  rw [cov_bf_one]
  have h3 : 0 ≤ inner ℝ (z - bv v N j) (e (bd α N j + π / 2)) := h1
  linarith

/- ### Runs of sides -/

theorem cov_norm_chord (hα : IsAngles k v α) (c : ℤ) (n : ℕ) : ‖v ((c + n : ℤ) : ZMod k) - v (c : ZMod k)‖ ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := hα.dir (c + n)
    have h2 : v ((c + (n + 1 : ℕ) : ℤ) : ZMod k) - v (c : ZMod k) = e (α (c + n)) + (v ((c + n : ℤ) : ZMod k) - v (c : ZMod k)) := by
      rw [← h1, show (c + (n + 1 : ℕ) : ℤ) = c + n + 1 by push_cast; ring]
      abel
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    have h3 : ((n + 1 : ℕ) : ℝ) = n + 1 := Nat.cast_succ n
    rw [norm_e, h3]
    linarith

/-- A point of the side `c + r`, seen from the corner `c`. -/
theorem cov_point (hα : IsAngles k v α) (c : ℤ) (r : ℕ) (t : ℝ) {q : ℝ²}
    (hq : q = v ((c + r : ℤ) : ZMod k) + t • (v ((c + r + 1 : ℤ) : ZMod k) - v ((c + r : ℤ) : ZMod k))) :
    q - v (c : ZMod k) = (v ((c + r : ℤ) : ZMod k) - v (c : ZMod k)) + t • e (α (c + r)) := by
  rw [hq, hα.dir]
  abel

theorem cov_norm (hα : IsAngles k v α) (c : ℤ) (r : ℕ) {t : ℝ} (ht0 : 0 ≤ t) {q : ℝ²}
    (hq : q = v ((c + r : ℤ) : ZMod k) + t • (v ((c + r + 1 : ℤ) : ZMod k) - v ((c + r : ℤ) : ZMod k))) :
    ‖q - v (c : ZMod k)‖ ≤ r + t := by
  rw [cov_point hα c r t hq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_of_nonneg ht0]
  linarith [cov_norm_chord hα c r]

theorem cov_inner (hα : IsAngles k v α) (u : ℝ²) (m : ℝ) (c : ℤ) (r : ℕ) {t : ℝ} (ht0 : 0 ≤ t)
    (h : ∀ i, c ≤ i → i ≤ c + r → m ≤ inner ℝ (e (α i)) u) {q : ℝ²}
    (hq : q = v ((c + r : ℤ) : ZMod k) + t • (v ((c + r + 1 : ℤ) : ZMod k) - v ((c + r : ℤ) : ZMod k))) :
    (r + t) * m ≤ inner ℝ (q - v (c : ZMod k)) u := by
  have h1 := hα.le_inner_chord u m c r fun i h2 h3 => h i h2 h3.le
  have h2 := mul_le_mul_of_nonneg_left (h (c + r) (by omega) le_rfl) ht0
  rw [cov_point hα c r t hq, inner_add_left, real_inner_smul_left]
  linarith

/- ### The way out of the hull -/

/-- On the way from a point of a closed set to a point not inside there is a boundary point. -/
theorem cov_frontier {K : Set ℝ²} (hK : IsClosed K) {z x : ℝ²} (hz : z ∈ K) (hx : x ∉ interior K) :
    ∃ q ∈ frontier K, dist z q ≤ dist z x := by
  by_cases hzi : z ∈ interior K
  · by_cases hxK : x ∈ K
    · exact ⟨x, ⟨subset_closure hxK, hx⟩, le_rfl⟩
    · obtain ⟨y, hy, hyF⟩ := exists_frontier hzi (o := x) (by rwa [hK.closure_eq])
      refine ⟨y, hyF, ?_⟩
      rw [segment_eq_image'] at hy
      obtain ⟨t, ht, rfl⟩ := hy
      rw [dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, dist_comm z x, dist_eq_norm]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  · exact ⟨z, ⟨subset_closure hz, hzi⟩, by rw [dist_self]; exact dist_nonneg⟩

/-- **The blocks cover the rim**, for `N β ≤ 1`. -/
theorem cov_cover (h : Hoop A k v) (hα : IsAngles k v α) {N : ℕ} (hN : 0 < N) {η β : ℝ} (hη : 0 < η) (hβ0 : 0 ≤ β) (hβ : N * β ≤ 1)
    {z x : ℝ²} (hz : z ∈ convexHull ℝ (A : Set ℝ²)) (hx : x ∉ interior (convexHull ℝ (A : Set ℝ²))) (hzx : dist z x ≤ 1) :
    ∃ j ≤ k / N, (j < k / N ∧ Flat α N β j ∧ -3 ≤ bf v α N η j z 0 ∧ bf v α N η j z 0 ≤ N + 3 ∧ -3 ≤ bf v α N η j z 1) ∨
      ((j = k / N ∨ ¬ Flat α N β j) ∧ dist z (bv v N j) ≤ N + 2) := by
  have := h.neZero
  obtain ⟨q, hqF, hzq⟩ := cov_frontier (A.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed hz hx
  replace hzq := hzq.trans hzx
  obtain ⟨i, hi⟩ := h.frontier_hull hqF
  have hik : i.val < k := ZMod.val_lt i
  -- the side `i` is the side `r` of the block `j`
  obtain ⟨j, hj⟩ : ∃ j, j = i.val / N := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = i.val % N := ⟨_, rfl⟩
  have hrN : r < N := hr ▸ Nat.mod_lt _ hN
  have hijr : i.val = j * N + r := by
    rw [hj, hr, mul_comm]
    exact (Nat.div_add_mod _ _).symm
  have hjk : j ≤ k / N := hj ▸ Nat.div_le_div_right hik.le
  have hcast : ((((j * N : ℕ) : ℤ) + r : ℤ) : ZMod k) = i := by
    rw [show (((j * N : ℕ) : ℤ) + r : ℤ) = ((i.val : ℕ) : ℤ) by rw [hijr]; push_cast; ring, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [segment_eq_image'] at hi
  obtain ⟨t, ⟨ht0, ht1⟩, hqt⟩ := hi
  have hq : q = v ((((j * N : ℕ) : ℤ) + r : ℤ) : ZMod k) +
      t • (v ((((j * N : ℕ) : ℤ) + r + 1 : ℤ) : ZMod k) - v ((((j * N : ℕ) : ℤ) + r : ℤ) : ZMod k)) := by
    rw [Int.cast_add (((j * N : ℕ) : ℤ) + r : ℤ) 1, Int.cast_one, hcast]
    exact hqt.symm
  have hrt : (r : ℝ) + t ≤ N := by
    have : (r : ℝ) + 1 ≤ N := by exact_mod_cast hrN
    linarith
  have hrt0 : 0 ≤ (r : ℝ) + t := by positivity
  have hnorm : ‖q - bv v N j‖ ≤ N := (cov_norm hα _ r ht0 hq).trans hrt
  refine ⟨j, hjk, ?_⟩
  by_cases hcase : j < k / N ∧ Flat α N β j
  · left
    obtain ⟨hjlt, hflat⟩ := hcase
    refine ⟨hjlt, hflat, ?_⟩
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hβ1 : β ≤ 1 := by nlinarith
    have hpi := Real.pi_gt_three
    -- the directions of the sides of the block
    have hdir : ∀ s : ℤ, ((j * N : ℕ) : ℤ) ≤ s → s ≤ ((j * N : ℕ) : ℤ) + r → 0 ≤ α s - bd α N j ∧ α s - bd α N j ≤ β := by
      intro s h1 h2
      have h3 : bd α N j ≤ α s := hα.strictMono.monotone h1
      have h4 : α s ≤ bd α N (j + 1) := hα.strictMono.monotone (by push_cast at h2 ⊢; linarith [(by exact_mod_cast hrN : (r : ℤ) < N)])
      have h5 : bd α N (j + 1) - bd α N j ≤ β := hflat
      constructor <;> linarith
    have hsin : ∀ s : ℤ, inner ℝ (e (α s)) (e (bd α N j + π / 2)) = Real.sin (α s - bd α N j) := by
      intro s
      rw [inner_e_e, show α s - (bd α N j + π / 2) = (α s - bd α N j) - π / 2 by ring, Real.cos_sub_pi_div_two]
    have X0 : 0 ≤ inner ℝ (q - bv v N j) (e (bd α N j)) := by
      have := cov_inner hα (e (bd α N j)) 0 _ r ht0 (fun s h1 h2 => by
        obtain ⟨h3, h4⟩ := hdir s h1 h2
        rw [inner_e_e]
        exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)) hq
      rw [mul_zero] at this
      exact this
    have X1 : inner ℝ (q - bv v N j) (e (bd α N j)) ≤ N := by
      have := real_inner_le_norm (q - bv v N j) (e (bd α N j))
      rw [norm_e, mul_one] at this
      exact this.trans hnorm
    have Y1 : inner ℝ (q - bv v N j) (e (bd α N j + π / 2)) ≤ 1 := by
      have h0 := cov_inner hα (-e (bd α N j + π / 2)) (-β) _ r ht0 (fun s h1 h2 => by
        obtain ⟨h3, h4⟩ := hdir s h1 h2
        rw [inner_neg_right, hsin]
        linarith [Real.sin_le h3]) hq
      rw [inner_neg_right] at h0
      have h1 : inner ℝ (q - bv v N j) (e (bd α N j + π / 2)) ≤ (r + t) * β := by
        have h2 : (r + t) * -β ≤ -inner ℝ (q - bv v N j) (e (bd α N j + π / 2)) := h0
        linarith
      exact h1.trans ((mul_le_mul_of_nonneg_right hrt hβ0).trans hβ)
    -- from `q` to `z`
    have hstep : ∀ a : ℝ, |inner ℝ (z - bv v N j) (e a) - inner ℝ (q - bv v N j) (e a)| ≤ 1 := by
      intro a
      rw [← inner_sub_left, sub_sub_sub_cancel_right]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_e, mul_one, ← dist_eq_norm]
      exact hzq
    have s0 := abs_le.1 (hstep (bd α N j))
    have s1 := abs_le.1 (hstep (bd α N j + π / 2))
    rw [cov_bf_zero, cov_bf_one]
    refine ⟨?_, ?_, ?_⟩ <;> linarith [s0.1, s0.2, s1.2]
  · right
    constructor
    · by_cases h1 : j < k / N
      · exact Or.inr fun h2 => hcase ⟨h1, h2⟩
      · exact Or.inl (le_antisymm hjk (not_lt.1 h1))
    · have h1 := dist_triangle z q (bv v N j)
      rw [dist_eq_norm q] at h1
      linarith

/- ### The two parts of `BlockGeometry` -/

/-- **The first part of `BlockGeometry`**: the hull is below the line `y = η` of every block. -/
theorem block_below : ∀ (N : ℕ) (B η : ℝ), 4 ≤ N → 0 ≤ B → 0 < η → η ≤ 1 / 8 → ∃ β₁ > (0 : ℝ), ∃ D₀ : ℝ, 400 ≤ D₀ ∧ ∀ β : ℝ, 0 < β → β ≤ β₁ →
    ∀ (A : Finset ℝ²) (k : ℕ) (v : ZMod k → ℝ²) (α : ℤ → ℝ) (o : ℝ²) (φ : ℤ → ℝ), Hoop A k v → IsAngles k v α → RoundAt A o → IsPolar A v α o φ →
      D₀ ≤ Metric.diam (A : Set ℝ²) → ∀ j, ∀ z ∈ convexHull ℝ (A : Set ℝ²), bf v α N η j z 1 ≤ η :=
  fun N _ η _ _ _ _ => ⟨1, one_pos, 400, le_rfl, fun _ _ _ _ _ _ _ _ _ h hα _ _ _ j _ hz => cov_below h hα N η j hz⟩

/-- **The fourth part of `BlockGeometry`**: the blocks cover the rim. -/
theorem block_cover : ∀ (N : ℕ) (B η : ℝ), 4 ≤ N → 0 ≤ B → 0 < η → η ≤ 1 / 8 → ∃ β₁ > (0 : ℝ), ∃ D₀ : ℝ, 400 ≤ D₀ ∧ ∀ β : ℝ, 0 < β → β ≤ β₁ →
    ∀ (A : Finset ℝ²) (k : ℕ) (v : ZMod k → ℝ²) (α : ℤ → ℝ) (o : ℝ²) (φ : ℤ → ℝ), Hoop A k v → IsAngles k v α → RoundAt A o → IsPolar A v α o φ →
      D₀ ≤ Metric.diam (A : Set ℝ²) →
      ∀ z ∈ convexHull ℝ (A : Set ℝ²), ∀ x ∉ interior (convexHull ℝ (A : Set ℝ²)), dist z x ≤ 1 →
        ∃ j ≤ k / N, (j < k / N ∧ Flat α N β j ∧ -3 ≤ bf v α N η j z 0 ∧ bf v α N η j z 0 ≤ N + 3 ∧ -3 ≤ bf v α N η j z 1) ∨
          ((j = k / N ∨ ¬ Flat α N β j) ∧ dist z (bv v N j) ≤ N + 2) := by
  intro N B η hN _ hη _
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine ⟨1 / N, by positivity, 400, le_rfl, ?_⟩
  intro β hβ0 hβ A k v α o φ h hα _ _ _ z hz x hx hzx
  refine cov_cover h hα (by omega) hη hβ0.le ?_ hz hx hzx
  rw [le_div_iff₀ hN0] at hβ
  linarith

end

end Exchange

end E99Hoop
