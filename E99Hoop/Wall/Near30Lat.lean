module

public import E99Hoop.Wall.Near30Ramp

@[expose] public section

/-!
# Walls near 30°, part 2: the lattice at tilt `30° + x`, line by line

The lines of the lattice at the small angle `x` to the wall are counted by `cross (e x) (p - q)`, which takes the values `k/2`, `k ∈ ℤ` (`cross_lat`); the sites on
one line are `√3` apart. `pt x q (i, b)` is the `b`-th site on the `i`-th line below the site `q`; `col x q c W i` lists the `b` whose site has abscissa in `[c, c + W)`.
There are `W/√3` of them, up to 1. `low_sum_ge`, `low_sum_le`: the ramp sums over the lines at and below `q`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Near30

noncomputable section

theorem dir_two (x : ℝ) : e (π / 6 + x + π / 3) = (2 : ℝ) • e (π / 6 + x) - √3 • e x := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply ext2
  · simp only [e_zero_coord, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show π / 6 + x + π / 3 = x + π / 2 by ring, Real.cos_add_pi_div_two, Real.cos_add, Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring
  · simp only [e_one_coord, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show π / 6 + x + π / 3 = x + π / 2 by ring, Real.sin_add_pi_div_two, Real.sin_add, Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring

theorem cross_dir (x : ℝ) : cross (e x) (e (π / 6 + x)) = 1 / 2 := by
  rw [cross_e_e, add_sub_cancel_right, Real.sin_pi_div_six]

theorem inner_dir (x : ℝ) : inner ℝ (e x) (e (π / 6 + x)) = √3 / 2 := by
  rw [inner_e_e, show x - (π / 6 + x) = -(π / 6) by ring, Real.cos_neg, Real.cos_pi_div_six]

theorem cross_lat (x a b : ℝ) : cross (e x) (a • e (π / 6 + x) + b • e (π / 6 + x + π / 3)) = (a + 2 * b) / 2 := by
  rw [dir_two, cross_add_right, cross_smul_right, cross_smul_right, sub_eq_add_neg, cross_add_right, ← neg_smul, cross_smul_right, cross_smul_right, cross_dir,
    cross_self]
  ring

/-- The `b`-th site on the `i`-th line below `q`. -/
def pt (x : ℝ) (q : ℝ²) (c : ℕ × ℤ) : ℝ² := q + ((-(c.1 : ℝ)) • e (π / 6 + x) + (-(c.2 : ℝ) * √3) • e x)

theorem pt_mem (x : ℝ) (q : ℝ²) (c : ℕ × ℤ) : pt x q c ∈ unitLattice (π / 6 + x) q := by
  refine ⟨-(c.1 : ℤ) - 2 * c.2, c.2, ?_⟩
  rw [pt, dir_two]
  push_cast
  module

theorem cross_pt (x : ℝ) (q : ℝ²) (c : ℕ × ℤ) : cross (e x) (pt x q c - q) = -(c.1 : ℝ) / 2 := by
  rw [pt, add_sub_cancel_left, cross_add_right, cross_smul_right, cross_smul_right, cross_dir, cross_self]
  ring

theorem inner_pt (x : ℝ) (q : ℝ²) (c : ℕ × ℤ) : inner ℝ (e x) (pt x q c - q) = -(c.1 : ℝ) * (√3 / 2) - c.2 * √3 := by
  rw [pt, add_sub_cancel_left, inner_add_right, inner_smul_right, inner_smul_right, inner_dir, real_inner_self_eq_norm_sq, norm_e]
  ring

theorem pt_injective (x : ℝ) (q : ℝ²) : Function.Injective (pt x q) := by
  intro c c' h
  have h1 := cross_pt x q c
  have h2 := inner_pt x q c
  rw [h, cross_pt] at h1
  rw [h, inner_pt] at h2
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have h4 : (c.1 : ℝ) = c'.1 := by linarith
  have h5 : (c.2 : ℝ) = c'.2 := by
    rw [h4] at h2
    have : ((c.2 : ℝ) - c'.2) * √3 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith
  exact Prod.ext (by exact_mod_cast h4) (by exact_mod_cast h5)

theorem exists_pt {x : ℝ} {q p : ℝ²} (hp : p ∈ unitLattice (π / 6 + x) q) (h : cross (e x) (p - q) ≤ 0) : ∃ c, p = pt x q c := by
  obtain ⟨a, b, rfl⟩ := hp
  rw [add_sub_cancel_left, cross_lat] at h
  have h1 : a + 2 * b ≤ 0 := by
    have : (a : ℝ) + 2 * b ≤ 0 := by linarith
    exact_mod_cast this
  refine ⟨((-(a + 2 * b)).toNat, b), ?_⟩
  have h2 : (((-(a + 2 * b)).toNat : ℕ) : ℝ) = -((a : ℝ) + 2 * b) := by
    have : (((-(a + 2 * b)).toNat : ℕ) : ℤ) = -(a + 2 * b) := Int.toNat_of_nonneg (by linarith)
    exact_mod_cast this
  rw [pt, dir_two]
  simp only [h2]
  module

/-- The numbers `b` with `pt x q (i, b)` over the stretch `[c, c + W)`. -/
def col (x : ℝ) (q : ℝ²) (c W : ℝ) (i : ℕ) : Finset ℤ :=
  Finset.Ioc ⌊(q 0 - i * Real.cos (π / 6 + x) - c - W) / (√3 * Real.cos x)⌋ ⌊(q 0 - i * Real.cos (π / 6 + x) - c) / (√3 * Real.cos x)⌋

theorem pt_zero (x : ℝ) (q : ℝ²) (c : ℕ × ℤ) : pt x q c 0 = q 0 - c.1 * Real.cos (π / 6 + x) - c.2 * (√3 * Real.cos x) := by
  simp only [pt, PiLp.add_apply, PiLp.smul_apply, e_zero_coord, smul_eq_mul]
  ring

theorem mem_col {x : ℝ} (hx : 0 < Real.cos x) {q : ℝ²} {c W : ℝ} {i : ℕ} {b : ℤ} :
    b ∈ col x q c W i ↔ c ≤ pt x q (i, b) 0 ∧ pt x q (i, b) 0 < c + W := by
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hr : 0 < √3 * Real.cos x := by positivity
  rw [col, Finset.mem_Ioc, Int.floor_lt, Int.le_floor, div_lt_iff₀ hr, le_div_iff₀ hr, pt_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

theorem card_col {x : ℝ} (hx : 0 < Real.cos x) (q : ℝ²) (c : ℝ) {W : ℝ} (hW : 0 ≤ W) (i : ℕ) :
    W / √3 - 1 ≤ ((col x q c W i).card : ℝ) ∧ ((col x q c W i).card : ℝ) ≤ W / (√3 * Real.cos x) + 1 := by
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hr : 0 < √3 * Real.cos x := by positivity
  set y := q 0 - i * Real.cos (π / 6 + x) - c with hy
  have e1 : (y - W) / (√3 * Real.cos x) = y / (√3 * Real.cos x) - W / (√3 * Real.cos x) := sub_div _ _ _
  have h0 : 0 ≤ W / (√3 * Real.cos x) := by positivity
  have h4 : W / √3 ≤ W / (√3 * Real.cos x) := div_le_div_of_nonneg_left hW hr (by nlinarith [Real.cos_le_one x])
  have a1 := Int.floor_le ((y - W) / (√3 * Real.cos x))
  have a2 := Int.lt_floor_add_one ((y - W) / (√3 * Real.cos x))
  have a3 := Int.floor_le (y / (√3 * Real.cos x))
  have a4 := Int.lt_floor_add_one (y / (√3 * Real.cos x))
  have hle : ⌊(y - W) / (√3 * Real.cos x)⌋ ≤ ⌊y / (√3 * Real.cos x)⌋ := Int.floor_le_floor (by linarith)
  have h5 : ((col x q c W i).card : ℝ) = (⌊y / (√3 * Real.cos x)⌋ : ℝ) - ⌊(y - W) / (√3 * Real.cos x)⌋ := by
    rw [col, Int.card_Ioc]
    have : (((⌊y / (√3 * Real.cos x)⌋ - ⌊(y - W) / (√3 * Real.cos x)⌋).toNat : ℕ) : ℤ) = ⌊y / (√3 * Real.cos x)⌋ - ⌊(y - W) / (√3 * Real.cos x)⌋ :=
      Int.toNat_of_nonneg (by linarith)
    exact_mod_cast this
  rw [h5]
  constructor <;> linarith

/-- The sites on the first `I` lines at and below `q` over the stretch. -/
def low (x : ℝ) (q : ℝ²) (c W : ℝ) (I : ℕ) : Finset ℝ² :=
  ((Finset.range I).sigma fun i => col x q c W i).map ⟨fun s => pt x q (s.1, s.2), fun s t h => by
    have := pt_injective x q h
    rw [Prod.mk.injEq] at this
    exact Sigma.ext this.1 (heq_of_eq this.2)⟩

theorem mem_low {x : ℝ} {q p : ℝ²} {c W : ℝ} {I : ℕ} : p ∈ low x q c W I ↔ ∃ i < I, ∃ b ∈ col x q c W i, pt x q (i, b) = p := by
  simp only [low, Finset.mem_map, Finset.mem_sigma, Finset.mem_range, Function.Embedding.coeFn_mk, Sigma.exists]
  constructor
  · rintro ⟨i, b, ⟨h1, h2⟩, h3⟩
    exact ⟨i, h1, b, h2, h3⟩
  · rintro ⟨i, h1, b, h2, h3⟩
    exact ⟨i, b, ⟨h1, h2⟩, h3⟩

theorem sum_low (x : ℝ) (q : ℝ²) (c W : ℝ) (I : ℕ) (f : ℝ² → ℝ) :
    ∑ p ∈ low x q c W I, f p = ∑ i ∈ Finset.range I, ∑ b ∈ col x q c W i, f (pt x q (i, b)) := by
  rw [low, Finset.sum_map, Finset.sum_sigma]
  rfl

/-- **From below**: if the `i`-th line has depth at most `D + i/2` over the stretch, its ramp sum is at least that of `W/√3 - 1` sites at that depth. -/
theorem low_sum_ge {x : ℝ} (hx : 0 < Real.cos x) {q : ℝ²} {c W T K D : ℝ} {I : ℕ} (hW : 2 ≤ W) (hK : 1 ≤ K) (hD : D ≤ T) (hI : 2 * (T + K - D) < I)
    (h : ∀ i < I, ∀ b ∈ col x q c W i, -(pt x q (i, b) 1) ≤ D + i / 2) :
    (W / √3 - 1) * (2 * (T - D) + K + 1 / 2 - 1 / (16 * K)) ≤ ∑ p ∈ low x q c W I, ramp T K (-p 1) := by
  have hK0 : 0 < K := by linarith
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have h32 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h0 : 0 ≤ W / √3 - 1 := by
    rw [sub_nonneg, le_div_iff₀ h3]
    linarith
  rw [sum_low]
  calc _ ≤ (W / √3 - 1) * ∑ i ∈ Finset.range I, ramp T K (D + i / 2) := mul_le_mul_of_nonneg_left (sum_ramp_ge hK hD hI) h0
    _ = ∑ i ∈ Finset.range I, (W / √3 - 1) * ramp T K (D + i / 2) := Finset.mul_sum _ _ _
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i hi => ?_
      calc _ ≤ ((col x q c W i).card : ℝ) * ramp T K (D + i / 2) :=
            mul_le_mul_of_nonneg_right (card_col hx q c (by linarith) i).1 (ramp_nonneg _ _ _)
        _ = ∑ b ∈ col x q c W i, ramp T K (D + i / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun b hb => ramp_anti hK0 (h i (Finset.mem_range.1 hi) b hb)

/-- **From above**, at exactly 30°, where the `i`-th line below the site `q` has depth `D + i/2` exactly. -/
theorem low_sum_le {q : ℝ²} {c W T K D : ℝ} (I : ℕ) (hW : 0 ≤ W) (hK : 1 ≤ K) (hT : 0 ≤ T) (hD0 : 0 ≤ D) (hD : D ≤ T + K) (hq : q 1 = -D) :
    ∑ p ∈ low 0 q c W I, ramp T K (-p 1) ≤ (W / √3 + 1) * (2 * (T - D) + K + 1 / 2 + (1 + D ^ 2) / K) := by
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hc : 0 < Real.cos 0 := by simp
  have hy : ∀ i : ℕ, ∀ b : ℤ, -(pt 0 q (i, b) 1) = D + i / 2 := by
    intro i b
    have h1 := cross_pt 0 q (i, b)
    simp only [cross, e_zero_coord, e_one_coord, Real.cos_zero, Real.sin_zero, PiLp.sub_apply, hq] at h1
    linarith
  rw [sum_low]
  calc _ = ∑ i ∈ Finset.range I, ((col 0 q c W i).card : ℝ) * ramp T K (D + i / 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hy, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range I, (W / √3 + 1) * ramp T K (D + i / 2) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (ramp_nonneg _ _ _)
        have := (card_col hc q c hW i).2
        rwa [Real.cos_zero, mul_one] at this
    _ = (W / √3 + 1) * ∑ i ∈ Finset.range I, ramp T K (D + i / 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_ramp_le hK hT hD0 hD I) (by positivity)

/-- `cross (e x) v` for a lattice vector is a half integer. -/
theorem cross_latVec {x : ℝ} {v : ℝ²} (hv : v ∈ latVec (π / 6 + x)) : ∃ k : ℤ, cross (e x) v = k / 2 := by
  obtain ⟨a, b, rfl⟩ := hv
  exact ⟨a + 2 * b, by rw [cross_lat]; push_cast; ring⟩

/-- The vector `√3 e(x)` along the lines. -/
theorem along_mem (x : ℝ) : √3 • e x ∈ latVec (π / 6 + x) :=
  ⟨2, -1, by rw [dir_two]; push_cast; module⟩

end

end E99Hoop.Near30
