module

public import E99Hoop.Zigzag.Setup
public import E99Hoop.Price.Coords
public import E99Hoop.Exchange.DTile
public import E99Hoop.Wall.LatSum

@[expose] public section

/-!
# Boxes in a frame, heights of sites (Lean push HZIG, helper E)

* `bx v φ a b c d`: the rectangle `a ≤ pos ≤ b`, `c ≤ lvl ≤ d` in the frame at `v` of direction `φ`, with its area (`rect_area` of push HCUT).
* `site_height`: the heights of the sites of `unitLattice 0 0` are the multiples of `√3/2`.
* `exists_low_tile`: a centred tile of direction 0 with heights at most `√3/2`, as `WallCount` and `SawGeom` ask for.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Zigzag

namespace Ge

noncomputable section

/-- A rectangle in a frame. -/
def bx (v : ℝ²) (φ a b c d : ℝ) : Set ℝ² := {z | (a ≤ pos v φ z ∧ pos v φ z ≤ b) ∧ c ≤ lvl v φ z ∧ lvl v φ z ≤ d}

theorem vol_bx (v : ℝ²) (φ : ℝ) {a b c d : ℝ} (h : a ≤ b) (h' : c ≤ d) : volume (bx v φ a b c d) = ENNReal.ofReal ((d - c) * (b - a)) :=
  rect_area v φ h h'

theorem slab_eq (v : ℝ²) (φ l c d : ℝ) : slab v φ l c d = bx v φ (-l) l c d := by
  ext z
  rw [mem_slab, abs_le]
  rfl

theorem pos_shift (v c : ℝ²) (φ : ℝ) (z : ℝ²) : pos v φ z = pos c φ z - pos c φ v := by
  rw [Price.pos_eq, Price.pos_eq, Price.pos_eq]; ring

theorem lvl_shift (v c : ℝ²) (φ : ℝ) (z : ℝ²) : lvl v φ z = lvl c φ z - lvl c φ v := by
  rw [Price.lvl_eq, Price.lvl_eq, Price.lvl_eq]; ring

theorem pos_add_self (v : ℝ²) (φ : ℝ) (z : ℝ²) : pos v φ (z + v) = pos 0 φ z := by
  rw [pos, pos, add_sub_cancel_right, sub_zero]

theorem lvl_add_self (v : ℝ²) (φ : ℝ) (z : ℝ²) : lvl v φ (z + v) = lvl 0 φ z := by
  rw [lvl, lvl, add_sub_cancel_right, sub_zero]

theorem site_height {p : ℝ²} (hp : p ∈ unitLattice 0 0) : ∃ n : ℤ, p 1 = n * (√3 / 2) := by
  obtain ⟨a, b, rfl⟩ := mem_unitLattice.1 hp
  exact ⟨b, by simp⟩

/-- A site above the line `y = 0` is at least at the height `√3/2`. -/
theorem site_above {p : ℝ²} (hp : p ∈ unitLattice 0 0) (h : 0 < p 1) : √3 / 2 ≤ p 1 := by
  obtain ⟨n, hn⟩ := site_height hp
  have h3 : 0 < √3 / 2 := by positivity
  rw [hn] at h ⊢
  have h1 : 0 < (n : ℝ) := pos_of_mul_pos_left h h3.le
  have h2 : (1 : ℝ) ≤ n := by exact_mod_cast (by exact_mod_cast h1 : (0 : ℤ) < n)
  nlinarith

theorem abs_sin_le (k : ℕ) : |Real.sin (0 + k * (π / 3))| ≤ √3 / 2 := by
  have h1 : Real.sin (3 * (0 + k * (π / 3))) = 0 := by
    rw [show 3 * (0 + (k : ℝ) * (π / 3)) = k * π by ring, Real.sin_nat_mul_pi]
  rw [Real.sin_three_mul] at h1
  set s := Real.sin (0 + k * (π / 3)) with hs
  have h2 : s * (3 - 4 * s ^ 2) = 0 := by linarith
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rcases mul_eq_zero.1 h2 with h | h
  · rw [h, zero_pow two_ne_zero]; positivity
  · nlinarith

/-- A centred tile of direction 0 with heights at most `√3/2`. -/
theorem exists_low_tile : ∃ P₀, Exchange.Tile 0 P₀ ∧ ∀ z ∈ P₀, |z 1| ≤ √3 / 2 := by
  obtain ⟨d, hd, -⟩ := exists_skew ∅ ⟨0, 0, 0, 0, 0, 0, 0⟩
  refine ⟨Exchange.dT 0 d, Exchange.tile_of_skew hd, fun z hz => ?_⟩
  obtain ⟨k, -, hz⟩ := hz
  have hc : Convex ℝ {z : ℝ² | |z 1| ≤ √3 / 2} := by
    intro x hx y hy a b ha hb hab
    have hx' : |x 1| ≤ √3 / 2 := hx
    have hy' : |y 1| ≤ √3 / 2 := hy
    change |(a • x + b • y : ℝ²) 1| ≤ √3 / 2
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [abs_le] at hx' hy' ⊢
    constructor <;> nlinarith
  refine convexHull_min ?_ hc hz
  rintro x (rfl | rfl | rfl)
  · change |(0 : ℝ)| ≤ _
    rw [abs_zero]; positivity
  · simpa [nbr] using abs_sin_le k
  · simpa [nbr] using abs_sin_le (k + 1)

end

end Ge

end Zigzag

end E99Hoop
