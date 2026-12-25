module

public import Mathlib
public import Erdos99Lean.PlaneStatement

@[expose] public section

/-!
# E99Hoop, the shared definitions (Lean push HBASE)

`ℝ²` is formal-conjectures' notation for `EuclideanSpace ℝ (Fin 2)`. Angles are in radians. Text = `CHAIN2.md`.
A statement of this file never changes once announced in `BASIC_READY.md`; additions go into new files or at the end.

Plane: `e α`, `J`, `cross`, `rot`. Lattices: `unitLattice θ o`, `latVec θ`, `IsUnitLattice`, `dualLat θ`, `tiltDist`,
`GoodTilt`. Sets: `Sep`, `Fits`. Triangles: `triArea`, `Ccw`, `Admissible`, `ex`; for vertex sets `triVol`, `exF`, `AdmissibleF`,
`IsDelaunay`, `Ex`. Walls: `IsWallBelow`, `ramp`, `stretchCost`, `CostLE`, `w`, `HasRow`, `eRim`, `cStar`; finite form
`WallBound`, `RowBound`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

noncomputable section

/- ### The plane -/

/-- The unit vector `e(α) = (cos α, sin α)`. -/
def e (α : ℝ) : ℝ² := !₂[Real.cos α, Real.sin α]

/-- `J v = v^⊥`: `v` turned by +90°. -/
def J (v : ℝ²) : ℝ² := !₂[-v 1, v 0]

/-- The signed area of the parallelogram of `v`, `w` (positive when `w` is counterclockwise from `v`). -/
def cross (v w : ℝ²) : ℝ := v 0 * w 1 - v 1 * w 0

/-- `v` turned by the angle `θ`. -/
def rot (θ : ℝ) (v : ℝ²) : ℝ² := Real.cos θ • v + Real.sin θ • J v

@[simp] theorem e_zero_coord (α : ℝ) : e α 0 = Real.cos α := rfl
@[simp] theorem e_one_coord (α : ℝ) : e α 1 = Real.sin α := rfl
@[simp] theorem J_zero_coord (v : ℝ²) : J v 0 = -v 1 := rfl
@[simp] theorem J_one_coord (v : ℝ²) : J v 1 = v 0 := rfl

theorem ext2 {v w : ℝ²} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem inner_eq (v w : ℝ²) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem norm_sq_eq (v : ℝ²) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  ring

theorem dist_sq_eq (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]
  rfl

@[simp] theorem norm_e (α : ℝ) : ‖e α‖ = 1 := by
  have h : ‖e α‖ ^ 2 = 1 := by
    rw [norm_sq_eq]
    simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem e_add_pi (α : ℝ) : e (α + π) = -e α := by
  apply ext2 <;> simp [Real.cos_add_pi, Real.sin_add_pi]

theorem e_add_two_pi (α : ℝ) : e (α + 2 * π) = e α := by
  apply ext2 <;> simp

theorem e_add_int_two_pi (α : ℝ) (k : ℤ) : e (α + k * (2 * π)) = e α := by
  apply ext2 <;> simp

theorem inner_e_e (α β : ℝ) : inner ℝ (e α) (e β) = Real.cos (α - β) := by
  rw [inner_eq, Real.cos_sub]
  simp

theorem cross_e_e (α β : ℝ) : cross (e α) (e β) = Real.sin (β - α) := by
  rw [Real.sin_sub]
  simp [cross]
  ring

theorem J_e (α : ℝ) : J (e α) = e (α + π / 2) := by
  apply ext2 <;> simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

/-- Every unit vector is an `e α`. -/
theorem exists_e_eq {v : ℝ²} (hv : ‖v‖ = 1) : ∃ α ∈ Set.Ioc (-π) π, v = e α := by
  have h : v 0 ^ 2 + v 1 ^ 2 = 1 := by rw [← norm_sq_eq, hv, one_pow]
  have hz : ‖(⟨v 0, v 1⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, show v 0 * v 0 + v 1 * v 1 = 1 by linarith [h, sq (v 0), sq (v 1)], Real.sqrt_one]
  have hne : (⟨v 0, v 1⟩ : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz
    exact zero_ne_one hz
  refine ⟨Complex.arg ⟨v 0, v 1⟩, Complex.arg_mem_Ioc _, ?_⟩
  apply ext2
  · rw [e_zero_coord, Complex.cos_arg hne, hz, div_one]
  · rw [e_one_coord, Complex.sin_arg, hz, div_one]

theorem J_add (v w : ℝ²) : J (v + w) = J v + J w := by
  apply ext2 <;> simp <;> ring
theorem J_smul (c : ℝ) (v : ℝ²) : J (c • v) = c • J v := by
  apply ext2 <;> simp
theorem J_neg (v : ℝ²) : J (-v) = -J v := by
  apply ext2 <;> simp
theorem J_sub (v w : ℝ²) : J (v - w) = J v - J w := by
  apply ext2 <;> simp <;> ring
@[simp] theorem J_zero : J 0 = 0 := by
  apply ext2 <;> simp
theorem J_J (v : ℝ²) : J (J v) = -v := by
  apply ext2 <;> simp
theorem inner_J_J (v w : ℝ²) : inner ℝ (J v) (J w) = inner ℝ v w := by
  simp only [inner_eq, J_zero_coord, J_one_coord]
  ring
theorem norm_J (v : ℝ²) : ‖J v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq, J_zero_coord, J_one_coord]
  ring
/-- `cross v w = ⟨J v, w⟩`. -/
theorem inner_J_left (v w : ℝ²) : inner ℝ (J v) w = cross v w := by
  simp only [inner_eq, J_zero_coord, J_one_coord, cross]
  ring
theorem inner_J_self (v : ℝ²) : inner ℝ v (J v) = 0 := by
  simp only [inner_eq, J_zero_coord, J_one_coord]
  ring

theorem cross_self (v : ℝ²) : cross v v = 0 := by simp [cross, mul_comm]
theorem cross_swap (v w : ℝ²) : cross w v = -cross v w := by simp only [cross]; ring
theorem cross_add_left (u v w : ℝ²) : cross (u + v) w = cross u w + cross v w := by simp [cross]; ring
theorem cross_add_right (u v w : ℝ²) : cross u (v + w) = cross u v + cross u w := by simp [cross]; ring
theorem cross_smul_left (c : ℝ) (v w : ℝ²) : cross (c • v) w = c * cross v w := by simp [cross]; ring
theorem cross_smul_right (c : ℝ) (v w : ℝ²) : cross v (c • w) = c * cross v w := by simp [cross]; ring

theorem rot_e (θ α : ℝ) : rot θ (e α) = e (α + θ) := by
  apply ext2 <;> simp [rot, Real.cos_add, Real.sin_add] <;> ring
theorem rot_add (θ : ℝ) (v w : ℝ²) : rot θ (v + w) = rot θ v + rot θ w := by
  simp only [rot, J_add, smul_add]
  abel
theorem rot_sub (θ : ℝ) (v w : ℝ²) : rot θ (v - w) = rot θ v - rot θ w := by
  simp only [rot, J_sub, smul_sub]
  abel
theorem rot_smul (θ c : ℝ) (v : ℝ²) : rot θ (c • v) = c • rot θ v := by
  simp only [rot, J_smul, smul_add, smul_comm c]
theorem norm_rot (θ : ℝ) (v : ℝ²) : ‖rot θ v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq]
  simp only [rot, PiLp.add_apply, PiLp.smul_apply, J_zero_coord, J_one_coord, smul_eq_mul]
  nlinarith [Real.sin_sq_add_cos_sq θ]
theorem dist_rot (θ : ℝ) (p q : ℝ²) : dist (rot θ p) (rot θ q) = dist p q := by
  rw [dist_eq_norm, dist_eq_norm, ← rot_sub, norm_rot]

/- ### Separated sets -/

/-- `X` is 1-separated: different points are at distance at least 1. -/
def Sep (X : Set ℝ²) : Prop := ∀ p ∈ X, ∀ q ∈ X, p ≠ q → 1 ≤ dist p q

theorem Sep.mono {X Y : Set ℝ²} (h : Sep Y) (hXY : X ⊆ Y) : Sep X :=
  fun p hp q hq hne => h p (hXY hp) q (hXY hq) hne

theorem Sep.eq_of_dist_lt {X : Set ℝ²} (h : Sep X) {p q : ℝ²} (hp : p ∈ X) (hq : q ∈ X) (hd : dist p q < 1) : p = q := by
  by_contra hne
  exact absurd (h p hp q hq hne) (not_le.2 hd)

theorem Sep.image {X : Set ℝ²} (h : Sep X) {f : ℝ² → ℝ²} (hf : ∀ p q, dist (f p) (f q) = dist p q) : Sep (f '' X) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
  rw [hf]
  exact h p hp q hq (fun h' => hne (by rw [h']))

/-- A bounded part of a 1-separated set is finite. -/
theorem Sep.finite_inter {X U : Set ℝ²} (h : Sep X) (hU : Bornology.IsBounded U) : (X ∩ U).Finite := by
  have hc : IsCompact (closure U) := hU.isCompact_closure
  obtain ⟨t, -, ht, hcov⟩ := hc.finite_cover_balls (show (0 : ℝ) < 1 / 2 by norm_num)
  have hsub : X ∩ U ⊆ ⋃ c ∈ t, (X ∩ Metric.ball c (1 / 2)) := by
    rintro x ⟨hx, hxU⟩
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 (hcov (subset_closure hxU))
    exact Set.mem_iUnion₂.2 ⟨c, hc, hx, hxc⟩
  refine (ht.biUnion fun c _ => Set.Subsingleton.finite ?_).subset hsub
  rintro p ⟨hp, hpc⟩ q ⟨hq, hqc⟩
  refine h.eq_of_dist_lt hp hq ?_
  have h1 := dist_triangle_right p q c
  rw [Metric.mem_ball] at hpc hqc
  linarith

/- ### Unit lattices -/

/-- The unit triangular lattice with a row in the direction `e θ` and with the site `o`. -/
def unitLattice (θ : ℝ) (o : ℝ²) : Set ℝ² :=
  {p | ∃ a b : ℤ, p = o + ((a : ℝ) • e θ + (b : ℝ) • e (θ + π / 3))}

/-- `Λ` is a unit lattice, in any position and any direction. -/
def IsUnitLattice (Λ : Set ℝ²) : Prop := ∃ θ o, Λ = unitLattice θ o

/-- The group of lattice vectors of the unit lattices with a row in the direction `e θ`. -/
def latVec (θ : ℝ) : AddSubgroup ℝ² where
  carrier := {v | ∃ a b : ℤ, v = (a : ℝ) • e θ + (b : ℝ) • e (θ + π / 3)}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a + c, b + d, ?_⟩
    push_cast
    module
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    refine ⟨-a, -b, ?_⟩
    push_cast
    module

theorem mem_unitLattice {θ : ℝ} {o p : ℝ²} :
    p ∈ unitLattice θ o ↔ ∃ a b : ℤ, p = o + ((a : ℝ) • e θ + (b : ℝ) • e (θ + π / 3)) := Iff.rfl

theorem mem_latVec {θ : ℝ} {v : ℝ²} :
    v ∈ latVec θ ↔ ∃ a b : ℤ, v = (a : ℝ) • e θ + (b : ℝ) • e (θ + π / 3) := Iff.rfl

theorem mem_unitLattice_iff_sub {θ : ℝ} {o p : ℝ²} : p ∈ unitLattice θ o ↔ p - o ∈ latVec θ := by
  rw [mem_unitLattice, mem_latVec]
  simp only [sub_eq_iff_eq_add']

theorem self_mem_unitLattice (θ : ℝ) (o : ℝ²) : o ∈ unitLattice θ o := by
  rw [mem_unitLattice_iff_sub, sub_self]
  exact zero_mem _

theorem isUnitLattice_unitLattice (θ : ℝ) (o : ℝ²) : IsUnitLattice (unitLattice θ o) := ⟨θ, o, rfl⟩

/-- Any site may serve as the origin. -/
theorem unitLattice_eq_of_mem {θ : ℝ} {o o' : ℝ²} (h : o' ∈ unitLattice θ o) : unitLattice θ o' = unitLattice θ o := by
  rw [mem_unitLattice_iff_sub] at h
  ext p
  rw [mem_unitLattice_iff_sub, mem_unitLattice_iff_sub]
  constructor
  · intro hp
    have := add_mem hp h
    rwa [sub_add_sub_cancel] at this
  · intro hp
    have := sub_mem hp h
    rwa [sub_sub_sub_cancel_right] at this

theorem sub_mem_latVec {θ : ℝ} {o p q : ℝ²} (hp : p ∈ unitLattice θ o) (hq : q ∈ unitLattice θ o) : p - q ∈ latVec θ := by
  rw [mem_unitLattice_iff_sub] at hp hq
  have := sub_mem hp hq
  rwa [sub_sub_sub_cancel_right] at this

theorem add_mem_unitLattice {θ : ℝ} {o p v : ℝ²} (hp : p ∈ unitLattice θ o) (hv : v ∈ latVec θ) : p + v ∈ unitLattice θ o := by
  rw [mem_unitLattice_iff_sub] at hp ⊢
  have := add_mem hp hv
  rwa [sub_add_eq_add_sub] at this

/-- `e(θ + 120°) = e(θ + 60°) - e(θ)`. -/
theorem e_add_two_pi_div_three (θ : ℝ) : e (θ + π / 3 + π / 3) = e (θ + π / 3) - e θ := by
  apply ext2
  · simp only [e_zero_coord, PiLp.sub_apply]
    rw [Real.cos_add (θ + π / 3), Real.cos_add θ, Real.sin_add θ, Real.cos_pi_div_three, Real.sin_pi_div_three]
    linear_combination (-(Real.cos θ) / 4) * Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  · simp only [e_one_coord, PiLp.sub_apply]
    rw [Real.sin_add (θ + π / 3), Real.cos_add θ, Real.sin_add θ, Real.cos_pi_div_three, Real.sin_pi_div_three]
    linear_combination (-(Real.sin θ) / 4) * Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)

/-- Directions count modulo 60°. -/
theorem latVec_add_pi_div_three (θ : ℝ) : latVec (θ + π / 3) = latVec θ := by
  ext v
  rw [mem_latVec, mem_latVec, e_add_two_pi_div_three]
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨-b, a + b, ?_⟩
    push_cast
    module
  · rintro ⟨a, b, rfl⟩
    refine ⟨a + b, -a, ?_⟩
    push_cast
    module

theorem unitLattice_add_pi_div_three (θ : ℝ) (o : ℝ²) : unitLattice (θ + π / 3) o = unitLattice θ o := by
  ext p
  rw [mem_unitLattice_iff_sub, mem_unitLattice_iff_sub, latVec_add_pi_div_three]

theorem latVec_add_int_mul (θ : ℝ) (k : ℤ) : latVec (θ + k * (π / 3)) = latVec θ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← ih, ← latVec_add_pi_div_three (θ + ((n : ℤ) : ℝ) * (π / 3))]
    congr 1
    push_cast
    ring
  | pred n ih =>
    rw [← ih, ← latVec_add_pi_div_three (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (π / 3))]
    congr 1
    push_cast
    ring

theorem unitLattice_add_int_mul (θ : ℝ) (o : ℝ²) (k : ℤ) : unitLattice (θ + k * (π / 3)) o = unitLattice θ o := by
  ext p
  rw [mem_unitLattice_iff_sub, mem_unitLattice_iff_sub, latVec_add_int_mul]

/-- The six shortest vectors `e(θ + k·60°)` are lattice vectors. -/
theorem e_mem_latVec (θ : ℝ) (k : ℤ) : e (θ + k * (π / 3)) ∈ latVec θ := by
  rw [← latVec_add_int_mul θ k]
  exact ⟨1, 0, by simp⟩

/-- A shift moves the origin. -/
theorem add_mem_unitLattice_add {θ : ℝ} {o p : ℝ²} (v : ℝ²) : p + v ∈ unitLattice θ (o + v) ↔ p ∈ unitLattice θ o := by
  rw [mem_unitLattice_iff_sub, mem_unitLattice_iff_sub, add_sub_add_right_eq_sub]

/-- A turn by `β` turns the direction and the origin. -/
theorem rot_mem_unitLattice {θ : ℝ} {o p : ℝ²} (β : ℝ) (hp : p ∈ unitLattice θ o) : rot β p ∈ unitLattice (θ + β) (rot β o) := by
  obtain ⟨a, b, rfl⟩ := hp
  refine ⟨a, b, ?_⟩
  rw [rot_add, rot_add, rot_smul, rot_smul, rot_e, rot_e, add_right_comm θ (π / 3) β]

/-- The square of the length of a lattice vector. -/
theorem norm_sq_lat (θ a b : ℝ) : ‖a • e θ + b • e (θ + π / 3)‖ ^ 2 = a ^ 2 + a * b + b ^ 2 := by
  have h : Real.cos θ * Real.cos (θ + π / 3) + Real.sin θ * Real.sin (θ + π / 3) = 1 / 2 := by
    rw [← Real.cos_sub, show θ - (θ + π / 3) = -(π / 3) by ring, Real.cos_neg, Real.cos_pi_div_three]
  rw [norm_sq_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, e_zero_coord, e_one_coord, smul_eq_mul]
  linear_combination a ^ 2 * Real.sin_sq_add_cos_sq θ + b ^ 2 * Real.sin_sq_add_cos_sq (θ + π / 3) + 2 * a * b * h

/-- The coordinates of a lattice vector are unique. -/
theorem lat_coord_unique {θ a b c d : ℝ} (h : a • e θ + b • e (θ + π / 3) = c • e θ + d • e (θ + π / 3)) : a = c ∧ b = d := by
  have h1 : (a - c) • e θ + (b - d) • e (θ + π / 3) = 0 := by
    rw [sub_smul, sub_smul, ← sub_eq_zero.2 h]
    abel
  have h2 := norm_sq_lat θ (a - c) (b - d)
  rw [h1, norm_zero] at h2
  constructor <;> nlinarith [sq_nonneg (a - c + (b - d)), sq_nonneg (a - c), sq_nonneg (b - d)]

theorem one_le_norm_of_mem_latVec {θ : ℝ} {v : ℝ²} (hv : v ∈ latVec θ) (h0 : v ≠ 0) : 1 ≤ ‖v‖ := by
  obtain ⟨a, b, rfl⟩ := hv
  have h1 := norm_sq_lat θ a b
  have h2 : (0 : ℤ) < a ^ 2 + a * b + b ^ 2 := by
    by_contra hle
    have hs : a ^ 2 + a * b + b ^ 2 ≤ 0 := not_lt.1 hle
    have ha : a = 0 := by
      have : a ^ 2 ≤ 0 := by nlinarith [sq_nonneg (a + b), sq_nonneg (a + 2 * b)]
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg a))
    have hb : b = 0 := by
      rw [ha] at hs
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg b))
    exact h0 (by simp [ha, hb])
  have h3 : (1 : ℝ) ≤ (a : ℝ) ^ 2 + a * b + (b : ℝ) ^ 2 := by exact_mod_cast h2
  rw [← h1] at h3
  exact (one_le_sq_iff₀ (norm_nonneg _)).1 h3

/-- A unit lattice is 1-separated. -/
theorem sep_unitLattice (θ : ℝ) (o : ℝ²) : Sep (unitLattice θ o) := by
  intro p hp q hq hne
  rw [dist_eq_norm]
  exact one_le_norm_of_mem_latVec (sub_mem_latVec hp hq) (sub_ne_zero.2 hne)

theorem IsUnitLattice.sep {Λ : Set ℝ²} (h : IsUnitLattice Λ) : Sep Λ := by
  obtain ⟨θ, o, rfl⟩ := h
  exact sep_unitLattice θ o

/-- The unit vectors of a lattice are the six `e(θ + k·60°)`. -/
theorem exists_e_of_mem_latVec {θ : ℝ} {v : ℝ²} (hv : v ∈ latVec θ) (h1 : ‖v‖ = 1) : ∃ k : ℕ, k < 6 ∧ v = e (θ + k * (π / 3)) := by
  obtain ⟨a, b, rfl⟩ := hv
  have h2 := norm_sq_lat θ a b
  rw [h1, one_pow] at h2
  have h3 : a ^ 2 + a * b + b ^ 2 = 1 := by exact_mod_cast h2.symm
  have ha : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg (a + 2 * b)]
  have hb : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * a + b)]
  have ha1 : -1 ≤ a ∧ a ≤ 1 := abs_le.1 (by rwa [← sq_le_one_iff_abs_le_one])
  have hb1 : -1 ≤ b ∧ b ≤ 1 := abs_le.1 (by rwa [← sq_le_one_iff_abs_le_one])
  have e2 := e_add_two_pi_div_three θ
  have e3 : e (θ + 3 * (π / 3)) = -e θ := by rw [show θ + 3 * (π / 3) = θ + π by ring, e_add_pi]
  have e4 : e (θ + 4 * (π / 3)) = -e (θ + π / 3) := by rw [show θ + 4 * (π / 3) = θ + π / 3 + π by ring, e_add_pi]
  have e5 : e (θ + 5 * (π / 3)) = -(e (θ + π / 3) - e θ) := by
    rw [show θ + 5 * (π / 3) = θ + π / 3 + π / 3 + π by ring, e_add_pi, e2]
  obtain ⟨ha1, ha2⟩ := ha1
  obtain ⟨hb1, hb2⟩ := hb1
  interval_cases a <;> interval_cases b <;> norm_num at h3
  · exact ⟨3, by norm_num, by push_cast; rw [e3]; module⟩
  · exact ⟨2, by norm_num, by push_cast; rw [show θ + 2 * (π / 3) = θ + π / 3 + π / 3 by ring, e2]; module⟩
  · exact ⟨4, by norm_num, by push_cast; rw [e4]; module⟩
  · exact ⟨1, by norm_num, by push_cast; rw [one_mul]; module⟩
  · exact ⟨5, by norm_num, by push_cast; rw [e5]; module⟩
  · exact ⟨0, by norm_num, by push_cast; rw [zero_mul, add_zero]; module⟩

/-- The dual lattice: the vectors `k` with `⟨k, v⟩ ∈ ℤ` for every lattice vector `v`. -/
def dualLat (θ : ℝ) : AddSubgroup ℝ² where
  carrier := {k | ∀ v ∈ latVec θ, ∃ n : ℤ, inner ℝ k v = n}
  zero_mem' := fun v _ => ⟨0, by simp⟩
  add_mem' := by
    intro k l hk hl v hv
    obtain ⟨m, hm⟩ := hk v hv
    obtain ⟨n, hn⟩ := hl v hv
    exact ⟨m + n, by rw [inner_add_left, hm, hn]; push_cast; ring⟩
  neg_mem' := by
    intro k hk v hv
    obtain ⟨m, hm⟩ := hk v hv
    exact ⟨-m, by rw [inner_neg_left, hm]; push_cast; ring⟩

theorem mem_dualLat {θ : ℝ} {k : ℝ²} : k ∈ dualLat θ ↔ ∀ v ∈ latVec θ, ∃ n : ℤ, inner ℝ k v = n := Iff.rfl

/-- It is enough to test `e θ` and `e(θ + 60°)`. -/
theorem mem_dualLat_iff {θ : ℝ} {k : ℝ²} :
    k ∈ dualLat θ ↔ (∃ m : ℤ, inner ℝ k (e θ) = m) ∧ ∃ n : ℤ, inner ℝ k (e (θ + π / 3)) = n := by
  constructor
  · intro h
    exact ⟨h _ ⟨1, 0, by simp⟩, h _ ⟨0, 1, by simp⟩⟩
  · rintro ⟨⟨m, hm⟩, n, hn⟩ v ⟨a, b, rfl⟩
    refine ⟨a * m + b * n, ?_⟩
    rw [inner_add_right, inner_smul_right, inner_smul_right, hm, hn]
    push_cast
    ring

/-- The distance `d(α, β)` of two directions modulo 60°, in radians. -/
def tiltDist (α β : ℝ) : ℝ := ‖((α - β : ℝ) : AddCircle (π / 3))‖

theorem tiltDist_nonneg (α β : ℝ) : 0 ≤ tiltDist α β := norm_nonneg _
@[simp] theorem tiltDist_self (α : ℝ) : tiltDist α α = 0 := by simp [tiltDist]
theorem tiltDist_comm (α β : ℝ) : tiltDist α β = tiltDist β α := by
  rw [tiltDist, tiltDist, ← neg_sub β α, AddCircle.coe_neg, norm_neg]
theorem tiltDist_triangle (α β γ : ℝ) : tiltDist α γ ≤ tiltDist α β + tiltDist β γ := by
  rw [tiltDist, tiltDist, tiltDist, ← sub_add_sub_cancel α β γ, AddCircle.coe_add]
  exact norm_add_le _ _
theorem tiltDist_le_abs (α β : ℝ) : tiltDist α β ≤ |α - β| := by
  have h := AddCircle.norm_eq (p := π / 3) (x := α - β)
  rw [tiltDist, h]
  have h1 := round_le ((π / 3)⁻¹ * (α - β)) 0
  have hp : (0 : ℝ) < π / 3 := by positivity
  have h2 : α - β - (round ((π / 3)⁻¹ * (α - β)) : ℝ) * (π / 3) =
      ((π / 3)⁻¹ * (α - β) - (round ((π / 3)⁻¹ * (α - β)) : ℝ)) * (π / 3) := by
    field_simp
  rw [h2, abs_mul, abs_of_pos hp]
  calc _ ≤ |(π / 3)⁻¹ * (α - β) - ((0 : ℤ) : ℝ)| * (π / 3) := by gcongr
    _ = |α - β| := by
      rw [Int.cast_zero, sub_zero, abs_mul, abs_of_pos (inv_pos.2 hp)]
      field_simp

/-- `𝒢` of Section 4: the lattices at tilt `τ` have no nonzero lattice vector along the wall. -/
def GoodTilt (τ : ℝ) : Prop := ∀ v ∈ latVec τ, v 1 = 0 → v = 0

/-- The unit lattice `L` fits `Y` on `U` up to `σ` with misfit `m`: all but at most `m` points of `Y` in `U` are within `σ` of a site,
and all but at most `m` sites in `U` are within `σ` of a point of `Y`. (For 1-separated `Y` and `σ < 1/2` the sites are then
different for different points, as the text asks.) -/
def Fits (L Y U : Set ℝ²) (σ m : ℝ) : Prop :=
  ∃ B B' : Finset ℝ², (B.card : ℝ) ≤ m ∧ (B'.card : ℝ) ≤ m ∧
    (∀ y ∈ Y ∩ U, y ∉ B → ∃ x ∈ L, dist y x ≤ σ) ∧ (∀ x ∈ L ∩ U, x ∉ B' → ∃ y ∈ Y, dist x y ≤ σ)

theorem Fits.mono {L Y U V : Set ℝ²} {σ m σ' m' : ℝ} (h : Fits L Y U σ m) (hV : V ⊆ U) (hσ : σ ≤ σ') (hm : m ≤ m') :
    Fits L Y V σ' m' := by
  obtain ⟨B, B', h1, h2, h3, h4⟩ := h
  refine ⟨B, B', h1.trans hm, h2.trans hm, fun y hy hB => ?_, fun x hx hB => ?_⟩
  · obtain ⟨x, hx, hd⟩ := h3 y ⟨hy.1, hV hy.2⟩ hB
    exact ⟨x, hx, hd.trans hσ⟩
  · obtain ⟨y, hy', hd⟩ := h4 x ⟨hx.1, hV hx.2⟩ hB
    exact ⟨y, hy', hd.trans hσ⟩

theorem fits_self (L U : Set ℝ²) : Fits L L U 0 0 :=
  ⟨∅, ∅, by simp, by simp, fun y hy _ => ⟨y, hy.1, by simp⟩, fun x hx _ => ⟨x, hx.1, by simp⟩⟩

/- ### Triangles given by three corners -/

/-- The unsigned area of the triangle `p q r`. -/
def triArea (p q r : ℝ²) : ℝ := |cross (q - p) (r - p)| / 2

/-- `p, q, r` run counterclockwise (and aren't on one line). -/
def Ccw (p q r : ℝ²) : Prop := 0 < cross (q - p) (r - p)

/-- An admissible triangle: sides at least 1, circumradius at most 1. -/
def Admissible (p q r : ℝ²) : Prop :=
  1 ≤ dist p q ∧ 1 ≤ dist q r ∧ 1 ≤ dist r p ∧ ∃ c : ℝ², ∃ ρ : ℝ, ρ ≤ 1 ∧ dist p c = ρ ∧ dist q c = ρ ∧ dist r c = ρ

/-- The excess of a triangle: its area less `√3/4`. -/
def ex (p q r : ℝ²) : ℝ := triArea p q r - √3 / 4

theorem triArea_nonneg (p q r : ℝ²) : 0 ≤ triArea p q r := by unfold triArea; positivity

theorem cross_rotate (p q r : ℝ²) : cross (r - q) (p - q) = cross (q - p) (r - p) := by
  simp only [cross, PiLp.sub_apply]
  ring

theorem cross_flip (p q r : ℝ²) : cross (r - p) (q - p) = -cross (q - p) (r - p) := cross_swap _ _

theorem triArea_rotate (p q r : ℝ²) : triArea q r p = triArea p q r := by rw [triArea, triArea, cross_rotate]
theorem triArea_flip (p q r : ℝ²) : triArea p r q = triArea p q r := by rw [triArea, triArea, cross_flip, abs_neg]
theorem ex_rotate (p q r : ℝ²) : ex q r p = ex p q r := by rw [ex, ex, triArea_rotate]
theorem ex_flip (p q r : ℝ²) : ex p r q = ex p q r := by rw [ex, ex, triArea_flip]
theorem Ccw.rotate {p q r : ℝ²} (h : Ccw p q r) : Ccw q r p := by unfold Ccw at *; rwa [cross_rotate]
theorem Ccw.triArea_eq {p q r : ℝ²} (h : Ccw p q r) : triArea p q r = cross (q - p) (r - p) / 2 := by
  rw [triArea, abs_of_pos h]

theorem Admissible.rotate {p q r : ℝ²} (h : Admissible p q r) : Admissible q r p := by
  obtain ⟨h1, h2, h3, c, ρ, hρ, hp, hq, hr⟩ := h
  exact ⟨h2, h3, h1, c, ρ, hρ, hq, hr, hp⟩
theorem Admissible.flip {p q r : ℝ²} (h : Admissible p q r) : Admissible p r q := by
  obtain ⟨h1, h2, h3, c, ρ, hρ, hp, hq, hr⟩ := h
  exact ⟨by rwa [dist_comm], by rwa [dist_comm], by rwa [dist_comm], c, ρ, hρ, hp, hr, hq⟩

/-- Heron: the area depends on the sides only. -/
theorem sixteen_triArea_sq (p q r : ℝ²) :
    16 * triArea p q r ^ 2 = 4 * dist p q ^ 2 * dist r p ^ 2 - (dist p q ^ 2 + dist r p ^ 2 - dist q r ^ 2) ^ 2 := by
  rw [triArea, div_pow, sq_abs, dist_sq_eq, dist_sq_eq, dist_sq_eq]
  simp only [cross, PiLp.sub_apply]
  ring

theorem triArea_congr {p q r p' q' r' : ℝ²} (h1 : dist p q = dist p' q') (h2 : dist q r = dist q' r') (h3 : dist r p = dist r' p') :
    triArea p q r = triArea p' q' r' := by
  have h := sixteen_triArea_sq p q r
  rw [h1, h2, h3, ← sixteen_triArea_sq] at h
  exact (sq_eq_sq₀ (triArea_nonneg _ _ _) (triArea_nonneg _ _ _)).1 (by linarith)

/-- Isometry invariance. -/
theorem triArea_isometry (f : ℝ² → ℝ²) (hf : ∀ p q, dist (f p) (f q) = dist p q) (p q r : ℝ²) :
    triArea (f p) (f q) (f r) = triArea p q r := triArea_congr (hf _ _) (hf _ _) (hf _ _)
theorem ex_isometry (f : ℝ² → ℝ²) (hf : ∀ p q, dist (f p) (f q) = dist p q) (p q r : ℝ²) :
    ex (f p) (f q) (f r) = ex p q r := by rw [ex, ex, triArea_isometry f hf]
theorem Admissible.map (f : ℝ² → ℝ²) (hf : ∀ p q, dist (f p) (f q) = dist p q) {p q r : ℝ²} (h : Admissible p q r) :
    Admissible (f p) (f q) (f r) := by
  obtain ⟨h1, h2, h3, c, ρ, hρ, hp, hq, hr⟩ := h
  exact ⟨by rwa [hf], by rwa [hf], by rwa [hf], f c, ρ, hρ, by rwa [hf], by rwa [hf], by rwa [hf]⟩

/- ### Triangles given by their vertex sets, triangulations -/

/-- The area of the triangle with vertex set `T`, as the measure of its hull. -/
def triVol (T : Finset ℝ²) : ℝ := (MeasureTheory.volume (convexHull ℝ (T : Set ℝ²))).toReal

/-- The excess of the triangle with vertex set `T`. -/
def exF (T : Finset ℝ²) : ℝ := triVol T - √3 / 4

/-- `T` is the vertex set of an admissible triangle. -/
def AdmissibleF (T : Finset ℝ²) : Prop := ∃ p q r : ℝ², (T : Set ℝ²) = {p, q, r} ∧ Admissible p q r

/-- `𝒯` is a Delaunay triangulation of the finite set `Y`: triangles with corners in `Y` and inner points, which cover the hull of
`Y`, have disjoint interiors, and whose open circumdisks hold no point of `Y`. -/
structure IsDelaunay (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) : Prop where
  triple : ∀ T ∈ 𝒯, T ⊆ Y ∧ T.card = 3 ∧ (interior (convexHull ℝ (T : Set ℝ²))).Nonempty
  cover : ⋃ T ∈ 𝒯, convexHull ℝ (T : Set ℝ²) = convexHull ℝ (Y : Set ℝ²)
  disj : ∀ S ∈ 𝒯, ∀ T ∈ 𝒯, S ≠ T → Disjoint (interior (convexHull ℝ (S : Set ℝ²))) (interior (convexHull ℝ (T : Set ℝ²)))
  empty : ∀ T ∈ 𝒯, ∀ (c : ℝ²) (r : ℝ), (∀ t ∈ T, dist t c = r) → ∀ y ∈ Y, r ≤ dist y c

/-- The excess of a finite family of triangles. -/
def Ex (𝒯 : Finset (Finset ℝ²)) : ℝ := ∑ T ∈ 𝒯, exF T

/- ### Walls -/

/-- `X` is a wall with lattice `Λ` and skin depth `T`: 1-separated, in `{y ≤ 0}`, and equal to `Λ` at depths over `T`. -/
def IsWallBelow (Λ X : Set ℝ²) (T : ℝ) : Prop :=
  Sep X ∧ (∀ p ∈ X, p 1 ≤ 0) ∧ ∀ p : ℝ², p 1 < -T → (p ∈ X ↔ p ∈ Λ)

theorem IsWallBelow.mono {Λ X : Set ℝ²} {T T' : ℝ} (h : IsWallBelow Λ X T) (hT : T ≤ T') : IsWallBelow Λ X T' :=
  ⟨h.1, h.2.1, fun p hp => h.2.2 p (by linarith)⟩

/-- The ramp: 1 down to depth `T`, then falling linearly to 0 at depth `T + K`. -/
def ramp (T K d : ℝ) : ℝ := max 0 (min 1 ((T + K - d) / K))

theorem ramp_nonneg (T K d : ℝ) : 0 ≤ ramp T K d := le_max_left _ _
theorem ramp_le_one (T K d : ℝ) : ramp T K d ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem ramp_eq_one {T K d : ℝ} (hK : 0 < K) (hd : d ≤ T) : ramp T K d = 1 := by
  have h : 1 ≤ (T + K - d) / K := by
    rw [le_div_iff₀ hK]
    linarith
  rw [ramp, min_eq_left h, max_eq_right zero_le_one]
theorem ramp_eq_zero {T K d : ℝ} (hK : 0 < K) (hd : T + K ≤ d) : ramp T K d = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hK.le))

/-- The part of `X` over the stretch `[s, s + N)` down to depth `D`. -/
def strip (X : Set ℝ²) (s N D : ℝ) : Set ℝ² := {p ∈ X | s ≤ p 0 ∧ p 0 < s + N ∧ -D ≤ p 1}

/-- **The cost of a stretch** of a set `X ⊆ {y ≤ 0}`, by a ramp in place of the text's path `Π` in (4.1):
`N(√3/4 + T + K/2) - (√3/2)·Σ ramp(depth p)` over the points `p` of the stretch. For a wall of skin depth ≤ `T` it differs from
the text's `c(X, Π)` by at most `C·N/K + C(T + K + 1)`. The sum is finite for 1-separated `X`. -/
def stretchCost (X : Set ℝ²) (T K s N : ℝ) : ℝ :=
  N * (√3 / 4 + T + K / 2) - √3 / 2 * ∑ᶠ p ∈ strip X s N (T + K), ramp T K (-p 1)

/-- The wall `X` over `Λ` costs at most `c` per unit of length, in the text's sense (lower limit over all long stretches):
for every `δ > 0` and `M` some stretch has ramp length `K ≥ M`, length `N ≥ M(T + K + 1)` and cost at most `(c + δ)N`. -/
def CostLE (Λ X : Set ℝ²) (c : ℝ) : Prop :=
  ∀ δ > 0, ∀ M : ℝ, ∃ T K s N : ℝ, 0 ≤ T ∧ 0 < K ∧ 0 < N ∧ M ≤ K ∧ M * (T + K + 1) ≤ N ∧ IsWallBelow Λ X T ∧
    stretchCost X T K s N ≤ (c + δ) * N

/-- The costs of walls at tilt `τ`. -/
def wallCosts (τ : ℝ) : Set ℝ := {c | ∃ (o : ℝ²) (X : Set ℝ²), CostLE (unitLattice τ o) X c}

/-- **`w(τ)`**: the infimum of the costs of the walls over a unit lattice at tilt `τ`. -/
def w (τ : ℝ) : ℝ := sInf (wallCosts τ)

/-- `X` carries the full unit row `ℤ × {0}`. -/
def HasRow (X : Set ℝ²) : Prop := ∀ m : ℤ, (!₂[(m : ℝ), 0] : ℝ²) ∈ X

/-- The costs of the rim structures at tilt `τ`: walls that carry the full unit row. -/
def rimCosts (τ : ℝ) : Set ℝ := {c | ∃ (o : ℝ²) (X : Set ℝ²), HasRow X ∧ CostLE (unitLattice τ o) X c}

/-- **`e(τ)`** of the text (here `eRim`, as `e` is the unit vector): the infimum of the costs of the rim structures at tilt `τ`. -/
def eRim (τ : ℝ) : ℝ := sInf (rimCosts τ)

/-- **`c_* = e(30°)`**. -/
def cStar : ℝ := eRim (π / 6)

/-- Finite form of a lower bound: every finite wall at tilt `τ`, however long and deep, costs at least `c`, up to `δ` per unit of
length and a constant times its depth. -/
def WallBound (τ c : ℝ) : Prop :=
  ∀ δ > 0, ∃ K₀ C : ℝ, ∀ (N K T : ℝ) (o : ℝ²) (X : Set ℝ²), 0 < N → 0 < K → K₀ ≤ K → 0 ≤ T → Sep X → (∀ p ∈ X, p 1 ≤ 0) →
    (∀ p : ℝ², 0 ≤ p 0 → p 0 < N → -(T + K) ≤ p 1 → p 1 < -T → (p ∈ X ↔ p ∈ unitLattice τ o)) →
    (c - δ) * N - C * (T + K + 1) ≤ stretchCost X T K 0 N

/-- The same for walls that carry the unit row over the stretch. -/
def RowBound (τ c : ℝ) : Prop :=
  ∀ δ > 0, ∃ K₀ C : ℝ, ∀ (N K T : ℝ) (o : ℝ²) (X : Set ℝ²), 0 < N → 0 < K → K₀ ≤ K → 0 ≤ T → Sep X → (∀ p ∈ X, p 1 ≤ 0) →
    (∀ m : ℤ, 0 ≤ (m : ℝ) → (m : ℝ) < N → (!₂[(m : ℝ), 0] : ℝ²) ∈ X) →
    (∀ p : ℝ², 0 ≤ p 0 → p 0 < N → -(T + K) ≤ p 1 → p 1 < -T → (p ∈ X ↔ p ∈ unitLattice τ o)) →
    (c - δ) * N - C * (T + K + 1) ≤ stretchCost X T K 0 N

theorem WallBound.rowBound {τ c : ℝ} (h : WallBound τ c) : RowBound τ c := by
  intro δ hδ
  obtain ⟨K₀, C, h⟩ := h δ hδ
  exact ⟨K₀, C, fun N K T o X hN hK hK0 hT hs hy _ hl => h N K T o X hN hK hK0 hT hs hy hl⟩

theorem rimCosts_subset (τ : ℝ) : rimCosts τ ⊆ wallCosts τ := fun _ ⟨o, X, _, h⟩ => ⟨o, X, h⟩

end

end E99Hoop
