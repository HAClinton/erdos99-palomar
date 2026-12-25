module

public import E99Hoop.Interfaces.Walls
public import E99Hoop.Delaunay.Main

@[expose] public section

/-!
# The floor of `c_*`, 1: a rim structure filled up to a covering of the plane (Lean push HWALL, helper L)

* `mem_L0`, `mem_L1`: coordinates in the lattice of the unit row and in the lattices at exactly 30°.
* `Filled M o D₁`: `M` is 1-separated, every point of the plane is within 1 of it, it is the row's lattice in `y ≥ 0` and `unitLattice (π/6) o` in `y < -D₁`.
* `exists_filled`: every wall with the unit row at exactly 30° is part of such a set (lay the rows of the row's own lattice on top, then fill up).
* `card_rect_le`: at most `(2a + 1)(2c + 1)` points of a 1-separated set lie in a rectangle `a × c`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Floor

noncomputable section

theorem three : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
theorem s3_pos : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
theorem s3_lo : 1.732 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
theorem s3_hi : √3 < 1.7321 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- The lattice of the unit row in coordinates. -/
theorem mem_L0 {p : ℝ²} : p ∈ unitLattice 0 0 ↔ ∃ a b : ℤ, p 0 = a + b / 2 ∧ p 1 = b * (√3 / 2) := by
  rw [mem_unitLattice]
  refine exists_congr fun a => exists_congr fun b => ?_
  rw [zero_add, zero_add]
  constructor
  · rintro rfl
    simp only [PiLp.add_apply, PiLp.smul_apply, e_zero_coord, e_one_coord, smul_eq_mul, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    constructor <;> ring
  · rintro ⟨h0, h1⟩
    apply ext2 <;> simp only [PiLp.add_apply, PiLp.smul_apply, e_zero_coord, e_one_coord, smul_eq_mul, Real.cos_zero, Real.sin_zero,
      Real.cos_pi_div_three, Real.sin_pi_div_three, h0, h1] <;> ring

/-- The lattices at exactly 30° in coordinates: the lines along the wall are 1/2 apart. -/
theorem mem_L1 {o p : ℝ²} : p ∈ unitLattice (π / 6) o ↔ ∃ a b : ℤ, p 0 = o 0 + a * (√3 / 2) ∧ p 1 = o 1 + a / 2 + b := by
  rw [mem_unitLattice]
  refine exists_congr fun a => exists_congr fun b => ?_
  rw [show π / 6 + π / 3 = π / 2 by ring]
  constructor
  · rintro rfl
    simp only [PiLp.add_apply, PiLp.smul_apply, e_zero_coord, e_one_coord, smul_eq_mul, Real.cos_pi_div_six, Real.sin_pi_div_six,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    constructor <;> ring
  · rintro ⟨h0, h1⟩
    apply ext2 <;> simp only [PiLp.add_apply, PiLp.smul_apply, e_zero_coord, e_one_coord, smul_eq_mul, Real.cos_pi_div_six, Real.sin_pi_div_six,
      Real.cos_pi_div_two, Real.sin_pi_div_two, h0, h1] <;> ring

theorem dist_lt_one {p q : ℝ²} (h : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 < 1) : dist p q < 1 := by
  rw [← dist_sq_eq] at h
  exact (sq_lt_one_iff₀ dist_nonneg).1 h

theorem one_le_dist {p q : ℝ²} (h : 1 ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) : 1 ≤ dist p q := by
  rw [← dist_sq_eq] at h
  exact (one_le_sq_iff₀ dist_nonneg).1 h

theorem abs_sub0_le (p q : ℝ²) : |p 0 - q 0| ≤ dist p q := by
  refine abs_le_of_sq_le_sq ?_ dist_nonneg
  rw [dist_sq_eq]
  nlinarith [sq_nonneg (p 1 - q 1)]

theorem abs_sub1_le (p q : ℝ²) : |p 1 - q 1| ≤ dist p q := by
  refine abs_le_of_sq_le_sq ?_ dist_nonneg
  rw [dist_sq_eq]
  nlinarith [sq_nonneg (p 0 - q 0)]

/-- Every point is at distance less than 1 from a site. -/
theorem exists_site_lt (θ : ℝ) (o x : ℝ²) : ∃ s ∈ unitLattice θ o, dist x s < 1 := by
  obtain ⟨hz, -⟩ := eq_bary (ori_lat_pos θ).ne' (x - o)
  set α := ori (e (θ + π / 3)) 0 (x - o) / ori 0 (e θ) (e (θ + π / 3))
  set β := ori 0 (e θ) (x - o) / ori 0 (e θ) (e (θ + π / 3))
  refine ⟨o + ((round α : ℝ) • e θ + (round β : ℝ) • e (θ + π / 3)), ⟨round α, round β, rfl⟩, ?_⟩
  have e1 : x - (o + ((round α : ℝ) • e θ + (round β : ℝ) • e (θ + π / 3))) =
      (α - round α) • e θ + (β - round β) • e (θ + π / 3) := by
    rw [← sub_sub, hz]
    module
  have h1 := abs_le.1 (abs_sub_round α)
  have h2 := abs_le.1 (abs_sub_round β)
  have h3 : dist x (o + ((round α : ℝ) • e θ + (round β : ℝ) • e (θ + π / 3))) ^ 2 < 1 := by
    rw [dist_eq_norm, e1, norm_sq_lat]
    obtain ⟨a1, a2⟩ := h1
    obtain ⟨b1, b2⟩ := h2
    nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b2),
      sq_nonneg (α - round α - (β - round β))]
  exact (sq_lt_one_iff₀ dist_nonneg).1 h3

/-- A point in `y ≥ 0` is at distance less than 1 from a site of the row's lattice in `y ≥ 0`. -/
theorem exists_upper_site {x : ℝ²} (hx : 0 ≤ x 1) : ∃ s ∈ unitLattice 0 0, 0 ≤ s 1 ∧ dist x s < 1 := by
  have h3 := s3_pos
  set r := ⌊x 1 / (√3 / 2)⌋ with hr
  have r0 : 0 ≤ r := Int.floor_nonneg.2 (by positivity)
  have r1 : (r : ℝ) * (√3 / 2) ≤ x 1 := (le_div_iff₀ (by positivity)).1 (Int.floor_le _)
  have r2 : x 1 < (r + 1 : ℝ) * (√3 / 2) := (div_lt_iff₀ (by positivity)).1 (Int.lt_floor_add_one _)
  have a1 := abs_le.1 (abs_sub_round (x 0 - (r : ℝ) / 2))
  set a := round (x 0 - (r : ℝ) / 2)
  have r0' : (0 : ℝ) ≤ r := by exact_mod_cast r0
  refine ⟨!₂[(a : ℝ) + (r : ℝ) / 2, r * (√3 / 2)], mem_L0.2 ⟨a, r, by simp, by simp⟩, ?_, dist_lt_one ?_⟩
  · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    positivity
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have k1 : (x 0 - (a + (r : ℝ) / 2)) ^ 2 ≤ 1 / 4 := by nlinarith [a1.1, a1.2]
    have k2 : (x 1 - r * (√3 / 2)) ^ 2 < 3 / 4 := by nlinarith [three]
    linarith

/-- **A covering set** that is the row's lattice above and a lattice at exactly 30° below depth `D₁`. -/
structure Filled (M : Set ℝ²) (o : ℝ²) (D₁ : ℝ) : Prop where
  sep : Sep M
  cov : ∀ x : ℝ², ∃ y ∈ M, dist x y ≤ 1
  up : ∀ p : ℝ², 0 ≤ p 1 → (p ∈ M ↔ p ∈ unitLattice 0 0)
  low : ∀ p : ℝ², p 1 < -D₁ → (p ∈ M ↔ p ∈ unitLattice (π / 6) o)
  pos : 0 ≤ D₁

/-- **The claim in Lemma X2**: a point of `{y ≤ 0}` that keeps distance 1 from the unit row keeps it from the lattice of the row in `y > 0`. -/
theorem one_le_dist_upper {X : Set ℝ²} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) (hr : HasRow X) {p q : ℝ²} (hp : p ∈ X) (hq : q ∈ unitLattice 0 0)
    (hq1 : 0 < q 1) : 1 ≤ dist p q := by
  have h3 := s3_pos
  have h33 := three
  have hlo := s3_lo
  obtain ⟨a, b, q0, q1⟩ := mem_L0.1 hq
  have hp1 := hy p hp
  apply one_le_dist
  rw [q0, q1]
  have hb : 0 < b := by
    rw [q1] at hq1
    have hb' : (0 : ℝ) < b := pos_of_mul_pos_left hq1 (by positivity)
    exact_mod_cast hb'
  rcases (show 1 ≤ b by omega).eq_or_lt with hb1 | hb2
  · subst hb1
    by_contra hlt
    rw [not_le] at hlt
    push_cast at hlt
    have key : (p 0 - a) ^ 2 + p 1 ^ 2 < p 0 - a := by nlinarith
    have m0 := hr a
    have m1 := hr (a + 1)
    rcases le_total (p 0 - a) (1 / 2) with hu | hu
    · have e1 : p = !₂[(a : ℝ), 0] := by
        refine hs.eq_of_dist_lt hp m0 (dist_lt_one ?_)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        nlinarith
      rw [e1] at key
      simp at key
    · have e1 : p = !₂[((a + 1 : ℤ) : ℝ), 0] := by
        refine hs.eq_of_dist_lt hp m1 (dist_lt_one ?_)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        push_cast
        nlinarith
      rw [e1] at key
      simp at key
  · have hb3 : (2 : ℝ) ≤ b := by exact_mod_cast hb2
    have : 1 ≤ b * (√3 / 2) - p 1 := by nlinarith
    nlinarith [sq_nonneg (p 0 - (a + b / 2))]

/-- **Filling up.** -/
theorem exists_filled {X : Set ℝ²} {o : ℝ²} {T : ℝ} (h : IsWallBelow (unitLattice (π / 6) o) X T) (hT : 0 ≤ T) (hr : HasRow X) :
    ∃ M, X ⊆ M ∧ Filled M o (T + 1) := by
  obtain ⟨hs, hy, hl⟩ := h
  set Y : Set ℝ² := X ∪ {p | p ∈ unitLattice 0 0 ∧ 0 < p 1} with hY
  have hYs : Sep Y := by
    rintro p (hp | ⟨hp, hp1⟩) q (hq | ⟨hq, hq1⟩) hne
    · exact hs p hp q hq hne
    · exact one_le_dist_upper hs hy hr hp hq hq1
    · rw [dist_comm]
      exact one_le_dist_upper hs hy hr hq hp hp1
    · exact sep_unitLattice 0 0 p hp q hq hne
  obtain ⟨M, hYM, hM⟩ := zorn_subset_nonempty {Z : Set ℝ² | Sep Z} (by
    intro c hc hchain hne
    refine ⟨⋃₀ c, ?_, fun s hsc => Set.subset_sUnion_of_mem hsc⟩
    rintro p ⟨s, hsc, hps⟩ q ⟨t, htc, hqt⟩ hpq
    rcases hchain.total hsc htc with hst | hst
    · exact hc htc p (hst hps) q hqt hpq
    · exact hc hsc p hps q (hst hqt) hpq) Y hYs
  have hMs : Sep M := hM.prop
  have hcov : ∀ x : ℝ², ∃ y ∈ M, dist x y < 1 := by
    intro x
    by_contra hcon
    push Not at hcon
    have hins : Sep (insert x M) := by
      rintro p (rfl | hp) q (rfl | hq) hne
      · exact absurd rfl hne
      · exact hcon q hq
      · rw [dist_comm]
        exact hcon p hp
      · exact hMs p hp q hq hne
    have hx : x ∈ M := hM.le_of_ge hins (Set.subset_insert x M) (Set.mem_insert x M)
    have := hcon x hx
    rw [dist_self] at this
    linarith
  have hXM : X ⊆ M := Set.subset_union_left.trans hYM
  have hup : ∀ p : ℝ², 0 ≤ p 1 → p ∈ unitLattice 0 0 → p ∈ M := by
    intro p hp1 hp
    rcases hp1.eq_or_lt with h0 | h0
    · obtain ⟨a, b, p0, p1⟩ := mem_L0.1 hp
      have hb : b = 0 := by
        rw [← h0] at p1
        have h3 := s3_pos
        have : (b : ℝ) = 0 := by
          rcases mul_eq_zero.1 p1.symm with h | h
          · exact h
          · linarith
        exact_mod_cast this
      have : p = !₂[(a : ℝ), 0] := by
        apply ext2
        · rw [p0, hb]
          simp
        · rw [← h0]
          simp
      rw [this]
      exact hXM (hr a)
    · exact hYM (Or.inr ⟨hp, h0⟩)
  refine ⟨M, hXM, hMs, fun x => ?_, fun p hp1 => ⟨fun hp => ?_, hup p hp1⟩, fun p hp1 => ⟨fun hp => ?_, fun hp => ?_⟩, by linarith⟩
  · obtain ⟨y, hyM, hd⟩ := hcov x
    exact ⟨y, hyM, hd.le⟩
  · obtain ⟨s, hsL, hs1, hd⟩ := exists_upper_site hp1
    rwa [hMs.eq_of_dist_lt hp (hup s hs1 hsL) hd]
  · obtain ⟨s, hsL, hd⟩ := exists_site_lt (π / 6) o p
    have h1 := (abs_le.1 (abs_sub1_le p s)).1
    rwa [hMs.eq_of_dist_lt hp (hXM ((hl s (by linarith)).2 hsL)) hd]
  · exact hXM ((hl p (by linarith)).2 hp)

/-- **Few points in a rectangle.** -/
theorem card_rect_le {F : Finset ℝ²} (hs : Sep (F : Set ℝ²)) {x y a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ p ∈ F, x ≤ p 0 ∧ p 0 ≤ x + a ∧ y ≤ p 1 ∧ p 1 ≤ y + c) : (F.card : ℝ) ≤ (2 * a + 1) * (2 * c + 1) := by
  have h1 : F.card ≤ (Finset.range (⌊2 * a⌋₊ + 1) ×ˢ Finset.range (⌊2 * c⌋₊ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun p => (⌊2 * (p 0 - x)⌋₊, ⌊2 * (p 1 - y)⌋₊)) ?_ ?_
    · intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := h p hp
      refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor (by linarith))),
        Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor (by linarith)))⟩)
    · intro p hp q hq hpq
      obtain ⟨h1, -, h3, -⟩ := h p hp
      obtain ⟨g1, -, g3, -⟩ := h q hq
      have e1 : ⌊2 * (p 0 - x)⌋₊ = ⌊2 * (q 0 - x)⌋₊ := congrArg Prod.fst hpq
      have e2 : ⌊2 * (p 1 - y)⌋₊ = ⌊2 * (q 1 - y)⌋₊ := congrArg Prod.snd hpq
      have a1 := Nat.floor_le (show 0 ≤ 2 * (p 0 - x) by linarith)
      have a2 := Nat.lt_floor_add_one (2 * (p 0 - x))
      have a3 := Nat.floor_le (show 0 ≤ 2 * (q 0 - x) by linarith)
      have a4 := Nat.lt_floor_add_one (2 * (q 0 - x))
      have b1 := Nat.floor_le (show 0 ≤ 2 * (p 1 - y) by linarith)
      have b2 := Nat.lt_floor_add_one (2 * (p 1 - y))
      have b3 := Nat.floor_le (show 0 ≤ 2 * (q 1 - y) by linarith)
      have b4 := Nat.lt_floor_add_one (2 * (q 1 - y))
      rw [e1] at a1 a2
      rw [e2] at b1 b2
      refine hs.eq_of_dist_lt hp hq (dist_lt_one ?_)
      have k1 : (p 0 - q 0) ^ 2 ≤ 1 / 4 := by nlinarith
      have k2 : (p 1 - q 1) ^ 2 ≤ 1 / 4 := by nlinarith
      linarith
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at h1
  have h2 : (F.card : ℝ) ≤ ((⌊2 * a⌋₊ : ℝ) + 1) * ((⌊2 * c⌋₊ : ℝ) + 1) := by exact_mod_cast h1
  have f1 := Nat.floor_le (show 0 ≤ 2 * a by linarith)
  have f2 := Nat.floor_le (show 0 ≤ 2 * c by linarith)
  refine h2.trans ?_
  gcongr

end

end E99Hoop.Floor
