module

public import E99Hoop.Zigzag.GeomCount

@[expose] public section

/-!
# Copies of pieces along the sides of a line (Lean push HZIG, helper E)

The shared lemma for the flat wall and for the sawtooth. `κ` is a finite set of kinds of sides; the side of kind `q` in the period `i ∈ ℤ` starts at `c i q`, has the direction
`(K q).φ` and the length `a q`. `Sides` lists what is asked of the height `g`: on the region of a side (positions `m` to `a - m`, levels up to `4k + R + 3`) it is the level over the
side, these regions are disjoint, and where `|g| ≤ 3/2` one is within 2 of a side.

Each side gets copies of its piece in slots of length `ℓ + 2R + 10`. `slot_of_near`: the rectangle of a copy, enlarged by 3, stays in its slot, so the copies don't meet (`near_unique`).
`unc_cover`: an uncovered point is in the bad set of a copy, in one of the two frames at its lateral sides, in the gap between two rectangles, or at an end of a side.

* `Sides.eRim_le`: `eRim τ ≤ (Σ_q a_q (A_q + 48 k_q)/ℓ_q + const) / M`, the constant free of `M` and `a`.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Zigzag

namespace Ge

noncomputable section

/-- A piece with its numbers. -/
structure Kind where
  φ : ℝ
  ℓ : ℝ
  k : ℝ
  R : ℝ
  A : ℝ
  V : Finset ℝ²
  G : ℝ² → Prop

/-- What is asked of a piece. The points of `V` stay 2 below the edge of the rectangle: without this the count is false (`GeomFalse.lean`). -/
structure Kind.Ok (K : Kind) (τ : ℝ) (P₀ P₁ : Set ℝ²) : Prop where
  piece : Piece τ P₀ P₁ K.φ K.ℓ K.k K.R K.A K.V K.G
  low : ∀ p ∈ K.V, |lvl 0 K.φ p| ≤ 4 * K.k - 2
  hℓ : 1 ≤ K.ℓ
  hR : 0 ≤ K.R
  hk : K.R + 10 ≤ K.k
  hA : 0 ≤ K.A

/-- The length of a slot. -/
def Kind.p (K : Kind) : ℝ := K.ℓ + 2 * K.R + 10

/-- The number of slots on a side of length `a` with margins `m`. -/
def Kind.J (K : Kind) (a m : ℝ) : ℕ := ⌊(a - 2 * m) / K.p⌋₊

variable {κ : Type} [Fintype κ]

/-- The region of a side. -/
def reg (K : κ → Kind) (a : κ → ℝ) (c : ℤ → κ → ℝ²) (m : ℝ) (i : ℤ) (q : κ) : Set ℝ² :=
  {z | (m ≤ pos (c i q) (K q).φ z ∧ pos (c i q) (K q).φ z ≤ a q - m) ∧ |lvl (c i q) (K q).φ z| ≤ 4 * (K q).k + (K q).R + 3}

/-- A periodic line made of sides, and the height `g` over it. -/
structure Sides (g : ℝ² → ℝ) (K : κ → Kind) (a : κ → ℝ) (c : ℤ → κ → ℝ²) (m M E D : ℝ) : Prop where
  lip : ∀ p q, |g p - g q| ≤ dist p q
  top : ∀ p : ℝ², -2 ≤ p 1 → 1 / 2 ≤ g p
  bot : ∀ p : ℝ², p 1 ≤ -D → g p ≤ -(1 / 2)
  D_ge : 3 ≤ D
  hm : 0 ≤ m
  ha : ∀ q, 0 ≤ a q
  hM : 0 < M
  hE : 0 ≤ E
  lev : ∀ i q, ∀ z ∈ reg K a c m i q, g z = lvl (c i q) (K q).φ z
  disj : ∀ i q i' q' z, z ∈ reg K a c m i q → z ∈ reg K a c m i' q' → i = i' ∧ q = q'
  dep : ∀ i q, ∀ z ∈ reg K a c m i q, -(D - 2) ≤ z 1 ∧ z 1 ≤ -3
  cov : ∀ z, |g z| ≤ 3 / 2 → ∃ i q, (-m ≤ pos (c i q) (K q).φ z ∧ pos (c i q) (K q).φ z ≤ a q + m) ∧ |lvl (c i q) (K q).φ z| ≤ 2
  per : ∀ i q, |c i q 0 - i * M| ≤ E

/-- The places of the copies. -/
def Placed (K : κ → Kind) (c : ℤ → κ → ℝ²) (m : ℝ) (v : ℤ → κ → ℕ → ℝ²) : Prop :=
  ∀ i q j, dist (v i q j) (c i q + (m + (j + 1 / 2) * (K q).p) • e (K q).φ) ≤ (K q).R ∧ (K q).G (v i q j)

/-- In the rectangle of the copy, enlarged by 3. -/
def Near (K : κ → Kind) (v : ℤ → κ → ℕ → ℝ²) (i : ℤ) (q : κ) (j : ℕ) (x : ℝ²) : Prop :=
  |pos (v i q j) (K q).φ x| ≤ (K q).ℓ / 2 + 3 ∧ |lvl (v i q j) (K q).φ x| ≤ 4 * (K q).k + 3

/-- The copies of one period. -/
def cop (K : κ → Kind) (a : κ → ℝ) (m : ℝ) (v : ℤ → κ → ℕ → ℝ²) (i : ℤ) : Finset ℝ² :=
  open Classical in Finset.univ.biUnion fun q => (Finset.range ((K q).J (a q) m)).biUnion fun j => (K q).V.image fun x => x + v i q j

/-- All copies. -/
def allW (K : κ → Kind) (a : κ → ℝ) (m : ℝ) (v : ℤ → κ → ℕ → ℝ²) : Set ℝ² := {x | ∃ i, x ∈ cop K a m v i}

variable {τ : ℝ} {P₀ P₁ : Set ℝ²} {g : ℝ² → ℝ} {K : κ → Kind} {a : κ → ℝ} {c : ℤ → κ → ℝ²} {m M E D : ℝ} {v : ℤ → κ → ℕ → ℝ²}

theorem mem_cop {i : ℤ} {x : ℝ²} : x ∈ cop K a m v i ↔ ∃ q, ∃ j < (K q).J (a q) m, ∃ y ∈ (K q).V, y + v i q j = x := by
  simp only [cop, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range, Finset.mem_image]

theorem Kind.Ok.p_pos {K : Kind} (h : K.Ok τ P₀ P₁) : 0 < K.p := by
  have := h.hℓ; have := h.hR; unfold Kind.p; linarith

/-- The slots fit on the side. -/
theorem J_le {K : Kind} (h : K.Ok τ P₀ P₁) {a m : ℝ} {j : ℕ} (hj : j < K.J a m) : (j + 1) * K.p ≤ a - 2 * m := by
  have h1 : 0 < ⌊(a - 2 * m) / K.p⌋₊ := (Nat.zero_le j).trans_lt hj
  have h2 := Nat.floor_le (Nat.pos_of_floor_pos h1).le
  have h3 : ((j : ℝ) + 1) ≤ (K.J a m : ℝ) := by exact_mod_cast hj
  rw [← le_div_iff₀ h.p_pos]
  exact h3.trans h2

theorem placed_pos (h : Placed K c m v) (i : ℤ) (q : κ) (j : ℕ) :
    |pos (c i q) (K q).φ (v i q j) - (m + (j + 1 / 2) * (K q).p)| ≤ (K q).R ∧ |lvl (c i q) (K q).φ (v i q j)| ≤ (K q).R := by
  set s := m + (j + 1 / 2) * (K q).p with hs
  have e1 : pos (c i q) (K q).φ (c i q + s • e (K q).φ) = s := by
    rw [pos, add_sub_cancel_left, real_inner_smul_left, inner_e_e, sub_self, Real.cos_zero, mul_one]
  have e2 : lvl (c i q) (K q).φ (c i q + s • e (K q).φ) = 0 := by
    rw [lvl, add_sub_cancel_left, real_inner_smul_left, inner_e_e, sub_add_cancel_left, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  have h1 := (Price.abs_pos_sub_le (c i q) (K q).φ (v i q j) (c i q + s • e (K q).φ)).trans (h i q j).1
  have h2 := (Price.abs_lvl_sub_le (c i q) (K q).φ (v i q j) (c i q + s • e (K q).φ)).trans (h i q j).1
  rw [e1] at h1
  rw [e2, sub_zero] at h2
  exact ⟨h1, h2⟩

/-- **The enlarged rectangle of a copy stays in its slot.** -/
theorem slot_of_near (hK : ∀ q, (K q).Ok τ P₀ P₁) (h : Placed K c m v) (hm : 0 ≤ m) {i : ℤ} {q : κ} {j : ℕ} (hj : j < (K q).J (a q) m) {x : ℝ²}
    (hx : Near K v i q j x) : x ∈ reg K a c m i q ∧ m + j * (K q).p < pos (c i q) (K q).φ x ∧ pos (c i q) (K q).φ x < m + (j + 1) * (K q).p := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := placed_pos h i q j
  have h5 := J_le (hK q) hj
  have p0 := (hK q).p_pos
  have hp : (K q).p = (K q).ℓ + 2 * (K q).R + 10 := rfl
  have j0 : 0 ≤ (j : ℝ) * (K q).p := mul_nonneg (Nat.cast_nonneg j) p0.le
  rw [pos_shift _ (c i q), abs_le] at h1
  rw [lvl_shift _ (c i q), abs_le] at h2
  rw [abs_le] at h3 h4
  have e1 : ((j : ℝ) + 1 / 2) * (K q).p = j * (K q).p + (K q).p / 2 := by ring
  have e2 : ((j : ℝ) + 1) * (K q).p = j * (K q).p + (K q).p := by ring
  rw [e1] at h3
  rw [e2] at h5 ⊢
  have a1 : m + j * (K q).p < pos (c i q) (K q).φ x := by linarith [h1.1, h3.1]
  have a2 : pos (c i q) (K q).φ x < m + (j * (K q).p + (K q).p) := by linarith [h1.2, h3.2]
  exact ⟨⟨⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith [h2.1, h4.1], by linarith [h2.2, h4.2]⟩⟩, a1, a2⟩

/-- **The enlarged rectangles of two copies are disjoint.** -/
theorem near_unique (hK : ∀ q, (K q).Ok τ P₀ P₁) (h : Placed K c m v) (hS : Sides g K a c m M E D) {i i' : ℤ} {q q' : κ} {j j' : ℕ}
    (hj : j < (K q).J (a q) m) (hj' : j' < (K q').J (a q') m) {x : ℝ²} (hx : Near K v i q j x) (hx' : Near K v i' q' j' x) : i = i' ∧ q = q' ∧ j = j' := by
  obtain ⟨a1, a2, a3⟩ := slot_of_near hK h hS.hm hj hx
  obtain ⟨b1, b2, b3⟩ := slot_of_near hK h hS.hm hj' hx'
  obtain ⟨rfl, rfl⟩ := hS.disj i q i' q' x a1 b1
  have p0 := (hK q).p_pos
  have c1 : (j : ℝ) < j' + 1 := lt_of_mul_lt_mul_right (by linarith) p0.le
  have c2 : (j' : ℝ) < j + 1 := lt_of_mul_lt_mul_right (by linarith) p0.le
  have c3 : j < j' + 1 := by exact_mod_cast c1
  have c4 : j' < j + 1 := by exact_mod_cast c2
  exact ⟨rfl, rfl, by omega⟩

/-- A point of a copy lies in its rectangle, at least 2 below the upper edge. -/
theorem copy_mem (hK : ∀ q, (K q).Ok τ P₀ P₁) (i : ℤ) (q : κ) (j : ℕ) {y : ℝ²} (hy : y ∈ (K q).V) :
    |pos (v i q j) (K q).φ (y + v i q j)| ≤ (K q).ℓ / 2 ∧ |lvl (v i q j) (K q).φ (y + v i q j)| ≤ 4 * (K q).k - 2 := by
  rw [pos_add_self, lvl_add_self]
  exact ⟨((hK q).piece.mem y hy).1, (hK q).low y hy⟩

/-- Points at distance ≤ 3 from a point of a copy are near the copy. -/
theorem near_of_dist (hK : ∀ q, (K q).Ok τ P₀ P₁) {i : ℤ} {q : κ} {j : ℕ} {y x : ℝ²} (hy : y ∈ (K q).V) (hx : dist x (y + v i q j) ≤ 3) : Near K v i q j x := by
  obtain ⟨h1, h2⟩ := copy_mem (v := v) hK i q j hy
  have h3 := (Price.abs_pos_sub_le (v i q j) (K q).φ x (y + v i q j)).trans hx
  have h4 := (Price.abs_lvl_sub_le (v i q j) (K q).φ x (y + v i q j)).trans hx
  rw [abs_le] at h1 h2 h3 h4
  exact ⟨abs_le.2 ⟨by linarith [h1.1, h3.1], by linarith [h1.2, h3.2]⟩, abs_le.2 ⟨by linarith [h2.1, h4.1], by linarith [h2.2, h4.2]⟩⟩

/-- **The construction applies.** -/
theorem sawData (hK : ∀ q, (K q).Ok τ P₀ P₁) (h : Placed K c m v) (hS : Sides g K a c m M E D) : SawData g (allW K a m v) D := by
  have key : ∀ x ∈ allW K a m v, -(D - 2) ≤ x 1 ∧ x 1 ≤ -3 := by
    rintro x ⟨i, hx⟩
    obtain ⟨q, j, hj, y, hy, rfl⟩ := mem_cop.1 hx
    exact hS.dep i q _ (slot_of_near hK h hS.hm hj (near_of_dist hK hy (by rw [dist_self]; norm_num))).1
  refine ⟨hS.lip, hS.top, hS.bot, ?_, fun x hx => (key x hx).2, fun x hx => (key x hx).1, hS.D_ge⟩
  rintro x ⟨i, hx⟩ x' ⟨i', hx'⟩ hne
  obtain ⟨q, j, hj, y, hy, rfl⟩ := mem_cop.1 hx
  obtain ⟨q', j', hj', y', hy', rfl⟩ := mem_cop.1 hx'
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨rfl, rfl, rfl⟩ := near_unique hK h hS hj hj' (near_of_dist hK hy (by rw [dist_self]; norm_num)) (near_of_dist hK hy' (by linarith))
  rw [dist_add_right] at hlt
  exact hne (by rw [(hK q).piece.sep.eq_of_dist_lt hy hy' hlt])

/-- An uncovered point of the rectangle of a copy is in its bad set. -/
theorem mem_badSet (hP : ∀ z ∈ P₀, |z 1| ≤ √3 / 2) (h0 : Exchange.Tile 0 P₀) (h1 : Exchange.Tile τ P₁) (hK : ∀ q, (K q).Ok τ P₀ P₁) (h : Placed K c m v)
    (hS : Sides g K a c m M E D) {i : ℤ} {q : κ} {j : ℕ} (hj : j < (K q).J (a q) m) {z : ℝ²} (hz : z ∈ unc τ P₀ P₁ g (allW K a m v))
    (hz1 : |pos (v i q j) (K q).φ z| ≤ (K q).ℓ / 2) (hz2 : |lvl (v i q j) (K q).φ z| ≤ 4 * (K q).k) :
    z ∈ badSet τ P₀ P₁ (K q).φ (K q).ℓ (K q).k (K q).V (v i q j) := by
  obtain ⟨hz0, hzP, hzQ⟩ := hz
  have hk := (hK q).hk
  -- a site whose tile holds `z` is near this copy, so far from the others
  have site : ∀ p : ℝ², ‖z - p‖ ≤ 1 → (∀ w ∈ (K q).V, 1 ≤ dist p (w + v i q j)) →
      (∀ w ∈ allW K a m v, 1 ≤ dist p w) ∧ |g p - lvl (v i q j) (K q).φ p| ≤ (K q).R := by
    intro p hp hfar
    rw [← dist_eq_norm, dist_comm] at hp
    have np : Near K v i q j p := by
      have h3 := (Price.abs_pos_sub_le (v i q j) (K q).φ p z).trans hp
      have h4 := (Price.abs_lvl_sub_le (v i q j) (K q).φ p z).trans hp
      rw [abs_le] at hz1 hz2 h3 h4
      exact ⟨abs_le.2 ⟨by linarith [hz1.1, h3.1], by linarith [hz1.2, h3.2]⟩, abs_le.2 ⟨by linarith [hz2.1, h4.1], by linarith [hz2.2, h4.2]⟩⟩
    refine ⟨?_, ?_⟩
    · rintro w ⟨i', hw⟩
      obtain ⟨q', j', hj', y, hy, rfl⟩ := mem_cop.1 hw
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨rfl, rfl, rfl⟩ := near_unique hK h hS hj hj' np (near_of_dist hK hy (by linarith))
      exact absurd (hfar y hy) (not_le.2 hlt)
    · rw [hS.lev i q p (slot_of_near hK h hS.hm hj np).1, lvl_shift (v i q j) (c i q), sub_sub_cancel]
      exact (placed_pos h i q j).2
  refine ⟨⟨hz1, abs_le.1 hz2⟩, fun p hp hkp hfar hzp => ?_, fun p hp hkp hfar hzp => ?_⟩
  · obtain ⟨s1, s2⟩ := site p (h0.small _ hzp) hfar
    refine hzP p ⟨hp, ?_, by linarith [(abs_le.1 s2).1], s1⟩ hzp
    by_contra hpos
    have h5 := site_above hp (not_le.1 hpos)
    have h6 := (abs_le.1 (hP _ hzp)).1
    rw [PiLp.sub_apply] at h6
    linarith
  · obtain ⟨s1, s2⟩ := site p (h1.small _ hzp) hfar
    exact hzQ p ⟨hp, by linarith [(abs_le.1 s2).2], s1⟩ hzp

/-- What one slot costs: the bad set, two frames and two gaps. -/
def slotSet (τ : ℝ) (P₀ P₁ : Set ℝ²) (K : κ → Kind) (c : ℤ → κ → ℝ²) (m : ℝ) (v : ℤ → κ → ℕ → ℝ²) (i : ℤ) (q : κ) (j : ℕ) : Set ℝ² :=
  badSet τ P₀ P₁ (K q).φ (K q).ℓ (K q).k (K q).V (v i q j) ∪
    ((bx (v i q j) (K q).φ (-((K q).ℓ / 2) - 2) (-((K q).ℓ / 2)) (-(4 * (K q).k)) (4 * (K q).k) ∪
      bx (v i q j) (K q).φ ((K q).ℓ / 2) ((K q).ℓ / 2 + 2) (-(4 * (K q).k)) (4 * (K q).k)) ∪
    (bx (c i q) (K q).φ (m + j * (K q).p) (m + j * (K q).p + (2 * (K q).R + 5)) (-2) 2 ∪
      bx (c i q) (K q).φ (m + (j + 1) * (K q).p - (2 * (K q).R + 5)) (m + (j + 1) * (K q).p) (-2) 2))

/-- What the two ends of a side cost. -/
def endSet (K : κ → Kind) (a : κ → ℝ) (c : ℤ → κ → ℝ²) (m : ℝ) (i : ℤ) (q : κ) : Set ℝ² :=
  bx (c i q) (K q).φ (-m) m (-2) 2 ∪ bx (c i q) (K q).φ (m + (K q).J (a q) m * (K q).p) (a q + m) (-2) 2

/-- All that one period costs. -/
def perSet (τ : ℝ) (P₀ P₁ : Set ℝ²) (K : κ → Kind) (a : κ → ℝ) (c : ℤ → κ → ℝ²) (m : ℝ) (v : ℤ → κ → ℕ → ℝ²) (i : ℤ) : Set ℝ² :=
  ⋃ q ∈ (Finset.univ : Finset κ), ((⋃ j ∈ Finset.range ((K q).J (a q) m), slotSet τ P₀ P₁ K c m v i q j) ∪ endSet K a c m i q)

/-- **Every uncovered point is paid for by some period.** -/
theorem unc_cover (hP : ∀ z ∈ P₀, |z 1| ≤ √3 / 2) (h0 : Exchange.Tile 0 P₀) (h1 : Exchange.Tile τ P₁) (hK : ∀ q, (K q).Ok τ P₀ P₁) (h : Placed K c m v)
    (hS : Sides g K a c m M E D) {z : ℝ²} (hz : z ∈ unc τ P₀ P₁ g (allW K a m v)) : ∃ i, z ∈ perSet τ P₀ P₁ K a c m v i := by
  have inSlot : ∀ i q, ∀ j < (K q).J (a q) m, z ∈ slotSet τ P₀ P₁ K c m v i q j → ∃ i, z ∈ perSet τ P₀ P₁ K a c m v i := fun i q j hj hzs =>
    ⟨i, Set.mem_iUnion₂.2 ⟨q, Finset.mem_univ q, Or.inl (Set.mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, hzs⟩)⟩⟩
  -- near a point of a copy
  have close : ∀ w ∈ allW K a m v, dist z w ≤ 2 → ∃ i, z ∈ perSet τ P₀ P₁ K a c m v i := by
    rintro w ⟨i, hw⟩ hd
    obtain ⟨q, j, hj, y, hy, rfl⟩ := mem_cop.1 hw
    obtain ⟨c1, c2⟩ := copy_mem (v := v) hK i q j hy
    have h3 := (Price.abs_pos_sub_le (v i q j) (K q).φ z _).trans hd
    have h4 := (Price.abs_lvl_sub_le (v i q j) (K q).φ z _).trans hd
    rw [abs_le] at c1 c2 h3 h4
    have l1 : -(4 * (K q).k) ≤ lvl (v i q j) (K q).φ z := by linarith [c2.1, h4.1]
    have l2 : lvl (v i q j) (K q).φ z ≤ 4 * (K q).k := by linarith [c2.2, h4.2]
    refine inSlot i q j hj ?_
    by_cases a1 : pos (v i q j) (K q).φ z < -((K q).ℓ / 2)
    · exact Or.inr (Or.inl (Or.inl ⟨⟨by linarith [c1.1, h3.1], a1.le⟩, l1, l2⟩))
    by_cases a2 : (K q).ℓ / 2 < pos (v i q j) (K q).φ z
    · exact Or.inr (Or.inl (Or.inr ⟨⟨a2.le, by linarith [c1.2, h3.2]⟩, l1, l2⟩))
    exact Or.inl (mem_badSet hP h0 h1 hK h hS hj hz (abs_le.2 ⟨not_lt.1 a1, not_lt.1 a2⟩) (abs_le.2 ⟨l1, l2⟩))
  obtain ⟨hz0, hzP, hzQ⟩ := id hz
  obtain ⟨p, hp, hzp⟩ := h0.cover 0 z
  obtain ⟨p', hp', hzp'⟩ := h1.cover 0 z
  have d1 : dist z p ≤ 1 := by rw [dist_eq_norm]; exact h0.small _ hzp
  have d2 : dist z p' ≤ 1 := by rw [dist_eq_norm]; exact h1.small _ hzp'
  by_cases f1 : ∃ w ∈ allW K a m v, dist p w < 1
  · obtain ⟨w, hw, hd⟩ := f1
    exact close w hw (by linarith [dist_triangle z p w])
  by_cases f2 : ∃ w ∈ allW K a m v, dist p' w < 1
  · obtain ⟨w, hw, hd⟩ := f2
    exact close w hw (by linarith [dist_triangle z p' w])
  push Not at f1 f2
  -- both sites are free, so `z` is near the line
  have g1 : g p < 1 / 2 := by
    by_contra hge
    refine hzP p ⟨hp, ?_, not_lt.1 hge, f1⟩ hzp
    by_contra hpos
    have h5 := site_above hp (not_le.1 hpos)
    have h6 := (abs_le.1 (hP _ hzp)).1
    rw [PiLp.sub_apply] at h6
    linarith
  have g2 : -(1 / 2) < g p' := by
    by_contra hge
    exact hzQ p' ⟨hp', not_lt.1 hge, f2⟩ hzp'
  have g3 := abs_le.1 ((hS.lip z p).trans d1)
  have g4 := abs_le.1 ((hS.lip z p').trans d2)
  obtain ⟨i, q, ⟨b1, b2⟩, b3⟩ := hS.cov z (abs_le.2 ⟨by linarith [g4.1], by linarith [g3.2]⟩)
  have b4 := abs_le.1 b3
  have p0 := (hK q).p_pos
  have inEnd : z ∈ endSet K a c m i q → ∃ i, z ∈ perSet τ P₀ P₁ K a c m v i := fun hzs =>
    ⟨i, Set.mem_iUnion₂.2 ⟨q, Finset.mem_univ q, Or.inr hzs⟩⟩
  set x := pos (c i q) (K q).φ z with hx
  by_cases e1 : x ≤ m
  · exact inEnd (Or.inl ⟨⟨b1, e1⟩, b4⟩)
  by_cases e2 : m + (K q).J (a q) m * (K q).p ≤ x
  · exact inEnd (Or.inr ⟨⟨e2, b2⟩, b4⟩)
  rw [not_le] at e1 e2
  set j := ⌊(x - m) / (K q).p⌋₊ with hjdef
  have j1 : j * (K q).p ≤ x - m := by
    rw [← le_div_iff₀ p0]
    exact Nat.floor_le (div_nonneg (by linarith) p0.le)
  have j2 : x - m < (j + 1) * (K q).p := by
    rw [← div_lt_iff₀ p0]
    exact Nat.lt_floor_add_one _
  have hj : j < (K q).J (a q) m := by
    have : (j : ℝ) < (K q).J (a q) m := lt_of_mul_lt_mul_right (by linarith) p0.le
    exact_mod_cast this
  refine inSlot i q j hj ?_
  obtain ⟨c1, c2⟩ := placed_pos h i q j
  have hp : (K q).p = (K q).ℓ + 2 * (K q).R + 10 := rfl
  have t1 : ((j : ℝ) + 1 / 2) * (K q).p = j * (K q).p + (K q).p / 2 := by ring
  have t2 : ((j : ℝ) + 1) * (K q).p = j * (K q).p + (K q).p := by ring
  have hk := (hK q).hk
  have hR := (hK q).hR
  rw [t1, abs_le] at c1
  rw [t2] at j2
  rw [abs_le] at c2
  by_cases a1 : pos (v i q j) (K q).φ z < -((K q).ℓ / 2)
  · refine Or.inr (Or.inr (Or.inl ⟨⟨by linarith, ?_⟩, b4⟩))
    rw [pos_shift _ (c i q)] at a1
    linarith [c1.2]
  by_cases a2 : (K q).ℓ / 2 < pos (v i q j) (K q).φ z
  · refine Or.inr (Or.inr (Or.inr ⟨⟨?_, by rw [t2]; linarith⟩, b4⟩))
    rw [pos_shift _ (c i q)] at a2
    rw [t2]
    linarith [c1.1]
  refine Or.inl (mem_badSet hP h0 h1 hK h hS hj hz (abs_le.2 ⟨not_lt.1 a1, not_lt.1 a2⟩) ?_)
  rw [lvl_shift _ (c i q), abs_le]
  constructor <;> linarith [b4.1, b4.2, c2.1, c2.2]

/- ### Areas -/

theorem volume_slotSet_le (hK : ∀ q, (K q).Ok τ P₀ P₁) (h : Placed K c m v) (i : ℤ) (q : κ) (j : ℕ) :
    volume (slotSet τ P₀ P₁ K c m v i q j) ≤ ENNReal.ofReal (√3 / 2 * (K q).V.card + (K q).A + 48 * (K q).k) := by
  have hk := (hK q).hk
  have hR := (hK q).hR
  have hℓ := (hK q).hℓ
  have hA := (hK q).hA
  have b0 : volume (badSet τ P₀ P₁ (K q).φ (K q).ℓ (K q).k (K q).V (v i q j)) ≤ ENNReal.ofReal (√3 / 2 * (K q).V.card + (K q).A) := by
    have fin : volume (badSet τ P₀ P₁ (K q).φ (K q).ℓ (K q).k (K q).V (v i q j)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono fun z hz => hz.1)
      rw [slab_eq, vol_bx _ _ (by linarith) (by linarith)]
      exact ENNReal.ofReal_ne_top
    exact (ENNReal.le_ofReal_iff_toReal_le fin (by positivity)).2 ((hK q).piece.bad _ (h i q j).2)
  have b1 := vol_bx (v i q j) (K q).φ (a := -((K q).ℓ / 2) - 2) (b := -((K q).ℓ / 2)) (c := -(4 * (K q).k)) (d := 4 * (K q).k) (by linarith) (by linarith)
  have b2 := vol_bx (v i q j) (K q).φ (a := (K q).ℓ / 2) (b := (K q).ℓ / 2 + 2) (c := -(4 * (K q).k)) (d := 4 * (K q).k) (by linarith) (by linarith)
  have b3 := vol_bx (c i q) (K q).φ (a := m + j * (K q).p) (b := m + j * (K q).p + (2 * (K q).R + 5)) (c := -2) (d := 2) (by linarith) (by norm_num)
  have b4 := vol_bx (c i q) (K q).φ (a := m + (j + 1) * (K q).p - (2 * (K q).R + 5)) (b := m + (j + 1) * (K q).p) (c := -2) (d := 2) (by linarith)
    (by norm_num)
  refine (measure_union_le _ _).trans ((add_le_add b0 ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add b1.le b2.le))
    ((measure_union_le _ _).trans (add_le_add b3.le b4.le))))).trans ?_)
  rw [← ENNReal.ofReal_add (by nlinarith) (by nlinarith), ← ENNReal.ofReal_add (by nlinarith) (by nlinarith), ← ENNReal.ofReal_add (by nlinarith) (by nlinarith),
    ← ENNReal.ofReal_add (by positivity) (by nlinarith)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

theorem J_mul_le (hK : ∀ q, (K q).Ok τ P₀ P₁) (hS : Sides g K a c m M E D) (q : κ) :
    (K q).J (a q) m * (K q).p ≤ a q ∧ a q - 2 * m < (K q).J (a q) m * (K q).p + (K q).p := by
  have p0 := (hK q).p_pos
  have hm := hS.hm
  constructor
  · rcases Nat.eq_zero_or_pos ((K q).J (a q) m) with h | h
    · rw [h, Nat.cast_zero, zero_mul]; exact hS.ha q
    · have h1 := J_le (hK q) (a := a q) (m := m) (j := (K q).J (a q) m - 1) (by omega)
      rw [Nat.cast_sub h, Nat.cast_one, sub_add_cancel] at h1
      linarith
  · have h1 := Nat.lt_floor_add_one ((a q - 2 * m) / (K q).p)
    rw [div_lt_iff₀ p0, add_mul, one_mul] at h1
    exact h1

theorem volume_endSet_le (hK : ∀ q, (K q).Ok τ P₀ P₁) (hS : Sides g K a c m M E D) (i : ℤ) (q : κ) :
    volume (endSet K a c m i q) ≤ ENNReal.ofReal (4 * (4 * m + (K q).p)) := by
  have hm := hS.hm
  obtain ⟨j1, j2⟩ := J_mul_le hK hS q
  have b1 := vol_bx (c i q) (K q).φ (a := -m) (b := m) (c := -2) (d := 2) (by linarith) (by norm_num)
  have b2 := vol_bx (c i q) (K q).φ (a := m + (K q).J (a q) m * (K q).p) (b := a q + m) (c := -2) (d := 2) (by linarith) (by norm_num)
  refine (measure_union_le _ _).trans ((add_le_add b1.le b2.le).trans ?_)
  rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The number of points of a period. -/
theorem card_cop (hK : ∀ q, (K q).Ok τ P₀ P₁) (h : Placed K c m v) (hS : Sides g K a c m M E D) (i : ℤ) :
    (cop K a m v i).card = ∑ q, (K q).J (a q) m * (K q).V.card := by
  classical
  have nr : ∀ {q : κ} {j : ℕ} {x : ℝ²}, x ∈ (K q).V.image (fun y => y + v i q j) → Near K v i q j x := fun hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact near_of_dist hK hy (by rw [dist_self]; norm_num)
  unfold cop
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl fun j _ => Finset.card_image_of_injective _ (add_left_injective (v i q j)), Finset.sum_const, Finset.card_range, smul_eq_mul]
    · intro j hj j' hj' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      exact hne (near_unique hK h hS (Finset.mem_range.1 hj) (Finset.mem_range.1 hj') (nr hx) (nr hx')).2.2
  · intro q _ q' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨j', hj', hx'⟩ := Finset.mem_biUnion.1 hx'
    exact hne (near_unique hK h hS (Finset.mem_range.1 hj) (Finset.mem_range.1 hj') (nr hx) (nr hx')).2.1

/-- **The shared lemma**: a wall with copies of pieces along its sides costs what the pieces cost, up to a constant for each period. -/
theorem Sides.eRim_le (hS : Sides g K a c m M E D) (h0 : Exchange.Tile 0 P₀) (hP : ∀ z ∈ P₀, |z 1| ≤ √3 / 2) (h1 : Exchange.Tile τ P₁)
    (hK : ∀ q, (K q).Ok τ P₀ P₁) :
    eRim τ ≤ (∑ q, (a q * (((K q).A + 48 * (K q).k) / (K q).ℓ) + 4 * (4 * m + (K q).p))) / M := by
  classical
  have hv : ∃ v, Placed K c m v := by
    choose v hv using fun (i : ℤ) (q : κ) (j : ℕ) => (hK q).piece.near (c i q + (m + (j + 1 / 2) * (K q).p) • e (K q).φ)
    exact ⟨v, hv⟩
  obtain ⟨v, h⟩ := hv
  have hm := hS.hm
  have kpos : ∀ q, 0 < (K q).k := fun q => by linarith [(hK q).hk, (hK q).hR]
  set F : κ → ℝ := fun q => E + (a q + m + (4 * (K q).k + (K q).R + 3)) with hF
  have F0 : ∀ q, 0 ≤ F q := fun q => by
    have := kpos q; have := (hK q).hR; have := hS.ha q; have := hS.hE
    simp only [hF]; linarith
  -- everything of a period is near it
  have wide : ∀ i q, ∀ z : ℝ², -m ≤ pos (c i q) (K q).φ z → pos (c i q) (K q).φ z ≤ a q + m → |lvl (c i q) (K q).φ z| ≤ 4 * (K q).k + (K q).R + 3 →
      |z 0 - i * M| ≤ ∑ q, F q := by
    intro i q z b1 b2 b3
    refine le_trans ?_ (Finset.single_le_sum (fun q _ => F0 q) (Finset.mem_univ q))
    have b4 := Price.dist_le_pos_lvl (c i q) (K q).φ z (c i q)
    have e1 : pos (c i q) (K q).φ (c i q) = 0 := by rw [pos, sub_self, inner_zero_left]
    have e2 : lvl (c i q) (K q).φ (c i q) = 0 := by rw [lvl, sub_self, inner_zero_left]
    rw [e1, e2, sub_zero, sub_zero] at b4
    have b5 : |pos (c i q) (K q).φ z| ≤ a q + m := abs_le.2 ⟨by linarith [hS.ha q], b2⟩
    have b6 := (LatK.abs_coord_le (z - c i q)).1
    rw [PiLp.sub_apply, ← dist_eq_norm] at b6
    have b7 := abs_add_le (z 0 - c i q 0) (c i q 0 - i * M)
    rw [sub_add_sub_cancel] at b7
    have b8 := hS.per i q
    simp only [hF]
    linarith
  have wideR : ∀ i q, ∀ z ∈ reg K a c m i q, |z 0 - i * M| ≤ ∑ q, F q := fun i q z hz => wide i q z (by linarith [hz.1.1]) (by linarith [hz.1.2]) hz.2
  have hnear : ∀ i, ∀ x ∈ cop K a m v i, ∃ q, ∃ j < (K q).J (a q) m, Near K v i q j x := fun i x hx => by
    obtain ⟨q, j, hj, y, hy, rfl⟩ := mem_cop.1 hx
    exact ⟨q, j, hj, near_of_dist hK hy (by rw [dist_self]; norm_num)⟩
  set B : ℝ := ∑ q, ((K q).J (a q) m * ((K q).A + 48 * (K q).k) + 4 * (4 * m + (K q).p)) with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun q _ => by
    have := (hK q).hA; have := kpos q; have := (hK q).p_pos
    positivity
  have main := eRim_le_of_periods h0 hP h1 (sawData hK h hS) (M := M) (E := ∑ q, F q) (B := B) (n := ∑ q, (K q).J (a q) m * (K q).V.card) hS.hM
    (Finset.sum_nonneg fun q _ => F0 q) hB0 (perSet τ P₀ P₁ K a c m v) (cop K a m v) (fun i x hx => ⟨i, hx⟩) (card_cop hK h hS) ?_ ?_
    (fun z hz => unc_cover hP h0 h1 hK h hS hz) ?_ ?_
  · refine main.trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun q _ => add_le_add ?_ le_rfl) hS.hM.le)
    have hℓ := (hK q).hℓ
    have hA := (hK q).hA
    have hR := (hK q).hR
    have k0 := kpos q
    have j1 := (J_mul_le hK hS q).1
    have j2 : (K q).J (a q) m * (K q).ℓ ≤ a q := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) j1
      unfold Kind.p; linarith
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_right j2 (show 0 ≤ (K q).A + 48 * (K q).k by positivity)
    linarith
  · intro i i' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨q, j, hj, hn⟩ := hnear i x hx
    obtain ⟨q', j', hj', hn'⟩ := hnear i' x hx'
    exact hne (near_unique hK h hS hj hj' hn hn').1
  · intro i x hx
    obtain ⟨q, j, hj, hn⟩ := hnear i x hx
    exact wideR i q x (slot_of_near hK h hm hj hn).1
  · intro i z hz
    obtain ⟨q, -, hz⟩ := Set.mem_iUnion₂.1 hz
    have k0 := kpos q
    have hR := (hK q).hR
    have p0 := (hK q).p_pos
    have hℓ := (hK q).hℓ
    have hp : (K q).p = (K q).ℓ + 2 * (K q).R + 10 := rfl
    have ha := hS.ha q
    have lv2 : ∀ {t : ℝ}, -2 ≤ t ∧ t ≤ 2 → |t| ≤ 4 * (K q).k + (K q).R + 3 := fun ht => abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rcases hz with hz | hz | hz
    · obtain ⟨j, hj, hz⟩ := Set.mem_iUnion₂.1 hz
      have hj := Finset.mem_range.1 hj
      have hjl := J_le (hK q) hj
      have j0 : 0 ≤ (j : ℝ) * (K q).p := mul_nonneg (Nat.cast_nonneg j) p0.le
      rw [add_mul, one_mul] at hjl
      have nw : Near K v i q j z → |z 0 - i * M| ≤ ∑ q, F q := fun hn => wideR i q z (slot_of_near hK h hm hj hn).1
      rcases hz with hz | (hz | hz) | hz | hz
      · obtain ⟨⟨c1, c2, c3⟩, -⟩ := hz
        exact nw ⟨by change |pos _ _ _| ≤ _ at c1; linarith, abs_le.2 ⟨by change _ ≤ lvl _ _ _ at c2; linarith, by change lvl _ _ _ ≤ _ at c3; linarith⟩⟩
      · obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hz
        exact nw ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
      · obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hz
        exact nw ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
      · obtain ⟨⟨c1, c2⟩, c3⟩ := hz
        exact wide i q z (by linarith) (by linarith) (lv2 c3)
      · obtain ⟨⟨c1, c2⟩, c3⟩ := hz
        rw [add_mul, one_mul] at c1 c2
        exact wide i q z (by linarith) (by linarith) (lv2 c3)
    · obtain ⟨⟨c1, c2⟩, c3⟩ := hz
      exact wide i q z c1 (by linarith) (lv2 c3)
    · obtain ⟨⟨c1, c2⟩, c3⟩ := hz
      have j0 : 0 ≤ ((K q).J (a q) m : ℝ) * (K q).p := mul_nonneg (Nat.cast_nonneg _) p0.le
      exact wide i q z (by linarith) c2 (lv2 c3)
  · intro i
    have t0 : ∀ q, 0 ≤ √3 / 2 * (K q).V.card + (K q).A + 48 * (K q).k := fun q => by
      have := (hK q).hA; have := kpos q
      positivity
    have t1 : ∀ q, 0 ≤ 4 * (4 * m + (K q).p) := fun q => by
      have := (hK q).p_pos
      positivity
    have one : ∀ q, volume ((⋃ j ∈ Finset.range ((K q).J (a q) m), slotSet τ P₀ P₁ K c m v i q j) ∪ endSet K a c m i q) ≤
        ENNReal.ofReal ((K q).J (a q) m * (√3 / 2 * (K q).V.card + (K q).A + 48 * (K q).k) + 4 * (4 * m + (K q).p)) := by
      intro q
      rw [ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (t0 q)) (t1 q)]
      refine (measure_union_le _ _).trans (add_le_add ?_ (volume_endSet_le hK hS i q))
      refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ => volume_slotSet_le hK h i q j).trans ?_)
      rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, Finset.card_range]
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun q _ => one q).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (t0 q)) (t1 q)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hB, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    push_cast
    ring

end

end Ge

end Zigzag

end E99Hoop
