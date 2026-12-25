module

public import E99Hoop.Wall.Near30Lat

@[expose] public section

/-!
# Walls near 30°, part 3: rim structures at every height

This takes the place of Lemma X2 (Section 9.1.1). `RimSet P o D`: the set `P` carries the unit row and is, from two above depth `D` on, the lattice at exactly 30° with
the site `o` at depth `D`. `top P D s N` is what lies above depth `D` over a stretch.

* `exists_rimSet`: near-optimal rim structures, with the cost read off from the number of points above one line only (no ramp any more).
* `RimSet.addRow`, `rows`: one more row, or `j` more rows, on top; the lattice below goes down by `√3/2` each time, and the cost stays.
* `heights`: the numbers `j√3/2` come near every real number modulo `1/2`, with bounded `j`.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Near30

noncomputable section

structure RimSet (P : Set ℝ²) (o : ℝ²) (D : ℝ) : Prop where
  sep : Sep P
  neg : ∀ p ∈ P, p 1 ≤ 0
  row : HasRow P
  height : o 1 = -D
  lat : ∀ p : ℝ², p 1 < -D + 2 → (p ∈ P ↔ p ∈ unitLattice (π / 6) o)

/-- The points above depth `D` over a stretch. -/
def top (P : Set ℝ²) (D s N : ℝ) : Set ℝ² := {p ∈ P | s ≤ p 0 ∧ p 0 < s + N ∧ -D < p 1}

theorem top_finite {P : Set ℝ²} (hs : Sep P) (hy : ∀ p ∈ P, p 1 ≤ 0) (D s N : ℝ) : (top P D s N).Finite :=
  (strip_finite hs hy s N D).subset fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.le⟩

/-- The step from one row to the next. -/
def dn : ℝ² := !₂[1 / 2, -(√3 / 2)]

@[simp] theorem dn_zero : dn 0 = 1 / 2 := rfl
@[simp] theorem dn_one : dn 1 = -(√3 / 2) := rfl

/-- One more row on top. -/
def addRow (P : Set ℝ²) : Set ℝ² := {p | (∃ m : ℤ, p = !₂[(m : ℝ), 0]) ∨ p - dn ∈ P}

/-- A point of a set under its own unit row keeps distance 1 from the points of the next row. -/
theorem row_far {P : Set ℝ²} (hs : Sep P) (hy : ∀ p ∈ P, p 1 ≤ 0) (hr : HasRow P) {z : ℝ²} (hz : z ∈ P) (m : ℤ) :
    1 ≤ dist (!₂[(m : ℝ), 0] : ℝ²) (z + dn) := by
  by_contra hlt
  rw [not_le] at hlt
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h30 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have h1 : dist (!₂[(m : ℝ), 0] : ℝ²) (z + dn) ^ 2 < 1 := by
    have := dist_nonneg (x := (!₂[(m : ℝ), 0] : ℝ²)) (y := z + dn)
    nlinarith
  rw [dist_sq_eq] at h1
  simp only [PiLp.add_apply, dn_zero, dn_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
  have hz1 := hy z hz
  have h4 : 0 ≤ √3 * (-z 1) := mul_nonneg h30 (by linarith)
  have a1 : dist z (!₂[((m - 1 : ℤ) : ℝ), 0] : ℝ²) ^ 2 < z 0 - (m - 1) := by
    rw [dist_sq_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast
    nlinarith
  have a2 : dist z (!₂[(m : ℝ), 0] : ℝ²) ^ 2 < m - z 0 := by
    rw [dist_sq_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith
  have b1 := sq_nonneg (dist z (!₂[((m - 1 : ℤ) : ℝ), 0] : ℝ²))
  have b2 := sq_nonneg (dist z (!₂[(m : ℝ), 0] : ℝ²))
  have c1 : z = !₂[((m - 1 : ℤ) : ℝ), 0] := hs.eq_of_dist_lt hz (hr _) (by nlinarith [dist_nonneg (x := z) (y := (!₂[((m - 1 : ℤ) : ℝ), 0] : ℝ²))])
  have c2 : z 0 = m - 1 := by
    rw [c1]
    simp
  rw [c2] at a1
  linarith

theorem RimSet.addRow {P : Set ℝ²} {o : ℝ²} {D : ℝ} (h : RimSet P o D) (hD : 3 ≤ D) : RimSet (addRow P) (o + dn) (D + √3 / 2) := by
  have h30 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have e1 : ∀ p : ℝ², (p - dn) 1 = p 1 + √3 / 2 := fun p => by simp
  refine ⟨?_, ?_, fun m => Or.inl ⟨m, rfl⟩, ?_, ?_⟩
  · rintro p (⟨m, rfl⟩ | hp) q (⟨k, rfl⟩ | hq) hne
    · exact h.sep _ (h.row m) _ (h.row k) hne
    · have := row_far h.sep h.neg h.row hq m
      rwa [sub_add_cancel] at this
    · have := row_far h.sep h.neg h.row hp k
      rwa [sub_add_cancel, dist_comm] at this
    · have := h.sep _ hp _ hq fun h => hne (sub_left_injective h)
      rwa [dist_sub_right] at this
  · rintro p (⟨m, rfl⟩ | hp)
    · simp
    · have := h.neg _ hp
      rw [e1] at this
      linarith
  · rw [PiLp.add_apply, h.height, dn_one]
    ring
  · intro p hp
    have h1 := h.lat (p - dn) (by rw [e1]; linarith)
    have h2 := add_mem_unitLattice_add (θ := π / 6) (o := o) (p := p - dn) dn
    rw [sub_add_cancel] at h2
    rw [h2, ← h1]
    constructor
    · rintro (⟨m, rfl⟩ | hp')
      · simp at hp
        linarith
      · exact hp'
    · exact Or.inr

theorem card_top_addRow {P : Set ℝ²} {o : ℝ²} {D : ℝ} (h : RimSet P o D) (hD : 3 ≤ D) (s : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    ((top P D s N).ncard : ℝ) + (N - 1) ≤ (top (Near30.addRow P) (D + √3 / 2) (s + 1 / 2) N).ncard := by
  have h30 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hf := top_finite h.sep h.neg D s N
  have hf' := top_finite (h.addRow hD).sep (h.addRow hD).neg (D + √3 / 2) (s + 1 / 2) N
  set R : Finset ℤ := Finset.Ico ⌈s + 1 / 2⌉ ⌈s + 1 / 2 + N⌉ with hR
  have hRc : N - 1 ≤ (R.card : ℝ) := by
    have a1 := Int.ceil_lt_add_one (s + 1 / 2)
    have a2 := Int.le_ceil (s + 1 / 2 + N)
    have a3 : ⌈s + 1 / 2⌉ ≤ ⌈s + 1 / 2 + N⌉ := Int.ceil_le_ceil (by linarith)
    have : ((R.card : ℕ) : ℤ) = ⌈s + 1 / 2 + N⌉ - ⌈s + 1 / 2⌉ := by
      rw [hR, Int.card_Ico, Int.toNat_of_nonneg (by linarith)]
    have h2 : (R.card : ℝ) = (⌈s + 1 / 2 + N⌉ : ℝ) - ⌈s + 1 / 2⌉ := by exact_mod_cast this
    rw [h2]
    linarith
  have i1 : Function.Injective fun p : ℝ² => p + dn := fun p q h => add_right_cancel h
  have i2 : Function.Injective fun m : ℤ => (!₂[(m : ℝ), 0] : ℝ²) := by
    intro m k hmk
    have := congrArg (fun p : ℝ² => p 0) hmk
    simpa using this
  have hsub : (fun p : ℝ² => p + dn) '' top P D s N ∪ (fun m : ℤ => (!₂[(m : ℝ), 0] : ℝ²)) '' (R : Set ℤ) ⊆
      top (Near30.addRow P) (D + √3 / 2) (s + 1 / 2) N := by
    rintro _ (⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩ | ⟨m, hm, rfl⟩)
    · refine ⟨Or.inr (by rwa [add_sub_cancel_right]), ?_, ?_, ?_⟩
      · rw [PiLp.add_apply, dn_zero]
        linarith
      · rw [PiLp.add_apply, dn_zero]
        linarith
      · rw [PiLp.add_apply, dn_one]
        linarith
    · rw [hR, Finset.mem_coe, Finset.mem_Ico, Int.ceil_le, Int.lt_ceil] at hm
      refine ⟨Or.inl ⟨m, rfl⟩, ?_, ?_, ?_⟩
      · simpa using hm.1
      · simpa using hm.2
      · simp
        linarith
  have hdis : Disjoint ((fun p : ℝ² => p + dn) '' top P D s N) ((fun m : ℤ => (!₂[(m : ℝ), 0] : ℝ²)) '' (R : Set ℤ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨m, -, hm⟩
    have h1 := congrArg (fun p : ℝ² => p 1) hm
    simp at h1
    have h2 := h.neg p hp.1
    linarith
  have h1 := Set.ncard_le_ncard hsub hf'
  rw [Set.ncard_union_eq hdis (hf.image _) (R.finite_toSet.image _), Set.ncard_image_of_injective _ i1, Set.ncard_image_of_injective _ i2,
    Set.ncard_coe_finset] at h1
  have h2 : ((top P D s N).ncard : ℝ) + R.card ≤ (top (Near30.addRow P) (D + √3 / 2) (s + 1 / 2) N).ncard := by exact_mod_cast h1
  linarith

/-- **`j` rows on top.** -/
theorem rows {P : Set ℝ²} {o : ℝ²} {D : ℝ} (h : RimSet P o D) (hD : 3 ≤ D) (j : ℕ) :
    ∃ (P' : Set ℝ²) (o' : ℝ²), RimSet P' o' (D + j * (√3 / 2)) ∧
      ∀ s N : ℝ, 0 ≤ N → ((top P D s N).ncard : ℝ) + j * (N - 1) ≤ (top P' (D + j * (√3 / 2)) (s + j / 2) N).ncard := by
  have h30 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  induction j with
  | zero => exact ⟨P, o, by simpa using h, fun s N _ => by simp⟩
  | succ j ih =>
    obtain ⟨P', o', h1, h2⟩ := ih
    have hD' : 3 ≤ D + j * (√3 / 2) := by
      have : 0 ≤ (j : ℝ) * (√3 / 2) := by positivity
      linarith
    have e1 : D + j * (√3 / 2) + √3 / 2 = D + ((j + 1 : ℕ) : ℝ) * (√3 / 2) := by
      push_cast
      ring
    refine ⟨Near30.addRow P', o' + dn, e1 ▸ h1.addRow hD', fun s N hN => ?_⟩
    have h3 := card_top_addRow h1 hD' (s + j / 2) hN
    rw [e1, show s + (j : ℝ) / 2 + 1 / 2 = s + ((j + 1 : ℕ) : ℝ) / 2 by push_cast; ring] at h3
    have h4 := h2 s N hN
    push_cast at h3 ⊢
    linarith

/-- **Near-optimal rim structures.** One set and one line for all long stretches. -/
theorem exists_rimSet {η : ℝ} (hη : 0 < η) : ∃ (P : Set ℝ²) (o : ℝ²) (D : ℝ), RimSet P o D ∧ 3 ≤ D ∧
    ∀ M : ℝ, ∃ s N : ℝ, M ≤ N ∧ N * (D + C0 - cStar - 4 * η) ≤ √3 / 2 * (top P D s N).ncard := by
  have h30 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have h32 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  obtain ⟨c, ⟨o₀, X, hrow, hcost⟩, hc⟩ := exists_lt_of_csInf_lt (rimCosts_nonempty (π / 6)) (show sInf (rimCosts (π / 6)) < cStar + η by
    change cStar < cStar + η
    linarith)
  obtain ⟨T₀, _, _, _, hT₀, _, _, _, _, hw₀, _⟩ := hcost 1 one_pos 0
  obtain ⟨o, ho, hoz⟩ := exists_cell (π / 6) o₀ !₂[0, -(T₀ + 5)]
  have hod := dist_of_mem_cell hoz
  have ho1 : |-(T₀ + 5) - o 1| ≤ 2 := by
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    have h1 := dist_sq_eq (!₂[0, -(T₀ + 5)] : ℝ²) o
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    have h2 := pow_le_pow_left₀ dist_nonneg hod 2
    nlinarith [sq_nonneg (0 - o 0)]
  obtain ⟨ho1, ho2⟩ := abs_le.1 ho1
  set D := -o 1 with hD
  have hDT : T₀ + 3 ≤ D := by linarith
  have hD3 : 3 ≤ D := by linarith
  have hlat : ∀ p : ℝ², p 1 < -D + 2 → (p ∈ X ↔ p ∈ unitLattice (π / 6) o) := by
    intro p hp
    rw [hw₀.2.2 p (by linarith), unitLattice_eq_of_mem ho]
  refine ⟨X, o, D, ⟨hw₀.1, hw₀.2.1, hrow, by rw [hD, neg_neg], hlat⟩, hD3, fun M => ?_⟩
  set M' := max (max M 1) (max ((1 + D ^ 2) / η) (2 / η)) with hM'
  have m1 : M ≤ M' := (le_max_left _ _).trans (le_max_left _ _)
  have m2 : 1 ≤ M' := (le_max_right _ _).trans (le_max_left _ _)
  have m3 : (1 + D ^ 2) / η ≤ M' := (le_max_left _ _).trans (le_max_right _ _)
  have m4 : 2 / η ≤ M' := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨T, K, s, N, hT, hK, hN, hMK, hMN, hw, hcs⟩ := hcost η hη (max M' D)
  have hK1 : M' ≤ K := (le_max_left _ _).trans hMK
  have hK2 : D ≤ K := (le_max_right _ _).trans hMK
  have hP : 0 < T + K + 1 := by linarith
  have hN1 : M' * (T + K + 1) ≤ N := (mul_le_mul_of_nonneg_right (le_max_left _ _) hP.le).trans hMN
  have hMN' : M' ≤ N := by nlinarith
  refine ⟨s, N, m1.trans hMN', ?_⟩
  have hfin := strip_finite hw.1 hw.2.1 s N (T + K)
  have hftop := top_finite hw.1 hw.2.1 D s N
  set I : ℕ := ⌈2 * (T + K)⌉₊ + 1 with hI
  have hIc : 2 * (T + K) < I := by
    rw [hI]
    push_cast
    linarith [Nat.le_ceil (2 * (T + K))]
  have hsub : hfin.toFinset ⊆ hftop.toFinset ∪ low 0 o s N I := by
    intro p hp
    rw [Set.Finite.mem_toFinset] at hp
    obtain ⟨p1, p2, p3, p4⟩ := hp
    rw [Finset.mem_union, Set.Finite.mem_toFinset]
    by_cases hpD : -D < p 1
    · exact Or.inl ⟨p1, p2, p3, hpD⟩
    · right
      rw [not_lt] at hpD
      have hpL : p ∈ unitLattice (π / 6 + 0) o := by
        rw [add_zero]
        exact (hlat p (by linarith)).1 p1
      have hcr : cross (e 0) (p - o) = p 1 + D := by
        simp only [cross, hD, e_zero_coord, e_one_coord, Real.cos_zero, Real.sin_zero, PiLp.sub_apply]
        ring
      obtain ⟨⟨i, b⟩, hpt⟩ := exists_pt hpL (by rw [hcr]; linarith)
      have h1 := cross_pt 0 o (i, b)
      rw [← hpt, hcr] at h1
      rw [mem_low]
      refine ⟨i, ?_, b, ?_, hpt.symm⟩
      · have : (i : ℝ) < I := by linarith
        exact_mod_cast this
      · rw [mem_col (by simp), ← hpt]
        exact ⟨p2, p3⟩
  have hsum : ∑ᶠ p ∈ strip X s N (T + K), ramp T K (-p 1) ≤ (top X D s N).ncard + (N / √3 + 1) * (2 * (T - D) + K + 1 / 2 + (1 + D ^ 2) / K) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    have a1 : ∑ p ∈ hftop.toFinset, ramp T K (-p 1) ≤ (top X D s N).ncard := by
      calc _ ≤ ∑ p ∈ hftop.toFinset, (1 : ℝ) := Finset.sum_le_sum fun p _ => ramp_le_one _ _ _
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card _ hftop]
    have a2 := low_sum_le (q := o) (c := s) (T := T) (K := K) (D := D) I hN.le (m2.trans hK1) hT (by linarith) (by linarith) (by rw [hD, neg_neg])
    calc _ ≤ ∑ p ∈ hftop.toFinset ∪ low 0 o s N I, ramp T K (-p 1) := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => ramp_nonneg _ _ _
      _ ≤ ∑ p ∈ hftop.toFinset, ramp T K (-p 1) + ∑ p ∈ low 0 o s N I, ramp T K (-p 1) := by
        rw [← Finset.sum_union_inter]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => ramp_nonneg _ _ _)
      _ ≤ _ := add_le_add a1 a2
  set E := (1 + D ^ 2) / K with hE
  have hE0 : 0 ≤ E := by positivity
  have hE1 : E ≤ η := by
    rw [hE, div_le_iff₀ hK]
    rw [div_le_iff₀ hη] at m3
    nlinarith
  have hE2 : E ≤ D + 1 := by
    rw [hE, div_le_iff₀ hK]
    nlinarith
  have hhN : √3 / 2 * (N / √3) = N / 2 := by
    field_simp
  unfold stretchCost at hcs
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 * (T - D) + K + 1 / 2 + E := ⟨_, rfl⟩
  rw [← hQ] at hsum
  generalize (∑ᶠ p ∈ strip X s N (T + K), ramp T K (-p 1)) = S at hsum hcs
  generalize ((top X D s N).ncard : ℝ) = n at hsum ⊢
  have b1 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ √3 / 2 by positivity)
  have b2 : √3 / 2 * (n + (N / √3 + 1) * Q) = √3 / 2 * n + N / 2 * Q + √3 / 2 * Q := by
    linear_combination Q * hhN
  have b3 : √3 / 2 * Q ≤ 2 * (T + K + 1) := by
    have h1 : Q ≤ 2 * (T + K + 1) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ √3 / 2 by positivity)
    have h3 := mul_le_mul_of_nonneg_right (show √3 / 2 ≤ 1 by linarith) (show 0 ≤ 2 * (T + K + 1) by linarith)
    linarith
  have b4 : 2 * (T + K + 1) ≤ η * N := by
    rw [div_le_iff₀ hη] at m4
    have h1 := mul_le_mul_of_nonneg_right m4 hP.le
    have h2 := mul_le_mul_of_nonneg_left hN1 hη.le
    linarith
  have b5 : N * E ≤ N * η := mul_le_mul_of_nonneg_left hE1 hN.le
  have b6 : c * N ≤ (cStar + η) * N := mul_le_mul_of_nonneg_right hc.le hN.le
  have b7 : 0 ≤ N * η := by positivity
  have b8 : N / 2 * Q = N * T - N * D + N * K / 2 + N / 4 + N * E / 2 := by
    rw [hQ]
    ring
  rw [b2, b8] at b1
  unfold C0
  linarith

/-- The heights `j√3/2` come near every number modulo `1/2`. -/
theorem heights {η : ℝ} (hη : 0 < η) : ∃ J : ℕ, ∀ y : ℝ, ∃ j ≤ J, ∃ l : ℤ, |y + j * (√3 / 2) - l / 2| ≤ η := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * η))
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := lt_trans (by positivity) hn
    exact_mod_cast this
  obtain ⟨k, hk0, hkn, hk⟩ := Real.exists_nat_abs_mul_sub_round_le (√3) hn0
  set r := (k : ℝ) * √3 - round ((k : ℝ) * √3) with hr
  have hr0 : r ≠ 0 := by
    have h1 : Irrational ((k : ℝ) * √3) := (Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 3)).natCast_mul hk0.ne'
    exact sub_ne_zero.2 fun h => h1.ne_int _ h
  have hra : 0 < |r| := abs_pos.2 hr0
  have hr1 : |r| ≤ 2 * η := by
    refine hk.trans ?_
    rw [div_lt_iff₀ (by positivity)] at hn
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨⌊1 / |r|⌋₊ * k, fun y => ?_⟩
  have main : ∀ t : ℝ, 0 ≤ t → t < 1 → ∃ i ≤ ⌊1 / |r|⌋₊, |(i : ℝ) * |r| - t| ≤ 2 * η := by
    intro t ht0 ht1
    refine ⟨⌊t / |r|⌋₊, Nat.floor_le_floor (by gcongr), ?_⟩
    have a1 := Nat.floor_le (show 0 ≤ t / |r| by positivity)
    have a2 := Nat.lt_floor_add_one (t / |r|)
    rw [le_div_iff₀ hra] at a1
    rw [div_lt_iff₀ hra] at a2
    rw [abs_le]
    constructor <;> linarith
  rcases lt_or_gt_of_ne hr0 with hneg | hpos
  · obtain ⟨i, hi, h1⟩ := main _ (Int.fract_nonneg (2 * y)) (Int.fract_lt_one _)
    refine ⟨i * k, Nat.mul_le_mul_right _ hi, i * round ((k : ℝ) * √3) + ⌊2 * y⌋, ?_⟩
    have h2 : (i : ℝ) * r = i * (k * √3) - i * round ((k : ℝ) * √3) := by rw [hr]; ring
    have h3 := Int.floor_add_fract (2 * y)
    rw [abs_of_neg hneg] at h1
    rw [show y + ((i * k : ℕ) : ℝ) * (√3 / 2) - ((i * round ((k : ℝ) * √3) + ⌊2 * y⌋ : ℤ) : ℝ) / 2 = -((i : ℝ) * -r - Int.fract (2 * y)) / 2 by
      push_cast
      linarith, abs_div, abs_neg, abs_two]
    linarith
  · obtain ⟨i, hi, h1⟩ := main _ (Int.fract_nonneg (-(2 * y))) (Int.fract_lt_one _)
    refine ⟨i * k, Nat.mul_le_mul_right _ hi, i * round ((k : ℝ) * √3) - ⌊-(2 * y)⌋, ?_⟩
    have h2 : (i : ℝ) * r = i * (k * √3) - i * round ((k : ℝ) * √3) := by rw [hr]; ring
    have h3 := Int.floor_add_fract (-(2 * y))
    rw [abs_of_pos hpos] at h1
    rw [show y + ((i * k : ℕ) : ℝ) * (√3 / 2) - ((i * round ((k : ℝ) * √3) - ⌊-(2 * y)⌋ : ℤ) : ℝ) / 2 = ((i : ℝ) * r - Int.fract (-(2 * y))) / 2 by
      push_cast
      linarith, abs_div, abs_two]
    linarith

end

end E99Hoop.Near30
