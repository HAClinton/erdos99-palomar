module

public import E99Hoop.Wall.Statements
public import E99Hoop.Wall.CheckerSoundInt

@[expose] public section

/-!
# Soundness of the checker for lists of windows (Lean push HWALL, helper E)

`checkCell_sound`: if `checkCell K R c = true`, then at every tilt `τ` whose slope `tan τ / √3` is in the cell the list of `c` is valid in the sense of
`ListValid` (the hypotheses of Lemma 4.7), its gains are not negative, and its value is at least `c.val / K` in units `(√3/2) cos τ`.
`cell_bound`: with Lemma 4.7 (`ListBound`) this gives a wall. `checkAll_bound`: the same for all cells of a checked list.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.WallChk

noncomputable section

/-- The point of the frame of `L₀` that the packed number `p` stands for. -/
def unpk (K p : ℕ) : ℝ² := !₂[((px p : ℝ) - 32 * K) / (2 * K), √3 / 2 * (((py p : ℝ) - 8 * K) / K)]

@[simp] theorem unpk_zero (K p : ℕ) : unpk K p 0 = ((px p : ℝ) - 32 * K) / (2 * K) := rfl
@[simp] theorem unpk_one (K p : ℕ) : unpk K p 1 = √3 / 2 * (((py p : ℝ) - 8 * K) / K) := rfl

/-- The sites `(i, j)` of a row `(j + 8, first s + 32, last s + 32)`, `s = 2 i + j`. -/
def rowSites (z : ℕ × ℕ × ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range ((z.2.2 - z.2.1) / 2 + 1)).image fun k : ℕ => (((z.2.1 : ℤ) - z.1 - 23) / 2 + k, (z.1 : ℤ) - 8)

/-- The sites of a list of rows. -/
def zset : List (ℕ × ℕ × ℕ) → Finset (ℤ × ℤ)
  | [] => ∅
  | z :: t => rowSites z ∪ zset t

theorem card_zset_le : ∀ Z : List (ℕ × ℕ × ℕ), (zset Z).card ≤ cnt Z
  | [] => le_rfl
  | z :: t => by
    refine (Finset.card_union_le _ _).trans (add_le_add ?_ (card_zset_le t))
    exact Finset.card_image_le.trans (Finset.card_range _).le

theorem rowSites_subset {z : ℕ × ℕ × ℕ} : ∀ {Z : List (ℕ × ℕ × ℕ)}, z ∈ Z → rowSites z ⊆ zset Z
  | [], h => absurd h List.not_mem_nil
  | a :: t, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Finset.subset_union_left
    · exact (rowSites_subset h).trans Finset.subset_union_right

theorem mem_zset {Z : List (ℕ × ℕ × ℕ)} {S J : ℕ} (h : inZ Z S J = true) {i j : ℤ} (hS : (S : ℤ) = 2 * i + j + 32) (hJ : (J : ℤ) = j + 8) :
    (i, j) ∈ zset Z := by
  obtain ⟨z, hz, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true] at h
  have h1 : z.1 = J := Nat.eq_of_beq_eq_true h.1
  have h2 : z.2.1 ≤ S := Nat.le_of_ble_eq_true h.2.1
  have h3 : S ≤ z.2.2 := Nat.le_of_ble_eq_true h.2.2
  have hr : (i, j) ∈ rowSites z := by
    refine Finset.mem_image.2 ⟨(i - ((z.2.1 : ℤ) - z.1 - 23) / 2).toNat, Finset.mem_range.2 ?_, ?_⟩
    · omega
    · ext <;> simp only <;> omega
  exact rowSites_subset hz hr

open Classical in
/-- The window of the checker as a template at the tilt `τ`. -/
def toT (τ : ℝ) (K : ℕ) (w : Win) : Tmpl where
  Z := zset w.Z
  A := (w.P.map (unpk K)).toFinset
  lo := √3 / 2 * Real.cos τ * ((w.lo : ℝ) / K)
  hi := √3 / 2 * Real.cos τ * ((w.hi : ℝ) / K)

theorem mem_toT {τ : ℝ} {K : ℕ} {w : Win} {a : ℝ²} (h : a ∈ (toT τ K w).A) : ∃ p ∈ w.P, unpk K p = a := by
  classical
  simpa [toT] using h

/- ### Coordinates -/

theorem site0_zero (c : ℤ × ℤ) : site0 c 0 = c.1 + c.2 / 2 := by
  simp [site0, Real.cos_pi_div_three]
  ring

theorem site0_one (c : ℤ × ℤ) : site0 c 1 = √3 / 2 * c.2 := by
  simp [site0, Real.sin_pi_div_three]
  ring

theorem dist_site {K : ℕ} (hK : 0 < K) {d : ℝ²} {X Y : ℝ} (h0 : d 0 = X / (2 * K)) (h1 : d 1 = √3 / 2 * (Y / K)) (c : ℤ × ℤ) :
    4 * (K : ℝ) ^ 2 * dist d (site0 c) ^ 2 = (X - (2 * c.1 + c.2) * K) ^ 2 + 3 * (Y - c.2 * K) ^ 2 := by
  have hK' : (K : ℝ) ≠ 0 := by positivity
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [dist_sq_eq, h0, h1, site0_zero, site0_one]
  have e1 : X / (2 * K) - ((c.1 : ℝ) + c.2 / 2) = (X - (2 * c.1 + c.2) * K) / (2 * K) := by
    field_simp
  have e2 : √3 / 2 * (Y / K) - √3 / 2 * (c.2 : ℝ) = √3 * ((Y - c.2 * K) / (2 * K)) := by
    field_simp
  rw [e1, e2, mul_pow, h3]
  field_simp
  ring

/-- `|d - site| < 1` in integers. -/
theorem lt_of_dist {K : ℕ} (hK : 0 < K) {d : ℝ²} {X Y : ℤ} (h0 : d 0 = X / (2 * K)) (h1 : d 1 = √3 / 2 * (Y / K)) {c : ℤ × ℤ}
    (h : dist d (site0 c) < 1) : (X - (2 * c.1 + c.2) * K) ^ 2 + 3 * (Y - c.2 * K) ^ 2 < 4 * (K : ℤ) ^ 2 := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have e := dist_site hK h0 h1 c
  have h2 : dist d (site0 c) ^ 2 < 1 := by nlinarith [dist_nonneg (x := d) (y := site0 c)]
  have h3 : 4 * (K : ℝ) ^ 2 * dist d (site0 c) ^ 2 < 4 * (K : ℝ) ^ 2 := by nlinarith [sq_pos_of_pos hK']
  rw [e] at h3
  exact_mod_cast h3

/-- The unit of heights over `R`. -/
def un (τ : ℝ) (K R : ℕ) : ℝ := √3 / 2 * Real.cos τ / (K * R)

theorem ht_eq {τ : ℝ} (hc : 0 < Real.cos τ) {K R : ℕ} (hK : 0 < K) (hR : 0 < R) {d : ℝ²} {X Y : ℝ} (h0 : d 0 = X / (2 * K))
    (h1 : d 1 = √3 / 2 * (Y / K)) : ht τ d = un τ K R * (R * (Real.tan τ / √3) * X + R * Y) := by
  have hK' : (K : ℝ) ≠ 0 := by positivity
  have hR' : (R : ℝ) ≠ 0 := by positivity
  have h3 : (√3 : ℝ) ≠ 0 := by positivity
  rw [ht, h0, h1, un, Real.tan_eq_sin_div_cos]
  field_simp

theorem ht_pt {τ : ℝ} (hc : 0 < Real.cos τ) {K R : ℕ} (hK : 0 < K) (hR : 0 < R) (p : ℕ) :
    ht τ (unpk K p) = un τ K R * (R * (Real.tan τ / √3) * ((px p : ℝ) - 32 * K) + R * ((py p : ℝ) - 8 * K)) :=
  ht_eq hc hK hR rfl rfl

theorem ht_site {τ : ℝ} (hc : 0 < Real.cos τ) {K R : ℕ} (hK : 0 < K) (hR : 0 < R) (c : ℤ × ℤ) :
    ht τ (site0 c) = un τ K R * ((R * (Real.tan τ / √3) * ((2 * c.1 + c.2 : ℤ) : ℝ) + R * (c.2 : ℤ)) * K) := by
  have hK' : (K : ℝ) ≠ 0 := by positivity
  rw [ht_eq hc hK hR (X := (2 * c.1 + c.2) * K) (Y := c.2 * K) (by rw [site0_zero]; field_simp) (by rw [site0_one]; field_simp)]
  push_cast
  ring

theorem lev_un {τ : ℝ} {K R : ℕ} (hR : 0 < R) (d : ℕ) : √3 / 2 * Real.cos τ * ((d : ℝ) / K) = un τ K R * (R * d) := by
  have hR' : (R : ℝ) ≠ 0 := by positivity
  rw [un]
  field_simp

/- ### Soundness -/

/-- Points of a good window are at distance at least 1. -/
theorem one_le_dist_pt {K : ℕ} (hK : 0 < K) {p u : ℕ} (h : 4 * (K : ℤ) ^ 2 ≤ ((px p : ℤ) - px u) ^ 2 + 3 * ((py p : ℤ) - py u) ^ 2) :
    1 ≤ dist (unpk K p) (unpk K u) := by
  by_contra hlt
  have e : dist (unpk K p) (unpk K u) = dist (unpk K p - unpk K u) (site0 (0, 0)) := by
    have : site0 (0, 0) = 0 := by simp [site0]
    rw [this, dist_zero_right, dist_eq_norm]
  rw [e] at hlt
  have := lt_of_dist hK (X := (px p : ℤ) - px u) (Y := (py p : ℤ) - py u) (by simp; ring) (by simp; ring) (not_le.1 hlt)
  simp only [mul_zero, add_zero, zero_mul, sub_zero] at this
  exact absurd this (not_lt.2 h)

theorem WinGood.pairwise_dist {K R : ℕ} {ρ : ℝ} {w : Win} (hK : 0 < K) (h : WinGood K R ρ w) : (w.P.map (unpk K)).Pairwise fun a b => 1 ≤ dist a b :=
  List.pairwise_map.2 (h.sep.imp fun hpu => one_le_dist_pt hK hpu)

theorem WinGood.card {K R : ℕ} {ρ τ : ℝ} {w : Win} (hK : 0 < K) (h : WinGood K R ρ w) : (toT τ K w).A.card = w.P.length := by
  classical
  have hn : (w.P.map (unpk K)).Nodup := (h.pairwise_dist hK).imp fun {a b} hab he => by
    rw [he, dist_self] at hab
    exact absurd hab (by norm_num)
  have : (toT τ K w).A = (w.P.map (unpk K)).toFinset := by simp [toT]
  rw [this, List.toFinset_card_of_nodup hn, List.length_map]

theorem WinGood.gain {K R : ℕ} {ρ τ : ℝ} {w : Win} (hK : 0 < K) (h : WinGood K R ρ w) : ((w.P.length - cnt w.Z : ℕ) : ℝ) ≤ (toT τ K w).gain := by
  rw [Tmpl.gain, h.card hK, Nat.cast_sub h.cnt_le]
  have : (((toT τ K w).Z.card : ℕ) : ℝ) ≤ cnt w.Z := by exact_mod_cast card_zset_le w.Z
  linarith

theorem WinGood.sep_toT {K R : ℕ} {ρ τ : ℝ} {w : Win} (hK : 0 < K) (h : WinGood K R ρ w) : Sep ((toT τ K w).A : Set ℝ²) := by
  intro a ha b hb hab
  obtain ⟨p, hp, rfl⟩ := mem_toT (Finset.mem_coe.1 ha)
  obtain ⟨u, hu, rfl⟩ := mem_toT (Finset.mem_coe.1 hb)
  have : Std.Symm fun a b : ℝ² => 1 ≤ dist a b := ⟨fun a b h => by rwa [dist_comm]⟩
  exact (h.pairwise_dist hK).forall (List.mem_map_of_mem hp) (List.mem_map_of_mem hu) hab

/-- (W2) in the form of `ListValid`. -/
theorem Good.apart {τ : ℝ} (hc : 0 < Real.cos τ) {K R : ℕ} (hK : 0 < K) (hR : 0 < R) {v w : Win} {c : ℤ × ℤ}
    (h : Good K R (R * (Real.tan τ / √3)) v w (2 * c.1 + c.2) c.2) {a a' : ℝ²} (ha : a ∈ (toT τ K v).A) (ha' : a' ∈ (toT τ K w).A)
    (hd : dist (a - a') (site0 c) < 1) :
    (toT τ K v).hi - ht τ (site0 c) ≤ (toT τ K w).lo ∨ (toT τ K w).hi ≤ (toT τ K v).lo - ht τ (site0 c) := by
  have hu : 0 ≤ un τ K R := by unfold un; positivity
  obtain ⟨p, hp, rfl⟩ := mem_toT ha
  obtain ⟨u, hu', rfl⟩ := mem_toT ha'
  simp only [toT]
  rw [lev_un hR, lev_un hR, lev_un hR, lev_un hR, ht_site hc hK hR, ← mul_sub, ← mul_sub]
  rcases h with h | h | h
  · exact Or.inl (mul_le_mul_of_nonneg_left h hu)
  · exact Or.inr (mul_le_mul_of_nonneg_left h hu)
  · exfalso
    have := lt_of_dist hK (X := (px p : ℤ) - px u) (Y := (py p : ℤ) - py u) (by simp; ring) (by simp; ring) hd
    exact absurd this (not_lt.2 (h p hp u hu'))

/-- **The checker is sound**: a cell that passes gives a valid list at every tilt whose slope is in the cell. -/
theorem checkCell_sound' {K R : ℕ} {c : Cell} (h : checkCell K R c = true) {τ : ℝ} (hc : 0 < Real.cos τ)
    (hl : (c.r0 : ℝ) / R ≤ Real.tan τ / √3) (hr : Real.tan τ / √3 ≤ (c.r1 : ℝ) / R) :
    ListValid τ (fun i : Fin c.W.length => toT τ K c.W[i]) ∧ (∀ i : Fin c.W.length, 0 ≤ (toT τ K c.W[i]).gain) ∧
      √3 / 2 * Real.cos τ * ((c.val : ℝ) / K) ≤ ∑ i : Fin c.W.length, (toT τ K c.W[i]).gain * ((toT τ K c.W[i]).hi - (toT τ K c.W[i]).lo) := by
  unfold checkCell at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hK, hR, hv, h⟩ := h
  have hK : 0 < K := Nat.le_of_ble_eq_true hK
  have hR : 0 < R := Nat.le_of_ble_eq_true hR
  have hv : c.val ≤ value c.W := Nat.le_of_ble_eq_true hv
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hu : 0 ≤ un τ K R := by unfold un; positivity
  have h0 : (c.r0 : ℝ) ≤ R * (Real.tan τ / √3) := by rwa [div_le_iff₀' hR'] at hl
  have h1 : R * (Real.tan τ / √3) ≤ (c.r1 : ℝ) := by rwa [le_div_iff₀' hR'] at hr
  obtain ⟨g1, g2⟩ := winsOK_sound hK h0 h1 h
  have gw : ∀ i : Fin c.W.length, WinGood K R (R * (Real.tan τ / √3)) c.W[i] := fun i => (g1 _ (List.getElem_mem i.2)).1
  refine ⟨⟨fun i => (gw i).sep_toT hK, fun i => ?_, fun i => ?_, fun i a ha => ?_, fun i a ha s hs hd => ?_, fun i i' s hs a ha a' ha' hd => ?_⟩,
    fun i => (Nat.cast_nonneg _).trans ((gw i).gain hK), ?_⟩
  · simp only [toT]
    positivity
  · simp only [toT]
    have : (c.W[i].lo : ℝ) ≤ c.W[i].hi := by exact_mod_cast (gw i).lo_le
    gcongr
  · obtain ⟨p, hp, rfl⟩ := mem_toT ha
    simp only [toT]
    rw [ht_pt hc hK hR, lev_un hR]
    exact mul_le_mul_of_nonneg_left ((gw i).pt p hp).low hu
  · obtain ⟨p, hp, rfl⟩ := mem_toT ha
    have hd' := lt_of_dist hK (X := (px p : ℤ) - 32 * K) (Y := (py p : ℤ) - 8 * K) (by simp) (by simp) hd
    rcases ((gw i).pt p hp).high (2 * s.1 + s.2) s.2 (by omega) hd' with ⟨S, J, hS, hJ, hz⟩ | g
    · exact absurd (mem_zset hz hS hJ) hs
    · simp only [toT]
      rw [ht_site hc hK hR, lev_un hR]
      exact mul_le_mul_of_nonneg_left g hu
  · rcases lt_trichotomy i i' with hii | rfl | hii
    · exact (List.pairwise_iff_getElem.1 g2 i i' i.2 i'.2 hii (2 * s.1 + s.2) s.2 (by omega)).apart hc hK hR ha ha' hd
    · refine ((g1 _ (List.getElem_mem i.2)).2 (2 * s.1 + s.2) s.2 (by omega) ?_).apart hc hK hR ha ha' hd
      by_contra hn
      push Not at hn
      exact hs rfl (Prod.ext (by simp only [Prod.fst_zero]; omega) (by simp only [Prod.snd_zero]; omega))
    · have g := (List.pairwise_iff_getElem.1 g2 i' i i'.2 i.2 hii (-(2 * s.1 + s.2)) (-s.2) (by omega)).symm
      rw [neg_neg, neg_neg] at g
      exact g.apart hc hK hR ha ha' hd
  · have e : ∀ W : List Win, (∀ w ∈ W, WinGood K R (R * (Real.tan τ / √3)) w) →
        √3 / 2 * Real.cos τ * ((value W : ℝ) / K) ≤ (W.map fun w => (toT τ K w).gain * ((toT τ K w).hi - (toT τ K w).lo)).sum := by
      intro W
      induction W with
      | nil => simp [value]
      | cons w t ih =>
        intro hW
        have hw := hW w (List.mem_cons_self)
        have i1 := ih fun u hu => hW u (List.mem_cons_of_mem _ hu)
        have e1 : (value (w :: t) : ℝ) = ((w.P.length - cnt w.Z : ℕ) : ℝ) * ((w.hi : ℝ) - w.lo) + value t := by
          rw [← Nat.cast_sub hw.lo_le]
          exact_mod_cast rfl
        have e2 : (toT τ K w).hi - (toT τ K w).lo = √3 / 2 * Real.cos τ * (((w.hi : ℝ) - w.lo) / K) := by
          simp only [toT]
          ring
        have e3 : (0 : ℝ) ≤ √3 / 2 * Real.cos τ * (((w.hi : ℝ) - w.lo) / K) := by
          have : (w.lo : ℝ) ≤ w.hi := by exact_mod_cast hw.lo_le
          have : (0 : ℝ) ≤ (w.hi : ℝ) - w.lo := by linarith
          positivity
        rw [List.map_cons, List.sum_cons, e1, e2]
        have := mul_le_mul_of_nonneg_right (hw.gain (τ := τ) hK) e3
        calc _ = ((w.P.length - cnt w.Z : ℕ) : ℝ) * (√3 / 2 * Real.cos τ * (((w.hi : ℝ) - w.lo) / K)) + √3 / 2 * Real.cos τ * ((value t : ℝ) / K) := by ring
          _ ≤ _ := add_le_add this i1
    have e4 := e c.W fun w hw => (g1 w hw).1
    have e5 := Fin.sum_univ_fun_getElem c.W fun w => (toT τ K w).gain * ((toT τ K w).hi - (toT τ K w).lo)
    refine le_trans ?_ (e4.trans e5.symm.le)
    have : (c.val : ℝ) ≤ value c.W := by exact_mod_cast hv
    gcongr

theorem cos_pos_of_small {τ : ℝ} (h0 : 0 < τ) (h6 : τ < π / 6) : 0 < Real.cos τ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- **The checker is sound**, in the wording of the task: `n` real templates that satisfy (T), (W1), (W2) at `τ`, with gains at least 0 and the value of the cell. -/
theorem checkCell_sound {K R : ℕ} {c : Cell} (h : checkCell K R c = true) {τ : ℝ} (h0 : 0 < τ) (h6 : τ < π / 6)
    (hl : (c.r0 : ℝ) / R ≤ Real.tan τ / √3) (hr : Real.tan τ / √3 ≤ (c.r1 : ℝ) / R) :
    ∃ (n : ℕ) (W : Fin n → Tmpl), ListValid τ W ∧ (∀ i, 0 ≤ (W i).gain) ∧
      √3 / 2 * Real.cos τ * ((c.val : ℝ) / K) ≤ ∑ i, (W i).gain * ((W i).hi - (W i).lo) :=
  ⟨_, _, checkCell_sound' h (cos_pos_of_small h0 h6) hl hr⟩

/-- **A checked cell gives a wall** at every good tilt in it. -/
theorem cell_bound (hB : ListBound) {K R : ℕ} {c : Cell} (h : checkCell K R c = true) {τ : ℝ} (hg : GoodTilt τ) (h0 : 0 < τ) (h6 : τ < π / 6)
    (hl : (c.r0 : ℝ) / R ≤ Real.tan τ / √3) (hr : Real.tan τ / √3 ≤ (c.r1 : ℝ) / R) :
    ∃ x ∈ wallCosts τ, x ≤ √3 / 4 - √3 / 2 * Real.cos τ * ((c.val : ℝ) / K) := by
  obtain ⟨n, W, hv, -, hs⟩ := checkCell_sound h h0 h6 hl hr
  exact ⟨_, hB n τ W hg hv, by linarith⟩

/-- The same for all cells of a checked list. -/
theorem checkAll_bound (hB : ListBound) {K R : ℕ} {L : List Cell} (h : checkAll K R L = true) {c : Cell} (hc : c ∈ L) {τ : ℝ} (hg : GoodTilt τ)
    (h0 : 0 < τ) (h6 : τ < π / 6) (hl : (c.r0 : ℝ) / R ≤ Real.tan τ / √3) (hr : Real.tan τ / √3 ≤ (c.r1 : ℝ) / R) :
    ∃ x ∈ wallCosts τ, x ≤ √3 / 4 - √3 / 2 * Real.cos τ * ((c.val : ℝ) / K) :=
  cell_bound hB (checkAll_mem h c hc) hg h0 h6 hl hr

end

end E99Hoop.WallChk
