module

public import E99Hoop.Cut.Statement

@[expose] public section

/-!
# The cut 2: good sites (Lean push HCUT)

The frame of the proof of Lemma 3.9.
- `lvl`, `pos`: coordinates along and across the line; `card_sep_rect_le`: a 1-separated set has at most `(4A + 3)(4H + 3)` points in a rectangle `2A × 2H`.
- `Q.Good Y 𝒯 a`: the site `a` is good: points and sites near it match (`Match`), and the triangles near it are admissible.
- `Q.GoodLevel Y 𝒯 B`: the level is good: near the line every site outside the finite set `B` is good.
- `above_iff`: a partner of the site `a` is above the cut exactly if the level of `a` is more than `c`.
- `GoodLevel.near`: a point of `Y` near the line has a good partner, or it is within 2 of a site of `B`.
- `GoodLevel.corner`: a corner, not above the cut, of a triangle of `𝒯⁺` is near the line and near the column.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

noncomputable section

/- ### Coordinates -/

theorem lvl_sub (z₀ : ℝ²) (φ : ℝ) (z w : ℝ²) : lvl z₀ φ z - lvl z₀ φ w = inner ℝ (z - w) (e (φ + π / 2)) := by
  rw [lvl, lvl, ← inner_sub_left, sub_sub_sub_cancel_right]

theorem pos_sub (z₀ : ℝ²) (φ : ℝ) (z w : ℝ²) : pos z₀ φ z - pos z₀ φ w = inner ℝ (z - w) (e φ) := by
  rw [pos, pos, ← inner_sub_left, sub_sub_sub_cancel_right]

theorem abs_lvl_sub_le (z₀ : ℝ²) (φ : ℝ) (z w : ℝ²) : |lvl z₀ φ z - lvl z₀ φ w| ≤ dist z w := by
  rw [lvl_sub, dist_eq_norm]
  simpa using abs_real_inner_le_norm (z - w) (e (φ + π / 2))

theorem abs_pos_sub_le (z₀ : ℝ²) (φ : ℝ) (z w : ℝ²) : |pos z₀ φ z - pos z₀ φ w| ≤ dist z w := by
  rw [pos_sub, dist_eq_norm]
  simpa using abs_real_inner_le_norm (z - w) (e φ)

theorem lvl_add (z₀ : ℝ²) (φ : ℝ) (z v : ℝ²) : lvl z₀ φ (z + v) = lvl z₀ φ z + inner ℝ v (e (φ + π / 2)) := by
  rw [← sub_eq_iff_eq_add', lvl_sub, add_sub_cancel_left]

theorem pos_add (z₀ : ℝ²) (φ : ℝ) (z v : ℝ²) : pos z₀ φ (z + v) = pos z₀ φ z + inner ℝ v (e φ) := by
  rw [← sub_eq_iff_eq_add', pos_sub, add_sub_cancel_left]

theorem dist_sq_pos_lvl (z₀ : ℝ²) (φ : ℝ) (z w : ℝ²) :
    dist z w ^ 2 = (pos z₀ φ z - pos z₀ φ w) ^ 2 + (lvl z₀ φ z - lvl z₀ φ w) ^ 2 := by
  rw [lvl_sub, pos_sub, dist_sq_eq, inner_eq, inner_eq]
  simp only [e_zero_coord, e_one_coord, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, PiLp.sub_apply]
  have h := Real.sin_sq_add_cos_sq φ
  linear_combination (-((z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2)) * h

theorem continuous_lvl (z₀ : ℝ²) (φ : ℝ) : Continuous (lvl z₀ φ) := by
  unfold lvl
  fun_prop

theorem continuous_pos (z₀ : ℝ²) (φ : ℝ) : Continuous (pos z₀ φ) := by
  unfold pos
  fun_prop

/-- **Packing in a rectangle.** No measure: at most one point in each square of side 1/2. -/
theorem card_sep_rect_le {S : Finset ℝ²} (hS : Sep (S : Set ℝ²)) (z₀ : ℝ²) (φ : ℝ) {p₀ l₀ A H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H)
    (h : ∀ z ∈ S, |pos z₀ φ z - p₀| ≤ A ∧ |lvl z₀ φ z - l₀| ≤ H) : (S.card : ℝ) ≤ (4 * A + 3) * (4 * H + 3) := by
  classical
  set f : ℝ² → ℤ × ℤ := fun z => (⌊2 * (pos z₀ φ z - p₀)⌋, ⌊2 * (lvl z₀ φ z - l₀)⌋) with hf
  have hfl : ∀ {u v : ℝ}, ⌊2 * u⌋ = ⌊2 * v⌋ → (u - v) ^ 2 ≤ 1 / 4 := by
    intro u v huv
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor huv
    obtain ⟨h2, h3⟩ := abs_lt.1 h1
    nlinarith
  have hbox : ∀ {u K : ℝ}, 0 ≤ K → |u| ≤ K → ⌊2 * u⌋ ∈ Finset.Icc (-⌈2 * K⌉) ⌊2 * K⌋ := by
    intro u K _ hu
    obtain ⟨h1, h2⟩ := abs_le.1 hu
    rw [Finset.mem_Icc]
    refine ⟨?_, Int.floor_le_floor (by linarith)⟩
    rw [← Int.floor_neg]
    exact Int.floor_le_floor (by linarith)
  have hcard : ∀ {K : ℝ}, 0 ≤ K → ((Finset.Icc (-⌈2 * K⌉) ⌊2 * K⌋).card : ℝ) ≤ 4 * K + 3 := by
    intro K hK
    rw [Int.card_Icc]
    have h1 : 0 ≤ ⌊2 * K⌋ := Int.floor_nonneg.2 (by linarith)
    have h2 : 0 ≤ ⌈2 * K⌉ := Int.ceil_nonneg (by linarith)
    have h3 : (((⌊2 * K⌋ + 1 - -⌈2 * K⌉).toNat : ℤ) : ℝ) = (⌊2 * K⌋ : ℝ) + 1 + (⌈2 * K⌉ : ℝ) := by
      rw [Int.toNat_of_nonneg (by linarith)]
      push_cast
      ring
    have h4 : (((⌊2 * K⌋ + 1 - -⌈2 * K⌉).toNat : ℕ) : ℝ) = (⌊2 * K⌋ : ℝ) + 1 + (⌈2 * K⌉ : ℝ) := by exact_mod_cast h3
    rw [h4]
    linarith [Int.floor_le (2 * K), Int.ceil_lt_add_one (2 * K)]
  have hle : S.card ≤ ((Finset.Icc (-⌈2 * A⌉) ⌊2 * A⌋) ×ˢ (Finset.Icc (-⌈2 * H⌉) ⌊2 * H⌋)).card := by
    refine Finset.card_le_card_of_injOn f (fun z hz => ?_) (fun z hz w hw hzw => ?_)
    · obtain ⟨h1, h2⟩ := h z hz
      exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨hbox hA h1, hbox hH h2⟩)
    · have h1 := hfl (congrArg Prod.fst hzw)
      have h2 := hfl (congrArg Prod.snd hzw)
      refine hS.eq_of_dist_lt hz hw ?_
      have h3 := dist_sq_pos_lvl z₀ φ z w
      have h4 : dist z w ^ 2 < 1 := by
        rw [h3]
        have e1 : pos z₀ φ z - p₀ - (pos z₀ φ w - p₀) = pos z₀ φ z - pos z₀ φ w := by ring
        have e2 : lvl z₀ φ z - l₀ - (lvl z₀ φ w - l₀) = lvl z₀ φ z - lvl z₀ φ w := by ring
        rw [e1] at h1
        rw [e2] at h2
        linarith
      exact (sq_lt_one_iff₀ dist_nonneg).1 h4
  calc (S.card : ℝ) ≤ (((Finset.Icc (-⌈2 * A⌉) ⌊2 * A⌋) ×ˢ (Finset.Icc (-⌈2 * H⌉) ⌊2 * H⌋)).card : ℝ) := by exact_mod_cast hle
    _ = ((Finset.Icc (-⌈2 * A⌉) ⌊2 * A⌋).card : ℝ) * ((Finset.Icc (-⌈2 * H⌉) ⌊2 * H⌋).card : ℝ) := by
        rw [Finset.card_product]
        push_cast
        ring
    _ ≤ (4 * A + 3) * (4 * H + 3) := mul_le_mul (hcard hA) (hcard hH) (by positivity) (by positivity)

/-- The same in a disk. -/
theorem card_ball_le {S : Finset ℝ²} (hS : Sep (S : Set ℝ²)) {b : ℝ²} {r : ℝ} (hr : 0 ≤ r) (h : ∀ z ∈ S, dist z b ≤ r) :
    (S.card : ℝ) ≤ (4 * r + 3) * (4 * r + 3) :=
  card_sep_rect_le hS b 0 (p₀ := pos b 0 b) (l₀ := lvl b 0 b) hr hr
    fun z hz => ⟨(abs_pos_sub_le _ _ _ _).trans (h z hz), (abs_lvl_sub_le _ _ _ _).trans (h z hz)⟩

/-- Points near a finite set `B`. -/
theorem card_near_le {S B : Finset ℝ²} (hS : Sep (S : Set ℝ²)) {r : ℝ} (hr : 0 ≤ r) (h : ∀ z ∈ S, ∃ b ∈ B, dist z b ≤ r) :
    (S.card : ℝ) ≤ (4 * r + 3) * (4 * r + 3) * B.card := by
  classical
  have h1 : S ⊆ B.biUnion fun b => S.filter fun z => dist z b ≤ r := by
    intro z hz
    obtain ⟨b, hb, hd⟩ := h z hz
    exact Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_filter.2 ⟨hz, hd⟩⟩
  have h2 : (S.card : ℝ) ≤ ∑ b ∈ B, ((S.filter fun z => dist z b ≤ r).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card h1).trans Finset.card_biUnion_le
  refine h2.trans ?_
  rw [mul_comm, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun b _ => ?_
  exact card_ball_le (hS.mono (by exact_mod_cast Finset.filter_subset _ _)) hr fun z hz => (Finset.mem_filter.1 hz).2

namespace Cut

variable {Q : Cut} {Y B : Finset ℝ²} {𝒯 : Finset (Finset ℝ²)}

/-- The site `a` is good. -/
structure Good (Q : Cut) (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (a : ℝ²) : Prop where
  site : a ∈ Q.lat
  mat : Match Y Q.θ a Q.σ
  adm : ∀ T ∈ 𝒯, ∀ t ∈ T, dist t a ≤ 3 → AdmissibleF T

/-- The level of `Q` is good: near the line, in the column with 5 more on either side, all sites but those of `B` are good. -/
structure GoodLevel (Q : Cut) (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (B : Finset ℝ²) : Prop where
  sep : Sep (Y : Set ℝ²)
  del : IsDelaunay Y 𝒯
  len : 1 ≤ Q.ℓ
  σ0 : 0 ≤ Q.σ
  σ1 : Q.σ ≤ 1 / 100
  clean : CleanOn 𝒯 (slab Q.z₀ Q.φ (Q.ℓ / 2 + 10) (Q.c - 20) (Q.c + 20))
  good : ∀ a ∈ Q.lat, |Q.lv a - Q.c| ≤ 13 → |Q.ps a| ≤ Q.ℓ / 2 + 5 → a ∉ B → Q.Good Y 𝒯 a

/-- Partners are unique. -/
theorem partner_unique {p x a : ℝ²} (hσ : Q.σ ≤ 1 / 100) (hx : x ∈ Q.lat) (ha : a ∈ Q.lat) (h1 : dist p x ≤ Q.σ) (h2 : dist p a ≤ Q.σ) :
    x = a := by
  refine (sep_unitLattice Q.θ Q.o).eq_of_dist_lt hx ha ?_
  have := dist_triangle_left x a p
  linarith

/-- **Partners decide.** -/
theorem above_iff {p a : ℝ²} (hσ : Q.σ ≤ 1 / 100) (ha : a ∈ Q.lat) (h : dist p a ≤ Q.σ) : Q.Above p ↔ Q.c < Q.lv a := by
  constructor
  · rintro (h1 | ⟨x, hx, h1, h2⟩)
    · have := (abs_le.1 (abs_lvl_sub_le Q.z₀ Q.φ p a)).2
      change lvl Q.z₀ Q.φ p - _ ≤ _ at this
      have h1' : Q.c + 3 < lvl Q.z₀ Q.φ p := h1
      change Q.c < lvl Q.z₀ Q.φ a
      linarith
    · rwa [← partner_unique hσ hx ha h1 h]
  · exact fun h1 => Or.inr ⟨a, ha, h, h1⟩

/-- Points above the cut have level more than `c - 1/100`. -/
theorem Above.lv_gt {p : ℝ²} (hσ : Q.σ ≤ 1 / 100) (h : Q.Above p) : Q.c - 1 / 100 < Q.lv p := by
  rcases h with h | ⟨x, -, h1, h2⟩
  · linarith
  · have := (abs_le.1 (abs_lvl_sub_le Q.z₀ Q.φ p x)).1
    change _ ≤ lvl Q.z₀ Q.φ p - _ at this
    change Q.c < lvl Q.z₀ Q.φ x at h2
    change Q.c - 1 / 100 < lvl Q.z₀ Q.φ p
    linarith

theorem lv_le_of_not_above {p : ℝ²} (h : ¬ Q.Above p) : Q.lv p ≤ Q.c + 3 := by
  by_contra h1
  exact h (Or.inl (not_le.1 h1))

theorem mem_up {T : Finset ℝ²} : T ∈ Q.up 𝒯 ↔ T ∈ 𝒯 ∧ AdmissibleF T ∧ centroid T ∈ Q.column ∧ ∃ p ∈ T, Q.Above p := by
  classical
  exact Finset.mem_filter

theorem up_subset : Q.up 𝒯 ⊆ 𝒯 := fun _ hT => (mem_up.1 hT).1

theorem mem_lowEdges {x : ℝ² × ℝ²} : x ∈ Q.lowEdges 𝒯 ↔ x ∈ bdry (Q.up 𝒯) ∧ ¬ Q.Above x.1 ∧ ¬ Q.Above x.2 := by
  classical
  exact Finset.mem_filter

/-- The centroid lies in the triangle. -/
theorem centroid_mem {T : Finset ℝ²} (h : T.card = 3) : centroid T ∈ hull T := by
  have h1 : centroid T = ∑ t ∈ T, (1 / 3 : ℝ) • t := by rw [centroid, Finset.smul_sum]
  rw [h1]
  refine (convex_convexHull ℝ _).sum_mem (fun _ _ => by norm_num) ?_ fun t ht => subset_convexHull ℝ _ (Finset.mem_coe.2 ht)
  rw [Finset.sum_const, h]
  norm_num

theorem Good.partner {a : ℝ²} (h : Q.Good Y 𝒯 a) : ∃ y ∈ Y, dist y a ≤ Q.σ :=
  h.mat.point a (self_mem_unitLattice _ _) (by rw [dist_self]; norm_num)

/-- **The triangles at a good site** are among the six of the lattice. -/
theorem Good.tri {a y : ℝ²} (h : Q.Good Y 𝒯 a) (hd : IsDelaunay Y 𝒯) (hya : dist y a ≤ Q.σ) {T : Finset ℝ²} (hT : T ∈ 𝒯) (hyT : y ∈ T) :
    AdmissibleF T ∧ ∃ k : ℕ, k < 6 ∧ ∃ p q, TriOf T y p q ∧ dist p (nbr Q.θ a k) ≤ Q.σ ∧ dist q (nbr Q.θ a (k + 1)) ≤ Q.σ := by
  have hA := h.adm T hT y hyT (by linarith [h.mat.small])
  exact ⟨hA, (hd.dtri hT).triangle_at_site h.mat hya hyT hA⟩

/-- **All six occur.** -/
theorem Good.six {a y : ℝ²} (h : Q.Good Y 𝒯 a) (hd : IsDelaunay Y 𝒯) (hy : y ∈ Y) (hya : dist y a ≤ Q.σ) (k : ℕ) :
    ∃ T ∈ 𝒯, AdmissibleF T ∧ ∃ p q, TriOf T y p q ∧ dist p (nbr Q.θ a k) ≤ Q.σ ∧ dist q (nbr Q.θ a (k + 1)) ≤ Q.σ := by
  obtain ⟨T, hT, p, q, h1, h2, h3⟩ := hd.six_triangles h.mat hy hya
    (fun T hT hyT => h.adm T hT y hyT (by linarith [h.mat.small])) k
  exact ⟨T, hT, h.adm T hT y h1.ha (by linarith [h.mat.small]), p, q, h1, h2, h3⟩

theorem Good.nbr_mem {a : ℝ²} (h : Q.Good Y 𝒯 a) (k : ℕ) : nbr Q.θ a k ∈ Q.lat := by
  have h1 := E99Hoop.nbr_mem Q.θ a k
  rwa [unitLattice_eq_of_mem h.site] at h1

/-- A point of `Y` near the line has a good partner or is within 2 of a site of `B`. -/
theorem GoodLevel.near (h : Q.GoodLevel Y 𝒯 B) {y : ℝ²} (hy : y ∈ Y) (h1 : |Q.lv y - Q.c| ≤ 11) (h2 : |Q.ps y| ≤ Q.ℓ / 2 + 3) :
    (∃ a, Q.Good Y 𝒯 a ∧ a ∉ B ∧ dist y a ≤ Q.σ) ∨ ∃ b ∈ B, dist y b ≤ 2 := by
  have key : ∀ x ∈ Q.lat, dist y x ≤ 1 + 1 / 100 → x ∉ B → Q.Good Y 𝒯 x := by
    intro x hx hd hB
    have k1 := abs_lvl_sub_le Q.z₀ Q.φ x y
    have k2 := abs_pos_sub_le Q.z₀ Q.φ x y
    rw [dist_comm] at k1 k2
    refine h.good x hx ?_ ?_ hB
    · have := abs_sub_le (Q.lv x) (Q.lv y) Q.c
      change |lvl Q.z₀ Q.φ x - lvl Q.z₀ Q.φ y| ≤ _ at k1
      change |lvl Q.z₀ Q.φ x - lvl Q.z₀ Q.φ y| + _ ≥ _ at this
      linarith
    · have := abs_sub_abs_le_abs_sub (Q.ps x) (Q.ps y)
      change |pos Q.z₀ Q.φ x - pos Q.z₀ Q.φ y| ≤ _ at k2
      change _ ≤ |pos Q.z₀ Q.φ x - pos Q.z₀ Q.φ y| at this
      linarith
  obtain ⟨s, hs, hd⟩ := unitLattice_cover Q.θ Q.o y
  by_cases hsB : s ∈ B
  · exact Or.inr ⟨s, hsB, by linarith⟩
  have hgs := key s hs (by linarith) hsB
  obtain ⟨x, hx, hdx⟩ := hgs.mat.site y hy (by linarith)
  rw [unitLattice_eq_of_mem hgs.site] at hx
  have hσ := h.σ1
  by_cases hxB : x ∈ B
  · exact Or.inr ⟨x, hxB, by linarith⟩
  · exact Or.inl ⟨x, key x hx (by linarith) hxB, hxB, hdx⟩

/-- **Low corners of `𝒯⁺` are near the line and near the column.** -/
theorem corner_near {T : Finset ℝ²} (hσ : Q.σ ≤ 1 / 100) (hd : IsDelaunay Y 𝒯) (hT : T ∈ Q.up 𝒯) {v : ℝ²} (hv : v ∈ T) (hnv : ¬ Q.Above v) :
    v ∈ Y ∧ Q.c - 2.01 ≤ Q.lv v ∧ Q.lv v ≤ Q.c + 3 ∧ |Q.ps v| ≤ Q.ℓ / 2 + 2 := by
  obtain ⟨hT, hA, hc, p, hp, hpa⟩ := mem_up.1 hT
  refine ⟨(hd.triple T hT).1 hv, ?_, lv_le_of_not_above hnv, ?_⟩
  · have h1 := hpa.lv_gt hσ
    have h2 := hA.dist_le_two hp hv
    have h3 := (abs_le.1 (abs_lvl_sub_le Q.z₀ Q.φ p v)).2
    change Q.lv p - Q.lv v ≤ _ at h3
    linarith
  · have h2 := hA.dist_le_two_of_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 hv)) (centroid_mem (hd.triple T hT).2.1)
    have h3 := abs_pos_sub_le Q.z₀ Q.φ v (centroid T)
    change |Q.ps v - Q.ps (centroid T)| ≤ _ at h3
    have h4 := abs_sub_abs_le_abs_sub (Q.ps v) (Q.ps (centroid T))
    have h5 : |Q.ps (centroid T)| ≤ Q.ℓ / 2 := hc
    linarith

/-- The two together. -/
theorem GoodLevel.corner (h : Q.GoodLevel Y 𝒯 B) {T : Finset ℝ²} (hT : T ∈ Q.up 𝒯) {v : ℝ²} (hv : v ∈ T) (hnv : ¬ Q.Above v) :
    (∃ a, Q.Good Y 𝒯 a ∧ a ∉ B ∧ dist v a ≤ Q.σ ∧ Q.lv a ≤ Q.c) ∨ ∃ b ∈ B, dist v b ≤ 2 := by
  obtain ⟨hy, h1, h2, h3⟩ := corner_near h.σ1 h.del hT hv hnv
  rcases h.near hy (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith) with ⟨a, ha, hB, hd⟩ | hb
  · exact Or.inl ⟨a, ha, hB, hd, not_lt.1 fun hlt => hnv ((above_iff h.σ1 ha.site hd).2 hlt)⟩
  · exact Or.inr hb

/-- All points of a triangle of `𝒯⁺` with a corner not above the cut are near the line. -/
theorem GoodLevel.lv_near (h : Q.GoodLevel Y 𝒯 B) {T : Finset ℝ²} (hT : T ∈ Q.up 𝒯) {v : ℝ²} (hv : v ∈ T) (hnv : ¬ Q.Above v)
    {x : ℝ²} (hx : x ∈ hull T) : |Q.lv x - Q.c| ≤ 6 ∧ |Q.ps x| ≤ Q.ℓ / 2 + 4 := by
  obtain ⟨-, h1, h2, h3⟩ := corner_near h.σ1 h.del hT hv hnv
  have h4 := (mem_up.1 hT).2.1.dist_le_two_of_mem hx (subset_convexHull ℝ _ (Finset.mem_coe.2 hv))
  have h5 := abs_le.1 (abs_lvl_sub_le Q.z₀ Q.φ x v)
  have h6 := abs_pos_sub_le Q.z₀ Q.φ x v
  have h7 := abs_sub_abs_le_abs_sub (Q.ps x) (Q.ps v)
  change _ ≤ Q.lv x - Q.lv v ∧ Q.lv x - Q.lv v ≤ _ at h5
  change |Q.ps x - Q.ps v| ≤ _ at h6
  exact ⟨abs_le.2 ⟨by linarith [h5.1], by linarith [h5.2]⟩, by linarith⟩

end Cut

end

end E99Hoop
