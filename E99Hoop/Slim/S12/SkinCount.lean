module

public import E99Hoop.Slim.S12.Statements
public import E99Hoop.Exchange.DTile
public import E99Hoop.Exchange.FiniteWallLat
public import E99Hoop.Zigzag.GeomBase

@[expose] public section

/-!
# The excess of a window against the cost of a stretch of the wall

Every triangle is entered from one corner `v` in one of two directions `d`, `-d`. The integral of the weight `W` over the two triangles of `v` is at least `√3/2` times
the ramp at `v` plus their excess. `W` is cut off at the row 14 of the upper lattice.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop.Slim.S12

noncomputable section

namespace Sk

variable {Y : Finset ℝ²} {𝒯 𝒮 : Finset (Finset ℝ²)} {F : ℝ² → ℝ} {T K s N : ℝ}

/-- The integrals over different triangles add up. -/
theorem sum_int (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) (hF : Integrable F) (h0 : ∀ z, 0 ≤ F z) : ∑ S ∈ 𝒮, ∫ z in hull S, F z ≤ ∫ z, F z := by
  rw [Finset.sum_congr rfl fun S _ => (setIntegral_congr_set (interior_ae_eq_of_null_frontier ((convex_convexHull ℝ _).addHaar_frontier volume))).symm,
    ← integral_biUnion_finset 𝒮 (fun S _ => isOpen_interior.measurableSet) (fun S hS S' hS' => h.disj S (h𝒮 hS) S' (h𝒮 hS')) fun S _ => hF.integrableOn]
  exact setIntegral_le_integral hF (.of_forall h0)

/-- At a site the two triangles are opposite unit triangles. -/
theorem good (h : IsDelaunay Y 𝒯) {θ : ℝ} {v d : ℝ²} (hm : Match Y θ v 0) (hv : v ∈ Y) (hA : ∀ S ∈ 𝒯, v ∈ S → AdmissibleF S) {S S' : Finset ℝ²}
    (hS : S ∈ 𝒯) (hS' : S' ∈ 𝒯) (h1 : Enters S v d) (h2 : Enters S' v (-d)) : ∃ k, hull S = utri θ v k ∧ hull S' = utri θ v (k + 3) := by
  obtain ⟨k, -, p, q, hT, hp, hq⟩ := (h.dtri hS).triangle_at_site hm (dist_self v).le h1.mem (hA S hS h1.mem)
  obtain ⟨S₁, hS₁, p', q', hT', hp', hq'⟩ := h.six_triangles hm hv (dist_self v).le hA (k + 3)
  obtain ⟨p₁, q₁, hT₁, c1, c2⟩ := h1
  obtain ⟨rfl, rfl⟩ := hT.unique_first hT₁
  rw [dist_le_zero] at hp hq hp' hq'
  subst hp hq hp' hq'
  have e : ∀ j : ℕ, nbr θ v (j + 3) - v = -(nbr θ v j - v) := fun j => by rw [nbr, nbr, add_sub_cancel_left, add_sub_cancel_left, e_opp]
  obtain rfl : S' = S₁ := h.enters_unique hS' hS₁ h2 ⟨_, _, hT', by rwa [e, cross_neg_left, cross_neg_right, neg_neg], by
    rwa [add_right_comm, e, cross_neg_left, cross_neg_right, neg_neg]⟩
  exact ⟨k, by rw [utri, ← hT.1], by rw [utri, ← hT'.1]⟩

/-- The weight. -/
def W (T K s N : ℝ) (z : ℝ²) : ℝ :=
  (Set.Ico s (s + N)).indicator (fun _ => (1 : ℝ)) (z 0) * (Set.Icc (-(T + K)) (7 * √3)).indicator (fun y => ramp T K (-y)) (z 1)

theorem W_eq (hK : 0 < K) {z : ℝ²} (h1 : s ≤ z 0) (h2 : z 0 < s + N) (h3 : z 1 ≤ 7 * √3) : W T K s N z = ramp T K (-z 1) := by
  rw [W, Set.indicator_of_mem (Set.mem_Ico.2 ⟨h1, h2⟩), one_mul]
  by_cases h : -(T + K) ≤ z 1
  · exact Set.indicator_of_mem (Set.mem_Icc.2 ⟨h, h3⟩) _
  · rw [Set.indicator_of_notMem (show z 1 ∉ Set.Icc (-(T + K)) (7 * √3) from fun h' => h h'.1), ramp_eq_zero hK (by linarith)]

theorem W_int (hT : 0 ≤ T) (hK : 0 < K) (hN : 0 ≤ N) : ∫ z, W T K s N z = N * (T + K / 2 + 7 * √3) := by
  have c := continuous_ramp T K
  have c2 : Continuous fun y => ramp T K (-y) := c.comp continuous_neg
  have h3 : 0 ≤ 7 * √3 := by positivity
  have h1 : ∫ y in -(7 * √3)..0, ramp T K y = 7 * √3 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun y hy => ramp_eq_one hK (by rw [Set.uIcc_of_le (by linarith)] at hy; linarith [hy.2])]
    simp
  unfold W
  rw [integral_stretch _ (c2.measurable.indicator measurableSet_Icc) s hN, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_neg (fun d => ramp T K d), neg_neg,
    ← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable _ 0) (c.intervalIntegrable 0 _), h1, integral_ramp hT hK le_rfl]
  ring

theorem le_ramp (hK : 0 < K) {x : ℝ} (h : T ≤ x) : (T + K - x) / K ≤ ramp T K x :=
  (le_min ((div_le_one hK).2 (by linarith)) le_rfl).trans (le_max_right _ _)

theorem le_int {c : ℝ} (S : Finset ℝ²) (hF : Integrable F) (h : ∀ z ∈ hull S, c ≤ F z) : c * triVol S ≤ ∫ z in hull S, F z :=
  setIntegral_ge_of_const_le_real (S.finite_toSet.isClosed_convexHull ℝ).measurableSet (volume_hull_ne_top S) h hF.integrableOn

/-- Two opposite triangles under a weight. -/
theorem pair {c : ℝ} {v : ℝ²} {S S' : Finset ℝ²} (hF : Integrable F) (h0 : ∀ z, 0 ≤ F z) (hv : ∀ z ∈ hull S, (2 : ℝ) • v - z ∈ hull S')
    (h : ∀ z ∈ hull S, c ≤ F z + F ((2 : ℝ) • v - z)) : c * triVol S ≤ (∫ z in hull S, F z) + ∫ z in hull S', F z := by
  have p := Measure.measurePreserving_sub_left (volume : Measure ℝ²) ((2 : ℝ) • v)
  have em := (Homeomorph.subLeft ((2 : ℝ) • v)).measurableEmbedding
  have i2 : Integrable fun z => F ((2 : ℝ) • v - z) := (p.integrable_comp_emb em).2 hF
  have h2 := le_int S (hF.add i2) h
  simp only [Pi.add_apply] at h2
  rw [integral_add hF.integrableOn i2.integrableOn] at h2
  refine h2.trans (add_le_add le_rfl ?_)
  rw [← p.setIntegral_preimage_emb em F (hull S')]
  exact setIntegral_mono_set i2.integrableOn (.of_forall fun z => h0 _) (.of_forall hv)

theorem co {p q : ℝ²} {r : ℝ} (h : dist p q ≤ r) : (q 0 - r ≤ p 0 ∧ p 0 ≤ q 0 + r) ∧ q 1 - r ≤ p 1 ∧ p 1 ≤ q 1 + r := by
  obtain ⟨h1, h2⟩ := LatK.abs_coord_le (p - q)
  rw [← dist_eq_norm, PiLp.sub_apply] at h1 h2
  have h1 := abs_le.1 (h1.trans h)
  have h2 := abs_le.1 (h2.trans h)
  exact by constructor <;> constructor <;> linarith

theorem height {v z : ℝ²} {k : ℕ} (h : z ∈ utri 0 v k) : z 1 ∈ Set.Icc (v 1 - √3 / 2) (v 1 + √3 / 2) := by
  have n : ∀ k, nbr 0 v k 1 ∈ Set.Icc (v 1 - √3 / 2) (v 1 + √3 / 2) := fun k => by
    have h1 := abs_le.1 (Zigzag.Ge.abs_sin_le k)
    rw [nbr, PiLp.add_apply, e_one_coord]
    constructor <;> linarith
  refine convexHull_min ?_ ((convex_Icc _ _).is_linear_preimage (f := fun z : ℝ² => z 1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩) h
  rintro x (rfl | rfl | rfl)
  exacts [by constructor <;> linarith [Real.sqrt_nonneg 3], n _, n _]

/-- What a point pays, and what it may miss. -/
def G (T K : ℝ) (v : ℝ²) : ℝ := if v 1 < 7 * √3 then 2 * ramp T K (-v 1) else 1
def er (T K : ℝ) (v : ℝ²) : ℝ := if -(T + 5) ≤ v 1 ∧ v 1 ≤ -(T - 2) then 28 / K else 0

theorem G_bd (T K : ℝ) (v : ℝ²) : 0 ≤ G T K v ∧ G T K v ≤ 2 := by
  unfold G
  split_ifs <;> constructor <;> linarith [ramp_nonneg T K (-v 1), ramp_le_one T K (-v 1)]

/-- **One point and its two triangles.** -/
theorem one (hT : 0 ≤ T) (hK : 0 < K) (hD : IsDelaunay Y 𝒯) (hF : Integrable F) (h0 : ∀ z, 0 ≤ F z) {v d : ℝ²} (hv : v ∈ Y) (h4 : v 1 ≤ 7 * √3)
    (hA : ∀ S ∈ 𝒯, v ∈ S → AdmissibleF S) (Fe : ∀ z : ℝ², v 0 - 2 ≤ z 0 → z 0 ≤ v 0 + 2 → z 1 ≤ 7 * √3 → F z = ramp T K (-z 1))
    (lo : v 1 < -(T + 5) → ∃ θ, Match Y θ v 0) (hi : 5 < v 1 → Match Y 0 v 0 ∧ v ∈ unitLattice 0 0) {S S' : Finset ℝ²} (hS : S ∈ 𝒯) (hS' : S' ∈ 𝒯)
    (hE : Enters S v d) (hE' : Enters S' v (-d)) : √3 / 4 * G T K v + (exF S + exF S') - er T K v ≤ (∫ z in hull S, F z) + ∫ z in hull S', F z := by
  have q1 : 1.732 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have e0 : 0 ≤ er T K v := by unfold er; split_ifs <;> positivity
  unfold exF
  by_cases c : -(T + 5) ≤ v 1 ∧ v 1 ≤ 5
  · have low : ∀ x ≤ 2 - v 1, 1 - er T K v / 4 ≤ ramp T K x := fun x hx => by
      by_cases c2 : x ≤ T
      · rw [ramp_eq_one hK c2]
        linarith
      · refine le_trans ?_ (le_ramp hK (not_le.1 c2).le)
        rw [er, if_pos ⟨c.1, by linarith⟩, le_div_iff₀ hK, show (1 - 28 / K / 4) * K = K - 7 by field_simp; ring]
        linarith [c.1]
    have key : ∀ S ∈ 𝒯, v ∈ S → triVol S - er T K v / 2 ≤ ∫ z in hull S, F z := fun S hS hvS => by
      obtain ⟨a, b, c', h⟩ := hD.exists_triOf hS
      have d2 := fun t ht => (dist_eq_norm t a).symm.trans_le ((hA S hS hvS).dist_le_two ht h.ha)
      have h1 := (le_abs_self _).trans ((abs_cross_le (b - a) (c' - a)).trans (mul_le_mul (d2 b h.hb) (d2 c' h.hc) (norm_nonneg _) zero_le_two))
      have h2 : triVol S = cross (b - a) (c' - a) / 2 := h.triVol_eq_ori
      have h7 := le_int S (c := 1 - er T K v / 4) hF fun z hz => by
        obtain ⟨⟨a1, a2⟩, a3, a4⟩ := co ((hA S hS hvS).dist_le_two_of_mem hz (subset_convexHull ℝ _ hvS))
        rw [Fe z a1 a2 (by linarith)]
        exact low _ (by linarith)
      linarith [mul_le_mul_of_nonneg_left (show triVol S ≤ 2 by linarith) e0]
    linarith [key S hS hE.mem, key S' hS' hE'.mem, mul_le_mul_of_nonneg_left (G_bd T K v).2 (show 0 ≤ √3 / 4 by positivity)]
  · have site : ∀ θ, Match Y θ v 0 → (∀ k, ∀ z ∈ utri θ v k, G T K v ≤ F z + F ((2 : ℝ) • v - z)) →
        √3 / 4 * G T K v + (triVol S - √3 / 4 + (triVol S' - √3 / 4)) - er T K v ≤ (∫ z in hull S, F z) + ∫ z in hull S', F z := fun θ hm h5 => by
      obtain ⟨k, h6, h7⟩ := good hD hm hv hA hS hS' hE hE'
      have vo : ∀ (S : Finset ℝ²) (k : ℕ), hull S = utri θ v k → triVol S = √3 / 4 := fun S k h =>
        (congrArg (fun A => (volume A).toReal) h).trans (by simp only [volume_utri, ENNReal.toReal_ofReal (show 0 ≤ √3 / 4 by positivity)])
      have h8 := pair hF h0 (v := v) (S := S) (S' := S') (fun z hz => by
        rw [h7, Exchange.DTile.mem_utri_iff, show (2 : ℝ) • v - z - v = -(z - v) by module]
        rw [h6, Exchange.DTile.mem_utri_iff] at hz
        exact Exchange.DTile.neg_mem_utri hz) fun z hz => h5 k z (h6 ▸ hz)
      rw [vo S k h6] at h8
      rw [vo S k h6, vo S' _ h7]
      linarith
    have r2 : ∀ (z : ℝ²) (i : Fin 2), ((2 : ℝ) • v - z) i = 2 * v i - z i := fun _ _ => rfl
    have F2 : ∀ (θ : ℝ) (k : ℕ), ∀ z ∈ utri θ v k, (z 1 ≤ 7 * √3 → F z = ramp T K (-z 1)) ∧
        (2 * v 1 - z 1 ≤ 7 * √3 → F ((2 : ℝ) • v - z) = ramp T K (-(2 * v 1 - z 1))) ∧ v 1 - 1 ≤ z 1 ∧ z 1 ≤ v 1 + 1 := fun θ k z hz => by
      obtain ⟨⟨a1, a2⟩, a3⟩ := co (dist_le_of_mem_utri hz)
      exact ⟨Fe z (by linarith) (by linarith), Fe _ (by rw [r2]; linarith) (by rw [r2]; linarith), a3⟩
    by_cases c1 : v 1 ≤ 5
    · have c2 : v 1 < -(T + 5) := not_le.1 fun h => c ⟨h, c1⟩
      obtain ⟨θ, hm⟩ := lo c2
      refine site θ hm fun k z hz => ?_
      obtain ⟨g1, g2, a3, a4⟩ := F2 θ k z hz
      rw [G, if_pos (by linarith), g1 (by linarith), g2 (by linarith)]
      have b1 := le_ramp hK (T := T) (x := -z 1) (by linarith)
      have b2 := le_ramp hK (T := T) (x := -(2 * v 1 - z 1)) (by linarith)
      have b4 : 2 * ((T + K - -v 1) / K) = (T + K - -z 1) / K + (T + K - -(2 * v 1 - z 1)) / K := by ring
      have b3 : ramp T K (-v 1) ≤ max 0 ((T + K - -v 1) / K) := max_le_max le_rfl (min_le_right _ _)
      rcases le_max_iff.1 b3 with b3 | b3
      · linarith [ramp_nonneg T K (-z 1), ramp_nonneg T K (-(2 * v 1 - z 1))]
      · linarith
    · obtain ⟨hm, hvL⟩ := hi (not_le.1 c1)
      refine site 0 hm fun k z hz => ?_
      obtain ⟨g1, g2, a3, a4⟩ := F2 0 k z hz
      obtain ⟨a5, a6⟩ := height hz
      rw [ramp_eq_one hK (by linarith)] at g1 g2
      by_cases c3 : v 1 < 7 * √3
      · obtain ⟨n, hn⟩ := Zigzag.Ge.site_height hvL
        have hn1 : (n : ℝ) < 14 := by nlinarith
        have hn2 : (n : ℝ) ≤ 13 := by exact_mod_cast Int.lt_add_one_iff.1 (show n < 13 + 1 by exact_mod_cast hn1)
        have hn3 : v 1 ≤ 13 * (√3 / 2) := by rw [hn]; nlinarith
        rw [g1 (by linarith), g2 (by linarith)]
        linarith [(G_bd T K v).2]
      · rw [G, if_neg c3]
        rcases le_total (z 1) (v 1) with b | b
        · linarith [g1 (by linarith), h0 ((2 : ℝ) • v - z)]
        · linarith [g2 (by linarith), h0 z]

/-- The rows 1 to 14 over the stretch. -/
theorem rows {V : Finset ℝ²} (hT : 0 ≤ T) (hK : 0 < K) (h : ∀ p ∈ unitLattice 0 0, 0 < p 1 → s ≤ p 0 → p 0 ≤ s + N → p 1 ≤ 7 * √3 → p ∈ V) :
    27 * (N - 1) ≤ ∑ v ∈ V with 0 < v 1, G T K v := by
  classical
  have h3 : 0 < √3 := by positivity
  set φ : ℕ × ℕ → ℝ² := fun j => 0 + (((⌈s - (j.1 + 1) / 2⌉ + j.2 : ℤ) : ℝ) • e 0 + ((j.1 + 1 : ℤ) : ℝ) • e (0 + π / 3)) with hφ
  have e0 : ∀ i j, φ (i, j) 0 = ⌈s - (i + 1) / 2⌉ + j + (i + 1) / 2 := fun i j => by simp [hφ]; ring
  have e1 : ∀ i j, φ (i, j) 1 = (i + 1) * (√3 / 2) := fun i j => by simp [hφ]
  have hi : Set.InjOn φ (Finset.range 14 ×ˢ Finset.range ⌊N⌋₊ : Finset (ℕ × ℕ)) := by
    rintro ⟨i, j⟩ - ⟨k, l⟩ - h
    obtain ⟨h1, h2⟩ := lat_coord_unique (add_left_cancel h)
    obtain rfl : i = k := by simpa using h2
    simpa using h1
  have hs : (Finset.range 14 ×ˢ Finset.range ⌊N⌋₊).image φ ⊆ V.filter fun v => 0 < v 1 := fun v hv => by
    obtain ⟨⟨i, j⟩, hj, rfl⟩ := Finset.mem_image.1 hv
    simp only [Finset.mem_product, Finset.mem_range] at hj
    have h6 : (i : ℝ) + 1 ≤ 14 := by exact_mod_cast hj.1
    have h7 := (Nat.le_floor_iff' j.succ_ne_zero).1 hj.2
    push_cast at h7
    have h8 : 0 < φ (i, j) 1 := by rw [e1]; positivity
    refine Finset.mem_filter.2 ⟨h _ ⟨_, _, rfl⟩ h8 ?_ ?_ (by rw [e1]; nlinarith), h8⟩ <;> rw [e0] <;>
      linarith [Int.le_ceil (s - ((i : ℝ) + 1) / 2), Int.ceil_lt_add_one (s - ((i : ℝ) + 1) / 2), j.cast_nonneg (α := ℝ)]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs fun v _ _ => (G_bd T K v).1)
  have g : ∀ i j, G T K (φ (i, j)) = if i < 13 then 2 else 1 := fun i j => by
    rw [G, e1, ramp_eq_one hK (by nlinarith [show 0 ≤ ((i : ℝ) + 1) * (√3 / 2) by positivity]), mul_one]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · exact_mod_cast (show (i : ℝ) < 13 by nlinarith)
    · nlinarith [show (i : ℝ) < 13 by exact_mod_cast h]
  rw [Finset.sum_image hi, Finset.sum_product]
  simp only [g, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← Finset.mul_sum, show ∑ i ∈ Finset.range 14, (if i < 13 then 2 else 1 : ℝ) = 27 by norm_num [Finset.sum_range_succ]]
  linarith [Nat.lt_floor_add_one N]

end Sk

open Sk

/-- **The excess of a window** is at most the cost of the stretch of the wall. -/
theorem skinCount : SkinCount := by
  classical
  refine ⟨20000, by norm_num, fun τ o X Y 𝒯 T K s N hT hK hN hX hY hD hC hP => ?_⟩
  have k0 : 0 < K := by linarith
  have q1 : 1.732 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have q2 : √3 < 1.7321 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  obtain ⟨d, -, hd⟩ := exists_genDir Y isOpen_univ Set.univ_nonempty
  set F := W T K (s - 6) (N + 12)
  have h0 : ∀ z, 0 ≤ F z := fun z => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Set.indicator_nonneg (fun _ _ => ramp_nonneg _ _ _) _)
  have hFi : ∫ z, F z = (N + 12) * (T + K / 2 + 7 * √3) := W_int hT k0 (by linarith)
  have hF : Integrable F := .of_integral_ne_zero (by rw [hFi]; positivity)
  set V := Y.filter fun v => (s - 3 ≤ v 0 ∧ v 0 ≤ s + N + 3) ∧ -(T + K + 10) ≤ v 1 ∧ v 1 ≤ 7 * √3
  have mV : ∀ v, v ∈ V ↔ v ∈ Y ∧ (s - 3 ≤ v 0 ∧ v 0 ≤ s + N + 3) ∧ -(T + K + 10) ≤ v 1 ∧ v 1 ≤ 7 * √3 := fun v => Finset.mem_filter
  have bx : ∀ v ∈ V, ∀ y, dist y v ≤ 3 → (s - 20 ≤ y 0 ∧ y 0 ≤ s + N + 20) ∧ -(T + K + 20) ≤ y 1 ∧ y 1 ≤ 20 := fun v hv y hy => by
    obtain ⟨-, ⟨h1, h2⟩, h3, h4⟩ := (mV v).1 hv
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := co hy
    exact by constructor <;> constructor <;> linarith
  have adm : ∀ v ∈ V, ∀ S ∈ 𝒯, v ∈ S → AdmissibleF S := fun v hv S hS hvS => hC.1 S hS ⟨v, subset_convexHull ℝ _ hvS, bx v hv v (by simp)⟩
  -- the two triangles of a point
  set c : Bool → ℝ² := fun b => cond b d (-d)
  have ht : ∀ v ∈ V, ∀ b, ∃ S ∈ 𝒯, Enters S v (c b) := fun v hv b => by
    refine (hD.exists_enters_iff (by cases b; exacts [hd.neg, hd]) ((mV v).1 hv).1).2 ⟨1 / (‖c b‖ + 1), by positivity, ?_⟩
    rw [← hD.cover]
    refine hC.2 (bx v hv _ (le_trans ?_ (by norm_num : (1 : ℝ) ≤ 3)))
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div, div_le_one (by positivity)]
    linarith
  choose! t ht1 ht2 using ht
  have uq : ∀ S ∈ 𝒯, ∃ p₀ : ℝ² × Bool, Enters S p₀.1 (c p₀.2) ∧ ∀ v b, Enters S v (c b) → (v, b) = p₀ := fun S hS => by
    obtain ⟨_, _, _, h⟩ := hD.exists_triOf hS
    obtain ⟨v, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ := exists_enters h (hD.triple S hS).1 hd
    · exact ⟨(v, true), h1, by rintro w (_ | _) h4; exacts [absurd h4 (h3 w), by rw [h2 w h4]]⟩
    · exact ⟨(v, false), h1, by rintro w (_ | _) h4; exacts [by rw [h2 w h4], absurd h4 (h3 w)]⟩
  set 𝒮 := (V ×ˢ Finset.univ).image fun p : ℝ² × Bool => t p.1 p.2
  have m𝒮 : ∀ S ∈ 𝒮, ∃ v ∈ V, ∃ b, t v b = S := fun S hS => by
    obtain ⟨p, hp, h⟩ := Finset.mem_image.1 hS
    exact ⟨p.1, (Finset.mem_product.1 hp).1, p.2, h⟩
  have sm : ∀ f : Finset ℝ² → ℝ, ∑ S ∈ 𝒮, f S = ∑ v ∈ V, (f (t v true) + f (t v false)) := fun f => by
    have inj : Set.InjOn (fun p : ℝ² × Bool => t p.1 p.2) (V ×ˢ Finset.univ : Finset (ℝ² × Bool)) := fun p hp q hq (hpq : t p.1 p.2 = t q.1 q.2) => by
      have hp := (Finset.mem_product.1 hp).1
      obtain ⟨p₀, -, h⟩ := uq _ (ht1 _ hp p.2)
      exact (h _ _ (ht2 _ hp p.2)).trans (h _ _ (hpq ▸ ht2 _ (Finset.mem_product.1 hq).1 q.2)).symm
    rw [Finset.sum_image inj, Finset.sum_product]
    simp only [Fintype.sum_bool]
  have tot := sum_int hD (𝒮 := 𝒮) (fun S hS => by obtain ⟨v, hv, b, rfl⟩ := m𝒮 S hS; exact ht1 v hv b) hF h0
  rw [sm, hFi] at tot
  -- the window
  have win : ∀ U : Set ℝ², (∀ z ∈ U, (s ≤ z 0 ∧ z 0 ≤ s + N) ∧ -(T + 8) ≤ z 1 ∧ z 1 ≤ 8) → exIn 𝒯 U ≤ ∑ v ∈ V, (exF (t v true) + exF (t v false)) := fun U hU => by
    rw [← sm, exIn]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun S hS _ => ?_
    · obtain ⟨hS, h⟩ := Finset.mem_filter.1 hS
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hU _ h
      have hc := Cut.centroid_mem (hD.triple S hS).2.1
      have hA := hC.1 S hS ⟨_, hc, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      obtain ⟨p, hE, -⟩ := uq S hS
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := co (hA.dist_le_two_of_mem (subset_convexHull ℝ _ hE.mem) hc)
      have hp : p.1 ∈ V := (mV _).2 ⟨(hD.triple S hS).1 hE.mem, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      exact Finset.mem_image.2 ⟨p, by simp [hp], hD.enters_unique (ht1 _ hp _) hS (ht2 _ hp _) hE⟩
    · obtain ⟨v, hv, b, rfl⟩ := m𝒮 S hS
      exact (adm v hv _ (ht1 v hv b) (ht2 v hv b).mem).exF_nonneg
  -- one point
  have on : ∀ v ∈ V, √3 / 4 * G T K v + (exF (t v true) + exF (t v false)) - er T K v ≤ (∫ z in hull (t v true), F z) + ∫ z in hull (t v false), F z := by
    intro v hv
    obtain ⟨hvY, ⟨h1, h2⟩, h3, h4⟩ := (mV v).1 hv
    have nr : ∀ y, dist y v ≤ 3 → _ := fun y hy => have h := bx v hv y hy; hP y h.1.1 h.1.2 h.2.1 h.2.2
    have mat : ∀ θ o, v ∈ unitLattice θ o → (∀ y, dist y v ≤ 3 → (y ∈ Y ↔ y ∈ unitLattice θ o)) → Match Y θ v 0 := fun θ o hv h => by
      rw [← unitLattice_eq_of_mem hv] at h
      exact ⟨by norm_num, fun y hy hd => ⟨y, (h y hd).1 hy, by simp⟩, fun x hx hd => ⟨x, (h x (by linarith)).2 hx, by simp⟩⟩
    have nv := (nr v (by simp)).2
    refine one hT k0 hD hF h0 hvY h4 (adm v hv) (fun z a1 a2 => W_eq k0 (by linarith) (by linarith))
      (fun c => ⟨τ, mat τ o (nv.1 hvY (by linarith)) fun y hy => ?_⟩) (fun c => ⟨mat 0 0 (nv.2 hvY (by linarith)) fun y hy => ?_, nv.2 hvY (by linarith)⟩)
      (ht1 v hv _) (ht1 v hv _) (ht2 v hv true) (ht2 v hv false) <;> obtain ⟨-, a3, a4⟩ := co hy <;> obtain ⟨b1, b2, b3⟩ := nr y hy
    · exact ⟨fun h => b2 h (by linarith), fun h => b1 (.inl ((hX.2.2 y (by linarith)).2 h))⟩
    · exact ⟨fun h => b3 h (by linarith), fun h => b1 (.inr ⟨h, by linarith⟩)⟩
  -- the points of the wall and of the rows
  have ad : ∀ p : ℝ², (p ∈ X ∨ p ∈ unitLattice 0 0 ∧ 0 < p 1) → s ≤ p 0 → p 0 ≤ s + N → -(T + K) ≤ p 1 → p 1 ≤ 7 * √3 → p ∈ V := fun p hp a1 a2 a3 a4 =>
    (mV p).2 ⟨(hP p (by linarith) (by linarith) (by linarith) (by linarith)).1 hp, ⟨by linarith, by linarith⟩, by linarith, a4⟩
  have cnt : 2 * ∑ᶠ p ∈ strip X s N (T + K), ramp T K (-p 1) + 27 * (N - 1) ≤ ∑ v ∈ V, G T K v := by
    have h1 : strip X s N (T + K) = ((V.filter fun v => ¬ 0 < v 1).filter (· ∈ strip X s N (T + K)) : Finset ℝ²) := by
      ext p
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter]
      refine ⟨fun h => ⟨⟨?_, (hX.2.1 p h.1).not_gt⟩, h⟩, fun h => h.2⟩
      exact ad p (.inl h.1) h.2.1 h.2.2.1.le h.2.2.2 ((hX.2.1 p h.1).trans (by positivity))
    rw [← Finset.sum_filter_add_sum_filter_not V fun v => 0 < v 1, h1, finsum_mem_coe_finset, Finset.mul_sum, add_comm]
    refine add_le_add (rows (s := s) hT k0 fun p hp a1 a2 a3 a4 => ad p (.inr ⟨hp, a1⟩) a2 a3 (by linarith) a4) ?_
    refine le_trans (Finset.sum_le_sum fun p hp => ?_) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ => (G_bd T K v).1)
    have := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
    rw [G, if_pos (by linarith)]
  have err : ∑ v ∈ V, er T K v ≤ 1200 * (N / K) + 9000 := by
    have h1 : ((V.filter fun v => -(T + 5) ≤ v 1 ∧ v 1 ≤ -(T - 2)).card : ℝ) ≤ 4 / 3 * ((N + 6 + 1) * (7 + 1)) := by
      refine card_rect_le (x₀ := s - 3) (y₀ := -(T + 5)) (hY.mono fun x hx => ((mV x).1 (Finset.mem_filter.1 hx).1).1) (by linarith) (by norm_num) fun x hx => ?_
      obtain ⟨hx, hk⟩ := Finset.mem_filter.1 hx
      obtain ⟨-, ⟨h2, h3⟩, -⟩ := (mV x).1 hx
      exact ⟨⟨h2, by linarith⟩, hk.1, by linarith [hk.2]⟩
    unfold er
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    rw [show 4 / 3 * ((N + 6 + 1) * (7 + 1)) * (28 / K) = 896 / 3 * (N / K) + 6272 / 3 * (1 / K) by ring]
    linarith [show 0 ≤ N / K by positivity, (div_le_one k0).2 hK]
  have h1 := (Finset.sum_le_sum on).trans tot
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have h2 := mul_le_mul_of_nonneg_left cnt (show 0 ≤ √3 / 4 by positivity)
  have h3 : 0 ≤ N / K := by positivity
  refine (win _ fun _ h => h).trans ?_
  rw [stretchCost]
  nlinarith

end

end E99Hoop.Slim.S12
