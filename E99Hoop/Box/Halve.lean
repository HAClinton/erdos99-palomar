module

public import E99Hoop.Box.Collar
public import E99Hoop.Box.BoxLimitMain
public import E99Hoop.Cut.Good

@[expose] public section

/-!
# The halving, 9.8 (e) (Lean push HBOX)

`halves`: if the mass of a limit of good boxes lies between two levels `lo ≤ hi` (`VertStrip`), then for large `n` the two halves of the box, cut to a height of at most
`(hi - lo + 2) ℓ`, are good for the same parameters.

* `Ha.one_lattice`: where the limit has no mass between two levels, one lattice fits on the whole zone, sides and top included, with as small a misfit as wanted.
* `Ha.zone_small`: closed zones without mass have excess `o(ℓ)`.
* `Ha.dir_close`: the direction of that lattice, against the lattice of the old collar, by D5 on a disk of radius `3κ/10`.

Rows proposed (the registry holds the reviewed verdict): none of its own; it serves `GAINR:BOX`.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Box

noncomputable section

namespace Ha

/-- The closed zone of width `ℓ` between the levels `y₁ ℓ` and `y₂ ℓ` over the corner `a`. -/
def zone (a : ℝ²) (ℓ y₁ y₂ : ℝ) : Set ℝ² := {z | 0 ≤ z 0 - a 0 ∧ z 0 - a 0 ≤ ℓ ∧ y₁ * ℓ ≤ z 1 - a 1 ∧ z 1 - a 1 ≤ y₂ * ℓ}

/-- Points of a 1-separated set in a closed rectangle. -/
theorem count_rect {X : Set ℝ²} (hX : Sep X) {p q A H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H) :
    ∃ S : Finset ℝ², (S.card : ℝ) ≤ (4 * A + 3) * (4 * H + 3) ∧ ∀ z ∈ X, |z 0 - p| ≤ A → |z 1 - q| ≤ H → z ∈ S := by
  have hb : Bornology.IsBounded {z : ℝ² | |z 0 - p| ≤ A ∧ |z 1 - q| ≤ H} := by
    refine (Metric.isBounded_closedBall (x := (!₂[p, q] : ℝ²)) (r := A + H)).subset fun z hz => ?_
    rw [Metric.mem_closedBall]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [dist_sq_eq]
    have h1 := sq_le_sq' (abs_le.1 hz.1).1 (abs_le.1 hz.1).2
    have h2 := sq_le_sq' (abs_le.1 hz.2).1 (abs_le.1 hz.2).2
    simp
    nlinarith [mul_nonneg hA hH]
  have hf := hX.finite_inter hb
  refine ⟨hf.toFinset, ?_, fun z hz h1 h2 => hf.mem_toFinset.2 ⟨hz, h1, h2⟩⟩
  refine card_sep_rect_le (z₀ := 0) (φ := 0) (p₀ := p) (l₀ := q) (hX.mono fun z hz => (hf.mem_toFinset.1 hz).1) hA hH fun z hz => ?_
  have h1 := (hf.mem_toFinset.1 hz).2
  simpa [Price.pos_eq, Price.lvl_eq] using h1

/-- A fit extends to a larger set at the price of the points and sites in the difference. -/
theorem fits_extend {L Y W V Z : Set ℝ²} {σ m m₁ : ℝ} (h : Fits L Y W σ m) (hV : V ⊆ W ∪ Z) (hY : ∃ S : Finset ℝ², (S.card : ℝ) ≤ m₁ ∧ Y ∩ Z ⊆ S)
    (hL : ∃ S : Finset ℝ², (S.card : ℝ) ≤ m₁ ∧ L ∩ Z ⊆ S) : Fits L Y V σ (m + m₁) := by
  classical
  obtain ⟨B, B', h1, h2, h3, h4⟩ := h
  obtain ⟨S, s1, s2⟩ := hY
  obtain ⟨S', t1, t2⟩ := hL
  have hc : ∀ {P Q : Finset ℝ²}, (P.card : ℝ) ≤ m → (Q.card : ℝ) ≤ m₁ → ((P ∪ Q).card : ℝ) ≤ m + m₁ := fun {P Q} hP hQ => by
    have : ((P ∪ Q).card : ℝ) ≤ P.card + Q.card := by exact_mod_cast Finset.card_union_le P Q
    linarith
  refine ⟨B ∪ S, B' ∪ S', hc h1 s1, hc h2 t1, fun y hy hyB => ?_, fun x hx hxB => ?_⟩
  · rw [Finset.mem_union, not_or] at hyB
    rcases hV hy.2 with h5 | h5
    · exact h3 y ⟨hy.1, h5⟩ hyB.1
    · exact absurd (s2 ⟨hy.1, h5⟩) hyB.2
  · rw [Finset.mem_union, not_or] at hxB
    rcases hV hx.2 with h5 | h5
    · exact h4 x ⟨hx.1, h5⟩ hxB.1
    · exact absurd (t2 ⟨hx.1, h5⟩) hxB.2

/-- The margins left out by the slab. -/
def margin (a : ℝ²) (ℓ y₁ y₂ δ : ℝ) : Set ℝ² :=
  {z | |z 0 - (a 0 + δ * ℓ)| ≤ δ * ℓ ∧ |z 1 - (a 1 + 100 * ℓ)| ≤ 101 * ℓ} ∪ {z | |z 0 - (a 0 + (1 - δ) * ℓ)| ≤ δ * ℓ ∧ |z 1 - (a 1 + 100 * ℓ)| ≤ 101 * ℓ} ∪
    ({z | |z 0 - (a 0 + ℓ / 2)| ≤ ℓ / 2 ∧ |z 1 - (a 1 + (y₁ + δ) * ℓ)| ≤ δ * ℓ} ∪ {z | |z 0 - (a 0 + ℓ / 2)| ≤ ℓ / 2 ∧ |z 1 - (a 1 + y₂ * ℓ)| ≤ 2 * δ * ℓ})

theorem count_margin {X : Set ℝ²} (hX : Sep X) (a : ℝ²) (y₁ y₂ : ℝ) {ℓ δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hℓ : 3 ≤ δ * ℓ) :
    ∃ S : Finset ℝ², (S.card : ℝ) ≤ 5000 * δ * ℓ ^ 2 ∧ X ∩ margin a ℓ y₁ y₂ δ ⊆ S := by
  classical
  have hℓ0 : 0 < ℓ := pos_of_mul_pos_right (by linarith) hδ.le
  have hℓ3 : 3 ≤ ℓ := hℓ.trans (mul_le_of_le_one_left hℓ0.le hδ1)
  have hd : 0 ≤ δ * ℓ := by linarith
  obtain ⟨S₁, c₁, h₁⟩ := count_rect hX (p := a 0 + δ * ℓ) (q := a 1 + 100 * ℓ) hd (show 0 ≤ 101 * ℓ by linarith)
  obtain ⟨S₂, c₂, h₂⟩ := count_rect hX (p := a 0 + (1 - δ) * ℓ) (q := a 1 + 100 * ℓ) hd (show 0 ≤ 101 * ℓ by linarith)
  obtain ⟨S₃, c₃, h₃⟩ := count_rect hX (p := a 0 + ℓ / 2) (q := a 1 + (y₁ + δ) * ℓ) (show 0 ≤ ℓ / 2 by linarith) hd
  obtain ⟨S₄, c₄, h₄⟩ := count_rect hX (p := a 0 + ℓ / 2) (q := a 1 + y₂ * ℓ) (show 0 ≤ ℓ / 2 by linarith) (show 0 ≤ 2 * δ * ℓ by linarith)
  refine ⟨S₁ ∪ S₂ ∪ (S₃ ∪ S₄), ?_, ?_⟩
  · have e1 : ((S₁ ∪ S₂ ∪ (S₃ ∪ S₄)).card : ℝ) ≤ S₁.card + S₂.card + (S₃.card + S₄.card) := by
      have := (Finset.card_union_le (S₁ ∪ S₂) (S₃ ∪ S₄)).trans (add_le_add (Finset.card_union_le S₁ S₂) (Finset.card_union_le S₃ S₄))
      exact_mod_cast this
    have e2 : (4 * (δ * ℓ) + 3) * (4 * (101 * ℓ) + 3) ≤ 5 * (δ * ℓ) * (405 * ℓ) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have e3 : (4 * (ℓ / 2) + 3) * (4 * (δ * ℓ) + 3) ≤ 3 * ℓ * (5 * (δ * ℓ)) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have e4 : (4 * (ℓ / 2) + 3) * (4 * (2 * δ * ℓ) + 3) ≤ 3 * ℓ * (9 * (δ * ℓ)) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have e5 : 0 ≤ δ * ℓ ^ 2 := by positivity
    nlinarith
  · rintro z ⟨hz, (h | h) | (h | h)⟩
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (h₁ z hz h.1 h.2)))
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (h₂ z hz h.1 h.2)))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_union_left _ (h₃ z hz h.1 h.2)))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_union_right _ (h₄ z hz h.1 h.2)))

variable {κ b M Hb : ℝ} {Y : ℕ → Finset ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {a : ℕ → ℝ²} {ℓ H x : ℕ → ℝ} {μ : Measure ℝ²} [IsFiniteMeasure μ]

/-- **One lattice on a zone without mass**, up to the sides, the bottom and the top. -/
theorem one_lattice (hcol : CollarFits) (hL : Lim (rect Hb) ℓ Y a tri μ) (K : Classes (rect Hb) ℓ Y a μ) {y₁ y₂ : ℝ} (h0 : 0 ≤ y₁) (h12 : y₁ < y₂) (h2 : y₂ ≤ Hb)
    (hHb : Hb ≤ 200) (hμ : μ (band y₁ y₂) = 0) {δs : ℕ → ℝ} (hδs : Tendsto δs atTop (𝓝 0)) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ d : ℕ → ℝ, ∀ᶠ n in atTop, ∃ oL : ℝ², Fits (unitLattice (d n) oL) (Y n : Set ℝ²) (zone (a n) (ℓ n) y₁ (y₂ + δs n)) σ (ε * ℓ n ^ 2) := by
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3⟩ : ∃ δ > 0, δ ≤ 1 / 16 ∧ δ ≤ (y₂ - y₁) / 8 ∧ δ ≤ ε / 10000 :=
    ⟨min (1 / 16) (min ((y₂ - y₁) / 8) (ε / 10000)), lt_min (by norm_num) (lt_min (by linarith) (by positivity)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨ϑ, hϑ, h3⟩ := hcol (1 / 2 - 2 * δ) (2 * δ) (y₂ - y₁ - 2 * δ) δ (by linarith) (by linarith) hδ σ hσ (ε / 2) (by positivity)
  have hsub : slab !₂[1 / 2, y₁] 0 ((1 / 2 - 2 * δ + δ) * 1) ((2 * δ - δ) * 1) ((y₂ - y₁ - 2 * δ + δ) * 1) ⊆ band y₁ y₂ := by
    intro z hz
    rw [mem_slab, Price.pos_eq, Price.lvl_eq, abs_le] at hz
    simp at hz
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hz
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hband : band y₁ y₂ ⊆ rect Hb := fun z hz => ⟨hz.1, hz.2.1, h0.trans_lt hz.2.2.1, hz.2.2.2.trans_le h2⟩
  obtain ⟨d, hd, -⟩ := h3 hL K !₂[1 / 2, y₁] 0 1 one_pos (hsub.trans hband) (by
    rw [measureReal_def, measure_mono_null hsub hμ]
    simpa using hϑ)
  refine ⟨d, ?_⟩
  filter_upwards [hd, hL.top.eventually_ge_atTop (3 / δ), hδs.eventually (Metric.ball_mem_nhds 0 hδ)] with n ⟨oL, hn⟩ h4 h5
  rw [Real.dist_eq, sub_zero, abs_lt] at h5
  rw [div_le_iff₀ hδ, mul_comm] at h4
  have hℓ : 0 < ℓ n := pos_of_mul_pos_right (by linarith) hδ.le
  have h6 := fits_extend hn (V := zone (a n) (ℓ n) y₁ (y₂ + δs n)) (Z := margin (a n) (ℓ n) y₁ y₂ δ) ?_
    (count_margin (hL.sep n) (a n) y₁ y₂ hδ (by linarith) h4) (count_margin (sep_unitLattice _ _) (a n) y₁ y₂ hδ (by linarith) h4)
  · refine ⟨oL, h6.mono subset_rfl le_rfl ?_⟩
    have := mul_le_mul_of_nonneg_right hδ3 (sq_nonneg (ℓ n))
    nlinarith
  · intro z hz
    obtain ⟨a1, a2, a3, a4⟩ := hz
    have k1 : 0 < δ * ℓ n := by linarith
    have k2 : δs n * ℓ n ≤ δ * ℓ n := mul_le_mul_of_nonneg_right h5.2.le hℓ.le
    have k3 : 0 ≤ y₁ * ℓ n := mul_nonneg h0 hℓ.le
    have k4 : y₂ * ℓ n ≤ 200 * ℓ n := mul_le_mul_of_nonneg_right (h2.trans hHb) hℓ.le
    have k5 : δ * ℓ n ≤ 1 / 16 * ℓ n := mul_le_mul_of_nonneg_right hδ1 hℓ.le
    rw [add_mul] at a4
    by_cases b1 : z 0 - a n 0 ≤ 2 * (δ * ℓ n)
    · exact Or.inr (Or.inl (Or.inl ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩))
    by_cases b2 : ℓ n - 2 * (δ * ℓ n) ≤ z 0 - a n 0
    · exact Or.inr (Or.inl (Or.inr ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩))
    by_cases b3 : z 1 - a n 1 ≤ y₁ * ℓ n + 2 * (δ * ℓ n)
    · exact Or.inr (Or.inr (Or.inl ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩))
    by_cases b4 : y₂ * ℓ n - 2 * (δ * ℓ n) ≤ z 1 - a n 1
    · exact Or.inr (Or.inr (Or.inr ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩))
    left
    rw [not_le] at b1 b2 b3 b4
    rw [mem_slab, Price.pos_eq, Price.lvl_eq, abs_le]
    simp
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- **Zones without mass have little excess.** -/
theorem zone_small (BL : BoxLim κ b M Hb Y tri a ℓ H x μ) (hadm : ∀ n, ∀ T ∈ tri n, centroid T ∈ boxPart (a n) 0 (ℓ n) 0 (H n) → AdmissibleF T) {y₁ y₂ : ℝ}
    (hμ : μ {z | 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ y₁ ≤ z 1 ∧ z 1 ≤ y₂} = 0) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n in atTop, ∀ U ⊆ boxPart (a n) 0 (ℓ n) 0 (H n) ∩ zone (a n) (ℓ n) y₁ y₂, exIn (tri n) U ≤ t * ℓ n := by
  classical
  set S : Set ℝ² := {z | 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ y₁ ≤ z 1 ∧ z 1 ≤ y₂} with hS
  have hcl : IsClosed S := (isClosed_le continuous_const (Cl.continuous_coord 0)).inter ((isClosed_le (Cl.continuous_coord 0) continuous_const).inter
    ((isClosed_le continuous_const (Cl.continuous_coord 1)).inter (isClosed_le (Cl.continuous_coord 1) continuous_const)))
  have hSc : IsCompact S := by
    refine (isCompact_closedBall (0 : ℝ²) (1 + (|y₁| + |y₂|))).of_isClosed_subset hcl fun z hz => ?_
    rw [Metric.mem_closedBall]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [dist_sq_eq]
    have h1 : z 0 ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2.1]
    have h2 : |z 1| ≤ |y₁| + |y₂| := abs_le.2 ⟨by linarith [hz.2.2.1, neg_abs_le y₁, abs_nonneg y₂], by linarith [hz.2.2.2, le_abs_self y₂, abs_nonneg y₁]⟩
    have h3 : z 1 ^ 2 ≤ (|y₁| + |y₂|) ^ 2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
    simp
    nlinarith [abs_nonneg y₁, abs_nonneg y₂]
  obtain ⟨V, hSV, hV, hVlt⟩ := S.exists_isOpen_lt_add (μ := μ) (measure_ne_top _ _) (ENNReal.ofReal_pos.2 ht).ne'
  rw [hμ, zero_add] at hVlt
  obtain ⟨f, hf, hfc, hfV, hf1, hf01⟩ := Cl.exists_test hSc hV hSV
  have hint : ∫ z, f z ∂μ < t := by
    have h1 : ∫ z, f z ∂μ ≤ μ.real V := by
      rw [← MeasureTheory.integral_indicator_one hV.measurableSet]
      refine integral_mono (hf.integrable_of_hasCompactSupport hfc) ((integrable_const (1 : ℝ)).indicator hV.measurableSet) fun z => ?_
      by_cases hz : z ∈ V
      · rw [Set.indicator_of_mem hz]
        exact (hf01 z).2
      · rw [Set.indicator_of_notMem hz]
        by_contra hcon
        exact hz (hfV (subset_tsupport f fun h0 => hcon h0.le))
    exact h1.trans_lt ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 hVlt)
  filter_upwards [(BL.weakBox f hf hfc).eventually_lt_const hint, BL.lim.pos] with n h1 hR U hU
  rw [inv_mul_lt_iff₀ hR, mul_comm] at h1
  refine le_trans ?_ h1.le
  rw [exIn, exWith, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun T hT => ?_
  by_cases hc : centroid T ∈ U
  · have h2 := hU hc
    have h3 : (ℓ n)⁻¹ • (centroid T - a n) ∈ S := by
      obtain ⟨a1, a2, a3, a4⟩ := h2.2
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, inv_mul_eq_div]
      · positivity
      · rwa [div_le_one hR]
      · rwa [le_div_iff₀ hR]
      · rwa [div_le_iff₀ hR]
    rw [if_pos hc, if_pos h2.1, hf1 _ h3, mul_one]
  · rw [if_neg hc]
    split_ifs with h2
    · exact mul_nonneg (hadm n T hT h2).exF_nonneg (hf01 _).1
    · exact le_rfl

omit [IsFiniteMeasure μ] in
/-- **The direction of the new lattice**, by D5 on a disk of radius `3κ/10`. -/
theorem dir_close {σa C : ℝ}
    (hnear : ∀ {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²}, Tendsto R atTop atTop →
      (∀ n, Sep (Y n : Set ℝ²)) → ∀ {σ ε ε' : ℝ} {d d' : ℕ → ℝ} {y y' w : ℝ²} {s s' t : ℝ}, 0 ≤ σ → σ ≤ σa → FitsAt R Y o σ ε d y s → FitsAt R Y o σ ε' d' y' s' →
        0 < t → Metric.closedBall w t ⊆ Metric.closedBall y s → Metric.closedBall w t ⊆ Metric.closedBall y' s' →
        ε * s ^ 2 ≤ t ^ 2 / 100 → ε' * s' ^ 2 ≤ t ^ 2 / 100 → ∀ᶠ n in atTop, R n * tiltDist (d n) (d' n) ≤ C * σ / t)
    (hL : Lim (rect Hb) ℓ Y a tri μ) {η η₂ : ℝ} (hκ : 0 < κ) (hη₂ : 0 < η₂) (hη₂a : η₂ ≤ σa) (hη₂1 : η₂ ≤ 9 / 10000) (hC : C * η₂ ≤ 3 / 10 * κ * η)
    {d d' : ℕ → ℝ} {Z V : ℕ → Set ℝ²} (hd : ∀ᶠ n in atTop, ∃ oL : ℝ², Fits (unitLattice (d n) oL) (Y n : Set ℝ²) (Z n) η₂ (η₂ * κ ^ 2 / 4 * ℓ n ^ 2))
    (hd' : ∀ n, ∃ oL : ℝ², Fits (unitLattice (d' n) oL) (Y n : Set ℝ²) (V n) η₂ (η₂ * κ ^ 2 * ℓ n ^ 2)) {y : ℝ²}
    (hZ : ∀ᶠ n in atTop, disk (ℓ n) (a n) y (3 / 10 * κ) ⊆ Z n) (hV : ∀ᶠ n in atTop, disk (ℓ n) (a n) y (3 / 10 * κ) ⊆ V n) :
    ∀ᶠ n in atTop, ℓ n * tiltDist (d n) (d' n) ≤ η := by
  have hs : 0 < 3 / 10 * κ := by positivity
  have hκ2 : 0 < κ ^ 2 := by positivity
  have f1 : FitsAt ℓ Y a η₂ (η₂ * κ ^ 2 / 4 / (3 / 10 * κ) ^ 2) d y (3 / 10 * κ) := by
    filter_upwards [hd, hZ] with n ⟨oL, h1⟩ h2
    exact ⟨oL, h1.mono h2 le_rfl (le_of_eq (by field_simp))⟩
  have f2 : FitsAt ℓ Y a η₂ (η₂ * κ ^ 2 / (3 / 10 * κ) ^ 2) d' y (3 / 10 * κ) := by
    filter_upwards [hV] with n h2
    obtain ⟨oL, h1⟩ := hd' n
    exact ⟨oL, h1.mono h2 le_rfl (le_of_eq (by field_simp))⟩
  have h1 := hnear hL.top hL.sep hη₂.le hη₂a f1 f2 hs subset_rfl subset_rfl
    (by rw [div_mul_cancel₀ _ (by positivity)]; nlinarith) (by rw [div_mul_cancel₀ _ (by positivity)]; nlinarith)
  filter_upwards [h1] with n h1
  refine h1.trans ?_
  rw [div_le_iff₀ hs]
  linarith

/-- The corner of the `i`-th half (`p = 0` or `ℓ/2`), raised by `u`. -/
theorem mem_half {a z : ℝ²} {p u r y₁ y₂ : ℝ} : z ∈ boxPart (a + !₂[p, u]) 0 r y₁ y₂ ↔
    p ≤ z 0 - a 0 ∧ z 0 - a 0 < p + r ∧ y₁ + u ≤ z 1 - a 1 ∧ z 1 - a 1 < y₂ + u := by
  have h0 : (inner ℝ (z - (a + !₂[p, u])) (e 0) : ℝ) = z 0 - a 0 - p := by
    simp [inner_eq]
    ring
  have h1 : (inner ℝ (z - (a + !₂[p, u])) (e (0 + π / 2)) : ℝ) = z 1 - a 1 - u := by
    simp [inner_eq]
    ring
  rw [boxPart, Set.mem_ofPred_eq, h0, h1]
  constructor <;> rintro ⟨a, b, c, d⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem mem_whole {a z : ℝ²} {r y₁ y₂ : ℝ} : z ∈ boxPart a 0 r y₁ y₂ ↔ 0 ≤ z 0 - a 0 ∧ z 0 - a 0 < r ∧ y₁ ≤ z 1 - a 1 ∧ z 1 - a 1 < y₂ := by
  have h0 : (inner ℝ (z - a) (e 0) : ℝ) = z 0 - a 0 := by simp [inner_eq]
  have h1 : (inner ℝ (z - a) (e (0 + π / 2)) : ℝ) = z 1 - a 1 := by simp [inner_eq]
  rw [boxPart, Set.mem_ofPred_eq, h0, h1]

theorem coord_of_disk {R : ℝ} {o y z : ℝ²} {s : ℝ} (hz : z ∈ disk R o y s) (i : Fin 2) : |z i - o i - R * y i| ≤ R * s := by
  rw [disk, Metric.mem_closedBall, dist_eq_norm] at hz
  have h := (PiLp.norm_apply_le (z - (o + R • y)) i).trans hz
  simpa [sub_sub] using h

end Ha

open Ha

/-- **The halving** (9.8 (e)): the two halves of a long box whose mass lies between two levels are good, for large `n`, after a cut to height at most `(hi - lo + 2) ℓ`. -/
theorem halves (hcol : CollarFits) (D5 : LatticeUnique) : ∃ c₃ > 0, ∀ {κ b M Hb : ℝ} {Y : ℕ → Finset ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {a : ℕ → ℝ²} {ℓ H x : ℕ → ℝ}
    {μ : Measure ℝ²} [IsFiniteMeasure μ] (_ : BoxLim κ b M Hb Y tri a ℓ H x μ) {η η₂ lo hi : ℝ}, 0 < κ → κ ≤ 1 / 100 → 0 < b → 0 < η → η ≤ 1 → 0 < η₂ → η₂ ≤ c₃ * κ * η →
    (∀ n, GoodBox κ (κ * b / 16) η₂ η (x n) (Y n) (tri n) (a n) 0 (ℓ n) (H n)) → 3 * κ / 4 ≤ lo → lo ≤ hi → hi ≤ Hb - 3 * κ / 4 → hi - lo ≤ 2 →
    μ (band 0 lo) = 0 → μ (band hi Hb) = 0 → μ (rect Hb)ᶜ = 0 →
    ∀ᶠ n in atTop, ∃ u w : ℝ, 0 ≤ u ∧ w ≤ H n ∧ ∀ p : ℝ, p = 0 ∨ p = ℓ n / 2 →
      GoodBox κ (κ * b / 16) η₂ η (x n) (Y n) (tri n) (a n + !₂[p, u]) 0 (ℓ n / 2) (w - u) := by
  obtain ⟨σa, hσa, C, hC, hnear⟩ := exists_near_const D5
  refine ⟨min σa (min (9 / 10000) (3 / 10 / (C + 1))), by positivity, ?_⟩
  intro κ b M Hb Y tri a ℓ H x μ _ BL η η₂ lo hi hκ hκ1 hb hη hη1 hη₂ hη₂c hgood hlo hlh hhi hgap hm1 hm2 hout
  have hκη : κ * η ≤ 1 := by nlinarith
  have hκη0 : 0 < κ * η := mul_pos hκ hη
  have q1 : η₂ ≤ σa := by
    refine hη₂c.trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hκη0.le).trans (mul_le_of_le_one_right hσa.le hκη)
  have q2 : η₂ ≤ 9 / 10000 := by
    refine hη₂c.trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hκη0.le).trans (mul_le_of_le_one_right (by norm_num) hκη)
  have q3 : C * η₂ ≤ 3 / 10 * κ * η := by
    have h1 : η₂ ≤ 3 / 10 / (C + 1) * (κ * η) := by
      refine hη₂c.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hκη0.le
    calc C * η₂ ≤ (C + 1) * (3 / 10 / (C + 1) * (κ * η)) := mul_le_mul (by linarith) h1 hη₂.le (by linarith)
      _ = 3 / 10 * κ * η := by field_simp
  have hL := BL.lim
  have hadm : ∀ n, ∀ T ∈ tri n, centroid T ∈ boxPart (a n) 0 (ℓ n) 0 (H n) → AdmissibleF T := fun n T hT hc =>
    (hgood n).clean.1 T hT ⟨_, Price.centroid_mem_hull ((hL.del n).triple T hT).2.1, Metric.self_subset_cthickening _ hc⟩
  have hεε : 0 < η₂ * κ ^ 2 / 4 := by positivity
  -- the two lattices
  have hδs : Tendsto (fun n => H n / ℓ n - Hb) atTop (𝓝 0) := by simpa using BL.height.sub_const Hb
  obtain ⟨d₁, hd₁⟩ := one_lattice hcol hL BL.K (y₁ := hi) (y₂ := Hb) (by linarith) (by linarith) le_rfl BL.Hb_le hm2 hδs hη₂ hεε
  obtain ⟨d₂, hd₂⟩ := one_lattice hcol hL BL.K (y₁ := 0) (y₂ := lo) le_rfl (by linarith) (by linarith) BL.Hb_le hm1 (tendsto_const_nhds (x := (0 : ℝ))) hη₂ hεε
  choose θ₁ o₁ tθ₁ fθ₁ using fun n => (hgood n).top
  choose θ₂ o₂ tθ₂ fθ₂ using fun n => (hgood n).bot
  have hnearH : ∀ᶠ n in atTop, |H n / ℓ n - Hb| < κ / 16 := by
    have := hδs.eventually (Metric.ball_mem_nhds 0 (show 0 < κ / 16 by positivity))
    simpa [Metric.mem_ball, Real.dist_eq] using this
  have hHb4 := BL.Hb_ge
  -- the heights in the units of `ℓ`
  have hH : ∀ᶠ n in atTop, 0 < ℓ n ∧ (Hb - κ / 16) * ℓ n ≤ H n ∧ H n ≤ (Hb + κ / 16) * ℓ n := by
    filter_upwards [hnearH, hL.pos] with n h1 h2
    rw [abs_lt] at h1
    refine ⟨h2, ?_, ?_⟩
    · rw [← le_div_iff₀ h2]
      linarith
    · rw [← div_le_iff₀ h2]
      linarith
  have e1 := dir_close (Z := fun n => zone (a n) (ℓ n) hi (Hb + (H n / ℓ n - Hb))) (V := fun n => boxPart (a n) 0 (ℓ n) (H n - κ * ℓ n) (H n)) hnear hL hκ hη₂ q1 q2 q3 hd₁
    (fun n => ⟨o₁ n, fθ₁ n⟩) (y := !₂[1 / 2, Hb - 2 / 5 * κ])
    (by
      filter_upwards [hH] with n ⟨h1, h2, h3⟩ z hz
      have c0 := abs_le.1 (coord_of_disk hz 0)
      have c1 := abs_le.1 (coord_of_disk hz 1)
      simp at c0 c1
      have k1 : κ * ℓ n ≤ 1 / 100 * ℓ n := mul_le_mul_of_nonneg_right hκ1 h1.le
      have k2 : 0 < κ * ℓ n := mul_pos hκ h1
      have k3 : hi * ℓ n ≤ (Hb - 3 * κ / 4) * ℓ n := mul_le_mul_of_nonneg_right hhi h1.le
      refine ⟨by linarith, by linarith, by linarith, ?_⟩
      rw [add_sub_cancel, div_mul_cancel₀ _ h1.ne']
      linarith)
    (by
      filter_upwards [hH] with n ⟨h1, h2, h3⟩ z hz
      have c0 := abs_le.1 (coord_of_disk hz 0)
      have c1 := abs_le.1 (coord_of_disk hz 1)
      simp at c0 c1
      have k1 : κ * ℓ n ≤ 1 / 100 * ℓ n := mul_le_mul_of_nonneg_right hκ1 h1.le
      have k2 : 0 < κ * ℓ n := mul_pos hκ h1
      exact mem_whole.2 ⟨by linarith, by linarith, by linarith, by linarith⟩)
  have e2 := dir_close (Z := fun n => zone (a n) (ℓ n) 0 (lo + 0)) (V := fun n => boxPart (a n) 0 (ℓ n) 0 (κ * ℓ n)) hnear hL hκ hη₂ q1 q2 q3 hd₂
    (fun n => ⟨o₂ n, fθ₂ n⟩) (y := !₂[1 / 2, 2 / 5 * κ])
    (by
      filter_upwards [hL.pos] with n h1 z hz
      have c0 := abs_le.1 (coord_of_disk hz 0)
      have c1 := abs_le.1 (coord_of_disk hz 1)
      simp at c0 c1
      have k1 : κ * ℓ n ≤ 1 / 100 * ℓ n := mul_le_mul_of_nonneg_right hκ1 h1.le
      have k2 : 0 < κ * ℓ n := mul_pos hκ h1
      have k3 : 3 * κ / 4 * ℓ n ≤ lo * ℓ n := mul_le_mul_of_nonneg_right hlo h1.le
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
    (by
      filter_upwards [hL.pos] with n h1 z hz
      have c0 := abs_le.1 (coord_of_disk hz 0)
      have c1 := abs_le.1 (coord_of_disk hz 1)
      simp at c0 c1
      have k1 : κ * ℓ n ≤ 1 / 100 * ℓ n := mul_le_mul_of_nonneg_right hκ1 h1.le
      have k2 : 0 < κ * ℓ n := mul_pos hκ h1
      exact mem_whole.2 ⟨by linarith, by linarith, by linarith, by linarith⟩)
  -- the excess of the two zones
  have m1 := zone_small BL hadm (y₁ := hi + κ / 8) (y₂ := 201) (measure_mono_null (t := band hi Hb ∪ (rect Hb)ᶜ) (fun z hz => by
      by_cases h1 : z ∈ rect Hb
      · exact Or.inl ⟨h1.1, h1.2.1, by linarith [hz.2.2.1], h1.2.2.2⟩
      · exact Or.inr h1) (measure_union_null hm2 hout)) (show 0 < κ * b / 32 by positivity)
  have m2 := zone_small BL hadm (y₁ := 0) (y₂ := lo - κ / 8) (measure_mono_null (t := band 0 lo ∪ (rect Hb)ᶜ) (fun z hz => by
      by_cases h1 : z ∈ rect Hb
      · exact Or.inl ⟨h1.1, h1.2.1, h1.2.2.1, by linarith [hz.2.2.2]⟩
      · exact Or.inr h1) (measure_union_null hm1 hout)) (show 0 < κ * b / 32 by positivity)
  filter_upwards [hH, hd₁, hd₂, e1, e2, m1, m2] with n ⟨h1, h2, h3⟩ ⟨oL₁, f₁⟩ ⟨oL₂, f₂⟩ e1 e2 m1 m2
  obtain ⟨u₀, hu₀, hu0, hu1, hu2⟩ : ∃ u₀ : ℝ, (u₀ = 0 ∨ u₀ = lo - 1) ∧ 0 ≤ u₀ ∧ lo - 1 ≤ u₀ ∧ u₀ ≤ lo - 3 * κ / 4 := by
    rcases le_total 0 (lo - 1) with h | h
    · exact ⟨lo - 1, Or.inr rfl, h, le_rfl, by linarith⟩
    · exact ⟨0, Or.inl rfl, le_rfl, h, by linarith⟩
  obtain ⟨w, hw1, hw2, hw3, hw4⟩ : ∃ w : ℝ, w ≤ H n ∧ w ≤ (hi + 1) * ℓ n ∧ (hi + 11 / 16 * κ) * ℓ n ≤ w ∧
      ((Hb - κ / 16) * ℓ n ≤ w ∨ (hi + 1) * ℓ n ≤ w) := by
    refine ⟨min (H n) ((hi + 1) * ℓ n), min_le_left _ _, min_le_right _ _, le_min (le_trans ?_ h2) ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_right (by linarith) h1.le
    · exact mul_le_mul_of_nonneg_right (by linarith) h1.le
    · rcases min_choice (H n) ((hi + 1) * ℓ n) with h | h <;> rw [h]
      · exact Or.inl h2
      · exact Or.inr le_rfl
  have k1 : κ * ℓ n ≤ 1 / 100 * ℓ n := mul_le_mul_of_nonneg_right hκ1 h1.le
  have k2 : 0 < κ * ℓ n := mul_pos hκ h1
  have k3 : 0 ≤ u₀ * ℓ n := mul_nonneg hu0 h1.le
  have k4 : u₀ * ℓ n ≤ (lo - 3 * κ / 4) * ℓ n := mul_le_mul_of_nonneg_right hu2 h1.le
  have k5 : (lo - 1) * ℓ n ≤ u₀ * ℓ n := mul_le_mul_of_nonneg_right hu1 h1.le
  have k6 : lo * ℓ n ≤ hi * ℓ n := mul_le_mul_of_nonneg_right hlh h1.le
  have k7 : (hi - lo) * ℓ n ≤ 2 * ℓ n := mul_le_mul_of_nonneg_right hgap h1.le
  have k8 : H n ≤ 200 * ℓ n := (hgood n).high
  have k9 : 3 * κ / 4 * ℓ n ≤ lo * ℓ n := mul_le_mul_of_nonneg_right hlo h1.le
  have hlow : 2 * (κ * ℓ n) ≤ w - u₀ * ℓ n := by
    -- either the old bottom is kept, or the height is about 1
    have k10 : 4 * κ * ℓ n ≤ Hb * ℓ n := mul_le_mul_of_nonneg_right hHb4 h1.le
    have k11 : hi * ℓ n ≤ (Hb - 3 * κ / 4) * ℓ n := mul_le_mul_of_nonneg_right hhi h1.le
    rcases hw4 with h | h
    · rcases hu₀ with rfl | rfl <;> linarith
    · linarith
  refine ⟨u₀ * ℓ n, w, k3, hw1, fun p hp => ?_⟩
  have hp0 : 0 ≤ p ∧ p + ℓ n / 2 ≤ ℓ n := by rcases hp with rfl | rfl <;> constructor <;> linarith
  have hsub : boxPart (a n + !₂[p, u₀ * ℓ n]) 0 (ℓ n / 2) 0 (w - u₀ * ℓ n) ⊆ boxPart (a n) 0 (ℓ n) 0 (H n) := fun z hz => by
    obtain ⟨a1, a2, a3, a4⟩ := mem_half.1 hz
    exact mem_whole.2 ⟨by linarith, by linarith, by linarith, by linarith⟩
  have htop : boxPart (a n + !₂[p, u₀ * ℓ n]) 0 (ℓ n / 2) (w - u₀ * ℓ n - κ * (ℓ n / 2)) (w - u₀ * ℓ n) ⊆ boxPart (a n) 0 (ℓ n) 0 (H n) ∩ zone (a n) (ℓ n) (hi + κ / 8) 201 := fun z hz => by
    obtain ⟨a1, a2, a3, a4⟩ := mem_half.1 hz
    exact ⟨mem_whole.2 ⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith, by linarith, by linarith, by linarith⟩
  have hbot : boxPart (a n + !₂[p, u₀ * ℓ n]) 0 (ℓ n / 2) 0 (κ * (ℓ n / 2)) ⊆ boxPart (a n) 0 (ℓ n) 0 (H n) ∩ zone (a n) (ℓ n) 0 (lo - κ / 8) := fun z hz => by
    obtain ⟨a1, a2, a3, a4⟩ := mem_half.1 hz
    exact ⟨mem_whole.2 ⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith, by linarith, by linarith, by linarith⟩
  have hmis : η₂ * κ ^ 2 / 4 * ℓ n ^ 2 ≤ η₂ * κ ^ 2 * (ℓ n / 2) ^ 2 := le_of_eq (by ring)
  have htilt : ∀ {s s' t : ℝ}, ℓ n * tiltDist s s' ≤ η → tiltDist s' t ≤ 4 * η / ℓ n → tiltDist s t ≤ 4 * η / (ℓ n / 2) := by
    intro s s' t g1 g2
    rw [le_div_iff₀ h1] at g2
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (tiltDist_triangle s s' t) h1.le
    linarith
  exact {
    low := by linarith
    high := by linarith
    clean := cleanOn_mono (hgood n).clean (Metric.cthickening_subset_of_subset 10 hsub)
    exTop := (m1 _ htop).trans (le_of_eq (by ring))
    exBot := (m2 _ hbot).trans (le_of_eq (by ring))
    top := ⟨d₁ n, oL₁, htilt e1 (tθ₁ n), f₁.mono (fun z hz => by
      obtain ⟨a1, a2, a3, a4⟩ := (htop hz).2
      have a5 := (mem_whole.1 (htop hz).1).2.2.2
      refine ⟨a1, a2, by linarith, ?_⟩
      rw [add_sub_cancel, div_mul_cancel₀ _ h1.ne']
      exact a5.le) le_rfl hmis⟩
    bot := ⟨d₂ n, oL₂, htilt e2 (tθ₂ n), f₂.mono (fun z hz => by
      obtain ⟨a1, a2, a3, a4⟩ := (hbot hz).2
      exact ⟨a1, a2, a3, by linarith⟩) le_rfl hmis⟩ }

end

end E99Hoop.Box
