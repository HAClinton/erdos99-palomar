module

public import E99Hoop.Box.Collar

@[expose] public section

/-!
# Boxes: the lattice on one side of a flat point (helper B of Lean push HBOX)

**`sideFits : SideFits`**, Lemma 2.3 (ii). At a flat point the slabs of a fixed shape off the tangent are light at all small sizes and half filled by the class on that side
(`Co.side_small`, after `collar_small` of `Price/Pair.lean`), so `CollarFits` gives a lattice at every size `ρ ≤ ρ₀`. The slabs of the sizes `ρ` and `ρ'`, `ρ/2 ≤ ρ' ≤ ρ`, have a disk of
radius `tρ` in common (`Co.common_disk`), so D5 bounds `R·tiltDist` of their directions by `Cσ₁/(tρ)` (`Co.step`). At `ρ₀` the direction is within `K₀/R` of that of the class; halving from `ρ₀`
down to `ρ` adds a geometric series: `R·tiltDist ≤ K₀ + Cσ₁/(tρ) + Cσ₁/(tρ)/2 + …` (`Co.halving`). With `σ₁` small first and `ρ` small then, `Rρ·tiltDist ≤ η`.

For the other side: `fitsSlab_flip`, `flatAt_neg`, `normal_neg` turn `(c, φ, a, c')` into `(-c, φ + π, -c', -a)`; `sideFits_below` is `SideFits` there.

Rows proposed (the registry holds the reviewed verdict): none of its own; it serves `GAINR:BOX`.
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Box

noncomputable section

open Price

theorem FitsSlab.weaken {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {σ ε σ' ε' : ℝ} {d : ℕ → ℝ} {x : ℝ²} {φ l a c c' ρ : ℝ} (hR : Tendsto R atTop atTop)
    (h : FitsSlab R Y o σ ε d x φ l a c ρ) (hρ : 0 ≤ ρ) (hσ : σ ≤ σ') (hε : ε ≤ ε') (hc : c' ≤ c) : FitsSlab R Y o σ' ε' d x φ l a c' ρ := by
  filter_upwards [h, hR.eventually_ge_atTop 0] with n ⟨oL, hn⟩ hRn
  exact ⟨oL, hn.mono (slab_mono le_rfl le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hρ) hRn)) hσ
    (mul_le_mul_of_nonneg_right hε (sq_nonneg _))⟩

/-- The slab turned by 180°. -/
theorem fitsSlab_flip {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {σ ε : ℝ} {d : ℕ → ℝ} {x : ℝ²} {φ l a c ρ : ℝ} :
    FitsSlab R Y o σ ε d x (φ + π) l (-c) (-a) ρ ↔ FitsSlab R Y o σ ε d x φ l a c ρ := by
  have h : ∀ n, slab (o n + R n • x) (φ + π) (R n * (l * ρ)) (R n * (-c * ρ)) (R n * (-a * ρ)) =
      slab (o n + R n • x) φ (R n * (l * ρ)) (R n * (a * ρ)) (R n * (c * ρ)) := fun n => by
    rw [← slab_flip (o n + R n • x) φ, neg_mul, neg_mul, mul_neg, mul_neg]
  unfold FitsSlab
  simp only [h]

/-- The flat point seen from the other side. -/
theorem flatAt_neg {m : Measure ℝ²} {x c : ℝ²} (h : Dens.FlatAt m x c) : Dens.FlatAt m x (-c) := by
  refine ⟨by rw [norm_neg]; exact h.dens, fun k hk => ?_⟩
  have := h.off k hk
  simpa only [norm_neg, smul_neg, inner_neg_right, abs_neg] using this

/-- The normal on the other side. -/
theorem normal_neg {c : ℝ²} {φ : ℝ} (h : ‖c‖⁻¹ • c = e (φ + π / 2)) : ‖-c‖⁻¹ • -c = e (φ + π + π / 2) := by
  rw [norm_neg, smul_neg, h, show φ + π + π / 2 = φ + π / 2 + π by ring, e_add_pi]

namespace Co

/-- A disk inside the slab of the limit, on the scale of the sets. -/
theorem fitsAt_of_fitsSlab {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {σ ε : ℝ} {d : ℕ → ℝ} {x w : ℝ²} {φ l a c ρ r : ℝ} (hR : Tendsto R atTop atTop)
    (h : FitsSlab R Y o σ ε d x φ l a c ρ) (hr : 0 < r) (hw : Metric.closedBall w r ⊆ slab x φ (l * ρ) (a * ρ) (c * ρ)) :
    FitsAt R Y o σ (ε * ρ ^ 2 / r ^ 2) d w r := by
  filter_upwards [h, hR.eventually_gt_atTop 0] with n ⟨oL, hn⟩ hRn
  refine ⟨oL, hn.mono (fun z hz => ?_) le_rfl (le_of_eq (by field_simp))⟩
  have h1 := hw ((mem_disk hRn).1 hz)
  rw [mem_slab] at h1 ⊢
  rw [pos_scale hRn.ne', lvl_scale hRn.ne', abs_mul, abs_of_pos hRn]
  exact ⟨mul_le_mul_of_nonneg_left h1.1 hRn.le, mul_le_mul_of_nonneg_left h1.2.1 hRn.le, mul_le_mul_of_nonneg_left h1.2.2 hRn.le⟩

/-- **The common disk** of the slabs of sizes `ρ₁` and `ρ₂`, `ρ₁/2 ≤ ρ₂ ≤ ρ₁`. -/
theorem common_disk {l a c t ρ₁ ρ₂ : ℝ} (hl : 0 < l) (ha : 0 < a) (ht : 0 < t) (ht1 : t ≤ l / 2) (ht2 : t ≤ (c / 2 - a) / 2) (hρ : 0 < ρ₁) (h1 : ρ₁ ≤ 2 * ρ₂)
    (h2 : ρ₂ ≤ ρ₁) (x : ℝ²) (φ : ℝ) :
    Metric.closedBall (pt x φ 0 ((a + c / 2) / 2 * ρ₁)) (t * ρ₁) ⊆ slab x φ (l * ρ₁) (a * ρ₁) (c * ρ₁) ∩ slab x φ (l * ρ₂) (a * ρ₂) (c * ρ₂) := by
  intro z hz
  rw [Metric.mem_closedBall] at hz
  have h3 := (abs_pos_sub_le x φ _ _).trans hz
  have h4 := (abs_lvl_sub_le x φ _ _).trans hz
  rw [pos_pt, sub_zero] at h3
  rw [lvl_pt, abs_le] at h4
  have hc : 0 < c := by linarith
  have e1 : t * ρ₁ ≤ l / 2 * ρ₁ := mul_le_mul_of_nonneg_right ht1 hρ.le
  have e2 : t * ρ₁ ≤ (c / 2 - a) / 2 * ρ₁ := mul_le_mul_of_nonneg_right ht2 hρ.le
  have e3 : l * ρ₁ ≤ l * (2 * ρ₂) := mul_le_mul_of_nonneg_left h1 hl.le
  have e4 : c * ρ₁ ≤ c * (2 * ρ₂) := mul_le_mul_of_nonneg_left h1 hc.le
  have e5 : a * ρ₂ ≤ a * ρ₁ := mul_le_mul_of_nonneg_left h2 ha.le
  have e6 : 0 < l * ρ₁ := mul_pos hl hρ
  have e7 : 0 < c * ρ₁ := mul_pos hc hρ
  refine ⟨(mem_slab ..).2 ⟨?_, ?_, ?_⟩, (mem_slab ..).2 ⟨?_, ?_, ?_⟩⟩ <;> linarith [h4.1, h4.2]

/-- **Two sizes within a factor 2**, from Theorem D5. -/
theorem step (D5 : LatticeUnique) {l a c : ℝ} (hl : 0 < l) (ha : 0 < a) (hac : 2 * a < c) : ∃ σa > 0, ∃ C : ℝ, 0 ≤ C ∧ ∃ ε₁ > 0,
    ∀ {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²}, Tendsto R atTop atTop → (∀ n, Sep (Y n : Set ℝ²)) →
      ∀ {σ : ℝ} {d₁ d₂ : ℕ → ℝ} {x : ℝ²} {φ ρ₁ ρ₂ : ℝ}, 0 ≤ σ → σ ≤ σa → 0 < ρ₁ → ρ₁ ≤ 2 * ρ₂ → ρ₂ ≤ ρ₁ →
        FitsSlab R Y o σ ε₁ d₁ x φ l a c ρ₁ → FitsSlab R Y o σ ε₁ d₂ x φ l a c ρ₂ →
        ∀ᶠ n in atTop, R n * tiltDist (d₂ n) (d₁ n) ≤ C * σ / ρ₁ := by
  obtain ⟨σa, hσa, C, hC, hD⟩ := exists_near_const D5
  obtain ⟨t, ht, ht1, ht2⟩ : ∃ t > 0, t ≤ l / 2 ∧ t ≤ (c / 2 - a) / 2 := ⟨min (l / 2) ((c / 2 - a) / 2), lt_min (by positivity) (by linarith), min_le_left _ _, min_le_right _ _⟩
  refine ⟨σa, hσa, C / t, by positivity, t ^ 2 / 100, by positivity, fun {R Y o} hR hsep {σ d₁ d₂ x φ ρ₁ ρ₂} hσ0 hσ hρ h1 h2 f1 f2 => ?_⟩
  have hd := common_disk hl ha ht ht1 ht2 hρ h1 h2 x φ
  have hr : 0 < t * ρ₁ := mul_pos ht hρ
  have g1 := fitsAt_of_fitsSlab hR f1 hr (hd.trans Set.inter_subset_left)
  have g2 := fitsAt_of_fitsSlab hR f2 hr (hd.trans Set.inter_subset_right)
  have hρ2 : ρ₂ ^ 2 ≤ ρ₁ ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
  refine (hD hR hsep hσ0 hσ g2 g1 hr subset_rfl subset_rfl ?_ ?_).mono fun n hn => hn.trans (le_of_eq (by field_simp))
  · rw [div_mul_cancel₀ _ (by positivity)]
    calc t ^ 2 / 100 * ρ₂ ^ 2 ≤ t ^ 2 / 100 * ρ₁ ^ 2 := mul_le_mul_of_nonneg_left hρ2 (by positivity)
      _ = (t * ρ₁) ^ 2 / 100 := by ring
  · rw [div_mul_cancel₀ _ (by positivity)]
    exact le_of_eq (by ring)

/-- **Halving.** `Q ρ d`: the directions `d` serve at the size `ρ`. If the directions at two sizes within a factor 2 differ by at most `B/ρ₁` in the scale `1/R`, `ρ₁` the larger one,
and those at `ρ₀` are within `K₀` of `D`, then at every size `ρ ≤ ρ₀` some directions are within `K₀ + B/ρ`. -/
theorem halving {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {Q : ℝ → (ℕ → ℝ) → Prop} {D : ℕ → ℝ} {ρ₀ B K₀ : ℝ} (hB : 0 ≤ B)
    (hQ : ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∃ d, Q ρ d)
    (hstep : ∀ ρ₁ ρ₂ d₁ d₂, 0 < ρ₁ → ρ₁ ≤ ρ₀ → ρ₁ ≤ 2 * ρ₂ → ρ₂ ≤ ρ₁ → Q ρ₁ d₁ → Q ρ₂ d₂ → ∀ᶠ n in atTop, R n * tiltDist (d₂ n) (d₁ n) ≤ B / ρ₁)
    {d₀ : ℕ → ℝ} (h0 : Q ρ₀ d₀) (hd₀ : ∀ᶠ n in atTop, R n * tiltDist (d₀ n) (D n) ≤ K₀) {ρ : ℝ} (hρ : 0 < ρ) (hρ₀ : ρ ≤ ρ₀) :
    ∃ d, Q ρ d ∧ ∀ᶠ n in atTop, R n * tiltDist (d n) (D n) ≤ K₀ + B / ρ := by
  have tri : ∀ {d d' : ℕ → ℝ} {u v : ℝ}, (∀ᶠ n in atTop, R n * tiltDist (d n) (d' n) ≤ u) → (∀ᶠ n in atTop, R n * tiltDist (d' n) (D n) ≤ v) →
      ∀ᶠ n in atTop, R n * tiltDist (d n) (D n) ≤ v + u := by
    intro d d' u v h1 h2
    filter_upwards [h1, h2, hR.eventually_ge_atTop 0] with n h1 h2 h3
    have := mul_le_mul_of_nonneg_left (tiltDist_triangle (d n) (d' n) (D n)) h3
    rw [mul_add] at this
    linarith
  have base : ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ρ₀ ≤ 2 * ρ → ∃ d, Q ρ d ∧ ∀ᶠ n in atTop, R n * tiltDist (d n) (D n) ≤ K₀ + B / ρ := by
    intro ρ hρ h1 h2
    obtain ⟨d, hd⟩ := hQ ρ hρ h1
    refine ⟨d, hd, (tri (hstep ρ₀ ρ d₀ d (hρ.trans_le h1) le_rfl h2 h1 h0 hd) hd₀).mono fun n hn => hn.trans ?_⟩
    have := div_le_div_of_nonneg_left hB hρ h1
    linarith
  have key : ∀ m : ℕ, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ρ₀ ≤ 2 ^ (m + 1) * ρ → ∃ d, Q ρ d ∧ ∀ᶠ n in atTop, R n * tiltDist (d n) (D n) ≤ K₀ + B / ρ := by
    intro m
    induction m with
    | zero => exact fun ρ hρ h1 h2 => base ρ hρ h1 (by simpa using h2)
    | succ m ih =>
      intro ρ hρ h1 h2
      rcases le_total ρ₀ (2 * ρ) with h3 | h3
      · exact base ρ hρ h1 h3
      obtain ⟨d', hd', h4⟩ := ih (2 * ρ) (by positivity) h3 (h2.trans (le_of_eq (by ring)))
      obtain ⟨d, hd⟩ := hQ ρ hρ h1
      refine ⟨d, hd, (tri (hstep (2 * ρ) ρ d' d (by positivity) h3 le_rfl (by linarith) hd' hd) h4).mono fun n hn => hn.trans (le_of_eq ?_)⟩
      field_simp
      ring
  obtain ⟨m, hm⟩ := exists_nat_gt (ρ₀ / ρ)
  refine key m ρ hρ hρ₀ ?_
  rw [← div_le_iff₀ hρ]
  have h9 : (m : ℝ) < 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
  have h10 : (0 : ℝ) < 2 ^ m := by positivity
  rw [pow_succ]
  linarith

/-- **The slabs above a flat point** are light at all small sizes, lie in `G`, and are half filled by the class above. -/
theorem side_small {G : Set ℝ²} (hG : IsOpen G) {m : Measure ℝ²} [IsFiniteMeasure m] {E : Set ℝ²} {x c : ℝ²} {φ : ℝ} (hx : x ∈ G) (hc : c ≠ 0)
    (hν : ‖c‖⁻¹ • c = e (φ + π / 2)) (hflat : Dens.FlatAt m x c) (hE : Dens.FillsHalf E x c) {l a c' ϑ : ℝ} (hl : 0 < l) (ha : 0 < a) (hac : a < c') (hϑ : 0 < ϑ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), slab x φ ((l + a / 2) * ρ) ((a - a / 2) * ρ) ((c' + a / 2) * ρ) ⊆ G ∧
      m.real (slab x φ ((l + a / 2) * ρ) ((a - a / 2) * ρ) ((c' + a / 2) * ρ)) < ϑ * ρ ∧
      volume.real (slab x φ (l * ρ) (a * ρ) (c' * ρ) \ E) ≤ l * (c' - a) * ρ ^ 2 := by
  have hc0 := norm_pos_iff.2 hc
  obtain ⟨k, hk⟩ : ∃ k, k = l + c' + a := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; linarith
  have hca : 0 < c' - a := by linarith
  have h2 := tendsto_mul_nhdsGT (k := k) hk0
  have e1 := ((hflat.off (a / 2 / k) (by positivity)).comp h2).eventually_lt_const (show 0 < ϑ / k by positivity)
  have e2 := (hE.comp h2).eventually_lt_const (show 0 < l * (c' - a) / k ^ 2 by positivity)
  obtain ⟨s, hs, hsG⟩ := Metric.isOpen_iff.1 hG x hx
  have e3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < s / k := nhdsWithin_le_nhds (eventually_lt_nhds (by positivity))
  have hinner : ∀ z, (inner ℝ (z - x) c : ℝ) = ‖c‖ * lvl x φ z := by
    intro z
    have h3 : c = ‖c‖ • e (φ + π / 2) := by
      rw [← hν, smul_inv_smul₀ hc0.ne']
    conv_lhs => rw [h3]
    rw [inner_smul_right, lvl]
  filter_upwards [e1, e2, e3, self_mem_nhdsWithin] with ρ h3 h4 h5 hρ
  have hρ : 0 < ρ := hρ
  have haρ : 0 < a * ρ := mul_pos ha hρ
  have hkρ : k * ρ = l * ρ + c' * ρ + a * ρ := by rw [hk]; ring
  have hcρ : 0 < c' * ρ := mul_pos (by linarith) hρ
  have hkpos : 0 < k * ρ := mul_pos hk0 hρ
  have hsub : slab x φ ((l + a / 2) * ρ) ((a - a / 2) * ρ) ((c' + a / 2) * ρ) ⊆ Metric.closedBall x (k * ρ) := fun z hz =>
    mem_ball_of_slab hz (k := (c' + a / 2) * ρ) (by linarith) le_rfl (by linarith)
  refine ⟨hsub.trans (Metric.closedBall_subset_ball ?_ |>.trans hsG), ?_, ?_⟩
  · rw [lt_div_iff₀ hk0] at h5
    linarith
  · rw [Function.comp_apply, div_lt_iff₀ hkpos] at h3
    suffices h5 : slab x φ ((l + a / 2) * ρ) ((a - a / 2) * ρ) ((c' + a / 2) * ρ) ⊆
        {z ∈ Metric.closedBall x (k * ρ) | a / 2 / k * (k * ρ) ≤ |(inner ℝ (z - x) (‖c‖⁻¹ • c) : ℝ)|} from
      lt_of_le_of_lt (measureReal_mono h5) (h3.trans_le (le_of_eq (by field_simp)))
    intro z hz
    refine ⟨hsub hz, ?_⟩
    rw [hν]
    change _ ≤ |lvl x φ z|
    rw [mem_slab] at hz
    have h6 : a / 2 / k * (k * ρ) = a / 2 * ρ := by field_simp
    rw [h6]
    exact le_abs.2 (Or.inl (by linarith [hz.2.1]))
  · rw [Function.comp_apply, div_lt_iff₀ (by positivity)] at h4
    suffices h5 : slab x φ (l * ρ) (a * ρ) (c' * ρ) ⊆ {z | z ∈ Metric.ball x (k * ρ) ∧ 0 < (inner ℝ (z - x) c : ℝ)} from
      (measureReal_mono (Set.sdiff_subset_sdiff_left h5)
        ((measure_mono (Set.sdiff_subset.trans (show {z | z ∈ Metric.ball x (k * ρ) ∧ 0 < (inner ℝ (z - x) c : ℝ)} ⊆ Metric.ball x (k * ρ) from fun z hz => hz.1))).trans_lt (measure_ball_lt_top (x := x) (r := k * ρ))).ne).trans
          (h4.le.trans (le_of_eq (by field_simp)))
    intro z hz
    refine ⟨?_, ?_⟩
    · exact Metric.closedBall_subset_ball (show l * ρ + c' * ρ < k * ρ by linarith) (mem_ball_of_slab hz (k := c' * ρ) (by linarith) le_rfl le_rfl)
    · rw [hinner]
      rw [mem_slab] at hz
      exact mul_pos hc0 (by linarith [hz.2.1])

end Co

open Co

/-- `SideFits` from `CollarFits` and D5. -/
theorem sideFits_of (hcol : CollarFits) (D5 : LatticeUnique) : SideFits := by
  intro G R Y o tri μ _ h K j x c φ hx hc hν hflat hE l a c' σ ε η hl ha hac hσ hε hη
  -- a longer slab
  obtain ⟨b, hb1, hb2⟩ : ∃ b, c' ≤ b ∧ 2 * a < b := ⟨max c' (3 * a), le_max_left _ _, lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
  obtain ⟨σa, hσa, C, hC, ε₁, hε₁, hstep⟩ := step D5 hl ha hb2
  obtain ⟨σ₁, hσ₁, hs1, hs2, hs3⟩ : ∃ σ₁ > 0, σ₁ ≤ σ ∧ σ₁ ≤ σa ∧ C * σ₁ ≤ η / 2 := by
    refine ⟨min (min σ σa) (η / (2 * (C + 1))), lt_min (lt_min hσ hσa) (by positivity), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    have h1 : min (min σ σa) (η / (2 * (C + 1))) ≤ η / (2 * (C + 1)) := min_le_right _ _
    calc C * min (min σ σa) (η / (2 * (C + 1))) ≤ (C + 1) * (η / (2 * (C + 1))) := by gcongr; linarith
      _ = η / 2 := by field_simp
  have hε₂ : 0 < min ε ε₁ := lt_min hε hε₁
  obtain ⟨ϑ, hϑ, hfit⟩ := hcol l a b (a / 2) hl (by linarith) (by positivity) σ₁ hσ₁ (min ε ε₁) hε₂
  obtain ⟨ρ₀, hρ₀, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (side_small h.isOpen hx hc hν hflat hE hl ha (show a < b by linarith) hϑ)
  have hρ₀ : 0 < ρ₀ := hρ₀
  let Q : ℝ → (ℕ → ℝ) → Prop := fun ρ d => FitsSlab R Y o σ₁ (min ε ε₁) d x φ l a b ρ
  have hQ : ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∃ d, Q ρ d ∧ Limit.Near R d (K.dir j) := by
    intro ρ hρ h1
    obtain ⟨g1, g2, g3⟩ := hsmall ⟨hρ, h1⟩
    obtain ⟨d, hd, hn⟩ := hfit h K x φ ρ hρ g1 g2
    exact ⟨d, hd, hn j g3⟩
  obtain ⟨d₀, h0, K₀, hK₀⟩ := hQ ρ₀ hρ₀ le_rfl
  have hhalf := fun {ρ : ℝ} => halving (ρ := ρ) h.top (Q := Q) (D := K.dir j) (ρ₀ := ρ₀) (B := C * σ₁) (K₀ := K₀) (by positivity)
    (fun ρ hρ h1 => (hQ ρ hρ h1).imp fun d hd => hd.1)
    (fun ρ₁ ρ₂ d₁ d₂ g1 _ g3 g4 q1 q2 => hstep h.top h.sep hσ₁.le hs2 g1 g3 g4
      (q1.weaken h.top g1.le le_rfl (min_le_right _ _) le_rfl) (q2.weaken h.top (by linarith) le_rfl (min_le_right _ _) le_rfl)) h0 hK₀
  have e1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < η / (2 * (|K₀| + 1)) := nhdsWithin_le_nhds (eventually_lt_nhds (by positivity))
  filter_upwards [Ioc_mem_nhdsGT hρ₀, e1] with ρ hρ h2
  obtain ⟨d, hd, hd'⟩ := hhalf hρ.1 hρ.2
  have hρ0 : 0 < ρ := hρ.1
  refine ⟨d, hd'.mono fun n hn => ?_, FitsSlab.weaken h.top hd hρ0.le hs1 (min_le_left _ _) hb1⟩
  have h3 := mul_le_mul_of_nonneg_left hn hρ0.le
  have h4 : ρ * (K₀ + C * σ₁ / ρ) = ρ * K₀ + C * σ₁ := by field_simp
  rw [lt_div_iff₀ (by positivity)] at h2
  have h5 : ρ * K₀ ≤ ρ * |K₀| := mul_le_mul_of_nonneg_left (le_abs_self _) hρ0.le
  rw [h4] at h3
  calc R n * ρ * tiltDist (d n) (K.dir j n) = ρ * (R n * tiltDist (d n) (K.dir j n)) := by ring
    _ ≤ η := by linarith

/-- **Lemma 2.3 (ii)**: on the side of the class `j` of a flat point a slab off the tangent carries, at every small size `ρ`, a lattice whose direction is within `η/(Rρ)` of that of `j`. -/
theorem sideFits : SideFits := sideFits_of collarFits latticeUnique

/-- **`SideFits` below a flat point**: the class `i` on the side of `-c`, slabs between the levels `-c'` and `-a`. -/
theorem sideFits_below {G : Set ℝ²} {R : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {μ : Measure ℝ²} [IsFiniteMeasure μ]
    (hs : SideFits) (h : Lim G R Y o tri μ) (K : Classes G R Y o μ) (i : K.ι) {x c : ℝ²} {φ : ℝ} (hx : x ∈ G) (hc : c ≠ 0) (hν : ‖c‖⁻¹ • c = e (φ + π / 2))
    (hflat : Dens.FlatAt μ x c) (hE : Dens.FillsHalf (K.E i) x (-c)) {l a c' σ ε η : ℝ} (hl : 0 < l) (ha : 0 < a) (hac : a < c') (hσ : 0 < σ) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ d : ℕ → ℝ, (∀ᶠ n in atTop, R n * ρ * tiltDist (d n) (K.dir i n) ≤ η) ∧ FitsSlab R Y o σ ε d x φ l (-c') (-a) ρ := by
  filter_upwards [hs h K i x (-c) (φ + π) hx (neg_ne_zero.2 hc) (normal_neg hν) (flatAt_neg hflat) hE l a c' σ ε η hl ha hac hσ hε hη] with ρ ⟨d, h1, h2⟩
  refine ⟨d, h1, fitsSlab_flip.1 ?_⟩
  rwa [neg_neg, neg_neg]

end

end E99Hoop.Box
