module

public import E99Hoop.ShortRun.StripArea
public import E99Hoop.ShortRun.StripCols

@[expose] public section

/-!
# The price of a boundary in a rectangle, 4: the proof of `StripPrice` (Lean push HRIM, helper B)

`stripPrice_of : BlockFlux b → ColumnVar → StripPrice b`, for `b > 0`.

* `St.Data`: the hypotheses of `StripPrice` in the frame `z₀ = 0`, `φ = 0`, for one finite set.
* `St.limit_cost`: a sequence of such data with `S n, M n → ∞`. By `BlockFlux` there is a limit measure `μ` and a set `E`. `E` fills the deep strip and leaves the shallow squares
  empty, each up to a share `π/20` of the area (`St.area_le`). So the columns over the squares of `W` meet both `E` and its complement (`St.level_cost`: otherwise a strip would have
  more than its excess), and `ColumnVar` gives mass `≥ b (1 - 2κ) |W|`; lower semicontinuity gives the excess.
* `St.core`: the constants `M`, `S₀` for one set `W`, by contradiction; then the largest over all `W ⊆ {0, …, K - 1}`, and the frame (`St.fr`).

Rows proposed (the registry holds the reviewed verdict): none of its own; (T2) and (6.10) of the text.
-/

open scoped EuclideanGeometry Topology
open Real MeasureTheory Filter

namespace E99Hoop.ShortRun

noncomputable section

namespace St

/-- The hypotheses of `StripPrice` for one finite set, in the frame. -/
structure Data (b σ₀ : ℝ) (K : ℕ) (p₁ p₂ q₁ q₂ κ : ℝ) (W : Finset ℕ) (M : ℝ) (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (S θ : ℝ) (θW : ℕ → ℝ) : Prop where
  sep : Sep (Y : Set ℝ²)
  del : IsDelaunay Y 𝒯
  adm : ∀ T ∈ 𝒯, AdmissibleF T
  sub : cbox 0 (K * S) (p₁ * S) (q₂ * S) ⊆ hull Y
  fitQ : ∃ o : ℝ², Fits (unitLattice θ o) (Y : Set ℝ²) (cbox (κ * S) ((K - κ) * S) (q₁ * S) (q₂ * S)) σ₀ (K * (q₂ - q₁) / 4000 * S ^ 2)
  exQ : exIn 𝒯 (cbox (κ * S) ((K - κ) * S) (q₁ * S) (q₂ * S)) ≤ b * (q₂ - q₁) / 4 * S
  fitP : ∀ k ∈ W, ∃ o : ℝ², Fits (unitLattice (θW k) o) (Y : Set ℝ²) (cbox ((k + κ) * S) ((k + 1 - κ) * S) (p₁ * S) (p₂ * S)) σ₀ ((p₂ - p₁) / 4000 * S ^ 2)
  exP : ∀ k ∈ W, exIn 𝒯 (cbox ((k + κ) * S) ((k + 1 - κ) * S) (p₁ * S) (p₂ * S)) ≤ b * (p₂ - p₁) / 4 * S
  far : ∀ k ∈ W, M ≤ S * tiltDist (θW k) θ

theorem FluxLe.mono {b : ℝ} {G U : Set ℝ²} {μ : Measure ℝ²} {E : Set ℝ²} (h : FluxLe b G μ E) (hU : U ⊆ G) : FluxLe b U μ E :=
  fun f hf hf0 v hv => h f ⟨hf.smooth, hf.compact, hf.supp.trans hU⟩ hf0 v hv

/-- The excess of the open part is at most that of the closed rectangle. -/
theorem exIn_scaled_le {𝒯 : Finset (Finset ℝ²)} (ha : ∀ T ∈ 𝒯, AdmissibleF T) {S : ℝ} (hS : 0 < S) (t₁ t₂ y₁ y₂ : ℝ) :
    exIn 𝒯 (scaled S (box t₁ t₂ y₁ y₂)) ≤ exIn 𝒯 (cbox (t₁ * S) (t₂ * S) (y₁ * S) (y₂ * S)) :=
  exIn_mono (scaled_box_subset hS _ _ _ _) fun T hT _ => (ha T hT).exF_nonneg

/-- The mass of a rectangle from the excess of the finite sets. -/
theorem mass_le {μ : Measure ℝ²} {G : Set ℝ²} {R : ℕ → ℝ} {𝒯 : ℕ → Finset (Finset ℝ²)} (hR : ∀ n, 0 < R n) (ha : ∀ n, ∀ T ∈ 𝒯 n, AdmissibleF T)
    (hlsc : ∀ U : Set ℝ², IsOpen U → U ⊆ G → ∀ δ > 0, ∀ᶠ n in atTop, (μ.real U - δ) * R n ≤ exIn (𝒯 n) (scaled (R n) U)) {t₁ t₂ y₁ y₂ c : ℝ}
    (hU : box t₁ t₂ y₁ y₂ ⊆ G) (hc : ∀ n, exIn (𝒯 n) (cbox (t₁ * R n) (t₂ * R n) (y₁ * R n) (y₂ * R n)) ≤ c * R n) : μ.real (box t₁ t₂ y₁ y₂) ≤ c := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨n, hn⟩ := (hlsc _ (isOpen_box t₁ t₂ y₁ y₂) hU δ hδ).exists
  have h1 := le_of_mul_le_mul_right (hn.trans ((exIn_scaled_le (ha n) (hR n) _ _ _ _).trans (hc n))) (hR n)
  linarith

/-- The numbers of `level_cost`: a share `π/20` of the area can't pay for a quarter of the height. -/
theorem numbers {b h w K : ℝ} (hb : 0 < b) (hh : 0 < h) (hw : K / 2 ≤ w) (hK : 0 < K) : b * h / 4 < b * (h - 200 * π * (K * h / 4000) / w) := by
  have hw0 : 0 < w := by linarith
  have h1 : 200 * π * (K * h / 4000) / w ≤ 0.32 * h := by
    rw [div_le_iff₀ hw0]
    have h2 : 200 * π * (K * h / 4000) ≤ 0.16 * (K * h) := by nlinarith [Real.pi_lt_d2, mul_pos hK hh]
    nlinarith [mul_le_mul_of_nonneg_left hw hh.le]
  nlinarith [mul_pos hb hh, mul_le_mul_of_nonneg_left h1 hb.le]

/-- **The limit of a sequence of data.** -/
theorem limit_cost {b : ℝ} (hb : 0 < b) (h1 : BlockFlux b) (h2 : ColumnVar) : ∃ σa > 0, ∀ {K : ℕ} {p₁ p₂ q₁ q₂ κ : ℝ} {W : Finset ℕ}, 0 < κ → κ < 1 / 4 →
    p₁ < p₂ → p₂ < q₁ → q₁ < q₂ → (∀ k ∈ W, k < K) → 0 < K →
    ∀ {M S θ : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {𝒯 : ℕ → Finset (Finset ℝ²)} {θW : ℕ → ℕ → ℝ} {B : ℝ}, Tendsto M atTop atTop → Tendsto S atTop atTop → (∀ n, 0 < S n) →
      (∀ n, Data b σa K p₁ p₂ q₁ q₂ κ W (M n) (Y n) (𝒯 n) (S n) (θ n) (θW n)) → (∀ n, exIn (𝒯 n) (cbox 0 (K * S n) (p₁ * S n) (q₂ * S n)) ≤ B * S n) →
      ∀ δ > 0, ∃ n, (b * (1 - 2 * κ) * W.card - δ) * S n ≤ exIn (𝒯 n) (cbox 0 (K * S n) (p₁ * S n) (q₂ * S n)) := by
  obtain ⟨σa, hσa, c, harea⟩ := area_le
  refine ⟨σa, hσa, fun {K p₁ p₂ q₁ q₂ κ W} hκ hκ4 hp hpq hq hW hK {M S θ Y 𝒯 θW B} hM hS hS0 hD hB δ hδ => ?_⟩
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hcb : ∀ n, scaled (S n) (box 0 K p₁ q₂) ⊆ cbox 0 (K * S n) (p₁ * S n) (q₂ * S n) := fun n => by
    have h := scaled_box_subset (hS0 n) 0 K p₁ q₂
    rwa [zero_mul] at h
  have hex : ∀ n, exIn (𝒯 n) (scaled (S n) (box 0 K p₁ q₂)) ≤ exIn (𝒯 n) (cbox 0 (K * S n) (p₁ * S n) (q₂ * S n)) := fun n =>
    exIn_mono (hcb n) fun T hT _ => ((hD n).adm T hT).exF_nonneg
  obtain ⟨ψ, hψ, μ, hμ, E, hE, -, hflux, hlsc, hnear, hfar⟩ := h1 Y 𝒯 S θ (box 0 K p₁ q₂) B (isOpen_box _ _ _ _) (isBounded_box _ _ _ _) (fun n => (hD n).sep)
    (fun n => (hD n).del) (fun n => (hD n).adm) hS (fun n => (hcb n).trans (hD n).sub) fun n => (hex n).trans (hB n)
  have hRt : Tendsto (fun n => S (ψ n)) atTop atTop := hS.comp hψ.tendsto_atTop
  have hMt : Tendsto (fun n => M (ψ n)) atTop atTop := hM.comp hψ.tendsto_atTop
  have hR0 : ∀ n, 0 < S (ψ n) := fun n => hS0 _
  -- the deep strip
  have hQG : box κ (K - κ) q₁ q₂ ⊆ box 0 K p₁ q₂ := box_subset hκ.le (by linarith) (by linarith) le_rfl
  have aQ : volume (box κ (K - κ) q₁ q₂ \ E) ≤ ENNReal.ofReal (200 * π * (K * (q₂ - q₁) / 4000)) := by
    refine harea (R := fun n => S (ψ n)) (Y := fun n => Y (ψ n)) (t := fun n => θ (ψ n))
      (V := fun n => cbox (κ * S (ψ n)) ((K - κ) * S (ψ n)) (q₁ * S (ψ n)) (q₂ * S (ψ n))) hRt (fun n => (hD _).sep) (isOpen_box κ (K - κ) q₁ q₂)
      (fun z hz => hz.1) (fun n => scaled_box_subset (hR0 n) _ _ _ _) (fun n => (hD _).fitQ) ?_
    filter_upwards [hfar] with z hz hzP
    obtain ⟨s₀, hs₀, h3⟩ := hz ⟨hQG hzP.1, hzP.2⟩ σa hσa (1 / 100) (by norm_num)
    refine ⟨s₀, hs₀, fun s hs hss => ?_⟩
    filter_upwards [h3 s hs hss (c / s + 1)] with n hn
    obtain ⟨θ', o, h4, h5⟩ := hn
    exact ⟨θ', o, h4, by linarith⟩
  have mQ : μ.real (box κ (K - κ) q₁ q₂) ≤ b * (q₂ - q₁) / 4 := mass_le hR0 (fun n => (hD _).adm) hlsc hQG fun n => (hD _).exQ
  -- the shallow squares
  have hkK : ∀ k ∈ W, (k : ℝ) + 1 ≤ K := fun k hk => by exact_mod_cast hW k hk
  have hPG : ∀ k ∈ W, box (k + κ) (k + 1 - κ) p₁ p₂ ⊆ box 0 K p₁ q₂ := fun k hk =>
    box_subset (by positivity) (by linarith [hkK k hk]) le_rfl (by linarith)
  have aP : ∀ k ∈ W, volume (box (k + κ) (k + 1 - κ) p₁ p₂ \ Eᶜ) ≤ ENNReal.ofReal (200 * π * (1 * (p₂ - p₁) / 4000)) := by
    intro k hk
    refine harea (R := fun n => S (ψ n)) (Y := fun n => Y (ψ n)) (t := fun n => θW (ψ n) k)
      (V := fun n => cbox ((k + κ) * S (ψ n)) ((k + 1 - κ) * S (ψ n)) (p₁ * S (ψ n)) (p₂ * S (ψ n))) hRt (fun n => (hD _).sep)
      (isOpen_box (k + κ) (k + 1 - κ) p₁ p₂) (fun z hz => hz.1) (fun n => scaled_box_subset (hR0 n) _ _ _ _)
      (fun n => by rw [one_mul]; exact (hD _).fitP k hk) ?_
    filter_upwards [hnear] with z hz hzP
    obtain ⟨s₀, hs₀, h3⟩ := hz (not_not.1 hzP.2) σa hσa (1 / 100) (by norm_num)
    refine ⟨s₀, hs₀, fun s hs hss => ?_⟩
    obtain ⟨C, h4⟩ := h3 s hs hss
    filter_upwards [h4, hMt.eventually_gt_atTop (c / s + C)] with n hn hMn
    obtain ⟨θ', o, h5, h6⟩ := hn
    refine ⟨θ', o, h5, ?_⟩
    have h7 := (hD (ψ n)).far k hk
    have h8 := mul_le_mul_of_nonneg_left (tiltDist_triangle (θW (ψ n) k) θ' (θ (ψ n))) (hR0 n).le
    rw [tiltDist_comm (θW (ψ n) k) θ'] at h8
    linarith
  have mP : ∀ k ∈ W, μ.real (box (k + κ) (k + 1 - κ) p₁ p₂) ≤ b * (p₂ - p₁) / 4 := fun k hk =>
    mass_le hR0 (fun n => (hD _).adm) hlsc (hPG k hk) fun n => (hD _).exP k hk
  -- the columns over the squares meet both sets
  have hI : ∀ k : ℕ, MeasurableSet (Set.Ioo ((k : ℝ) + κ) (k + 1 - κ)) := fun k => measurableSet_Ioo
  have c1 : ∀ k ∈ W, volume (Set.Ioo ((k : ℝ) + κ) (k + 1 - κ) ∩ {t | volume {y ∈ Set.Ioo p₁ q₂ | (!₂[t, y] : ℝ²) ∈ E} = 0}) = 0 := by
    intro k hk
    by_contra hne
    have h3 := level_cost h2 hb hμ hE (Or.inl rfl) (a := 200 * π * (K * (q₂ - q₁) / 4000)) (show κ < K - κ by linarith) hq (FluxLe.mono hflux hQG)
      (by have := sub_pos.2 hq; positivity) aQ ((hI k).inter (measurable_col hE p₁ q₂ (measurableSet_singleton 0)))
      (fun t ht => ⟨by linarith [ht.1.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)], by linarith [ht.1.2, hkK k hk]⟩) hne
      fun t ht => measure_mono_null (fun y hy => by exact ⟨⟨by linarith [hy.1.1], hy.1.2⟩, hy.2⟩) ht.2
    have h4 := numbers (w := K - κ - κ) hb (sub_pos.2 hq) (by linarith) (by linarith : (0 : ℝ) < K)
    linarith
  have c2 : ∀ k ∈ W, volume (Set.Ioo ((k : ℝ) + κ) (k + 1 - κ) ∩ {t | volume {y ∈ Set.Ioo p₁ q₂ | (!₂[t, y] : ℝ²) ∈ Eᶜ} = 0}) = 0 := by
    intro k hk
    by_contra hne
    have h3 := level_cost h2 hb hμ hE (Or.inr rfl) (a := 200 * π * (1 * (p₂ - p₁) / 4000)) (show (k : ℝ) + κ < k + 1 - κ by linarith) hp
      (FluxLe.mono hflux (hPG k hk)) (by have := sub_pos.2 hp; positivity) (aP k hk) ((hI k).inter (measurable_col hE.compl p₁ q₂ (measurableSet_singleton 0)))
      (fun t ht => ht.1) hne fun t ht => measure_mono_null (fun y hy => by exact ⟨⟨hy.1.1, by linarith [hy.1.2]⟩, hy.2⟩) ht.2
    have h4 := numbers (w := k + 1 - κ - (k + κ)) hb (sub_pos.2 hp) (by linarith) one_pos
    linarith [mP k hk]
  -- the first half of `ColumnVar`
  set T : Set ℝ := ⋃ k ∈ W, Set.Ioo ((k : ℝ) + κ) (k + 1 - κ) with hT
  have hTm : MeasurableSet T := W.measurableSet_biUnion fun k _ => hI k
  have hTs : T ⊆ Set.Ioo 0 (K : ℝ) := by
    intro t ht
    obtain ⟨k, hk, h3⟩ := Set.mem_iUnion₂.1 ht
    exact ⟨by linarith [h3.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)], by linarith [h3.2, hkK k hk]⟩
  have hTv : volume.real T = (1 - 2 * κ) * W.card := by
    rw [hT, measureReal_biUnion_finset ?_ (fun k _ => hI k) fun k _ => by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top]
    · have h3 : ∀ k ∈ W, volume.real (Set.Ioo ((k : ℝ) + κ) (k + 1 - κ)) = 1 - 2 * κ := fun k _ => by
        rw [Real.volume_real_Ioo_of_le (by linarith)]
        ring
      rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul, mul_comm]
    · intro i _ j _ hij
      refine Set.disjoint_left.2 fun t h3 h4 => ?_
      rcases lt_or_gt_of_ne hij with h | h
      · have h5 : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        linarith [h3.2, h4.1]
      · have h5 : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        linarith [h4.2, h3.1]
  have hae : ∀ᵐ t, ∀ k ∈ W, t ∉ Set.Ioo ((k : ℝ) + κ) (k + 1 - κ) ∩ {t | volume {y ∈ Set.Ioo p₁ q₂ | (!₂[t, y] : ℝ²) ∈ E} = 0} ∧
      t ∉ Set.Ioo ((k : ℝ) + κ) (k + 1 - κ) ∩ {t | volume {y ∈ Set.Ioo p₁ q₂ | (!₂[t, y] : ℝ²) ∈ Eᶜ} = 0} :=
    (Finset.eventually_all W).2 fun k hk => (measure_eq_zero_iff_ae_notMem.1 (c1 k hk)).and (measure_eq_zero_iff_ae_notMem.1 (c2 k hk))
  have h3 := (h2 b μ E 0 K p₁ q₂ hb hμ hE (by linarith) (by linarith) hflux).1 T hTm hTs (by
    filter_upwards [hae] with t ht htT
    obtain ⟨k, hk, h3⟩ := Set.mem_iUnion₂.1 htT
    exact ⟨fun h => (ht k hk).1 ⟨h3, h⟩, fun h => (ht k hk).2 ⟨h3, h⟩⟩)
  rw [hTv] at h3
  obtain ⟨n, hn⟩ := (hlsc _ (isOpen_box 0 K p₁ q₂) subset_rfl δ hδ).exists
  refine ⟨ψ n, le_trans (mul_le_mul_of_nonneg_right ?_ (hR0 n).le) (hn.trans (hex _))⟩
  linarith

/-- **`StripPrice` in the frame, for one set `W`.** -/
theorem core {b : ℝ} (hb : 0 < b) (h1 : BlockFlux b) (h2 : ColumnVar) : ∃ σ₀ > 0, ∀ (K : ℕ) (p₁ p₂ q₁ q₂ κ δ : ℝ) (W : Finset ℕ), 0 < κ → κ < 1 / 4 →
    p₁ < p₂ → p₂ < q₁ → q₁ < q₂ → 0 < δ → ∃ M S₀ : ℝ, 0 < S₀ ∧ ((∀ k ∈ W, k < K) →
      ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (S θ : ℝ) (θW : ℕ → ℝ), S₀ ≤ S → Data b σ₀ K p₁ p₂ q₁ q₂ κ W M Y 𝒯 S θ θW →
        (b * (1 - 2 * κ) * W.card - δ) * S ≤ exIn 𝒯 (cbox 0 (K * S) (p₁ * S) (q₂ * S))) := by
  classical
  obtain ⟨σa, hσa, hlim⟩ := limit_cost hb h1 h2
  refine ⟨σa, hσa, fun K p₁ p₂ q₁ q₂ κ δ W hκ hκ4 hp hpq hq hδ => ?_⟩
  by_cases hW : ∀ k ∈ W, k < K
  swap
  · exact ⟨0, 1, one_pos, fun h => absurd h hW⟩
  rcases Nat.eq_zero_or_pos K with hK | hK
  · refine ⟨0, 1, one_pos, fun _ Y 𝒯 S θ θW hS hD => ?_⟩
    have hW0 : W = ∅ := Finset.eq_empty_of_forall_notMem fun k hk => by
      have := hW k hk
      omega
    have h3 : 0 ≤ exIn 𝒯 (cbox 0 (K * S) (p₁ * S) (q₂ * S)) := by
      unfold exIn
      exact Finset.sum_nonneg fun T hT => (hD.adm T (Finset.mem_filter.1 hT).1).exF_nonneg
    refine le_trans ?_ h3
    rw [hW0, Finset.card_empty, Nat.cast_zero, mul_zero, zero_sub]
    nlinarith
  by_contra hcon
  have hex : ∀ n : ℕ, ∃ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (S θ : ℝ) (θW : ℕ → ℝ), (n : ℝ) + 1 ≤ S ∧ Data b σa K p₁ p₂ q₁ q₂ κ W n Y 𝒯 S θ θW ∧
      exIn 𝒯 (cbox 0 (K * S) (p₁ * S) (q₂ * S)) < (b * (1 - 2 * κ) * W.card - δ) * S := by
    intro n
    by_contra hno
    refine hcon ⟨n, n + 1, by positivity, fun _ Y 𝒯 S θ θW hS hD => ?_⟩
    by_contra hlt
    exact hno ⟨Y, 𝒯, S, θ, θW, hS, hD, not_le.1 hlt⟩
  choose Y 𝒯 S θ θW hS hD hlt using hex
  have hSt : Tendsto S atTop atTop := tendsto_atTop_mono (fun n => by linarith [hS n]) tendsto_natCast_atTop_atTop
  obtain ⟨n, hn⟩ := hlim hκ hκ4 hp hpq hq hW hK tendsto_natCast_atTop_atTop hSt (fun n => by linarith [hS n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hD
    (fun n => (hlt n).le) δ hδ
  exact absurd (hlt n) (not_lt.2 hn)

end St

/-- **The price of a boundary in a rectangle**, from the limit at the scale `S` and the slicing of a set of finite perimeter. -/
theorem stripPrice_of {b : ℝ} (hb : 0 < b) (h1 : BlockFlux b) (h2 : ColumnVar) : StripPrice b := by
  classical
  obtain ⟨σ₀, hσ₀, hcore⟩ := St.core hb h1 h2
  refine ⟨σ₀, hσ₀, fun K p₁ p₂ q₁ q₂ κ δ hκ hκ4 _ hp hpq hq hδ => ?_⟩
  choose M S₀ hS₀ hcost using fun W : Finset ℕ => hcore K p₁ p₂ q₁ q₂ κ δ W hκ hκ4 hp hpq hq hδ
  refine ⟨∑ W ∈ (Finset.range K).powerset, |M W|, ∑ W ∈ (Finset.range K).powerset, S₀ W, fun Y 𝒯 z₀ φ S θ o W θW oW hS hsep hdel hadm hsub hfit hex hW => ?_⟩
  have hWK : W ∈ (Finset.range K).powerset := Finset.mem_powerset.2 fun k hk => Finset.mem_range.2 (hW k hk).1
  have hM' : M W ≤ ∑ W ∈ (Finset.range K).powerset, |M W| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun W => |M W|) (fun _ _ => abs_nonneg _) hWK)
  have hS' : S₀ W ≤ S := (Finset.single_le_sum (f := S₀) (fun W _ => (hS₀ W).le) hWK).trans hS
  have h3 := hcost W (fun k hk => (hW k hk).1) (Box.Mo.mv (St.fr z₀ φ) Y) (Box.Mo.mvT (St.fr z₀ φ) 𝒯) S (θ - φ) (fun k => θW k - φ) hS'
    { sep := Box.Mo.sep_mv hsep
      del := Box.Mo.isDelaunay_mv hdel
      adm := St.fr_admissible z₀ φ hadm
      sub := St.fr_hull hsub
      fitQ := ⟨_, St.fr_fits hfit⟩
      exQ := by rw [St.fr_exIn hdel]; exact hex
      fitP := fun k hk => ⟨_, St.fr_fits (hW k hk).2.1⟩
      exP := fun k hk => by rw [St.fr_exIn hdel]; exact (hW k hk).2.2.1
      far := fun k hk => by
        rw [sub_eq_add_neg, sub_eq_add_neg, Box.Mo.tiltDist_add_right]
        exact hM'.trans (hW k hk).2.2.2 }
  rwa [St.fr_exIn hdel] at h3

end

end E99Hoop.ShortRun
