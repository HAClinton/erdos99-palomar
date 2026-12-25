module

public import E99Hoop.Wall.ListWall

@[expose] public section

/-!
# Lemma 4.7, second half: the count, and `ListBound` (Lean push HWALL, helper C)

* `count`: over every stretch the ramp sum of the wall of a list is at least that of the bare lattice, plus the points put in at the anchors well inside the
  stretch, less the sites taken out at the anchors in or near it, less 1 (the site 0 of depth 0).
* `BareStretch`: the finite form for the bare lattice: for every ramp and length some stretch costs at most `√3/4·N` and an error. It follows from task A, item 4,
  which gives more (the stretch is `[0, N)` or `[-N, 0)`, and one `C` serves all tilts).
* `E99Hoop.listBound`: `Equidist` and `BareStretch` give `ListBound`. The gains may be negative: `Equidist` counts the anchors from both sides. The ramp of `CostLE` is
  chosen after the wall, and the bare form holds for every ramp, so no change of ramps (`StretchChange`) is needed.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.ListWall

noncomputable section

/-- The bare lattice in the closed half plane. -/
def bare (τ : ℝ) : Set ℝ² := {p ∈ unitLattice τ 0 | p 1 ≤ 0}

theorem strip_bare_finite (τ s N D : ℝ) : (strip (bare τ) s N D).Finite :=
  strip_finite (X := bare τ) ((sep_unitLattice τ 0).mono (show bare τ ⊆ unitLattice τ 0 from fun _ hp => hp.1)) (fun _ hp => hp.2) s N D

theorem depthSites_finite (τ s N hi : ℝ) {lo : ℝ} (hlo : 0 ≤ lo) : (depthSites τ 0 s N lo hi).Finite := by
  refine (strip_bare_finite τ s N hi).subset ?_
  rintro p ⟨⟨hp, h1, h2⟩, h3, h4⟩
  exact ⟨⟨hp, by linarith⟩, h1, h2, by linarith⟩

theorem mem_anchors_of_depthSites {τ s N : ℝ} {t : Tmpl} {p : ℝ²} (hp : p ∈ depthSites τ 0 s N t.lo t.hi) : p ∈ anchors τ t := ⟨hp.1.1, hp.2.1, hp.2.2⟩

theorem radius_le {ι : Type} [Fintype ι] {τ : ℝ} {W : ι → Tmpl} (h : ListValid τ W) {i : ι} {v : ℝ²} (hv : (W i).hi + ‖v‖ ≤ skin W) :
    |(rot τ v) 0| ≤ skin W := by
  have h1 := abs_coord_le (rot τ v) 0
  rw [norm_rot] at h1
  linarith [h.lo_nonneg i, h.lo_le i]

/-- **The count over a stretch.** -/
theorem count {ι : Type} [Fintype ι] {τ : ℝ} {W : ι → Tmpl} (hτ : GoodTilt τ) (h : ListValid τ W) {T K : ℝ} (hT : skin W ≤ T) (hK : 0 < K) (s N : ℝ) :
    ∑ᶠ p ∈ strip (bare τ) s N (T + K), ramp T K (-p 1) +
        ∑ i, ((depthSites τ 0 (s + skin W) (N - 2 * skin W) (W i).lo (W i).hi).ncard : ℝ) * (W i).A.card -
        ∑ i, ((depthSites τ 0 (s - skin W) (N + 2 * skin W) (W i).lo (W i).hi).ncard : ℝ) * (W i).Z.card - 1 ≤
      ∑ᶠ p ∈ strip (listWall τ W) s N (T + K), ramp T K (-p 1) := by
  classical
  set R := skin W with hR
  have hR0 : 0 ≤ R := skin_nonneg W
  have hw := listWall_isWall h
  have hB := strip_bare_finite τ s N (T + K)
  have hX := strip_finite hw.1 hw.2.1 s N (T + K)
  have hin : ∀ i, (depthSites τ 0 (s + R) (N - 2 * R) (W i).lo (W i).hi).Finite := fun i => depthSites_finite _ _ _ _ (h.lo_nonneg i)
  have hout : ∀ i, (depthSites τ 0 (s - R) (N + 2 * R) (W i).lo (W i).hi).Finite := fun i => depthSites_finite _ _ _ _ (h.lo_nonneg i)
  rw [finsum_mem_eq_finite_toFinset_sum _ hB, finsum_mem_eq_finite_toFinset_sum _ hX]
  set f : ℝ² → ℝ := fun p => ramp T K (-p 1) with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p => ramp_nonneg _ _ _
  have hf1 : ∀ p, f p ≤ 1 := fun p => ramp_le_one _ _ _
  -- the points put in, and the sites taken out
  let PA : Finset (Σ _ : ι, ℝ² × ℝ²) := Finset.univ.sigma fun i => (hin i).toFinset ×ˢ (W i).A
  let PZ : Finset (Σ _ : ι, ℝ² × (ℤ × ℤ)) := Finset.univ.sigma fun i => (hout i).toFinset ×ˢ (W i).Z
  let gA : (Σ _ : ι, ℝ² × ℝ²) → ℝ² := fun x => x.2.1 + rot τ x.2.2
  let gZ : (Σ _ : ι, ℝ² × (ℤ × ℤ)) → ℝ² := fun x => x.2.1 + rot τ (site0 x.2.2)
  have memA : ∀ x ∈ PA, x.2.1 ∈ depthSites τ 0 (s + R) (N - 2 * R) (W x.1).lo (W x.1).hi ∧ x.2.2 ∈ (W x.1).A := by
    intro x hx
    have := (Finset.mem_sigma.1 hx).2
    rwa [Finset.mem_product, Set.Finite.mem_toFinset] at this
  have cardA : ((PA.image gA).card : ℝ) = ∑ i, ((depthSites τ 0 (s + R) (N - 2 * R) (W i).lo (W i).hi).ncard : ℝ) * (W i).A.card := by
    rw [Finset.card_image_of_injOn, Finset.card_sigma]
    · push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_product, Set.ncard_eq_toFinset_card _ (hin i)]
      push_cast
      rfl
    · rintro ⟨i, p, a⟩ hx ⟨j, q, b⟩ hy hxy
      obtain ⟨hp, ha⟩ := memA _ hx
      obtain ⟨hq, hb⟩ := memA _ hy
      have hd : dist (p + rot τ a) (q + rot τ b) < 1 := by
        rw [show p + rot τ a = q + rot τ b from hxy, dist_self]
        exact one_pos
      obtain ⟨rfl, rfl, rfl⟩ := new_far_new h (mem_anchors_of_depthSites hp) ha (mem_anchors_of_depthSites hq) hb hd
      rfl
  have cardZ : ((PZ.image gZ).card : ℝ) ≤ ∑ i, ((depthSites τ 0 (s - R) (N + 2 * R) (W i).lo (W i).hi).ncard : ℝ) * (W i).Z.card := by
    refine (Nat.cast_le.2 Finset.card_image_le).trans (le_of_eq ?_)
    rw [Finset.card_sigma]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_product, Set.ncard_eq_toFinset_card _ (hout i)]
    push_cast
    rfl
  have c0 : ∀ p v : ℝ², (p + rot τ v) 0 = p 0 + (rot τ v) 0 := fun p v => by rw [PiLp.add_apply]
  have subA : PA.image gA ⊆ hX.toFinset := by
    intro x hx
    obtain ⟨⟨i, p, a⟩, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hp, ha⟩ := memA _ hy
    have hp' := mem_anchors_of_depthSites hp
    obtain ⟨⟨-, h1, h2⟩, -, -⟩ := hp
    have h3 := abs_le.1 (radius_le h (hi_add_norm_le W ha))
    rw [Set.Finite.mem_toFinset]
    refine ⟨Or.inr ⟨i, p, hp', a, ha, rfl⟩, ?_, ?_, ?_⟩
    · change s ≤ (p + rot τ a) 0
      rw [c0]
      linarith [h3.1]
    · change (p + rot τ a) 0 < s + N
      rw [c0]
      linarith [h3.2]
    · change -(T + K) ≤ (p + rot τ a) 1
      linarith [depth_le hp' a, hi_add_norm_le W ha]
  have sumA : ∑ p ∈ PA.image gA, f p = (PA.image gA).card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨⟨i, p, a⟩, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hp, ha⟩ := memA _ hy
    rw [Nat.cast_one]
    exact ramp_eq_one hK (by linarith [depth_le (mem_anchors_of_depthSites hp) a, hi_add_norm_le W ha])
  have subB : hB.toFinset ⊆ (hX.toFinset \ PA.image gA) ∪ (PZ.image gZ ∪ {0}) := by
    intro q hq
    rw [Set.Finite.mem_toFinset] at hq
    obtain ⟨⟨hqL, hq0⟩, h1, h2, h3⟩ := hq
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_singleton]
    by_cases hz : q = 0
    · exact Or.inr (Or.inr hz)
    have hq1 : q 1 < 0 := lt_of_le_of_ne hq0 fun h0 => hz (hτ q (by simpa using mem_unitLattice_iff_sub.1 hqL) h0)
    by_cases ho : q ∈ outPts τ W
    · refine Or.inr (Or.inl ?_)
      obtain ⟨i, p, hp, z, hzZ, rfl⟩ := ho
      have h4 := abs_le.1 (radius_le h (hi_add_norm_site_le W hzZ))
      rw [c0] at h1 h2
      refine Finset.mem_image.2 ⟨⟨i, p, z⟩, ?_, rfl⟩
      refine Finset.mem_sigma.2 ⟨Finset.mem_univ i, Finset.mem_product.2 ⟨?_, hzZ⟩⟩
      rw [Set.Finite.mem_toFinset]
      exact ⟨⟨hp.1, by linarith [h4.2], by linarith [h4.1]⟩, hp.2.1, hp.2.2⟩
    · refine Or.inl (Finset.mem_sdiff.2 ⟨?_, ?_⟩)
      · rw [Set.Finite.mem_toFinset]
        exact ⟨Or.inl ⟨hqL, hq1, ho⟩, h1, h2, h3⟩
      · intro hx
        obtain ⟨⟨i, p, a⟩, hy, hxy⟩ := Finset.mem_image.1 hx
        obtain ⟨hp, ha⟩ := memA _ hy
        have h4 := new_far_kept h (mem_anchors_of_depthSites hp) ha hqL hq1 ho
        rw [show p + rot τ a = q from hxy, dist_self] at h4
        linarith
  have e1 : ∑ p ∈ hB.toFinset, f p ≤ ∑ p ∈ hX.toFinset \ PA.image gA, f p + ((PZ.image gZ).card + 1) := by
    calc ∑ p ∈ hB.toFinset, f p ≤ ∑ p ∈ (hX.toFinset \ PA.image gA) ∪ (PZ.image gZ ∪ {0}), f p :=
          Finset.sum_le_sum_of_subset_of_nonneg subB fun p _ _ => hf0 p
      _ ≤ ∑ p ∈ hX.toFinset \ PA.image gA, f p + ∑ p ∈ PZ.image gZ ∪ {0}, f p := by
          rw [← Finset.sum_union_inter]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => hf0 p)
      _ ≤ _ := by
          gcongr
          calc ∑ p ∈ PZ.image gZ ∪ {0}, f p ≤ ∑ p ∈ PZ.image gZ ∪ {0}, (1 : ℝ) := Finset.sum_le_sum fun p _ => hf1 p
            _ = ((PZ.image gZ ∪ {0}).card : ℝ) := by simp
            _ ≤ ((PZ.image gZ).card + 1 : ℝ) := by exact_mod_cast (Finset.card_union_le _ _).trans (by simp)
  have e2 := Finset.sum_sdiff (f := f) subA
  rw [sumA] at e2
  linarith

/-- **The bare lattice, finite form** (implied by task A, item 4): at every tilt, for every ramp and length, some stretch costs at most `√3/4·N` and an error. -/
def BareStretch : Prop :=
  ∀ τ : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ T K N : ℝ, 0 ≤ T → 1 ≤ K → 1 ≤ N →
    ∃ s : ℝ, stretchCost {p ∈ unitLattice τ 0 | p 1 ≤ 0} T K s N ≤ √3 / 4 * N + C * (N / K + T + K + 1)

/-- The two counts of anchors, summed over the windows. -/
theorem windows_sum {ι : Type} [Fintype ι] {W : ι → Tmpl} {τ R ε N s h : ℝ} (hR : 0 ≤ R) (hε : 0 ≤ ε) (hd : ∀ i, (W i).lo ≤ (W i).hi)
    (H1 : ∀ i, |h * ((depthSites τ 0 (s + R) (N - 2 * R) (W i).lo (W i).hi).ncard : ℝ) - ((W i).hi - (W i).lo) * (N - 2 * R)| ≤ ε * (N - 2 * R))
    (H2 : ∀ i, |h * ((depthSites τ 0 (s - R) (N + 2 * R) (W i).lo (W i).hi).ncard : ℝ) - ((W i).hi - (W i).lo) * (N + 2 * R)| ≤ ε * (N + 2 * R)) :
    (∑ i, (W i).gain * ((W i).hi - (W i).lo)) * N - ε * N * (∑ i, (((W i).A.card : ℝ) + (W i).Z.card)) -
        2 * R * (∑ i, (((W i).A.card : ℝ) + (W i).Z.card) * ((W i).hi - (W i).lo)) - 2 * R * ε * (∑ i, (((W i).A.card : ℝ) + (W i).Z.card)) ≤
      h * (∑ i, ((depthSites τ 0 (s + R) (N - 2 * R) (W i).lo (W i).hi).ncard : ℝ) * (W i).A.card) -
        h * (∑ i, ((depthSites τ 0 (s - R) (N + 2 * R) (W i).lo (W i).hi).ncard : ℝ) * (W i).Z.card) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have a1 := (abs_le.1 (H1 i)).1
  have a2 := (abs_le.1 (H2 i)).2
  have hA : (0 : ℝ) ≤ (W i).A.card := Nat.cast_nonneg _
  have hZ : (0 : ℝ) ≤ (W i).Z.card := Nat.cast_nonneg _
  have b1 := mul_le_mul_of_nonneg_left a1 hA
  have b2 := mul_le_mul_of_nonneg_left a2 hZ
  have b3 : 0 ≤ R * ε * (W i).A.card := mul_nonneg (mul_nonneg hR hε) hA
  have b4 : 0 ≤ R * ((W i).hi - (W i).lo) * ((W i).A.card + (W i).Z.card) :=
    mul_nonneg (mul_nonneg hR (sub_nonneg.2 (hd i))) (add_nonneg hA hZ)
  unfold Tmpl.gain
  linarith

/-- **Lemma 4.7 for real templates**, from the equidistribution and the bare lattice. -/
theorem _root_.E99Hoop.listBound (hE : Equidist) (hB : BareStretch) : ListBound := by
  intro n τ W hτ h
  obtain ⟨C, hC, hB⟩ := hB τ
  refine ⟨0, listWall τ W, ?_⟩
  intro δ hδ M
  obtain ⟨R, hR⟩ : ∃ R, R = skin W := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := hR ▸ skin_nonneg W
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ i, (((W i).A.card : ℝ) + (W i).Z.card) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := hQ ▸ Finset.sum_nonneg fun i _ => add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨Q', hQ'⟩ : ∃ Q', Q' = ∑ i, (((W i).A.card : ℝ) + (W i).Z.card) * ((W i).hi - (W i).lo) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ i, (W i).gain * ((W i).hi - (W i).lo) := ⟨_, rfl⟩
  obtain ⟨ε, hε0, hεQ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * Q ≤ δ / 4 := by
    refine ⟨δ / (4 * (Q + 1)), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  choose N₀ hN₀ using fun i => hE τ hτ (W i).lo (W i).hi (h.lo_le i) ε hε0
  obtain ⟨N₁, hN₁⟩ := Finset.exists_le (Finset.univ.image N₀)
  -- the ramp, then the length
  obtain ⟨K, hKM, hK1, hKC⟩ : ∃ K : ℝ, M ≤ K ∧ 1 ≤ K ∧ 4 * C ≤ δ * K := by
    refine ⟨max (max M 1) (4 * C / δ), (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _), ?_⟩
    have := (div_le_iff₀ hδ).1 (le_max_right (max M 1) (4 * C / δ))
    linarith
  obtain ⟨E, hEdef⟩ : ∃ E, E = C * (R + K + 1) + 2 * R * Q' + 2 * R * ε * Q + 1 := ⟨_, rfl⟩
  obtain ⟨N, hN1, hNM, hNN, hNE⟩ : ∃ N : ℝ, 1 ≤ N ∧ M * (R + K + 1) ≤ N ∧ N₁ + 2 * R ≤ N ∧ 4 * E ≤ δ * N := by
    refine ⟨max (max 1 (M * (R + K + 1))) (max (N₁ + 2 * R) (4 * E / δ)), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _), ?_⟩
    have := (div_le_iff₀ hδ).1 ((le_max_right (N₁ + 2 * R) (4 * E / δ)).trans (le_max_right (max 1 (M * (R + K + 1))) _))
    linarith
  have hi : ∀ i, N₀ i ≤ N₁ := fun i => hN₁ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨s, hs⟩ := hB R K N hR0 hK1 hN1
  refine ⟨R, K, s, N, hR0, by linarith, by linarith, hKM, hNM, hR ▸ listWall_isWall h, ?_⟩
  have hc := count hτ h (T := R) (K := K) hR.ge (by linarith) s N
  have hcost : stretchCost (bare τ) R K s N ≤ √3 / 4 * N + C * (N / K + R + K + 1) := hs
  have key := windows_sum (W := W) (τ := τ) (N := N) (s := s) hR0 hε0.le h.lo_le (fun i => hN₀ i (N - 2 * R) (by linarith [hi i]) 0 (s + R))
    (fun i => hN₀ i (N + 2 * R) (by linarith [hi i]) 0 (s - R))
  rw [← hR] at hc
  rw [← hQ, ← hQ', ← hG] at key
  rw [← hG]
  unfold stretchCost at hcost ⊢
  have h3 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hc2 := mul_le_mul_of_nonneg_left hc (show 0 ≤ √3 / 2 by positivity)
  have hNK : C * (N / K) ≤ δ / 4 * N := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have hεN : ε * Q * N ≤ δ / 4 * N := mul_le_mul_of_nonneg_right hεQ (by linarith)
  have hδN : 0 ≤ δ * N := mul_nonneg hδ.le (by linarith)
  generalize ∑ᶠ p ∈ strip (bare τ) s N (R + K), ramp R K (-p 1) = SB at hcost hc2
  generalize ∑ᶠ p ∈ strip (listWall τ W) s N (R + K), ramp R K (-p 1) = SX at hc2 ⊢
  generalize ∑ i, ((depthSites τ 0 (s + R) (N - 2 * R) (W i).lo (W i).hi).ncard : ℝ) * (W i).A.card = SA at key hc2
  generalize ∑ i, ((depthSites τ 0 (s - R) (N + 2 * R) (W i).lo (W i).hi).ncard : ℝ) * (W i).Z.card = SZ at key hc2
  linarith

end

end E99Hoop.ListWall
