module

public import E99Hoop.Lattice.Glue

@[expose] public section

/-!
# One lattice on a clean disk: from a tenth of the disk to the whole disk and to chains of disks (Lean push HD2, task F, part 3)

- `disk_at`: if every clean disk with small excess has a lattice that fits on the tenth of the disk, it has one that fits on the whole disk, with all
  numbers named (`Explicit.lean` chooses them). Each point `q` a little inside the disk has a lattice near it; walking from the centre to `q` in steps short against the
  size of the small disks relates it to the lattice at the centre (`rel_chain`). Finitely many small disks, their number depending on `ε` only, cover all but a
  thin ring; `glue_fits` and `fits_ring` finish.
- `chain_of_disk`: the same along a chain of overlapping disks (`OneLatticeChain`, Corollary D3′).
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Lat

noncomputable section

/- ### Smaller regions -/

private theorem clean_sub {𝒯 : Finset (Finset ℝ²)} {U V : Set ℝ²} (hUV : U ⊆ V) (h : CleanOn 𝒯 V) : CleanOn 𝒯 U :=
  ⟨fun T hT hn => h.1 T hT (hn.mono (Set.inter_subset_inter_right _ hUV)), hUV.trans h.2⟩

private theorem exMeet_sub {𝒯 : Finset (Finset ℝ²)} {U V : Set ℝ²} (hUV : U ⊆ V) (h : CleanOn 𝒯 V) : exMeet 𝒯 U ≤ exMeet 𝒯 V := by
  classical
  unfold exMeet
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro T hT
    rw [Finset.mem_filter] at hT ⊢
    exact ⟨hT.1, hT.2.mono (Set.inter_subset_inter_right _ hUV)⟩
  · intro T hT _
    rw [Finset.mem_filter] at hT
    exact (h.1 T hT.1 hT.2).exF_nonneg

/- ### Chains of disks -/

set_option maxHeartbeats 1600000 in
/-- **Corollary D3′ from Theorem D2.** -/
theorem chain_of_disk (h : OneLatticeDiskLarge) : OneLatticeChain := by
  intro σ hσ ε hε κ₀ hκ N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨1, one_pos, fun Y 𝒯 c r H _ _ _ _ _ _ => ⟨0, 0, ∅, ∅, ?_, ?_, ?_, ?_⟩⟩
    · simp; positivity
    · simp; positivity
    · intro y hy
      simp at hy
    · intro y hy
      simp at hy
  by_cases hκ1 : κ₀ ≤ 1
  swap
  · refine ⟨1, one_pos, fun Y 𝒯 c r H hH _ _ hr _ _ => ?_⟩
    exfalso
    obtain ⟨h1, h2⟩ := hr 0 hN
    rw [not_le] at hκ1
    norm_num at hH
    nlinarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨σ₀, hσ₀, hσ₀σ, hσ₀1⟩ : ∃ σ₀ > 0, σ₀ ≤ σ ∧ σ₀ ≤ 1 / 4 := ⟨min σ (1 / 4), by positivity, min_le_left _ _, min_le_right _ _⟩
  set D : ℝ := 2 * N + 1 with hD
  have hD0 : 0 ≤ D := by positivity
  set K : ℝ := 72 * N * (1 + D) * (D + 3) / κ₀ with hK
  have hK0 : 0 ≤ K := by positivity
  set σ' : ℝ := σ₀ / (2 * K + 25) with hσ'
  have hσ'0 : 0 < σ' := by positivity
  have hσ'K : σ' * (2 * K + 25) = σ₀ := by
    rw [hσ']
    field_simp
  have hKσ : 0 ≤ K * σ' := by positivity
  obtain ⟨ε', hε', hε'1, hε'2⟩ : ∃ ε' > 0, ε' ≤ κ₀ ^ 2 / 100 ∧ ε' ≤ ε / (2 * N) :=
    ⟨min (κ₀ ^ 2 / 100) (ε / (2 * N)), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨ϑ', hϑ', H₀, h⟩ := h σ' hσ'0 ε' hε'
  set Hb : ℝ := 1 + |H₀| / κ₀ + 100 / κ₀ + 32 * N / ε with hHb
  have hHb0 : 0 < Hb := by positivity
  refine ⟨min (ϑ' * κ₀) (1 / Hb), by positivity, ?_⟩
  intro Y 𝒯 c r H hH hY h𝒯 hr hc hcl
  have hϑ0 : 0 < min (ϑ' * κ₀) (1 / Hb) := by positivity
  have hHH : Hb ≤ H := ((le_one_div hϑ0 hHb0).1 (min_le_right _ _)).trans hH
  have a1 : 0 ≤ |H₀| / κ₀ := by positivity
  have a2 : 0 ≤ 100 / κ₀ := by positivity
  have a3 : 0 ≤ 32 * N / ε := by positivity
  have hH1 : 1 ≤ H := by linarith
  have hH0 : 0 < H := by linarith
  have hH2 : H₀ ≤ κ₀ * H := by
    have h1 : |H₀| / κ₀ ≤ H := by linarith
    rw [div_le_iff₀ hκ] at h1
    linarith [le_abs_self H₀]
  have hH3 : 100 ≤ κ₀ * H := by
    have h1 : 100 / κ₀ ≤ H := by linarith
    rw [div_le_iff₀ hκ] at h1
    linarith
  have hH4 : 32 * N ≤ ε * H := by
    have h1 : 32 * N / ε ≤ H := by linarith
    rw [div_le_iff₀ hε] at h1
    linarith
  -- the lattices
  have hex : ∀ j < N, ∃ (θ : ℝ) (o : ℝ²), Fits (unitLattice θ o) Y (Metric.closedBall (c j) (r j)) σ' (ε' * H ^ 2) := by
    intro j hj
    obtain ⟨r1, r2⟩ := hr j hj
    have h1 : exMeet 𝒯 (Metric.closedBall (c j) (r j)) ≤ ϑ' * r j := by
      refine (hcl j hj).2.trans ?_
      calc _ ≤ ϑ' * κ₀ * H := by gcongr; exact min_le_left _ _
        _ = ϑ' * (κ₀ * H) := by ring
        _ ≤ _ := by gcongr
    obtain ⟨θ, o, hf⟩ := h Y 𝒯 (c j) (r j) (hH2.trans r1) hY h𝒯 (hcl j hj).1 h1
    refine ⟨θ, o, hf.mono subset_rfl le_rfl ?_⟩
    have : 0 ≤ r j := by linarith
    gcongr
  choose! θ o hfit using hex
  -- the centres
  have hz : ∀ j < N, 0 < j → ∃ i < j, ∃ z, Metric.closedBall z (κ₀ * H) ⊆ Metric.closedBall (c i) (r i) ∩ Metric.closedBall (c j) (r j) ∧
      dist z (c i) ≤ H ∧ dist z (c j) ≤ H := by
    intro j hj hj0
    obtain ⟨i, hi, z, hz⟩ := hc j hj hj0
    have h1 := hz (Metric.mem_closedBall_self (by positivity))
    exact ⟨i, hi, z, hz, (Metric.mem_closedBall.1 h1.1).trans (hr i (hi.trans hj)).2, (Metric.mem_closedBall.1 h1.2).trans (hr j hj).2⟩
  have hcen : ∀ j < N, dist (c j) (c 0) ≤ 2 * j * H := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp
      · obtain ⟨i, hi, z, -, z1, z2⟩ := hz j hj hj0
        have h1 := ih i hi (hi.trans hj)
        have h2 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hi
        have h3 := dist_triangle (c j) (c i) (c 0)
        have h4 := dist_triangle_left (c j) (c i) z
        nlinarith
  have hcenN : ∀ j < N, dist (c j) (c 0) ≤ 2 * N * H := by
    intro j hj
    have h2 : (j : ℝ) ≤ N := by exact_mod_cast hj.le
    refine (hcen j hj).trans ?_
    gcongr
  -- relate all to the first
  set s : ℝ := 2 * N * (36 * σ' / (κ₀ * H) * (1 + D)) with hs
  have hs0 : 0 ≤ s := by positivity
  have hsK : s * (H * (D + 3)) = K * σ' := by
    rw [hs, hK]
    field_simp
    ring
  have hs1 : s * (H * (D + 3)) ≤ σ₀ / 2 := by
    rw [hsK]
    linarith
  have hs2 : s ≤ 1 := by
    have h1 : 1 ≤ H * (D + 3) := by nlinarith
    nlinarith
  have hrel := rel_chain (Y := Y) (θ := θ) (o := o) (c₀ := c 0) (ρ := κ₀ * H) (σ := σ') (H := H) (D := D) (N := N) hH3 hσ'0.le (by linarith)
    (by nlinarith) hD0 hs2 (by
      intro j hj hj0
      obtain ⟨i, hi, z, hzs, z1, z2⟩ := hz j hj hj0
      have h1 : ε' * H ^ 2 ≤ (κ₀ * H) ^ 2 / 100 := by
        calc _ ≤ κ₀ ^ 2 / 100 * H ^ 2 := by gcongr
          _ = _ := by ring
      refine ⟨i, hi, z, ?_, (hfit i (hi.trans hj)).mono (hzs.trans Set.inter_subset_left) le_rfl h1,
        (hfit j hj).mono (hzs.trans Set.inter_subset_right) le_rfl h1⟩
      have h2 := dist_triangle z (c j) (c 0)
      have h3 := hcenN j hj
      rw [hD]
      linarith)
  have hgl := glue_fits (Y := Y) (sep_unitLattice (θ 0) (o 0)) (Finset.range N) c r (fun j => unitLattice (θ j) (o j)) (c₀ := c 0) (H := H) (D := D)
    (s := s) (σ := σ₀) (σ' := σ') (m := ε' * H ^ 2) hH1 hσ₀1 (by linarith) hs0 hs1
    (fun j hj => ⟨by linarith [(hr j (Finset.mem_range.1 hj)).1], (hr j (Finset.mem_range.1 hj)).2⟩)
    (fun j hj => (hcenN j (Finset.mem_range.1 hj)).trans (by rw [hD]; linarith))
    (fun j hj => hfit j (Finset.mem_range.1 hj)) (fun j hj => hrel j (Finset.mem_range.1 hj))
  refine ⟨θ 0, o 0, hgl.mono (by simp only [Finset.mem_range]; exact subset_rfl) hσ₀σ ?_⟩
  rw [Finset.card_range]
  have h1 : (N : ℝ) * ε' ≤ ε / 2 := by
    rw [le_div_iff₀ (by positivity)] at hε'2
    linarith
  have h2 : (N : ℝ) * ε' * H ^ 2 ≤ ε / 2 * H ^ 2 := by gcongr
  have h3 : 32 * N * H ≤ ε * H * H := by gcongr
  nlinarith

/- ### The whole disk -/

set_option maxHeartbeats 1600000 in
/-- **From the tenth of each disk to the whole disk**, with all numbers named: `a` is the width of the ring left out, `a/10` the size of the small disks,
`P` their centres, `n` the number of steps of a walk, `σ'`, `ε₁` the accuracy asked for on the small disks. -/
theorem disk_at {σ₀ ε a η σ' ε₁ ϑ₁ H₁ : ℝ} {n : ℕ} {P : Finset ℝ²} (hσ₀1 : σ₀ ≤ 1 / 4) (hε : 0 < ε) (ha : 0 < a) (ha1 : a ≤ 1 / 2)
    (ha2 : a ≤ ε / 32) (hη : η = a / 10) (hn2 : 2 ≤ n * η) (hPs : (P : Set ℝ²) ⊆ Metric.closedBall 0 (1 - a))
    (hPc : Metric.closedBall (0 : ℝ²) (1 - a) ⊆ ⋃ x ∈ P, Metric.ball x η) (hσ'0 : 0 < σ') (hσ'K : σ' * (2 * (1152 * (n + 1) / η) + 25) ≤ σ₀)
    (hε₁ : 0 < ε₁) (hε₁1 : ε₁ ≤ 1 / 40000) (hPε : (P.card : ℝ) * ε₁ ≤ ε / 4)
    (h : ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (c : ℝ²) (H : ℝ), H₁ ≤ H → Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 → CleanOn 𝒯 (Metric.closedBall c H) →
      exMeet 𝒯 (Metric.closedBall c H) ≤ ϑ₁ * H → ∃ (θ : ℝ) (o : ℝ²), Fits (unitLattice θ o) Y (Metric.closedBall c (H / 10)) σ' (ε₁ * H ^ 2)) :
    ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (c : ℝ²) (H : ℝ), 1 + |H₁| / a + 200 / η + 64 * P.card / ε + 32 / ε ≤ H →
      Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 → CleanOn 𝒯 (Metric.closedBall c H) → exMeet 𝒯 (Metric.closedBall c H) ≤ ϑ₁ * a * H →
      ∃ (θ : ℝ) (o : ℝ²), Fits (unitLattice θ o) Y (Metric.closedBall c H) σ₀ (ε * H ^ 2) := by
  have hη0 : 0 < η := by rw [hη]; positivity
  have hn0 : (0 : ℝ) < n := by
    rcases (Nat.cast_nonneg (α := ℝ) n).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at hn2
      norm_num at hn2
    · exact h0
  set K : ℝ := 1152 * (n + 1) / η with hK
  have hK0 : 0 ≤ K := by positivity
  have hKσ : 0 ≤ K * σ' := by positivity
  intro Y 𝒯 c H hH hY h𝒯 hcl hexc
  have a1 : 0 ≤ |H₁| / a := by positivity
  have a2 : 0 ≤ 200 / η := by positivity
  have a3 : 0 ≤ 64 * P.card / ε := by positivity
  have a4 : 0 ≤ 32 / ε := by positivity
  have hH1 : 1 ≤ H := by linarith
  have hH0 : 0 < H := by linarith
  have hH2 : H₁ ≤ a * H := by
    have h1 : |H₁| / a ≤ H := by linarith
    rw [div_le_iff₀ ha] at h1
    linarith [le_abs_self H₁]
  have hH3 : 200 ≤ η * H := by
    have h1 : 200 / η ≤ H := by linarith
    rw [div_le_iff₀ hη0] at h1
    linarith
  have hH4 : 64 * P.card ≤ ε * H := by
    have h1 : 64 * P.card / ε ≤ H := by linarith
    rw [div_le_iff₀ hε] at h1
    linarith
  have hH5 : 32 ≤ ε * H := by
    have h1 : 32 / ε ≤ H := by linarith
    rw [div_le_iff₀ hε] at h1
    linarith
  -- a lattice near each point
  have hex : ∀ q : ℝ², dist q c ≤ (1 - a) * H → ∃ (θ : ℝ) (o : ℝ²), Fits (unitLattice θ o) Y (Metric.closedBall q (η * H)) σ' (ε₁ * (a * H) ^ 2) := by
    intro q hq
    have hsub : Metric.closedBall q (a * H) ⊆ Metric.closedBall c H := Metric.closedBall_subset_closedBall' (by linarith)
    obtain ⟨θ, o, hf⟩ := h Y 𝒯 q (a * H) hH2 hY h𝒯 (clean_sub hsub hcl) ((exMeet_sub hsub hcl).trans (by linarith))
    refine ⟨θ, o, hf.mono ?_ le_rfl le_rfl⟩
    rw [hη, show a / 10 * H = a * H / 10 by ring]
  choose! θ o hfit using hex
  have hm1 : ε₁ * (a * H) ^ 2 ≤ (η * H / 2) ^ 2 / 100 := by
    calc _ ≤ 1 / 40000 * (a * H) ^ 2 := by gcongr
      _ = _ := by rw [hη]; ring
  -- relate it to the lattice at the centre
  set s : ℝ := 2 * ((n + 1 : ℕ) : ℝ) * (36 * σ' / (η * H / 2) * (1 + 1)) with hs
  have hs0 : 0 ≤ s := by positivity
  have hsK : s * (H * (1 + 3)) = K * σ' := by
    rw [hs, hK]
    push_cast
    field_simp
    ring
  have hs1 : s * (H * (1 + 3)) ≤ σ₀ / 2 := by
    rw [hsK]
    linarith
  have hs2 : s ≤ 1 := by nlinarith
  have hη1 : η ≤ 1 := by rw [hη]; linarith
  have hrel : ∀ q : ℝ², dist q c ≤ (1 - a) * H → LatRel (unitLattice (θ c) (o c)) (unitLattice (θ q) (o q)) c H s ∧
      LatRel (unitLattice (θ q) (o q)) (unitLattice (θ c) (o c)) c H s := by
    intro q hq
    set pt : ℕ → ℝ² := fun j => c + ((j : ℝ) / n) • (q - c) with hpt
    have hpt0 : pt 0 = c := by simp [hpt]
    have hptn : pt n = q := by simp [hpt, div_self hn0.ne']
    have hptd : ∀ j < n + 1, dist (pt j) c ≤ (1 - a) * H := by
      intro j hj
      have h1 : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 hj
      have h2 : (j : ℝ) / n ≤ 1 := (div_le_one hn0).2 h1
      have h3 : dist (pt j) c = (j : ℝ) / n * dist q c := by
        rw [dist_eq_norm, dist_eq_norm, hpt]
        simp only [add_sub_cancel_left]
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [h3]
      calc _ ≤ 1 * dist q c := by gcongr
        _ ≤ _ := by linarith
    have hstep : ∀ j : ℕ, dist (pt (j + 1)) (pt j) ≤ η * H / 2 := by
      intro j
      have h1 : pt (j + 1) - pt j = (1 / (n : ℝ)) • (q - c) := by
        rw [hpt]
        push_cast
        module
      rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, one_div, inv_mul_le_iff₀ hn0]
      have h2 : dist q c ≤ H := by nlinarith
      nlinarith
    have h1 := rel_chain (Y := Y) (θ := fun j => θ (pt j)) (o := fun j => o (pt j)) (c₀ := c) (ρ := η * H / 2) (σ := σ') (H := H) (D := 1) (N := n + 1)
      (by linarith) hσ'0.le (by linarith) (by nlinarith) zero_le_one hs2 (by
        intro j hj hj0
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        refine ⟨i, Nat.lt_succ_self i, pt (i + 1), ?_, ?_, ?_⟩
        · have := hptd (i + 1) hj
          nlinarith
        · refine (hfit (pt i) (hptd i (by omega))).mono (Metric.closedBall_subset_closedBall' ?_) le_rfl hm1
          have := hstep i
          linarith
        · exact (hfit (pt (i + 1)) (hptd (i + 1) hj)).mono (Metric.closedBall_subset_closedBall (by linarith)) le_rfl hm1)
      n (Nat.lt_succ_self n)
    simp only [hpt0, hptn] at h1
    exact h1
  -- glue
  have hPd : ∀ q ∈ P, dist (c + H • q) c ≤ (1 - a) * H := by
    intro q hq
    have h1 := hPs hq
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hH0.le]
    nlinarith
  have hgl := glue_fits (Y := Y) (sep_unitLattice (θ c) (o c)) P (fun q => c + H • q) (fun _ => η * H) (fun q => unitLattice (θ (c + H • q)) (o (c + H • q)))
    (c₀ := c) (H := H) (D := 1) (s := s) (σ := σ₀) (σ' := σ') (m := ε₁ * (a * H) ^ 2) hH1 hσ₀1 (by linarith) hs0 hs1
    (fun q _ => ⟨by linarith, by nlinarith⟩) (fun q hq => (hPd q hq).trans (by nlinarith))
    (fun q hq => hfit _ (hPd q hq)) (fun q hq => hrel _ (hPd q hq))
  have hcov : Metric.closedBall c ((1 - a) * H) ⊆ ⋃ q ∈ P, Metric.closedBall (c + H • q) (η * H) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have h1 : H⁻¹ • (x - c) ∈ Metric.closedBall (0 : ℝ²) (1 - a) := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hH0]
      linarith
    obtain ⟨q, hq, hd⟩ := Set.mem_iUnion₂.1 (hPc h1)
    refine Set.mem_iUnion₂.2 ⟨q, hq, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hd
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h2 : x - (c + H • q) = H • (H⁻¹ • (x - c) - q) := by
      rw [smul_sub, smul_inv_smul₀ hH0.ne']
      abel
    rw [h2, norm_smul, Real.norm_of_nonneg hH0.le]
    nlinarith
  have hrg := fits_ring (H := H) hY (sep_unitLattice (θ c) (o c)) (by nlinarith) (by nlinarith) hcov hgl
  refine ⟨θ c, o c, hrg.mono subset_rfl le_rfl ?_⟩
  have h1 : (P.card : ℝ) * ε₁ ≤ ε / 4 := hPε
  have h2 : (P.card : ℝ) * (ε₁ * (a * H) ^ 2) ≤ ε / 4 * H ^ 2 := by
    have h3 : (a * H) ^ 2 ≤ H ^ 2 := by
      have : a * H ≤ H := by nlinarith
      gcongr
    calc _ = (P.card : ℝ) * ε₁ * (a * H) ^ 2 := by ring
      _ ≤ ε / 4 * H ^ 2 := by gcongr
  have h4 : 64 * P.card * H ≤ ε * H * H := by gcongr
  have h5 : 32 * H ≤ ε * H * H := by gcongr
  have h6 : 4 * (H + (1 - a) * H) * (H - (1 - a) * H + 1) ≤ 8 * H * (a * H + 1) := by
    have h7 : H - (1 - a) * H + 1 = a * H + 1 := by ring
    rw [h7]
    have h8 : 4 * (H + (1 - a) * H) ≤ 8 * H := by nlinarith
    gcongr
  have h9 : a * (H * H) ≤ ε / 32 * (H * H) := by gcongr
  nlinarith

end

end E99Hoop.Lat
