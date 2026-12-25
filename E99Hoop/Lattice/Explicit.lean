module

public import E99Hoop.Lattice.Chain
public import E99Hoop.Lattice.Net

@[expose] public section

/-!
# One lattice on a clean disk: Theorem D2 with explicit dependence on `σ` and `ε` (Lean push HD2)

- `CoreD2Explicit`: on the disk of a tenth of the radius, `ϑ = c(σε)²` and `H₀ = C/(σε)` (proved in `Scales.lean`).
- `OneLatticeDiskExplicit`: on the whole disk, `ϑ = cσ²ε¹¹` and `H₀ = C/(σε⁶)`; `disk_explicit` proves it from the core with `disk_at`.
  The row `LDTWO:D2` has the better powers `cσ²ε³` and `C/(σε³)`: the gluing over about `ε⁻²` small disks costs the rest. No user needs a power.
- `exists_cover`: a net of the disk with at most `121/η²` points.
- `large_of_explicit`: `OneLatticeDiskLarge` from the explicit form.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Lat

noncomputable section

/-- **A net of the disk with a counted number of points.** -/
theorem exists_cover {η r : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ 1) : ∃ P : Finset ℝ², (P : Set ℝ²) ⊆ Metric.closedBall 0 r ∧
    Metric.closedBall (0 : ℝ²) r ⊆ ⋃ x ∈ P, Metric.ball x η ∧ (P.card : ℝ) ≤ 121 / η ^ 2 := by
  classical
  have hsep := sep_unitLattice 0 (0 : ℝ²)
  have hfin := hsep.finite_inter (U := Metric.closedBall (0 : ℝ²) (4 / η + 1)) Metric.isBounded_closedBall
  let f : ℝ² → ℝ² := fun p => if h : ∃ w ∈ Metric.closedBall (0 : ℝ²) r, dist w ((η / 4) • p) ≤ η / 4 then h.choose else 0
  have hf0 : ∀ p, f p ∈ Metric.closedBall (0 : ℝ²) r := by
    intro p
    by_cases h : ∃ w ∈ Metric.closedBall (0 : ℝ²) r, dist w ((η / 4) • p) ≤ η / 4
    · simp only [f, dif_pos h]
      exact h.choose_spec.1
    · simp only [f, dif_neg h]
      exact Metric.mem_closedBall_self hr
  have hf1 : ∀ p, (∃ w ∈ Metric.closedBall (0 : ℝ²) r, dist w ((η / 4) • p) ≤ η / 4) → dist (f p) ((η / 4) • p) ≤ η / 4 := by
    intro p h
    simp only [f, dif_pos h]
    exact h.choose_spec.2
  refine ⟨hfin.toFinset.image f, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact hf0 p
  · intro x hx
    obtain ⟨p, hp, hd⟩ := unitLattice_cover 0 (0 : ℝ²) ((4 / η) • x)
    have h1 : dist x ((η / 4) • p) ≤ η / 4 := by
      have e1 : x - (η / 4) • p = (η / 4) • ((4 / η) • x - p) := by
        rw [smul_sub, smul_smul, show η / 4 * (4 / η) = 1 by field_simp, one_smul]
      rw [dist_eq_norm, e1, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
      exact mul_le_of_le_one_right (by positivity) hd
    have h2 : p ∈ Metric.closedBall (0 : ℝ²) (4 / η + 1) := by
      rw [Metric.mem_closedBall]
      have h3 : dist ((4 / η) • x) 0 ≤ 4 / η := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        have : ‖x‖ ≤ 1 := by
          rw [Metric.mem_closedBall, dist_zero_right] at hx
          exact hx.trans hr1
        exact mul_le_of_le_one_right (by positivity) this
      have := dist_triangle_left p 0 ((4 / η) • x)
      linarith
    refine Set.mem_iUnion₂.2 ⟨f p, Finset.mem_image_of_mem f (hfin.mem_toFinset.2 ⟨hp, h2⟩), ?_⟩
    have h3 := hf1 p ⟨x, hx, h1⟩
    rw [Metric.mem_ball]
    linarith [dist_triangle_right x (f p) ((η / 4) • p)]
  · have h1 : (hfin.toFinset.card : ℝ) ≤ (2 * (4 / η + 1) + 1) ^ 2 :=
      card_le_of_sep (hsep.mono fun p hp => (hfin.mem_toFinset.1 (Finset.mem_coe.1 hp)).1) (z := 0) (by positivity)
        fun p hp => (hfin.mem_toFinset.1 hp).2
    have h2 : ((hfin.toFinset.image f).card : ℝ) ≤ hfin.toFinset.card := by exact_mod_cast Finset.card_image_le
    have h3 : 2 * (4 / η + 1) + 1 ≤ 11 / η := by
      have : 1 ≤ 1 / η := by rwa [le_div_iff₀ hη, one_mul]
      have e1 : 2 * (4 / η + 1) + 1 = 8 * (1 / η) + 3 := by ring
      have e2 : 11 / η = 11 * (1 / η) := by ring
      linarith
    calc _ ≤ (2 * (4 / η + 1) + 1) ^ 2 := h2.trans h1
      _ ≤ (11 / η) ^ 2 := by gcongr
      _ = 121 / η ^ 2 := by rw [div_pow]; norm_num

/-- D2 on a tenth of the disk, with the dependence on `σ` and `ε`: `ϑ = c(σε)²`, `H₀ = C/(σε)`. -/
def CoreD2Explicit : Prop := ∃ c > 0, ∃ C > 0, ∀ σ ε : ℝ, 0 < σ → σ ≤ 1 → 0 < ε → ε ≤ 1 → ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (p : ℝ²) (H : ℝ),
  C / (σ * ε) ≤ H → Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 → CleanOn 𝒯 (Metric.closedBall p H) → exMeet 𝒯 (Metric.closedBall p H) ≤ c * (σ * ε) ^ 2 * H →
  ∃ (θ : ℝ) (o : ℝ²), Fits (unitLattice θ o) Y (Metric.closedBall p (H / 10)) σ (ε * H ^ 2)

/-- **Theorem D2 with explicit dependence:** `ϑ = cσ²ε¹¹`, `H₀ = C/(σε⁶)`, with absolute constants `c`, `C`. -/
def OneLatticeDiskExplicit : Prop := ∃ c > 0, ∃ C > 0, ∀ σ ε : ℝ, 0 < σ → σ ≤ 1 → 0 < ε → ε ≤ 1 →
  ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (p : ℝ²) (H : ℝ), C / (σ * ε ^ 6) ≤ H → Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 → CleanOn 𝒯 (Metric.closedBall p H) →
  exMeet 𝒯 (Metric.closedBall p H) ≤ c * (σ ^ 2 * ε ^ 11) * H → ∃ (θ : ℝ) (o : ℝ²), Fits (unitLattice θ o) Y (Metric.closedBall p H) σ (ε * H ^ 2)

/-- **Theorem D2 from its core**, both with explicit dependence. -/
theorem disk_explicit (h : CoreD2Explicit) : OneLatticeDiskExplicit := by
  obtain ⟨c, hc, C, hC, h⟩ := h
  obtain ⟨k, hk, hkd⟩ : ∃ k > (0 : ℝ), k = 1 / (24000000 * 320 ^ 4) := ⟨_, by positivity, rfl⟩
  refine ⟨c * k ^ 2 / 32, by positivity, 32 * C / k + 100000000000, by positivity, ?_⟩
  intro σ ε hσ hσ1 hε hε1 Y 𝒯 p H hH hY hD hcl hex
  obtain ⟨η, hη⟩ : ∃ η, η = ε / 320 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 / 320 := by rw [hη]; linarith
  have hη2 : η ^ 2 ≤ 1 / 102400 := by
    calc η ^ 2 ≤ (1 / 320) ^ 2 := by gcongr
      _ = _ := by norm_num
  obtain ⟨P, hPs, hPc, hPn⟩ := exists_cover (r := 1 - ε / 32) hη0 (by linarith) (by linarith) (by linarith)
  obtain ⟨n, hn1, hn3⟩ : ∃ n : ℕ, 2 / η ≤ (n : ℝ) ∧ (n : ℝ) < 2 / η + 1 := ⟨⌈2 / η⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have hσε : 0 < σ * ε ^ 6 := by positivity
  have he5 : σ * η ^ 2 / 40000 * (ε * η ^ 2 / 600) = k * (σ * ε ^ 5) := by rw [hη, hkd]; ring
  have g1 : σ * η ^ 2 / 40000 * (2 * (1152 * ((n : ℝ) + 1) / η) + 25) ≤ σ / 4 := by
    have h0 : 320 ≤ 1 / η := by
      rw [le_div_iff₀ hη0]
      linarith
    have h1 : (n : ℝ) + 1 ≤ 4 / η := by
      have e1 : 4 / η = 2 / η + 2 * (1 / η) := by ring
      linarith
    have h2 : 2 * (1152 * ((n : ℝ) + 1) / η) + 25 ≤ 9241 / η ^ 2 := by
      have h3 : 1152 * ((n : ℝ) + 1) / η ≤ 1152 * (4 / η) / η := by gcongr
      have h4 : 1 ≤ 1 / η ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have e1 : 1152 * (4 / η) / η = 4608 * (1 / η ^ 2) := by
        field_simp
        norm_num
      have e2 : 9241 / η ^ 2 = 9241 * (1 / η ^ 2) := by ring
      linarith
    calc _ ≤ σ * η ^ 2 / 40000 * (9241 / η ^ 2) := by gcongr
      _ = σ * (9241 / 40000) := by field_simp
      _ ≤ σ / 4 := by linarith
  have g2 : ε * η ^ 2 / 600 ≤ 1 / 40000 := by
    have h1 : ε * η ^ 2 ≤ 1 * (1 / 102400) := by gcongr
    linarith
  have g3 : (P.card : ℝ) * (ε * η ^ 2 / 600) ≤ ε / 4 := by
    calc (P.card : ℝ) * (ε * η ^ 2 / 600) ≤ 121 / η ^ 2 * (ε * η ^ 2 / 600) := by gcongr
      _ = ε * (121 / 600) := by field_simp
      _ ≤ ε / 4 := by linarith
  have s1 : σ * η ^ 2 / 40000 ≤ 1 := by
    have h1 : σ * η ^ 2 ≤ 1 * (1 / 102400) := by gcongr
    linarith
  have g4 : 1 + |C / (k * (σ * ε ^ 5))| / (ε / 32) + 200 / η + 64 * P.card / ε + 32 / ε ≤ H := by
    refine le_trans ?_ hH
    have pw : ∀ m : ℕ, m ≤ 6 → 1 / ε ^ m ≤ 1 / (σ * ε ^ 6) := by
      intro m hm
      refine one_div_le_one_div_of_le hσε ?_
      calc σ * ε ^ 6 ≤ 1 * ε ^ 6 := by gcongr
        _ = ε ^ 6 := one_mul _
        _ ≤ ε ^ m := pow_le_pow_of_le_one hε.le hε1 hm
    have t1 : |C / (k * (σ * ε ^ 5))| / (ε / 32) = 32 * C / k * (1 / (σ * ε ^ 6)) := by
      rw [abs_of_pos (by positivity)]
      field_simp
    have t2 : 200 / η = 64000 * (1 / ε ^ 1) := by
      rw [hη]
      field_simp
      norm_num
    have t3 : 64 * (P.card : ℝ) / ε ≤ 792985600 * (1 / ε ^ 3) := by
      calc 64 * (P.card : ℝ) / ε ≤ 64 * (121 / η ^ 2) / ε := by gcongr
        _ = _ := by
          rw [hη]
          field_simp
          norm_num
    have t4 : 32 / ε = 32 * (1 / ε ^ 1) := by
      rw [pow_one]
      ring
    have e1 : (32 * C / k + 100000000000) / (σ * ε ^ 6) = 32 * C / k * (1 / (σ * ε ^ 6)) + 100000000000 * (1 / (σ * ε ^ 6)) := by ring
    rw [t1, t2, t4, e1]
    have p0 := pw 0 (by norm_num)
    rw [pow_zero, div_one] at p0
    have p1 := pw 1 (by norm_num)
    have p3 := pw 3 (by norm_num)
    linarith
  have h' : ∀ (Y : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)) (q : ℝ²) (H : ℝ), C / (k * (σ * ε ^ 5)) ≤ H → Sep (Y : Set ℝ²) → IsDelaunay Y 𝒯 →
      CleanOn 𝒯 (Metric.closedBall q H) → exMeet 𝒯 (Metric.closedBall q H) ≤ c * (k * (σ * ε ^ 5)) ^ 2 * H →
      ∃ (θ : ℝ) (o : ℝ²), Fits (unitLattice θ o) Y (Metric.closedBall q (H / 10)) (σ * η ^ 2 / 40000) (ε * η ^ 2 / 600 * H ^ 2) := by
    intro Y 𝒯 q H h1 h2 h3 h4 h5
    exact h _ _ (by positivity) s1 (by positivity) (g2.trans (by norm_num)) Y 𝒯 q H (by rwa [he5]) h2 h3 h4 (by rwa [he5])
  obtain ⟨θ, o, hf⟩ := disk_at (a := ε / 32) (by linarith) hε (by positivity) (by linarith) le_rfl (by rw [hη]; ring) (by rwa [div_le_iff₀ hη0] at hn1)
    hPs hPc (by positivity) g1 (by positivity) g2 g3 h' Y 𝒯 p H g4 hY hD hcl (hex.trans (le_of_eq (by ring)))
  exact ⟨θ, o, hf.mono subset_rfl (by linarith) le_rfl⟩

/-- `OneLatticeDiskLarge` is the explicit form with the dependence forgotten. -/
theorem large_of_explicit (h : OneLatticeDiskExplicit) : OneLatticeDiskLarge := by
  obtain ⟨c, hc, C, hC, h⟩ := h
  intro σ hσ ε hε
  refine ⟨c * ((min σ 1) ^ 2 * (min ε 1) ^ 11), by positivity, C / (min σ 1 * (min ε 1) ^ 6), fun Y 𝒯 p H hH hY hD hcl hex => ?_⟩
  obtain ⟨θ, o, hf⟩ := h (min σ 1) (min ε 1) (by positivity) (min_le_right _ _) (by positivity) (min_le_right _ _) Y 𝒯 p H hH hY hD hcl hex
  exact ⟨θ, o, hf.mono subset_rfl (min_le_left _ _) (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg H))⟩

end

end E99Hoop.Lat
