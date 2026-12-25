module

public import E99Hoop.Corner.Statements

@[expose] public section

/-!
# E99Hoop, Proposition 1.31: the limit of a sequence of layers (Lean push HCORNER, piece LIMIT)

`arcLimit : ArcLimit`. The numbers `M k`, `m k` take finitely many values, so they are constant along a subsequence; along a free ultrafilter on it all angles and
the thicknesses `H k` converge pointwise. A continuous function that is everywhere near one of finitely many Lipschitz functions is almost Lipschitz (`osc`), so
the limit is Lipschitz and the convergence is uniform (`unif`). Away from the ends of the limit arcs a late connecting strip crosses exactly the long strips whose limit arc
contains its angle (`arc_iff`).
-/

open Filter Topology
open scoped Classical

namespace E99Hoop.Corner

namespace Limit

noncomputable section

/- ### Sums of cosines -/

/-- The sum of the cosines `cos (θ - α j)`, `j ∈ C`. -/
def wave {M : ℕ} (C : Finset (Fin M)) (α : Fin M → ℝ) (θ : ℝ) : ℝ := ∑ j ∈ C, Real.cos (θ - α j)

theorem cos_lip (u v : ℝ) : |Real.cos u - Real.cos v| ≤ |u - v| := by
  have := Real.lipschitzWith_cos.dist_le_mul u v
  simpa [Real.dist_eq] using this

theorem card_le {M : ℕ} (C : Finset (Fin M)) : (C.card : ℝ) ≤ M := by
  exact_mod_cast (by simpa using Finset.card_le_univ C : C.card ≤ M)

theorem wave_lip {M : ℕ} (C : Finset (Fin M)) (α : Fin M → ℝ) (x y : ℝ) : |wave C α x - wave C α y| ≤ M * |x - y| := by
  unfold wave
  rw [← Finset.sum_sub_distrib]
  calc |∑ j ∈ C, (Real.cos (x - α j) - Real.cos (y - α j))| ≤ ∑ j ∈ C, |Real.cos (x - α j) - Real.cos (y - α j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ C, |x - y| := Finset.sum_le_sum fun j _ => by
        have := cos_lip (x - α j) (y - α j)
        rwa [sub_sub_sub_cancel_right] at this
    _ = C.card * |x - y| := by simp
    _ ≤ M * |x - y| := mul_le_mul_of_nonneg_right (card_le C) (abs_nonneg _)

theorem wave_abs {M : ℕ} (C : Finset (Fin M)) (α : Fin M → ℝ) (x : ℝ) : |wave C α x| ≤ M := by
  unfold wave
  calc |∑ j ∈ C, Real.cos (x - α j)| ≤ ∑ j ∈ C, |Real.cos (x - α j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ C, (1 : ℝ) := Finset.sum_le_sum fun j _ => Real.abs_cos_le_one _
    _ = C.card := by simp
    _ ≤ M := card_le C

theorem wave_cont {M : ℕ} (C : Finset (Fin M)) (α : Fin M → ℝ) : Continuous (wave C α) := by
  unfold wave
  fun_prop

theorem wave_per {M : ℕ} (C : Finset (Fin M)) (α : Fin M → ℝ) (x : ℝ) (k : ℤ) : wave C α (x + k * (2 * Real.pi)) = wave C α x := by
  unfold wave
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show x + k * (2 * Real.pi) - α j = (x - α j) + k * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]

/- ### The oscillation lemma -/

/-- A continuous function that is at every place within `d` of one of finitely many non-increasing functions rises by at most `2 d` for each of them. -/
theorem osc {ι : Type*} (g : ℝ → ℝ) (hg : Continuous g) (F : ι → ℝ → ℝ) (hF : ∀ c, Continuous (F c)) (hanti : ∀ c, Antitone (F c)) (d : ℝ) (n : ℕ) :
    ∀ I : Finset ι, I.card = n → ∀ x y, x ≤ y → (∀ s ∈ Set.Icc x y, ∃ c ∈ I, |g s - F c s| ≤ d) → g y ≤ g x + 2 * n * d := by
  induction n with
  | zero =>
    intro I hI x y hxy h
    obtain ⟨c, hc, -⟩ := h x ⟨le_rfl, hxy⟩
    rw [Finset.card_eq_zero.mp hI] at hc
    simp at hc
  | succ n ih =>
    intro I hI x y hxy h
    obtain ⟨c, hc, hcx⟩ := h x ⟨le_rfl, hxy⟩
    have hd : 0 ≤ d := (abs_nonneg _).trans hcx
    have hT : IsCompact (Set.Icc x y ∩ {s | |g s - F c s| ≤ d}) :=
      isCompact_Icc.inter_right (isClosed_le ((hg.sub (hF c)).abs) continuous_const)
    obtain ⟨s, ⟨hsI, hsd⟩, hmax⟩ := hT.exists_isGreatest ⟨x, ⟨le_rfl, hxy⟩, hcx⟩
    have h1 : g s ≤ g x + 2 * d := by
      have h2 := hanti c hsI.1
      have h3 := abs_le.mp hcx
      have h4 := abs_le.mp (show |g s - F c s| ≤ d from hsd)
      linarith [h3.1, h4.2]
    have h5 : g y ≤ g s + 2 * n * d := by
      rcases eq_or_lt_of_le hsI.2 with he | hlt
      · rw [he]
        have : 0 ≤ 2 * (n : ℝ) * d := by positivity
        linarith
      · have hev : ∀ᶠ t in 𝓝[>] s, g y ≤ g t + 2 * n * d := by
          filter_upwards [Ioc_mem_nhdsGT hlt] with t ht
          refine ih (I.erase c) (by rw [Finset.card_erase_of_mem hc, hI]; rfl) t y ht.2 fun r hr => ?_
          have hrI : r ∈ Set.Icc x y := ⟨hsI.1.trans (ht.1.le.trans hr.1), hr.2⟩
          obtain ⟨c', hc', hr'⟩ := h r hrI
          refine ⟨c', Finset.mem_erase.mpr ⟨?_, hc'⟩, hr'⟩
          rintro rfl
          have := hmax ⟨hrI, hr'⟩
          linarith [ht.1, hr.1]
        have ht : Tendsto (fun t => g t + 2 * n * d) (𝓝[>] s) (𝓝 (g s + 2 * n * d)) :=
          ((hg.tendsto s).mono_left nhdsWithin_le_nhds).add_const _
        exact ge_of_tendsto ht hev
    push_cast
    linarith

/- ### One set -/

section One

variable {H : ℝ → ℝ} {φ : ℕ → ℝ} {K M : ℕ} {m : ℤ} {C : ℕ → Finset (Fin M)} {α a b : Fin M → ℝ} {ε : ℝ}

theorem eps_nonneg (h : ArcData H φ K M m C α a b ε) : 0 ≤ ε := by
  obtain ⟨i, -, k, h1, -⟩ := h.near 0
  exact (abs_nonneg _).trans h1

theorem near_wave (h : ArcData H φ K M m C α a b ε) (θ : ℝ) :
    ∃ i, (C i).Nonempty ∧ (∃ k : ℤ, |θ + k * (2 * Real.pi) - φ i| ≤ ε) ∧ |H θ - wave (C i) α θ| ≤ (M + 1) * ε := by
  obtain ⟨i, hi, k, h1, h2⟩ := h.near θ
  refine ⟨i, hi, ⟨k, h1⟩, ?_⟩
  have h3 : H (φ i) = wave (C i) α (φ i) := h.eq i hi
  have h4 := wave_lip (C i) α (θ + k * (2 * Real.pi)) (φ i)
  rw [wave_per] at h4
  have h5 : (M : ℝ) * |θ + k * (2 * Real.pi) - φ i| ≤ M * ε := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
  rw [h3] at h2
  rw [abs_le] at h2 h4 ⊢
  constructor <;> linarith [h2.1, h2.2, h4.1, h4.2]

theorem H_abs (h : ArcData H φ K M m C α a b ε) (θ : ℝ) : |H θ| ≤ M + (M + 1) * ε := by
  obtain ⟨i, -, -, h1⟩ := near_wave h θ
  have h2 := wave_abs (C i) α θ
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem H_osc_le (h : ArcData H φ K M m C α a b ε) {x y : ℝ} (hxy : x ≤ y) : |H x - H y| ≤ M * (y - x) + 2 * 2 ^ M * ((M + 1) * ε) := by
  have hcard : (Finset.univ : Finset (Finset (Fin M))).card = 2 ^ M := by simp
  have key : ∀ (C : Finset (Fin M)) (s t : ℝ), s ≤ t → |wave C α s - wave C α t| ≤ M * (t - s) := fun C s t hst => by
    have := wave_lip C α s t
    rwa [abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst)] at this
  have h1 := osc (fun s => H s - M * s) (h.cont.sub (continuous_const.mul continuous_id)) (fun (C : Finset (Fin M)) s => wave C α s - M * s)
    (fun C => (wave_cont C α).sub (continuous_const.mul continuous_id))
    (fun C s t hst => by
      have := abs_le.mp (key C s t hst)
      show wave C α t - M * t ≤ wave C α s - M * s
      linarith [this.1]) ((M + 1) * ε) (2 ^ M) Finset.univ hcard x y hxy
    (fun s _ => by
      obtain ⟨i, -, -, hi⟩ := near_wave h s
      refine ⟨C i, Finset.mem_univ _, ?_⟩
      show |(H s - M * s) - (wave (C i) α s - M * s)| ≤ _
      rwa [sub_sub_sub_cancel_right])
  have h2 := osc (fun s => -H s - M * s) (h.cont.neg.sub (continuous_const.mul continuous_id)) (fun (C : Finset (Fin M)) s => -wave C α s - M * s)
    (fun C => (wave_cont C α).neg.sub (continuous_const.mul continuous_id))
    (fun C s t hst => by
      have := abs_le.mp (key C s t hst)
      show -wave C α t - M * t ≤ -wave C α s - M * s
      linarith [this.2]) ((M + 1) * ε) (2 ^ M) Finset.univ hcard x y hxy
    (fun s _ => by
      obtain ⟨i, -, -, hi⟩ := near_wave h s
      refine ⟨C i, Finset.mem_univ _, ?_⟩
      show |(-H s - M * s) - (-wave (C i) α s - M * s)| ≤ _
      rw [sub_sub_sub_cancel_right, ← neg_sub', abs_neg]
      exact hi)
  push_cast at h1 h2
  rw [abs_le]
  constructor <;> linarith

theorem H_osc (h : ArcData H φ K M m C α a b ε) (x y : ℝ) : |H x - H y| ≤ M * |x - y| + 2 * 2 ^ M * ((M + 1) * ε) := by
  rcases le_total x y with hxy | hxy
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact H_osc_le h hxy
  · rw [abs_sub_comm (H x), abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact H_osc_le h hxy

/-- Away from the ends of the limit arcs a connecting strip near the angle `ψ` crosses exactly the long strips whose limit arc contains `ψ`. -/
theorem arc_iff (h : ArcData H φ K M m C α a b ε) {a' b' : Fin M → ℝ} {η : ℝ} (hη : 0 < η) (hε : ε ≤ η / 4) (ha : ∀ j, |a j - a' j| ≤ η / 4)
    (hb : ∀ j, |b j - b' j| ≤ η / 4) {ψ : ℝ} {i : ℕ} (hi : (C i).Nonempty) {s : ℤ} (hs : |ψ + s * (2 * Real.pi) - φ i| ≤ η / 4)
    (ha' : ∀ j, ∀ t : ℤ, η ≤ |ψ + t * (2 * Real.pi) - a' j|) (hb' : ∀ j, ∀ t : ℤ, η ≤ |ψ + t * (2 * Real.pi) - b' j|) (j : Fin M) :
    j ∈ C i ↔ ∃ t : ℤ, a' j ≤ ψ + t * (2 * Real.pi) ∧ ψ + t * (2 * Real.pi) ≤ b' j := by
  have h1 := abs_le.mp (ha j)
  have h2 := abs_le.mp (hb j)
  have h3 := abs_le.mp hs
  constructor
  · intro hj
    obtain ⟨t, h4, h5⟩ := h.mem_arc i j hj
    have h6 := ha' j (s + t)
    have h7 := hb' j (s + t)
    refine ⟨s + t, ?_, ?_⟩
    · push_cast at h6 ⊢
      rcases le_abs.mp h6 with h8 | h8 <;> linarith [h1.1, h1.2, h3.1, h3.2]
    · push_cast at h7 ⊢
      rcases le_abs.mp h7 with h8 | h8 <;> linarith [h2.1, h2.2, h3.1, h3.2]
  · rintro ⟨t, h4, h5⟩
    have h6 := ha' j t
    have h7 := hb' j t
    refine h.arc_mem i hi j (t - s) ?_ ?_
    · push_cast
      rcases le_abs.mp h6 with h8 | h8 <;> linarith [h1.1, h1.2, h3.1, h3.2]
    · push_cast
      rcases le_abs.mp h7 with h8 | h8 <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-- The numbers of strips may be renamed. -/
theorem recast (h : ArcData H φ K M m C α a b ε) {M₀ : ℕ} {m₀ : ℤ} (hM : M = M₀) (hm : m = m₀) :
    ∃ (C' : ℕ → Finset (Fin M₀)) (α' a' b' : Fin M₀ → ℝ), ArcData H φ K M₀ m₀ C' α' a' b' ε ∧ ∀ i, (C' i).card = (C i).card := by
  subst hM
  subst hm
  exact ⟨C, α, a, b, h, fun _ => rfl⟩

end One

/- ### The ends of the arcs -/

/-- The places `c + 2πt`. -/
def prog (c : ℝ) : Set ℝ := {z | ∃ t : ℤ, z = c + t * (2 * Real.pi)}

theorem prog_closed (c : ℝ) : IsClosed (prog c) := by
  have h : prog c = (fun z : ℝ => (z - c) / (2 * Real.pi)) ⁻¹' Set.range ((↑) : ℤ → ℝ) := by
    ext z
    simp only [prog, Set.mem_ofPred_eq,Set.mem_preimage, Set.mem_range]
    refine exists_congr fun t => ?_
    rw [eq_div_iff Real.two_pi_pos.ne']
    constructor <;> intro h <;> linarith
  rw [h]
  exact Int.isClosedEmbedding_coe_real.isClosed_range.preimage (by fun_prop)

theorem prog_finite (c : ℝ) : (prog c ∩ Set.Icc 0 (2 * Real.pi)).Finite := by
  refine ((Set.finite_Icc ⌊-c / (2 * Real.pi)⌋ ⌈(2 * Real.pi - c) / (2 * Real.pi)⌉).image (fun t : ℤ => c + t * (2 * Real.pi))).subset ?_
  rintro z ⟨⟨t, rfl⟩, h0, h1⟩
  refine ⟨t, ⟨?_, ?_⟩, rfl⟩
  · have h2 : -c / (2 * Real.pi) ≤ t := by
      rw [div_le_iff₀ Real.two_pi_pos]
      linarith
    exact_mod_cast (Int.floor_le _).trans h2
  · have h2 : (t : ℝ) ≤ (2 * Real.pi - c) / (2 * Real.pi) := by
      rw [le_div_iff₀ Real.two_pi_pos]
      linarith
    exact_mod_cast h2.trans (Int.le_ceil _)

theorem prog_per (c θ : ℝ) (t : ℤ) : θ ∈ prog c ↔ θ + t * (2 * Real.pi) ∈ prog c := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s + t, by push_cast; ring⟩
  · rintro ⟨s, hs⟩
    exact ⟨s - t, by push_cast; linarith⟩

/-- All ends of the arcs `[a j, b j]`, mod `2π`. -/
def ends {M : ℕ} (a b : Fin M → ℝ) : Set ℝ := ⋃ j, (prog (a j) ∪ prog (b j))

theorem ends_closed {M : ℕ} (a b : Fin M → ℝ) : IsClosed (ends a b) :=
  isClosed_iUnion_of_finite fun j => (prog_closed (a j)).union (prog_closed (b j))

theorem ends_finite {M : ℕ} (a b : Fin M → ℝ) : (ends a b ∩ Set.Icc 0 (2 * Real.pi)).Finite := by
  unfold ends
  rw [Set.iUnion_inter]
  refine Set.finite_iUnion fun j => ?_
  rw [Set.union_inter_distrib_right]
  exact (prog_finite _).union (prog_finite _)

theorem ends_per {M : ℕ} (a b : Fin M → ℝ) (θ : ℝ) (t : ℤ) : θ ∈ ends a b ↔ θ + t * (2 * Real.pi) ∈ ends a b := by
  simp only [ends, Set.mem_iUnion, Set.mem_union]
  exact exists_congr fun j => or_congr (prog_per _ _ t) (prog_per _ _ t)

theorem mem_ends_left {M : ℕ} (a b : Fin M → ℝ) (j : Fin M) (t : ℤ) : a j + t * (2 * Real.pi) ∈ ends a b :=
  Set.mem_iUnion.mpr ⟨j, Or.inl ⟨t, rfl⟩⟩

theorem mem_ends_right {M : ℕ} (a b : Fin M → ℝ) (j : Fin M) (t : ℤ) : b j + t * (2 * Real.pi) ∈ ends a b :=
  Set.mem_iUnion.mpr ⟨j, Or.inr ⟨t, rfl⟩⟩

theorem far_left {M : ℕ} {a b : Fin M → ℝ} {ψ η : ℝ} (h : ∀ z ∈ ends a b, η ≤ |ψ - z|) (j : Fin M) (t : ℤ) : η ≤ |ψ + t * (2 * Real.pi) - a j| := by
  have := h _ (mem_ends_left a b j (-t))
  rwa [show ψ - (a j + ((-t : ℤ) : ℝ) * (2 * Real.pi)) = ψ + t * (2 * Real.pi) - a j by push_cast; ring] at this

theorem far_right {M : ℕ} {a b : Fin M → ℝ} {ψ η : ℝ} (h : ∀ z ∈ ends a b, η ≤ |ψ - z|) (j : Fin M) (t : ℤ) : η ≤ |ψ + t * (2 * Real.pi) - b j| := by
  have := h _ (mem_ends_right a b j (-t))
  rwa [show ψ - (b j + ((-t : ℤ) : ℝ) * (2 * Real.pi)) = ψ + t * (2 * Real.pi) - b j by push_cast; ring] at this

theorem exists_far {Z : Set ℝ} (hZ : IsClosed Z) {θ : ℝ} (h : θ ∉ Z) : ∃ η > (0 : ℝ), ∀ z ∈ Z, η ≤ |θ - z| := by
  obtain ⟨η, hη, hb⟩ := Metric.isOpen_iff.mp hZ.isOpen_compl θ h
  refine ⟨η, hη, fun z hz => ?_⟩
  by_contra hlt
  exact hb (show z ∈ Metric.ball θ η by rw [Metric.mem_ball, dist_comm, Real.dist_eq]; exact not_le.mp hlt) hz

/- ### Limits -/

theorem exists_lim (U : Ultrafilter ℕ) (x : ℕ → ℝ) (B : ℝ) (h : ∀ᶠ k in (U : Filter ℕ), |x k| ≤ B) : ∃ L, Tendsto x U (𝓝 L) := by
  have h1 : ((U.map x : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Set.Icc (-B) B) := by
    rw [le_principal_iff]
    exact h.mono fun k hk => abs_le.mp hk
  obtain ⟨L, -, hL⟩ := isCompact_Icc.ultrafilter_le_nhds _ h1
  exact ⟨L, hL⟩

/-- Pointwise convergence of uniformly almost Lipschitz periodic functions is uniform. -/
theorem unif {U : Filter ℕ} (G : ℕ → ℝ → ℝ) (G' : ℝ → ℝ) (c : ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hG : ∀ k x y, |G k x - G k y| ≤ L * |x - y| + c k)
    (hc : Tendsto c U (𝓝 0)) (hlim : ∀ x, Tendsto (fun k => G k x) U (𝓝 (G' x))) (per : ∀ k, Function.Periodic (G k) (2 * Real.pi))
    (per' : Function.Periodic G' (2 * Real.pi)) (hG' : ∀ x y, |G' x - G' y| ≤ L * |x - y|) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in U, ∀ θ, |G k θ - G' θ| ≤ η := by
  have hδ : 0 < η / (4 * (L + 1)) := by positivity
  have hLδ : L * (η / (4 * (L + 1))) ≤ η / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨T, -, hT, hcov⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi))).finite_cover_balls hδ
  have h1 : ∀ᶠ k in U, ∀ t ∈ T, |G k t - G' t| < η / 4 := by
    rw [eventually_all_finite hT]
    intro t _
    have := (tendsto_iff_dist_tendsto_zero.mp (hlim t)).eventually (gt_mem_nhds (show (0 : ℝ) < η / 4 by positivity))
    simpa [Real.dist_eq] using this
  have h2 : ∀ᶠ k in U, c k < η / 4 := hc.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h1, h2] with k h1 h2 θ
  have hper : Function.Periodic (fun θ => G k θ - G' θ) (2 * Real.pi) := fun x => by
    show G k (x + 2 * Real.pi) - G' (x + 2 * Real.pi) = _
    rw [per k x, per' x]
  obtain ⟨s, hs, hse⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
  have hse' : G k θ - G' θ = G k s - G' s := hse
  rw [hse']
  obtain ⟨t, ht, hst⟩ := Set.mem_iUnion₂.mp (hcov ⟨hs.1, hs.2.le⟩)
  rw [Metric.mem_ball, Real.dist_eq] at hst
  have h3 : L * |s - t| ≤ η / 4 := (mul_le_mul_of_nonneg_left hst.le hL).trans hLδ
  have h4 := abs_le.mp (hG k s t)
  have h5 := abs_le.mp (hG' s t)
  have h6 := abs_lt.mp (h1 t ht)
  rw [abs_le]
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]

theorem pi_le : Real.pi / 6 ≤ 1 := by linarith [Real.pi_le_four]

/- ### The limit for a constant number of strips -/

/-- The arcs over `θ`. -/
def arcsAt{M : ℕ} (a b : Fin M → ℝ) (θ : ℝ) : Finset (Fin M) :=
  Finset.univ.filter fun j => ∃ t : ℤ, a j ≤ θ + t * (2 * Real.pi) ∧ θ + t * (2 * Real.pi) ≤ b j

theorem core (K M : ℕ) (m : ℤ) (H : ℕ → ℝ → ℝ) (φ : ℕ → ℕ → ℝ) (C : ℕ → ℕ → Finset (Fin M)) (α a b : ℕ → Fin M → ℝ) (ε : ℕ → ℝ)
    (h : ∀ k, ArcData (H k) (φ k) K M m (C k) (α k) (a k) (b k) (ε k)) (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ (N : ℕ) (α' a' b' : Fin N → ℝ) (H' : ℝ → ℝ) (Z : Set ℝ) (S : ℝ → Finset (Fin N)), LimitData N m α' a' b' H' Z S ∧
      ∀ η > (0 : ℝ), ∀ k₀ : ℕ, ∃ k ≥ k₀, (∀ θ, |H k θ - H' θ| ≤ η) ∧
        ∀ i, (C k i).Nonempty → (∀ z ∈ Z, η ≤ |φ k i - z|) → (C k i).card = (S (φ k i)).card := by
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop := ⟨hyperfilter ℕ, Nat.hyperfilter_le_atTop⟩
  have hεU : Tendsto ε U (𝓝 0) := hε.mono_left hU
  have hε1 : ∀ᶠ k in (U : Filter ℕ), ε k < 1 := hεU.eventually (gt_mem_nhds one_pos)
  have hαb : ∀ k j, |α k j| ≤ 20 := fun k j => (h k).α_abs j
  have hab : ∀ k j, |a k j| ≤ 21 ∧ |b k j| ≤ 21 := fun k j => by
    have h1 := abs_le.mp (hαb k j)
    have h2 := (h k).lo j
    have h3 := (h k).hi j
    have h4 := (h k).a_le_b j
    have h5 := pi_le
    rw [abs_le, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2]
  choose α' hα' using fun j => exists_lim U (fun k => α k j) 20 (Eventually.of_forall fun k => hαb k j)
  choose a' ha' using fun j => exists_lim U (fun k => a k j) 21 (Eventually.of_forall fun k => (hab k j).1)
  choose b' hb' using fun j => exists_lim U (fun k => b k j) 21 (Eventually.of_forall fun k => (hab k j).2)
  choose H' hH' using fun θ => exists_lim U (fun k => H k θ) (M + (M + 1) * 1) (hε1.mono fun k hk =>
    (H_abs (h k) θ).trans (by
      have : ((M : ℝ) + 1) * ε k ≤ (M + 1) * 1 := mul_le_mul_of_nonneg_left hk.le (by positivity)
      linarith))
  -- errors
  have hc0 : Tendsto (fun k => ((M : ℝ) + 1) * ε k) U (𝓝 0) := by simpa using hεU.const_mul ((M : ℝ) + 1)
  have hc : Tendsto (fun k => 2 * 2 ^ M * (((M : ℝ) + 1) * ε k)) U (𝓝 0) := by simpa using hc0.const_mul (2 * 2 ^ M : ℝ)
  have hlip : ∀ x y, |H' x - H' y| ≤ M * |x - y| := fun x y => by
    have h1 : Tendsto (fun k => |H k x - H k y|) U (𝓝 |H' x - H' y|) := ((hH' x).sub (hH' y)).abs
    have h2 : Tendsto (fun k => (M : ℝ) * |x - y| + 2 * 2 ^ M * (((M : ℝ) + 1) * ε k)) U (𝓝 (M * |x - y| + 0)) := hc.const_add _
    rw [add_zero] at h2
    exact le_of_tendsto_of_tendsto' h1 h2 fun k => H_osc (h k) x y
  have hcont : Continuous H' := by
    refine (LipschitzWith.of_dist_le_mul (K := (M : NNReal)) fun x y => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq]
    simpa using hlip x y
  have hper : Function.Periodic H' (2 * Real.pi) := fun x => by
    refine tendsto_nhds_unique (hH' (x + 2 * Real.pi)) ?_
    simpa only [(h _).per x] using hH' x
  have hunif : ∀ η > (0 : ℝ), ∀ᶠ k in (U : Filter ℕ), ∀ θ, |H k θ - H' θ| ≤ η := fun η hη =>
    unif H H' _ M (Nat.cast_nonneg M) (fun k x y => H_osc (h k) x y) hc hH' (fun k => (h k).per) hper hlip hη
  have hclose : ∀ η > (0 : ℝ), ∀ᶠ k in (U : Filter ℕ), ε k ≤ η / 4 ∧ (∀ j, |a k j - a' j| ≤ η / 4) ∧ ∀ j, |b k j - b' j| ≤ η / 4 := fun η hη => by
    have h4 : (0 : ℝ) < η / 4 := by positivity
    have aux : ∀ (x : ℕ → Fin M → ℝ) (x' : Fin M → ℝ), (∀ j, Tendsto (fun k => x k j) U (𝓝 (x' j))) →
        ∀ᶠ k in (U : Filter ℕ), ∀ j, |x k j - x' j| ≤ η / 4 := fun x x' hx => by
      rw [eventually_all]
      intro j
      have := (tendsto_iff_dist_tendsto_zero.mp (hx j)).eventually (gt_mem_nhds h4)
      exact this.mono fun k hk => by rw [← Real.dist_eq]; exact hk.le
    exact (hεU.eventually (gt_mem_nhds h4)).mono (fun k hk => hk.le) |>.and ((aux a a' ha').and (aux b b' hb'))
  -- the value of the limit off the ends
  have hval : ∀ θ ∉ ends a' b', (arcsAt a' b' θ).Nonempty ∧ H' θ = wave (arcsAt a' b' θ) α' θ := fun θ hθ => by
    obtain ⟨η, hη, hfar⟩ := exists_far (ends_closed a' b') hθ
    have hev : ∀ᶠ k in (U : Filter ℕ), (arcsAt a' b' θ).Nonempty ∧ |H k θ - wave (arcsAt a' b' θ) (α k) θ| ≤ (M + 1) * ε k := by
      filter_upwards [hclose η hη] with k hk
      obtain ⟨i, hi, ⟨s, hs⟩, hw⟩ := near_wave (h k) θ
      have hC : C k i = arcsAt a' b' θ := by
        ext j
        rw [arc_iff (h k) hη hk.1 hk.2.1 hk.2.2 hi (hs.trans hk.1) (far_left hfar) (far_right hfar) j]
        simp [arcsAt]
      rw [← hC]
      exact ⟨hi, hw⟩
    obtain ⟨k, hk⟩ := hev.exists
    refine ⟨hk.1, ?_⟩
    have h1 : Tendsto (fun k => H k θ - wave (arcsAt a' b' θ) (α k) θ) U (𝓝 0) :=
      squeeze_zero_norm' (hev.mono fun k hk => by rw [Real.norm_eq_abs]; exact hk.2) hc0
    have h2 : Tendsto (fun k => wave (arcsAt a' b' θ) (α k) θ) U (𝓝 (wave (arcsAt a' b' θ) α' θ)) := by
      unfold wave
      exact tendsto_finsetSum _ fun j _ => (Real.continuous_cos.tendsto _).comp ((hα' j).const_sub θ)
    have h3 := tendsto_nhds_unique h1 ((hH' θ).sub h2)
    linarith
  -- the arcs that don't degenerate
  let J : Finset (Fin M) := Finset.univ.filter fun j => a' j < b' j
  let ι : Fin J.card ↪ Fin M := (J.orderEmbOfFin rfl).toEmbedding
  have hι : ∀ n, a' (ι n) < b' (ι n) := fun n => (Finset.mem_filter.mp (J.orderEmbOfFin_mem rfl n)).2
  have hιs : ∀ j, a' j < b' j → ∃ n, ι n = j := fun j hj => by
    have h1 : j ∈ Set.range (J.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    exact h1
  have hover : ∀ θ ∉ ends a' b', arcsAt a' b' θ = (arcsAt (fun n => a' (ι n)) (fun n => b' (ι n)) θ).map ι := fun θ hθ => by
    ext j
    simp only [arcsAt, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, h1, h2⟩
      have hne : a' j ≠ θ + t * (2 * Real.pi) := fun he => hθ ((ends_per a' b' θ t).mpr (by
        rw [← he]
        simpa using mem_ends_left a' b' j 0))
      obtain ⟨n, rfl⟩ := hιs j ((lt_of_le_of_ne h1 hne).trans_le h2)
      exact ⟨n, ⟨t, h1, h2⟩, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact hn
  refine ⟨J.card, fun n => α' (ι n), fun n => a' (ι n), fun n => b' (ι n), H', ends a' b', arcsAt (fun n => a' (ι n)) (fun n => b' (ι n)), ?_, ?_⟩
  · refine ⟨ends_finite a' b', fun θ => by simpa using ends_per a' b' θ 1, hι, fun n => ?_, fun n => ?_, fun n => ⟨?_, ?_⟩, hcont, hper, fun θ _ n => ?_,
      fun θ hθ => ?_, fun θ hθ => ?_, ?_, ?_⟩
    · exact le_of_tendsto_of_tendsto' ((hα' (ι n)).sub_const _) (ha' (ι n)) fun k => (h k).lo (ι n)
    · exact le_of_tendsto_of_tendsto' (hb' (ι n)) ((hα' (ι n)).add_const _) fun k => (h k).hi (ι n)
    · simpa using mem_ends_left a' b' (ι n) 0
    · simpa using mem_ends_right a' b' (ι n) 0
    · simp [arcsAt]
    · have h1 := (hval θ hθ).1
      rwa [hover θ hθ, Finset.map_nonempty] at h1
    · have h1 := (hval θ hθ).2
      rw [hover θ hθ] at h1
      unfold wave at h1
      rwa [Finset.sum_map] at h1
    · have h1 : J.card ≤ M := by simpa using Finset.card_le_univ J
      have h2 := (h 0).M_le'
      have h3 : (J.card : ℤ) ≤ M := by exact_mod_cast h1
      exact h3.trans h2
    · refine le_of_forall_pos_le_add fun e he => ?_
      obtain ⟨k, hk⟩ := (hunif (e / (2 * Real.pi)) (div_pos he Real.two_pi_pos)).exists
      have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), H k θ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (H' θ + e / (2 * Real.pi)) :=
        intervalIntegral.integral_mono Real.two_pi_pos.le ((h k).cont.intervalIntegrable _ _) ((hcont.add continuous_const).intervalIntegrable _ _)
          fun θ => by
            have := (abs_le.mp (hk θ)).2
            show H k θ ≤ H' θ + e / (2 * Real.pi)
            linarith
      rw [intervalIntegral.integral_add (hcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, mul_div_cancel₀ _ Real.two_pi_pos.ne'] at h1
      exact (h k).m_le_int.trans h1
  · intro η hη k₀
    have hge : ∀ᶠ k in (U : Filter ℕ), k₀ ≤ k := (eventually_ge_atTop k₀).filter_mono hU
    obtain ⟨k, hk0, hk1, hk2⟩ := (hge.and ((hunif η hη).and (hclose η hη))).exists
    refine ⟨k, hk0, hk1, fun i hi hfar => ?_⟩
    have hnot : φ k i ∉ ends a' b' := fun hmem => by
      have := hfar _ hmem
      rw [sub_self, abs_zero] at this
      linarith
    have hC : C k i = arcsAt a' b' (φ k i) := by
      ext j
      rw [arc_iff (h k) hη hk2.1 hk2.2.1 hk2.2.2 hi (s := 0) (by simp; positivity) (far_left hfar) (far_right hfar) j]
      simp [arcsAt]
    rw [hC, hover _ hnot, Finset.card_map]

end

end Limit

/-- **The limit** of a sequence of layers: all late members of a subsequence are near it. -/
theorem arcLimit : ArcLimit := by
  intro K H φ M m C α a b ε h hε
  -- the two numbers are constant along a subsequence
  obtain ⟨⟨M₀, m₀⟩, hfr⟩ : ∃ c : ℕ × ℤ, ∃ᶠ k in atTop, (M k, m k) = c := by
    by_contra hno
    rw [not_exists] at hno
    have hfin : ((Set.Icc 0 K ×ˢ Set.Icc (-4) (K : ℤ) : Set (ℕ × ℤ))).Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
    have h1 : ∀ᶠ k in atTop, ∀ c ∈ (Set.Icc 0 K ×ˢ Set.Icc (-4) (K : ℤ) : Set (ℕ × ℤ)), (M k, m k) ≠ c :=
      (eventually_all_finite hfin).mpr fun c _ => not_frequently.mp (hno c)
    obtain ⟨k, hk⟩ := h1.exists
    refine hk (M k, m k) ⟨⟨Nat.zero_le _, (h k).M_le⟩, ?_, (h k).m_le⟩ rfl
    have h2 := (h k).M_le'
    show (-4 : ℤ) ≤ m k
    omega
  obtain ⟨σ, hσ, hσc⟩ := extraction_of_frequently_atTop hfr
  choose C' α' a' b' hdat hcard using fun k => Limit.recast (h (σ k)) (Prod.ext_iff.mp (hσc k)).1 (Prod.ext_iff.mp (hσc k)).2
  obtain ⟨N, α₁, a₁, b₁, H₁, Z, S, hL, hlate⟩ :=
    Limit.core K M₀ m₀ (fun k => H (σ k)) (fun k => φ (σ k)) C' α' a' b' (fun k => ε (σ k)) hdat (hε.comp hσ.tendsto_atTop)
  refine ⟨N, m₀, α₁, a₁, b₁, H₁, Z, S, hL, fun η hη k₀ => ?_⟩
  obtain ⟨k, hk, h1, h2⟩ := hlate η hη k₀
  refine ⟨σ k, hk.trans (hσ.id_le k), h1, fun i hi hfar => ?_⟩
  rw [← hcard k i]
  exact h2 i (Finset.card_pos.mp (by rw [hcard k i]; exact Finset.card_pos.mpr hi)) hfar

end E99Hoop.Corner
