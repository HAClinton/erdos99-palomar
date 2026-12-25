module

public import E99Hoop.LargeCell.Family
public import E99Hoop.LargeCell.Level

@[expose] public section

/-!
# E99Hoop, Section 1: a strip from the bottom to the top (Lean push HLARGE, piece SPAN)

* `sp_uniform_side`: the profile of `HasProfile` is uniform in the height x on `[-1 + η, 0]` (a limit point of bad heights along `U`; near a
  point of the circle few strips start or end, inside there are few ends);
* `sp_levels`: the strips of a family form an `SpLevels`;
* `spans`: `spSpan` applied to them.
-/

open scoped EuclideanGeometry
open scoped Classical
open Filter
open Erdos99Lean (IsSide IsLexMinimalOptimum core diamPoints IsEdgeT edgesT mem_edgesT hullCentre)
open E99Hoop.SecOne

namespace E99Hoop.LargeC

variable (S : LexSeq)

theorem prof_cont : Continuous prof := by
  unfold prof
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const (fun x hx => ?_)
  have hx' : x = -(1 / 2) := hx
  have h3 : √(1 - (-(1 / 2) : ℝ) ^ 2) = √3 / 2 := by
    rw [show (1 - (-(1 / 2) : ℝ) ^ 2) = 3 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have h4 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h5 : (0 : ℝ) < √3 := by positivity
  rw [hx', h3]
  field_simp
  linarith

theorem sp_norm_sq {c : ℝ²} (hc : ‖c‖ = 1) (y : ℝ²) : ‖y‖ ^ 2 = inner ℝ c y ^ 2 + cross c y ^ 2 := by
  have := dist_sq_frame hc y 0
  simpa [cross] using this

theorem ind_eq (J : Set ℝ²) (y : ℝ²) : ind J y = spI (y ∈ J) := rfl

/-- The profile is uniform. `Q` is the side of the axis, `z` the point of the circle on this side at the height x. -/
theorem sp_uniform_side {ω : ℝ} {Q : ℝ² → Prop} (hz : ∀ x, -1 < x → x ≤ 0 → ∀ w > 0, ∃ z : ℝ², ‖z‖ = 1 ∧ ∃ τ > 0, ∀ y, Q y →
      |cross (e ω) y - x| ≤ τ → ¬ ‖y‖ ≤ 1 - τ → ‖y‖ ≤ 1 + τ → ‖y - z‖ ≤ w)
    (h : ∀ x, -1 < x → x ≤ 0 → Tendsto (fun k => (S.R k)⁻¹ * S.net k ω {y | Q y ∧ cross (e ω) y ≤ x}) U (nhds (prof x)))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ k in U, ∀ x, -1 + η ≤ x → x ≤ 0 → |S.net k ω {y | Q y ∧ cross (e ω) y ≤ x} - S.R k * prof x| ≤ ε * S.R k := by
  by_contra hno
  rw [not_eventually_U] at hno
  have hno' : ∀ᶠ k in U, ∃ x : ℝ, x ∈ Set.Icc (-1 + η) 0 ∧
      ε * S.R k < |S.net k ω {y | Q y ∧ cross (e ω) y ≤ x} - S.R k * prof x| := hno.mono (fun k hk => by
    push Not at hk
    obtain ⟨x, h1, h2, h3⟩ := hk
    exact ⟨x, ⟨h1, h2⟩, h3⟩)
  obtain ⟨X, hX⟩ := hno'.choice
  obtain ⟨x₀, hx₀, hlim⟩ := exists_lim_U isCompact_Icc (hX.mono fun k hk => hk.1)
  have hx1 : -1 < x₀ := by linarith [hx₀.1]
  obtain ⟨z, hz1, τ, hτ, hzτ⟩ := hz x₀ hx1 hx₀.2 (ε / 1600) (by positivity)
  have hr : 1 - τ < 1 := by linarith
  have e1 := (Metric.tendsto_nhds.1 hlim) τ hτ
  have e2 := (Metric.tendsto_nhds.1 ((prof_cont.tendsto x₀).comp hlim)) (ε / 8) (by positivity)
  have e3 := (Metric.tendsto_nhds.1 (h x₀ hx1 hx₀.2)) (ε / 8) (by positivity)
  have e4 := S.pl_st_le hτ
  have e5 := S.inner_start hr (ε / 8) (by positivity)
  have e6 := S.inner_end hr (ε / 8) (by positivity)
  have e7 := S.ball_start hz1 (w := ε / 1600) (by positivity)
  have e8 := S.ball_end hz1 (w := ε / 1600) (by positivity)
  obtain ⟨k, ⟨-, hk⟩, e1, e2, e3, e4, e5, e6, e7, e8⟩ :=
    (hX.and (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and (e7.and e8)))))))).exists
  have hR := S.R_pos k
  rw [Real.dist_eq] at e1 e2 e3
  have e2' : |prof (X k) - prof x₀| < ε / 8 := e2
  -- one place
  have key : ∀ y : ℝ², ‖y‖ ≤ 1 + τ → |ind {y | Q y ∧ cross (e ω) y ≤ X k} y - ind {y | Q y ∧ cross (e ω) y ≤ x₀} y| ≤
      spI (‖y‖ ≤ 1 - τ) + spI (‖y - z‖ ≤ ε / 1600) := by
    intro y hy
    have n1 := spI_nonneg (‖y‖ ≤ 1 - τ)
    have n2 := spI_nonneg (‖y - z‖ ≤ ε / 1600)
    rw [ind_eq, ind_eq]
    have m1 : ∀ x, (y ∈ {y | Q y ∧ cross (e ω) y ≤ x}) = (Q y ∧ cross (e ω) y ≤ x) := fun _ => rfl
    rw [m1, m1]
    by_cases hQ : Q y
    · by_cases h1 : ‖y‖ ≤ 1 - τ
      · rw [spI_true h1]
        have : ∀ P P' : Prop, |spI P - spI P'| ≤ 1 := by
          intro P P'
          unfold spI
          split_ifs <;> norm_num
        linarith [this (Q y ∧ cross (e ω) y ≤ X k) (Q y ∧ cross (e ω) y ≤ x₀)]
      · by_cases h2 : |cross (e ω) y - x₀| ≤ τ
        · rw [spI_true (hzτ y hQ h2 h1 hy)]
          have : ∀ P P' : Prop, |spI P - spI P'| ≤ 1 := by
            intro P P'
            unfold spI
            split_ifs <;> norm_num
          linarith [this (Q y ∧ cross (e ω) y ≤ X k) (Q y ∧ cross (e ω) y ≤ x₀)]
        · have : (Q y ∧ cross (e ω) y ≤ X k) ↔ (Q y ∧ cross (e ω) y ≤ x₀) := by
            rw [abs_lt] at e1
            rw [abs_le] at h2
            constructor
            · rintro ⟨-, h3⟩
              refine ⟨hQ, ?_⟩
              by_contra h4
              exact h2 ⟨by linarith, by linarith [e1.2]⟩
            · rintro ⟨-, h3⟩
              refine ⟨hQ, ?_⟩
              by_contra h4
              exact h2 ⟨by linarith [e1.1], by linarith⟩
          simp only [this, sub_self, abs_zero]
          linarith
    · simp only [hQ, false_and, sub_self, abs_zero]
      linarith
  have hdiff : |S.net k ω {y | Q y ∧ cross (e ω) y ≤ X k} - S.net k ω {y | Q y ∧ cross (e ω) y ≤ x₀}| ≤ ε / 2 * S.R k := by
    unfold LexSeq.net
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsub : S.fam k ω ⊆ S.st k := Finset.filter_subset _ _
    calc _ ≤ ∑ p ∈ S.fam k ω, ((spI (‖S.pl k p‖ ≤ 1 - τ) + spI (‖S.pl k p - z‖ ≤ ε / 1600)) +
          (spI (‖S.pl k (S.fin k p)‖ ≤ 1 - τ) + spI (‖S.pl k (S.fin k p) - z‖ ≤ ε / 1600))) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨h1, h2⟩ := e4 p (hsub hp)
          have k1 := key _ h1
          have k2 := key _ h2
          rw [abs_le] at k1 k2 ⊢
          constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
      _ ≤ ∑ p ∈ S.st k, ((spI (‖S.pl k p‖ ≤ 1 - τ) + spI (‖S.pl k p - z‖ ≤ ε / 1600)) +
          (spI (‖S.pl k (S.fin k p)‖ ≤ 1 - τ) + spI (‖S.pl k (S.fin k p) - z‖ ≤ ε / 1600))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => add_nonneg (add_nonneg (spI_nonneg _) (spI_nonneg _))
            (add_nonneg (spI_nonneg _) (spI_nonneg _)))
      _ ≤ ε / 2 * S.R k := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_spI, sum_spI, sum_spI, sum_spI]
          linarith
  have h3 : |S.net k ω {y | Q y ∧ cross (e ω) y ≤ x₀} - S.R k * prof x₀| ≤ ε / 8 * S.R k := by
    have : S.net k ω {y | Q y ∧ cross (e ω) y ≤ x₀} - S.R k * prof x₀ =
        S.R k * ((S.R k)⁻¹ * S.net k ω {y | Q y ∧ cross (e ω) y ≤ x₀} - prof x₀) := by
      field_simp
    rw [this, abs_mul, abs_of_pos hR]
    nlinarith
  have h4 : |S.R k * prof (X k) - S.R k * prof x₀| ≤ ε / 8 * S.R k := by
    rw [← mul_sub, abs_mul, abs_of_pos hR]
    nlinarith
  rw [abs_le] at h3 h4 hdiff
  refine absurd hk (not_lt.2 (abs_le.2 ⟨?_, ?_⟩)) <;> nlinarith [h3.1, h3.2, h4.1, h4.2, hdiff.1, hdiff.2]

/-- The point of the circle at the height x on the side s. -/
theorem sp_side_point (ω : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1) {x : ℝ} (h0 : -1 < x) (h1 : x ≤ 0) {w : ℝ} (hw : 0 < w) :
    ∃ z : ℝ², ‖z‖ = 1 ∧ ∃ τ > 0, ∀ y : ℝ², 0 ≤ s * inner ℝ (e ω) y →
      |cross (e ω) y - x| ≤ τ → ¬ ‖y‖ ≤ 1 - τ → ‖y‖ ≤ 1 + τ → ‖y - z‖ ≤ w := by
  have hc : ‖e ω‖ = 1 := norm_e ω
  have hx2 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hr := Real.sq_sqrt hx2
  set r := √(1 - x ^ 2) with hrdef
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hcc : inner ℝ (e ω) (e ω) = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hc]; norm_num
  have hcJ : cross (e ω) (J (e ω)) = 1 := by rw [← hcc, inner_eq]; simp [cross]
  let z : ℝ² := (s * r) • e ω + x • J (e ω)
  have z1 : inner ℝ (e ω) z = s * r := by
    simp only [z, inner_add_right, real_inner_smul_right, inner_J_self, hcc]; ring
  have z2 : cross (e ω) z = x := by
    simp only [z, cross_add_right, cross_smul_right, cross_self, hcJ]; ring
  refine ⟨z, ?_, min 1 (w ^ 2 / 20), by positivity, fun y hy h2 h3 h4 => ?_⟩
  · have := sp_norm_sq hc z
    rw [z1, z2, mul_pow, hs2, hr] at this
    have h5 : ‖z‖ ^ 2 = 1 := by linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h5
  · set τ := min 1 (w ^ 2 / 20) with hτ
    have t1 : τ ≤ 1 := min_le_left _ _
    have t2 : τ ≤ w ^ 2 / 20 := min_le_right _ _
    have t0 : 0 < τ := by positivity
    push Not at h3
    have n1 := sp_norm_sq hc y
    set u := inner ℝ (e ω) y with hu
    set v := cross (e ω) y with hv
    have n2 := dist_sq_frame hc y z
    rw [z1, z2, ← hu, ← hv, dist_eq_norm] at n2
    have a1 : (s * u) ^ 2 = u ^ 2 := by rw [mul_pow, hs2, one_mul]
    have a2 : (u - s * r) ^ 2 = (s * u - r) ^ 2 := by
      rcases hs with h | h <;> rw [h] <;> ring
    set t := s * u with ht
    have hn := norm_nonneg y
    have b1 : ‖y‖ ^ 2 ≤ 1 + 3 * τ := by
      have : ‖y‖ ^ 2 ≤ (1 + τ) ^ 2 := pow_le_pow_left₀ hn h4 2
      nlinarith only [this, t0, t1]
    have b2 : 1 - 3 * τ ≤ ‖y‖ ^ 2 := by
      have : (1 - τ) ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (by linarith) h3.le 2
      nlinarith only [this, t0, t1]
    have b0 : |v ^ 2 - x ^ 2| ≤ τ * 3 := by
      rw [sq_sub_sq, mul_comm, abs_mul]
      have h5 := abs_le.1 h2
      exact mul_le_mul h2 (abs_le.2 ⟨by linarith [h5.1], by linarith [h5.2]⟩) (abs_nonneg _) t0.le
    rw [abs_le] at h2 b0
    have b3 : v ^ 2 - x ^ 2 ≤ 3 * τ := by linarith [b0.2]
    have b4 : -(3 * τ) ≤ v ^ 2 - x ^ 2 := by linarith [b0.1]
    have b5 : (t - r) ^ 2 ≤ 6 * τ := by
      have b7 : t ^ 2 - r ^ 2 ≤ 6 * τ := by linarith
      have b8 : r ^ 2 - t ^ 2 ≤ 6 * τ := by linarith
      rcases le_total r t with h5 | h5
      · have h6 := mul_nonneg hr0 (sub_nonneg.2 h5)
        have h7 : (t - r) ^ 2 = t ^ 2 - r ^ 2 - 2 * (r * (t - r)) := by ring
        linarith
      · have h6 := mul_nonneg hy (sub_nonneg.2 h5)
        have h7 : (t - r) ^ 2 = r ^ 2 - t ^ 2 - 2 * (t * (r - t)) := by ring
        linarith
    have b6 : (v - x) ^ 2 ≤ τ := by nlinarith only [h2.1, h2.2, t0, t1]
    refine le_of_sq_le_sq ?_ hw.le
    rw [n2, a2]
    linarith [sq_nonneg w]

/-- The profile is uniform on both sides. -/
theorem sp_uniform {ω : ℝ} (h : HasProfile S ω) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ k in U, ∀ x, -1 + η ≤ x → x ≤ 0 → |S.net k ω (lowL ω x) - S.R k * prof x| ≤ ε * S.R k ∧
      |S.net k ω (lowR ω x) - S.R k * prof x| ≤ ε * S.R k := by
  have h1 := sp_uniform_side S (ω := ω) (Q := fun y => inner ℝ (e ω) y < 0) (fun x hx0 hx1 w hw => by
    obtain ⟨z, hz, τ, hτ, H⟩ := sp_side_point ω (s := -1) (Or.inr rfl) hx0 hx1 hw
    exact ⟨z, hz, τ, hτ, fun y hy => H y (by linarith)⟩) (fun x hx0 hx1 => (h x hx0 hx1).1) hε hη
  have h2 := sp_uniform_side S (ω := ω) (Q := fun y => 0 ≤ inner ℝ (e ω) y) (fun x hx0 hx1 w hw => by
    obtain ⟨z, hz, τ, hτ, H⟩ := sp_side_point ω (s := 1) (Or.inl rfl) hx0 hx1 hw
    exact ⟨z, hz, τ, hτ, fun y hy => H y (by linarith)⟩) (fun x hx0 hx1 => (h x hx0 hx1).2) hε hη
  filter_upwards [h1, h2] with k k1 k2 x hx0 hx1
  exact ⟨k1 x hx0 hx1, k2 x hx0 hx1⟩

variable {S}

/-- The strips of a family are a family of disjoint graphs over the height. -/
theorem sp_levels {k : ℕ} {ω ρ ε : ℝ} (hρ1 : ρ ≤ 1)
    (hB : ∀ p : ℝ² × ℝ², p.1 ∈ core (S.A k) → p.2 ∈ core (S.A k) → ‖S.pl k p‖ ≤ 1 + ρ)
    (h1 : (((S.st k).filter (fun p => ‖S.pl k p‖ ≤ 1 - ρ)).card : ℝ) ≤ ε * S.R k)
    (h2 : (((S.st k).filter (fun p => ‖S.pl k (S.fin k p)‖ ≤ 1 - ρ)).card : ℝ) ≤ ε * S.R k) :
    ∃ u : ℝ² × ℝ² → ℝ → ℝ, SpLevels (S.fam k ω) (fun p => cross (e ω) (S.pl k p)) (fun p => cross (e ω) (S.pl k (S.fin k p))) u
      (S.R k) ρ ε 196 ∧ (∀ p ∈ S.fam k ω, u p (cross (e ω) (S.pl k p)) = inner ℝ (e ω) (S.pl k p)) ∧
      ∀ p ∈ S.fam k ω, u p (cross (e ω) (S.pl k (S.fin k p))) = inner ℝ (e ω) (S.pl k (S.fin k p)) := by
  have hc : ‖e ω‖ = 1 := norm_e ω
  have hF : ∀ p ∈ S.fam k ω, p ∈ S.st k ∧ ‖edir p - e ω‖ ≤ 1 / 20 := fun p hp => Finset.mem_filter.1 hp
  have hu : ∀ p ∈ S.fam k ω, ∃ g : ℝ → ℝ, Continuous g ∧ ∀ x, cross (e ω) (S.pl k p) ≤ x → x ≤ cross (e ω) (S.pl k (S.fin k p)) →
      ∃ t ∈ Set.Icc 0 (S.len k p : ℝ), cross (e ω) (spT S k p t) = x ∧ inner ℝ (e ω) (spT S k p t) = g x :=
    fun p hp => sp_exists_u (hF p hp).1 (hF p hp).2
  choose! u hu1 hu2 using hu
  have hlt : ∀ p ∈ S.fam k ω, cross (e ω) (S.pl k p) < cross (e ω) (S.pl k (S.fin k p)) := by
    intro p hp
    have h3 : (0 : ℝ) < S.len k p := by
      have : 1 ≤ S.len k p := (S.mem_st.1 (hF p hp).1).one_le_hopLen
      exact_mod_cast this
    have := sp_height (hF p hp).2 (S := S) (k := k) ⟨le_rfl, h3.le⟩ ⟨h3.le, le_rfl⟩ h3
    simpa only [spT_zero, spT_len S (hF p hp).1] using this
  have hinj : ∀ p ∈ S.fam k ω, ∀ t ∈ Set.Icc 0 (S.len k p : ℝ), ∀ s ∈ Set.Icc 0 (S.len k p : ℝ),
      cross (e ω) (spT S k p t) = cross (e ω) (spT S k p s) → t = s :=
    fun p hp t ht s hs he => (sp_height (hF p hp).2 (S := S) (k := k)).injOn ht hs he
  have hua : ∀ p ∈ S.fam k ω, u p (cross (e ω) (S.pl k p)) = inner ℝ (e ω) (S.pl k p) := by
    intro p hp
    obtain ⟨t, ht, h3, h4⟩ := hu2 p hp _ le_rfl (hlt p hp).le
    have h0 : (0 : ℝ) ∈ Set.Icc 0 (S.len k p : ℝ) := ⟨le_rfl, Nat.cast_nonneg _⟩
    have := hinj p hp t ht 0 h0 (by rw [h3, spT_zero])
    rw [← h4, this, spT_zero]
  have hub : ∀ p ∈ S.fam k ω, u p (cross (e ω) (S.pl k (S.fin k p))) = inner ℝ (e ω) (S.pl k (S.fin k p)) := by
    intro p hp
    obtain ⟨t, ht, h3, h4⟩ := hu2 p hp _ (hlt p hp).le le_rfl
    have h0 : (S.len k p : ℝ) ∈ Set.Icc 0 (S.len k p : ℝ) := ⟨Nat.cast_nonneg _, le_rfl⟩
    have := hinj p hp t ht _ h0 (by rw [h3, spT_len S (hF p hp).1])
    rw [← h4, this, spT_len S (hF p hp).1]
  refine ⟨u, ⟨hlt, hu1, ?_, ?_, ?_, ?_, ?_⟩, hua, hub⟩
  · intro p hp q hq hpq x x1 x2 x3 x4 he
    obtain ⟨t, ht, h3, h4⟩ := hu2 p hp x x1 x2
    obtain ⟨s, hs, h5, h6⟩ := hu2 q hq x x3 x4
    exact hpq (sp_meet (hF p hp).1 (hF q hq).1 (hF p hp).2 (hF q hq).2 ht hs (eq_of_frame hc (by rw [h4, h6, he]) (by rw [h3, h5])))
  · intro p hp x x1 x2
    obtain ⟨t, ht, h3, h4⟩ := hu2 p hp x x1 x2
    have h5 := sp_norm_sq hc (spT S k p t)
    rw [h3, h4] at h5
    rw [← h5]
    exact pow_le_pow_left₀ (norm_nonneg _) (sp_norm_le (hF p hp).1 hB ht) 2
  · refine le_trans ?_ h1
    exact_mod_cast Finset.card_le_card (fun p hp => by
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hp
      rw [hua p h3, ← sp_norm_sq hc] at h4
      exact Finset.mem_filter.2 ⟨(hF p h3).1, le_of_sq_le_sq h4 (by linarith)⟩)
  · refine le_trans ?_ h2
    exact_mod_cast Finset.card_le_card (fun p hp => by
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hp
      rw [hub p h3, ← sp_norm_sq hc] at h4
      exact Finset.mem_filter.2 ⟨(hF p h3).1, le_of_sq_le_sq h4 (by linarith)⟩)
  · intro x v l hl
    refine sp_few (S := S) (k := k) hc (fun p hp => hF p (Finset.mem_filter.1 hp).1) hl (x := x) (v := v) (fun p hp => ?_)
    obtain ⟨h3, h4, h5, h6, h7⟩ := Finset.mem_filter.1 hp
    obtain ⟨t, ht, h8, h9⟩ := hu2 p h3 x h4 h5
    exact ⟨t, ht, h8, by rw [h9]; exact h6, by rw [h9]; exact h7⟩

/-- The family of `e (ω + π)` is the family of `e ω` run backwards. -/
theorem sp_fam_pi (k : ℕ) (ω : ℝ) (f : ℝ² × ℝ² → ℝ) : ∑ p ∈ S.fam k (ω + Real.pi), f p = ∑ p ∈ S.fam k ω, f (S.rv k p) := by
  have h1 : ∀ p, edir (S.rv k p) - -e ω = -(edir p - e ω) := fun p => by rw [S.edir_rv]; abel
  have h2 : ∀ p, edir (S.rv k p) - e ω = -(edir p - -e ω) := fun p => by rw [S.edir_rv]; abel
  refine Finset.sum_bij' (fun p _ => S.rv k p) (fun p _ => S.rv k p) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hp
    rw [e_add_pi] at h4
    exact Finset.mem_filter.2 ⟨S.rv_mem h3, by rw [h2, norm_neg]; exact h4⟩
  · intro p hp
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_filter.2 ⟨S.rv_mem h3, by rw [e_add_pi, h1, norm_neg]; exact h4⟩
  · exact fun p hp => S.rv_rv (Finset.mem_filter.1 hp).1
  · exact fun p hp => S.rv_rv (Finset.mem_filter.1 hp).1
  · exact fun p hp => by rw [S.rv_rv (Finset.mem_filter.1 hp).1]

variable (S)

/-- **A strip of the family goes from the bottom to the top.** -/
theorem spans {ω : ℝ} (h : HasProfile S ω) (h' : HasProfile S (ω + Real.pi)) : Spans S ω := by
  intro η₀ hη₀
  set η := min 1 η₀ with hηdef
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηle : η ≤ η₀ := min_le_right _ _
  have hρ : 0 < (η / 20000) ^ 2 := by positivity
  have hsq : √((η / 20000) ^ 2) = η / 20000 := Real.sqrt_sq (by positivity)
  set ρ := (η / 20000) ^ 2 with hρdef
  have hρle : ρ ≤ η / 20000 := by rw [hρdef]; nlinarith
  have hρ1 : ρ < 1 := by linarith
  filter_upwards [sp_uniform S h (ε := η / 1000) (by positivity) hη, sp_uniform S h' (ε := η / 1000) (by positivity) hη,
    S.pl_le hρ, S.inner_start (r := 1 - ρ) (by linarith) (η / 1000) (by positivity),
    S.inner_end (r := 1 - ρ) (by linarith) (η / 1000) (by positivity), S.R_ge (20000 / η)] with k k1 k2 k3 k4 k5 k6
  have hR := S.R_pos k
  have hηR : 20000 ≤ η * S.R k := by
    rw [div_le_iff₀ hη] at k6
    linarith
  obtain ⟨u, hu, hua, hub⟩ := sp_levels (S := S) (k := k) (ω := ω) hρ1.le k3 k4 k5
  have hc0 : ∀ y : ℝ², cross (e (ω + Real.pi)) y = -cross (e ω) y := fun y => by rw [e_add_pi]; simp [cross]; ring
  have hi0 : ∀ y : ℝ², inner ℝ (e (ω + Real.pi)) y = -inner ℝ (e ω) y := fun y => by rw [e_add_pi, inner_neg_left]
  suffices hs : ∃ p ∈ S.fam k ω, cross (e ω) (S.pl k p) ≤ -1 + η ∧ 1 - η ≤ cross (e ω) (S.pl k (S.fin k p)) by
    obtain ⟨p, hp, h1, h2⟩ := hs
    exact ⟨p, hp, by linarith, by linarith⟩
  refine spSpan hu (η := η) ?_ ?_ hR hρ.le hρ1 (by norm_num) (by positivity) hη.le hη1 ?_
  · intro x hx0 hx1
    have eL : spNetL (S.fam k ω) (fun p => cross (e ω) (S.pl k p)) (fun p => cross (e ω) (S.pl k (S.fin k p))) u x =
        S.net k ω (lowL ω x) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [hua p hp, hub p hp]
      rfl
    have eR : spNetR (S.fam k ω) (fun p => cross (e ω) (S.pl k p)) (fun p => cross (e ω) (S.pl k (S.fin k p))) u x =
        S.net k ω (lowR ω x) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [hua p hp, hub p hp]
      rfl
    rw [eL, eR]
    exact k1 x hx0 hx1
  · intro x hx0 hx1
    have mL : ∀ y, ind (lowL (ω + Real.pi) x) y = spI (-inner ℝ (e ω) y < 0 ∧ -cross (e ω) y ≤ x) := fun y => by
      rw [← hc0, ← hi0]; rfl
    have mR : ∀ y, ind (lowR (ω + Real.pi) x) y = spI (0 ≤ -inner ℝ (e ω) y ∧ -cross (e ω) y ≤ x) := fun y => by
      rw [← hc0, ← hi0]; rfl
    have eL : spNetL (S.fam k ω) (fun q => -cross (e ω) (S.pl k (S.fin k q))) (fun q => -cross (e ω) (S.pl k q))
        (fun q x => -u q (-x)) x = S.net k (ω + Real.pi) (lowL (ω + Real.pi) x) := by
      unfold LexSeq.net
      rw [sp_fam_pi]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [neg_neg, hua p hp, hub p hp, S.pl_rv, S.pl_fin_rv (Finset.mem_filter.1 hp).1, mL]
    have eR : spNetR (S.fam k ω) (fun q => -cross (e ω) (S.pl k (S.fin k q))) (fun q => -cross (e ω) (S.pl k q))
        (fun q x => -u q (-x)) x = S.net k (ω + Real.pi) (lowR (ω + Real.pi) x) := by
      unfold LexSeq.net
      rw [sp_fam_pi]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [neg_neg, hua p hp, hub p hp, S.pl_rv, S.pl_fin_rv (Finset.mem_filter.1 hp).1, mR]
    rw [eL, eR]
    exact k2 x hx0 hx1
  · rw [hsq]
    have h3 : ρ * S.R k ≤ η / 20000 * S.R k := mul_le_mul_of_nonneg_right hρle hR.le
    nlinarith

end E99Hoop.LargeC
