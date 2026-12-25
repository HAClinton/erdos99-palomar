module

public import E99Hoop.Basic

@[expose] public section

/-!
# Section 2.2: the diagonal subsequence of the directions (Lean push HLIM)

`Near R d d'`: the directions `d n`, `d' n` stay within `O(1/R n)` of each other, modulo 60°. It is an equivalence relation.
`exists_extraction`: countably many sequences of directions have a common subsequence along which each converges modulo 60°, and any two of them are
`Near` or satisfy `R n · tiltDist → ∞`.
-/

open scoped Topology
open Real Filter

namespace E99Hoop.Limit

/-- The directions stay within `O(1/R)` of each other. -/
def Near (R : ℕ → ℝ) (d d' : ℕ → ℝ) : Prop := ∃ C : ℝ, ∀ᶠ n in atTop, R n * tiltDist (d n) (d' n) ≤ C

theorem Near.refl (R d : ℕ → ℝ) : Near R d d := ⟨0, Eventually.of_forall fun n => by simp⟩

theorem Near.symm {R d d' : ℕ → ℝ} (h : Near R d d') : Near R d' d := by
  obtain ⟨C, h⟩ := h
  exact ⟨C, h.mono fun n hn => by rwa [tiltDist_comm]⟩

theorem Near.trans {R d d' d'' : ℕ → ℝ} (hR : ∀ᶠ n in atTop, 0 ≤ R n) (h : Near R d d') (h' : Near R d' d'') : Near R d d'' := by
  obtain ⟨C, h⟩ := h
  obtain ⟨C', h'⟩ := h'
  refine ⟨C + C', ?_⟩
  filter_upwards [hR, h, h'] with n h0 h1 h2
  have := mul_le_mul_of_nonneg_left (tiltDist_triangle (d n) (d' n) (d'' n)) h0
  linarith

theorem Near.not_tendsto {R d d' : ℕ → ℝ} (h : Near R d d') : ¬ Tendsto (fun n => R n * tiltDist (d n) (d' n)) atTop atTop := by
  obtain ⟨C, h⟩ := h
  intro ht
  obtain ⟨n, h1, h2⟩ := (h.and (ht.eventually_gt_atTop C)).exists
  linarith

theorem exists_extraction {Q : Type*} [Countable Q] (R : ℕ → ℝ) (d : Q → ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ q, ∃ θ : ℝ, Tendsto (fun n => tiltDist (d q (φ n)) θ) atTop (𝓝 0)) ∧
      ∀ q q', Near (R ∘ φ) (d q ∘ φ) (d q' ∘ φ) ∨ Tendsto (fun n => R (φ n) * tiltDist (d q (φ n)) (d q' (φ n))) atTop atTop := by
  have : Fact (0 < π / 3) := ⟨by positivity⟩
  let x : ℕ → (Q → AddCircle (π / 3)) × (Q × Q → ENNReal) := fun n =>
    (fun q => (d q n : AddCircle (π / 3)), fun q => ENNReal.ofReal (R n * tiltDist (d q.1 n) (d q.2 n)))
  obtain ⟨⟨a, b⟩, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq x
  rw [nhds_prod_eq] at hlim
  have h1 := tendsto_pi_nhds.1 (tendsto_fst.comp hlim)
  have h2 := tendsto_pi_nhds.1 (tendsto_snd.comp hlim)
  refine ⟨φ, hφ, fun q => ?_, fun q q' => ?_⟩
  · obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective (a q)
    refine ⟨θ, ?_⟩
    have h3 : Tendsto (fun n => ((d q (φ n) : ℝ) : AddCircle (π / 3))) atTop (𝓝 ((θ : ℝ) : AddCircle (π / 3))) := by
      have := h1 q
      rwa [← hθ] at this
    have h4 := (h3.sub_const ((θ : ℝ) : AddCircle (π / 3))).norm
    rw [sub_self, norm_zero] at h4
    exact h4
  · have h3 : Tendsto (fun n => ENNReal.ofReal (R (φ n) * tiltDist (d q (φ n)) (d q' (φ n)))) atTop (𝓝 (b (q, q'))) := h2 (q, q')
    by_cases hb : b (q, q') = ⊤
    · right
      rw [hb] at h3
      exact ENNReal.tendsto_ofReal_nhds_top.1 h3
    · left
      refine ⟨(b (q, q')).toReal + 1, ?_⟩
      have h4 : b (q, q') < ENNReal.ofReal ((b (q, q')).toReal + 1) := by
        rw [ENNReal.lt_ofReal_iff_toReal_lt hb]
        linarith
      filter_upwards [h3.eventually_lt_const h4] with n hn
      exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hn).le

end E99Hoop.Limit
