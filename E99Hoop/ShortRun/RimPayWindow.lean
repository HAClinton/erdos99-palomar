module

public import E99Hoop.ShortRun.FlatWindow
public import E99Hoop.Interfaces.WallFacts

@[expose] public section

/-!
# One window of `RimWindowPrice` on a nearly straight piece of the rim (Lean push HRIM, helper C)

* `Fl.exists_index`: a corner seen in the column of a run `(a + u, v)` is a corner `i` with `a + u < i ≤ a + u + v`;
* `Fl.exists_side`: a pair of points of `A` at distance 1, seen there, is a side of that run, and the direction of the pair is that of the side modulo 180°;
* `Fl.RW`: the inner statement of `RimWindowPrice`, for given constants; `Fl.RW.up`: the same with levels counted inwards (`slab_flip`);
* `Fl.window_pay`: over the run `(a + u, v)`, none of whose sides is within `ζ` of a row of the lattice, the excess between the levels `-ιN/64` and `3ιN/8` is at least `b` a side, up to the
  errors named. Runs shorter than `ιN` are allowed: the term `b ιN` makes the claim trivial for them.

Used: `Price/Coords.lean` (push HPRICE), `Rim/Hull.lean` (push HFLAT), `Poly/Polar.lean` (push HPOLY: `shift_int`), `Interfaces/WallFacts.lean`. Rows proposed (the registry holds the
reviewed verdict): none.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

namespace ShortRun

open Rim Price

noncomputable section

namespace Fl

variable {A : Finset ℝ²} {H : RimData A} {a : ℤ} {N : ℕ}

/-- Equal unit vectors have directions that differ by full turns. -/
theorem exists_turns {x y : ℝ} (h : e x = e y) : ∃ q : ℤ, x = y + q * (2 * π) := by
  have h1 : Real.cos (x - y) = 1 := by rw [← inner_e_e, h, real_inner_self_eq_norm_sq, norm_e, one_pow]
  obtain ⟨q, hq⟩ := (Real.cos_eq_one_iff _).1 h1
  exact ⟨q, by linarith⟩

theorem tilt_turns (x θ : ℝ) (q : ℤ) : tiltDist (x + q * (2 * π)) θ = tiltDist x θ := by
  rw [← tiltDist_add_int x θ (6 * q)]
  congr 1
  push_cast
  ring

theorem tilt_half (x θ : ℝ) : tiltDist (x + π) θ = tiltDist x θ := by
  rw [← tiltDist_add_int x θ 3]
  congr 1
  push_cast
  ring

/-- A corner in a sector between two corners has an index between theirs. -/
theorem exists_index {i₀ x y : ℤ} (h : H.c i₀ ∈ sector H.o (H.φ x) (H.φ y)) : ∃ i : ℤ, x < i ∧ i ≤ y ∧ (i : ZMod H.k) = (i₀ : ZMod H.k) := by
  obtain ⟨ρ, hρ, ψ, h1, h2, h3⟩ := h
  have h4 := H.c_polar i₀
  have h5 : H.c i₀ - H.o = ρ • e ψ := by rw [h3, add_sub_cancel_left]
  have h6 : ‖H.c i₀ - H.o‖ = ρ := by rw [h5, norm_smul, norm_e, mul_one, Real.norm_of_nonneg hρ.le]
  rw [h6, h5] at h4
  obtain ⟨q, hq⟩ := exists_turns (smul_right_injective _ hρ.ne' h4)
  have h7 : H.φ (i₀ + H.k * q) = ψ := by
    rw [shift_int H.polar.period, hq]
    ring
  refine ⟨i₀ + H.k * q, H.φ_mono.lt_iff_lt.1 (by rwa [h7]), H.φ_mono.le_iff_le.1 (by rwa [h7]), ?_⟩
  push_cast
  simp

/-- A unit step between two points of `A` that starts in the column of the run `(a + u, v)`, one side off its last end, is a side of this run. -/
theorem exists_side {κ : ℝ} (hF : Flat H κ a N) {u v : ℕ} (huv : u + v ≤ N) {p : ℝ²} {β : ℝ} (hp : p ∈ A) (hq : p + e β ∈ A)
    (h1 : u + κ * N ≤ E99Hoop.pos (H.c a) (H.α a) p) (h2 : E99Hoop.pos (H.c a) (H.α a) p ≤ u + v - 1 - κ * N) (h3 : lvl (H.c a) (H.α a) p ≤ N / 5) (hκ : 0 ≤ κ) :
    ∃ i : ℤ, a + u ≤ i ∧ i < a + u + v ∧ ∀ θ, tiltDist β θ = tiltDist (H.α i) θ := by
  have hκN : 0 ≤ κ * N := by positivity
  have hv : 1 ≤ v := by
    have : (0 : ℝ) < v := by linarith
    exact_mod_cast this
  have hpK : p ∈ hull A := subset_convexHull ℝ _ (Finset.mem_coe.2 hp)
  have hs : p ∈ sector H.o (H.φ (a + u)) (H.φ (a + u + (v - 1 : ℕ))) :=
    (hF.shallow u (v - 1) p (N / 5) (by omega) h1 (by push_cast [Nat.cast_sub hv]; linarith) hpK h3 (by positivity) le_rfl).2.1
  have hd : dist p (p + e β) = 1 := by rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_e]
  obtain ⟨i, hi | hi⟩ := H.hoop.only p hp _ hq hd
  · obtain ⟨i₀, rfl⟩ := ZMod.intCast_surjective i
    have hc : p = H.c i₀ := hi.1
    rw [hc] at hs
    obtain ⟨j, j1, j2, j3⟩ := exists_index hs
    have h4 : e β = e (H.α j) := by
      rw [← H.c_step j, ← add_sub_cancel_left p (e β), hi.2, hi.1]
      simp only [RimData.c]
      push_cast
      rw [j3]
    obtain ⟨q, hq⟩ := exists_turns h4
    exact ⟨j, by omega, by omega, fun θ => by rw [hq, tilt_turns]⟩
  · obtain ⟨i₀, rfl⟩ := ZMod.intCast_surjective i
    have hc : p = H.c (i₀ + 1) := by
      rw [hi.2]
      simp only [RimData.c]
      push_cast
      rfl
    rw [hc] at hs
    obtain ⟨j, j1, j2, j3⟩ := exists_index hs
    push_cast at j3
    have h4 : e β = e (H.α (j - 1) + π) := by
      rw [e_add_pi, ← H.c_step (j - 1), ← add_sub_cancel_left p (e β), hi.1, hi.2, neg_sub]
      simp only [RimData.c]
      push_cast
      rw [j3, add_sub_cancel_right]
    obtain ⟨q, hq⟩ := exists_turns h4
    exact ⟨j - 1, by omega, by omega, fun θ => by rw [hq, tilt_turns, tilt_half]⟩

/-- The inner statement of `RimWindowPrice b`, for given constants. -/
def RW (b σ₀ C : ℝ) : Prop :=
  ∀ (A : Finset ℝ²) (𝒯 : Finset (Finset ℝ²)), Erdos99Lean.IsBareHoop A → IsDelaunay A 𝒯 → (∀ T ∈ 𝒯, AdmissibleF T) →
    ∀ (z₀ : ℝ²) (φ ℓ h σ m ζ θ : ℝ) (o : ℝ²), 1 ≤ ℓ → 0 < h → h ≤ 1 / 8 → 100 ≤ h * ℓ → 0 ≤ σ → σ ≤ σ₀ → 0 ≤ m → 0 < ζ →
      slab z₀ φ (ℓ / 2 + 10) (-(3 * h * ℓ) - 10) (-(h * ℓ / 8)) ⊆ hull A →
      (∀ z ∈ hull A, |(inner ℝ (z - z₀) (e φ) : ℝ)| ≤ ℓ / 2 + 10 → (inner ℝ (z - z₀) (e (φ + π / 2)) : ℝ) ≤ h * ℓ / 8) →
      Fits (unitLattice θ o) A (slab z₀ φ (ℓ / 2 + 10) (-(3 * h * ℓ)) (-(h * ℓ / 2))) σ m →
      (∀ p ∈ A, ∀ β : ℝ, p + e β ∈ A → segment ℝ p (p + e β) ⊆ frontier (hull A) →
        p ∈ slab z₀ φ (ℓ / 2 + 10) (-(h * ℓ / 8)) (h * ℓ / 8) → ζ ≤ tiltDist β θ) →
      b * ℓ - C * (1 / ζ + σ * ℓ + m / (h * ℓ) + h * ℓ + 1) ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(3 * h * ℓ)) (h * ℓ / 8))

theorem exists_RW {b : ℝ} (h : RimWindowPrice b) : ∃ σ₀ > 0, ∃ C : ℝ, 0 ≤ C ∧ RW b σ₀ C := by
  obtain ⟨σ₀, hσ, C, hC⟩ := h
  refine ⟨σ₀, hσ, max C 0, le_max_right _ _, fun A 𝒯 h1 h2 h3 z₀ φ ℓ h σ m ζ θ o hℓ hh h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 => ?_⟩
  refine le_trans ?_ (hC A 𝒯 h1 h2 h3 z₀ φ ℓ h σ m ζ θ o hℓ hh h4 h5 h6 h7 h8 h9 h10 h11 h12 h13)
  have : 0 ≤ 1 / ζ + σ * ℓ + m / (h * ℓ) + h * ℓ + 1 := by positivity
  linarith [mul_le_mul_of_nonneg_right (le_max_left C 0) this]

/-- `RW` with levels counted inwards, and with `d` for `h ℓ`. -/
theorem RW.up {b σ₀ C : ℝ} (hR : RW b σ₀ C) {𝒯 : Finset (Finset ℝ²)} (hA : Erdos99Lean.IsBareHoop A) (h𝒯 : IsDelaunay A 𝒯) (hadm : ∀ T ∈ 𝒯, AdmissibleF T)
    (z₀ : ℝ²) (φ ℓ d σ m ζ θ : ℝ) (o : ℝ²) (hℓ : 1 ≤ ℓ) (hd : 100 ≤ d) (hdℓ : d ≤ ℓ / 8) (hσ : 0 ≤ σ) (hσ₀ : σ ≤ σ₀) (hm : 0 ≤ m) (hζ : 0 < ζ)
    (h1 : slab z₀ φ (ℓ / 2 + 10) (d / 8) (3 * d + 10) ⊆ hull A)
    (h2 : ∀ z ∈ hull A, |E99Hoop.pos z₀ φ z| ≤ ℓ / 2 + 10 → -(d / 8) ≤ lvl z₀ φ z)
    (h3 : Fits (unitLattice θ o) A (slab z₀ φ (ℓ / 2 + 10) (d / 2) (3 * d)) σ m)
    (h4 : ∀ p ∈ A, ∀ β : ℝ, p + e β ∈ A → p ∈ slab z₀ φ (ℓ / 2 + 10) (-(d / 8)) (d / 8) → ζ ≤ tiltDist β θ) :
    b * ℓ - C * (1 / ζ + σ * ℓ + m / d + d + 1) ≤ exIn 𝒯 (slab z₀ φ (ℓ / 2) (-(d / 8)) (3 * d)) := by
  have hℓ0 : 0 < ℓ := by linarith
  have e1 : d / ℓ * ℓ = d := div_mul_cancel₀ _ hℓ0.ne'
  have e2 : 3 * (d / ℓ) * ℓ = 3 * d := by rw [mul_assoc, e1]
  have key := hR A 𝒯 hA h𝒯 hadm z₀ (φ + π) ℓ (d / ℓ) σ m ζ θ o hℓ (by positivity) (by rw [div_le_iff₀ hℓ0]; linarith) (by rw [e1]; exact hd) hσ hσ₀ hm hζ
  rw [e1, e2] at key
  rw [← slab_flip z₀ φ _ (-(d / 8)) (3 * d), neg_neg]
  refine key ?_ ?_ ?_ ?_
  · rw [show -(3 * d) - 10 = -(3 * d + 10) by ring, slab_flip]
    exact h1
  · intro z hz hp
    change |E99Hoop.pos z₀ (φ + π) z| ≤ _ at hp
    change lvl z₀ (φ + π) z ≤ _
    rw [pos_flip, abs_neg] at hp
    rw [lvl_flip]
    linarith [h2 z hz hp]
  · rw [slab_flip]
    exact h3
  · intro p hp β hq _ hs
    refine h4 p hp β hq ?_
    rw [← slab_flip z₀ φ _ (-(d / 8)) (d / 8), neg_neg]
    exact hs

theorem pos_shift (z₀ : ℝ²) (φ x₀ : ℝ) (z : ℝ²) : E99Hoop.pos (pt z₀ φ x₀ 0) φ z = E99Hoop.pos z₀ φ z - x₀ := by
  have h : (inner ℝ (z - pt z₀ φ x₀ 0) (e φ) : ℝ) = inner ℝ (z - z₀) (e φ) - inner ℝ (pt z₀ φ x₀ 0 - z₀) (e φ) := by
    rw [← inner_sub_left, sub_sub_sub_cancel_right]
  exact h.trans (congrArg _ (pos_pt z₀ φ x₀ 0))

theorem lvl_shift (z₀ : ℝ²) (φ x₀ : ℝ) (z : ℝ²) : lvl (pt z₀ φ x₀ 0) φ z = lvl z₀ φ z := by
  have h : (inner ℝ (z - pt z₀ φ x₀ 0) (e (φ + π / 2)) : ℝ) = inner ℝ (z - z₀) (e (φ + π / 2)) - inner ℝ (pt z₀ φ x₀ 0 - z₀) (e (φ + π / 2)) := by
    rw [← inner_sub_left, sub_sub_sub_cancel_right]
  exact (h.trans (congrArg _ (lvl_pt z₀ φ x₀ 0))).trans (sub_zero _)

theorem mem_shift {z₀ : ℝ²} {φ x₀ l y₁ y₂ : ℝ} {z : ℝ²} : z ∈ slab (pt z₀ φ x₀ 0) φ l y₁ y₂ ↔ z ∈ win z₀ φ (x₀ - l) (x₀ + l) y₁ y₂ := by
  rw [mem_slab, pos_shift, lvl_shift, abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨by linarith, by linarith⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨by linarith, by linarith⟩, h3⟩

/-- **One window.** The rim over the run `(a + u, v)` costs at least `b` a side, up to its ends and the errors of `RimWindowPrice`, if no side of it is nearly parallel to a row. -/
theorem window_pay {b σ₀ C : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C) (hR : RW b σ₀ C) {κ ι σ m ζ θ : ℝ} {o : ℝ²} (hF : Flat H κ a N) (hκ : 0 < κ) (hκι : κ ≤ ι / 64)
    (hι : ι ≤ 1 / 200) (hN : 800 ≤ ι * N) (hσ : 0 ≤ σ) (hσ₀ : σ ≤ σ₀) (hm : 0 ≤ m) (hζ : 0 < ζ)
    (hfit : Fits (unitLattice θ o) A (H.band a N (ι / 32 * N) (2 * ι / 3 * N) ∩ H.ends a N) σ m) {u v : ℕ} (huv : u + v ≤ N)
    (hs : ∀ i, a + u ≤ i → i < a + u + v → ζ ≤ tiltDist (H.α i) θ) :
    b * (v - 2 * (κ * N + 11)) - b * (ι * N) - C * (1 / ζ + σ * N + m / (ι * N / 8) + ι * N / 8 + 1) ≤
      exIn H.tri (win (H.c a) (H.α a) (u + (κ * N + 11)) (u + v - (κ * N + 11)) (-(ι * N / 64)) (3 * (ι * N / 8))) := by
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hu0 : (0 : ℝ) ≤ u := u.cast_nonneg
  have huv' : (u : ℝ) + v ≤ N := by exact_mod_cast huv
  have hκN : κ * N ≤ ι * N / 64 := by nlinarith
  have hκN0 : 0 ≤ κ * N := by positivity
  have hιN : ι * N ≤ N / 200 := by nlinarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = v - 2 * (κ * N + 11) := ⟨_, rfl⟩
  have hE : 0 ≤ 1 / ζ + σ * N + m / (ι * N / 8) + ι * N / 8 + 1 := by positivity
  rw [← hℓ]
  rcases lt_or_ge ℓ (ι * N) with hlt | hge
  · refine le_trans ?_ (exIn_nonneg' H.adm _)
    linarith [mul_le_mul_of_nonneg_left hlt.le hb, mul_nonneg hC hE]
  have hdeep : ∀ z, u + κ * N + 1 ≤ E99Hoop.pos (H.c a) (H.α a) z → E99Hoop.pos (H.c a) (H.α a) z ≤ u + v - κ * N - 1 → ι * N / 64 ≤ lvl (H.c a) (H.α a) z →
      lvl (H.c a) (H.α a) z ≤ 3 * (ι * N / 8) + 10 →
      z ∈ H.band a N (lvl (H.c a) (H.α a) z - κ * N) (lvl (H.c a) (H.α a) z + κ * N) ∧ z ∈ H.ends a N := by
    intro z h1 h2 h3 h4
    have := hF.deep 0 N z (by omega) (by push_cast; linarith) (by push_cast; linarith) (by linarith) (by linarith)
    simpa using this
  have hx1 : (u + v / 2 : ℝ) - (ℓ / 2 + 10) = u + κ * N + 1 := by rw [hℓ]; ring
  have hx2 : (u + v / 2 : ℝ) + (ℓ / 2 + 10) = u + v - κ * N - 1 := by rw [hℓ]; ring
  have key := hR.up (isBareHoop_iff.2 ⟨_, _, H.hoop⟩) H.del H.adm (pt (H.c a) (H.α a) (u + v / 2) 0) (H.α a) ℓ (ι * N / 8) σ m ζ θ o (by linarith) (by linarith) (by linarith)
    hσ hσ₀ hm hζ ?_ ?_ ?_ ?_
  · refine le_trans ?_ (key.trans ?_)
    · have h1 : ℓ ≤ N := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hσ
      have h3 : C * (1 / ζ + σ * ℓ + m / (ι * N / 8) + ι * N / 8 + 1) ≤ C * (1 / ζ + σ * N + m / (ι * N / 8) + ι * N / 8 + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hC
      linarith [mul_nonneg hb (by linarith : 0 ≤ ι * N)]
    · refine exIn_mono' H.del H.adm fun z _ hz => ?_
      have h1 := mem_shift.1 hz
      rw [show (u + v / 2 : ℝ) - ℓ / 2 = u + (κ * N + 11) by rw [hℓ]; ring, show (u + v / 2 : ℝ) + ℓ / 2 = u + v - (κ * N + 11) by rw [hℓ]; ring,
        show ι * N / 8 / 8 = ι * N / 64 by ring] at h1
      exact h1
  · intro z hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_shift.1 hz
    exact (hdeep z (by linarith) (by linarith) (by linarith) h4).1.1
  · intro z hz hp
    rw [pos_shift, abs_le] at hp
    rw [lvl_shift]
    have := hF.above z hz (by linarith [hp.1]) (by linarith [hp.2])
    linarith
  · refine hfit.mono (fun z hz => ?_) le_rfl le_rfl
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_shift.1 hz
    obtain ⟨⟨k1, k2, k3, k4⟩, k5⟩ := hdeep z (by linarith) (by linarith) (by linarith) (by linarith)
    exact ⟨⟨k1, k2, by linarith, by linarith⟩, k5⟩
  · intro p hp β hq hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_shift.1 hz
    obtain ⟨i, i1, i2, i3⟩ := exists_side hF huv hp hq (by linarith) (by linarith) (by linarith) hκ.le
    rw [i3]
    exact hs i i1 i2

end Fl

end

end ShortRun

end E99Hoop
