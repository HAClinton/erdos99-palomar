module

public import E99Hoop.Exchange.WindowSetup
public import E99Hoop.Exchange.BlockMove
public import E99Hoop.Cut.LowD
public import E99Hoop.Interfaces.WallFacts
public import E99Hoop.Wave.Turn

@[expose] public section

/-!
# The motion that lays the lattice of the hull on the lattice of a cut, and its tiles (Lean push HEXCH, helper H)

* `Mv.exists_slide`: at a good tilt a slide of bounded length along the line of the cut brings a site of the lattice of the cut near any given point (`slides_near` of
  `Wall/Slides.lean`, seen from the line).
* `Mv.mo_mem_D`: the motion `Blk.mo` with the turn `Q.θ - θ` takes the tile `dT θ d` at `y` to the tile `Q.D` at the image of `y`, across the turned direction.
* `Mv.volume_highD`: the tiles of the sites above the level of the cut meet `Q.lowD` in a null set.
* `Mv.norm_mo_sub_le`: how far the motion is from a shift.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Exchange

noncomputable section

namespace Mv

theorem rot_axis (φ s : ℝ) : rot φ (!₂[s, 0] : ℝ²) = s • e φ := by
  apply ext2 <;> simp [rot, mul_comm]

/-- **Slides along the line of a cut.** -/
theorem exists_slide {τ₀ : ℝ} (hτ : GoodTilt τ₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, 0 ≤ S ∧ ∃ η > 0, ∀ Q : Cut, tiltDist Q.θ (Q.φ + τ₀) ≤ η → ∀ a : ℝ², ∃ s : ℝ, 0 ≤ s ∧ s ≤ S ∧
      ∃ q ∈ Q.lat, ‖q - a + s • e Q.φ‖ ≤ ε := by
  obtain ⟨S, hS, η, hη, h⟩ := slides_near hτ hε
  refine ⟨S, hS, η, hη, fun Q hQ a => ?_⟩
  obtain ⟨x, k, hx, hxd⟩ := exists_offset Q.θ (Q.φ + τ₀)
  rw [hxd] at hQ
  obtain ⟨s, h0, h1, l, hl, h2⟩ := h (τ₀ + x) (by rwa [add_sub_cancel_left]) 0 (rot (-Q.φ) (a - Q.o))
  refine ⟨s, h0, by linarith, Q.o - rot Q.φ l, ?_, ?_⟩
  · have h3 := Blk.rot_mem_latVec Q.φ hl
    have h4 : latVec Q.θ = latVec (τ₀ + x + Q.φ) := by
      rw [hx, show Q.φ + τ₀ + x + k * (π / 3) = τ₀ + x + Q.φ + k * (π / 3) by ring, latVec_add_int_mul]
    rw [sub_eq_add_neg]
    refine add_mem_unitLattice (self_mem_unitLattice _ _) (neg_mem ?_)
    rwa [h4]
  · have h5 : Q.o - rot Q.φ l - a + s • e Q.φ = rot Q.φ (!₂[s, 0] - rot (-Q.φ) (a - Q.o) - l) := by
      rw [rot_sub, rot_sub, rot_rot_neg, rot_axis]
      abel
    rw [h5, norm_rot]
    exact h2

/-- The motion takes tiles to tiles. -/
theorem mo_mem_D (Q : Cut) {θ : ℝ} {d c q y z : ℝ²} (h : z - y ∈ dT θ d) :
    Blk.mo q (Q.θ - θ) c z ∈ Q.D (rot (Q.θ - θ) d) (Blk.mo q (Q.θ - θ) c y) := by
  obtain ⟨k, hk, hz⟩ := h
  have he : ∀ j : ℕ, e (Q.θ + j * (π / 3)) = rot (Q.θ - θ) (e (θ + j * (π / 3))) := fun j => by
    rw [rot_e]
    congr 1
    ring
  refine ⟨k, ?_, ?_⟩
  · rw [he, he, cross_rot, cross_rot]
    exact hk
  · set b := Blk.mo q (Q.θ - θ) c y with hb
    have h1 : Blk.mo q (Q.θ - θ) c z = b + rot (Q.θ - θ) (z - y) := by
      rw [← Blk.mo_sub q (Q.θ - θ) c z y, hb]
      abel
    rw [h1]
    set T := convexHull ℝ {b, nbr Q.θ b k, nbr Q.θ b (k + 1)} with hT
    have hconv : Convex ℝ {x : ℝ² | b + rot (Q.θ - θ) x ∈ T} := by
      intro x hx x' hx' s t hs ht hst
      have h2 := convex_convexHull ℝ {b, nbr Q.θ b k, nbr Q.θ b (k + 1)} hx hx' hs ht hst
      have h3 : b + rot (Q.θ - θ) (s • x + t • x') = s • (b + rot (Q.θ - θ) x) + t • (b + rot (Q.θ - θ) x') := by
        have h4 : b = s • b + t • b := by rw [← add_smul, hst, one_smul]
        rw [rot_add, rot_smul, rot_smul, smul_add, smul_add]
        nth_rewrite 1 [h4]
        abel
      change b + rot (Q.θ - θ) (s • x + t • x') ∈ T
      rw [h3]
      exact h2
    have hmem : ({0, nbr θ 0 k, nbr θ 0 (k + 1)} : Set ℝ²) ⊆ {x : ℝ² | b + rot (Q.θ - θ) x ∈ T} := by
      have h0 : rot (Q.θ - θ) (0 : ℝ²) = 0 := map_zero (Blk.rotL (Q.θ - θ))
      rintro x (rfl | rfl | rfl)
      · change b + rot (Q.θ - θ) 0 ∈ T
        rw [h0, add_zero]
        exact subset_convexHull ℝ _ (by simp)
      · change b + rot (Q.θ - θ) (nbr θ 0 k) ∈ T
        rw [nbr, zero_add, ← he]
        exact subset_convexHull ℝ _ (by simp [nbr])
      · change b + rot (Q.θ - θ) (nbr θ 0 (k + 1)) ∈ T
        rw [nbr, zero_add, ← he]
        exact subset_convexHull ℝ _ (by simp [nbr])
    exact convexHull_min hmem hconv hz

theorem norm_le_of_mem_dT {θ : ℝ} {d z : ℝ²} (h : z ∈ dT θ d) : ‖z‖ ≤ 1 := by
  have h1 := Cut.dist_le_of_mem_D h
  rwa [dist_zero_right] at h1

/-- Where the tiles of the sites above the level of the cut meet the low tiles. -/
def highD (Q : Cut) (d : ℝ²) : Set ℝ² := ⋃ a ∈ {a ∈ Q.lat | Q.c < Q.lv a}, Q.D d a ∩ Q.lowD d

theorem volume_highD (Q : Cut) (d : ℝ²) : volume (highD Q d) = 0 := by
  have hc := countable_unitLattice Q.θ Q.o
  refine (measure_biUnion_null_iff (hc.mono (show {a ∈ Q.lat | Q.c < Q.lv a} ⊆ Q.lat from fun _ h => h.1))).2 fun a ha => ?_
  have h1 : Q.D d a ∩ Q.lowD d ⊆ ⋃ b ∈ {b ∈ Q.lat | Q.lv b ≤ Q.c}, Q.D d a ∩ Q.D d b := by
    rintro z ⟨h1, h2⟩
    obtain ⟨b, hb, h3⟩ := Set.mem_iUnion₂.1 h2
    exact Set.mem_biUnion hb ⟨h1, h3⟩
  refine measure_mono_null h1 ((measure_biUnion_null_iff (hc.mono (show {b ∈ Q.lat | Q.lv b ≤ Q.c} ⊆ Q.lat from fun _ h => h.1))).2 fun b hb => ?_)
  exact Cut.aedisjoint_D ha.1 hb.1 fun h => absurd ha.2 (not_lt.2 (h ▸ hb.2))

/-- The motion is near the shift that it is at `c`. -/
theorem norm_mo_sub_le (q : ℝ²) (β : ℝ) (c z u : ℝ²) : ‖Blk.mo q β c z - z - u‖ ≤ ‖q - c - u‖ + |β| * ‖z - c‖ := by
  have h1 : Blk.mo q β c z - z - u = (q - c - u) + (rot β (z - c) - (z - c)) := by
    rw [Blk.mo]
    abel
  rw [h1]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_rot_sub_le _ _))

end Mv

end

end Exchange

end E99Hoop
