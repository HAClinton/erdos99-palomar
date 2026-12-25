module

public import E99Hoop.Zigzag.Setup
public import E99Hoop.Exchange.DTile
public import E99Hoop.Exchange.MoveTile
public import E99Hoop.Cut.Separate
public import E99Hoop.Price.Window

@[expose] public section

/-!
# One copy of a window 1: a bad point lies in no cell of a low site (Lemma 6.4; Lean push HZIG)

`Q` is a cut of the window, `θ` the direction of the lattice that the copy meets on this side, `Q.θ - θ` a small angle. The motion `Gz = Blk.mo Q.o (Q.θ - θ) q` takes this lattice to the lattice
of the window; near the copy it is the shift by `δ n - v`, up to `ρ`, `n` the normal of the cut.

* `Far.tile`, `Far.low`, `Far.skew`, `Far.D_turn`: the cells across a direction far from the rows, for the lattice and for its small turns.
* `Side.key`: if `z` is bad for this side, `Gz z` lies in the cell of a site above the cut, and near `z - v + δ n`.

Used: `Exchange.tile_dT`, `Exchange.Mv.mo_mem_D`, `norm_mo_sub_le` (push HEXCH), `Cut.Above.one_le_dist` (push HCUT).
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Zigzag

namespace Cp

noncomputable section

theorem cross_sub_le {d : ℝ²} (hd : ‖d‖ = 1) (α x : ℝ) : |cross d (e (α + x)) - cross d (e α)| ≤ |x| := by
  have h1 : cross d (e (α + x)) - cross d (e α) = inner ℝ (J d) (rot x (e α) - e α) := by
    rw [rot_e, inner_sub_right, inner_J_left, inner_J_left]
  rw [h1]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_J, hd, one_mul]
  have h2 := norm_rot_sub_le x (e α)
  rwa [norm_e, mul_one] at h2

theorem far_turn {θ : ℝ} {d : ℝ²} (h : Far θ d) (Q : Cut) (hx : |Q.θ - θ| ≤ 1 / 40) (k : ℕ) :
    |cross d (e (Q.θ + k * (π / 3))) - cross d (e (θ + k * (π / 3)))| ≤ 1 / 40 := by
  have h1 := cross_sub_le h.1 (θ + k * (π / 3)) (Q.θ - θ)
  rw [show θ + k * (π / 3) + (Q.θ - θ) = Q.θ + k * (π / 3) by ring] at h1
  exact h1.trans hx

theorem far_skew {θ : ℝ} {d : ℝ²} (h : Far θ d) (Q : Cut) (hx : |Q.θ - θ| ≤ 1 / 40) : Q.Skew d := by
  refine ⟨h.1, fun k => ?_⟩
  have h1 := far_turn h Q hx k
  have h2 := h.2 k
  have h3 := abs_sub_abs_le_abs_sub (cross d (e (θ + k * (π / 3)))) (cross d (e (Q.θ + k * (π / 3))))
  rw [abs_sub_comm] at h3
  linarith

theorem far_tile {θ : ℝ} {d : ℝ²} (h : Far θ d) : Exchange.Tile θ (cellD θ d) := by
  refine Exchange.tile_dT θ d fun k h0 => ?_
  have h1 := h.2 k
  rw [h0, abs_zero] at h1
  norm_num at h1

/-- Two numbers of modulus at least 1/8, changed by at most 1/40, keep the sign of their product. -/
theorem mul_neg_iff_near {a b a' b' : ℝ} (ha : 1 / 8 ≤ |a|) (hb : 1 / 8 ≤ |b|) (h1 : |a' - a| ≤ 1 / 40) (h2 : |b' - b| ≤ 1 / 40) :
    a * b < 0 ↔ a' * b' < 0 := by
  rw [abs_le] at h1 h2
  rw [mul_neg_iff, mul_neg_iff]
  rcases le_abs.1 ha with ha | ha <;> rcases le_abs.1 hb with hb | hb
  · constructor <;> rintro (⟨h3, h4⟩ | ⟨h3, h4⟩) <;> exfalso <;> linarith
  · constructor <;> intro _ <;> left <;> constructor <;> linarith
  · constructor <;> intro _ <;> right <;> constructor <;> linarith
  · constructor <;> rintro (⟨h3, h4⟩ | ⟨h3, h4⟩) <;> exfalso <;> linarith

/-- The cells of the turned lattice across `d` are those across the turned `d`. -/
theorem far_D_turn {θ : ℝ} {d : ℝ²} (h : Far θ d) (Q : Cut) (hx : |Q.θ - θ| ≤ 1 / 40) (a : ℝ²) : Q.D (rot (Q.θ - θ) d) a ⊆ Q.D d a := by
  intro z hz
  obtain ⟨k, hk, hz⟩ := Cut.mem_D.1 hz
  refine Cut.mem_D.2 ⟨k, ?_, hz⟩
  have he : ∀ j : ℕ, cross (rot (Q.θ - θ) d) (e (Q.θ + j * (π / 3))) = cross d (e (θ + j * (π / 3))) := fun j => by
    have h1 := Exchange.DTile.cross_dir_rot θ (Q.θ - θ) d j
    rwa [show θ + (Q.θ - θ) = Q.θ by ring] at h1
  rw [Cut.mid_iff, he, he] at hk
  rw [Cut.mid_iff]
  exact (mul_neg_iff_near (h.2 k) (h.2 (k + 1)) (far_turn h Q hx k) (far_turn h Q hx (k + 1))).1 hk

/-- One side of a copy. `r` bounds the size of the window. -/
structure Side (Q : Cut) (θ : ℝ) (q v : ℝ²) (V : Finset ℝ²) (δ ρ r : ℝ) : Prop where
  z₀ : Q.z₀ = 0
  small : |Q.θ - θ| ≤ 1 / 40
  site : q ∈ latVec θ
  near : ∀ z : ℝ², ‖z - v‖ ≤ r → ‖Exchange.Blk.mo Q.o (Q.θ - θ) q z - z - (δ • e (Q.φ + π / 2) - v)‖ ≤ ρ
  above : ∀ w ∈ V, Q.Above w
  δ0 : 0 ≤ δ
  ρ2 : ρ ≤ 2
  room : (1 + Q.σ + ρ) ^ 2 ≤ 1 + δ ^ 2

theorem Side.mem_lat {Q : Cut} {θ : ℝ} {q v : ℝ²} {V : Finset ℝ²} {δ ρ r : ℝ} (h : Side Q θ q v V δ ρ r) {s : ℝ²} (hs : s ∈ unitLattice θ 0) :
    Exchange.Blk.mo Q.o (Q.θ - θ) q s ∈ Q.lat := by
  have h1 : s - q ∈ latVec θ := by
    have h2 := mem_unitLattice_iff_sub.1 hs
    rw [sub_zero] at h2
    exact sub_mem h2 h.site
  have h3 := Exchange.Blk.rot_mem_latVec (Q.θ - θ) h1
  rw [show θ + (Q.θ - θ) = Q.θ by ring] at h3
  rw [Exchange.Blk.mo, Cut.lat, mem_unitLattice_iff_sub, add_sub_cancel_left]
  exact h3

/-- **A bad point goes into the cell of a site above the cut.** -/
theorem Side.key {Q : Cut} {θ : ℝ} {q v : ℝ²} {V : Finset ℝ²} {δ ρ r : ℝ} (h : Side Q θ q v V δ ρ r) {d : ℝ²} (hd : Far θ d) {z : ℝ²} (hz : ‖z - v‖ + 1 ≤ r)
    {k : ℝ} (hk : Q.c + ρ ≤ -k)
    (hbad : ∀ s ∈ unitLattice θ 0, Q.lv (s - v) ≤ -k → (∀ w ∈ V, 1 ≤ dist s (w + v)) → z - s ∉ cellD θ d) :
    ∃ a ∈ Q.lat, Q.c < Q.lv a ∧ Exchange.Blk.mo Q.o (Q.θ - θ) q z ∈ Q.D d a := by
  obtain ⟨s, hs, hzs⟩ := (far_tile hd).cover 0 z
  have hzs1 : ‖z - s‖ ≤ 1 := (far_tile hd).small _ hzs
  have hsr : ‖s - v‖ ≤ r := by
    have h1 : s - v = (z - v) - (z - s) := by abel
    rw [h1]
    exact (norm_sub_le _ _).trans (by linarith)
  set a := Exchange.Blk.mo Q.o (Q.θ - θ) q s with ha
  have hn := h.near s hsr
  rw [← ha] at hn
  refine ⟨a, h.mem_lat hs, ?_, far_D_turn hd Q h.small a (Exchange.Mv.mo_mem_D Q hzs)⟩
  by_contra hlow
  rw [not_lt] at hlow
  have hn1 : ‖e (Q.φ + π / 2)‖ = 1 := norm_e _
  refine hbad s hs ?_ (fun w hw => ?_) hzs
  · -- the level of `s - v` is at most that of `a` plus `ρ`
    have h1 : Q.lv (s - v) - Q.lv a = -δ - inner ℝ (a - s - (δ • e (Q.φ + π / 2) - v)) (e (Q.φ + π / 2)) := by
      change lvl Q.z₀ Q.φ _ - lvl Q.z₀ Q.φ _ = _
      rw [lvl_sub]
      simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn1]
      ring
    have h2 := (abs_real_inner_le_norm (a - s - (δ • e (Q.φ + π / 2) - v)) (e (Q.φ + π / 2)))
    rw [hn1, mul_one] at h2
    have h3 := (abs_le.1 (h2.trans hn)).1
    have h4 := h.δ0
    linarith
  · rw [dist_comm]
    refine (h.above w hw).one_le_dist (a := a) (δ := δ) (ρ := ρ) (h.mem_lat hs) hlow h.δ0 h.ρ2 ?_ h.room
    rw [show a + v - s - δ • e (Q.φ + π / 2) = a - s - (δ • e (Q.φ + π / 2) - v) by abel]
    exact hn

end

end Cp

end Zigzag

end E99Hoop
