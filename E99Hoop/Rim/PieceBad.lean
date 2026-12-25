module

public import E99Hoop.Rim.Parts
public import E99Hoop.Exchange.DTile
public import E99Hoop.Exchange.BlockMove
public import E99Hoop.Cut.CountAbove
public import E99Hoop.Cut.Separate

@[expose] public section

/-!
# The bad area of a piece above a cut (Lean push HFLAT, helper B)

A cut `Q` stands under a flat run of the rim; the points above it, read in the frame `F` of the run (positions along the run, levels under its line), are the piece that
`WallOfPieces` lays again and again. This file bounds the area `pieceBad` of one copy.

* `Pb.F`, `Pb.Fi`: the frame and the way back.
* `Pb.tile`: the cells `Q.D d` of the lattice of the cut, turned back, are a tile for the lattice of the wall.
* `Pb.exists_lay`: **the slides.** At a good tilt one length `S` serves all near tilts: in every stretch of length `S` there is a slide `s` and a motion that takes the lattice of the wall
  onto the lattice of the cut and that, over the slid piece, is the way back from the frame, up to a lift by `δ` and a small error.
* `Pb.pieceBad_subset`: the motion takes the bad area into the cells of the sites above the cut (`Pb.upD`), since a point above the cut is at distance ≥ 1 from every low site, lifted.
* `Pb.upD_le`: these cells have, up to the ends and a thin strip at the top, the area of the hull above the cut without the cells of the low sites.
* `Pb.pieceBad_le`: both together.

Used: `slides_near` (`Wall/Slides.lean`, push HWALL), `Blk.mo` (`Exchange/BlockMove.lean`), `dT`, `tile_of_skew`, `mem_D_iff` (`Exchange/DTile.lean`), `Tile.rot` (`Exchange/Tile.lean`; push HEXCH),
`Cut.Above.one_le_dist`, `room_six` (`Cut/Separate.lean`), `Cut.aedisjoint_D` (`Cut/LowD.lean`), `rect_area` (`Cut/CountAbove.lean`; push HCUT).
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Rim

noncomputable section

namespace Pb

open Exchange Exchange.Blk Exchange.DTile

/- ### The frame -/

theorem rot_comb (φ : ℝ) (u : ℝ²) : rot φ u = u 0 • e φ + u 1 • e (φ + π / 2) := by
  apply ext2
  · simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, e_zero_coord, Real.cos_add_pi_div_two]
    ring
  · simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_one_coord, e_one_coord, Real.sin_add_pi_div_two]
    ring

theorem rot_rot (φ κ : ℝ) (u : ℝ²) : rot φ (rot κ u) = rot (φ + κ) u := by
  apply ext2
  · simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord, Real.cos_add, Real.sin_add]
    ring
  · simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord, Real.cos_add, Real.sin_add]
    ring

theorem inner_AA (φ : ℝ) : (inner ℝ (e φ) (e φ) : ℝ) = 1 := by rw [inner_e_e, sub_self, Real.cos_zero]

theorem inner_BB (φ : ℝ) : (inner ℝ (e (φ + π / 2)) (e (φ + π / 2)) : ℝ) = 1 := inner_AA _

theorem inner_AB (φ : ℝ) : (inner ℝ (e φ) (e (φ + π / 2)) : ℝ) = 0 := by
  rw [inner_e_e, sub_add_cancel_left, Real.cos_neg, Real.cos_pi_div_two]

theorem inner_BA (φ : ℝ) : (inner ℝ (e (φ + π / 2)) (e φ) : ℝ) = 0 := by
  rw [inner_e_e, add_sub_cancel_left, Real.cos_pi_div_two]

variable (z₀ : ℝ²) (φ ℓ η : ℝ)

/-- The frame of a run of length `ℓ`: positions from its left end, levels from `η` over the line. -/
def F (z : ℝ²) : ℝ² := !₂[pos z₀ φ z + ℓ / 2, lvl z₀ φ z - η]

/-- The way back from the frame. -/
def Fi (u : ℝ²) : ℝ² := z₀ + ((u 0 - ℓ / 2) • e φ + (u 1 + η) • e (φ + π / 2))

theorem F_zero (z : ℝ²) : F z₀ φ ℓ η z 0 = pos z₀ φ z + ℓ / 2 := rfl

theorem F_one (z : ℝ²) : F z₀ φ ℓ η z 1 = lvl z₀ φ z - η := rfl

theorem pos_Fi (u : ℝ²) : pos z₀ φ (Fi z₀ φ ℓ η u) = u 0 - ℓ / 2 := by
  rw [pos, Fi, add_sub_cancel_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_AA, inner_BA]
  ring

theorem lvl_Fi (u : ℝ²) : lvl z₀ φ (Fi z₀ φ ℓ η u) = u 1 + η := by
  rw [lvl, Fi, add_sub_cancel_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_AB, inner_BB]
  ring

theorem dist_F (p q : ℝ²) : dist (F z₀ φ ℓ η p) (F z₀ φ ℓ η q) = dist p q := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, dist_sq_pos_lvl z₀ φ p q, F_zero, F_zero, F_one, F_one]
  ring

theorem F_injective : Function.Injective (F z₀ φ ℓ η) := fun p q h => by
  rw [← dist_eq_zero, ← dist_F z₀ φ ℓ η, h, dist_self]

theorem F_Fi (u : ℝ²) : F z₀ φ ℓ η (Fi z₀ φ ℓ η u) = u := by
  apply ext2
  · rw [F_zero, pos_Fi]
    ring
  · rw [F_one, lvl_Fi]
    ring

/-- A slide in the frame is a shift along the run. -/
theorem F_add (p : ℝ²) (s : ℝ) : F z₀ φ ℓ η (p + s • e φ) = F z₀ φ ℓ η p + !₂[s, 0] := by
  apply ext2
  · rw [F_zero, pos_add, real_inner_smul_left, inner_AA, PiLp.add_apply, F_zero]
    simp
    ring
  · rw [F_one, lvl_add, real_inner_smul_left, inner_AB, PiLp.add_apply, F_one]
    simp

theorem Fi_sub (y c : ℝ²) : Fi z₀ φ ℓ η y = Fi z₀ φ ℓ η c + rot φ (y - c) := by
  rw [rot_comb, Fi, Fi, PiLp.sub_apply, PiLp.sub_apply]
  module

variable {z₀ φ ℓ η}

/-- Position and level of a point that is nearly the lifted and slid image of `y`. -/
theorem coords {G y : ℝ²} {s δ ρ : ℝ} (h : ‖G + s • e φ - Fi z₀ φ ℓ η y - δ • e (φ + π / 2)‖ ≤ ρ) :
    |lvl z₀ φ G - (y 1 + η + δ)| ≤ ρ ∧ |pos z₀ φ G - (y 0 - ℓ / 2 - s)| ≤ ρ := by
  set v := G + s • e φ - Fi z₀ φ ℓ η y - δ • e (φ + π / 2) with hv
  have e1 : G = Fi z₀ φ ℓ η y + (v + δ • e (φ + π / 2) - s • e φ) := by
    rw [hv]
    abel
  constructor
  · have h1 : lvl z₀ φ G - (y 1 + η + δ) = inner ℝ v (e (φ + π / 2)) := by
      rw [e1, lvl_add, lvl_Fi, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_AB, inner_BB]
      ring
    rw [h1]
    have h2 := abs_real_inner_le_norm v (e (φ + π / 2))
    rw [norm_e, mul_one] at h2
    exact h2.trans h
  · have h1 : pos z₀ φ G - (y 0 - ℓ / 2 - s) = inner ℝ v (e φ) := by
      rw [e1, pos_add, pos_Fi, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_AA, inner_BA]
      ring
    rw [h1]
    have h2 := abs_real_inner_le_norm v (e φ)
    rw [norm_e, mul_one] at h2
    exact h2.trans h

/- ### The tile -/

/-- **The tile**: the cells of the lattice of the cut, turned back to the lattice of the wall. -/
theorem tile {θ τ ψ : ℝ} {k : ℤ} {d : ℝ²} (hθ : θ = τ + ψ + k * (π / 3)) (hd : (⟨θ, 0, 0, 0, 0, 0, 0⟩ : Cut).Skew d) :
    Tile τ (rot (-ψ) '' dT θ d) := by
  have h1 := ((tile_of_skew hd).rot (-ψ)).add_int_mul (-k)
  have h2 : θ + -ψ + ((-k : ℤ) : ℝ) * (π / 3) = τ := by
    rw [hθ]
    push_cast
    ring
  rwa [h2] at h1

/- ### The slides -/

/-- **The slides.** `S` and `r` depend on `τ₀` and `η` only. The motion `mo g (φ + κ) c₀` takes the lattice of the wall into the lattice of the cut. -/
theorem exists_lay {τ₀ η : ℝ} (hτ₀ : GoodTilt τ₀) (hη : 0 < η) : ∃ S : ℝ, 0 ≤ S ∧ ∃ r > 0, ∀ (θ φ κ τ : ℝ) (k : ℤ),
    θ = τ + (φ + κ) + k * (π / 3) → |τ + κ - τ₀| ≤ r → ∀ (z₀ o o' c₁ : ℝ²) (ℓ δ t₀ : ℝ), ∃ (s : ℝ) (g c₀ : ℝ²), t₀ ≤ s ∧ s ≤ t₀ + S ∧ ‖c₀ - c₁‖ ≤ 2 ∧
      (∀ x ∈ unitLattice τ o', mo g (φ + κ) c₀ x ∈ unitLattice θ o) ∧
      ∀ y, ‖mo g (φ + κ) c₀ y + s • e φ - Fi z₀ φ ℓ η y - δ • e (φ + π / 2)‖ ≤ η + |κ| * ‖y - c₀‖ := by
  obtain ⟨S, hS, r, hr, h⟩ := slides_near hτ₀ hη
  refine ⟨S, hS, r, hr, fun θ φ κ τ k hθ hκ z₀ o o' c₁ ℓ δ t₀ => ?_⟩
  obtain ⟨l₀, hl₀, hc⟩ := Slides.exists_near τ (o' - c₁)
  set c₀ := o' + l₀ with hc₀
  obtain ⟨s, h0, h1, l, hl, h2⟩ := h (τ + κ) hκ t₀ (rot (-φ) (Fi z₀ φ ℓ η c₀ - o) + !₂[0, δ])
  have hl' : rot φ l ∈ latVec θ := by
    have h3 := Blk.rot_mem_latVec φ hl
    rw [hθ, latVec_add_int_mul, show τ + (φ + κ) = τ + κ + φ by ring]
    exact h3
  have hg : o - rot φ l ∈ unitLattice θ o := by
    rw [mem_unitLattice_iff_sub, sub_sub_cancel_left]
    exact neg_mem hl'
  refine ⟨s, o - rot φ l, c₀, h0, h1, ?_, fun x hx => ?_, fun y => ?_⟩
  · rwa [show c₀ - c₁ = o' - c₁ + l₀ by rw [hc₀]; abel]
  · refine add_mem_unitLattice hg ?_
    have h3 : x - c₀ ∈ latVec τ := by
      rw [show x - c₀ = x - o' - l₀ by rw [hc₀]; abel]
      exact sub_mem (mem_unitLattice_iff_sub.1 hx) hl₀
    rw [hθ, latVec_add_int_mul]
    exact Blk.rot_mem_latVec _ h3
  · have a1 : rot φ !₂[s, 0] = s • e φ := by
      rw [rot_comb]
      simp
    have a2 : rot φ !₂[0, δ] = δ • e (φ + π / 2) := by
      rw [rot_comb]
      simp
    have e1 : mo (o - rot φ l) (φ + κ) c₀ y + s • e φ - Fi z₀ φ ℓ η y - δ • e (φ + π / 2) =
        rot φ (!₂[s, 0] - (rot (-φ) (Fi z₀ φ ℓ η c₀ - o) + !₂[0, δ]) - l) + rot φ (rot κ (y - c₀) - (y - c₀)) := by
      rw [E99Hoop.rot_sub φ, E99Hoop.rot_sub φ, E99Hoop.rot_sub φ, E99Hoop.rot_add φ, rot_rot_neg, rot_rot, a1, a2, mo, Fi_sub z₀ φ ℓ η y c₀]
      abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_rot, norm_rot]
    exact add_le_add h2 (norm_rot_sub_le _ _)

/- ### The bad area -/

/-- The cells of the sites above the cut, over the column (4 more at each end) and below level `9√η`. -/
def upD (Q : Cut) (d : ℝ²) (η : ℝ) : Set ℝ² :=
  {z | (∃ a ∈ Q.lat, Q.c < Q.lv a ∧ z ∈ Q.D d a) ∧ |Q.ps z| ≤ Q.ℓ / 2 + 4 ∧ Q.lv z ≤ 9 * √η}

theorem sqrt_facts {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 1024) : 0 < √η ∧ 32 * η ≤ √η ∧ √η ≤ 1 / 32 ∧ √η ^ 2 = η := by
  have h2 := Real.sqrt_pos.2 h0
  have h3 := Real.sq_sqrt h0.le
  have h4 : √η ≤ 1 / 32 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
    linarith
  exact ⟨h2, by nlinarith, h4, h3⟩

/-- **The motion takes the bad area into the cells of the sites above the cut.** -/
theorem pieceBad_subset {Q : Cut} {d : ℝ²} {τ κ η T s : ℝ} {o' g c₀ : ℝ²} {V₀ : Finset ℝ²} {V : Finset ℝ²} (hσ0 : 0 ≤ Q.σ) (hσ : Q.σ ≤ η) (hη0 : 0 < η)
    (hη : η ≤ 1 / 1024) (hc : Q.c ≤ -1) (hlat : ∀ x ∈ unitLattice τ o', mo g (Q.φ + κ) c₀ x ∈ Q.lat)
    (herr : ∀ y : ℝ², s - 4 ≤ y 0 → y 0 ≤ s + Q.ℓ + 4 → -(T + 4) ≤ y 1 → y 1 ≤ 1 →
      ‖mo g (Q.φ + κ) c₀ y + s • e Q.φ - Fi Q.z₀ Q.φ Q.ℓ η y - (8 * √η) • e (Q.φ + π / 2)‖ ≤ 22 * η)
    (hV : ∀ p ∈ V, ∃ q ∈ V₀, p = F Q.z₀ Q.φ Q.ℓ η q) (hV₀ : ∀ q ∈ V₀, Q.Above q) :
    pieceBad τ o' (rot (-(Q.φ + κ)) '' dT Q.θ d) V Q.ℓ T s ⊆ mo g (Q.φ + κ) c₀ ⁻¹' upD Q d η := by
  obtain ⟨r0, r1, r2, r3⟩ := sqrt_facts hη0 hη
  rintro z ⟨⟨h1, h2⟩, ⟨h3, h4⟩, x, hx, hzx, hcase⟩
  set G := mo g (Q.φ + κ) c₀ with hG
  have hD : G z ∈ Q.D d (G x) := by
    rw [mem_D_iff, hG, mo_sub]
    rwa [mem_rot_image, neg_neg] at hzx
  have hd1 : ‖z - x‖ ≤ 1 := by
    have h5 := Cut.dist_le_of_mem_D hD
    rwa [dist_eq_norm, hG, mo_sub, norm_rot] at h5
  have k0 := abs_le.1 ((Slides.abs_coord_le (z - x) 0).trans hd1)
  have k1 := abs_le.1 ((Slides.abs_coord_le (z - x) 1).trans hd1)
  rw [PiLp.sub_apply] at k0 k1
  have hex := herr x (by linarith [k0.2]) (by linarith [k0.1]) (by linarith [k1.2]) (by linarith [k1.1])
  have hez := herr z (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨cx1, -⟩ := coords hex
  obtain ⟨cz1, cz0⟩ := coords hez
  have cx1 := abs_le.1 cx1
  have cz1 := abs_le.1 cz1
  have cz0 := abs_le.1 cz0
  refine ⟨⟨G x, hlat x hx, ?_, hD⟩, ?_, ?_⟩
  · rcases hcase with h | ⟨p, hp, hxp⟩
    · change Q.c < lvl Q.z₀ Q.φ (G x)
      linarith [cx1.1]
    · by_contra hlow
      obtain ⟨q, hq, rfl⟩ := hV p hp
      have h5 := (hV₀ q hq).one_le_dist (v := s • e Q.φ) (δ := 8 * √η) (ρ := 22 * η) (y := Fi Q.z₀ Q.φ Q.ℓ η x) (hlat x hx) (not_lt.1 hlow) (by positivity)
        (by linarith) hex (room_six hσ0 hσ hη (by rw [mul_pow, r3]; norm_num))
      rw [← dist_F Q.z₀ Q.φ Q.ℓ η, F_Fi, F_add, dist_comm] at h5
      linarith
  · change |pos Q.z₀ Q.φ (G z)| ≤ Q.ℓ / 2 + 4
    exact abs_le.2 ⟨by linarith [cz0.1], by linarith [cz0.2]⟩
  · change lvl Q.z₀ Q.φ (G z) ≤ _
    linarith [cz1.2]

/-- Cells of high sites and cells of low sites overlap in area 0. -/
theorem upD_null (Q : Cut) (d : ℝ²) (η : ℝ) : volume (upD Q d η ∩ Q.lowD d) = 0 := by
  have hsub : upD Q d η ∩ Q.lowD d ⊆ ⋃ a ∈ Q.lat, ⋃ b ∈ {b ∈ Q.lat | b ≠ a}, Q.D d a ∩ Q.D d b := by
    rintro z ⟨⟨⟨a, ha, hac, hza⟩, -⟩, hz⟩
    obtain ⟨b, ⟨hb, hbc⟩, hzb⟩ := Set.mem_iUnion₂.1 hz
    refine Set.mem_biUnion ha (Set.mem_biUnion (show b ∈ {b ∈ Q.lat | b ≠ a} from ⟨hb, ?_⟩) ⟨hza, hzb⟩)
    rintro rfl
    exact absurd hac (not_lt.2 hbc)
  refine measure_mono_null hsub ?_
  have hct := countable_unitLattice Q.θ Q.o
  rw [measure_biUnion_null_iff hct]
  intro a ha
  rw [measure_biUnion_null_iff (hct.mono (show {b ∈ Q.lat | b ≠ a} ⊆ Q.lat from fun _ h => h.1))]
  rintro b ⟨hb, hba⟩
  exact Cut.aedisjoint_D ha hb hba.symm

/-- **The area of the cells of the high sites.** -/
theorem upD_le {Q : Cut} {Y : Finset ℝ²} {d : ℝ²} {η ca : ℝ} (hℓ : 1 ≤ Q.ℓ) (hη0 : 0 < η) (hη : η ≤ 1 / 1024) (hca : ca + 20 ≤ Q.c) (hc : Q.c ≤ -1)
    (hin : slab Q.z₀ Q.φ (Q.ℓ / 2 + 10) ca (-η) ⊆ hull Y) :
    volume (upD Q d η) ≠ ⊤ ∧ volume.real (upD Q d η) ≤
      volume.real ({z ∈ hull Y | |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z} \ Q.lowD d) + (8 * (-ca + 2) + 10 * √η * Q.ℓ) := by
  obtain ⟨r0, r1, r2, r3⟩ := sqrt_facts hη0 hη
  set M := {z ∈ hull Y | |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z} \ Q.lowD d with hM
  set E₁ := {z | (Q.ℓ / 2 ≤ pos Q.z₀ Q.φ z ∧ pos Q.z₀ Q.φ z ≤ Q.ℓ / 2 + 4) ∧ ca ≤ lvl Q.z₀ Q.φ z ∧ lvl Q.z₀ Q.φ z ≤ 1} with hE₁
  set E₂ := {z | (-(Q.ℓ / 2 + 4) ≤ pos Q.z₀ Q.φ z ∧ pos Q.z₀ Q.φ z ≤ -(Q.ℓ / 2)) ∧ ca ≤ lvl Q.z₀ Q.φ z ∧ lvl Q.z₀ Q.φ z ≤ 1} with hE₂
  set E₃ := {z | (-(Q.ℓ / 2) ≤ pos Q.z₀ Q.φ z ∧ pos Q.z₀ Q.φ z ≤ Q.ℓ / 2) ∧ -η ≤ lvl Q.z₀ Q.φ z ∧ lvl Q.z₀ Q.φ z ≤ 9 * √η} with hE₃
  have v1 : volume E₁ = ENNReal.ofReal ((1 - ca) * (Q.ℓ / 2 + 4 - Q.ℓ / 2)) := rect_area _ _ (by linarith) (by linarith)
  have v2 : volume E₂ = ENNReal.ofReal ((1 - ca) * (-(Q.ℓ / 2) - -(Q.ℓ / 2 + 4))) := rect_area _ _ (by linarith) (by linarith)
  have v3 : volume E₃ = ENNReal.ofReal ((9 * √η - -η) * (Q.ℓ / 2 - -(Q.ℓ / 2))) := rect_area _ _ (by linarith) (by linarith)
  have f1 : volume E₁ ≠ ⊤ := by rw [v1]; exact ENNReal.ofReal_ne_top
  have f2 : volume E₂ ≠ ⊤ := by rw [v2]; exact ENNReal.ofReal_ne_top
  have f3 : volume E₃ ≠ ⊤ := by rw [v3]; exact ENNReal.ofReal_ne_top
  have fM : volume M ≠ ⊤ := ne_top_of_le_ne_top (volume_hull_ne_top Y) (measure_mono fun z hz => hz.1.1)
  have w1 : volume.real E₁ = (1 - ca) * 4 := by
    rw [measureReal_def, v1, ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by linarith))]
    ring
  have w2 : volume.real E₂ = (1 - ca) * 4 := by
    rw [measureReal_def, v2, ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by linarith))]
    ring
  have w3 : volume.real E₃ = (9 * √η + η) * Q.ℓ := by
    rw [measureReal_def, v3, ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by linarith))]
    ring
  have f4 : volume (E₁ ∪ (E₂ ∪ E₃)) ≠ ⊤ := measure_union_ne_top f1 (measure_union_ne_top f2 f3)
  have f5 : volume (M ∪ (E₁ ∪ (E₂ ∪ E₃))) ≠ ⊤ := measure_union_ne_top fM f4
  have f6 : volume (upD Q d η ∩ Q.lowD d) ≠ ⊤ := by rw [upD_null]; exact ENNReal.zero_ne_top
  have hsub : upD Q d η ⊆ (upD Q d η ∩ Q.lowD d) ∪ (M ∪ (E₁ ∪ (E₂ ∪ E₃))) := by
    intro z hz
    by_cases hzL : z ∈ Q.lowD d
    · exact Or.inl ⟨hz, hzL⟩
    obtain ⟨⟨a, -, hac, hza⟩, h1, h2⟩ := hz
    have h1 := abs_le.1 h1
    have h3 := (abs_le.1 (abs_lvl_sub_le Q.z₀ Q.φ z a)).1
    have h4 := Cut.dist_le_of_mem_D hza
    have h5 : Q.c - 1 ≤ lvl Q.z₀ Q.φ z := by
      change Q.c < lvl Q.z₀ Q.φ a at hac
      linarith
    have h6 : lvl Q.z₀ Q.φ z ≤ 9 * √η := h2
    refine Or.inr ?_
    rcases le_or_gt (Q.ℓ / 2) (pos Q.z₀ Q.φ z) with k1 | k1
    · exact Or.inr (Or.inl ⟨⟨k1, h1.2⟩, by linarith, by linarith⟩)
    rcases le_or_gt (pos Q.z₀ Q.φ z) (-(Q.ℓ / 2)) with k2 | k2
    · exact Or.inr (Or.inr (Or.inl ⟨⟨h1.1, k2⟩, by linarith, by linarith⟩))
    rcases le_or_gt (-η) (lvl Q.z₀ Q.φ z) with k3 | k3
    · exact Or.inr (Or.inr (Or.inr ⟨⟨k2.le, k1.le⟩, k3, h6⟩))
    · refine Or.inl ⟨⟨hin (mem_slab.2 ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, k3.le⟩), abs_le.2 ⟨k2.le, k1.le⟩, ?_⟩, hzL⟩
      change Q.c - 10 ≤ lvl Q.z₀ Q.φ z
      linarith
  refine ⟨ne_top_of_le_ne_top (measure_union_ne_top f6 f5) (measure_mono hsub), ?_⟩
  have a0 := measureReal_mono (μ := volume) hsub (measure_union_ne_top f6 f5)
  have a1 := measureReal_union_le (μ := volume) (upD Q d η ∩ Q.lowD d) (M ∪ (E₁ ∪ (E₂ ∪ E₃)))
  have a2 := measureReal_union_le (μ := volume) M (E₁ ∪ (E₂ ∪ E₃))
  have a3 := measureReal_union_le (μ := volume) E₁ (E₂ ∪ E₃)
  have a4 := measureReal_union_le (μ := volume) E₂ E₃
  have a5 : volume.real (upD Q d η ∩ Q.lowD d) = 0 := by rw [measureReal_def, upD_null, ENNReal.toReal_zero]
  rw [a5] at a1
  rw [w1] at a3
  rw [w2, w3] at a4
  have a6 : (9 * √η + η) * Q.ℓ ≤ 10 * √η * Q.ℓ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith

/-- **The bad area of a piece above a cut**, for one slide. -/
theorem pieceBad_le {Q : Cut} {Y : Finset ℝ²} {d : ℝ²} {τ κ η T s ca : ℝ} {o' g c₀ : ℝ²} {V₀ V : Finset ℝ²} (hℓ : 1 ≤ Q.ℓ) (hσ0 : 0 ≤ Q.σ) (hσ : Q.σ ≤ η)
    (hη0 : 0 < η) (hη : η ≤ 1 / 1024) (hca : ca + 20 ≤ Q.c) (hc : Q.c ≤ -1) (hin : slab Q.z₀ Q.φ (Q.ℓ / 2 + 10) ca (-η) ⊆ hull Y)
    (hlat : ∀ x ∈ unitLattice τ o', mo g (Q.φ + κ) c₀ x ∈ Q.lat)
    (herr : ∀ y : ℝ², s - 4 ≤ y 0 → y 0 ≤ s + Q.ℓ + 4 → -(T + 4) ≤ y 1 → y 1 ≤ 1 →
      ‖mo g (Q.φ + κ) c₀ y + s • e Q.φ - Fi Q.z₀ Q.φ Q.ℓ η y - (8 * √η) • e (Q.φ + π / 2)‖ ≤ 22 * η)
    (hV : ∀ p ∈ V, ∃ q ∈ V₀, p = F Q.z₀ Q.φ Q.ℓ η q) (hV₀ : ∀ q ∈ V₀, Q.Above q) :
    volume.real (pieceBad τ o' (rot (-(Q.φ + κ)) '' dT Q.θ d) V Q.ℓ T s) ≤
      volume.real ({z ∈ hull Y | |Q.ps z| ≤ Q.ℓ / 2 ∧ Q.c - 10 ≤ Q.lv z} \ Q.lowD d) + (8 * (-ca + 2) + 10 * √η * Q.ℓ) := by
  obtain ⟨h1, h2⟩ := upD_le (d := d) hℓ hη0 hη hca hc hin
  refine le_trans ?_ h2
  have h3 := measureReal_mono (μ := volume) (pieceBad_subset (d := d) hσ0 hσ hη0 hη hc hlat herr hV hV₀) (by rwa [vol_mo_preimage])
  rwa [measureReal_def, measureReal_def, vol_mo_preimage] at h3

end Pb

end

end Rim

end E99Hoop
