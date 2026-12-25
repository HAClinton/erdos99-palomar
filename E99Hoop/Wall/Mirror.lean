module

public import E99Hoop.Wall.Statements

@[expose] public section

/-!
# `w` is even: the mirror image of a wall (Lemma 4.2; Lean push HWALL, helper G)

`mir p = (-p 0, p 1)` carries the walls at tilt `τ` to the walls at tilt `-τ`, with the same stretch costs. A stretch `[s, s + N)` goes to `(-s - N, -s]`; as only
finitely many points count, a small shift makes it half-open on the right side again, so no error term is needed.
Everything is in `E99Hoop.WallMir`: `Interfaces/WEven.lean` has facts of the same names.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

noncomputable section

namespace WallMir

/-- The mirror image in the vertical axis. -/
def mir (p : ℝ²) : ℝ² := !₂[-p 0, p 1]

@[simp] theorem mir_zero_coord (p : ℝ²) : mir p 0 = -p 0 := rfl
@[simp] theorem mir_one_coord (p : ℝ²) : mir p 1 = p 1 := rfl

@[simp] theorem mir_mir (p : ℝ²) : mir (mir p) = p := ext2 (by simp) (by simp)

theorem mir_sub (p q : ℝ²) : mir (p - q) = mir p - mir q := ext2 (by simp; ring) (by simp)

theorem mir_add (p q : ℝ²) : mir (p + q) = mir p + mir q := ext2 (by simp; ring) (by simp)

theorem mir_smul (c : ℝ) (p : ℝ²) : mir (c • p) = c • mir p := ext2 (by simp) (by simp)

theorem dist_mir (p q : ℝ²) : dist (mir p) (mir q) = dist p q := by
  have h : dist (mir p) (mir q) ^ 2 = dist p q ^ 2 := by
    rw [dist_sq_eq, dist_sq_eq]
    simp only [mir_zero_coord, mir_one_coord]
    ring
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 h

theorem mir_e (α : ℝ) : mir (e α) = e (π - α) :=
  ext2 (by simp [Real.cos_pi_sub]) (by simp [Real.sin_pi_sub])

theorem mir_mem_latVec {τ : ℝ} {v : ℝ²} (h : v ∈ latVec τ) : mir v ∈ latVec (-τ) := by
  obtain ⟨a, b, rfl⟩ := mem_latVec.1 h
  have h1 : mir (e τ) ∈ latVec (-τ) := by
    have := e_mem_latVec (-τ) 3
    rw [mir_e]
    convert this using 2
    push_cast
    ring
  have h2 : mir (e (τ + π / 3)) ∈ latVec (-τ) := by
    have := e_mem_latVec (-τ) 2
    rw [mir_e]
    convert this using 2
    push_cast
    ring
  have h3 := (latVec (-τ)).add_mem ((latVec (-τ)).zsmul_mem h1 a) ((latVec (-τ)).zsmul_mem h2 b)
  rw [mir_add, mir_smul, mir_smul]
  simpa only [Int.cast_smul_eq_zsmul] using h3

theorem mir_mem_unitLattice {τ : ℝ} {o p : ℝ²} : mir p ∈ unitLattice (-τ) (mir o) ↔ p ∈ unitLattice τ o := by
  rw [mem_unitLattice_iff_sub, mem_unitLattice_iff_sub, ← mir_sub]
  refine ⟨fun h => ?_, mir_mem_latVec⟩
  have := mir_mem_latVec h
  rwa [mir_mir, neg_neg] at this

/-- The mirror image of a wall is a wall at the opposite tilt. -/
theorem isWall_mir {τ : ℝ} {o : ℝ²} {X : Set ℝ²} {T : ℝ} (h : IsWallBelow (unitLattice τ o) X T) :
    IsWallBelow (unitLattice (-τ) (mir o)) {p | mir p ∈ X} T := by
  refine ⟨fun p hp q hq hne => ?_, fun p hp => h.2.1 (mir p) hp, fun p hp => ?_⟩
  · rw [← dist_mir]
    exact h.1 _ hp _ hq fun h' => hne (by rw [← mir_mir p, h', mir_mir])
  · rw [Set.mem_ofPred_eq, h.2.2 (mir p) hp, ← mir_mem_unitLattice, mir_mir]

/-- To the right of `c` a finite set keeps some distance from `c`. -/
theorem exists_gap {F : Set ℝ} (hF : F.Finite) (c : ℝ) : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ x ∈ F, c < x → c + ε ≤ x := by
  rw [Filter.eventually_all_finite hF]
  intro x _
  by_cases h : c < x
  · have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε < x - c :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
    filter_upwards [h1] with ε hε _
    linarith
  · exact Filter.Eventually.of_forall fun ε h' => absurd h' h

/-- A stretch of the mirror image costs the same as the stretch it comes from. -/
theorem exists_stretch_mir {X : Set ℝ²} (hs : Sep X) (hy : ∀ p ∈ X, p 1 ≤ 0) (T K s N : ℝ) :
    ∃ s', stretchCost {p | mir p ∈ X} T K s' N = stretchCost X T K s N := by
  have hs' : Sep {p | mir p ∈ X} := by
    intro p hp q hq hne
    rw [← dist_mir]
    exact hs _ hp _ hq fun h' => hne (by rw [← mir_mir p, h', mir_mir])
  have hfin := ((strip_finite hs' (fun p hp => hy (mir p) hp) (-s - N) (N + 1) (T + K)).image fun p : ℝ² => p 0)
  have e3 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  have e4 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε < 1 := nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one' ℝ))
  obtain ⟨ε, ⟨h1, h2⟩, h3, h4⟩ := (((exists_gap hfin (-s - N)).and (exists_gap hfin (-s))).and (e3.and e4)).exists
  refine ⟨-s - N + ε, ?_⟩
  have key : strip {p | mir p ∈ X} (-s - N + ε) N (T + K) = mir '' strip X s N (T + K) := by
    ext q
    constructor
    · rintro ⟨hq, a, b, c⟩
      refine ⟨mir q, ⟨hq, ?_, ?_, c⟩, mir_mir q⟩
      · rw [mir_zero_coord]
        by_contra h
        have := h2 (q 0) ⟨q, ⟨hq, by linarith, by linarith, c⟩, rfl⟩ (by linarith)
        linarith
      · rw [mir_zero_coord]
        linarith
    · rintro ⟨p, ⟨hp, a, b, c⟩, rfl⟩
      have hp' : mir (mir p) ∈ X := by rwa [mir_mir]
      refine ⟨hp', ?_, ?_, c⟩
      · exact h1 (mir p 0) ⟨mir p, ⟨hp', by rw [mir_zero_coord]; linarith, by rw [mir_zero_coord]; linarith, c⟩, rfl⟩
          (by rw [mir_zero_coord]; linarith)
      · rw [mir_zero_coord]
        linarith
  rw [stretchCost, stretchCost, key, finsum_mem_image fun p _ q _ h => by rw [← mir_mir p, h, mir_mir]]
  simp only [mir_one_coord]

/-- The costs of the walls at tilt `τ` are costs at tilt `-τ`. -/
theorem wallCosts_subset_neg (τ : ℝ) : wallCosts τ ⊆ wallCosts (-τ) := by
  rintro c ⟨o, X, h⟩
  refine ⟨mir o, {p | mir p ∈ X}, fun δ hδ M => ?_⟩
  obtain ⟨T, K, s, N, h1, h2, h3, h4, h5, h6, h7⟩ := h δ hδ M
  obtain ⟨s', hs'⟩ := exists_stretch_mir h6.1 h6.2.1 T K s N
  exact ⟨T, K, s', N, h1, h2, h3, h4, h5, isWall_mir h6, hs'.trans_le h7⟩

theorem wallCosts_neg (τ : ℝ) : wallCosts (-τ) = wallCosts τ :=
  (by simpa using wallCosts_subset_neg (-τ) : wallCosts (-τ) ⊆ wallCosts τ).antisymm (wallCosts_subset_neg τ)

/-- **`w` is even** (Lemma 4.2). -/
theorem w_neg (τ : ℝ) : w (-τ) = w τ := by rw [w, w, wallCosts_neg]

end WallMir

end

end E99Hoop
