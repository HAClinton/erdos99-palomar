module

public import E99Hoop.Cut.Good

@[expose] public section

/-!
# The cut 3: the top path (Lean push HCUT, helper PATH)

Pure lattice geometry, no point set. The *top sites* of a lattice for the level `c` are the sites `a` of level at most `c` for which
`a + u₃` has level more than `c`; `u₃` is the unit vector of the lattice that points up most steeply (`u₁ = e θ'` with
`θ' - φ` in `[0, 60°)`, `u₂ = e (θ' - 60°)`, `u₃ = e (θ' + 60°) = u₁ - u₂`).

- `exists_topLine`: the top sites form a two-sided sequence `Z : ℤ → ℝ²` with steps `u₁` or `u₂`. Every oriented unit edge of the
  lattice with both ends of level at most `c` and with the third corner on its left above `c` is a step of it.
- `Cut.exists_topPath`: **the top path of the column exists**, has at most `2ℓ` steps, and has every such edge with both ends in the column.
- `Cut.TopPath.right`: the third corner on the right of a step has level less than `c`.
- `Cut.TopPath.injOn`: the path meets no site twice.
- `Cut.TopPath.end_to_end`: the path runs from its first to its last site by `ℓ` in the direction of the line, up to 4.
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop

noncomputable section

/- ### Levels and positions along unit vectors -/

theorem lvl_add_e (z₀ : ℝ²) (φ : ℝ) (z : ℝ²) (α : ℝ) : lvl z₀ φ (z + e α) = lvl z₀ φ z + Real.sin (α - φ) := by
  rw [lvl_add, inner_e_e, ← Real.cos_sub_pi_div_two]
  congr 2
  ring

theorem pos_add_e (z₀ : ℝ²) (φ : ℝ) (z : ℝ²) (α : ℝ) : pos z₀ φ (z + e α) = pos z₀ φ z + Real.cos (α - φ) := by
  rw [pos_add, inner_e_e]

theorem lvl_add_smul_e (z₀ : ℝ²) (φ : ℝ) (z : ℝ²) (r α : ℝ) :
    lvl z₀ φ (z + r • e α) = lvl z₀ φ z + r * Real.sin (α - φ) := by
  rw [lvl_add, real_inner_smul_left, inner_e_e, ← Real.cos_sub_pi_div_two]
  congr 3
  ring

/-- `u₁ - u₃ = u₂`. -/
theorem e_sub_e_add (θ : ℝ) : e θ - e (θ + π / 3) = e (θ - π / 3) := by
  have h := e_add_two_pi_div_three (θ - π / 3)
  rw [sub_add_cancel] at h
  rw [h, sub_sub_cancel]

/-- The two rows of a rhombus: `rot 60° + rot (-60°) = 1`. -/
theorem rot_add_rot_neg (v : ℝ²) : rot (π / 3) v + rot (-(π / 3)) v = v := by
  rw [rot, rot, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three]
  module

/- ### The signs of the levels of the six unit vectors -/

/-- For a tilt `t` in `[0, 60°)`. -/
theorem sin_facts {t : ℝ} (h0 : 0 ≤ t) (h1 : t < π / 3) :
    0 ≤ Real.sin t ∧ 0 < Real.sin (t + π / 3) ∧ 0 < Real.sin (t + 2 * (π / 3)) ∧
      Real.sin (t + π / 3) = Real.sin t + Real.sin (t + 2 * (π / 3)) := by
  have hπ := Real.pi_pos
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith), Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith), ?_⟩
  have h2 : Real.sin (t + 2 * (π / 3)) = Real.sin (π / 3 - t) := by
    rw [← Real.sin_pi_sub]
    congr 1
    ring
  rw [h2, Real.sin_add, Real.sin_sub, Real.cos_pi_div_three]
  ring

theorem cos_facts {t : ℝ} (h0 : 0 ≤ t) (h1 : t < π / 3) :
    1 / 2 ≤ Real.cos t ∧ 1 / 2 ≤ Real.cos (t - π / 3) := by
  have hπ := Real.pi_pos
  rw [← Real.cos_pi_div_three]
  constructor
  · exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h1.le
  · rw [← Real.cos_neg (t - π / 3)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

/- ### The two-sided path -/

/-- **The top sites form a path.** -/
theorem exists_topLine (θ φ c : ℝ) (o z₀ : ℝ²) : ∃ Z : ℤ → ℝ²,
    (∀ j, Z j ∈ unitLattice θ o) ∧ (∀ j, dist (Z j) (Z (j + 1)) = 1) ∧ (∀ j, c - 1 < lvl z₀ φ (Z j) ∧ lvl z₀ φ (Z j) ≤ c) ∧
    (∀ j, 1 / 2 ≤ pos z₀ φ (Z (j + 1)) - pos z₀ φ (Z j) ∧ pos z₀ φ (Z (j + 1)) - pos z₀ φ (Z j) ≤ 1) ∧
    (∀ j, c < lvl z₀ φ (Z j + rot (π / 3) (Z (j + 1) - Z j))) ∧
    ∀ a ∈ unitLattice θ o, ∀ b ∈ unitLattice θ o, dist a b = 1 → lvl z₀ φ a ≤ c → lvl z₀ φ b ≤ c →
      c < lvl z₀ φ (a + rot (π / 3) (b - a)) → ∃ j, Z j = a ∧ Z (j + 1) = b := by
  obtain ⟨k, ⟨hk0, hk1⟩, -⟩ := existsUnique_add_zsmul_mem_Ico (show (0 : ℝ) < π / 3 by positivity) (θ - φ) 0
  rw [← unitLattice_add_int_mul θ o k]
  rw [zsmul_eq_mul] at hk0 hk1
  generalize hθ : θ + k * (π / 3) = ψ
  have ht0 : 0 ≤ ψ - φ := by linarith
  have ht1 : ψ - φ < π / 3 := by linarith
  clear hθ hk0 hk1
  obtain ⟨s0, s1, s2, s3⟩ := sin_facts ht0 ht1
  obtain ⟨c0, c1⟩ := cos_facts ht0 ht1
  have r1 : ψ + π / 3 - φ = ψ - φ + π / 3 := by ring
  have r2 : ψ - π / 3 - φ = ψ - φ - π / 3 := by ring
  set S0 := Real.sin (ψ - φ) with hS0
  set S1 := Real.sin (ψ - φ + π / 3) with hS1
  -- the site with the coordinates `j`, `n`, and its level
  set A : ℤ → ℤ → ℝ² := fun j n => o + ((j : ℝ) • e ψ + (n : ℝ) • e (ψ + π / 3)) with hA
  have hAl : ∀ j n, lvl z₀ φ (A j n) = lvl z₀ φ o + j * S0 + n * S1 := by
    intro j n
    simp only [hA]
    rw [← add_assoc, lvl_add_smul_e, lvl_add_smul_e, r1]
  have hu3 : ∀ z, lvl z₀ φ (z + e (ψ + π / 3)) = lvl z₀ φ z + S1 := fun z => by rw [lvl_add_e, r1]
  have hu1 : ∀ z, lvl z₀ φ (z + e ψ) = lvl z₀ φ z + S0 := fun z => lvl_add_e _ _ _ _
  -- the top site of line `j`
  set N : ℤ → ℤ := fun j => ⌊(c - lvl z₀ φ o - j * S0) / S1⌋ with hN
  have hN1 : ∀ j, (N j : ℝ) * S1 ≤ c - lvl z₀ φ o - j * S0 := fun j => (le_div_iff₀ s1).1 (Int.floor_le _)
  have hN2 : ∀ j, c - lvl z₀ φ o - j * S0 < (N j + 1) * S1 := fun j => (div_lt_iff₀ s1).1 (Int.lt_floor_add_one _)
  have hlow : ∀ j, lvl z₀ φ (A j (N j)) ≤ c := fun j => by rw [hAl]; linarith [hN1 j]
  have hhigh : ∀ j, c < lvl z₀ φ (A j (N j)) + S1 := fun j => by rw [hAl]; linarith [hN2 j]
  have huniq : ∀ j n, lvl z₀ φ (A j n) ≤ c → c < lvl z₀ φ (A j n) + S1 → n = N j := by
    intro j n h1 h2
    rw [hAl] at h1 h2
    symm
    rw [hN]
    refine Int.floor_eq_iff.2 ⟨(le_div_iff₀ s1).2 (by linarith), (div_lt_iff₀ s1).2 (by linarith)⟩
  -- the steps
  have hstep : ∀ j, (A (j + 1) (N (j + 1)) = A j (N j) + e ψ ∧ lvl z₀ φ (A j (N j) + e ψ) ≤ c) ∨
      (A (j + 1) (N (j + 1)) = A j (N j) + e (ψ - π / 3) ∧ c < lvl z₀ φ (A j (N j) + e ψ)) := by
    intro j
    have k1 : A (j + 1) (N j) = A j (N j) + e ψ := by
      simp only [hA]
      push_cast
      module
    have k2 : A (j + 1) (N j - 1) = A j (N j) + e (ψ - π / 3) := by
      rw [← e_sub_e_add]
      simp only [hA]
      push_cast
      module
    rcases le_or_gt (lvl z₀ φ (A j (N j) + e ψ)) c with h | h
    · refine Or.inl ⟨?_, h⟩
      rw [← huniq (j + 1) (N j) (by rw [k1]; exact h) (by rw [k1, hu1]; linarith [hhigh j]), k1]
    · refine Or.inr ⟨?_, h⟩
      have k3 : lvl z₀ φ (A (j + 1) (N j - 1)) + S1 = lvl z₀ φ (A j (N j) + e ψ) := by
        rw [← k1, hAl, hAl]
        push_cast
        ring
      have k4 : lvl z₀ φ (A (j + 1) (N j - 1)) = lvl z₀ φ (A j (N j)) + (S0 - S1) := by
        rw [hAl, hAl]
        push_cast
        ring
      rw [← huniq (j + 1) (N j - 1) (by rw [k4]; linarith [hlow j]) (by rw [k3]; exact h), k2]
  have hS1le : S1 ≤ 1 := Real.sin_le_one _
  refine ⟨fun j => A j (N j), fun j => ⟨j, N j, rfl⟩, ?_, fun j => ⟨by linarith [hhigh j], hlow j⟩, ?_, ?_, ?_⟩
  · intro j
    dsimp only
    rcases hstep j with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h, dist_self_add_right, norm_e]
  · intro j
    dsimp only
    rcases hstep j with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h, pos_add_e, add_sub_cancel_left]
    · exact ⟨c0, Real.cos_le_one _⟩
    · rw [r2]
      exact ⟨c1, Real.cos_le_one _⟩
  · intro j
    dsimp only
    rcases hstep j with ⟨h, -⟩ | ⟨h, h'⟩ <;> rw [h, add_sub_cancel_left, rot_e]
    · rw [hu3]
      exact hhigh j
    · rw [sub_add_cancel]
      exact h'
  · intro a ha b hb hab hac hbc hap
    have hv := sub_mem_latVec hb ha
    have hn : ‖b - a‖ = 1 := by rw [← dist_eq_norm, dist_comm, hab]
    obtain ⟨n, hn6, hn⟩ := exists_e_of_mem_latVec hv hn
    have hb' : b = a + e (ψ + n * (π / 3)) := by rw [← hn, add_sub_cancel]
    rw [hn, rot_e, lvl_add_e] at hap
    rw [hb', lvl_add_e] at hbc
    -- `a` is a top site
    have htop : c < lvl z₀ φ a + S1 → ∃ j, A j (N j) = a := by
      intro h
      obtain ⟨j, i, hji⟩ := ha
      have hji' : a = A j i := hji
      refine ⟨j, ?_⟩
      rw [← huniq j i (by rw [← hji']; exact hac) (by rw [← hji']; exact h), ← hji']
    have p3 : Real.sin (ψ - φ + π) = -S0 := Real.sin_add_pi _
    have p4 : Real.sin (ψ - φ + π / 3 + π) = -S1 := Real.sin_add_pi _
    have p5 : Real.sin (ψ - φ + 2 * (π / 3) + π) = -Real.sin (ψ - φ + 2 * (π / 3)) := Real.sin_add_pi _
    interval_cases n
    · rw [show ψ + ((0 : ℕ) : ℝ) * (π / 3) + π / 3 - φ = ψ - φ + π / 3 by push_cast; ring] at hap
      obtain ⟨j, hj⟩ := htop hap
      have hb0 : b = a + e ψ := by rw [hb']; congr 2; push_cast; ring
      rw [show ψ + ((0 : ℕ) : ℝ) * (π / 3) - φ = ψ - φ by push_cast; ring] at hbc
      refine ⟨j, hj, ?_⟩
      dsimp only
      rcases hstep j with ⟨h, -⟩ | ⟨-, h⟩
      · rw [h, hj, hb0]
      · rw [hj, hu1] at h
        linarith
    · exfalso
      rw [show ψ + ((1 : ℕ) : ℝ) * (π / 3) + π / 3 - φ = ψ - φ + 2 * (π / 3) by push_cast; ring] at hap
      rw [show ψ + ((1 : ℕ) : ℝ) * (π / 3) - φ = ψ - φ + π / 3 by push_cast; ring] at hbc
      linarith
    · exfalso
      rw [show ψ + ((2 : ℕ) : ℝ) * (π / 3) + π / 3 - φ = ψ - φ + π by push_cast; ring] at hap
      linarith
    · exfalso
      rw [show ψ + ((3 : ℕ) : ℝ) * (π / 3) + π / 3 - φ = ψ - φ + π / 3 + π by push_cast; ring] at hap
      linarith
    · exfalso
      rw [show ψ + ((4 : ℕ) : ℝ) * (π / 3) + π / 3 - φ = ψ - φ + 2 * (π / 3) + π by push_cast; ring] at hap
      linarith
    · rw [show ψ + ((5 : ℕ) : ℝ) * (π / 3) + π / 3 - φ = ψ - φ + 2 * π by push_cast; ring, Real.sin_add_two_pi] at hap
      obtain ⟨j, hj⟩ := htop (by linarith)
      have hb5 : b = a + e (ψ - π / 3) := by
        rw [hb', ← e_add_two_pi (ψ - π / 3)]
        congr 2
        push_cast
        ring
      refine ⟨j, hj, ?_⟩
      dsimp only
      rcases hstep j with ⟨-, h⟩ | ⟨h, -⟩
      · rw [hj, hu1] at h
        linarith
      · rw [h, hj, hb5]

/- ### The part in the column -/

/-- A sequence with steps in `[1/2, 1]` has a first member `≥ -r` and a last one `≤ r`. -/
theorem exists_window {P : ℤ → ℝ} (hP : ∀ j, 1 / 2 ≤ P (j + 1) - P j ∧ P (j + 1) - P j ≤ 1) {r : ℝ} (hr : 1 / 2 ≤ r) :
    ∃ (i : ℤ) (m : ℕ), (-r ≤ P i ∧ P i < -r + 1) ∧ (r - 1 < P (i + m) ∧ P (i + m) ≤ r) ∧ ∀ j, -r ≤ P j → P j ≤ r → i ≤ j ∧ j ≤ i + m := by
  have hgrow : ∀ (i : ℤ) (n : ℕ), (n : ℝ) / 2 ≤ P (i + n) - P i := by
    intro i n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := (hP (i + n)).1
      push_cast
      rw [← add_assoc]
      linarith
  have hgrow' : ∀ i j : ℤ, i ≤ j → ((j : ℝ) - i) / 2 ≤ P j - P i := by
    intro i j hij
    obtain ⟨n, rfl⟩ := Int.le.dest hij
    have := hgrow i n
    push_cast
    linarith
  have hmono : ∀ i j : ℤ, P i < P j → i < j := by
    intro i j h
    by_contra hij
    have h1 := hgrow' j i (not_lt.1 hij)
    have h2 : (j : ℝ) ≤ i := by exact_mod_cast not_lt.1 hij
    linarith
  -- both kinds of members exist
  have hup : ∀ x : ℝ, ∃ j, x ≤ P j := by
    intro x
    obtain ⟨n, hn⟩ := exists_nat_ge (2 * (x - P 0))
    refine ⟨0 + n, ?_⟩
    linarith [hgrow 0 n]
  have hdown : ∀ x : ℝ, ∃ j, P j < x := by
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * (P 0 - x))
    refine ⟨-n, ?_⟩
    have h := hgrow (-n) n
    rw [neg_add_cancel] at h
    linarith
  obtain ⟨i, hi, himin⟩ : ∃ i, -r ≤ P i ∧ ∀ j, -r ≤ P j → i ≤ j := by
    obtain ⟨b, hb⟩ := hdown (-r)
    exact Int.exists_least_of_bdd ⟨b, fun j hj => (hmono b j (by linarith)).le⟩ (hup (-r))
  obtain ⟨k, hk, hkmax⟩ : ∃ k, P k ≤ r ∧ ∀ j, P j ≤ r → j ≤ k := by
    obtain ⟨b, hb⟩ := hup (r + 1)
    obtain ⟨j, hj⟩ := hdown r
    exact Int.exists_greatest_of_bdd ⟨b, fun j hj => (hmono j b (by linarith)).le⟩ ⟨j, hj.le⟩
  have hi1 : P i < -r + 1 := by
    by_contra h
    have h1 := (hP (i - 1)).2
    rw [sub_add_cancel] at h1
    have := himin (i - 1) (by linarith)
    linarith
  have hk1 : r - 1 < P k := by
    by_contra h
    have := hkmax (k + 1) (by linarith [(hP k).2])
    linarith
  obtain ⟨m, hm⟩ := Int.le.dest (hkmax i (by linarith))
  refine ⟨i, m, ⟨hi, hi1⟩, ?_, fun j h1 h2 => ⟨himin j h1, ?_⟩⟩
  · rw [hm]
    exact ⟨hk1, hk⟩
  · rw [hm]
    exact hkmax j h2

namespace Cut

/-- Positions grow by at least 1/2 at each step. -/
theorem TopPath.grow {Q : Cut} {z : ℕ → ℝ²} {m : ℕ} (h : Q.TopPath z m) {i : ℕ} :
    ∀ n : ℕ, i + n ≤ m → (n : ℝ) / 2 ≤ Q.ps (z (i + n)) - Q.ps (z i) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 := h.forth (i + n) (by omega)
    rw [← add_assoc]
    push_cast
    linarith

/-- **The top path of the column exists,** has at most `2ℓ` steps, and has every cut edge of the column. -/
theorem exists_topPath (Q : Cut) (hℓ : 1 ≤ Q.ℓ) : ∃ (z : ℕ → ℝ²) (m : ℕ), Q.TopPath z m ∧ (m : ℝ) ≤ 2 * Q.ℓ ∧
    ∀ a ∈ Q.lat, ∀ b ∈ Q.lat, dist a b = 1 → Q.lv a ≤ Q.c → Q.lv b ≤ Q.c → Q.c < Q.lv (a + rot (π / 3) (b - a)) →
      |Q.ps a| ≤ Q.ℓ / 2 → |Q.ps b| ≤ Q.ℓ / 2 → ∃ j < m, z j = a ∧ z (j + 1) = b := by
  obtain ⟨Z, h1, h2, h3, h4, h5, h6⟩ := exists_topLine Q.θ Q.φ Q.c Q.o Q.z₀
  obtain ⟨i, m, hi, hm, hw⟩ := exists_window (P := fun j => Q.ps (Z j)) h4 (r := Q.ℓ / 2) (by linarith)
  have hs : ∀ j : ℕ, i + ((j + 1 : ℕ) : ℤ) = i + j + 1 := fun j => by push_cast; ring
  have hT : Q.TopPath (fun j => Z (i + j)) m :=
    { site := fun j _ => h1 _
      step := fun j _ => by
        rw [hs]
        exact h2 _
      level := fun j _ => h3 _
      forth := fun j _ => by
        rw [hs]
        exact (h4 _).1
      apex := fun j _ => by
        rw [hs]
        exact h5 _
      first := by simpa using hi
      last := hm }
  refine ⟨_, m, hT, ?_, ?_⟩
  · have h := hT.grow (i := 0) m (by omega)
    rw [zero_add] at h
    linarith [hT.first.1, hT.last.2]
  · intro a ha b hb hab hac hbc hap hpa hpb
    obtain ⟨j, rfl, rfl⟩ := h6 a ha b hb hab hac hbc hap
    obtain ⟨n, hn⟩ := Int.le.dest (hw j (abs_le.1 hpa).1 (abs_le.1 hpa).2).1
    have h7 := (hw (j + 1) (abs_le.1 hpb).1 (abs_le.1 hpb).2).2
    refine ⟨n, by omega, ?_, ?_⟩
    · rw [hn]
    · rw [hs, hn]

/-- The third corner on the right of a step lies below the line. -/
theorem TopPath.right {Q : Cut} {z : ℕ → ℝ²} {m : ℕ} (h : Q.TopPath z m) {j : ℕ} (hj : j < m) :
    Q.lv (z j + rot (-(π / 3)) (z (j + 1) - z j)) < Q.c := by
  have h1 := h.apex j hj
  have h2 := (h.level j hj.le).2
  have h3 := (h.level (j + 1) hj).2
  have h4 := lvl_add Q.z₀ Q.φ (z j) (z (j + 1) - z j)
  rw [add_sub_cancel] at h4
  have h5 := congrArg (fun v => inner ℝ v (e (Q.φ + π / 2))) (rot_add_rot_neg (z (j + 1) - z j))
  simp only [inner_add_left] at h5
  simp only [Cut.lv] at h1 h2 h3 ⊢
  rw [lvl_add] at h1 ⊢
  linarith

/-- The path meets no site twice. -/
theorem TopPath.injOn {Q : Cut} {z : ℕ → ℝ²} {m : ℕ} (h : Q.TopPath z m) : Set.InjOn z (Set.Iic m) := by
  have key : ∀ i j : ℕ, i < j → j ≤ m → z i ≠ z j := by
    intro i j hij hj he
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have h1 := h.grow (i := i) (n + 1) (by omega)
    rw [← add_assoc, ← he, sub_self] at h1
    push_cast at h1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  intro i hi j hj he
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd he (key i j h1 hj)
  · exact h1
  · exact absurd he.symm (key j i h1 hi)

/-- The path runs through the column from end to end. -/
theorem TopPath.end_to_end {Q : Cut} {z : ℕ → ℝ²} {m : ℕ} (h : Q.TopPath z m) : ‖z m - z 0 - Q.ℓ • e Q.φ‖ ≤ 4 := by
  have h1 := dist_sq_pos_lvl Q.z₀ Q.φ (z m) (z 0 + Q.ℓ • e Q.φ)
  have h2 : pos Q.z₀ Q.φ (z 0 + Q.ℓ • e Q.φ) = Q.ps (z 0) + Q.ℓ := by
    rw [pos_add, real_inner_smul_left, inner_e_e, sub_self, Real.cos_zero, mul_one]
  have h3 : lvl Q.z₀ Q.φ (z 0 + Q.ℓ • e Q.φ) = Q.lv (z 0) := by
    rw [lvl_add_smul_e, sub_self, Real.sin_zero, mul_zero, add_zero]
  rw [h2, h3, dist_eq_norm, ← sub_sub] at h1
  obtain ⟨a1, a2⟩ := h.first
  obtain ⟨b1, b2⟩ := h.last
  obtain ⟨c1, c2⟩ := h.level 0 (Nat.zero_le _)
  obtain ⟨d1, d2⟩ := h.level m le_rfl
  have k1 : (Q.ps (z m) - (Q.ps (z 0) + Q.ℓ)) ^ 2 ≤ 2 ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have k2 : (Q.lv (z m) - Q.lv (z 0)) ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith) (by linarith)
  refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
  linarith

end Cut

end

end E99Hoop
