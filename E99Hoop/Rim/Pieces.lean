module

public import E99Hoop.Rim.Parts
public import E99Hoop.Exchange.FiniteWallLat
public import E99Hoop.Wall.Packing
public import E99Hoop.Wall.RepeatTools
public import E99Hoop.Wall.Bare

@[expose] public section

/-!
# A wall from one piece laid again and again (Lean push HFLAT, helper A)

`wallOfPieces : WallOfPieces` (`Rim/Parts.lean`), with the constant 7. One finite piece `V` of length `N` and depth `T` is laid in every period of length
`N + S + 8` under the line `y = 0`, each time slid by at most `S` so that its bad area is at most `β`; of the one lattice `unitLattice τ 0` the sites with `y ≤ 0` at distance ≥ 1 from
all laid points stay. The result `Pc.wall` is a wall (`Pc.isWall`). Its points are counted by areas:
* `Pc.mean_le`: the mean of the ramp over a tile is at most its value at the site, and `1/K` more near a kink;
* `Pc.W_le`: below the line and over `M` periods, what the tiles of the sites that stay leave free has area at most `M (β + S + 2)`: it lies in the bad areas of the pieces, or at depth ≤ 1
  between two of them;
* `Pc.ramp_le_sum`: so the area under the ramp is paid for by the sites that stay, up to that area;
* `Pc.cost_le`: the cost of `M` periods; `Pc.w_le`: the bound for `w τ`, with `K → ∞`.
The tilt need not be good, and no ends of the stretch need care but for the sites within 1 of them.

Used: tiles over a ramp (`Exchange/FiniteWallLat.lean`, push HEXCH); `costLE_of_stretches`, `card_rect_le`, `Rep.rampSum`, `wallPacking`, `w_le_sqrt3_div_four` (`Wall/`, push HWALL).
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop

namespace Rim

noncomputable section

namespace Pc

/- ### The wall -/

/-- The points of all copies of the piece. -/
def copies (V : Finset ℝ²) (s : ℕ → ℝ) : Set ℝ² := {q | ∃ j : ℕ, ∃ p ∈ V, q = p + !₂[s j, 0]}

/-- The sites that stay. -/
def kept (τ : ℝ) (V : Finset ℝ²) (s : ℕ → ℝ) : Set ℝ² := {x | x ∈ unitLattice τ 0 ∧ x 1 ≤ 0 ∧ ∀ q ∈ copies V s, 1 ≤ dist x q}

/-- The new wall. -/
def wall (τ : ℝ) (V : Finset ℝ²) (s : ℕ → ℝ) : Set ℝ² := copies V s ∪ kept τ V s

/-- A piece of length `N` and depth `T`, and slides that put its copy `j` into the period `j` of length `N + S + 8`, at distance ≥ 4 from the ends of the period. -/
structure Laid (V : Finset ℝ²) (N T S : ℝ) (s : ℕ → ℝ) : Prop where
  sep : Sep (V : Set ℝ²)
  hN : 1 ≤ N
  hT : 0 ≤ T
  hS : 0 ≤ S
  box : ∀ p ∈ V, (0 ≤ p 0 ∧ p 0 ≤ N) ∧ -T ≤ p 1 ∧ p 1 ≤ 0
  lo : ∀ j : ℕ, j * (N + S + 8) + 4 ≤ s j
  hi : ∀ j : ℕ, s j ≤ j * (N + S + 8) + 4 + S

theorem add_zero_coord (p : ℝ²) (t : ℝ) : (p + !₂[t, 0]) 0 = p 0 + t := by simp

theorem add_one_coord (p : ℝ²) (t : ℝ) : (p + !₂[t, 0]) 1 = p 1 := by simp

variable {V : Finset ℝ²} {N T S : ℝ} {s : ℕ → ℝ} {τ : ℝ}

theorem coord_dist (p q : ℝ²) : |p 0 - q 0| ≤ dist p q ∧ |p 1 - q 1| ≤ dist p q := by
  have h := LatK.abs_coord_le (p - q)
  rw [PiLp.sub_apply, PiLp.sub_apply, ← dist_eq_norm] at h
  exact h

/-- Copies in different periods are far from each other. -/
theorem Laid.apart (h : Laid V N T S s) {i j : ℕ} (hij : i < j) {p q : ℝ²} (hp : p ∈ V) (hq : q ∈ V) : 1 ≤ dist (p + !₂[s i, 0]) (q + !₂[s j, 0]) := by
  have h1 := (coord_dist (p + !₂[s i, 0]) (q + !₂[s j, 0])).1
  rw [add_zero_coord, add_zero_coord] at h1
  have h2 := (abs_le.1 h1).1
  have h3 := (h.box p hp).1.2
  have h4 := (h.box q hq).1.1
  have h5 := h.hi i
  have h6 := h.lo j
  have h7 : ((i : ℝ) + 1) * (N + S + 8) ≤ j * (N + S + 8) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by linarith [h.hN, h.hS])
  linarith

theorem Laid.sep_copies (h : Laid V N T S s) : Sep (copies V s) := by
  rintro _ ⟨i, p, hp, rfl⟩ _ ⟨j, q, hq, rfl⟩ hne
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h.apart hij hp hq
  · rw [dist_add_right]
    exact h.sep p hp q hq fun h1 => hne (by rw [h1])
  · rw [dist_comm]
    exact h.apart hij hq hp

theorem Laid.copies_one (h : Laid V N T S s) {q : ℝ²} (hq : q ∈ copies V s) : -T ≤ q 1 ∧ q 1 ≤ 0 := by
  obtain ⟨j, p, hp, rfl⟩ := hq
  rw [add_one_coord]
  exact (h.box p hp).2

/-- **The new set is a wall** over the lattice, of skin depth `T + 2`. -/
theorem Laid.isWall (h : Laid V N T S s) (τ : ℝ) : IsWallBelow (unitLattice τ 0) (wall τ V s) (T + 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro p (hp | hp) q (hq | hq) hne
    · exact h.sep_copies p hp q hq hne
    · rw [dist_comm]
      exact hq.2.2 p hp
    · exact hp.2.2 q hq
    · exact sep_unitLattice τ 0 p hp.1 q hq.1 hne
  · rintro p (hp | hp)
    · exact (h.copies_one hp).2
    · exact hp.2.1
  · intro p hp
    constructor
    · rintro (hq | hq)
      · linarith [(h.copies_one hq).1]
      · exact hq.1
    · refine fun hq => Or.inr ⟨hq, by linarith [h.hT], fun q hq2 => ?_⟩
      have h1 := (abs_le.1 (coord_dist p q).2).1
      linarith [(h.copies_one hq2).1]

/- ### The mean of the ramp over a tile, from above -/

/-- The mean over any tile, from above. -/
theorem mean_any_le {P : Set ℝ²} (h : Exchange.Tile τ P) {T K : ℝ} (hK : 0 < K) (x : ℝ²) :
    ∫ z in Exchange.cellAt P x, ramp T K (-z 1) ≤ √3 / 2 * ramp T K (-x 1) + √3 / 2 * (1 / K) := by
  rw [Exchange.Tile.integral_cellAt x fun y => ramp T K (-y)]
  have h1 : ∫ w in P, ramp T K (-(x 1 + w 1)) ≤ ∫ _w in P, (ramp T K (-x 1) + 1 / K) := by
    refine setIntegral_mono_on (h.integrableOn_ramp T K _) (h.integrableOn_const' _) h.meas fun w hw => ?_
    have hw1 := (LatK.abs_coord_le w).2.trans (h.small w hw)
    have h2 := abs_ramp_sub_le (T := T) hK (-x 1) (-(x 1 + w 1))
    rw [show -x 1 - -(x 1 + w 1) = w 1 by ring] at h2
    have h3 : 1 / K * |w 1| ≤ 1 / K := mul_le_of_le_one_right (by positivity) hw1
    linarith [(abs_le.1 (h2.trans h3)).1]
  rw [setIntegral_const, h.real, smul_eq_mul] at h1
  linarith

/-- Is the depth of `x` within 2 of `k`? (1 or 0) -/
def near (k : ℝ) (x : ℝ²) : ℝ := if |-x 1 - k| ≤ 2 then 1 else 0

theorem near_nonneg (k : ℝ) (x : ℝ²) : 0 ≤ near k x := by
  unfold near
  split_ifs <;> norm_num

/-- **The mean of the ramp over a tile** is at most its value at the site, and `1/K` more near a kink. -/
theorem mean_le {P : Set ℝ²} (h : Exchange.Tile τ P) {T K : ℝ} (hK : 0 < K) (x : ℝ²) :
    ∫ z in Exchange.cellAt P x, ramp T K (-z 1) ≤ √3 / 2 * ramp T K (-x 1) + (near T x + near (T + K) x) * (1 / K) := by
  have p0 : 0 ≤ 1 / K := by positivity
  have n1 := near_nonneg T x
  have n2 := near_nonneg (T + K) x
  have any : ∫ z in Exchange.cellAt P x, ramp T K (-z 1) ≤ √3 / 2 * ramp T K (-x 1) + 1 / K :=
    (mean_any_le h hK x).trans (by linarith [mul_le_of_le_one_left p0 Exchange.half_sqrt3_le])
  by_cases c1 : |-x 1 - T| ≤ 2
  · have c3 : near T x = 1 := if_pos c1
    rw [c3]
    linarith [mul_nonneg n2 p0]
  · by_cases c2 : |-x 1 - (T + K)| ≤ 2
    · have c3 : near (T + K) x = 1 := if_pos c2
      rw [c3]
      linarith [mul_nonneg n1 p0]
    · rw [← h.mean_affine hK (not_le.1 c1) (not_le.1 c2)]
      linarith [mul_nonneg (add_nonneg n1 n2) p0]

/- ### The area that the tiles of the sites that stay leave free -/

/-- The part of the plane under `[0, L)` down to depth `D`. -/
def reg (L D : ℝ) : Set ℝ² := {z | z 0 ∈ Set.Ico 0 L ∧ z 1 ∈ Set.Icc (-D) 0}

theorem measurableSet_reg (L D : ℝ) : MeasurableSet (reg L D) := by
  have c0 : Measurable fun z : ℝ² => z 0 := by fun_prop
  have c1 : Measurable fun z : ℝ² => z 1 := by fun_prop
  exact (c0 measurableSet_Ico).inter (c1 measurableSet_Icc)

theorem volume_rect_ne_top (x₀ x₁ y₀ y₁ : ℝ) : volume (rect x₀ x₁ y₀ y₁) ≠ ⊤ := by
  rw [volume_rect]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem volume_real_rect {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) : volume.real (rect x₀ x₁ y₀ y₁) = (x₁ - x₀) * (y₁ - y₀) := by
  rw [measureReal_def, volume_rect, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]

theorem reg_subset (L D : ℝ) : reg L D ⊆ rect 0 L (-D) 0 := fun _ hz => ⟨⟨hz.1.1, hz.1.2.le⟩, hz.2⟩

/-- What the tiles of the sites that stay leave free under `[0, L)` down to depth `D`. -/
def free (τ : ℝ) (P : Set ℝ²) (V : Finset ℝ²) (s : ℕ → ℝ) (L D : ℝ) : Set ℝ² := {z ∈ reg L D | ∀ x ∈ kept τ V s, z ∉ Exchange.cellAt P x}

theorem pieceBad_subset (τ : ℝ) (o : ℝ²) (P : Set ℝ²) (V : Finset ℝ²) (N T t : ℝ) : pieceBad τ o P V N T t ⊆ rect (t - 3) (t + N + 3) (-(T + 3)) 0 :=
  fun _ hz => ⟨hz.1, hz.2.1⟩

/-- **The free area** lies in the bad areas of the pieces or between the pieces at depth at most 1. -/
theorem Laid.free_subset (h : Laid V N T S s) {P : Set ℝ²} (hP : Exchange.Tile τ P) (M : ℕ) (D : ℝ) :
    free τ P V s (M * (N + S + 8)) D ⊆ ⋃ j ∈ Finset.range M, (pieceBad τ 0 P V N T (s j) ∪
      (rect (j * (N + S + 8)) (s j - 3) (-1) 0 ∪ rect (s j + N + 3) ((j + 1) * (N + S + 8)) (-1) 0)) := by
  rintro z ⟨⟨⟨z0, z0'⟩, -, z1⟩, hz⟩
  have hP0 : 0 < N + S + 8 := by linarith [h.hN, h.hS]
  obtain ⟨x, hx, hzx⟩ := hP.cover 0 z
  obtain ⟨d0, d1⟩ := hP.coord_le (x := x) (z := z) hzx
  rw [abs_le] at d0 d1
  rw [Set.mem_iUnion₂]
  by_cases hq : ∃ q ∈ copies V s, dist x q < 1
  · -- near a point of the copy `j`
    obtain ⟨_, ⟨j, p, hp, rfl⟩, hd⟩ := hq
    obtain ⟨c0, c1⟩ := coord_dist x (p + !₂[s j, 0])
    rw [add_zero_coord] at c0
    rw [add_one_coord] at c1
    have c0 := abs_le.1 (c0.trans hd.le)
    have c1 := abs_le.1 (c1.trans hd.le)
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := h.box p hp
    have hj : j < M := by
      have h1 : (j : ℝ) * (N + S + 8) < M * (N + S + 8) := by linarith [h.lo j]
      exact_mod_cast lt_of_mul_lt_mul_right h1 hP0.le
    exact ⟨j, Finset.mem_range.2 hj, Or.inl ⟨⟨by linarith, by linarith⟩, ⟨by linarith, z1⟩, x, hx, hzx, Or.inr ⟨p, hp, hd⟩⟩⟩
  · -- a site above the line
    push Not at hq
    have x1 : 0 < x 1 := by
      by_contra hc
      exact hz x ⟨hx, not_lt.1 hc, hq⟩ hzx
    set j := ⌊z 0 / (N + S + 8)⌋₊ with hj
    have j1 : j * (N + S + 8) ≤ z 0 := by
      have := Nat.floor_le (div_nonneg z0 hP0.le)
      rwa [le_div_iff₀ hP0] at this
    have j2 : z 0 < (j + 1) * (N + S + 8) := by
      have := Nat.lt_floor_add_one (z 0 / (N + S + 8))
      rwa [div_lt_iff₀ hP0] at this
    have hjM : j < M := by
      have h1 : (j : ℝ) * (N + S + 8) < M * (N + S + 8) := by linarith
      exact_mod_cast lt_of_mul_lt_mul_right h1 hP0.le
    refine ⟨j, Finset.mem_range.2 hjM, ?_⟩
    have hT := h.hT
    rcases lt_or_ge (z 0) (s j - 3) with a1 | a1
    · exact Or.inr (Or.inl ⟨⟨j1, a1.le⟩, by linarith, z1⟩)
    · rcases lt_or_ge (s j + N + 3) (z 0) with a2 | a2
      · exact Or.inr (Or.inr ⟨⟨a2.le, j2.le⟩, by linarith, z1⟩)
      · exact Or.inl ⟨⟨a1, a2⟩, ⟨by linarith, z1⟩, x, hx, hzx, Or.inl x1⟩

/-- **The free area over `M` periods** is at most `M (β + S + 2)`. -/
theorem Laid.W_le (h : Laid V N T S s) {P : Set ℝ²} (hP : Exchange.Tile τ P) {β : ℝ} (hβ : ∀ j, volume.real (pieceBad τ 0 P V N T (s j)) ≤ β) (M : ℕ) (D : ℝ) :
    volume.real (free τ P V s (M * (N + S + 8)) D) ≤ M * (β + S + 2) := by
  have fin : ∀ j : ℕ, volume (pieceBad τ 0 P V N T (s j) ∪
      (rect (j * (N + S + 8)) (s j - 3) (-1) 0 ∪ rect (s j + N + 3) ((j + 1) * (N + S + 8)) (-1) 0)) ≠ ⊤ := fun j =>
    measure_union_ne_top (ne_top_of_le_ne_top (volume_rect_ne_top _ _ _ _) (measure_mono (pieceBad_subset _ _ _ _ _ _ _)))
      (measure_union_ne_top (volume_rect_ne_top _ _ _ _) (volume_rect_ne_top _ _ _ _))
  refine (measureReal_mono (h.free_subset hP M D) ?_).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  · exact (measure_biUnion_lt_top (Finset.finite_toSet _) fun j _ => (fin j).lt_top).ne
  · refine (Finset.sum_le_card_nsmul _ _ (β + S + 2) fun j _ => ?_).trans (by rw [Finset.card_range, nsmul_eq_mul])
    refine (measureReal_union_le _ _).trans ?_
    have h1 := measureReal_union_le (μ := volume) (rect (j * (N + S + 8)) (s j - 3) (-1) 0) (rect (s j + N + 3) ((j + 1) * (N + S + 8)) (-1) 0)
    rw [volume_real_rect (by linarith [h.lo j]) (by norm_num), volume_real_rect (by linarith [h.hi j]) (by norm_num)] at h1
    linarith [hβ j]

/- ### The area under the ramp -/

/-- **The area under the ramp is paid for** by the sites that stay, up to the free area. `G` holds the sites that stay within 1 of the region. -/
theorem ramp_le_sum {P : Set ℝ²} (hP : Exchange.Tile τ P) {T K L : ℝ} (hT : 0 ≤ T) (hK : 0 < K) (hL : 0 ≤ L) (G : Finset ℝ²)
    (hG : ∀ x ∈ kept τ V s, -1 ≤ x 0 → x 0 ≤ L + 1 → -(T + K + 1) ≤ x 1 → x ∈ G) :
    L * (T + K / 2) ≤ ∑ x ∈ G, (∫ z in Exchange.cellAt P x, ramp T K (-z 1)) + volume.real (free τ P V s L (T + K)) := by
  set W : Set ℝ² := reg L (T + K) \ ⋃ x ∈ G, Exchange.cellAt P x with hW
  have hWm : MeasurableSet W := (measurableSet_reg _ _).diff (Finset.measurableSet_biUnion G fun x _ => hP.measurableSet_cellAt x)
  have hreg : volume (reg L (T + K)) ≠ ⊤ := ne_top_of_le_ne_top (volume_rect_ne_top _ _ _ _) (measure_mono (reg_subset _ _))
  have hWfin : volume W ≠ ⊤ := ne_top_of_le_ne_top hreg (measure_mono Set.sdiff_subset)
  have hWle : volume.real W ≤ volume.real (free τ P V s L (T + K)) := by
    refine measureReal_mono ?_ (ne_top_of_le_ne_top hreg (measure_mono fun z hz => hz.1))
    rintro z ⟨hz, hz2⟩
    refine ⟨hz, fun x hx hzx => hz2 (Set.mem_iUnion₂.2 ⟨x, hG x hx ?_ ?_ ?_, hzx⟩)⟩
    all_goals
      obtain ⟨d0, d1⟩ := hP.coord_le (x := x) (z := z) hzx
      rw [abs_le] at d0 d1
      obtain ⟨⟨z0, z0'⟩, z1, z1'⟩ := hz
      linarith
  set F : ℝ² → ℝ := fun z => ramp T K (-z 1) with hF
  have hFc : Continuous F := (continuous_ramp T K).comp (by fun_prop)
  have hF0 : ∀ z, 0 ≤ F z := fun z => ramp_nonneg _ _ _
  have hcell : ∀ x, IntegrableOn F (Exchange.cellAt P x) := fun x => by
    refine Measure.integrableOn_of_bounded (M := 1) (by rw [hP.volume_cellAt]; exact ENNReal.ofReal_ne_top) hFc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 z)]
    exact ramp_le_one _ _ _
  have hCi : ∀ x, Integrable ((Exchange.cellAt P x).indicator F) := fun x => (integrable_indicator_iff (hP.measurableSet_cellAt x)).2 (hcell x)
  have hWi : Integrable (W.indicator fun _ => (1 : ℝ)) := (integrable_indicator_iff hWm).2 (integrableOn_const hWfin)
  have key : ∀ z : ℝ², (Set.Ico 0 (0 + L)).indicator (fun _ => (1 : ℝ)) (z 0) * (Set.Icc (-(T + K)) 0).indicator (fun y => ramp T K (-y)) (z 1) ≤
      ∑ x ∈ G, (Exchange.cellAt P x).indicator F z + W.indicator (fun _ => (1 : ℝ)) z := by
    intro z
    have s0 : 0 ≤ ∑ x ∈ G, (Exchange.cellAt P x).indicator F z := Finset.sum_nonneg fun x _ => Set.indicator_nonneg (fun w _ => hF0 w) z
    have w0 : 0 ≤ W.indicator (fun _ => (1 : ℝ)) z := Set.indicator_nonneg (fun _ _ => zero_le_one) z
    by_cases h0 : z 0 ∈ Set.Ico 0 (0 + L)
    · by_cases h1 : z 1 ∈ Set.Icc (-(T + K)) 0
      · rw [Set.indicator_of_mem h0, Set.indicator_of_mem h1, one_mul]
        by_cases hz : z ∈ ⋃ x ∈ G, Exchange.cellAt P x
        · obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 hz
          have h2 := Finset.single_le_sum (f := fun x => (Exchange.cellAt P x).indicator F z) (fun x _ => Set.indicator_nonneg (fun w _ => hF0 w) z) hx
          simp only [Set.indicator_of_mem hzx] at h2
          exact h2.trans (le_add_of_nonneg_right w0)
        · rw [zero_add] at h0
          rw [Set.indicator_of_mem (show z ∈ W from ⟨⟨h0, h1⟩, hz⟩)]
          linarith [ramp_le_one T K (-z 1)]
      · rw [Set.indicator_of_notMem h1, mul_zero]
        exact add_nonneg s0 w0
    · rw [Set.indicator_of_notMem h0, zero_mul]
      exact add_nonneg s0 w0
  have h1 := integral_mono_of_nonneg (μ := volume) (Filter.Eventually.of_forall fun z : ℝ² =>
      mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Set.indicator_nonneg (fun _ _ => ramp_nonneg _ _ _) _))
    ((integrable_finsetSum G fun x _ => hCi x).add hWi) (Filter.Eventually.of_forall key)
  rw [Exchange.integral_under_ramp hT hK le_rfl 0 hL] at h1
  have e1 : ∫ z, ((fun z => ∑ x ∈ G, (Exchange.cellAt P x).indicator F z) + W.indicator fun _ => (1 : ℝ)) z =
      ∑ x ∈ G, (∫ z in Exchange.cellAt P x, F z) + volume.real W := by
    refine (integral_add (integrable_finsetSum G fun x _ => hCi x) hWi).trans ?_
    rw [integral_finsetSum _ fun x _ => hCi x, integral_indicator hWm, setIntegral_const, smul_eq_mul, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun x _ => integral_indicator (hP.measurableSet_cellAt x)
  have h2 := h1.trans e1.le
  linarith

/- ### The count -/

/-- The laid points over `M` periods. -/
def laidPts (V : Finset ℝ²) (s : ℕ → ℝ) (M : ℕ) : Finset ℝ² := by
  classical exact (Finset.range M).biUnion fun j => V.image fun p => p + !₂[s j, 0]

theorem mem_laidPts {M : ℕ} {q : ℝ²} : q ∈ laidPts V s M ↔ ∃ j < M, ∃ p ∈ V, q = p + !₂[s j, 0] := by
  classical
  simp only [laidPts, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, eq_comm]

theorem Laid.card_laidPts (h : Laid V N T S s) (M : ℕ) : (laidPts V s M).card = M * V.card := by
  classical
  rw [laidPts, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun j _ => Finset.card_image_of_injective V (add_left_injective _), Finset.sum_const, Finset.card_range, smul_eq_mul]
  · intro i _ j _ hij
    refine Finset.disjoint_left.2 ?_
    intro q hq hq2
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨p', hp', h1⟩ := Finset.mem_image.1 hq2
    rcases lt_or_gt_of_ne hij with h2 | h2
    · have h3 := h.apart h2 hp hp'
      rw [h1, dist_self] at h3
      linarith
    · have h3 := h.apart h2 hp' hp
      rw [h1, dist_self] at h3
      linarith

/-- **The cost of `M` periods** of the new wall. -/
theorem Laid.cost_le (h : Laid V N T S s) {P : Set ℝ²} (hP : Exchange.Tile τ P) {β : ℝ} (hβ : ∀ j, volume.real (pieceBad τ 0 P V N T (s j)) ≤ β) {K : ℝ}
    (hK : 1 ≤ K) (M : ℕ) :
    stretchCost (wall τ V s) (T + 2) K 0 (M * (N + S + 8)) ≤
      M * ((N + S + 8) * (√3 / 4) + (β + S + 2 - √3 / 2 * V.card)) + 14 * (M * (N + S + 8) / K) + (42 + 6 * (T + K + 4)) := by
  classical
  have k0 : 0 < K := by linarith
  have hT := h.hT
  set L := M * (N + S + 8) with hLdef
  have hL : 0 ≤ L := mul_nonneg (Nat.cast_nonneg _) (by linarith [h.hN, h.hS])
  have hw := h.isWall τ
  have hks : Sep (kept τ V s) := (sep_unitLattice τ 0).mono fun x hx => hx.1
  have hGf := rect_finite hks (-1) (L + 1) (-(T + 2 + K + 1)) 0
  set G := hGf.toFinset with hGdef
  have mG : ∀ x, x ∈ G ↔ x ∈ kept τ V s ∧ (-1 ≤ x 0 ∧ x 0 ≤ L + 1) ∧ -(T + 2 + K + 1) ≤ x 1 ∧ x 1 ≤ 0 := fun x => by
    rw [hGdef, Set.Finite.mem_toFinset]
    rfl
  have hGs : Sep (G : Set ℝ²) := hks.mono fun x hx => ((mG x).1 hx).1
  have a1 := ramp_le_sum (s := s) (V := V) hP (T := T + 2) (K := K) (L := L) (by linarith) k0 hL G fun x hx h1 h2 h3 => (mG x).2 ⟨hx, ⟨h1, h2⟩, h3, hx.2.1⟩
  have a2 := h.W_le hP hβ M (T + 2 + K)
  rw [← hLdef] at a2
  -- the sites near a kink
  have nk : ∀ k : ℝ, ∑ x ∈ G, near k x ≤ 4 / 3 * ((L + 2 + 1) * (4 + 1)) := fun k => by
    unfold near
    rw [Finset.sum_boole]
    refine card_rect_le (x₀ := -1) (y₀ := -k - 2) (hGs.mono fun x hx => (Finset.mem_filter.1 hx).1) (by linarith) (by norm_num) fun x hx => ?_
    obtain ⟨hx, hk⟩ := Finset.mem_filter.1 hx
    obtain ⟨-, ⟨g1, g2⟩, -⟩ := (mG x).1 hx
    rw [abs_le] at hk
    exact ⟨⟨g1, by linarith⟩, by linarith [hk.2], by linarith [hk.1]⟩
  have a3 : ∑ x ∈ G, (∫ z in Exchange.cellAt P x, ramp (T + 2) K (-z 1)) ≤ √3 / 2 * ∑ x ∈ G, ramp (T + 2) K (-x 1) + 14 * (L / K) + 42 := by
    refine (Finset.sum_le_sum fun x _ => mean_le hP k0 x).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : (∑ x ∈ G, near (T + 2) x + ∑ x ∈ G, near (T + 2 + K) x) * (1 / K) ≤ (14 * L + 42) * (1 / K) :=
      mul_le_mul_of_nonneg_right (by linarith [nk (T + 2), nk (T + 2 + K)]) (by positivity)
    have h2 : (14 * L + 42) * (1 / K) = 14 * (L / K) + 42 * (1 / K) := by ring
    have h3 : 1 / K ≤ 1 := (div_le_one k0).2 hK
    linarith
  -- the sites near the ends
  have ends : ∀ (x₀ : ℝ) (B : Finset ℝ²), B ⊆ G → (∀ x ∈ B, x₀ ≤ x 0 ∧ x 0 ≤ x₀ + 1) → (B.card : ℝ) ≤ 4 / 3 * ((1 + 1) * (T + 2 + K + 1 + 1)) := fun x₀ B hB hx₀ => by
    refine card_rect_le (x₀ := x₀) (y₀ := -(T + 2 + K + 1)) (hGs.mono fun x hx => hB hx) (by norm_num) (by linarith) fun x hx => ?_
    obtain ⟨-, -, g1, g2⟩ := (mG x).1 (hB hx)
    exact ⟨hx₀ x hx, g1, by linarith⟩
  set G₁ := G.filter fun x => 0 ≤ x 0 ∧ x 0 < L with hG₁
  have a4 : ∑ x ∈ G, ramp (T + 2) K (-x 1) ≤ ∑ x ∈ G₁, ramp (T + 2) K (-x 1) + 6 * (T + K + 4) := by
    rw [← Finset.sum_filter_add_sum_filter_not G (fun x => 0 ≤ x 0 ∧ x 0 < L)]
    have h1 := ends (-1) (G.filter fun x => x 0 < 0) (Finset.filter_subset _ _) fun x hx => by
      obtain ⟨hx, h2⟩ := Finset.mem_filter.1 hx
      exact ⟨((mG x).1 hx).2.1.1, by linarith⟩
    have h2 := ends L (G.filter fun x => L ≤ x 0) (Finset.filter_subset _ _) fun x hx => by
      obtain ⟨hx, h2⟩ := Finset.mem_filter.1 hx
      exact ⟨h2, ((mG x).1 hx).2.1.2⟩
    have h3 : G.filter (fun x => ¬(0 ≤ x 0 ∧ x 0 < L)) ⊆ (G.filter fun x => x 0 < 0) ∪ G.filter fun x => L ≤ x 0 := by
      intro x hx
      obtain ⟨hx, h4⟩ := Finset.mem_filter.1 hx
      rcases lt_or_ge (x 0) 0 with h5 | h5
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, h5⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, not_lt.1 fun h6 => h4 ⟨h5, h6⟩⟩)
    have h4 : ((G.filter fun x => ¬(0 ≤ x 0 ∧ x 0 < L)).card : ℝ) ≤ (G.filter fun x => x 0 < 0).card + (G.filter fun x => L ≤ x 0).card := by
      exact_mod_cast (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
    have h5 := Rep.sum_ramp_le_card (G.filter fun x => ¬(0 ≤ x 0 ∧ x 0 < L)) (T + 2) K
    linarith
  -- the points of the wall over the stretch
  have a5 : ∑ x ∈ G₁, ramp (T + 2) K (-x 1) + M * V.card ≤ Rep.rampSum (wall τ V s) (T + 2) K 0 L := by
    have h1 : ((M : ℝ) * V.card) = ∑ q ∈ laidPts V s M, ramp (T + 2) K (-q 1) := by
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun q hq => ?_]
      · rw [Finset.sum_const, h.card_laidPts, nsmul_eq_mul, mul_one]
        push_cast
        rfl
      · obtain ⟨j, -, p, hp, rfl⟩ := mem_laidPts.1 hq
        rw [add_one_coord]
        exact ramp_eq_one k0 (by linarith [(h.box p hp).2.1])
    have hdis : Disjoint (G₁.filter fun x => -(T + 2 + K) ≤ x 1) (laidPts V s M) := by
      rw [Finset.disjoint_left]
      intro x hx hx2
      have h2 := ((mG x).1 (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1).1
      obtain ⟨j, -, p, hp, hxp⟩ := mem_laidPts.1 hx2
      have h3 := h2.2.2 x ⟨j, p, hp, hxp⟩
      rw [dist_self] at h3
      linarith
    have h2 : ∑ x ∈ G₁, ramp (T + 2) K (-x 1) = ∑ x ∈ G₁.filter (fun x => -(T + 2 + K) ≤ x 1), ramp (T + 2) K (-x 1) := by
      refine (Finset.sum_filter_of_ne fun x _ hx => ?_).symm
      by_contra hc
      exact hx (ramp_eq_zero k0 (by linarith [not_le.1 hc]))
    rw [h1, h2, ← Finset.sum_union hdis, Rep.rampSum_eq hw.1 hw.2.1]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Rep.mem_pts hw.1 hw.2.1).2 ?_) fun x _ _ => ramp_nonneg _ _ _
    rw [zero_add]
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨hx, h3⟩ := Finset.mem_filter.1 hx
      obtain ⟨hx, h4, h5⟩ := Finset.mem_filter.1 hx
      exact ⟨Or.inr ((mG x).1 hx).1, h4, h5, h3⟩
    · obtain ⟨j, hj, p, hp, rfl⟩ := mem_laidPts.1 hx
      obtain ⟨⟨b1, b2⟩, b3, b4⟩ := h.box p hp
      have h3 : ((j : ℝ) + 1) * (N + S + 8) ≤ L := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by linarith [h.hN, h.hS])
      have h4 : 0 ≤ (j : ℝ) * (N + S + 8) := mul_nonneg (Nat.cast_nonneg _) (by linarith [h.hN, h.hS])
      rw [add_zero_coord, add_one_coord]
      exact ⟨Or.inl ⟨j, p, hp, rfl⟩, by linarith [h.lo j], by linarith [h.hi j], by linarith⟩
  rw [Rep.stretchCost_eq]
  have h30 : 0 ≤ √3 / 2 := by positivity
  have b1 := mul_le_mul_of_nonneg_left a4 h30
  have b2 := mul_le_mul_of_nonneg_left a5 h30
  have b3 : √3 / 2 * (6 * (T + K + 4)) ≤ 6 * (T + K + 4) := mul_le_of_le_one_left (by linarith) Exchange.half_sqrt3_le
  have b4 : (M : ℝ) * ((N + S + 8) * (√3 / 4) + (β + S + 2 - √3 / 2 * V.card)) = L * (√3 / 4) + M * (β + S + 2) - √3 / 2 * (M * V.card) := by
    rw [hLdef]
    ring
  rw [b4]
  linarith

/-- **The bound for `w τ`** per period. -/
theorem Laid.w_le (h : Laid V N T S s) {P : Set ℝ²} (hP : Exchange.Tile τ P) {β : ℝ} (hβ : ∀ j, volume.real (pieceBad τ 0 P V N T (s j)) ≤ β) :
    (w τ - √3 / 4) * (N + S + 8) ≤ β + S + 2 - √3 / 2 * V.card := by
  have hP1 : 1 ≤ N + S + 8 := by linarith [h.hN, h.hS]
  have hP0 : 0 < N + S + 8 := by linarith
  set g := (β + S + 2 - √3 / 2 * V.card) / (N + S + 8) with hg
  have hg1 : g * (N + S + 8) = β + S + 2 - √3 / 2 * V.card := div_mul_cancel₀ _ hP0.ne'
  suffices hw : w τ ≤ √3 / 4 + g by
    rw [← hg1]
    exact mul_le_mul_of_nonneg_right (by linarith) hP0.le
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K := max 1 (69 / ε) with hKdef
  have hK : 1 ≤ K := le_max_left _ _
  have k0 : 0 < K := by linarith
  have hKε : 69 / K ≤ ε := by
    have h1 : 69 / ε ≤ K := le_max_right _ _
    rw [div_le_iff₀ hε] at h1
    rw [div_le_iff₀ k0]
    linarith
  have hT := h.hT
  set E := 42 + 6 * (T + K + 4) with hE
  have h1 := costLE_of_stretches (c := √3 / 4 + g + 15 / K) (h.isWall τ) (by linarith) le_rfl hK fun M₀ => by
    set M := ⌈max M₀ (K * E)⌉₊ with hM
    have m1 : max M₀ (K * E) ≤ M := Nat.le_ceil _
    have m2 : (M : ℝ) * 1 ≤ M * (N + S + 8) := mul_le_mul_of_nonneg_left hP1 (Nat.cast_nonneg _)
    refine ⟨0, M * (N + S + 8), by linarith [le_max_left M₀ (K * E)], (h.cost_le hP hβ hK M).trans ?_⟩
    have m3 : E ≤ M * (N + S + 8) / K := by
      rw [le_div_iff₀ k0]
      linarith [le_max_right M₀ (K * E)]
    have m4 : (√3 / 4 + g + 15 / K) * (M * (N + S + 8)) =
        M * ((N + S + 8) * (√3 / 4) + g * (N + S + 8)) + 14 * (M * (N + S + 8) / K) + M * (N + S + 8) / K := by ring
    rw [m4, hg1]
    linarith
  have h2 := w_le_of_mem wallPacking ⟨0, _, h1⟩
  have h3 : 15 / K + 54 / K = 69 / K := by ring
  linarith

end Pc

/-- **A wall from one piece, laid again and again** (with `C = 7`): a piece of length `N` whose bad area is at most `β` in some slide of length `≤ S` after any place gives
`(w τ - √3/4) N ≤ β - (√3/2)|V| + 7 (S + 1)`. -/
theorem wallOfPieces : WallOfPieces := by
  refine ⟨7, by norm_num, fun τ P V N T S β _ hP hV hN hT hS hbox hslide => ?_⟩
  choose s h1 h2 h3 using fun j : ℕ => hslide 0 (j * (N + S + 8) + 4)
  have h : Pc.Laid V N T S s := ⟨hV, hN, hT, hS, hbox, h1, h2⟩
  have h4 := h.w_le hP h3
  have h5 := w_nonneg τ
  have h6 := Exchange.half_sqrt3_le
  have h7 : -(1 / 2) * (S + 8) ≤ (w τ - √3 / 4) * (S + 8) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith

end

end Rim

end E99Hoop
