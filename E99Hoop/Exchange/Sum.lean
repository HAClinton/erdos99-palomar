module

public import E99Hoop.Exchange.Assembly
public import E99Hoop.Exchange.Geometry
public import E99Hoop.Exchange.Block
public import E99Hoop.Exchange.Tile
public import E99Hoop.Wall.PackCell

@[expose] public section

/-!
# The exchange: the cost of the rim, block by block (5.5 of the text; Lean push HEXCH)

`rim_sum`: a long hoop, a unit lattice with its tile, good blocks `G` of the rim with pieces of wall `V j` that pay for their bad area at the rate `r j`, and a kept set
`K` whose bad area lies in `Kb`. Then `Ex(A)` is at most `Σ_{j ∈ G} N r_j`, plus `9N` for each flat block without a wall, plus `5(N + 8)²` for each block that isn't flat and
for the rest at the end, plus what the kept set costs, where the sides of the blocks `In` that lie in kept windows are charged to the windows.
With `K = ∅` this is the count for Corollary 5.2.
-/

open scoped EuclideanGeometry
open Real MeasureTheory

namespace E99Hoop.Exchange

noncomputable section

theorem fr_mem {θ : ℝ} {o x : ℝ²} (c : ℝ²) (δ : ℝ) (hx : x ∈ unitLattice θ o) : fr c δ x ∈ unitLattice (θ - δ) (fr c δ o) := by
  have h1 : x - c ∈ unitLattice θ (o - c) := by
    obtain ⟨a, b, rfl⟩ := hx
    exact ⟨a, b, by abel⟩
  have h2 := rot_mem_unitLattice (-δ) h1
  rwa [← sub_eq_add_neg] at h2

theorem vol_fr_preimage (c : ℝ²) (δ : ℝ) (S : Set ℝ²) : volume (fr c δ ⁻¹' S) = volume S := by
  have h1 : fr c δ ⁻¹' S = (fun z => z - c) ⁻¹' (rot (-δ) ⁻¹' S) := rfl
  have h2 : ∀ U : Set ℝ², volume ((fun z => z - c) ⁻¹' U) = volume U := fun U =>
    MeasurePreserving.measure_preimage_equiv (f := (IsometryEquiv.subRight c).toHomeomorph.toMeasurableEquiv) (measurePreserving_sub_right volume c) U
  rw [h1, h2, Blk.vol_rot_preimage]

theorem vol_bf_preimage {k : ℕ} (v : ZMod k → ℝ²) (α : ℤ → ℝ) (N : ℕ) (η : ℝ) (j : ℕ) (S : Set ℝ²) : volume (bf v α N η j ⁻¹' S) = volume S :=
  vol_fr_preimage _ _ _

theorem fr_sub (c : ℝ²) (δ : ℝ) (z x : ℝ²) : fr c δ z - fr c δ x = rot (-δ) (z - x) := by
  rw [fr, fr, ← rot_sub, sub_sub_sub_cancel_right]

theorem dist_bf {k : ℕ} (v : ZMod k → ℝ²) (α : ℤ → ℝ) (N : ℕ) (η : ℝ) (j : ℕ) (p q : ℝ²) : dist (bf v α N η j p) (bf v α N η j q) = dist p q := dist_fr _ _ _ _

/-- The way back from the frame of a block. -/
def bfInv {k : ℕ} (v : ZMod k → ℝ²) (α : ℤ → ℝ) (N : ℕ) (η : ℝ) (j : ℕ) (z : ℝ²) : ℝ² :=
  frInv (bv v N j + (N : ℝ) • e (bd α N j) + η • e (bd α N j + π / 2)) (bd α N j + π) z

theorem bf_bfInv {k : ℕ} (v : ZMod k → ℝ²) (α : ℤ → ℝ) (N : ℕ) (η : ℝ) (j : ℕ) (z : ℝ²) : bf v α N η j (bfInv v α N η j z) = z := fr_frInv _ _ _

theorem dist_bfInv {k : ℕ} (v : ZMod k → ℝ²) (α : ℤ → ℝ) (N : ℕ) (η : ℝ) (j : ℕ) (p q : ℝ²) : dist (bfInv v α N η j p) (bfInv v α N η j q) = dist p q :=
  dist_frInv _ _ _ _

/-- A box in the plane. -/
def bx (a b c d : ℝ) : Set ℝ² := {z | (a ≤ z 0 ∧ z 0 ≤ b) ∧ c ≤ z 1 ∧ z 1 ≤ d}

theorem vol_bx (a b c d : ℝ) : volume (bx a b c d) = ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := volume_rect a b c d

theorem vol_bx_ne_top (a b c d : ℝ) : volume (bx a b c d) ≠ ⊤ := by
  rw [vol_bx]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem volr_bx {a b c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) : volume.real (bx a b c d) = (b - a) * (d - c) := by
  rw [measureReal_def, vol_bx, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]

variable {A : Finset ℝ²} {k : ℕ} {v : ZMod k → ℝ²} {α : ℤ → ℝ}

/-- The bad area of the block `j` in its own frame, for the lattice `unitLattice θ o` with the tile `P`. -/
def jBad (v : ZMod k → ℝ²) (α : ℤ → ℝ) (N : ℕ) (B η θ : ℝ) (o : ℝ²) (P : Set ℝ²) (V : Finset ℝ²) (j : ℕ) : Set ℝ² :=
  blockBad (θ - (bd α N j + π)) (bf v α N η j o) (rot (-(bd α N j + π)) '' P) N B η V

/-- What `BlockGeometry` says of one hoop. -/
structure Blocks (A : Finset ℝ²) (v : ZMod k → ℝ²) (α : ℤ → ℝ) (N : ℕ) (B η β : ℝ) : Prop where
  below : ∀ j, ∀ z ∈ convexHull ℝ (A : Set ℝ²), bf v α N η j z 1 ≤ η
  inside : ∀ j, Flat α N β j → ∀ z, 1 / 2 ≤ bf v α N η j z 0 → bf v α N η j z 0 ≤ N - 1 / 2 → -(B + 10) ≤ bf v α N η j z 1 → bf v α N η j z 1 ≤ 0 →
    z ∈ interior (convexHull ℝ (A : Set ℝ²))
  apart : ∀ i j, i < k / N → j < k / N → i ≠ j → Flat α N β i → Flat α N β j → ∀ p q, 1 ≤ bf v α N η i p 0 → bf v α N η i p 0 ≤ N - 1 →
    -B ≤ bf v α N η i p 1 → bf v α N η i p 1 ≤ 0 → 1 ≤ bf v α N η j q 0 → bf v α N η j q 0 ≤ N - 1 →
    -B ≤ bf v α N η j q 1 → bf v α N η j q 1 ≤ 0 → 1 ≤ dist p q
  cover : ∀ z ∈ convexHull ℝ (A : Set ℝ²), ∀ x ∉ interior (convexHull ℝ (A : Set ℝ²)), dist z x ≤ 1 →
    ∃ j ≤ k / N, (j < k / N ∧ Flat α N β j ∧ -3 ≤ bf v α N η j z 0 ∧ bf v α N η j z 0 ≤ N + 3 ∧ -3 ≤ bf v α N η j z 1) ∨
      ((j = k / N ∨ ¬ Flat α N β j) ∧ dist z (bv v N j) ≤ N + 2)

/-- The pieces of wall, laid in the hull. -/
def walls (v : ZMod k → ℝ²) (α : ℤ → ℝ) (N : ℕ) (η : ℝ) (G : Finset ℕ) (V : ℕ → Finset ℝ²) : Finset ℝ² := by
  classical exact G.biUnion fun j => (V j).image (bfInv v α N η j)

theorem mem_walls {N : ℕ} {η : ℝ} {G : Finset ℕ} {V : ℕ → Finset ℝ²} {p : ℝ²} : p ∈ walls v α N η G V ↔ ∃ j ∈ G, ∃ q ∈ V j, bfInv v α N η j q = p := by
  simp [walls]

/-- The piece `V` of a block lies in its box and is 1-separated. -/
def InBox (N : ℕ) (B : ℝ) (V : Finset ℝ²) : Prop := Sep (V : Set ℝ²) ∧ ∀ p ∈ V, (1 ≤ p 0 ∧ p 0 ≤ N - 1) ∧ -B ≤ p 1 ∧ p 1 ≤ 0

section

variable {N : ℕ} {B η β : ℝ} {G : Finset ℕ} {V : ℕ → Finset ℝ²}

theorem Blocks.far (hB : Blocks A v α N B η β) (hG : ∀ j ∈ G, j < k / N ∧ Flat α N β j) (hV : ∀ j ∈ G, InBox N B (V j)) {i j : ℕ} (hi : i ∈ G) (hj : j ∈ G)
    (hij : i ≠ j) {p q : ℝ²} (hp : p ∈ V i) (hq : q ∈ V j) : 1 ≤ dist (bfInv v α N η i p) (bfInv v α N η j q) := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := (hV i hi).2 p hp
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := (hV j hj).2 q hq
  exact hB.apart i j (hG i hi).1 (hG j hj).1 hij (hG i hi).2 (hG j hj).2 _ _ (by rwa [bf_bfInv]) (by rwa [bf_bfInv]) (by rwa [bf_bfInv]) (by rwa [bf_bfInv])
    (by rwa [bf_bfInv]) (by rwa [bf_bfInv]) (by rwa [bf_bfInv]) (by rwa [bf_bfInv])

theorem Blocks.sep_walls (hB : Blocks A v α N B η β) (hG : ∀ j ∈ G, j < k / N ∧ Flat α N β j) (hV : ∀ j ∈ G, InBox N B (V j)) :
    Sep (walls v α N η G V : Set ℝ²) := by
  intro p hp q hq hne
  obtain ⟨i, hi, p, hp', rfl⟩ := mem_walls.1 hp
  obtain ⟨j, hj, q, hq', rfl⟩ := mem_walls.1 hq
  rcases eq_or_ne i j with rfl | hij
  · rw [dist_bfInv]
    exact (hV i hi).1 p hp' q hq' fun h => hne (by rw [h])
  · exact hB.far hG hV hi hj hij hp' hq'

theorem Blocks.walls_inside (hB : Blocks A v α N B η β) (hG : ∀ j ∈ G, j < k / N ∧ Flat α N β j) (hV : ∀ j ∈ G, InBox N B (V j)) :
    ∀ p ∈ walls v α N η G V, p ∈ interior (convexHull ℝ (A : Set ℝ²)) := by
  intro p hp
  obtain ⟨i, hi, p, hp', rfl⟩ := mem_walls.1 hp
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := (hV i hi).2 p hp'
  exact hB.inside i (hG i hi).2 _ (by rw [bf_bfInv]; linarith) (by rw [bf_bfInv]; linarith) (by rw [bf_bfInv]; linarith) (by rwa [bf_bfInv])

theorem Blocks.card_walls (hB : Blocks A v α N B η β) (hG : ∀ j ∈ G, j < k / N ∧ Flat α N β j) (hV : ∀ j ∈ G, InBox N B (V j)) :
    (walls v α N η G V).card = ∑ j ∈ G, (V j).card := by
  classical
  rw [walls, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => Finset.card_image_of_injective _ fun p q h => ?_
    have := congrArg (bf v α N η j) h
    simpa only [bf_bfInv] using this
  · intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    rintro x hx hx'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, h⟩ := Finset.mem_image.1 hx'
    have := hB.far hG hV hi hj hij hp hq
    rw [h, dist_self] at this
    linarith

/-- **The cost of the rim, block by block.** -/
theorem rim_sum {n : ℕ} (h : Hoop A k v) (hA : Erdos99Lean.IsOptimal n A) {𝒯 : Finset (Finset ℝ²)} (h𝒯 : IsDelaunay A 𝒯) {θ : ℝ} {P : Set ℝ²} (hP : Tile θ P)
    (o : ℝ²) (hN : 4 ≤ N) (hB0 : 0 ≤ B) (hη0 : 0 < η) (hη : η ≤ 1 / 8) (hB : Blocks A v α N B η β) (hG : ∀ j ∈ G, j < k / N ∧ Flat α N β j) (hV : ∀ j ∈ G, InBox N B (V j))
    {r : ℕ → ℝ} (hr : ∀ j ∈ G, volume.real (jBad v α N B η θ o P (V j) j) ≤ √3 / 2 * ((V j).card : ℝ) + N * (r j - √3 / 4))
    {Ba St In : Finset ℕ} (hcov : ∀ j < k / N, j ∈ G ∨ j ∈ Ba ∨ j ∈ St ∨ j ∈ In) (hSt : ∀ j < k / N, ¬ Flat α N β j → j ∈ St ∨ j ∈ In)
    {K : Finset ℝ²} (hKs : Sep (K : Set ℝ²)) (hKi : ∀ p ∈ K, p ∈ interior (convexHull ℝ (A : Set ℝ²)))
    (hKw : ∀ p ∈ K, ∀ q ∈ walls v α N η G V, 1 ≤ dist p q) {Kb : Set ℝ²} (hKb : volume Kb ≠ ⊤)
    (hK1 : ∀ z ∈ convexHull ℝ (A : Set ℝ²), ∀ x ∈ unitLattice θ o, z - x ∈ P → (∃ p ∈ K, dist x p < 1) → z ∈ Kb)
    (hK2 : ∀ z ∈ convexHull ℝ (A : Set ℝ²), ∀ x ∈ unitLattice θ o, z - x ∈ P → x ∉ interior (convexHull ℝ (A : Set ℝ²)) → ∀ j ∈ In, j ∉ G → j < k / N →
      dist z (bv v N j) ≤ N + 8 → z ∈ Kb) :
    Ex 𝒯 ≤ ∑ j ∈ G, N * r j + 9 * N * Ba.card + 5 * (N + 8) ^ 2 * (St.card + 1) +
      (volume.real Kb - √3 / 2 * K.card + √3 / 4 * (N * In.card)) + 1 := by
  classical
  set F := convexHull ℝ (A : Set ℝ²) with hF
  set W := walls v α N η G V with hW
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hWK : Disjoint W K := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have := hKw x h2 x h1
    rw [dist_self] at this
    linarith
  have hsep : Sep ((W ∪ K : Finset ℝ²) : Set ℝ²) := by
    intro p hp q hq hne
    rw [Finset.mem_coe, Finset.mem_union] at hp hq
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · exact hB.sep_walls hG hV p hp q hq hne
    · rw [dist_comm]
      exact hKw q hq p hp
    · exact hKw p hp q hq
    · exact hKs p hp q hq hne
  have h1 := assembly h hA h𝒯 hP o hsep fun p hp => by
    rcases Finset.mem_union.1 hp with hp | hp
    · exact hB.walls_inside hG hV p hp
    · exact hKi p hp
  rw [Finset.card_union_of_disjoint hWK, hW, hB.card_walls hG hV, ← hW] at h1
  -- the cover of the bad area
  set S1 : ℕ → Set ℝ² := fun j => bf v α N η j ⁻¹' jBad v α N B η θ o P (V j) j with hS1
  set S2 : ℕ → Set ℝ² := fun j => bf v α N η j ⁻¹' bx (-3) (N + 3) (-3) η with hS2
  set S3 : ℕ → Set ℝ² := fun j => Metric.closedBall (bv v N j) (N + 8) with hS3
  have hsub : badArea A θ o P (W ∪ K) ⊆ ((⋃ j ∈ G, S1 j) ∪ (⋃ j ∈ Ba, S2 j)) ∪ ((⋃ j ∈ insert (k / N) St, S3 j) ∪ Kb) := by
    rintro z ⟨hz, x, hx, hzx, hbad⟩
    have hd : dist z x ≤ 1 := by
      rw [dist_eq_norm]
      exact hP.small _ hzx
    have hsite : ∀ j, bf v α N η j x ∈ unitLattice (θ - (bd α N j + π)) (bf v α N η j o) := fun j => fr_mem _ _ hx
    have htile : ∀ j, bf v α N η j z - bf v α N η j x ∈ rot (-(bd α N j + π)) '' P := fun j => by
      rw [bf, bf, fr_sub]
      exact Set.mem_image_of_mem _ hzx
    have hdj : ∀ j, |bf v α N η j z 0 - bf v α N η j x 0| ≤ 1 ∧ |bf v α N η j z 1 - bf v α N η j x 1| ≤ 1 := fun j => by
      have h2 := dist_bf v α N η j z x
      constructor
      · exact (WallPack.abs_coord0_le _ _).trans (by rw [h2]; exact hd)
      · exact (WallPack.abs_coord1_le _ _).trans (by rw [h2]; exact hd)
    rcases hbad with hbad | ⟨p, hp, hxp⟩
    · -- the site isn't inside the hull
      obtain ⟨j, hj, hj'⟩ := hB.cover z hz x hbad hd
      rcases hj' with ⟨hj1, hfl, g1, g2, g3⟩ | ⟨hj1, g1⟩
      · have near : dist z (bv v N j) ≤ N + 8 := by
          have e1 : bf v α N η j (bv v N j) = !₂[(N : ℝ), η] := by
            apply ext2
            · rw [RimBlock.bf_zero]; simp
            · rw [RimBlock.bf_one]; simp
          rw [← dist_bf v α N η j, e1]
          have g4 := hB.below j z hz
          refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
          rw [dist_sq_eq]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          nlinarith
        by_cases hjG : j ∈ G
        · refine Or.inl (Or.inl (Set.mem_biUnion hjG ⟨⟨g1, g2⟩, ⟨by linarith, hB.below j z hz⟩, _, hsite j, htile j, Or.inr ?_⟩))
          by_contra hc
          push Not at hc
          obtain ⟨c1, c2, c3⟩ := hc
          have := abs_le.1 (hdj j).2
          exact hbad (hB.inside j hfl x (by linarith) (by linarith) (by linarith [this.2]) c1.le)
        rcases hcov j hj1 with h2 | h2 | h2 | h2
        · exact absurd h2 hjG
        · exact Or.inl (Or.inr (Set.mem_biUnion h2 ⟨⟨g1, g2⟩, g3, hB.below j z hz⟩))
        · refine Or.inr (Or.inl (Set.mem_biUnion (Finset.mem_insert_of_mem h2) near))
        · exact Or.inr (Or.inr (hK2 z hz x hx hzx hbad j h2 hjG hj1 near))
      · by_cases hjk : j = k / N
        · exact Or.inr (Or.inl (Set.mem_biUnion (Finset.mem_insert.2 (Or.inl hjk)) (g1.trans (by linarith))))
        have hjlt : j < k / N := lt_of_le_of_ne hj hjk
        have hfl : ¬ Flat α N β j := hj1.resolve_left hjk
        rcases hSt j hjlt hfl with h2 | h2
        · exact Or.inr (Or.inl (Set.mem_biUnion (Finset.mem_insert_of_mem h2) (g1.trans (by linarith))))
        · exact Or.inr (Or.inr (hK2 z hz x hx hzx hbad j h2 (fun hjG => hfl (hG j hjG).2) hjlt (by linarith)))
    · rcases Finset.mem_union.1 hp with hp | hp
      · obtain ⟨j, hj, q, hq, rfl⟩ := mem_walls.1 hp
        obtain ⟨⟨a1, a2⟩, a3, a4⟩ := (hV j hj).2 q hq
        have h2 : dist (bf v α N η j x) q < 1 := by
          rw [← bf_bfInv v α N η j q, dist_bf]
          exact hxp
        have h3 := abs_le.1 ((WallPack.abs_coord0_le (bf v α N η j x) q).trans h2.le)
        have h4 := abs_le.1 ((WallPack.abs_coord1_le (bf v α N η j x) q).trans h2.le)
        have h5 := abs_le.1 (hdj j).1
        have h6 := abs_le.1 (hdj j).2
        refine Or.inl (Or.inl (Set.mem_biUnion hj ⟨⟨by linarith [h3.1, h5.1], by linarith [h3.2, h5.2]⟩,
          ⟨by linarith [h4.1, h6.1], hB.below j z hz⟩, _, hsite j, htile j, Or.inl ⟨q, hq, h2⟩⟩))
      · exact Or.inr (Or.inr (hK1 z hz x hx hzx ⟨p, hp, hxp⟩))
  -- the areas
  have hj1 : ∀ j ∈ G, volume (S1 j) ≠ ⊤ := fun j _ => by
    rw [hS1]
    simp only
    rw [vol_bf_preimage]
    refine ne_top_of_le_ne_top (vol_bx_ne_top (-3) (N + 3) (-(B + 3)) η) (measure_mono fun z hz => ⟨hz.1, hz.2.1⟩)
  have hv1 : ∀ j, volume.real (S1 j) = volume.real (jBad v α N B η θ o P (V j) j) := fun j => by
    rw [hS1, measureReal_def, measureReal_def]
    simp only
    rw [vol_bf_preimage]
  have hv2 : ∀ j, volume (S2 j) = volume (bx (-3) (N + 3) (-3) η) := fun j => by
    rw [hS2]
    simp only
    rw [vol_bf_preimage]
  have hj2 : ∀ j ∈ Ba, volume (S2 j) ≠ ⊤ := fun j _ => by
    rw [hv2]
    exact vol_bx_ne_top _ _ _ _
  have hv2' : ∀ j ∈ Ba, volume.real (S2 j) ≤ 8 * N := fun j _ => by
    rw [measureReal_def, hv2, ← measureReal_def, volr_bx (by linarith) (by linarith)]
    nlinarith
  have hj3 : ∀ j ∈ insert (k / N) St, volume (S3 j) ≠ ⊤ := fun j _ => measure_closedBall_lt_top.ne
  have hv3 : ∀ j ∈ insert (k / N) St, volume.real (S3 j) ≤ 4 * (N + 8) ^ 2 := fun j _ => by
    rw [hS3, measureReal_def]
    simp only
    rw [EuclideanSpace.volume_closedBall_fin_two]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (show (0 : ℝ) ≤ N + 8 by linarith)]
    rw [ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]
    exact mul_le_mul_of_nonneg_right Real.pi_le_four (sq_nonneg _)
  have fin : ∀ (S : Finset ℕ) (T : ℕ → Set ℝ²), (∀ j ∈ S, volume (T j) ≠ ⊤) → volume (⋃ j ∈ S, T j) ≠ ⊤ := fun S T hT =>
    ((measure_biUnion_finset_le S T).trans_lt (ENNReal.sum_lt_top.2 fun j hj => (hT j hj).lt_top)).ne
  have f1 := fin _ _ hj1
  have f2 := fin _ _ hj2
  have f3 := fin _ _ hj3
  have a0 : volume.real (badArea A θ o P (W ∪ K)) ≤ ∑ j ∈ G, volume.real (S1 j) + ∑ j ∈ Ba, volume.real (S2 j) +
      (∑ j ∈ insert (k / N) St, volume.real (S3 j) + volume.real Kb) := by
    refine (measureReal_mono hsub (measure_union_ne_top (measure_union_ne_top f1 f2) (measure_union_ne_top f3 hKb))).trans ?_
    refine (measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
      ((measureReal_union_le _ _).trans (add_le_add_left ?_ _)))
    · exact measureReal_biUnion_finset_le _ _
    · exact measureReal_biUnion_finset_le _ _
    · exact measureReal_biUnion_finset_le _ _
  have a1 : ∑ j ∈ G, volume.real (S1 j) ≤ √3 / 2 * ∑ j ∈ G, ((V j).card : ℝ) + ∑ j ∈ G, N * r j - √3 / 4 * (N * G.card) := by
    refine (Finset.sum_le_sum fun j hj => (hv1 j).le.trans (hr j hj)).trans (le_of_eq ?_)
    simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    ring
  have a2 : ∑ j ∈ Ba, volume.real (S2 j) ≤ Ba.card * (8 * N) := by
    refine (Finset.sum_le_sum hv2').trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have a3 : ∑ j ∈ insert (k / N) St, volume.real (S3 j) ≤ (St.card + 1) * (4 * (N + 8) ^ 2) := by
    refine (Finset.sum_le_sum hv3).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have : ((insert (k / N) St).card : ℝ) ≤ St.card + 1 := by exact_mod_cast Finset.card_insert_le _ _
    exact mul_le_mul_of_nonneg_right this (by positivity)
  -- the number of sides
  have hk : (k : ℝ) ≤ N * (G.card + Ba.card + St.card + In.card + 1) := by
    have h2 : k / N ≤ G.card + Ba.card + St.card + In.card := by
      have h3 : Finset.range (k / N) ⊆ ((G ∪ Ba) ∪ St) ∪ In := fun j hj => by
        have := hcov j (Finset.mem_range.1 hj)
        simp only [Finset.mem_union]
        tauto
      have h4 := Finset.card_le_card h3
      rw [Finset.card_range] at h4
      have h5 := Finset.card_union_le ((G ∪ Ba) ∪ St) In
      have h6 := Finset.card_union_le (G ∪ Ba) St
      have h7 := Finset.card_union_le G Ba
      omega
    have h3 : k < N * (k / N + 1) := Nat.lt_mul_div_succ k (by omega)
    have h4 : N * (k / N + 1) ≤ N * (G.card + Ba.card + St.card + In.card + 1) := Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast h3.le.trans h4
  have h3a : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h30 : 0 ≤ √3 := Real.sqrt_nonneg 3
  push_cast at h1
  have hk2 := mul_le_mul_of_nonneg_left hk (show 0 ≤ √3 / 4 by linarith)
  clear hsub hS1 hS2 hS3 hv1 hv2 hj1 hj2 hj3 hv2' hv3 f1 f2 f3 fin hK1 hK2 hr hcov hSt hsep hWK hKw hKs hKi
  generalize volume.real (badArea A θ o P (W ∪ K)) = b at *
  generalize ∑ j ∈ G, volume.real (S1 j) = s1 at *
  generalize ∑ j ∈ Ba, volume.real (S2 j) = s2 at *
  generalize ∑ j ∈ insert (k / N) St, volume.real (S3 j) = s3 at *
  generalize ∑ j ∈ G, ((V j).card : ℝ) = vs at *
  generalize ∑ j ∈ G, (N : ℝ) * r j = rs at *
  generalize volume.real Kb = kb at *
  have p1 : (0 : ℝ) ≤ Ba.card := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ St.card := Nat.cast_nonneg _
  generalize (G.card : ℝ) = g at *
  generalize (Ba.card : ℝ) = ba at *
  generalize (St.card : ℝ) = st at *
  generalize (In.card : ℝ) = i at *
  generalize (K.card : ℝ) = kc at *
  have q1 : √3 / 4 * (N * ba) ≤ N * ba := by nlinarith [mul_nonneg (show (0 : ℝ) ≤ N by linarith) p1]
  have q2 : √3 / 4 * (N * (st + 1)) ≤ (st + 1) * (N + 8) ^ 2 := by
    have : √3 / 4 * (N * (st + 1)) ≤ N * (st + 1) := by nlinarith [mul_nonneg (show (0 : ℝ) ≤ N by linarith) (show 0 ≤ st + 1 by linarith)]
    nlinarith
  have q3 : √3 / 4 * (N * (g + ba + st + i + 1)) = √3 / 4 * (N * g) + √3 / 4 * (N * ba) + √3 / 4 * (N * (st + 1)) + √3 / 4 * (N * i) := by ring
  rw [q3] at hk2
  have q4 : √3 / 4 * ((k : ℝ) + 2) = √3 / 4 * k + √3 / 2 := by ring
  have q5 : √3 / 2 * (vs + kc) = √3 / 2 * vs + √3 / 2 * kc := by ring
  rw [q4, q5] at h1
  linarith

end

end

end E99Hoop.Exchange
