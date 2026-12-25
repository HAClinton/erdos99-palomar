module

public import Erdos99Lean.Sides

@[expose] public section

/-!
# Erdős 99 in Lean, stage 3: the rotation system, face walks as σ-orbits, one walk per face

Workspace file `data/erdos-99/lean/Erdos99Lean/Walk.lean` (stage 3, sixth push, 2026-12-04).
Built against formal-conjectures at the pin of `repo/data/catalog.json` (Lean v4.33.1).

## Credit

Uses, from the Factory Droid chain (`factory-ahmet-demirbas/erdos99-reduction`, commit `6ac62e9`,
Apache-2.0; their `NOTICE` credits N. Stewart's Erdos-99-Partial, Apache-2.0), vendored unchanged in
`data/erdos-99/lean/vendor/factory/`: the plane-graph layer of `Reduction.Core01`
(`EstablishedExternalResults.IsPlaneGraph` and its fields, `drawing`, `faces`, `bdryEdges`, `wc`,
`IsForestE`, `edgeSeg_mk`, `mem_faces_iff`) and its theorems `IsPlaneGraph.mono`, `isClosed_drawing`,
`not_forest_bdryEdges` (a face that misses some point off the drawing has a non-forest set of boundary
edges), `exists_leaf`, `leaf_data`, `faces_finite`, `reach_symm`. None is stated with `Core01`'s
redefined `Erdos99.IsOptimal`, and none is one of the 30 trap declarations of `Core03`. Push 5's
`Sides.lean` gives left faces (`leftFace`), components (`numComps`) and Euler with components.

## Setting and words

A plane graph is `(V, E)` with `EstablishedExternalResults.IsPlaneGraph V E` (vertices in `ℂ`, edges
straight segments meeting only at shared ends). A **dart** is an ordered pair `(a, b)` with
`s(a, b) ∈ E` (the edge directed from `a` to `b`).

* `Reach σ d e`: `e` is on the forward orbit of `d` under `σ` (`e = σ^[n] d` for some `n`).
* `orbitIn σ D d`, `numOrbits σ D`: the orbit of `d` inside the finite set `D`, and the number of
  orbits.
* `ang v x = arg (x - v)`: the direction of `x` seen from `v`, in `(-π, π]`.
* `nbrs V E v`: the neighbours of `v`.
* `IsCwSucc N v u w`, `rotCw V E v u`: **the rotation system**: `w` is the neighbour met first when the
  ray `v → u` turns clockwise: the neighbour with the largest angle below `u`'s, or, if none is below,
  the neighbour with the largest angle of all (so at a vertex of degree 1, `rotCw v u = u`).
* `darts V E`, `faceSucc V E`: the darts, and **the face-tracing map `σ (u → v) = (v → rotCw v u)`**.
* `sector v r lo hi`: the open polar sector at `v` of radius `r` and angles in `(lo, hi)`.
* `faceDart V E f`: a dart with left face `f` (chosen).

## Registry rows covered (`data/erdos-99/CONFIRMED.md`)

None alone: this file is the walk layer that `OuterWalk.lean` uses for `SCOPE:§2.2` (nesting; one walk
per face for every face, bounded or not, of a connected plane graph), `WALLS2:Z2′` (i) and `KCOUNT:K′`
(a) (the outer walk), and the Euler step of methods row A5 (Euler counting through a rotation system).

## Theorems, in plain words

Orbits of a map on a finite set:
* `reach_refl`, `reach_trans`, `reach_apply`, `reach_iterate`: reachability is a preorder, and `σ d`,
  `σ^[n] d` are reached from `d`.
* `exists_period`, `reach_symm'`: for `σ` mapping `D` into itself injectively, every `d ∈ D` returns to
  itself, so reachability is symmetric on `D`.
* `mem_orbitIn`, `self_mem_orbitIn`, `orbitIn_eq_of_reach`, `reach_of_orbitIn_eq`: orbits are the
  classes of reachability.
* `card_le_numOrbits`, `exists_label_of_numOrbits_le`: orbits labelled injectively by a finite set `F`
  number at least `|F|`; if at most `|F|`, every orbit has a label.
* `numOrbits_le_one`: one orbit if every point is reached from one point.
* `iterate_eq_of_avoid`, `numOrbits_splice`: **the splice count**: if `σ'` on `D' ⊆ D` agrees with `σ`
  off a non-empty set `P` and every point of `D \ D'` is reached from `P`, then
  `#orbits(σ) + 1 ≤ #orbits(σ') + |P|`.
The rotation system:
* `mem_nbrs`, `mem_nbrs_of_mem`: neighbours.
* `polar_ang`, `mem_segment_of_ang_eq`, `ang_injOn`: polar form; two points in one direction from `v`
  lie on one ray; so neighbours have different directions (no edge passes through a vertex).
* `exists_isCwSucc`, `IsCwSucc.unique`, `IsCwSucc.inj`, `IsCwSucc.mono`, `IsCwSucc.eq_of_self`,
  `isCwSucc_of_subsingleton`: the clockwise successor exists, is unique, is injective in `u`, survives
  passing to fewer neighbours, is `u` itself only at degree 1, and is `u` at degree 1.
* `isCwSucc_rotCw`, `rotCw_eq`, `rotCw_mem`, `rotCw_of_subgraph`: `rotCw` is it; it is a neighbour; in
  a plane subgraph keeping `u` and `rotCw v u` it is the same.
Darts and σ:
* `mem_darts`, `faceSucc_fst`, `faceSucc_mapsTo`, `faceSucc_injOn`, `faceSucc_surj`: σ maps darts to
  darts, starts where the dart ended, and is a bijection of the darts.
The sector lemma (step 1):
* `exists_local_radius`: near a vertex `v` the drawing is `v` and the segments to its neighbours.
* `isPreconnected_sector`, `mem_sector`, `sector_subset_compl`: a sector is connected; a sector with no
  edge direction in it misses the drawing near `v`.
* `ang_gt`, `ang_le`, `exp_add_two_pi`, `eq_add_int_of_exp_eq`, `gap_of_lt`, `gap_of_min`: the angular
  gap between `rotCw v u` and `u` holds no edge direction (also when it wraps past `π`, the full turn
  at degree 1 included).
* `exists_sector_left`, `exists_sector_right`, `sector_subset_leftFace`: that sector holds points just
  left of `u → v` and just left of `v → rotCw v u`, so it lies in one face.
* `leftFace_rotCw`, `leftFace_faceSucc`, `leftFace_iterate`, `leftFace_of_reach`: **σ keeps the left
  face**: `leftFace (v → rotCw v u) = leftFace (u → v)`, so every orbit lies in one face.
* `exists_leftFace_of_near`: every point near a vertex `v`, off the drawing, is left of some dart
  `u → v` (the sectors cover a small punctured disc).
One walk per face (step 2):
* `numOrbits_subgraph`, `rotCw_ne_self`, `eq_of_not_mem_darts`: the splice count for a plane subgraph.
* `numOrbits_erase_cycle`, `numOrbits_erase_leaf`: removing an edge whose ends stay joined adds at
  most one orbit back; removing a leaf with its edge loses none.
* `reach_of_numComps_eq_one`: in a graph with one component any two vertices are joined.
* `numOrbits_add_card_le`: **`#orbits + |V| ≤ |E| + 2` for a connected plane graph with an edge**.
* `exists_dart_of_face`, `faceDart_spec`: every face of a plane graph with an edge is the left face of
  some dart (from the Factory's `not_forest_bdryEdges` when there is a second face).
* `numOrbits_eq_and_reach`: **one walk per face**: in a connected plane graph with an edge,
  `#orbits = #faces`, and two darts with the same left face lie on one orbit.

Dialect: the site checker's (`context/checker-rules.md`); stage 3 is private.
-/

open scoped Classical

namespace Erdos99Lean

/- ### Orbits of a map on a finite set -/

section Orbits

variable {α : Type*}

/-- `e` lies on the forward orbit of `d` under `σ`. -/
def Reach (σ : α → α) (d e : α) : Prop := ∃ n : ℕ, σ^[n] d = e

theorem reach_refl (σ : α → α) (d : α) : Reach σ d d := ⟨0, rfl⟩

theorem reach_trans {σ : α → α} {a b c : α} (h1 : Reach σ a b) (h2 : Reach σ b c) : Reach σ a c := by
  obtain ⟨m, rfl⟩ := h1
  obtain ⟨n, rfl⟩ := h2
  exact ⟨n + m, by rw [Function.iterate_add_apply]⟩

theorem reach_apply (σ : α → α) (d : α) : Reach σ d (σ d) := ⟨1, rfl⟩

theorem reach_iterate (σ : α → α) (d : α) (n : ℕ) : Reach σ d (σ^[n] d) := ⟨n, rfl⟩

/-- A map that sends a finite set into itself and is injective on it is periodic there. -/
theorem exists_period {σ : α → α} {D : Finset α} (hmaps : Set.MapsTo σ D D) (hinj : Set.InjOn σ D)
    {d : α} (hd : d ∈ D) : ∃ m, 0 < m ∧ σ^[m] d = d := by
  obtain ⟨i, -, j, -, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (D.card + 1)) (t := D) (by simp) (f := fun k => σ^[k] d)
    (fun k _ => (hmaps.iterate k) hd)
  rcases lt_or_gt_of_ne hij with h | h
  · refine ⟨j - i, by omega, ?_⟩
    have h2 : σ^[i] (σ^[j - i] d) = σ^[i] d := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' h.le]
      exact heq.symm
    exact (hinj.iterate hmaps i) ((hmaps.iterate _) hd) hd h2
  · refine ⟨i - j, by omega, ?_⟩
    have h2 : σ^[j] (σ^[i - j] d) = σ^[j] d := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' h.le]
      exact heq
    exact (hinj.iterate hmaps j) ((hmaps.iterate _) hd) hd h2

/-- On a finite set where `σ` is a bijection, lying on one orbit is symmetric. -/
theorem reach_symm' {σ : α → α} {D : Finset α} (hmaps : Set.MapsTo σ D D) (hinj : Set.InjOn σ D)
    {d e : α} (hd : d ∈ D) (h : Reach σ d e) : Reach σ e d := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨m, hm, hmd⟩ := exists_period hmaps hinj hd
  have hk : ∀ k, σ^[m * k] d = d := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply, hmd, ih]
  refine ⟨m * n - n, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left n hm), hk]

/-- The orbit of `d` in `D`: the points of `D` on the forward orbit of `d`. -/
noncomputable def orbitIn (σ : α → α) (D : Finset α) (d : α) : Finset α :=
  D.filter (fun e => Reach σ d e)

/-- The number of orbits of `σ` on `D`. -/
noncomputable def numOrbits (σ : α → α) (D : Finset α) : ℕ := (D.image (orbitIn σ D)).card

theorem mem_orbitIn {σ : α → α} {D : Finset α} {d e : α} :
    e ∈ orbitIn σ D d ↔ e ∈ D ∧ Reach σ d e := Finset.mem_filter

theorem self_mem_orbitIn {σ : α → α} {D : Finset α} {d : α} (hd : d ∈ D) : d ∈ orbitIn σ D d :=
  mem_orbitIn.2 ⟨hd, reach_refl σ d⟩

theorem orbitIn_eq_of_reach {σ : α → α} {D : Finset α} (hmaps : Set.MapsTo σ D D)
    (hinj : Set.InjOn σ D) {d e : α} (hd : d ∈ D) (h : Reach σ d e) :
    orbitIn σ D e = orbitIn σ D d := by
  ext x
  rw [mem_orbitIn, mem_orbitIn]
  constructor
  · rintro ⟨hx, hex⟩
    exact ⟨hx, reach_trans h hex⟩
  · rintro ⟨hx, hdx⟩
    exact ⟨hx, reach_trans (reach_symm' hmaps hinj hd h) hdx⟩

theorem reach_of_orbitIn_eq {σ : α → α} {D : Finset α} {d e : α} (he : e ∈ D)
    (h : orbitIn σ D d = orbitIn σ D e) : Reach σ d e := by
  have h1 : e ∈ orbitIn σ D e := self_mem_orbitIn he
  rw [← h] at h1
  exact (mem_orbitIn.1 h1).2

/-- Orbits labelled injectively by a finite set `F` number at least `|F|`. -/
theorem card_le_numOrbits {β : Type*} {σ : α → α} {D : Finset α} {F : Finset β}
    {φ : β → Finset α} (hinj : Set.InjOn φ F) (hφ : ∀ f ∈ F, ∃ d ∈ D, orbitIn σ D d = φ f) :
    F.card ≤ numOrbits σ D := by
  unfold numOrbits
  rw [← Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  intro O hO
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hO
  obtain ⟨d, hd, hdf⟩ := hφ f hf
  exact Finset.mem_image.2 ⟨d, hd, hdf⟩

/-- If moreover there are at most `|F|` orbits, every orbit carries a label. -/
theorem exists_label_of_numOrbits_le {β : Type*} {σ : α → α} {D : Finset α} {F : Finset β}
    {φ : β → Finset α} (hinj : Set.InjOn φ F) (hφ : ∀ f ∈ F, ∃ d ∈ D, orbitIn σ D d = φ f)
    (hle : numOrbits σ D ≤ F.card) {d : α} (hd : d ∈ D) : ∃ f ∈ F, φ f = orbitIn σ D d := by
  have hsub : F.image φ ⊆ D.image (orbitIn σ D) := by
    intro O hO
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hO
    obtain ⟨d, hd, hdf⟩ := hφ f hf
    exact Finset.mem_image.2 ⟨d, hd, hdf⟩
  have heq : F.image φ = D.image (orbitIn σ D) := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injOn hinj]
    exact hle
  have hmem : orbitIn σ D d ∈ F.image φ := by
    rw [heq]
    exact Finset.mem_image_of_mem _ hd
  exact Finset.mem_image.1 hmem

/-- If every point of `D` is on the orbit of `d0`, there is at most one orbit. -/
theorem numOrbits_le_one {σ : α → α} {D : Finset α} (hmaps : Set.MapsTo σ D D)
    (hinj : Set.InjOn σ D) {d0 : α} (hd0 : d0 ∈ D) (h : ∀ e ∈ D, Reach σ d0 e) :
    numOrbits σ D ≤ 1 := by
  unfold numOrbits
  rw [Finset.card_le_one]
  intro O1 h1 O2 h2
  obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.1 h1
  obtain ⟨e2, he2, rfl⟩ := Finset.mem_image.1 h2
  rw [orbitIn_eq_of_reach hmaps hinj hd0 (h e1 he1), orbitIn_eq_of_reach hmaps hinj hd0 (h e2 he2)]

/-- Where `σ` agrees with `σ'` along the first `n` steps of a `σ'`-orbit, the iterates agree. -/
theorem iterate_eq_of_avoid {σ σ' : α → α} {D' P : Finset α} (hmaps' : Set.MapsTo σ' D' D')
    (hagree : ∀ x ∈ D', x ∉ P → σ x = σ' x) {d : α} (hd : d ∈ D') :
    ∀ n, (∀ k < n, σ'^[k] d ∉ P) → σ^[n] d = σ'^[n] d := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih (fun k hk => h k (by omega))]
    exact hagree _ ((hmaps'.iterate n) hd) (h n (by omega))

/-- **The splice count.** `σ` is a bijection of the finite set `D`, `σ'` maps `D' ⊆ D` into itself,
the two agree on `D'` off a non-empty set `P ⊆ D'`, and every point of `D ∖ D'` is on the
`σ`-orbit of a point of `P`. Then `#orbits(σ) + 1 ≤ #orbits(σ') + |P|`. -/
theorem numOrbits_splice {σ σ' : α → α} {D D' P : Finset α}
    (hDD : D' ⊆ D) (hmaps : Set.MapsTo σ D D) (hinj : Set.InjOn σ D)
    (hmaps' : Set.MapsTo σ' D' D') (hP : P ⊆ D') (hPne : P.Nonempty)
    (hagree : ∀ x ∈ D', x ∉ P → σ x = σ' x)
    (hnew : ∀ x ∈ D, x ∉ D' → ∃ p ∈ P, Reach σ p x) :
    numOrbits σ D + 1 ≤ numOrbits σ' D' + P.card := by
  obtain ⟨p0, hp0⟩ := hPne
  set Q := D'.filter (fun d => ∀ p ∈ P, ¬ Reach σ' d p) with hQ
  have hQeq : ∀ d ∈ Q, orbitIn σ D d = orbitIn σ' D' d := by
    intro d hdQ
    obtain ⟨hd, hav⟩ := Finset.mem_filter.1 hdQ
    have hit : ∀ n, σ^[n] d = σ'^[n] d := fun n => iterate_eq_of_avoid hmaps' hagree hd n
      (fun k _ hk => hav _ hk ⟨k, rfl⟩)
    ext e
    rw [mem_orbitIn, mem_orbitIn]
    constructor
    · rintro ⟨-, n, rfl⟩
      exact ⟨by rw [hit n]; exact (hmaps'.iterate n) hd, n, (hit n).symm⟩
    · rintro ⟨he, n, rfl⟩
      exact ⟨hDD he, n, hit n⟩
  have hsub : D.image (orbitIn σ D) ⊆ P.image (orbitIn σ D) ∪ Q.image (orbitIn σ' D') := by
    intro O hO
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hO
    by_cases h : ∃ p ∈ P, Reach σ d p
    · obtain ⟨p, hp, hdp⟩ := h
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨p, hp, orbitIn_eq_of_reach hmaps hinj hd hdp⟩)
    · push Not at h
      have hdD' : d ∈ D' := by
        by_contra hn
        obtain ⟨p, hp, hpd⟩ := hnew d hd hn
        exact h p hp (reach_symm' hmaps hinj (hDD (hP hp)) hpd)
      have hdQ : d ∈ Q := by
        refine Finset.mem_filter.2 ⟨hdD', fun p hp hdp => ?_⟩
        obtain ⟨n0, hn0⟩ := hdp
        have hex : ∃ n, σ'^[n] d ∈ P := ⟨n0, hn0 ▸ hp⟩
        have hspec := Nat.find_spec hex
        have hmin : ∀ k < Nat.find hex, σ'^[k] d ∉ P := fun k hk => Nat.find_min hex hk
        have heq := iterate_eq_of_avoid hmaps' hagree hdD' _ hmin
        exact h _ hspec ⟨_, heq⟩
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨d, hdQ, (hQeq d hdQ).symm⟩)
  have hQsub : Q.image (orbitIn σ' D') ⊆ (D'.image (orbitIn σ' D')).erase (orbitIn σ' D' p0) := by
    intro O hO
    obtain ⟨d, hdQ, rfl⟩ := Finset.mem_image.1 hO
    obtain ⟨hd, hav⟩ := Finset.mem_filter.1 hdQ
    refine Finset.mem_erase.2 ⟨fun heq => ?_, Finset.mem_image_of_mem _ hd⟩
    exact hav p0 hp0 (reach_of_orbitIn_eq (hP hp0) heq)
  have hmem : orbitIn σ' D' p0 ∈ D'.image (orbitIn σ' D') := Finset.mem_image_of_mem _ (hP hp0)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (P.image (orbitIn σ D)) (Q.image (orbitIn σ' D'))
  have h3 := Finset.card_image_le (s := P) (f := orbitIn σ D)
  have h4 := Finset.card_le_card hQsub
  rw [Finset.card_erase_of_mem hmem] at h4
  have h5 := Finset.card_pos.2 ⟨_, hmem⟩
  unfold numOrbits
  omega

end Orbits

/- ### Directions, neighbours, the rotation system -/


/-- The angle (`Complex.arg`, in `(-π, π]`) of the direction from `v` to `x`. -/
noncomputable def ang (v x : ℂ) : ℝ := Complex.arg (x - v)

/-- The neighbours of `v` in the graph `(V, E)`. -/
noncomputable def nbrs (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (v : ℂ) : Finset ℂ :=
  V.filter (fun x => s(v, x) ∈ E)

theorem mem_nbrs {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {v x : ℂ} :
    x ∈ nbrs V E v ↔ x ∈ V ∧ s(v, x) ∈ E := Finset.mem_filter

theorem mem_nbrs_of_mem {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) {v x : ℂ}
    (he : s(v, x) ∈ E) : x ∈ nbrs V E v :=
  mem_nbrs.2 ⟨hP.mem_V _ he x (Sym2.mem_mk_right _ _), he⟩

/-- The polar form of `x - v`. -/
theorem polar_ang (v x : ℂ) : (‖x - v‖ : ℂ) * Complex.exp (ang v x * Complex.I) = x - v :=
  Complex.norm_mul_exp_arg_mul_I (x - v)

/-- Two points in the same direction from `v`: the nearer lies on the segment to the farther. -/
theorem mem_segment_of_ang_eq {v a b : ℂ} (hab : ‖a - v‖ ≤ ‖b - v‖) (hb : b ≠ v)
    (h : ang v a = ang v b) : a ∈ segment ℝ v b := by
  have hbpos : 0 < ‖b - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hb)
  set t := ‖a - v‖ / ‖b - v‖ with ht
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hbpos]; exact hab
  have ht0 : 0 ≤ t := by positivity
  refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
  have ha := polar_ang v a
  have hb' := polar_ang v b
  rw [h] at ha
  set e := Complex.exp (ang v b * Complex.I)
  have htn : (t : ℂ) * ‖b - v‖ = ‖a - v‖ := by
    have : (‖b - v‖ : ℂ) ≠ 0 := by exact_mod_cast hbpos.ne'
    rw [ht]
    push_cast
    field_simp
  simp only [Complex.real_smul]
  push_cast
  linear_combination (-(t : ℂ)) * hb' + ha + e * htn

/-- A plane graph has no two neighbours of `v` in one direction. -/
theorem ang_injOn {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) (v : ℂ) :
    Set.InjOn (ang v) (nbrs V E v) := by
  intro a ha b hb h
  have ha' := mem_nbrs.1 ha
  have hb' := mem_nbrs.1 hb
  have hav : a ≠ v := (ne_of_mem_edges hP ha'.2).symm
  have hbv : b ≠ v := (ne_of_mem_edges hP hb'.2).symm
  rcases le_total ‖a - v‖ ‖b - v‖ with hle | hle
  · have hseg := mem_segment_of_ang_eq hle hbv h
    have hm := hP.vertex_mem _ hb'.2 a ha'.1 (by rw [EstablishedExternalResults.edgeSeg_mk]; exact hseg)
    rcases Sym2.mem_iff.1 hm with h1 | h1
    · exact absurd h1 hav
    · exact h1
  · have hseg := mem_segment_of_ang_eq hle hav h.symm
    have hm := hP.vertex_mem _ ha'.2 b hb'.1 (by rw [EstablishedExternalResults.edgeSeg_mk]; exact hseg)
    rcases Sym2.mem_iff.1 hm with h1 | h1
    · exact absurd h1 hbv
    · exact h1.symm

/-- `w` is the **clockwise successor** of `u` around `v` among the points of `N`: the first point of
`N` met when the ray from `v` through `u` turns clockwise. In angles: `w` has the largest angle
below `u`'s, or, when no point of `N` has a smaller angle than `u`, the largest angle of all. -/
def IsCwSucc (N : Finset ℂ) (v u w : ℂ) : Prop :=
  w ∈ N ∧ ((ang v w < ang v u ∧ ∀ x ∈ N, ang v x < ang v u → ang v x ≤ ang v w) ∨
    ((∀ x ∈ N, ang v u ≤ ang v x) ∧ ∀ x ∈ N, ang v x ≤ ang v w))

theorem exists_isCwSucc {N : Finset ℂ} {v u : ℂ} (hu : u ∈ N) : ∃ w, IsCwSucc N v u w := by
  by_cases h : ∃ x ∈ N, ang v x < ang v u
  · obtain ⟨x0, hx0, hlt0⟩ := h
    obtain ⟨w, hw, hmax⟩ := (N.filter (fun x => ang v x < ang v u)).exists_max_image (ang v)
      ⟨x0, Finset.mem_filter.2 ⟨hx0, hlt0⟩⟩
    obtain ⟨hwN, hwlt⟩ := Finset.mem_filter.1 hw
    exact ⟨w, hwN, Or.inl ⟨hwlt, fun x hx hxlt => hmax x (Finset.mem_filter.2 ⟨hx, hxlt⟩)⟩⟩
  · push Not at h
    obtain ⟨w, hw, hmax⟩ := N.exists_max_image (ang v) ⟨u, hu⟩
    exact ⟨w, hw, Or.inr ⟨h, hmax⟩⟩

theorem IsCwSucc.unique {N : Finset ℂ} {v u w w' : ℂ} (hinj : Set.InjOn (ang v) N)
    (h : IsCwSucc N v u w) (h' : IsCwSucc N v u w') : w = w' := by
  obtain ⟨hw, h1 | h1⟩ := h <;> obtain ⟨hw', h2 | h2⟩ := h'
  · exact hinj hw hw' (le_antisymm (h2.2 w hw h1.1) (h1.2 w' hw' h2.1))
  · exact absurd (h2.1 w hw) (not_le.2 h1.1)
  · exact absurd (h1.1 w' hw') (not_le.2 h2.1)
  · exact hinj hw hw' (le_antisymm (h2.2 w hw) (h1.2 w' hw'))

theorem IsCwSucc.inj {N : Finset ℂ} {v u u' w : ℂ} (hinj : Set.InjOn (ang v) N) (hu : u ∈ N)
    (hu' : u' ∈ N) (h : IsCwSucc N v u w) (h' : IsCwSucc N v u' w) : u = u' := by
  obtain ⟨-, h1 | h1⟩ := h <;> obtain ⟨-, h2 | h2⟩ := h'
  · rcases lt_trichotomy (ang v u) (ang v u') with hlt | heq | hgt
    · have := h2.2 u hu hlt
      linarith [h1.1]
    · exact hinj hu hu' heq
    · have := h1.2 u' hu' hgt
      linarith [h2.1]
  · have := h2.2 u hu
    linarith [h1.1]
  · have := h1.2 u' hu'
    linarith [h2.1]
  · exact hinj hu hu' (le_antisymm (h1.1 u' hu') (h2.1 u hu))

theorem IsCwSucc.mono {N N' : Finset ℂ} {v u w : ℂ} (h : IsCwSucc N v u w) (hNN : N' ⊆ N)
    (hw : w ∈ N') : IsCwSucc N' v u w := by
  obtain ⟨-, h1 | h1⟩ := h
  · exact ⟨hw, Or.inl ⟨h1.1, fun x hx => h1.2 x (hNN hx)⟩⟩
  · exact ⟨hw, Or.inr ⟨fun x hx => h1.1 x (hNN hx), fun x hx => h1.2 x (hNN hx)⟩⟩

/-- The successor of `u` is `u` itself only when `u` is the only point (a vertex of degree 1). -/
theorem IsCwSucc.eq_of_self {N : Finset ℂ} {v u : ℂ} (hinj : Set.InjOn (ang v) N)
    (h : IsCwSucc N v u u) : ∀ x ∈ N, x = u := by
  obtain ⟨hu, h1 | h1⟩ := h
  · exact absurd h1.1 (lt_irrefl _)
  · intro x hx
    exact hinj hx hu (le_antisymm (h1.2 x hx) (h1.1 x hx))

theorem isCwSucc_of_subsingleton {N : Finset ℂ} {v u : ℂ} (hu : u ∈ N) (h : ∀ x ∈ N, x = u) :
    IsCwSucc N v u u :=
  ⟨hu, Or.inr ⟨fun x hx => by rw [h x hx], fun x hx => by rw [h x hx]⟩⟩

/-- `rotCw V E v u`: the clockwise successor of the neighbour `u` around `v` (the rotation system). -/
noncomputable def rotCw (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (v u : ℂ) : ℂ :=
  Classical.epsilon (IsCwSucc (nbrs V E v) v u)

theorem isCwSucc_rotCw {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {v u : ℂ} (hu : u ∈ nbrs V E v) :
    IsCwSucc (nbrs V E v) v u (rotCw V E v u) :=
  Classical.epsilon_spec (exists_isCwSucc hu)

theorem rotCw_eq {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) {v u w : ℂ}
    (hu : u ∈ nbrs V E v) (h : IsCwSucc (nbrs V E v) v u w) : rotCw V E v u = w :=
  (isCwSucc_rotCw hu).unique (ang_injOn hP v) h

theorem rotCw_mem {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {v u : ℂ} (hu : u ∈ nbrs V E v) :
    rotCw V E v u ∈ nbrs V E v :=
  (isCwSucc_rotCw hu).1

/-- In a subgraph that keeps `u` and the successor of `u` around `t`, the successor is the same. -/
theorem rotCw_of_subgraph {V V' : Finset ℂ} {E E' : Finset (Sym2 ℂ)} (hP' : EstablishedExternalResults.IsPlaneGraph V' E')
    (hV : V' ⊆ V) (hE : E' ⊆ E) {t u : ℂ} (hu : s(t, u) ∈ E') (hw : s(t, rotCw V E t u) ∈ E') :
    rotCw V' E' t u = rotCw V E t u := by
  have hsub : nbrs V' E' t ⊆ nbrs V E t := by
    intro x hx
    obtain ⟨hxV, hxE⟩ := mem_nbrs.1 hx
    exact mem_nbrs.2 ⟨hV hxV, hE hxE⟩
  have hu' := mem_nbrs_of_mem hP' hu
  exact rotCw_eq hP' hu' ((isCwSucc_rotCw (hsub hu')).mono hsub (mem_nbrs_of_mem hP' hw))

/- ### Darts and the face-tracing map -/

/-- The darts (directed edges) of `(V, E)`: ordered pairs `(a, b)` with `s(a, b) ∈ E`. -/
noncomputable def darts (V : Finset ℂ) (E : Finset (Sym2 ℂ)) : Finset (ℂ × ℂ) :=
  (V ×ˢ V).filter (fun d => s(d.1, d.2) ∈ E)

theorem mem_darts {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) {d : ℂ × ℂ} :
    d ∈ darts V E ↔ s(d.1, d.2) ∈ E := by
  unfold darts
  rw [Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h => h.2, fun h => ⟨⟨hP.mem_V _ h _ (Sym2.mem_mk_left _ _),
    hP.mem_V _ h _ (Sym2.mem_mk_right _ _)⟩, h⟩⟩

/-- **The face-tracing map** `σ (u → v) = (v → rotCw v u)`: from a dart, turn clockwise at its head
to the next edge. -/
noncomputable def faceSucc (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (d : ℂ × ℂ) : ℂ × ℂ :=
  (d.2, rotCw V E d.2 d.1)

theorem faceSucc_fst (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (d : ℂ × ℂ) : (faceSucc V E d).1 = d.2 :=
  rfl

theorem faceSucc_mapsTo {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) :
    Set.MapsTo (faceSucc V E) (darts V E) (darts V E) := by
  intro d hd
  have hd' : s(d.2, d.1) ∈ E := by
    rw [Sym2.eq_swap]
    exact (mem_darts hP).1 hd
  have hm := rotCw_mem (mem_nbrs_of_mem hP hd')
  exact (mem_darts hP).2 (mem_nbrs.1 hm).2

theorem faceSucc_injOn {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) :
    Set.InjOn (faceSucc V E) (darts V E) := by
  intro d hd d' hd' h
  have h2 : d.2 = d'.2 := congrArg Prod.fst h
  have hr : rotCw V E d.2 d.1 = rotCw V E d'.2 d'.1 := congrArg Prod.snd h
  have hu : d.1 ∈ nbrs V E d.2 := by
    refine mem_nbrs_of_mem hP ?_
    rw [Sym2.eq_swap]
    exact (mem_darts hP).1 hd
  have hu' : d'.1 ∈ nbrs V E d.2 := by
    refine mem_nbrs_of_mem hP ?_
    rw [h2, Sym2.eq_swap]
    exact (mem_darts hP).1 hd'
  have hs' : IsCwSucc (nbrs V E d.2) d.2 d'.1 (rotCw V E d.2 d.1) := by
    rw [hr, h2]
    rw [h2] at hu'
    exact isCwSucc_rotCw hu'
  have h1 := (isCwSucc_rotCw hu).inj (ang_injOn hP d.2) hu hu' hs'
  exact Prod.ext h1 h2

theorem faceSucc_surj {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) {x : ℂ × ℂ}
    (hx : x ∈ darts V E) : ∃ p ∈ darts V E, faceSucc V E p = x := by
  have himg : (darts V E).image (faceSucc V E) = darts V E :=
    Finset.eq_of_subset_of_card_le (fun y hy => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
      exact faceSucc_mapsTo hP hp)
      (Finset.card_image_of_injOn (faceSucc_injOn hP)).ge
  rw [← himg] at hx
  exact Finset.mem_image.1 hx

/- ### The sector lemma: σ preserves the left face -/

/-- A neighbourhood of a vertex `v` meets the drawing only on the edges at `v`, and holds no other
vertex. -/
theorem exists_local_radius {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) {v : ℂ}
    (hv : v ∈ V) :
    ∃ r > 0, (∀ x ∈ V, x ≠ v → r ≤ dist v x) ∧
      ∀ y ∈ Metric.ball v r, y ∈ EstablishedExternalResults.drawing V E → y = v ∨ ∃ x ∈ nbrs V E v, y ∈ segment ℝ v x := by
  set H := EstablishedExternalResults.drawing (V.erase v) (E.filter (fun e => v ∉ e)) with hH
  have hvH : v ∉ H := by
    rintro (hv' | hv')
    · exact (Finset.notMem_erase v V) hv'
    · obtain ⟨e, he, hve⟩ := Set.mem_iUnion₂.1 hv'
      obtain ⟨heE, hnv⟩ := Finset.mem_filter.1 he
      exact hnv (hP.vertex_mem e heE v hv hve)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (EstablishedExternalResults.isClosed_drawing _ _).isOpen_compl v hvH
  refine ⟨r, hr, fun x hx hxv => ?_, fun y hy hyd => ?_⟩
  · by_contra hlt
    push Not at hlt
    exact hball (Metric.mem_ball.2 (by rw [dist_comm]; exact hlt))
      (Or.inl (Finset.mem_erase.2 ⟨hxv, hx⟩))
  · by_cases hyv : y = v
    · exact Or.inl hyv
    · right
      rcases hyd with hyV | hyE
      · exact absurd (Or.inl (Finset.mem_erase.2 ⟨hyv, hyV⟩)) (hball hy)
      · obtain ⟨e, he, hye⟩ := Set.mem_iUnion₂.1 hyE
        by_cases hve : v ∈ e
        · obtain ⟨x, rfl⟩ : ∃ x, e = s(v, x) := ⟨Sym2.Mem.other hve, (Sym2.other_spec hve).symm⟩
          exact ⟨x, mem_nbrs_of_mem hP he, by rwa [EstablishedExternalResults.edgeSeg_mk] at hye⟩
        · exact absurd (Or.inr (Set.mem_iUnion₂.2 ⟨e, Finset.mem_filter.2 ⟨he, hve⟩, hye⟩))
            (hball hy)

/-- The open sector at `v` of radius `r` between the angles `lo` and `hi`. -/
noncomputable def sector (v : ℂ) (r lo hi : ℝ) : Set ℂ :=
  (fun p : ℝ × ℝ => v + (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ''
    (Set.Ioo 0 r ×ˢ Set.Ioo lo hi)

theorem isPreconnected_sector (v : ℂ) (r lo hi : ℝ) : IsPreconnected (sector v r lo hi) :=
  (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (by fun_prop)

theorem mem_sector {v : ℂ} {r lo hi ρ θ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (hθ : θ ∈ Set.Ioo lo hi) :
    v + (ρ : ℂ) * Complex.exp (θ * Complex.I) ∈ sector v r lo hi :=
  ⟨(ρ, θ), ⟨⟨hρ, hρr⟩, hθ⟩, rfl⟩

/-- A sector of the local radius with no edge direction strictly inside misses the drawing. -/
theorem sector_subset_compl {V : Finset ℂ} {E : Finset (Sym2 ℂ)} {v : ℂ} {r lo hi : ℝ}
    (hloc : ∀ y ∈ Metric.ball v r, y ∈ EstablishedExternalResults.drawing V E → y = v ∨ ∃ x ∈ nbrs V E v, y ∈ segment ℝ v x)
    (hgap : ∀ x ∈ nbrs V E v, ∀ θ ∈ Set.Ioo lo hi,
      Complex.exp (θ * Complex.I) ≠ Complex.exp (ang v x * Complex.I)) :
    sector v r lo hi ⊆ (EstablishedExternalResults.drawing V E)ᶜ := by
  intro y hy hyd
  obtain ⟨⟨ρ, θ⟩, ⟨⟨hρ0, hρr⟩, hθ⟩, rfl⟩ := hy
  change v + (ρ : ℂ) * Complex.exp (θ * Complex.I) ∈ EstablishedExternalResults.drawing V E at hyd
  have hnorm : ‖(ρ : ℂ) * Complex.exp (θ * Complex.I)‖ = ρ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ0.le]
  have hyb : v + (ρ : ℂ) * Complex.exp (θ * Complex.I) ∈ Metric.ball v r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hnorm]
    exact hρr
  rcases hloc _ hyb hyd with h | ⟨x, hx, hseg⟩
  · have h0 : (ρ : ℂ) * Complex.exp (θ * Complex.I) = 0 := by linear_combination h
    rw [h0, norm_zero] at hnorm
    exact lt_irrefl _ (hnorm ▸ hρ0)
  · rw [segment_eq_image'] at hseg
    obtain ⟨l, ⟨hl0, -⟩, hl⟩ := hseg
    simp only [Complex.real_smul] at hl
    have hpol := polar_ang v x
    have h2 : (ρ : ℂ) * Complex.exp (θ * Complex.I) =
        ((l * ‖x - v‖ : ℝ) : ℂ) * Complex.exp (ang v x * Complex.I) := by
      push_cast
      linear_combination -hl - (l : ℂ) * hpol
    have hn : ρ = l * ‖x - v‖ := by
      have h3 := congrArg norm h2
      rw [hnorm, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)] at h3
      exact h3
    have hρne : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
    rw [← hn] at h2
    exact hgap x hx θ hθ (mul_left_cancel₀ hρne h2)

theorem ang_gt (v x : ℂ) : -Real.pi < ang v x := Complex.neg_pi_lt_arg _

theorem ang_le (v x : ℂ) : ang v x ≤ Real.pi := Complex.arg_le_pi _

theorem exp_add_two_pi (θ : ℝ) :
    Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp (θ * Complex.I) :=
  Complex.exp_eq_exp_iff_exists_int.2 ⟨1, by push_cast; ring⟩

theorem eq_add_int_of_exp_eq {θ φ : ℝ}
    (h : Complex.exp (θ * Complex.I) = Complex.exp (φ * Complex.I)) :
    ∃ n : ℤ, θ = φ + n * (2 * Real.pi) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have h2 : ((θ : ℝ) : ℂ) * Complex.I = ((φ + n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    rw [hn]
    push_cast
    ring
  exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h2

/-- The sector between a neighbour `w` and the next neighbour `u` above it (no wrap). -/
theorem gap_of_lt {N : Finset ℂ} {v u w : ℂ} (hmax : ∀ x ∈ N, ang v x < ang v u → ang v x ≤ ang v w) :
    ∀ x ∈ N, ∀ θ ∈ Set.Ioo (ang v w) (ang v u),
      Complex.exp (θ * Complex.I) ≠ Complex.exp (ang v x * Complex.I) := by
  intro x hx θ hθ h
  obtain ⟨n, hn⟩ := eq_add_int_of_exp_eq h
  obtain ⟨h1, h2⟩ := hθ
  have hxl := ang_gt v x
  have hxu := ang_le v x
  have hul := ang_le v u
  have hwl := ang_gt v w
  have hpi := Real.pi_pos
  rcases lt_trichotomy n 0 with hn0 | rfl | hn0
  · have h3 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    linarith
  · have hn' : θ = ang v x := by simpa using hn
    have := hmax x hx (by rw [← hn']; exact h2)
    linarith
  · have h3 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    linarith

/-- The sector that wraps through the angle `π`: from the largest angle `w` to the smallest `u`
plus a full turn. -/
theorem gap_of_min {N : Finset ℂ} {v u w : ℂ} (hmin : ∀ x ∈ N, ang v u ≤ ang v x)
    (hmax : ∀ x ∈ N, ang v x ≤ ang v w) :
    ∀ x ∈ N, ∀ θ ∈ Set.Ioo (ang v w) (ang v u + 2 * Real.pi),
      Complex.exp (θ * Complex.I) ≠ Complex.exp (ang v x * Complex.I) := by
  intro x hx θ hθ h
  obtain ⟨n, hn⟩ := eq_add_int_of_exp_eq h
  obtain ⟨h1, h2⟩ := hθ
  have hxl := ang_gt v x
  have hxu := ang_le v x
  have hul := ang_le v u
  have hwl := ang_gt v w
  have hpi := Real.pi_pos
  have hux := hmin x hx
  have hxw := hmax x hx
  rcases lt_trichotomy n 0 with hn0 | rfl | hn0
  · have h3 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    linarith
  · have hn' : θ = ang v x := by simpa using hn
    linarith
  · rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
    · have hn' : θ = ang v x + 2 * Real.pi := by simpa using hn
      linarith
    · have h3 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      linarith

/-- Points of the sector just below its upper angle (the direction of `u`) lie just left of
`u → v`. -/
theorem exists_sector_left {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) {u v : ℂ}
    (he : s(u, v) ∈ E) {r lo hi : ℝ} (hr : 0 < r) (hlohi : lo < hi)
    (hhi : Complex.exp (hi * Complex.I) = Complex.exp (ang v u * Complex.I)) :
    ∃ y ∈ sector v r lo hi, y ∈ leftFace V E u v := by
  have huv : u ≠ v := ne_of_mem_edges hP he
  have hn : 0 < ‖u - v‖ := norm_pos_iff.2 (sub_ne_zero.2 huv)
  set t := min (r / 2) (‖u - v‖ / 2) with ht
  have ht0 : 0 < t := lt_min (by linarith) (by linarith)
  have htr : t < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htu : t < ‖u - v‖ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hpol := polar_ang v u
  have htn : ((t : ℂ) / (‖u - v‖ : ℂ)) * (‖u - v‖ : ℂ) = t := by
    have : (‖u - v‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have hzseg : v + (t : ℂ) * Complex.exp (hi * Complex.I) ∈ openSegment ℝ u v := by
    rw [openSegment_eq_image']
    refine ⟨1 - t / ‖u - v‖, ⟨?_, ?_⟩, ?_⟩
    · have : t / ‖u - v‖ < 1 := (div_lt_one hn).2 htu
      linarith
    · have : 0 < t / ‖u - v‖ := by positivity
      linarith
    · simp only [Complex.real_smul]
      push_cast
      rw [hhi]
      linear_combination (-(t : ℂ) / (‖u - v‖ : ℂ)) * hpol + Complex.exp (ang v u * Complex.I) * htn
  obtain ⟨ρ, hρ, hloc⟩ := leftFace_local hP he hzseg
  set g : ℝ → ℂ := fun δ => v + (t : ℂ) * Complex.exp (((hi - δ : ℝ) : ℂ) * Complex.I) with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hg0 : g 0 = v + (t : ℂ) * Complex.exp (hi * Complex.I) := by simp [hg]
  obtain ⟨ε, hε, hεg⟩ := Metric.continuous_iff.1 hgc 0 ρ hρ
  set δ := min (ε / 2) (min ((hi - lo) / 2) 1) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (lt_min (by linarith) one_pos)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδh : δ < hi - lo := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨g δ, mem_sector ht0 htr ⟨by linarith, by linarith⟩, hloc _ ?_ ?_⟩
  · rw [← hg0]
    exact hεg δ (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; exact hδε)
  · have hexp : Complex.exp (((hi - δ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (ang v u * Complex.I) * Complex.exp (-(δ : ℂ) * Complex.I) := by
      rw [← hhi, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hw : EstablishedExternalResults.wc u v (g δ) =
        1 - ((t / ‖u - v‖ : ℝ) : ℂ) * Complex.exp (-(δ : ℂ) * Complex.I) := by
      unfold EstablishedExternalResults.wc
      rw [div_eq_iff (sub_ne_zero.2 huv.symm), hg]
      simp only
      rw [hexp]
      push_cast
      linear_combination ((t : ℂ) / (‖u - v‖ : ℂ) * Complex.exp (-(δ : ℂ) * Complex.I)) * hpol -
        (Complex.exp (ang v u * Complex.I) * Complex.exp (-(δ : ℂ) * Complex.I)) * htn
    rw [hw, show (-(δ : ℂ)) = ((-δ : ℝ) : ℂ) by push_cast; ring, Complex.sub_im, Complex.one_im,
      Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    have hs := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_gt_three])
    have hc : 0 < t / ‖u - v‖ := by positivity
    nlinarith

/-- Points of the sector just above its lower angle (the direction of `w`) lie just left of
`v → w`. -/
theorem exists_sector_right {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) {v w : ℂ}
    (he : s(v, w) ∈ E) {r lo hi : ℝ} (hr : 0 < r) (hlohi : lo < hi)
    (hlo : Complex.exp (lo * Complex.I) = Complex.exp (ang v w * Complex.I)) :
    ∃ y ∈ sector v r lo hi, y ∈ leftFace V E v w := by
  have hwv : w ≠ v := (ne_of_mem_edges hP he).symm
  have hn : 0 < ‖w - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hwv)
  set t := min (r / 2) (‖w - v‖ / 2) with ht
  have ht0 : 0 < t := lt_min (by linarith) (by linarith)
  have htr : t < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htw : t < ‖w - v‖ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hpol := polar_ang v w
  have htn : ((t : ℂ) / (‖w - v‖ : ℂ)) * (‖w - v‖ : ℂ) = t := by
    have : (‖w - v‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have hzseg : v + (t : ℂ) * Complex.exp (lo * Complex.I) ∈ openSegment ℝ v w := by
    rw [openSegment_eq_image']
    refine ⟨t / ‖w - v‖, ⟨by positivity, (div_lt_one hn).2 htw⟩, ?_⟩
    simp only [Complex.real_smul]
    push_cast
    rw [hlo]
    linear_combination (-(t : ℂ) / (‖w - v‖ : ℂ)) * hpol + Complex.exp (ang v w * Complex.I) * htn
  obtain ⟨ρ, hρ, hloc⟩ := leftFace_local hP he hzseg
  set g : ℝ → ℂ := fun δ => v + (t : ℂ) * Complex.exp (((lo + δ : ℝ) : ℂ) * Complex.I) with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hg0 : g 0 = v + (t : ℂ) * Complex.exp (lo * Complex.I) := by simp [hg]
  obtain ⟨ε, hε, hεg⟩ := Metric.continuous_iff.1 hgc 0 ρ hρ
  set δ := min (ε / 2) (min ((hi - lo) / 2) 1) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (lt_min (by linarith) one_pos)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδh : δ < hi - lo := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨g δ, mem_sector ht0 htr ⟨by linarith, by linarith⟩, hloc _ ?_ ?_⟩
  · rw [← hg0]
    exact hεg δ (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; exact hδε)
  · have hexp : Complex.exp (((lo + δ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (ang v w * Complex.I) * Complex.exp ((δ : ℂ) * Complex.I) := by
      rw [← hlo, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hw : EstablishedExternalResults.wc v w (g δ) =
        ((t / ‖w - v‖ : ℝ) : ℂ) * Complex.exp ((δ : ℂ) * Complex.I) := by
      unfold EstablishedExternalResults.wc
      rw [div_eq_iff (sub_ne_zero.2 hwv), hg]
      simp only
      rw [hexp]
      push_cast
      linear_combination ((t : ℂ) / (‖w - v‖ : ℂ) * Complex.exp ((δ : ℂ) * Complex.I)) * hpol -
        (Complex.exp (ang v w * Complex.I) * Complex.exp ((δ : ℂ) * Complex.I)) * htn
    rw [hw, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    have hs := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_gt_three])
    have hc : 0 < t / ‖w - v‖ := by positivity
    positivity

/-- A sector at `v` whose upper angle is the direction of `u`, of the local radius, with no edge
direction strictly inside, lies in the face left of `u → v`. -/
theorem sector_subset_leftFace {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    {u v : ℂ} (he : s(u, v) ∈ E) {r lo hi : ℝ} (hr : 0 < r)
    (hloc : ∀ y ∈ Metric.ball v r, y ∈ EstablishedExternalResults.drawing V E → y = v ∨ ∃ x ∈ nbrs V E v, y ∈ segment ℝ v x)
    (hlohi : lo < hi) (hhi : Complex.exp (hi * Complex.I) = Complex.exp (ang v u * Complex.I))
    (hgap : ∀ x ∈ nbrs V E v, ∀ θ ∈ Set.Ioo lo hi,
      Complex.exp (θ * Complex.I) ≠ Complex.exp (ang v x * Complex.I)) :
    sector v r lo hi ⊆ leftFace V E u v := by
  have hsub := sector_subset_compl hloc hgap
  obtain ⟨y1, hy1S, hy1⟩ := exists_sector_left hP he hr hlohi hhi
  have hS := (isPreconnected_sector v r lo hi).subset_connectedComponentIn hy1S hsub
  have hF : connectedComponentIn (EstablishedExternalResults.drawing V E)ᶜ y1 = leftFace V E u v :=
    face_eq_of_mem (EstablishedExternalResults.mem_faces_iff.2 ⟨y1, hsub hy1S, rfl⟩) (leftFace_mem_faces hP he)
      (mem_connectedComponentIn (hsub hy1S)) hy1
  rw [← hF]
  exact hS

/-- **The sector lemma.** For a dart `u → v` of a plane graph and `w = rotCw v u`, the face left of
`v → w` is the face left of `u → v` (the sector turning clockwise from `v → u` to `v → w` misses
the drawing near `v`; at a vertex of degree 1 it is the full turn and `w = u`). -/
theorem leftFace_rotCw {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) {u v : ℂ}
    (he : s(u, v) ∈ E) : leftFace V E v (rotCw V E v u) = leftFace V E u v := by
  have hv : v ∈ V := hP.mem_V _ he v (Sym2.mem_mk_right _ _)
  have hu : u ∈ nbrs V E v := mem_nbrs_of_mem hP (by rw [Sym2.eq_swap]; exact he)
  obtain ⟨r, hr, -, hloc⟩ := exists_local_radius hP hv
  have hw := isCwSucc_rotCw hu
  have hwE : s(v, rotCw V E v u) ∈ E := (mem_nbrs.1 hw.1).2
  obtain ⟨lo, hi, hlohi, hlo, hhi, hgap⟩ : ∃ lo hi : ℝ, lo < hi ∧
      Complex.exp (lo * Complex.I) = Complex.exp (ang v (rotCw V E v u) * Complex.I) ∧
      Complex.exp (hi * Complex.I) = Complex.exp (ang v u * Complex.I) ∧
      ∀ x ∈ nbrs V E v, ∀ θ ∈ Set.Ioo lo hi,
        Complex.exp (θ * Complex.I) ≠ Complex.exp (ang v x * Complex.I) := by
    rcases hw.2 with h | h
    · exact ⟨_, _, h.1, rfl, rfl, gap_of_lt h.2⟩
    · refine ⟨ang v (rotCw V E v u), ang v u + 2 * Real.pi, ?_, rfl, exp_add_two_pi _,
        gap_of_min h.1 h.2⟩
      linarith [ang_le v (rotCw V E v u), ang_gt v u, Real.pi_pos]
  have hS := sector_subset_leftFace hP he hr hloc hlohi hhi hgap
  obtain ⟨y2, hy2S, hy2⟩ := exists_sector_right hP hwE hr hlohi hlo
  exact face_eq_of_mem (leftFace_mem_faces hP hwE) (leftFace_mem_faces hP he) hy2 (hS hy2S)

/-- **σ preserves the left face**: the dart `σ d` has the same left face as `d`. -/
theorem leftFace_faceSucc {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    {d : ℂ × ℂ} (hd : d ∈ darts V E) :
    leftFace V E (faceSucc V E d).1 (faceSucc V E d).2 = leftFace V E d.1 d.2 :=
  leftFace_rotCw hP ((mem_darts hP).1 hd)

/-- So every dart of a `σ`-orbit has the left face of its first dart. -/
theorem leftFace_iterate {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    {d : ℂ × ℂ} (hd : d ∈ darts V E) (n : ℕ) :
    leftFace V E ((faceSucc V E)^[n] d).1 ((faceSucc V E)^[n] d).2 = leftFace V E d.1 d.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',
      leftFace_faceSucc hP ((faceSucc_mapsTo hP).iterate n hd), ih]

theorem leftFace_of_reach {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    {d e : ℂ × ℂ} (hd : d ∈ darts V E) (h : Reach (faceSucc V E) d e) :
    leftFace V E e.1 e.2 = leftFace V E d.1 d.2 := by
  obtain ⟨n, rfl⟩ := h
  exact leftFace_iterate hP hd n

/-- **Covering.** Near a vertex `v` with a neighbour, every point off the drawing lies in the face
left of some dart `u → v` (the sector it lies in). -/
theorem exists_leftFace_of_near {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    {v : ℂ} (hv : v ∈ V) (hdeg : (nbrs V E v).Nonempty) {r : ℝ} (hr : 0 < r)
    (hrV : ∀ x ∈ V, x ≠ v → r ≤ dist v x)
    (hloc : ∀ y ∈ Metric.ball v r, y ∈ EstablishedExternalResults.drawing V E → y = v ∨ ∃ x ∈ nbrs V E v, y ∈ segment ℝ v x)
    {y : ℂ} (hy : y ∈ Metric.ball v r) (hyv : y ≠ v) (hyd : y ∉ EstablishedExternalResults.drawing V E) :
    ∃ u ∈ nbrs V E v, y ∈ leftFace V E u v := by
  set N := nbrs V E v with hN
  set θ := Complex.arg (y - v) with hθ
  set ρ := ‖y - v‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 (sub_ne_zero.2 hyv)
  have hρr : ρ < r := by rw [hρ, ← dist_eq_norm]; exact Metric.mem_ball.1 hy
  have hypol : y = v + (ρ : ℂ) * Complex.exp (θ * Complex.I) := by
    rw [hρ, hθ, Complex.norm_mul_exp_arg_mul_I]
    ring
  have hθx : ∀ x ∈ N, ang v x ≠ θ := by
    intro x hx hxθ
    have hxV := (mem_nbrs.1 hx).1
    have hxv : x ≠ v := (ne_of_mem_edges hP (mem_nbrs.1 hx).2).symm
    have hle : ‖y - v‖ ≤ ‖x - v‖ := by
      have := hrV x hxV hxv
      rw [dist_comm, dist_eq_norm] at this
      linarith
    have hseg := mem_segment_of_ang_eq hle hxv (show Complex.arg (y - v) = ang v x by rw [hxθ])
    exact hyd (mem_drawing_of_mem_segment (mem_nbrs.1 hx).2 hseg)
  have hθl : -Real.pi < θ := Complex.neg_pi_lt_arg _
  have hθu : θ ≤ Real.pi := Complex.arg_le_pi _
  suffices hsuff : ∃ u ∈ N, ∃ lo hi θ' : ℝ, lo < hi ∧ θ' ∈ Set.Ioo lo hi ∧
      Complex.exp (θ' * Complex.I) = Complex.exp (θ * Complex.I) ∧
      Complex.exp (hi * Complex.I) = Complex.exp (ang v u * Complex.I) ∧
      (∀ x ∈ N, ∀ φ ∈ Set.Ioo lo hi,
        Complex.exp (φ * Complex.I) ≠ Complex.exp (ang v x * Complex.I)) by
    obtain ⟨u, hu, lo, hi, θ', hlohi, hθ', hexp, hhi, hgap⟩ := hsuff
    have he : s(u, v) ∈ E := by rw [Sym2.eq_swap]; exact (mem_nbrs.1 hu).2
    refine ⟨u, hu, sector_subset_leftFace hP he hr hloc hlohi hhi hgap ?_⟩
    rw [hypol, ← hexp]
    exact mem_sector hρ0 hρr hθ'
  by_cases hab : ∃ x ∈ N, θ < ang v x
  · obtain ⟨x0, hx0, hlt0⟩ := hab
    obtain ⟨u, hu, hmin⟩ := (N.filter (fun x => θ < ang v x)).exists_min_image (ang v)
      ⟨x0, Finset.mem_filter.2 ⟨hx0, hlt0⟩⟩
    obtain ⟨huN, hθu'⟩ := Finset.mem_filter.1 hu
    have hw := isCwSucc_rotCw huN
    rcases hw.2 with h | h
    · refine ⟨u, huN, ang v (rotCw V E v u), ang v u, θ, h.1, ⟨?_, hθu'⟩, rfl, rfl, gap_of_lt h.2⟩
      rcases lt_or_gt_of_ne (hθx _ hw.1) with hlt | hgt
      · exact hlt
      · exfalso
        have := hmin _ (Finset.mem_filter.2 ⟨hw.1, hgt⟩)
        linarith [h.1]
    · refine ⟨u, huN, ang v (rotCw V E v u), ang v u + 2 * Real.pi, θ + 2 * Real.pi, ?_, ⟨?_, ?_⟩,
        exp_add_two_pi θ, exp_add_two_pi _, gap_of_min h.1 h.2⟩
      · linarith [ang_le v (rotCw V E v u), ang_gt v u, Real.pi_pos]
      · linarith [ang_le v (rotCw V E v u)]
      · linarith
  · push Not at hab
    obtain ⟨x0, hx0⟩ := hdeg
    obtain ⟨u, huN, hmin⟩ := N.exists_min_image (ang v) ⟨x0, hx0⟩
    have hw := isCwSucc_rotCw huN
    rcases hw.2 with h | h
    · exfalso
      have := hmin _ hw.1
      linarith [h.1]
    · refine ⟨u, huN, ang v (rotCw V E v u), ang v u + 2 * Real.pi, θ, ?_, ⟨?_, ?_⟩, rfl,
        exp_add_two_pi _, gap_of_min h.1 h.2⟩
      · linarith [ang_le v (rotCw V E v u), ang_gt v u, Real.pi_pos]
      · rcases lt_or_gt_of_ne (hθx _ hw.1) with hlt | hgt
        · exact hlt
        · exact absurd (hab _ hw.1) (not_le.2 hgt)
      · linarith [ang_gt v u]

/- ### One orbit per face of a connected plane graph -/

/-- **The splice count for a plane subgraph.** `P`: the darts of the subgraph whose successor in
the graph was removed. -/
theorem numOrbits_subgraph {V V' : Finset ℂ} {E E' : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hP' : EstablishedExternalResults.IsPlaneGraph V' E') (hV : V' ⊆ V) (hE : E' ⊆ E) {P : Finset (ℂ × ℂ)}
    (hPdef : P = (darts V' E').filter (fun d => faceSucc V E d ∉ darts V' E'))
    (hPne : P.Nonempty)
    (hnew : ∀ x ∈ darts V E, x ∉ darts V' E' → ∃ p ∈ P, Reach (faceSucc V E) p x) :
    numOrbits (faceSucc V E) (darts V E) + 1 ≤
      numOrbits (faceSucc V' E') (darts V' E') + P.card := by
  have hDD : darts V' E' ⊆ darts V E := fun d hd => (mem_darts hP).2 (hE ((mem_darts hP').1 hd))
  refine numOrbits_splice hDD (faceSucc_mapsTo hP) (faceSucc_injOn hP) (faceSucc_mapsTo hP')
    (by rw [hPdef]; exact Finset.filter_subset _ _) hPne ?_ hnew
  intro x hx hxP
  have hσx : faceSucc V E x ∈ darts V' E' := by
    by_contra h
    exact hxP (by rw [hPdef]; exact Finset.mem_filter.2 ⟨hx, h⟩)
  have hxE : s(x.2, x.1) ∈ E' := by rw [Sym2.eq_swap]; exact (mem_darts hP').1 hx
  have hwE : s(x.2, rotCw V E x.2 x.1) ∈ E' := (mem_darts hP').1 hσx
  unfold faceSucc
  rw [rotCw_of_subgraph hP' hV hE hxE hwE]

theorem rotCw_ne_self {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E) {v u c : ℂ}
    (hu : u ∈ nbrs V E v) (hc : c ∈ nbrs V E v) (hcu : c ≠ u) : rotCw V E v u ≠ u := by
  intro h
  have h1 := isCwSucc_rotCw hu
  rw [h] at h1
  exact hcu (h1.eq_of_self (ang_injOn hP v) c hc)

theorem eq_of_not_mem_darts {V V' : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hP' : EstablishedExternalResults.IsPlaneGraph V' (E.erase s(a, b))) {x : ℂ × ℂ} (hx : x ∈ darts V E)
    (hx' : x ∉ darts V' (E.erase s(a, b))) : x = (a, b) ∨ x = (b, a) := by
  have h1 := (mem_darts hP).1 hx
  have h2 : s(x.1, x.2) = s(a, b) := by
    by_contra h
    exact hx' ((mem_darts hP').2 (Finset.mem_erase.2 ⟨h, h1⟩))
  rcases Sym2.eq_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · left
    exact Prod.ext h3 h4
  · right
    exact Prod.ext h3 h4

/-- Removing an edge on a cycle: at most one orbit more after the removal is lost. -/
theorem numOrbits_erase_cycle {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    {a b : ℂ} (hab : s(a, b) ∈ E)
    (hr : Relation.ReflTransGen (fun x y => s(x, y) ∈ E.erase s(a, b)) a b) :
    numOrbits (faceSucc V E) (darts V E) ≤
      numOrbits (faceSucc V (E.erase s(a, b))) (darts V (E.erase s(a, b))) + 1 := by
  have hP' : EstablishedExternalResults.IsPlaneGraph V (E.erase s(a, b)) := hP.mono subset_rfl (Finset.erase_subset _ _)
    (fun e he => hP.mem_V e (Finset.mem_erase.1 he).2)
  have hne : a ≠ b := ne_of_mem_edges hP hab
  obtain ⟨c, hc⟩ : ∃ c, s(a, c) ∈ E.erase s(a, b) := by
    rcases hr.cases_head with h | ⟨c, hc, -⟩
    · exact absurd h hne
    · exact ⟨c, hc⟩
  obtain ⟨c', hc'⟩ : ∃ c, s(b, c) ∈ E.erase s(a, b) := by
    rcases (EstablishedExternalResults.reach_symm hr).cases_head with h | ⟨c, hc, -⟩
    · exact absurd h hne.symm
    · exact ⟨c, hc⟩
  have hDD : darts V (E.erase s(a, b)) ⊆ darts V E := fun d hd =>
    (mem_darts hP).2 (Finset.erase_subset _ _ ((mem_darts hP').1 hd))
  have habD : (a, b) ∈ darts V E := (mem_darts hP).2 hab
  have hbaD : (b, a) ∈ darts V E := (mem_darts hP).2 (swap_mem_edges hab)
  have hnot : ∀ x : ℂ × ℂ, s(x.1, x.2) = s(a, b) → x ∉ darts V (E.erase s(a, b)) :=
    fun x hx h => (Finset.mem_erase.1 ((mem_darts hP').1 h)).1 hx
  obtain ⟨p, hpD, hp⟩ := faceSucc_surj hP habD
  obtain ⟨q, hqD, hq⟩ := faceSucc_surj hP hbaD
  have hpD' : p ∈ darts V (E.erase s(a, b)) := by
    by_contra hpn
    rcases eq_of_not_mem_darts hP hP' hpD hpn with h | h
    · have h5 := congrArg Prod.fst hp
      rw [h] at h5
      exact hne h5.symm
    · have h5 := congrArg Prod.snd hp
      rw [h] at h5
      have hbN : b ∈ nbrs V E a := mem_nbrs_of_mem hP hab
      have hcN : c ∈ nbrs V E a := mem_nbrs_of_mem hP (Finset.mem_erase.1 hc).2
      have hcb : c ≠ b := by
        rintro rfl
        exact (Finset.mem_erase.1 hc).1 rfl
      exact rotCw_ne_self hP hbN hcN hcb h5
  have hqD' : q ∈ darts V (E.erase s(a, b)) := by
    by_contra hqn
    rcases eq_of_not_mem_darts hP hP' hqD hqn with h | h
    · have h5 := congrArg Prod.snd hq
      rw [h] at h5
      have haN : a ∈ nbrs V E b := mem_nbrs_of_mem hP (swap_mem_edges hab)
      have hcN : c' ∈ nbrs V E b := mem_nbrs_of_mem hP (Finset.mem_erase.1 hc').2
      have hca : c' ≠ a := by
        rintro rfl
        exact (Finset.mem_erase.1 hc').1 Sym2.eq_swap
      exact rotCw_ne_self hP haN hcN hca h5
    · have h5 := congrArg Prod.fst hq
      rw [h] at h5
      exact hne h5
  set P := (darts V (E.erase s(a, b))).filter
    (fun d => faceSucc V E d ∉ darts V (E.erase s(a, b))) with hPdef
  have hpP : p ∈ P := Finset.mem_filter.2 ⟨hpD', by rw [hp]; exact hnot _ rfl⟩
  have hqP : q ∈ P := Finset.mem_filter.2 ⟨hqD', by rw [hq]; exact hnot _ Sym2.eq_swap⟩
  have hPsub : P ⊆ {p, q} := by
    intro d hd
    obtain ⟨hdD', hσd⟩ := Finset.mem_filter.1 hd
    have hdD := hDD hdD'
    rcases eq_of_not_mem_darts hP hP' (faceSucc_mapsTo hP hdD) hσd with h | h
    · exact Finset.mem_insert.2 (Or.inl (faceSucc_injOn hP hdD hpD (h.trans hp.symm)))
    · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2
        (faceSucc_injOn hP hdD hqD (h.trans hq.symm))))
  have hcard : P.card ≤ 2 := (Finset.card_le_card hPsub).trans Finset.card_le_two
  have key := numOrbits_subgraph hP hP' subset_rfl (Finset.erase_subset _ _) hPdef ⟨p, hpP⟩
    (fun x hx hx' => by
      rcases eq_of_not_mem_darts hP hP' hx hx' with rfl | rfl
      · exact ⟨p, hpP, 1, hp⟩
      · exact ⟨q, hqP, 1, hq⟩)
  omega

/-- Removing a leaf `v` (only edge `s(w, v)`) where `w` keeps another edge: no orbit is lost. -/
theorem numOrbits_erase_leaf {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    {v w c : ℂ} (hwv : s(w, v) ∈ E) (hleaf : ∀ e ∈ E, v ∈ e → e = s(w, v))
    (hc : s(w, c) ∈ E.erase s(w, v)) :
    numOrbits (faceSucc V E) (darts V E) ≤
      numOrbits (faceSucc (V.erase v) (E.erase s(w, v))) (darts (V.erase v) (E.erase s(w, v))) := by
  obtain ⟨-, -, hE0V, -, -⟩ := EstablishedExternalResults.leaf_data hP.mem_V hP.not_diag hwv hleaf
  have hP' : EstablishedExternalResults.IsPlaneGraph (V.erase v) (E.erase s(w, v)) :=
    hP.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) hE0V
  have hwv' : w ≠ v := ne_of_mem_edges hP hwv
  have hDD : darts (V.erase v) (E.erase s(w, v)) ⊆ darts V E := fun d hd =>
    (mem_darts hP).2 (Finset.erase_subset _ _ ((mem_darts hP').1 hd))
  have hnot : ∀ x : ℂ × ℂ, s(x.1, x.2) = s(w, v) → x ∉ darts (V.erase v) (E.erase s(w, v)) :=
    fun x hx h => (Finset.mem_erase.1 ((mem_darts hP').1 h)).1 hx
  have hvN : ∀ x ∈ nbrs V E v, x = w := by
    intro x hx
    have h1 := hleaf _ (mem_nbrs.1 hx).2 (Sym2.mem_mk_left _ _)
    rcases Sym2.eq_iff.1 h1 with ⟨h2, -⟩ | ⟨-, h3⟩
    · exact absurd h2.symm hwv'
    · exact h3
  have hwN : w ∈ nbrs V E v := mem_nbrs_of_mem hP (swap_mem_edges hwv)
  have hrotv : rotCw V E v w = w := rotCw_eq hP hwN (isCwSucc_of_subsingleton hwN hvN)
  have hσwv : faceSucc V E (w, v) = (v, w) := by
    unfold faceSucc
    rw [hrotv]
  have hwvD : (w, v) ∈ darts V E := (mem_darts hP).2 hwv
  obtain ⟨p, hpD, hp⟩ := faceSucc_surj hP hwvD
  have hpD' : p ∈ darts (V.erase v) (E.erase s(w, v)) := by
    by_contra hpn
    rcases eq_of_not_mem_darts hP hP' hpD hpn with h | h
    · have h5 := congrArg Prod.fst hp
      rw [h] at h5
      exact hwv' h5.symm
    · have h5 := congrArg Prod.snd hp
      rw [h] at h5
      have hvN' : v ∈ nbrs V E w := mem_nbrs_of_mem hP hwv
      have hcN : c ∈ nbrs V E w := mem_nbrs_of_mem hP (Finset.mem_erase.1 hc).2
      have hcv : c ≠ v := by
        rintro rfl
        exact (Finset.mem_erase.1 hc).1 rfl
      exact rotCw_ne_self hP hvN' hcN hcv h5
  set P := (darts (V.erase v) (E.erase s(w, v))).filter
    (fun d => faceSucc V E d ∉ darts (V.erase v) (E.erase s(w, v))) with hPdef
  have hpP : p ∈ P := Finset.mem_filter.2 ⟨hpD', by rw [hp]; exact hnot _ rfl⟩
  have hPsub : P ⊆ {p} := by
    intro d hd
    obtain ⟨hdD', hσd⟩ := Finset.mem_filter.1 hd
    have hdD := hDD hdD'
    rcases eq_of_not_mem_darts hP hP' (faceSucc_mapsTo hP hdD) hσd with h | h
    · exact Finset.mem_singleton.2 (faceSucc_injOn hP hdD hpD (h.trans hp.symm))
    · exfalso
      have h6 := faceSucc_injOn hP hdD hwvD (h.trans hσwv.symm)
      exact hnot (w, v) rfl (h6 ▸ hdD')
  have hcard : P.card ≤ 1 := (Finset.card_le_card hPsub).trans (Finset.card_singleton _).le
  have key := numOrbits_subgraph hP hP' (Finset.erase_subset _ _) (Finset.erase_subset _ _) hPdef
    ⟨p, hpP⟩ (fun x hx hx' => by
      rcases eq_of_not_mem_darts hP hP' hx hx' with rfl | rfl
      · exact ⟨p, hpP, 1, hp⟩
      · refine ⟨p, hpP, 2, ?_⟩
        show faceSucc V E (faceSucc V E p) = (v, w)
        rw [hp, hσwv])
  omega

theorem reach_of_numComps_eq_one {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hc : numComps V E = 1)
    {x y : ℂ} (hx : x ∈ V) (hy : y ∈ V) : Relation.ReflTransGen (fun a b => s(a, b) ∈ E) x y := by
  have h1 : compOf V E x ∈ compsOf V E := Finset.mem_image_of_mem _ hx
  have h2 : compOf V E y ∈ compsOf V E := Finset.mem_image_of_mem _ hy
  have h3 : compOf V E x = compOf V E y :=
    Finset.card_le_one.1 (by unfold numComps at hc; omega) _ h1 _ h2
  exact (compOf_eq_iff hy).1 h3

/-- **The orbit bound.** A connected plane graph (one component) with at least one edge has at
most `|E| - |V| + 2` face-tracing orbits. -/
theorem numOrbits_add_card_le : ∀ (k : ℕ) {V : Finset ℂ} {E : Finset (Sym2 ℂ)}, E.card = k →
    EstablishedExternalResults.IsPlaneGraph V E → numComps V E = 1 → E.Nonempty →
    numOrbits (faceSucc V E) (darts V E) + V.card ≤ E.card + 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro V E hk hP hc hne
  by_cases hcyc : ∃ a b, s(a, b) ∈ E ∧
      Relation.ReflTransGen (fun x y => s(x, y) ∈ E.erase s(a, b)) a b
  · obtain ⟨a, b, hab, hr⟩ := hcyc
    have hP' : EstablishedExternalResults.IsPlaneGraph V (E.erase s(a, b)) := hP.mono subset_rfl (Finset.erase_subset _ _)
      (fun e he => hP.mem_V e (Finset.mem_erase.1 he).2)
    have hne' : (E.erase s(a, b)).Nonempty := by
      rcases hr.cases_head with h | ⟨c, hc', -⟩
      · exact absurd h (ne_of_mem_edges hP hab)
      · exact ⟨_, hc'⟩
    have hc' : numComps V (E.erase s(a, b)) = 1 := by rw [numComps_erase_of_reach hr]; exact hc
    have hcard := Finset.card_erase_add_one hab
    have ih' := ih _ (by omega) rfl hP' hc' hne'
    have h1 := numOrbits_erase_cycle hP hab hr
    omega
  · push Not at hcyc
    have hF : EstablishedExternalResults.IsForestE E := fun a b hab => hcyc a b hab
    by_cases hk1 : E.card = 1
    · obtain ⟨e, he⟩ := Finset.card_eq_one.1 hk1
      induction e using Sym2.ind with
      | _ a b =>
      have hab : s(a, b) ∈ E := by rw [he]; exact Finset.mem_singleton_self _
      have hne : a ≠ b := ne_of_mem_edges hP hab
      have haV := hP.mem_V _ hab a (Sym2.mem_mk_left _ _)
      have hV : V ⊆ {a, b} := by
        intro x hx
        have hr := reach_of_numComps_eq_one hc haV hx
        have key : ∀ y, Relation.ReflTransGen (fun p q => s(p, q) ∈ E) a y → y = a ∨ y = b := by
          intro y hy
          induction hy with
          | refl => exact Or.inl rfl
          | tail _ hst _ =>
            rw [he, Finset.mem_singleton] at hst
            rcases Sym2.eq_iff.1 hst with ⟨-, h⟩ | ⟨-, h⟩
            · exact Or.inr h
            · exact Or.inl h
        rcases key x hr with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hVcard : V.card ≤ 2 := (Finset.card_le_card hV).trans Finset.card_le_two
      have hbN : ∀ x ∈ nbrs V E b, x = a := by
        intro x hx
        have h1 := (mem_nbrs.1 hx).2
        rw [he, Finset.mem_singleton] at h1
        rcases Sym2.eq_iff.1 h1 with ⟨h2, -⟩ | ⟨-, h3⟩
        · exact absurd h2.symm hne
        · exact h3
      have haN : a ∈ nbrs V E b := mem_nbrs_of_mem hP (swap_mem_edges hab)
      have hrot : rotCw V E b a = a := rotCw_eq hP haN (isCwSucc_of_subsingleton haN hbN)
      have hσ : faceSucc V E (a, b) = (b, a) := by
        unfold faceSucc
        rw [hrot]
      have hD : ∀ d ∈ darts V E, Reach (faceSucc V E) (a, b) d := by
        intro d hd
        have h1 := (mem_darts hP).1 hd
        rw [he, Finset.mem_singleton] at h1
        rcases Sym2.eq_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact ⟨0, Prod.ext h2.symm h3.symm⟩
        · exact ⟨1, by rw [Function.iterate_one, hσ]; exact Prod.ext h2.symm h3.symm⟩
      have h1 := numOrbits_le_one (faceSucc_mapsTo hP) (faceSucc_injOn hP)
        ((mem_darts hP).2 hab) hD
      omega
    · obtain ⟨v, w, -, hwv, hleaf⟩ :=
        EstablishedExternalResults.exists_leaf _ rfl hP.not_diag hF hne 0
      obtain ⟨hv, hw, hE0V, -, -⟩ :=
        EstablishedExternalResults.leaf_data hP.mem_V hP.not_diag hwv hleaf
      have hwv' : w ≠ v := ne_of_mem_edges hP hwv
      have hP' : EstablishedExternalResults.IsPlaneGraph (V.erase v) (E.erase s(w, v)) :=
        hP.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) hE0V
      have hsw : s(v, w) = s(w, v) := Sym2.eq_swap
      have hc' : numComps (V.erase v) (E.erase s(w, v)) = 1 := by
        have h1 := numComps_erase_leaf hP.mem_V hwv'.symm (hsw ▸ hwv)
          (fun e he hve => (hleaf e he hve).trans hsw.symm)
        rw [hsw] at h1
        rw [h1]
        exact hc
      have hcard := Finset.card_erase_add_one hwv
      have hcardV := Finset.card_erase_add_one hv
      have hne' : (E.erase s(w, v)).Nonempty := by
        rw [← Finset.card_pos]
        have : E.card ≠ 0 := Finset.card_ne_zero.2 hne
        omega
      obtain ⟨c, hcE⟩ : ∃ c, s(w, c) ∈ E.erase s(w, v) := by
        obtain ⟨e, he⟩ := hne'
        induction e using Sym2.ind with
        | _ x y =>
        have hx : x ∈ V.erase v := hE0V _ he x (Sym2.mem_mk_left _ _)
        have hy : y ∈ V.erase v := hE0V _ he y (Sym2.mem_mk_right _ _)
        have hxy : x ≠ y := ne_of_mem_edges hP' he
        by_cases hxw : x = w
        · rcases (reach_of_numComps_eq_one hc' hw hy).cases_head with h | ⟨c, hc1, -⟩
          · exact absurd (hxw.trans h) hxy
          · exact ⟨c, hc1⟩
        · rcases (reach_of_numComps_eq_one hc' hw hx).cases_head with h | ⟨c, hc1, -⟩
          · exact absurd h.symm hxw
          · exact ⟨c, hc1⟩
      have ih' := ih _ (by omega) rfl hP' hc' hne'
      have h1 := numOrbits_erase_leaf hP hwv hleaf hcE
      omega

/-- Every face of a plane graph with an edge is the left face of some dart. -/
theorem exists_dart_of_face {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hE : E.Nonempty) {f : Set ℂ} (hf : f ∈ EstablishedExternalResults.faces V E) :
    ∃ d ∈ darts V E, leftFace V E d.1 d.2 = f := by
  by_cases h : ∃ g ∈ EstablishedExternalResults.faces V E, g ≠ f
  · obtain ⟨g, hg, hgf⟩ := h
    obtain ⟨p, hpg⟩ := face_nonempty hg
    have hpd : p ∉ EstablishedExternalResults.drawing V E := face_subset_compl' hg hpg
    have hpf : p ∉ f := fun hpf => hgf (face_eq_of_mem hg hf hpg hpf)
    have hnf := EstablishedExternalResults.not_forest_bdryEdges hP hf hpd hpf
    obtain ⟨e, he⟩ : (EstablishedExternalResults.bdryEdges E f).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      rw [h0] at hnf
      exact hnf (fun a b hab => absurd hab (Finset.notMem_empty _))
    have heE : e ∈ E := (Finset.mem_filter.1 he).1
    induction e using Sym2.ind with
    | _ a b =>
    rcases (mem_bdryEdges_iff hP heE hf).1 he with h1 | h1
    · exact ⟨(a, b), (mem_darts hP).2 heE, h1⟩
    · exact ⟨(b, a), (mem_darts hP).2 (swap_mem_edges heE), h1⟩
  · push Not at h
    obtain ⟨e, he⟩ := hE
    induction e using Sym2.ind with
    | _ a b =>
    exact ⟨(a, b), (mem_darts hP).2 he, h _ (leftFace_mem_faces hP he)⟩

/-- A dart on the left of the face `f` (chosen). -/
noncomputable def faceDart (V : Finset ℂ) (E : Finset (Sym2 ℂ)) (f : Set ℂ) : ℂ × ℂ :=
  Classical.epsilon (fun d => d ∈ darts V E ∧ leftFace V E d.1 d.2 = f)

theorem faceDart_spec {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hE : E.Nonempty) {f : Set ℂ} (hf : f ∈ EstablishedExternalResults.faces V E) :
    faceDart V E f ∈ darts V E ∧ leftFace V E (faceDart V E f).1 (faceDart V E f).2 = f :=
  Classical.epsilon_spec (exists_dart_of_face hP hE hf)

/-- **One orbit per face (step 2).** In a connected plane graph (one component) with an edge, the
number of face-tracing orbits is the number of faces, and two darts with the same left face lie on
one orbit: each face is traced by exactly one orbit. -/
theorem numOrbits_eq_and_reach {V : Finset ℂ} {E : Finset (Sym2 ℂ)} (hP : EstablishedExternalResults.IsPlaneGraph V E)
    (hc : numComps V E = 1) (hE : E.Nonempty) :
    numOrbits (faceSucc V E) (darts V E) = (EstablishedExternalResults.faces V E).ncard ∧
      ∀ d ∈ darts V E, ∀ d' ∈ darts V E, leftFace V E d.1 d.2 = leftFace V E d'.1 d'.2 →
        Reach (faceSucc V E) d d' := by
  have hfin := EstablishedExternalResults.faces_finite hP
  set F := hfin.toFinset with hF
  set φ : Set ℂ → Finset (ℂ × ℂ) := fun f => orbitIn (faceSucc V E) (darts V E) (faceDart V E f)
    with hφ
  have hφmem : ∀ f ∈ F, ∃ d ∈ darts V E, orbitIn (faceSucc V E) (darts V E) d = φ f :=
    fun f hf => ⟨_, (faceDart_spec hP hE (hfin.mem_toFinset.1 hf)).1, rfl⟩
  have hφinj : Set.InjOn φ F := by
    intro f hf g hg h
    have hf' := faceDart_spec hP hE (hfin.mem_toFinset.1 hf)
    have hg' := faceDart_spec hP hE (hfin.mem_toFinset.1 hg)
    have hr := reach_of_orbitIn_eq hg'.1 h
    rw [← hf'.2, ← hg'.2]
    exact (leftFace_of_reach hP hf'.1 hr).symm
  have hcardF : F.card = (EstablishedExternalResults.faces V E).ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
  have h1 : F.card ≤ numOrbits (faceSucc V E) (darts V E) := card_le_numOrbits hφinj hφmem
  have h2 := numOrbits_add_card_le _ rfl hP hc hE
  have h3 := euler_ineq_of_numComps_eq_one hP hc
  have hle : numOrbits (faceSucc V E) (darts V E) ≤ F.card := by omega
  refine ⟨by omega, fun d hd d' hd' h => ?_⟩
  have horb : ∀ e ∈ darts V E, orbitIn (faceSucc V E) (darts V E) e = φ (leftFace V E e.1 e.2) := by
    intro e he
    obtain ⟨g, hg, hgeq⟩ := exists_label_of_numOrbits_le hφinj hφmem hle he
    have hg' := faceDart_spec hP hE (hfin.mem_toFinset.1 hg)
    have hr : Reach (faceSucc V E) e (faceDart V E g) := reach_of_orbitIn_eq hg'.1 hgeq.symm
    have hlf := leftFace_of_reach hP he hr
    rw [hg'.2] at hlf
    rw [← hgeq, hlf]
  have h4 := horb d hd
  rw [h, ← horb d' hd'] at h4
  exact reach_of_orbitIn_eq hd' h4

end Erdos99Lean
