module

public import E99Hoop.Wall.Bare
public import E99Hoop.Slim.S08.Freq

@[expose] public section

/-!
# Lemma 4.7 on the sites of one class

`φ` is an additive map from the coordinates of the sites to `ZMod m`. A list of windows that is valid for the differences `c` with `φ c = 0` gives, when it is
put at the sites of one class of `φ` only, a wall of cost `√3/4 - (Σ gain·(hi - lo))/m`: `subBound`. For `m = 1` this is Lemma 4.7 (`ListBound`).
Proof: the wall of each class (`wall`), its count over a stretch (`key`), and the mean over the classes; only the equidistribution of all sites is used (`freq'`).
-/

open scoped EuclideanGeometry
open Real Filter Finset

namespace E99Hoop.Slim.S08

noncomputable section

/-- (T), (W1), and (W2) for the differences `c` with `φ c = 0`. -/
structure SubValid {ι : Type} (τ : ℝ) {m : ℕ} (φ : ℤ × ℤ →+ ZMod m) (W : ι → Tmpl) : Prop where
  sep : ∀ i, Sep ((W i).A : Set ℝ²)
  lo_nonneg : ∀ i, 0 ≤ (W i).lo
  lo_le : ∀ i, (W i).lo ≤ (W i).hi
  low : ∀ i, ∀ a ∈ (W i).A, ht τ a ≤ (W i).lo
  high : ∀ i, ∀ a ∈ (W i).A, ∀ c : ℤ × ℤ, c ∉ (W i).Z → dist a (site0 c) < 1 → (W i).hi ≤ ht τ (site0 c)
  apart : ∀ i i', ∀ c : ℤ × ℤ, φ c = 0 → (i = i' → c ≠ 0) → ∀ a ∈ (W i).A, ∀ a' ∈ (W i').A, dist (a - a') (site0 c) < 1 →
    (W i).hi - ht τ (site0 c) ≤ (W i').lo ∨ (W i').hi ≤ (W i).lo - ht τ (site0 c)

/-- The sites of `S` at which the window `t` is put. -/
def anc (S : Set ℝ²) (t : Tmpl) : Set ℝ² := {p ∈ S | t.lo < -p 1 ∧ -p 1 ≤ t.hi}

/-- The sites that stay when the list `W` is put at the sites of `S`. -/
def kept {ι : Type} (τ : ℝ) (W : ι → Tmpl) (S : Set ℝ²) : Set ℝ² :=
  {x | x ∈ unitLattice τ 0 ∧ x 1 < 0 ∧ ∀ i, ∀ p ∈ anc S (W i), ∀ z ∈ (W i).Z, x ≠ p + rot τ (site0 z)}

/-- The wall of the list `W` put at the sites of `S`. -/
def wall {ι : Type} (τ : ℝ) (W : ι → Tmpl) (S : Set ℝ²) : Set ℝ² := {x | x ∈ kept τ W S ∨ ∃ i, ∃ p ∈ anc S (W i), ∃ a ∈ (W i).A, x = p + rot τ a}

set_option maxHeartbeats 1000000 in
/-- **Lemma 4.7 on the sites of one class.** -/
theorem subBound {n m : ℕ} [NeZero m] (φ : ℤ × ℤ →+ ZMod m) {τ : ℝ} (W : Fin n → Tmpl) (hτ : GoodTilt τ) (h : SubValid τ φ W) :
    √3 / 4 - (∑ i, (W i).gain * ((W i).hi - (W i).lo)) / m ∈ wallCosts τ := by
  classical
  -- `g p` are the coordinates of the site `p`
  have r0 (c : ℤ × ℤ) : rot τ (site0 c) = (c.1 : ℝ) • e τ + (c.2 : ℝ) • e (τ + π / 3) := by
    rw [site0, rot_add, rot_smul, rot_smul, rot_e, rot_e, zero_add, zero_add, add_comm (π / 3)]
  choose! g hg using fun p (hp : p ∈ unitLattice τ 0) => show ∃ c, p = rot τ (site0 c) from let ⟨a, b, h⟩ := hp; ⟨(a, b), by rw [r0, h, zero_add]⟩
  replace hg {p q} (hp : p ∈ unitLattice τ 0) (hq : q ∈ unitLattice τ 0) : q = p + rot τ (site0 (g q - g p)) := by
    have : rot τ (site0 (g q - g p)) = rot τ (site0 (g q)) - rot τ (site0 (g p)) := by
      simp only [r0, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
      module
    rw [this, ← hg q hq, ← hg p hp, add_sub_cancel]
  -- the depth of the skin
  obtain ⟨R, hR, hA, hZ⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((eventually_all.2 fun i => (eventually_all_finset (W i).A).2 fun a _ =>
    eventually_ge_atTop ((W i).hi + ‖a‖)).and (eventually_all.2 fun i => (eventually_all_finset (W i).Z).2 fun z _ =>
    eventually_ge_atTop ((W i).hi + ‖site0 z‖)))).exists
  let S (u : ZMod m) := {p ∈ unitLattice τ 0 | φ (g p) = u}
  have fD (s N : ℝ) (i : Fin n) := depthSites_finite' τ 0 s N (W i).lo (W i).hi
  let D (s N : ℝ) (u : ZMod m) (i : Fin n) := (fD s N i).toFinset.filter fun p => φ (g p) = u
  have ct (s N : ℝ) (i : Fin n) : ((depthSites τ 0 s N (W i).lo (W i).hi).ncard : ℝ) = ∑ u, ((D s N u i).card : ℝ) := by
    rw [Set.ncard_eq_toFinset_card _ (fD s N i)]
    exact_mod_cast card_eq_sum_card_fiberwise fun _ _ => mem_univ _
  have e1 (p v : ℝ²) : (p + rot τ v) 1 = p 1 + ht τ v := by rw [PiLp.add_apply, rot_one]
  -- the wall of the class `u`, and its count over a stretch
  have key (u : ZMod m) : IsWallBelow (unitLattice τ 0) (wall τ W (S u)) R ∧ ∀ K s N : ℝ, 0 < K →
      ∑ᶠ p ∈ strip (bare τ) s N (R + K), ramp R K (-p 1) + ∑ i, ((D (s + R) (N + -(2 * R)) u i).card : ℝ) * (W i).A.card ≤
        ∑ᶠ p ∈ strip (wall τ W (S u)) s N (R + K), ramp R K (-p 1) + ∑ i, ((D (s - R) (N + 2 * R) u i).card : ℝ) * (W i).Z.card + 1 := by
    have nr {i p v} (hp : p ∈ anc (S u) (W i)) (hv : (W i).hi + ‖v‖ ≤ R) :
        -R ≤ (p + rot τ v) 1 ∧ p 0 - R ≤ (p + rot τ v) 0 ∧ (p + rot τ v) 0 ≤ p 0 + R := by
      have k (k : Fin 2) := abs_le.1 (norm_rot τ v ▸ PiLp.norm_apply_le (rot τ v) k : |(rot τ v) k| ≤ ‖v‖)
      simp only [PiLp.add_apply]
      refine ⟨?_, ?_, ?_⟩ <;> linarith [hp.2.1, hp.2.2, h.lo_nonneg i, k 0, k 1]
    have nk {i p a q} (hp : p ∈ anc (S u) (W i)) (ha : a ∈ (W i).A) (hq : q ∈ kept τ W (S u)) : 1 ≤ dist (p + rot τ a) q := by
      by_contra! hd
      have e := hg hp.1.1 hq.1
      have := h.high i a ha _ (fun hz => hq.2.2 i p hp _ hz e) (by rwa [e, dist_add_left, dist_rot] at hd)
      linarith [hp.2.2, hq.2.1, (congrArg (fun x : ℝ² => x 1) e).trans (e1 _ _)]
    have nn {i j p q a b} (hp : p ∈ anc (S u) (W i)) (ha : a ∈ (W i).A) (hq : q ∈ anc (S u) (W j)) (hb : b ∈ (W j).A)
        (hd : dist (p + rot τ a) (q + rot τ b) < 1) : i = j ∧ p = q ∧ a = b := by
      have e := hg hp.1.1 hq.1.1
      rw [e, add_assoc, dist_add_left, ← rot_add, dist_rot, dist_eq_norm, add_comm, ← sub_sub, ← dist_eq_norm] at hd
      by_cases c0 : i = j ∧ g q - g p = 0
      · obtain ⟨rfl, c0⟩ := c0
        have z : site0 0 = 0 := by simp [site0]
        rw [c0, z] at e hd
        rw [dist_zero_right, ← dist_eq_norm] at hd
        exact ⟨rfl, by simp [e, rot], (h.sep i).eq_of_dist_lt ha hb hd⟩
      · have := (congrArg (fun x : ℝ² => x 1) e).trans (e1 _ _)
        rcases h.apart i j _ (by rw [map_sub, hp.1.2, hq.1.2, sub_self]) (fun x y => c0 ⟨x, y⟩) a ha b hb hd with h1 | h1 <;>
          linarith [hp.2.1, hp.2.2, hq.2.1, hq.2.2]
    have hw : IsWallBelow (unitLattice τ 0) (wall τ W (S u)) R := by
      refine ⟨?_, ?_, fun x hx => ⟨?_, fun hL => Or.inl ⟨hL, by linarith, ?_⟩⟩⟩
      · rintro x (hx | ⟨i, p, hp, a, ha, rfl⟩) y (hy | ⟨j, q, hq, b, hb, rfl⟩) hne
        · exact sep_unitLattice τ 0 x hx.1 y hy.1 hne
        · rw [dist_comm]
          exact nk hq hb hx
        · exact nk hp ha hy
        · by_contra! hd
          obtain ⟨rfl, rfl, rfl⟩ := nn hp ha hq hb hd
          exact hne rfl
      · rintro x (hx | ⟨i, p, hp, a, ha, rfl⟩)
        · exact hx.2.1.le
        · linarith [e1 p a, h.low i a ha, hp.2.1]
      · rintro (hx | ⟨i, p, hp, a, ha, rfl⟩)
        · exact hx.1
        · linarith [(nr hp (hA i a ha)).1]
      · rintro i p hp z hz rfl
        linarith [(nr hp (hZ i z hz)).1]
    refine ⟨hw, fun K s N hK => ?_⟩
    have hB := strip_finite (isWall_bare τ).1 (isWall_bare τ).2.1 s N (R + K)
    have hX := strip_finite hw.1 hw.2.1 s N (R + K)
    rw [finsum_mem_eq_finite_toFinset_sum _ hB, finsum_mem_eq_finite_toFinset_sum _ hX]
    let P := univ.sigma fun i => D (s + R) (N + -(2 * R)) u i ×ˢ (W i).A
    let Q := univ.sigma fun i => D (s - R) (N + 2 * R) u i ×ˢ (W i).Z
    let I := P.image fun x => x.2.1 + rot τ x.2.2
    let O := insert 0 (Q.image fun x => x.2.1 + rot τ (site0 x.2.2))
    have mP {i p a} (hx : (⟨i, p, a⟩ : Σ _, _) ∈ P) : p ∈ latStretch τ 0 (s + R) (N + -(2 * R)) ∧ p ∈ anc (S u) (W i) ∧ a ∈ (W i).A := by
      simp only [P, D, mem_sigma, mem_product, mem_filter, Set.Finite.mem_toFinset] at hx
      exact ⟨hx.2.1.1.1, ⟨⟨hx.2.1.1.1.1, hx.2.1.2⟩, hx.2.1.1.2⟩, hx.2.2⟩
    have hk : ∀ q ∈ hB.toFinset \ O, q ∈ strip (kept τ W (S u)) s N (R + K) := by
      intro q hq
      simp only [O, Finset.mem_sdiff,Set.Finite.mem_toFinset, mem_insert, not_or] at hq
      obtain ⟨⟨⟨hL, h0⟩, h1⟩, hq, hO⟩ := hq
      refine ⟨⟨hL, h0.lt_of_ne fun h => hq (hτ q (by simpa using mem_unitLattice_iff_sub.1 hL) h), ?_⟩, h1⟩
      rintro i p hp z hz rfl
      have := nr hp (hZ i z hz)
      refine hO (mem_image.2 ⟨⟨i, p, z⟩, ?_, rfl⟩)
      simp only [Q, D, mem_sigma, mem_product, mem_filter, Set.Finite.mem_toFinset]
      exact ⟨mem_univ _, ⟨⟨⟨hp.1.1, by linarith, by linarith⟩, hp.2⟩, hp.1.2⟩, hz⟩
    have hN : ∀ x ∈ I, x ∈ strip (wall τ W (S u)) s N (R + K) ∧ ramp R K (-x 1) = 1 ∧ x ∉ hB.toFinset \ O := by
      intro x hx
      obtain ⟨⟨i, p, a⟩, hy, rfl⟩ := mem_image.1 hx
      obtain ⟨h1, hp, ha⟩ := mP hy
      have h2 := nr hp (hA i a ha)
      refine ⟨⟨Or.inr ⟨i, p, hp, a, ha, rfl⟩, ?_, ?_, ?_⟩, ramp_eq_one hK ?_, fun hx => ?_⟩
      iterate 4 linarith [h1.2.1, h1.2.2]
      have := nk hp ha (hk _ hx).1
      rw [dist_self] at this
      linarith
    have cP : (I.card : ℝ) = ∑ i, ((D (s + R) (N + -(2 * R)) u i).card : ℝ) * (W i).A.card := by
      rw [card_image_of_injOn]
      · simp [P]
      · rintro ⟨i, p, a⟩ hx ⟨j, q, b⟩ hy e
        obtain ⟨-, hp, ha⟩ := mP hx
        obtain ⟨-, hq, hb⟩ := mP hy
        obtain ⟨rfl, rfl, rfl⟩ := nn hp ha hq hb (by rw [show p + rot τ a = q + rot τ b from e, dist_self]; exact one_pos)
        rfl
    have cQ : (Q.card : ℝ) = ∑ i, ((D (s - R) (N + 2 * R) u i).card : ℝ) * (W i).Z.card := by simp [Q]
    have t1 := sum_le_sum_of_subset_of_nonneg (union_subset (fun x hx => hX.mem_toFinset.2 (hN x hx).1)
      fun x hx => hX.mem_toFinset.2 ⟨Or.inl (hk x hx).1, (hk x hx).2⟩) fun x _ _ => ramp_nonneg R K (-x 1)
    rw [sum_union (disjoint_left.2 fun x hx => (hN x hx).2.2), sum_congr rfl fun x hx => (hN x hx).2.1, sum_const, nsmul_one, cP] at t1
    have t2 := sum_inter_add_sum_sdiff hB.toFinset O fun x => ramp R K (-x 1)
    have t3 := sum_le_card_nsmul (hB.toFinset ∩ O) (fun x => ramp R K (-x 1)) 1 fun x _ => ramp_le_one _ _ _
    have t4 : ((hB.toFinset ∩ O).card : ℝ) ≤ Q.card + 1 := by
      exact_mod_cast (card_le_card inter_subset_right).trans ((card_insert_le _ _).trans (Nat.succ_le_succ card_image_le))
    rw [nsmul_one] at t3
    linarith
  -- if every class failed, all would fail at one `δ` and one `M`, against the mean
  by_contra hc
  have hc (u : ZMod m) := mt (fun x : CostLE _ (wall τ W (S u)) _ => ⟨0, _, x⟩) hc
  simp only [CostLE] at hc
  push Not at hc
  choose δ hδ M hM using hc
  obtain ⟨a, ha⟩ := Finite.exists_min δ
  obtain ⟨b, hb⟩ := Finite.exists_max M
  have h0 := hδ a
  obtain ⟨K, hK, hK1, hK2⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop (M b)).and (eventually_ge_atTop (48 / δ a)))).exists
  choose! s _ hs using fun N (hN : (0 : ℝ) ≤ N) => bare_finite τ hR hK hN
  have lim := tendsto_finsetSum univ fun i _ => ((freq' hτ (h.lo_le i) (fun N => s N + R) (-(2 * R))).mul_const ((W i).A.card : ℝ)).sub
    ((freq' hτ (h.lo_le i) (fun N => s N - R) (2 * R)).mul_const ((W i).Z.card : ℝ))
  set G := ∑ i, (W i).gain * ((W i).hi - (W i).lo)
  rw [show _ = G from sum_congr rfl fun i _ => by rw [Tmpl.gain]; ring] at lim
  obtain ⟨N, hN, hN0, hN1, hN2⟩ := ((lim.eventually_const_lt (show G - δ a / 4 < G by linarith)).and ((eventually_gt_atTop 0).and
    ((eventually_ge_atTop (M b * (R + K + 1))).and (eventually_ge_atTop (4 * (12 * (R + K + 1) + 1) / δ a))))).exists
  simp only [ct, mul_sum, sum_div, sum_mul, ← sum_sub_distrib] at hN
  rw [sum_comm] at hN
  have h3 := hs N hN0.le
  have h6 : √3 ≤ 2 := by rw [Real.sqrt_le_left] <;> norm_num
  have h7 : N / K ≤ δ a * N / 48 := by
    rw [div_le_iff₀ h0] at hK2
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  rw [div_le_iff₀ h0] at hN2
  have t := hN.trans_le (sum_le_sum (g := fun _ => G / m - δ a / 2) fun u _ => by
    have h1 := hM u R K (s N) N hR (by linarith) hN0 ((hb u).trans hK1) ((mul_le_mul_of_nonneg_right (hb u) (by linarith)).trans hN1) (key u).1
    have h4 := mul_le_mul_of_nonneg_left ((key u).2 K (s N) N (by linarith)) (show 0 ≤ √3 / 2 by positivity)
    have h5 := mul_le_mul_of_nonneg_right (ha u) hN0.le
    unfold stretchCost at h1 h3
    simp only [mul_div_right_comm _ _ N, mul_assoc, sum_sub_distrib, ← mul_sum]
    rw [← mul_sub, div_mul_eq_mul_div, div_le_iff₀ hN0]
    linarith)
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_sub, mul_div_cancel₀ _ (NeZero.ne (m : ℝ))] at t
  nlinarith [Nat.one_le_cast (α := ℝ).2 (NeZero.one_le (n := m))]

end

end E99Hoop.Slim.S08
