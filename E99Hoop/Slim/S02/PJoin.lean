module

public import E99Hoop.Slim.S02.CircS
public import E99Hoop.Cert.XProd

@[expose] public section

/-! # Piece 3: the product `G·(V - 1)`, cut and joined to one row -/

set_option autoImplicit false

namespace E99Hoop.Slim.S02

open E99Hoop.PairCert

/-- `IsPack.compress` for any step `W`. -/
theorem j_compress {F c W x : ℕ} {f : ℕ → ℤ} (hc : 0 < c) (h : IsPack W c x f) (h0 : ∀ i < c, 0 ≤ f i) (h1 : ∀ i < c, f i + 1 < 2 ^ F) (hW : F * (c + 1) ≤ W) :
    IsPack F c (x % (2 ^ (W - F) - 1)) f := by
  rw [mul_add, mul_one] at hW
  obtain ⟨M, rfl⟩ : ∃ M, W = M + F := ⟨W - F, by omega⟩
  rw [Nat.add_sub_cancel]
  have hM : ∑ i ∈ Finset.range c, (f i).toNat * 2 ^ (F * i) < 2 ^ M - 1 := by
    have a := natsum_lt (w := F) (fun i => (f i).toNat + 1) c fun i hi => by
      have := IsPack.toNat_lt (h1 i hi); have := h0 i hi; show (f i).toNat + 1 < 2 ^ F; omega
    have b : 2 ^ (F * 0) ≤ ∑ i ∈ Finset.range c, 2 ^ (F * i) :=
      Finset.single_le_sum (f := fun i => 2 ^ (F * i)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hc)
    have d : 2 ^ (F * c) ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [add_mul, one_mul, Finset.sum_add_distrib] at a
    rw [mul_zero, pow_zero] at b
    omega
  have hone : 2 ^ M ≡ 1 [MOD 2 ^ M - 1] := ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).2 dvd_rfl).symm
  have hmod : x ≡ ∑ i ∈ Finset.range c, (f i).toNat * 2 ^ (F * i) [MOD 2 ^ M - 1] := by
    rw [h.nat_form h0]
    refine Nat.ModEq.sum fun i _ => Nat.ModEq.mul_left _ ?_
    rw [add_mul, pow_add, pow_mul]
    simpa using (hone.pow i).mul_right (2 ^ (F * i))
  rw [show x % (2 ^ M - 1) = _ from hmod, Nat.mod_eq_of_lt hM]
  exact (natsum_pack F c _).congr fun i hi => Int.toNat_of_nonneg (h0 i hi)

/-- The cut digits fit into `k.F` bits. -/
theorem j_dig {Q : Par} {k : CP} (h : GoodF Q k) {x : ℤ} (hx : 16 * |x| ≤ 102 * (2 ^ Q.sm * 2 ^ Q.se)) :
    0 ≤ (x + 2 ^ (Q.sX - 1)) / 2 ^ Q.sX + Q.bX ∧ (x + 2 ^ (Q.sX - 1)) / 2 ^ Q.sX + Q.bX + 1 < 2 ^ k.F := by
  have hA := h.good.sX_add
  have hB := h.good.smse
  have hX : (0 : ℤ) < 2 ^ Q.sX := by positivity
  have h1 : (1 : ℤ) ≤ 2 ^ Q.sx := one_le_pow₀ (by norm_num)
  have e := pow_pred (k := Q.sX) (by have := h.good.sX_lo; omega)
  have r := round_abs x _ (show (0 : ℤ) < 2 ^ (Q.sX - 1) by positivity)
  rw [← e] at r
  have eX : (2 : ℤ) ^ Q.sX * 2 ^ Q.sx = 2 * (2 ^ Q.sm * 2 ^ Q.se) := by rw [← pow_add, hA, pow_succ, pow_add]; ring
  have q := mul_le_mul_of_nonneg_left h1 hX.le
  have hD : |(x + 2 ^ (Q.sX - 1)) / 2 ^ Q.sX| ≤ 4 * 2 ^ Q.sx := le_of_mul_le_mul_right (by linarith) hX
  have hb : (Q.bX : ℤ) = 2 ^ (Q.F - 2 - Q.sX) := by unfold Par.bX; push_cast; rfl
  have b1 : (2 : ℤ) ^ (Q.sx + 3) ≤ 2 ^ (Q.F - 2 - Q.sX) := pow_le_pow_right₀ (by norm_num) (by omega)
  have b2 : (2 : ℤ) ^ (Q.F - 2 - Q.sX) ≤ 2 ^ (Q.sx + 4) := pow_le_pow_right₀ (by norm_num) h.good.bx_hi
  have b3 : (2 : ℤ) ^ (Q.sx + 5) ≤ 2 ^ k.F := pow_le_pow_right₀ (by norm_num) h.h9
  rw [pow_add] at b1 b2 b3
  have := abs_le.1 hD
  rw [hb]
  constructor <;> linarith

theorem j_join {Q : Par} {k : CP} (h : GoodF Q k) {l : List ℕ} {x : ℕ → ℤ} (hl : l.length = Q.nc)
    (hx : ∀ z < Q.nc, IsPack (48 * Q.F) Q.c (l.getD z 0) (fun t => (x (Q.c * z + t) + 2 ^ (Q.sX - 1)) / 2 ^ Q.sX + Q.bX) ∧
      ∀ t < Q.c, 16 * |x (Q.c * z + t)| ≤ 102 * (2 ^ Q.sm * 2 ^ Q.se)) :
    IsPack k.F Q.n (join Q k l) (fun j => (x j + 2 ^ (Q.sX - 1)) / 2 ^ Q.sX + Q.bX) := by
  have a := catL_pack (w := k.F) (c := Q.c) (f := fun j => (x j + 2 ^ (Q.sX - 1)) / 2 ^ Q.sX + Q.bX) (l.map fun y => y % (2 ^ (48 * Q.F - k.F) - 1)) fun z hz => by
    rw [List.length_map] at hz
    rw [getD_mapX _ l z 0 0 hz]
    obtain ⟨u, v⟩ := hx z (hl ▸ hz)
    exact j_compress h.good.c_pos u (fun i hi => (j_dig h (v i hi)).1) (fun i hi => (j_dig h (v i hi)).2) h.h10
  rw [List.length_map, hl] at a
  unfold join
  rw [mapL_eq]
  exact a

/-- **Piece 3.** The product `G·(V - 1)`, cut and joined to one row. -/
theorem join_spec {Q : Par} {k : CP} (h : GoodF Q k) {G : Pr} {g1 g2 : ℕ → ℤ} (hg : ∀ j < Q.n, 2 * |g1 j| ≤ 3 * 2 ^ Q.sm ∧ 2 * |g2 j| ≤ 3 * 2 ^ Q.sm)
    (h1 : IsPack Q.F Q.n G.re (fun j => g1 j + 2 ^ (Q.sm + 2))) (h2 : IsPack Q.F Q.n G.im (fun j => g2 j + 2 ^ (Q.sm + 2))) {es : List Pr} {e : ℕ → ℤ × ℤ}
    (hes : es.length = Q.nc ∧ ∀ z < Q.nc, IsPack (47 * Q.F) Q.c (es.getD z ⟨0, 0⟩).re (fun l => (e (Q.c * z + l)).1 + 2 ^ (Q.se + 1)) ∧
      IsPack (47 * Q.F) Q.c (es.getD z ⟨0, 0⟩).im (fun l => (e (Q.c * z + l)).2 + 2 ^ (Q.se + 1)))
    (he : ∀ j < Q.n, 16 * |(e j).1| ≤ 17 * 2 ^ Q.se ∧ 16 * |(e j).2| ≤ 17 * 2 ^ Q.se) :
    IsPack k.F Q.n (join Q k (mapL Pr.re (cuts Q G es))) (fun j => (g1 j * ((e j).1 - 2 ^ Q.se) - g2 j * (e j).2 + 2 ^ (Q.sX - 1)) / 2 ^ Q.sX + Q.bX) ∧
      IsPack k.F Q.n (join Q k (mapL Pr.im (cuts Q G es))) (fun j => (g1 j * (e j).2 + g2 j * ((e j).1 - 2 ^ Q.se) + 2 ^ (Q.sX - 1)) / 2 ^ Q.sX + Q.bX) := by
  obtain ⟨hl, hes⟩ := hes
  have hE : (0 : ℤ) < 2 ^ Q.se := by positivity
  have hME : (0 : ℤ) < 2 ^ Q.sm * 2 ^ Q.se := by positivity
  have hF := h.good.F_pos
  have hs := h.good.smse
  have hw : 2 ^ (Q.se + 2) ≤ 2 ^ (47 * Q.F) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp : 0 < 2 ^ Q.se := by positivity
  rw [pow_add] at hw
  set g : ℕ → ℤ × ℤ := fun j => (g1 j, g2 j) with eg
  set e' : ℕ → ℤ × ℤ := fun j => ((e j).1 - 2 ^ Q.se, (e j).2) with ee
  have hg' : ∀ j < Q.n, |(g j).1| + |(g j).2| ≤ 3 * 2 ^ Q.sm := fun j hj => by have := hg j hj; simp only [eg]; linarith
  have hl' : (mapL (sgE Q) es).length = Q.nc := by rw [mapL_eq, List.length_map, hl]
  obtain ⟨pl, pt⟩ := prodC_pack h.good hg' ⟨h1, h2⟩ (es := mapL (sgE Q) es) (e := e') hl' fun z hz => by
    rw [mapL_eq, getD_mapX _ es z (Pr.mk 0 0) (Pr.mk 0 0) (by omega)]
    constructor
    · refine IsPack.congr (IsPack.signed (b := 3 * 2 ^ Q.se) (by omega) (by omega) (hes z hz).1) fun i _ => ?_
      simp only [sg1, ee]
      split_ifs
      · push_cast; ring
      · rfl
    · refine IsPack.congr (IsPack.signed (b := 2 ^ (Q.se + 1)) (by omega) (by rw [pow_succ]; omega) (hes z hz).2) fun i _ => ?_
      simp only [sg1, ee]
      split_ifs
      · push_cast; ring
      · rfl
  have bd : ∀ z < Q.nc, ∀ t, 16 * |dA Q g e' z t - dN Q g e' z t| ≤ 102 * (2 ^ Q.sm * 2 ^ Q.se) ∧ 16 * |dI Q g e' z t| ≤ 102 * (2 ^ Q.sm * 2 ^ Q.se) := by
    intro z hz t
    rw [show (102 : ℤ) * (2 ^ Q.sm * 2 ^ Q.se) = 51 * (2 ^ Q.sm * 2 ^ (Q.se + 1)) by rw [pow_succ]; ring]
    refine d_bd (P := { Q with se := Q.se + 1 }) hg' (fun j hj => ?_) hz t
    obtain ⟨a, b⟩ := he j hj
    have c := abs_sub (e j).1 (2 ^ Q.se)
    rw [abs_of_pos hE] at c
    show 16 * |(e j).1 - 2 ^ Q.se| ≤ 17 * 2 ^ (Q.se + 1) ∧ 16 * |(e j).2| ≤ 17 * 2 ^ (Q.se + 1)
    rw [pow_succ]
    constructor <;> linarith
  have dg : ∀ z, ∀ t < Q.c, dA Q g e' z (48 * t) - dN Q g e' z (48 * t) = g1 (Q.c * z + t) * ((e (Q.c * z + t)).1 - 2 ^ Q.se) - g2 (Q.c * z + t) * (e (Q.c * z + t)).2 ∧
      dI Q g e' z (48 * t) = g1 (Q.c * z + t) * (e (Q.c * z + t)).2 + g2 (Q.c * z + t) * ((e (Q.c * z + t)).1 - 2 ^ Q.se) := by
    intro z t ht
    unfold dA dN dI
    simp only [pr_diag h.good.c_hi ht, eg, ee, and_self]
  have hc : (cuts Q G es).length = Q.nc := by unfold cuts; rw [mapL_eq, List.length_map, pl]
  have ct : ∀ z < Q.nc, (cuts Q G es).getD z ⟨0, 0⟩ = cutX Q.con ((prodC Q.con G (mapL (sgE Q) es)).getD z ⟨0, 0, 0⟩) := fun z hz => by
    unfold cuts; rw [mapL_eq, getD_mapX _ _ z (Tr.mk 0 0 0) (Pr.mk 0 0) (by omega)]
  have cp := fun z hz => cutX_pack h.good (pt z hz) fun i => ⟨by linarith [(bd z hz i).1], by linarith [(bd z hz i).2]⟩
  constructor
  · refine j_join h (x := fun j => g1 j * ((e j).1 - 2 ^ Q.se) - g2 j * (e j).2) (by rw [mapL_eq, List.length_map, hc]) fun z hz => ⟨?_, fun t ht => ?_⟩
    · rw [mapL_eq, getD_mapX _ _ z ⟨0, 0⟩ 0 (by omega), ct z hz]
      exact (cp z hz).1.congr fun t ht => by rw [(dg z t ht).1]
    · have := (bd z hz (48 * t)).1; rwa [(dg z t ht).1] at this
  · refine j_join h (x := fun j => g1 j * (e j).2 + g2 j * ((e j).1 - 2 ^ Q.se)) (by rw [mapL_eq, List.length_map, hc]) fun z hz => ⟨?_, fun t ht => ?_⟩
    · rw [mapL_eq, getD_mapX _ _ z ⟨0, 0⟩ 0 (by omega), ct z hz]
      exact (cp z hz).2.congr fun t ht => by rw [(dg z t ht).2]
    · have := (bd z hz (48 * t)).2; rwa [(dg z t ht).2] at this

end E99Hoop.Slim.S02
