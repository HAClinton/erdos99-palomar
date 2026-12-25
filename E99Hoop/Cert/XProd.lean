module

public import E99Hoop.Cert.XBound

@[expose] public section

/-!
# The turned table of `E`, the products and the cut of `X` (push PAIRCERT, helper B)

`turnE` joins the end of one chunk and the beginning of the next; `prodC` multiplies signed rows, whose last digit is 1; `cutX` cuts the digits at the places `48 l` out of the sum
of the three corners.
-/

set_option autoImplicit false

namespace E99Hoop.PairCert

/- ### `turnE` -/

/-- A digit of a signed row: `f`, and a last digit 1 at the place `c`. -/
def sg1 (c : ℕ) (f : ℕ → ℤ) (t : ℕ) : ℤ := if t < c then f t else 1

theorem mod_chunk {c nc k v : ℕ} (hv : v < c) : (c * k + v) % (c * nc) = c * (k % nc) + v := by
  rw [Nat.mod_mul, Nat.mul_add_mod, Nat.mod_eq_of_lt hv, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, Nat.add_zero, Nat.add_comm]

/-- One number of `turnE`. -/
theorem turn_num {P : Par} (h : P.Good) {e : ℕ → ℤ} (he : ∀ j < P.n, 16 * |e j| ≤ 17 * 2 ^ P.se) {a b z rot : ℕ}
    (ha : IsPack (47 * P.F) P.c a (fun l => e (P.c * ((z + rot / P.c) % P.nc) + l) + 2 ^ (P.se + 1)))
    (hb : IsPack (47 * P.F) P.c b (fun l => e (P.c * ((z + (rot / P.c + 1)) % P.nc) + l) + 2 ^ (P.se + 1))) :
    IsPack (47 * P.F) (P.c + 1) ((a >>> (47 * P.F * (rot % P.c)) + (b &&& (2 ^ (47 * P.F * (rot % P.c)) - 1)) <<< (47 * P.F * (P.c - rot % P.c))) + P.con.topE)
      (sg1 P.c fun l => e ((P.c * z + l + rot) % P.n)) := by
  have hc := h.c_pos
  have hr : rot % P.c < P.c := Nat.mod_lt _ hc
  have hrot := Nat.div_add_mod rot P.c
  set r : ℕ := rot % P.c with hr'
  set q : ℕ := rot / P.c with hq'
  have hE : (0 : ℤ) < 2 ^ P.se := by positivity
  have eE : (2 : ℤ) ^ (P.se + 1) = 2 * 2 ^ P.se := by rw [pow_succ]; ring
  have eF : (2 : ℤ) ^ (P.se + 2) = 4 * 2 ^ P.se := by rw [pow_add]; ring
  have hF : (2 : ℤ) ^ (P.se + 2) ≤ 2 ^ (47 * P.F) := pow_le_pow_right₀ (by norm_num) (by have := h.smse; omega)
  have hin : ∀ k l : ℕ, l < P.c → P.c * (k % P.nc) + l < P.n := by
    intro k l hl
    have h1 : k % P.nc < P.nc := Nat.mod_lt _ h.nc_pos
    calc P.c * (k % P.nc) + l < P.c * (k % P.nc) + P.c := by omega
      _ = P.c * (k % P.nc + 1) := by ring
      _ ≤ P.c * P.nc := Nat.mul_le_mul_left _ h1
  have lo : ∀ k l : ℕ, l < P.c → 0 ≤ e (P.c * (k % P.nc) + l) + 2 ^ (P.se + 1) := by
    intro k l hl; have := he _ (hin k l hl); have := neg_abs_le (e (P.c * (k % P.nc) + l)); rw [eE]; linarith
  have up : ∀ k l : ℕ, l < P.c → e (P.c * (k % P.nc) + l) + 2 ^ (P.se + 1) < 2 ^ (47 * P.F) := by
    intro k l hl; have := he _ (hin k l hl); have := le_abs_self (e (P.c * (k % P.nc) + l)); rw [eE]; linarith
  have h1 := ha.drop (fun l hl => lo _ l hl) (fun l hl => up _ l hl) r
  have h2 := hb.take (fun l hl => lo _ l hl) (fun l hl => up _ l hl) hr.le
  have h3 := (h1.append h2).pad (m := P.c + 1) (by omega)
  have h4 := h3.add h.topE_pack
  rw [Nat.shiftLeft_eq]
  refine h4.congr ?_
  intro t ht
  unfold sg1
  by_cases c1 : t < P.c
  · rw [if_pos (by omega), if_pos c1, if_pos c1]
    by_cases c2 : t < P.c - r
    · rw [if_pos c2]
      have e1 : P.c * z + t + rot = P.c * (z + q) + (r + t) := by rw [← hrot]; ring
      have e2 : (P.c * z + t + rot) % P.n = P.c * ((z + q) % P.nc) + (r + t) := by
        rw [e1]; exact mod_chunk (by omega)
      beta_reduce; rw [e2]; ring
    · rw [if_neg c2]
      have e1 : P.c * z + t + rot = P.c * (z + (q + 1)) + (t - (P.c - r)) := by
        have e3 : P.c * (z + (q + 1)) = P.c * z + P.c * q + P.c := by ring
        rw [← hrot, e3]; omega
      have e2 : (P.c * z + t + rot) % P.n = P.c * ((z + (q + 1)) % P.nc) + (t - (P.c - r)) := by
        rw [e1]; exact mod_chunk (by omega)
      beta_reduce; rw [e2]; ring
  · rw [if_neg (by omega), if_neg c1, if_neg c1]; ring

/-- The row of chunks of one wave in the table of `E`. -/
def EsHolds (P : Par) (es : List Pr) (e : ℕ → ℤ × ℤ) : Prop :=
  es.length = P.nc ∧ ∀ z < P.nc, IsPack (47 * P.F) P.c (es.getD z ⟨0, 0⟩).re (fun l => (e (P.c * z + l)).1 + 2 ^ (P.se + 1)) ∧
    IsPack (47 * P.F) P.c (es.getD z ⟨0, 0⟩).im (fun l => (e (P.c * z + l)).2 + 2 ^ (P.se + 1))

theorem rotL_length {α : Type} (l : List α) (q : ℕ) (hq : q ≤ l.length) : (rotL l q).length = l.length := by
  rw [rotL_eq, List.length_append, List.length_drop, List.length_take, min_eq_left hq]; omega

theorem turnE_pack {P : Par} (h : P.Good) {es : List Pr} {e : ℕ → ℤ × ℤ} (hes : EsHolds P es e)
    (he : ∀ j < P.n, 16 * |(e j).1| ≤ 17 * 2 ^ P.se ∧ 16 * |(e j).2| ≤ 17 * 2 ^ P.se) {rot : ℕ} (hrot : rot < P.n) :
    (turnE P.con rot es).length = P.nc ∧ ∀ z < P.nc,
      IsPack (47 * P.F) (P.c + 1) ((turnE P.con rot es).getD z ⟨0, 0⟩).re (sg1 P.c fun l => (e ((P.c * z + l + rot) % P.n)).1) ∧
        IsPack (47 * P.F) (P.c + 1) ((turnE P.con rot es).getD z ⟨0, 0⟩).im (sg1 P.c fun l => (e ((P.c * z + l + rot) % P.n)).2) := by
  obtain ⟨hl, hes⟩ := hes
  have hq : rot / P.c < P.nc := Nat.div_lt_of_lt_mul hrot
  have l1 : (rotL es (rot / P.c)).length = P.nc := by rw [rotL_length _ _ (by omega), hl]
  have l2 : (rotL es (rot / P.c + 1)).length = P.nc := by rw [rotL_length _ _ (by omega), hl]
  have key : turnE P.con rot es = List.zipWith (fun a b : Pr => Pr.mk
      ((a.re >>> (47 * P.F * (rot % P.c)) + (b.re &&& (2 ^ (47 * P.F * (rot % P.c)) - 1)) <<< (47 * P.F * (P.c - rot % P.c))) + P.con.topE)
      ((a.im >>> (47 * P.F * (rot % P.c)) + (b.im &&& (2 ^ (47 * P.F * (rot % P.c)) - 1)) <<< (47 * P.F * (P.c - rot % P.c))) + P.con.topE))
      (rotL es (rot / P.c)) (rotL es (rot / P.c + 1)) := by
    rw [← zipL_eq]; rfl
  refine ⟨by rw [key, List.length_zipWith, l1, l2, min_self], ?_⟩
  intro z hz
  rw [key, getD_zip' _ _ _ z (Pr.mk 0 0) (Pr.mk 0 0) (Pr.mk 0 0) (by omega) (by omega), getD_rotL _ es _ z (by omega) (by omega), getD_rotL _ es _ z (by omega) (by omega), hl]
  have a := hes ((z + rot / P.c) % P.nc) (Nat.mod_lt _ h.nc_pos)
  have b := hes ((z + (rot / P.c + 1)) % P.nc) (Nat.mod_lt _ h.nc_pos)
  exact ⟨turn_num h (e := fun j => (e j).1) (fun j hj => (he j hj).1) a.1 b.1, turn_num h (e := fun j => (e j).2) (fun j hj => (he j hj).2) a.2 b.2⟩

/- ### `chunkG` -/

theorem chunkG_pack {P : Par} (h : P.Good) {g : ℕ → ℤ} (hg : ∀ j < P.n, |g j| ≤ 3 * 2 ^ P.sm) {x z : ℕ} (hz : z < P.nc) (hx : IsPack P.F P.n x (fun j => g j + 2 ^ (P.sm + 2))) :
    IsPack P.F (P.c + 1) (chunkG P.con x z) (sg1 P.c fun l => g (P.c * z + l)) := by
  have hM : (0 : ℤ) < 2 ^ P.sm := by positivity
  have eM : (2 : ℤ) ^ (P.sm + 2) = 4 * 2 ^ P.sm := by rw [pow_add]; ring
  have eM3 : (2 : ℤ) ^ (P.sm + 3) = 8 * 2 ^ P.sm := by rw [pow_add]; ring
  have hF : (2 : ℤ) ^ (P.sm + 3) ≤ 2 ^ P.F := pow_le_pow_right₀ (by norm_num) (by have := h.smse; omega)
  have h1 := IsPack.chunk (c := P.c) (nc := P.nc) (z := z) hx (fun j hj => by have := hg j hj; have := neg_abs_le (g j); rw [eM]; linarith)
    (fun j hj => by have := hg j hj; have := le_abs_self (g j); rw [eM]; linarith) hz
  have h2 := (h1.pad (m := P.c + 1) (by omega)).add h.topG_pack
  refine IsPack.congr (x := chunkG P.con x z) h2 ?_
  intro t _
  unfold sg1
  by_cases c1 : t < P.c
  · rw [if_pos c1, if_pos c1, if_pos c1]; ring
  · rw [if_neg c1, if_neg c1, if_neg c1]; ring

/- ### Products -/

/-- The digits of a product of a dense row and a row with step 47. -/
def pr (c : ℕ) (u v : ℕ → ℤ) (t : ℕ) : ℤ := if t % 47 ≤ c then u (t % 47) * v (t / 47) else 0

theorem pr_diag {c l : ℕ} (hc : c ≤ 45) (hl : l < c) (f g : ℕ → ℤ) : pr c (sg1 c f) (sg1 c g) (48 * l) = f l * g l := by
  have e1 : 48 * l % 47 = l := by omega
  have e2 : 48 * l / 47 = l := by omega
  unfold pr sg1
  rw [e1, e2, if_pos hl.le, if_pos hl, if_pos hl]

theorem mul_pack {P : Par} (h : P.Good) {x y : ℕ} {u v : ℕ → ℤ} (hx : IsPack P.F (P.c + 1) x u) (hy : IsPack (47 * P.F) (P.c + 1) y v) :
    IsPack P.F (48 * P.c + 1) (x * y) (pr P.c u v) := hx.mulc hy (by have := h.c_hi; omega)

/-- A triple: real part, what is taken off, imaginary part. -/
structure TrHolds (P : Par) (t : Tr) (A N I : ℕ → ℤ) : Prop where
  re : IsPack P.F (48 * P.c + 1) t.re A
  ng : IsPack P.F (48 * P.c + 1) t.ng N
  im : IsPack P.F (48 * P.c + 1) t.im I

theorem TrHolds.add {P : Par} {t t' : Tr} {A N I A' N' I' : ℕ → ℤ} (h : TrHolds P t A N I) (h' : TrHolds P t' A' N' I') :
    TrHolds P (addT t t') (fun i => A i + A' i) (fun i => N i + N' i) (fun i => I i + I' i) := ⟨h.re.add h'.re, h.ng.add h'.ng, h.im.add h'.im⟩

/-- The digits of the products of a wave at a corner, chunk `z`: `e` is already turned. -/
def dA (P : Par) (g e : ℕ → ℤ × ℤ) (z : ℕ) : ℕ → ℤ := pr P.c (sg1 P.c fun l => (g (P.c * z + l)).1) (sg1 P.c fun l => (e (P.c * z + l)).1)
def dN (P : Par) (g e : ℕ → ℤ × ℤ) (z : ℕ) : ℕ → ℤ := pr P.c (sg1 P.c fun l => (g (P.c * z + l)).2) (sg1 P.c fun l => (e (P.c * z + l)).2)
def dI (P : Par) (g e : ℕ → ℤ × ℤ) (z t : ℕ) : ℤ := pr P.c (sg1 P.c fun l => (g (P.c * z + l)).1) (sg1 P.c fun l => (e (P.c * z + l)).2) t +
  pr P.c (sg1 P.c fun l => (g (P.c * z + l)).2) (sg1 P.c fun l => (e (P.c * z + l)).1) t

theorem prodC_pack {P : Par} (h : P.Good) {x : Pr} {g : ℕ → ℤ × ℤ} (hg : ∀ j < P.n, |(g j).1| + |(g j).2| ≤ 3 * 2 ^ P.sm)
    (hx : IsPack P.F P.n x.re (fun j => (g j).1 + 2 ^ (P.sm + 2)) ∧ IsPack P.F P.n x.im (fun j => (g j).2 + 2 ^ (P.sm + 2))) {es : List Pr} {e : ℕ → ℤ × ℤ}
    (hl : es.length = P.nc) (he : ∀ z < P.nc, IsPack (47 * P.F) (P.c + 1) (es.getD z ⟨0, 0⟩).re (sg1 P.c fun l => (e (P.c * z + l)).1) ∧
      IsPack (47 * P.F) (P.c + 1) (es.getD z ⟨0, 0⟩).im (sg1 P.c fun l => (e (P.c * z + l)).2)) :
    (prodC P.con x es).length = P.nc ∧ ∀ z < P.nc, TrHolds P ((prodC P.con x es).getD z ⟨0, 0, 0⟩) (dA P g e z) (dN P g e z) (dI P g e z) := by
  have key : prodC P.con x es = List.zipWith (fun (z : ℕ) (E : Pr) => Tr.mk (chunkG P.con x.re z * E.re) (chunkG P.con x.im z * E.im)
      (chunkG P.con x.re z * E.im + chunkG P.con x.im z * E.re)) (List.range' 0 P.nc) es := by
    rw [← zipL_eq, ← iota_eq]; rfl
  refine ⟨by rw [key, List.length_zipWith, List.length_range', hl, min_self], ?_⟩
  intro z hz
  have ez : (List.range' 0 P.nc).getD z 0 = z := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_range']; exact hz), List.getElem_range']; omega
  rw [key, getD_zip' _ _ _ z 0 (Pr.mk 0 0) (Tr.mk 0 0 0) (by rw [List.length_range']; exact hz) (by omega), ez]
  have c1 := chunkG_pack h (g := fun j => (g j).1) (fun j hj => by have := hg j hj; have := abs_nonneg (g j).2; linarith) hz hx.1
  have c2 := chunkG_pack h (g := fun j => (g j).2) (fun j hj => by have := hg j hj; have := abs_nonneg (g j).1; linarith) hz hx.2
  obtain ⟨e1, e2⟩ := he z hz
  exact ⟨mul_pack h c1 e1, mul_pack h c2 e2, (mul_pack h c1 e2).add (mul_pack h c2 e1)⟩

/-- Every digit of the products is small, off the diagonal too. -/
theorem d_bd {P : Par} {g e : ℕ → ℤ × ℤ} (hg : ∀ j < P.n, |(g j).1| + |(g j).2| ≤ 3 * 2 ^ P.sm)
    (he : ∀ j < P.n, 16 * |(e j).1| ≤ 17 * 2 ^ P.se ∧ 16 * |(e j).2| ≤ 17 * 2 ^ P.se) {z : ℕ} (hz : z < P.nc) (t : ℕ) :
    16 * |dA P g e z t - dN P g e z t| ≤ 51 * (2 ^ P.sm * 2 ^ P.se) ∧ 16 * |dI P g e z t| ≤ 51 * (2 ^ P.sm * 2 ^ P.se) := by
  have hM : (1 : ℤ) ≤ 2 ^ P.sm := one_le_pow₀ (by norm_num)
  have hE : (1 : ℤ) ≤ 2 ^ P.se := one_le_pow₀ (by norm_num)
  have hME : (0 : ℤ) ≤ 2 ^ P.sm * 2 ^ P.se := by positivity
  have hin : ∀ l < P.c, P.c * z + l < P.n := by
    intro l hl
    calc P.c * z + l < P.c * z + P.c := by omega
      _ = P.c * (z + 1) := by ring
      _ ≤ P.c * P.nc := Nat.mul_le_mul_left _ hz
  unfold dA dN dI pr
  by_cases c1 : t % 47 ≤ P.c
  · rw [if_pos c1, if_pos c1, if_pos c1, if_pos c1]
    have u : |sg1 P.c (fun l => (g (P.c * z + l)).1) (t % 47)| + |sg1 P.c (fun l => (g (P.c * z + l)).2) (t % 47)| ≤ 3 * 2 ^ P.sm := by
      unfold sg1
      split_ifs with c2
      · exact hg _ (hin _ c2)
      · rw [abs_one]; linarith
    have v : 16 * |sg1 P.c (fun l => (e (P.c * z + l)).1) (t / 47)| ≤ 17 * 2 ^ P.se ∧ 16 * |sg1 P.c (fun l => (e (P.c * z + l)).2) (t / 47)| ≤ 17 * 2 ^ P.se := by
      unfold sg1
      split_ifs with c2
      · exact he _ (hin _ c2)
      · rw [abs_one]; constructor <;> linarith
    have r := prod_abs (g1 := sg1 P.c (fun l => (g (P.c * z + l)).1) (t % 47)) (g2 := sg1 P.c (fun l => (g (P.c * z + l)).2) (t % 47)) v.1 v.2
    have w := mul_le_mul_of_nonneg_right u (show (0 : ℤ) ≤ 17 * 2 ^ P.se by positivity)
    constructor
    · linarith [r.1]
    · linarith [r.2]
  · rw [if_neg c1, if_neg c1, if_neg c1, if_neg c1]
    simp only [sub_zero, add_zero, abs_zero, mul_zero]
    constructor <;> linarith

/- ### The cut of `X` -/

theorem cutX_num {P : Par} (h : P.Good) {x q : ℕ} {A N : ℕ → ℤ} (hx : IsPack P.F (48 * P.c + 1) x A) (hq : IsPack P.F (48 * P.c + 1) q N)
    (hb : ∀ t, 16 * |A t - N t| ≤ 153 * (2 ^ P.sm * 2 ^ P.se)) :
    IsPack (48 * P.F) P.c (((P.con.kpX + x) - q) >>> P.sX &&& P.con.m48X) (fun l => (A (48 * l) - N (48 * l) + 2 ^ (P.sX - 1)) / 2 ^ P.sX + P.bX) := by
  have hF := h.F_pos
  have hc := h.c_pos
  have hsF : P.sX ≤ P.F - 2 := by have := h.sX_add; have := h.sx_lo; have := h.smse; omega
  have hk : IsPack P.F (48 * P.c + 1) P.con.kpX (fun _ => 2 ^ (P.F - 2) + 2 ^ (P.sX - 1)) := by
    refine (const_pack hF (48 * P.c + 1) (2 ^ (P.F - 2) + 2 ^ (P.sX - 1))).congr ?_
    intro i _; push_cast; ring
  have hME : (0 : ℤ) < 2 ^ P.sm * 2 ^ P.se := by positivity
  have e1 : (16 : ℤ) * (2 ^ P.sm * 2 ^ P.se) ≤ 2 ^ (P.F - 2) := by
    calc (16 : ℤ) * (2 ^ P.sm * 2 ^ P.se) = 2 ^ (P.sm + P.se + 4) := by rw [pow_add, pow_add]; ring
      _ ≤ 2 ^ (P.F - 2) := pow_le_pow_right₀ (by norm_num) (by have := h.smse; omega)
  have e2 : (2 : ℤ) ^ (P.sX - 1) ≤ 2 ^ (P.F - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have e3 : (2 : ℤ) ^ P.F = 4 * 2 ^ (P.F - 2) := by
    calc (2 : ℤ) ^ P.F = 2 ^ (P.F - 2 + 2) := by congr 1; have := h.smse; omega
      _ = 4 * 2 ^ (P.F - 2) := by rw [pow_add]; ring
  have e4 : (0 : ℤ) < 2 ^ (P.sX - 1) := by positivity
  have lo : ∀ t : ℕ, 0 ≤ 2 ^ (P.F - 2) + 2 ^ (P.sX - 1) + A t - N t := by
    intro t; have := hb t; have := neg_abs_le (A t - N t); linarith
  have up : ∀ t : ℕ, 2 ^ (P.F - 2) + 2 ^ (P.sX - 1) + A t - N t < 2 ^ P.F := by
    intro t; have := hb t; have := le_abs_self (A t - N t); rw [e3]; linarith
  have h1 := (hk.add hx).sub hq (fun t _ => by linarith [lo t])
  have h2 := h1.pick (k := 48) (c := P.c) (s := P.sX) (m := P.F - P.sX) hF (by norm_num) (fun t _ => lo t) (fun t _ => up t) (by omega) (by omega)
    (fun l _ => by have e : P.sX + (P.F - P.sX) = P.F := by omega
                   rw [e]; exact up _)
  refine h2.congr ?_
  intro l _
  have e5 : (2 : ℤ) ^ (P.F - 2) = P.bX * 2 ^ P.sX := by
    unfold Par.bX; push_cast; rw [← pow_add]; congr 1; omega
  have e6 : (2 : ℤ) ^ (P.F - 2) + 2 ^ (P.sX - 1) + A (48 * l) - N (48 * l) = (A (48 * l) - N (48 * l) + 2 ^ (P.sX - 1)) + P.bX * 2 ^ P.sX := by rw [← e5]; ring
  rw [e6, Int.add_mul_ediv_right _ _ (by positivity)]

theorem cutX_pack {P : Par} (h : P.Good) {t : Tr} {A N I : ℕ → ℤ} (ht : TrHolds P t A N I)
    (hb : ∀ i, 16 * |A i - N i| ≤ 153 * (2 ^ P.sm * 2 ^ P.se) ∧ 16 * |I i| ≤ 153 * (2 ^ P.sm * 2 ^ P.se)) :
    IsPack (48 * P.F) P.c (cutX P.con t).re (fun l => (A (48 * l) - N (48 * l) + 2 ^ (P.sX - 1)) / 2 ^ P.sX + P.bX) ∧
      IsPack (48 * P.F) P.c (cutX P.con t).im (fun l => (I (48 * l) + 2 ^ (P.sX - 1)) / 2 ^ P.sX + P.bX) := by
  refine ⟨cutX_num h ht.re ht.ng fun i => (hb i).1, ?_⟩
  have h1 := cutX_num h ht.im (zero_pack P.F (48 * P.c + 1)) (fun i => by rw [sub_zero]; exact (hb i).2)
  rw [Nat.sub_zero] at h1
  refine IsPack.congr (x := (cutX P.con t).im) h1 ?_
  intro l _
  rw [sub_zero]

end E99Hoop.PairCert
