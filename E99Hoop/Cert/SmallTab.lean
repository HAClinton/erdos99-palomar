module

public import E99Hoop.Cert.SmallRows
public import E99Hoop.Cert.Spec2
public import E99Hoop.Cert.Groups

@[expose] public section

/-!
# The small tables of a layout (push PAIRCERT, task I)

`tabOK_of`: `smallOK … = true`, the groups and the two fields about the circle table give `TabOK`; `tabOK_R`, `tabOK_A`: for the two tables.
-/

open Real

set_option autoImplicit false

namespace E99Hoop.PairCert

noncomputable section

/- ### Parameters -/

theorem good_of {P : Par} (h : goodOK P = true) : P.Good := by
  simp only [goodOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩ := h
  exact ⟨h1, h2, h3, Nat.dvd_of_mod_eq_zero h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, Nat.dvd_of_mod_eq_zero h20, Nat.dvd_of_mod_eq_zero h21, h22, h23⟩

/- ### The series and the turns -/

theorem coef_spec {su x f : ℕ} (hf : 0 < f) (h : coefOK su x f = true) : |(x : ℝ) - 2 ^ su / f| ≤ 1 := by
  simp only [coefOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  have h1 : (x : ℝ) * f ≤ 2 ^ su + f := by exact_mod_cast h.1
  have h2 : (2 : ℝ) ^ su ≤ x * f + f := by exact_mod_cast h.2
  have h3 : (2 : ℝ) ^ su / f ≤ x + 1 := by rw [div_le_iff₀ hf']; linarith
  have h4 : (x : ℝ) - 1 ≤ 2 ^ su / f := by rw [le_div_iff₀ hf']; linarith
  rw [abs_le]
  constructor <;> linarith

theorem last_spec {P : Par} (hF : 0 < P.F) {x f : ℕ} (hf : 0 < f) (h1 : 2 ^ (P.su + 1) ≤ x % 2 ^ P.F) (h2 : x = x % 2 ^ P.F * rep P.F P.c)
    (h3 : coefOK P.su (x % 2 ^ P.F - 2 ^ (P.su + 1)) f = true) :
    ∃ v : ℤ, |(v : ℝ) - 2 ^ P.su / f| ≤ 1 ∧ IsPack P.F P.c x (fun _ => v + 2 ^ (P.su + 1)) := by
  refine ⟨((x % 2 ^ P.F - 2 ^ (P.su + 1) : ℕ) : ℤ), by exact_mod_cast coef_spec hf h3, ?_⟩
  have h := const_pack hF P.c (x % 2 ^ P.F)
  rw [← h2] at h
  refine h.congr fun _ _ => ?_
  rw [Nat.cast_sub h1]
  push_cast
  ring

theorem pow_of {P : Par} (hP : P.Good) {G : Glob} {M J b m : ℕ} (h : powOK P G M J b m = true) : PowOK P G M := by
  have hF := hP.F_pos
  simp only [powOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩, ⟨b1, b2⟩, b3⟩, ⟨c1, c2⟩, c3⟩, d1⟩, d2⟩, d3⟩, e1⟩ := h
  have hS : 2 ^ P.su ≤ 2 ^ 100 := Nat.pow_le_pow_right (by norm_num) a6
  obtain ⟨fc, fs, p1, p2, -, p4⟩ := circle_spec hF (by omega) a4 a5 a3 hS e1
  have hn : 12 * 2 ^ J = P.n := a1.symm
  have p5 := p4 1 fun j hj => by
    have := parts_of_norm (pt_err (b := b) (by omega : J ≤ 62) a4 a5 hj)
    exact ⟨(rnd_near this.1 hS).trans (by norm_num), (rnd_near this.2 hS).trans (by norm_num)⟩
  rw [hn] at p1 p2 p5
  push_cast at p1 p2 p5
  exact
    { sinT := ⟨fs, p2, fun j hj => (p5 j hj).2⟩
      cosT := ⟨fc, p1, fun j hj => (p5 j hj).1⟩
      cs_len := a7
      sn_len := a8
      cs := fun i hi => coef_spec (Nat.factorial_pos _) (a11 i hi).1
      sn := fun i hi => coef_spec (Nat.factorial_pos _) (a11 i hi).2
      cl := last_spec hF (Nat.factorial_pos _) b1 b2 b3
      sl := last_spec hF (Nat.factorial_pos _) c1 c2 c3
      one := by
        rw [d1]
        exact (const_pack hF P.c (3 * 2 ^ P.su)).congr fun _ _ => by push_cast; ring
      zero := by
        rw [d2]
        exact (const_pack hF P.c (2 ^ (P.su + 1))).congr fun _ _ => by push_cast; ring
      M_lo := a9
      M_hi := a10
      taylor := by
        have h1 : (91 : ℝ) ^ (2 * M + 2) * 2 ^ P.su ≤ 100 ^ (2 * M + 2) * (2 * M + 2).factorial := by exact_mod_cast d3
        have h2 : (0 : ℝ) < (2 * M + 2).factorial := by exact_mod_cast Nat.factorial_pos _
        rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact h1 }

/- ### The positions -/

theorem dig_spec {F N x i : ℕ} {f : ℕ → ℤ} (h : IsPack F N x f) (h0 : ∀ i < N, 0 ≤ f i) (h1 : ∀ i < N, f i < 2 ^ F) (hi : i < N) : ((digN F x i : ℕ) : ℤ) = f i := by
  have e : digN F x i = x / 2 ^ (F * i) % 2 ^ F := by
    show (x >>> (F * i)) % 2 ^ F = _
    rw [Nat.shiftRight_eq_div_pow]
  rw [e]
  exact h.digit h0 h1 hi

theorem e_spec {S en ed v : ℕ} {x : ℝ} (hd : 0 < ed) (h : eOK S en ed v = true) (hx : |(v : ℝ) * uu - x| ≤ 4096 * uu) : |(rnd S v : ℝ) - S * x| ≤ (en : ℝ) / ed := by
  simp only [eOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hu := uu_pos
  have e1 := uu_mul
  have hd' : (0 : ℝ) < ed := by exact_mod_cast hd
  have h1' : (ed : ℝ) * (rnd S v * 2 ^ 160 + S * 4096) ≤ ed * (S * v) + en * 2 ^ 160 := by exact_mod_cast h1
  have h2' : (ed : ℝ) * (S * v + S * 4096) ≤ ed * (rnd S v * 2 ^ 160) + en * 2 ^ 160 := by exact_mod_cast h2
  generalize (2 : ℝ) ^ 160 = q at e1 h1' h2'
  generalize (rnd S v : ℝ) = r at h1' h2' ⊢
  have h3 := mul_le_mul_of_nonneg_right h1' hu.le
  have h4 := mul_le_mul_of_nonneg_right h2' hu.le
  have i1 : (ed : ℝ) * (r + S * (4096 * uu)) ≤ ed * (S * (v * uu)) + en := by linear_combination h3 - (ed * r - en) * e1
  have i2 : (ed : ℝ) * (S * (v * uu) + S * (4096 * uu)) ≤ ed * r + en := by linear_combination h4 + (ed * r + en) * e1
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  have j1 := mul_le_mul_of_nonneg_left x1 (Nat.cast_nonneg (α := ℝ) S)
  have j2 := mul_le_mul_of_nonneg_left x2 (Nat.cast_nonneg (α := ℝ) S)
  have k1 : (ed : ℝ) * (r - S * x) ≤ en := by nlinarith
  have k2 : (ed : ℝ) * (S * x - r) ≤ en := by nlinarith
  rw [abs_le]
  constructor
  · have : S * x - r ≤ (en : ℝ) / ed := by rw [le_div_iff₀ hd']; linarith
    linarith
  · rw [le_div_iff₀ hd']; linarith

theorem mem_iota {n i : ℕ} (h : i < n) : i ∈ iota 0 n := by
  rw [iota_eq, List.mem_range'_1]
  omega

theorem pos_of {P : Par} (hP : P.Good) {tr : Trig} {xs : List XRow} {en ed : ℕ} (h : posOK P tr xs en ed = true) :
    (∃ ct sn : ℕ → ℤ, TrigHolds P tr ct sn ∧ TrigBd P ct sn ∧ TrigOK P ct sn ((en : ℝ) / ed) ∧ (∀ xr ∈ xs, ∃ x : ℕ, XHolds P xr ct sn x) ∧ ∀ x < 25, ∃ xr ∈ xs, XHolds P xr ct sn x) ∧
      0 ≤ (en : ℝ) / ed ∧ (en : ℝ) / ed ≤ 1 := by
  have hF := hP.F_pos
  simp only [posOK, Bool.and_eq_true, decide_eq_true_eq, allL_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩ := h
  set A := tr.c.getD 1 0
  set B := tr.s.getD 1 0
  obtain ⟨fc, fs, p1, p2, p3, p4⟩ := circle_spec hF (by norm_num) (by norm_num) (by norm_num) (by norm_num) a4 a5
  have p5 := p4 ((en : ℝ) / ed) fun j hj => by
    have hj' : j < 12 := by simpa using hj
    have near := parts_of_norm (pt_err (J := 2) (b := 12) (by norm_num) (by norm_num) (by norm_num) hj)
    obtain ⟨t1, t2⟩ := turnsL_spec (stepC 2) ⟨0, 0⟩ 12 (csGo (tabAt 2) 0)
    have e : (turnsL (stepC 2) 12 (csGo (tabAt 2) 0)).getD j ⟨0, 0⟩ = pt 2 12 j := by
      rw [t2 j hj', pt, Nat.mod_eq_of_lt hj', Nat.div_eq_of_lt hj', mul_zero]
    have hm : pt 2 12 j ∈ turnsL (stepC 2) 12 (csGo (tabAt 2) 0) := by
      rw [← e, List.getD_eq_getElem _ _ (by rw [t1]; exact hj')]
      exact List.getElem_mem _
    have q := a6 _ hm
    exact ⟨e_spec a1 q.1 near.1, e_spec a1 q.2 near.2⟩
  have e48 : 12 * 2 ^ 2 = 48 := by norm_num
  rw [e48] at p1 p2 p5
  have a3' : 2 * (P.tt : ℤ) < 2 ^ P.F := by exact_mod_cast a3
  have dA : ∀ i, ((digN P.F A (i % 48) : ℕ) : ℤ) = fc (i % 48) + P.tt := fun i =>
    dig_spec p1 (fun i _ => by have := (abs_le.1 (p3 i).1).1; linarith) (fun i _ => by have := (abs_le.1 (p3 i).1).2; linarith) (Nat.mod_lt _ (by norm_num))
  have dB : ∀ i, ((digN P.F B (i % 48) : ℕ) : ℤ) = fs (i % 48) + P.tt := fun i =>
    dig_spec p2 (fun i _ => by have := (abs_le.1 (p3 i).2).1; linarith) (fun i _ => by have := (abs_le.1 (p3 i).2).2; linarith) (Nat.mod_lt _ (by norm_num))
  have X : ∀ x < 25, XHolds P (xs.getD x ⟨[], []⟩) (fun j => fc (j % 48)) (fun j => fs (j % 48)) x := fun x hx => by
    obtain ⟨u1, u2⟩ := a9 x (mem_iota hx)
    refine ⟨by rw [u1, mapL_eq, List.length_map, len_iota], by rw [u2, mapL_eq, List.length_map, len_iota], fun p hp => ?_⟩
    rw [u1, u2, mapL_eq, mapL_eq, getD_map' _ _ _ 0 _ (by rw [len_iota]; exact hp), getD_map' _ _ _ 0 _ (by rw [len_iota]; exact hp), getD_iota _ _ _ hp, dA, dB]
    constructor <;> ring
  have hd' : (0 : ℝ) < ed := by exact_mod_cast a1
  refine ⟨⟨fun j => fc (j % 48), fun j => fs (j % 48), fun q hq => ?_, fun j => p3 _, fun j => ?_, fun xr hxr => ?_, fun x hx => ⟨_, ?_, X x hx⟩⟩, by positivity, ?_⟩
  · obtain ⟨u1, u2, u3⟩ := a7 q (mem_iota hq)
    have s1 : IsPack P.F 48 (tr.s.getD q 0) (fun y => fs (q * y % 48) + P.tt) := by
      rw [u2]
      exact (catL_iota P.F 48 _).congr fun y _ => dB _
    refine ⟨?_, s1, ?_⟩
    · rw [u1]
      exact (catL_iota P.F 48 _).congr fun y _ => dA _
    · have e : tr.s'.getD q 0 = 2 * P.tt * rep P.F 48 - tr.s.getD q 0 := by omega
      rw [e]
      exact ((const_pack hF 48 (2 * P.tt)).sub_of_le s1 (by omega)).congr fun y _ => by push_cast; ring
  · have e : ∀ f : ℝ → ℝ, (∀ (x : ℝ) (n : ℕ), f (x + n * (2 * π)) = f x) → f (2 * π * j / 48) = f (2 * π * ((j % 48 : ℕ) : ℝ) / ((48 : ℕ) : ℝ)) := fun f hf => by
      refine Eq.trans ?_ (hf _ (j / 48))
      congr 1
      have : (j : ℝ) = 48 * ((j / 48 : ℕ) : ℝ) + ((j % 48 : ℕ) : ℝ) := by exact_mod_cast (Nat.div_add_mod j 48).symm
      rw [this]
      push_cast
      ring
    rw [e Real.cos Real.cos_add_nat_mul_two_pi, e Real.sin Real.sin_add_nat_mul_two_pi]
    exact p5 _ (Nat.mod_lt _ (by norm_num))
  · obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hxr
    refine ⟨x, ?_⟩
    have := X x (by omega)
    rwa [List.getD_eq_getElem _ _ hx] at this
  · rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  · rw [div_le_one hd']
    exact_mod_cast a2

/- ### The errors -/

theorem up_le (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((upS a b : ℕ) : ℝ) / 2 ^ 200 := by
  unfold upS
  have h1 : a * 2 ^ 200 < (a * 2 ^ 200 / b + 1) * b := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hb
  have h2 : (a : ℝ) * 2 ^ 200 ≤ ((a * 2 ^ 200 / b + 1 : ℕ) : ℝ) * b := by exact_mod_cast h1.le
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (by positivity)]
  exact h2

theorem rest_of {P : Par} {C : StepConst} {cn : KConst} (hcn : cn.Is C) {a10 : ℕ} (h10 : C.a10 = (a10 : ℝ) / 1000) {K en ed rest : ℕ} (hd : 0 < ed)
    (h : restOK P cn a10 K en ed rest = true) : (2560 : ℝ) ≤ 2 ^ P.su / 1000 ∧
    5 / 4 * (ErrBound P 2560 ((en : ℝ) / ed) (3 / 10) K + 6 * (3 / 128 * (2 * π / P.nn) ^ 4 * C.d4 (1 / 2)) + 6 * (1.1 * C.a10 + C.c01) * fine P 1) ≤ (rest : ℝ) / 2 ^ 60 := by
  simp only [restOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ht, hs⟩, h⟩ := h
  constructor
  · have : (2560000 : ℝ) ≤ 2 ^ P.su := by exact_mod_cast hs
    linarith
  have t1 := up_le (100 * K) (2 ^ P.sm) (by positivity)
  have t2 := up_le 30 (2 ^ P.sw) (by positivity)
  have t3 := up_le 36 (10 * 2 ^ P.se) (by positivity)
  have t4 := up_le (36 * 2560) (10 * 2 ^ P.su) (by positivity)
  have t5 := up_le (3 * K) (4 * 2 ^ P.sx) (by positivity)
  have t6 := up_le (72 * en) (10 * ed * P.tt) (by positivity)
  have t7 := up_le (18 * (2 * 314159265358979323847) ^ 4 * d4H cn) (128 * (12 * 2 ^ P.L * 10 ^ 20) ^ 4 * 1000) (by positivity)
  have t8 := up_le ((11 * a10 + 10 * cn.k01) * 314159265358979323847) (10000 * 10 ^ 20 * 2 ^ (20 + P.ff)) (by positivity)
  obtain ⟨u1, g1⟩ : ∃ u, u = upS (100 * K) (2 ^ P.sm) := ⟨_, rfl⟩
  rw [← g1] at h t1
  obtain ⟨u2, g2⟩ : ∃ u, u = upS 30 (2 ^ P.sw) := ⟨_, rfl⟩
  rw [← g2] at h t2
  obtain ⟨u3, g3⟩ : ∃ u, u = upS 36 (10 * 2 ^ P.se) := ⟨_, rfl⟩
  rw [← g3] at h t3
  obtain ⟨u4, g4⟩ : ∃ u, u = upS (36 * 2560) (10 * 2 ^ P.su) := ⟨_, rfl⟩
  rw [← g4] at h t4
  obtain ⟨u5, g5⟩ : ∃ u, u = upS (3 * K) (4 * 2 ^ P.sx) := ⟨_, rfl⟩
  rw [← g5] at h t5
  obtain ⟨u6, g6⟩ : ∃ u, u = upS (72 * en) (10 * ed * P.tt) := ⟨_, rfl⟩
  rw [← g6] at h t6
  obtain ⟨u7, g7⟩ : ∃ u, u = upS (18 * (2 * 314159265358979323847) ^ 4 * d4H cn) (128 * (12 * 2 ^ P.L * 10 ^ 20) ^ 4 * 1000) := ⟨_, rfl⟩
  rw [← g7] at h t7
  obtain ⟨u8, g8⟩ : ∃ u, u = upS ((11 * a10 + 10 * cn.k01) * 314159265358979323847) (10000 * 10 ^ 20 * 2 ^ (20 + P.ff)) := ⟨_, rfl⟩
  rw [← g8] at h t8
  have h' : 5 * ((u1 : ℝ) + u2 + u3 + u4 + u5 + u6 + u7 + u8) ≤ 4 * (rest * 2 ^ 140) := by exact_mod_cast h
  have hfin : 5 / 4 * ((u1 : ℝ) / 2 ^ 200 + u2 / 2 ^ 200 + u3 / 2 ^ 200 + u4 / 2 ^ 200 + u5 / 2 ^ 200 + u6 / 2 ^ 200 + u7 / 2 ^ 200 + u8 / 2 ^ 200) ≤ (rest : ℝ) / 2 ^ 60 := by
    rw [le_div_iff₀ (by positivity)]
    have e : (2 : ℝ) ^ 200 = 2 ^ 60 * 2 ^ 140 := by rw [← pow_add]
    rw [e]
    have p1 : (0 : ℝ) < 2 ^ 60 := by positivity
    have p2 : (0 : ℝ) < 2 ^ 140 := by positivity
    generalize (2 : ℝ) ^ 60 = x at p1 ⊢
    generalize (2 : ℝ) ^ 140 = y at p2 h' ⊢
    have e2 : 5 / 4 * ((u1 : ℝ) / (x * y) + u2 / (x * y) + u3 / (x * y) + u4 / (x * y) + u5 / (x * y) + u6 / (x * y) + u7 / (x * y) + u8 / (x * y)) * x =
        5 * ((u1 : ℝ) + u2 + u3 + u4 + u5 + u6 + u7 + u8) / (4 * y) := by field_simp
    rw [e2, div_le_iff₀ (by positivity)]
    linarith
  refine le_trans ?_ hfin
  have hpi : π ≤ 314159265358979323847 / 10 ^ 20 := by have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  have hpi0 := Real.pi_pos
  have hd4 : C.d4 (1 / 2) = (d4H cn : ℝ) / 1000 := by
    unfold StepConst.d4 d4H
    rw [hcn.h40, hcn.h31, hcn.h22, hcn.h21, hcn.h13, hcn.h12, hcn.h11, hcn.h04, hcn.h03, hcn.h02, hcn.h01]
    push_cast
    ring
  have i7 : 6 * (3 / 128 * (2 * π / P.nn) ^ 4 * C.d4 (1 / 2)) ≤ (u7 : ℝ) / 2 ^ 200 := by
    refine le_trans ?_ t7
    rw [hd4]
    have hnn : (P.nn : ℝ) = 12 * 2 ^ P.L := by unfold Par.nn; push_cast; ring
    rw [hnn]
    have : (2 * π / (12 * 2 ^ P.L)) ^ 4 ≤ (2 * (314159265358979323847 / 10 ^ 20) / (12 * 2 ^ P.L)) ^ 4 := by gcongr
    calc _ ≤ 6 * (3 / 128 * (2 * (314159265358979323847 / 10 ^ 20) / (12 * 2 ^ P.L)) ^ 4 * ((d4H cn : ℝ) / 1000)) := by gcongr
      _ = _ := by
        push_cast
        generalize (2 : ℝ) ^ P.L = z
        generalize (d4H cn : ℝ) = w
        ring
  have i8 : 6 * (1.1 * C.a10 + C.c01) * fine P 1 ≤ (u8 : ℝ) / 2 ^ 200 := by
    refine le_trans ?_ t8
    rw [h10, hcn.h01]
    unfold fine
    calc _ ≤ 6 * (1.1 * ((a10 : ℝ) / 1000) + (cn.k01 : ℝ) / 1000) * (314159265358979323847 / 10 ^ 20 / 6 * (((1 : ℕ) : ℝ) / 2 ^ (20 + P.ff))) := by gcongr
      _ = _ := by
        push_cast
        generalize (2 : ℝ) ^ (20 + P.ff) = z
        ring
  have iE : ErrBound P 2560 ((en : ℝ) / ed) (3 / 10) K ≤ (u1 : ℝ) / 2 ^ 200 + u2 / 2 ^ 200 + u3 / 2 ^ 200 + u4 / 2 ^ 200 + u5 / 2 ^ 200 + u6 / 2 ^ 200 := by
    have e : ErrBound P 2560 ((en : ℝ) / ed) (3 / 10) K = ((100 * K : ℕ) : ℝ) / ((2 ^ P.sm : ℕ) : ℝ) + ((30 : ℕ) : ℝ) / ((2 ^ P.sw : ℕ) : ℝ) + ((36 : ℕ) : ℝ) / ((10 * 2 ^ P.se : ℕ) : ℝ) +
        ((36 * 2560 : ℕ) : ℝ) / ((10 * 2 ^ P.su : ℕ) : ℝ) + ((3 * K : ℕ) : ℝ) / ((4 * 2 ^ P.sx : ℕ) : ℝ) + ((72 * en : ℕ) : ℝ) / ((10 * ed * P.tt : ℕ) : ℝ) := by
      unfold ErrBound
      push_cast
      generalize (2 : ℝ) ^ P.sm = z1
      generalize (2 : ℝ) ^ P.sw = z2
      generalize (2 : ℝ) ^ P.se = z3
      generalize (2 : ℝ) ^ P.su = z4
      generalize (2 : ℝ) ^ P.sx = z5
      ring
    rw [e]
    linarith
  linarith

/- ### The combination -/

/-- **All fields of `TabOK`** from the kernel function `smallOK`, the groups, and the two fields about the circle table (task H). -/
theorem tabOK_of {T : List IntWave} {C : StepConst} {cn : KConst} {a10 : ℕ} {P : Par} {G : Glob} {circ : Circ} {xs : List XRow} {eT : ℝ} {M J b m en ed rest : ℕ}
    (hcn : cn.Is C) (h10 : C.a10 = (a10 : ℝ) / 1000) (heT : eT = (en : ℝ) / ed) (groups : G.groups = wavesOf (groupsW T))
    (h : smallOK P cn a10 G xs M J b m en ed rest = true)
    (tab : ∃ td : Dig, CircHolds P G.groups circ td ∧ CircBd P G.groups td ∧ CircOK P (groupsW T) td)
    (gsum : ∀ i : ℕ, ((groupsW T).flatten.map fun w : WaveCoef => ‖gw w (2 * π * i / P.nn)‖).sum ≤ 3 / 10) : TabOK T C P G circ xs eT (3 / 10) rest := by
  subst heT
  simp only [smallOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hP := good_of h1
  obtain ⟨p1, p2⟩ := pos_of hP h3
  have hd : 0 < ed := by
    simp only [posOK, Bool.and_eq_true, decide_eq_true_eq] at h3
    exact h3.1.1.1.1.1.1.1.1
  have hK : (G.groups.map List.length).sum = (groupsW T).flatten.length := by
    rw [groups, List.length_flatten]
    unfold wavesOf
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun g _ => by simp
  rw [hK] at h4
  obtain ⟨r1, r2⟩ := rest_of hcn h10 hd h4
  exact ⟨hP, groups, ⟨M, pow_of hP h2⟩, tab, gsum, p1, p2, by norm_num, r1, r2⟩

theorem tabOK_R {P : Par} {G : Glob} {circ : Circ} {xs : List XRow} {eT : ℝ} {M J b m en ed rest : ℕ} (heT : eT = (en : ℝ) / ed)
    (groups : G.groups = wavesOf (groupsW tableR)) (h : smallOK P kR 859 G xs M J b m en ed rest = true)
    (tab : ∃ td : Dig, CircHolds P G.groups circ td ∧ CircBd P G.groups td ∧ CircOK P (groupsW tableR) td)
    (gsum : ∀ i : ℕ, ((groupsW tableR).flatten.map fun w : WaveCoef => ‖gw w (2 * π * i / P.nn)‖).sum ≤ 3 / 10) : TabOK tableR constR P G circ xs eT (3 / 10) rest :=
  tabOK_of kR_is (by norm_num [constR]) heT groups h tab gsum

theorem tabOK_A {P : Par} {G : Glob} {circ : Circ} {xs : List XRow} {eT : ℝ} {M J b m en ed rest : ℕ} (heT : eT = (en : ℝ) / ed)
    (groups : G.groups = wavesOf (groupsW tableA)) (h : smallOK P kA 772 G xs M J b m en ed rest = true)
    (tab : ∃ td : Dig, CircHolds P G.groups circ td ∧ CircBd P G.groups td ∧ CircOK P (groupsW tableA) td)
    (gsum : ∀ i : ℕ, ((groupsW tableA).flatten.map fun w : WaveCoef => ‖gw w (2 * π * i / P.nn)‖).sum ≤ 3 / 10) : TabOK tableA constA P G circ xs eT (3 / 10) rest :=
  tabOK_of kA_is (by norm_num [constA]) heT groups h tab gsum

end

end E99Hoop.PairCert
