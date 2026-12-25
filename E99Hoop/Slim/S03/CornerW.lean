module

public import E99Hoop.Slim.S03.SpecW
public import E99Hoop.Cert.XBound

@[expose] public section

/-!
# `G` of a corner in the wide kernel function

`cornerWStmt`: the number `cornerW` holds, in the slot of every wave, the digits `Gint` of the corner in the frame of its table of `E`, bias `3·2^sm`.

The digit `D` of a double pack belongs to one part of one wave; `hh … D r j` is that part of the circle table's digit of the class `r` at the turn `j`. A row of a class turned
by `δ` holds `hh D r ((D mod n + δ) mod n) + 2^sm` (`node_packs`), the sum of a direction `sdig`, turned once more the node sums of `Gint` (`sdig_rot`, `dir_holds`); the cut is
`corner_core`.
-/

set_option autoImplicit false

namespace E99Hoop.Slim.S03

open E99Hoop.PairCert

noncomputable section

/- ### Indices -/

theorem divmod_aux (a r n : ℕ) (hr : r < n) : (a * n + r) / n = a ∧ (a * n + r) % n = r := by
  have hn : 0 < n := by omega
  constructor
  · rw [Nat.mul_comm a n, Nat.mul_add_div hn, Nat.div_eq_of_lt hr, Nat.add_zero]
  · rw [Nat.mul_comm a n, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- Two turns one after the other: by `t0 - rot` and by `s - t0`. -/
theorem rot_idx (n j t0 rot s : ℕ) (ht : t0 < n) (hr : rot < n) :
    ((j + (t0 + n - rot) % n) % n + (s + n - t0) % n) % n = ((j + n - rot) % n + s) % n := by
  have a1 : (j + (t0 + n - rot) % n) % n ≡ j + (t0 + n - rot) [MOD n] := (Nat.mod_modEq _ _).trans ((Nat.ModEq.refl j).add (Nat.mod_modEq _ _))
  have a2 : (j + (t0 + n - rot) % n) % n + (s + n - t0) % n ≡ j + (t0 + n - rot) + (s + n - t0) [MOD n] := a1.add (Nat.mod_modEq _ _)
  have b1 : (j + n - rot) % n + s ≡ j + n - rot + s [MOD n] := (Nat.mod_modEq _ _).add (Nat.ModEq.refl s)
  have e : j + (t0 + n - rot) + (s + n - t0) = (j + n - rot + s) + n := by omega
  have c : (j + n - rot + s) + n ≡ j + n - rot + s [MOD n] := by
    unfold Nat.ModEq
    exact Nat.add_mod_right _ _
  rw [e] at a2
  have d := (a2.trans c).trans b1.symm
  unfold Nat.ModEq at d
  exact d

/- ### The parts -/

theorem part_abs (im : Bool) (z : ℤ × ℤ) : |part im z| ≤ |z.1| + |z.2| := by
  cases im
  · have e : part false z = z.1 := by simp [part]
    rw [e]
    linarith [abs_nonneg z.2]
  · have e : part true z = z.2 := by simp [part]
    rw [e]
    linarith [abs_nonneg z.1]

theorem part_gint (P : Par) (td : Dig) (C : Corner) (im : Bool) (p i j : ℕ) :
    part im (Gint P td C p i j) = (ndSum P (fun r j => part im (td r p i j)) C.pos j - ndSum P (fun r j => part im (td r p i j)) C.neg j + 2 ^ (P.sw - 1)) / 2 ^ P.sw := by
  cases im
  · rfl
  · rfl

/-- The digits of the circle table that the digit `D` of a double pack reads: the part and the wave of the slot of `D`. -/
def hh (P : Par) (groups : List (List PairCert.Wave)) (td : Dig) (D r j : ℕ) : ℤ :=
  part (decide (kwOf groups ≤ D / P.n)) (td r (waveAt2 groups (D / P.n % kwOf groups)).1 (waveAt2 groups (D / P.n % kwOf groups)).2 j)

theorem hh_div (P : Par) (groups : List (List PairCert.Wave)) (td : Dig) {E D : ℕ} (h : E / P.n = D / P.n) : hh P groups td E = hh P groups td D := by
  funext r j
  unfold hh
  rw [h]

theorem hh_bd (h0 : SlotStmt) {P : Par} {groups : List (List PairCert.Wave)} {td : Dig} (hg : groups.length = 5) (hB : CircBd P groups td) {D : ℕ}
    (hD : D < 2 * kwOf groups * P.n) : ∀ r < P.mm, ∀ j < P.n, 2 * |hh P groups td D r j| ≤ 2 ^ P.sm := by
  intro r hr j hj
  have hk : 0 < kwOf groups := by
    rcases Nat.eq_zero_or_pos (kwOf groups) with h | h
    · rw [h] at hD
      simp at hD
    · exact h
  obtain ⟨-, hs, -⟩ := h0 groups
  obtain ⟨s1, s2, -⟩ := hs (D / P.n % kwOf groups) (Nat.mod_lt _ hk)
  rw [hg] at s1
  have b := td_bd hB s1 s2 r hr j hj
  have a := part_abs (decide (kwOf groups ≤ D / P.n)) (td r (waveAt2 groups (D / P.n % kwOf groups)).1 (waveAt2 groups (D / P.n % kwOf groups)).2 j)
  unfold hh
  linarith

theorem tab_bd (h0 : SlotStmt) {P : Par} (hG : P.Good) {groups : List (List PairCert.Wave)} {td : Dig} (hg : groups.length = 5) (hB : CircBd P groups td) {D : ℕ}
    (hD : D < 2 * kwOf groups * P.n) {r j : ℕ} (hr : r < P.mm) (hj : j < P.n) :
    0 ≤ hh P groups td D r j + 2 ^ P.sm ∧ 2 * (hh P groups td D r j + 2 ^ P.sm) ≤ 3 * 2 ^ P.sm ∧ hh P groups td D r j + 2 ^ P.sm < 2 ^ P.F := by
  have b := hh_bd h0 hg hB hD r hr j hj
  have u1 := le_abs_self (hh P groups td D r j)
  have u2 := neg_abs_le (hh P groups td D r j)
  have hp : (0 : ℤ) < 2 ^ P.sm := by positivity
  have hF2 : (2 : ℤ) ^ P.sm * 2 ≤ 2 ^ P.F := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by have := hG.smsw; omega)
  refine ⟨by linarith, by linarith, by linarith⟩

/- ### The numbers of `conW` -/

theorem d2_eq (P : Par) (kw : ℕ) : (conW P kw).d2 = rep P.F (2 * kw * P.n) := repS_eq P.F (2 * kw * P.n)
theorem cc_eq (P : Par) (kw : ℕ) : (conW P kw).cc = 2 ^ (P.sm + 1) * rep P.F (2 * kw * P.n) :=
  congrArg (fun z : ℕ => 2 ^ (P.sm + 1) * z) (repS_eq P.F (2 * kw * P.n))
theorem mG_eq (P : Par) (kw : ℕ) : (conW P kw).mG = (2 ^ (P.sm + 3) - 1) * rep P.F (2 * kw * P.n) :=
  congrArg (fun z : ℕ => (2 ^ (P.sm + 3) - 1) * z) (repS_eq P.F (2 * kw * P.n))

/- ### The table of a class, turned, and its complement -/

theorem rowOf_zero (W : ConW) (x : ℕ) : rowOf W (varOf W x) 0 = x := rfl

theorem rowOf_pos (W : ConW) (x : ℕ) : ∀ δ : ℕ, δ ≠ 0 → rowOf W (varOf W x) δ = rotW W x δ
  | 0, h => absurd rfl h
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | _ + 4, _ => rfl

theorem cmpOf_var (W : ConW) (x : ℕ) : ∀ δ : ℕ, cmpOf W (varOf W x) δ = W.cc - rowOf W (varOf W x) δ
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => rfl

theorem tv_nth {P : Par} {groups : List (List PairCert.Wave)} {T : Circ} {td : Dig} (hT : CircHolds P groups T td) {r : ℕ} (hr : r < P.mm) :
    nthL (Var.mk 0 List.nil List.nil) (tvOf P groups T) r = varOf (conW P (kwOf groups)) (wideT (conW P (kwOf groups)) (T.getD r [])) := by
  unfold tvOf
  rw [nthL_eq, mapL_eq, getD_mapX _ T r [] _ (by rw [hT.1]; exact hr)]

/-- The table turned by `δ ≤ n` digits, whatever `δ` is. -/
theorem row_pack (h2 : RotWStmt) {P : Par} (hG : P.Good) {kw x : ℕ} {f : ℕ → ℤ} (hx : IsPack P.F (2 * kw * P.n) x f)
    (hb : ∀ D < 2 * kw * P.n, 0 ≤ f D ∧ f D < 2 ^ P.F) {δ : ℕ} (hδ : δ ≤ P.n) :
    IsPack P.F (2 * kw * P.n) (rowOf (conW P kw) (varOf (conW P kw) x) δ) (fun D => f (D / P.n * P.n + (D % P.n + δ) % P.n)) := by
  rcases Nat.eq_zero_or_pos δ with h | h
  · subst h
    rw [rowOf_zero]
    refine hx.congr fun D _ => ?_
    rw [Nat.add_zero, Nat.mod_mod, Nat.div_add_mod']
  · rw [rowOf_pos _ _ _ (by omega)]
    exact h2 P kw x δ f hG hx hb hδ

theorem tab_pack (h1 : WideTStmt) {P : Par} (hG : P.Good) {groups : List (List PairCert.Wave)} (hg : groups.length = 5) {T : Circ} {td : Dig}
    (hT : CircHolds P groups T td) {r : ℕ} (hr : r < P.mm) :
    IsPack P.F (2 * kwOf groups * P.n) (wideT (conW P (kwOf groups)) (T.getD r [])) (fun D => hh P groups td D r (D % P.n) + 2 ^ P.sm) :=
  (h1 P groups T td hG hg hT r hr).congr fun _ _ => rfl

/-- The row of a class of nodes turned by `δ`, and its complement. -/
theorem node_packs (h0 : SlotStmt) (h1 : WideTStmt) (h2 : RotWStmt) {P : Par} (hG : P.Good) {groups : List (List PairCert.Wave)} (hg : groups.length = 5) {T : Circ}
    {td : Dig} (hT : CircHolds P groups T td) (hB : CircBd P groups td) {r : ℕ} (hr : r < P.mm) {δ : ℕ} (hδ : δ ≤ P.n) :
    IsPack P.F (2 * kwOf groups * P.n) (rowOf (conW P (kwOf groups)) (nthL (Var.mk 0 List.nil List.nil) (tvOf P groups T) r) δ)
        (fun D => hh P groups td D r ((D % P.n + δ) % P.n) + 2 ^ P.sm) ∧
      IsPack P.F (2 * kwOf groups * P.n) (cmpOf (conW P (kwOf groups)) (nthL (Var.mk 0 List.nil List.nil) (tvOf P groups T) r) δ)
        (fun D => 2 ^ P.sm - hh P groups td D r ((D % P.n + δ) % P.n)) := by
  have hn := hG.n_pos
  have hF := hG.F_pos
  have hx := tab_pack h1 hG hg hT hr
  have hb : ∀ D < 2 * kwOf groups * P.n, 0 ≤ hh P groups td D r (D % P.n) + 2 ^ P.sm ∧ hh P groups td D r (D % P.n) + 2 ^ P.sm < 2 ^ P.F :=
    fun D hD => ⟨(tab_bd h0 hG hg hB hD hr (Nat.mod_lt _ hn)).1, (tab_bd h0 hG hg hB hD hr (Nat.mod_lt _ hn)).2.2⟩
  have hrow := (row_pack h2 hG hx hb hδ).congr (g := fun D => hh P groups td D r ((D % P.n + δ) % P.n) + 2 ^ P.sm) fun D _ => by
    have e := divmod_aux (D / P.n) ((D % P.n + δ) % P.n) P.n (Nat.mod_lt _ hn)
    show hh P groups td (D / P.n * P.n + (D % P.n + δ) % P.n) r ((D / P.n * P.n + (D % P.n + δ) % P.n) % P.n) + 2 ^ P.sm =
      hh P groups td D r ((D % P.n + δ) % P.n) + 2 ^ P.sm
    rw [e.2, hh_div P groups td e.1]
  rw [tv_nth hT hr]
  refine ⟨hrow, ?_⟩
  rw [cmpOf_var, cc_eq]
  have hc := const_pack hF (2 * kwOf groups * P.n) (2 ^ (P.sm + 1))
  have hs := hc.sub hrow fun D hD => by
    have b := (tab_bd h0 hG hg hB hD (j := (D % P.n + δ) % P.n) hr (Nat.mod_lt _ hn)).2.1
    have hp : (0 : ℤ) < 2 ^ P.sm := by positivity
    show hh P groups td D r ((D % P.n + δ) % P.n) + 2 ^ P.sm ≤ ((2 ^ (P.sm + 1) : ℕ) : ℤ)
    push_cast
    rw [pow_succ]
    linarith
  refine hs.congr fun D _ => ?_
  show ((2 ^ (P.sm + 1) : ℕ) : ℤ) - (hh P groups td D r ((D % P.n + δ) % P.n) + 2 ^ P.sm) = 2 ^ P.sm - hh P groups td D r ((D % P.n + δ) % P.n)
  push_cast
  ring

/- ### The sum of a direction -/

theorem ndSum_append (P : Par) (f : ℕ → ℕ → ℤ) (l m : List Node) (j : ℕ) : ndSum P f (l ++ m) j = ndSum P f l j + ndSum P f m j := by
  unfold ndSum
  rw [List.map_append, List.sum_append]

theorem ndSum_bd {P : Par} (hn : 0 < P.n) {f : ℕ → ℕ → ℤ} {M : ℤ} (hf : ∀ r < P.mm, ∀ j < P.n, 2 * |f r j| ≤ M) (j : ℕ) (l : List Node)
    (hl : ∀ nd ∈ l, NodeOK P nd) : 2 * |ndSum P f l j| ≤ M * ((l.map Node.w).sum : ℕ) := by
  induction l with
  | nil => simp [ndSum]
  | cons nd l ih =>
    have i1 := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have e : ndSum P f (nd :: l) j = nd.w * f nd.r ((j + nd.s / P.F) % P.n) + ndSum P f l j := by simp [ndSum]
    have b := hf nd.r (hl nd List.mem_cons_self).1 ((j + nd.s / P.F) % P.n) (Nat.mod_lt _ hn)
    have hw : (0 : ℤ) ≤ nd.w := by positivity
    have a := abs_add_le ((nd.w : ℤ) * f nd.r ((j + nd.s / P.F) % P.n)) (ndSum P f l j)
    rw [abs_mul, abs_of_nonneg hw] at a
    have b' := mul_le_mul_of_nonneg_left b hw
    rw [e, List.map_cons, List.sum_cons]
    push_cast at i1 ⊢
    linarith

theorem term_bd {w h M : ℤ} (hw : 0 ≤ w) (hb : 2 * |h| ≤ M) :
    0 ≤ w * (h + M) ∧ 2 * (w * (h + M)) ≤ 3 * (w * M) ∧ 0 ≤ w * (M - h) ∧ 2 * (w * (M - h)) ≤ 3 * (w * M) := by
  have u1 := le_abs_self h
  have u2 := neg_abs_le h
  have u3 := abs_nonneg h
  have a1 : 0 ≤ w * (h + M) := mul_nonneg hw (by linarith)
  have a2 : 0 ≤ w * (3 * M - 2 * (h + M)) := mul_nonneg hw (by linarith)
  have a3 : 0 ≤ w * (M - h) := mul_nonneg hw (by linarith)
  have a4 : 0 ≤ w * (3 * M - 2 * (M - h)) := mul_nonneg hw (by linarith)
  refine ⟨a1, by linarith, a3, by linarith⟩

/-- The digit of the sum over the four nodes of a direction: the inner ones with the table, the outer ones with its complement. -/
def sdig (P : Par) (groups : List (List PairCert.Wave)) (td : Dig) (a0 a1 b0 b1 : Node) (D j0 j1 j2 j3 : ℕ) : ℤ :=
  (a0.w : ℤ) * (hh P groups td D a0.r j0 + 2 ^ P.sm) + (a1.w : ℤ) * (hh P groups td D a1.r j1 + 2 ^ P.sm) +
    ((b0.w : ℤ) * (2 ^ P.sm - hh P groups td D b0.r j2) + (b1.w : ℤ) * (2 ^ P.sm - hh P groups td D b1.r j3))

theorem sdig_div (P : Par) (groups : List (List PairCert.Wave)) (td : Dig) (a0 a1 b0 b1 : Node) {E D : ℕ} (h : E / P.n = D / P.n) :
    sdig P groups td a0 a1 b0 b1 E = sdig P groups td a0 a1 b0 b1 D := by
  funext j0 j1 j2 j3
  unfold sdig
  rw [hh_div P groups td h]

theorem sdig_bd {P : Par} {groups : List (List PairCert.Wave)} {td : Dig} {D : ℕ} (hb : ∀ r < P.mm, ∀ j < P.n, 2 * |hh P groups td D r j| ≤ 2 ^ P.sm)
    {a0 a1 b0 b1 : Node} (r0 : a0.r < P.mm) (r1 : a1.r < P.mm) (r2 : b0.r < P.mm) (r3 : b1.r < P.mm) {j0 j1 j2 j3 : ℕ} (hj0 : j0 < P.n) (hj1 : j1 < P.n)
    (hj2 : j2 < P.n) (hj3 : j3 < P.n) :
    0 ≤ sdig P groups td a0 a1 b0 b1 D j0 j1 j2 j3 ∧
      2 * sdig P groups td a0 a1 b0 b1 D j0 j1 j2 j3 ≤ 3 * 2 ^ P.sm * ((a0.w : ℤ) + a1.w + (b0.w + b1.w)) := by
  obtain ⟨p1, p2, -, -⟩ := term_bd (w := (a0.w : ℤ)) (by positivity) (hb a0.r r0 j0 hj0)
  obtain ⟨q1, q2, -, -⟩ := term_bd (w := (a1.w : ℤ)) (by positivity) (hb a1.r r1 j1 hj1)
  obtain ⟨-, -, s1, s2⟩ := term_bd (w := (b0.w : ℤ)) (by positivity) (hb b0.r r2 j2 hj2)
  obtain ⟨-, -, t1, t2⟩ := term_bd (w := (b1.w : ℤ)) (by positivity) (hb b1.r r3 j3 hj3)
  unfold sdig
  constructor <;> linarith

/-- The sum of a direction, turned into the frame of the corner's table of `E`: the node sums of `Gint`. -/
theorem sdig_rot {P : Par} (hn : 0 < P.n) (groups : List (List PairCert.Wave)) (td : Dig) (a0 a1 b0 b1 : Node) (rot D : ℕ) (ht0 : b0.s / P.F < P.n)
    (hrot : rot < P.n) :
    sdig P groups td a0 a1 b0 b1 (D / P.n * P.n + (D % P.n + (b0.s / P.F + P.n - rot) % P.n) % P.n)
        (((D / P.n * P.n + (D % P.n + (b0.s / P.F + P.n - rot) % P.n) % P.n) % P.n + (a0.s / P.F + P.n - b0.s / P.F) % P.n) % P.n)
        (((D / P.n * P.n + (D % P.n + (b0.s / P.F + P.n - rot) % P.n) % P.n) % P.n + (a1.s / P.F + P.n - b0.s / P.F) % P.n) % P.n)
        (((D / P.n * P.n + (D % P.n + (b0.s / P.F + P.n - rot) % P.n) % P.n) % P.n + (b0.s / P.F + P.n - b0.s / P.F) % P.n) % P.n)
        (((D / P.n * P.n + (D % P.n + (b0.s / P.F + P.n - rot) % P.n) % P.n) % P.n + (b1.s / P.F + P.n - b0.s / P.F) % P.n) % P.n) =
      ndSum P (hh P groups td D) [a0, a1] ((D % P.n + P.n - rot) % P.n) - ndSum P (hh P groups td D) [b0, b1] ((D % P.n + P.n - rot) % P.n) +
        2 ^ P.sm * ((a0.w + a1.w + (b0.w + b1.w) : ℕ) : ℤ) := by
  have e := divmod_aux (D / P.n) ((D % P.n + (b0.s / P.F + P.n - rot) % P.n) % P.n) P.n (Nat.mod_lt _ hn)
  rw [e.2, sdig_div P groups td a0 a1 b0 b1 e.1, rot_idx P.n (D % P.n) (b0.s / P.F) rot (a0.s / P.F) ht0 hrot,
    rot_idx P.n (D % P.n) (b0.s / P.F) rot (a1.s / P.F) ht0 hrot, rot_idx P.n (D % P.n) (b0.s / P.F) rot (b0.s / P.F) ht0 hrot,
    rot_idx P.n (D % P.n) (b0.s / P.F) rot (b1.s / P.F) ht0 hrot]
  unfold sdig
  simp only [ndSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem dirOf_eq (W : ConW) (K : Con) (TV : List Var) (rot β : ℕ) (a0 a1 b0 b1 : Node) (hk : interp K β = ([a0, a1], [b0, b1])) :
    dirOf W K TV rot β = Dir.mk (rotW W (a0.w * rowOf W (nthL (Var.mk 0 List.nil List.nil) TV a0.r) ((a0.s / W.F + W.n - b0.s / W.F) % W.n) +
          a1.w * rowOf W (nthL (Var.mk 0 List.nil List.nil) TV a1.r) ((a1.s / W.F + W.n - b0.s / W.F) % W.n) +
          (b0.w * cmpOf W (nthL (Var.mk 0 List.nil List.nil) TV b0.r) ((b0.s / W.F + W.n - b0.s / W.F) % W.n) +
            b1.w * cmpOf W (nthL (Var.mk 0 List.nil List.nil) TV b1.r) ((b1.s / W.F + W.n - b0.s / W.F) % W.n)))
        ((b0.s / W.F + W.n - rot) % W.n)) (a0.w + a1.w + (b0.w + b1.w)) := by
  unfold dirOf
  rw [hk]
  rfl

/-- What a direction gives to `cornerW`: its number holds `A - B + 2^sm·w`, where `A`, `B` are the node sums of the inner and of the outer nodes. -/
def DirHolds (P : Par) (N x w : ℕ) (A B : ℕ → ℤ) : Prop :=
  ∃ p q : ℕ, p = 2 ^ P.sw + q ∧ 8 * q ≤ 2 ^ P.sw + 16 ∧ IsPack P.F N x (fun D => A D - B D + 2 ^ P.sm * (w : ℤ)) ∧
    ∀ D < N, 2 * |A D| ≤ 2 ^ P.sm * (p : ℤ) ∧ 2 * |B D| ≤ 2 ^ P.sm * (q : ℤ)

theorem dir_holds (h0 : SlotStmt) (h1 : WideTStmt) (h2 : RotWStmt) {P : Par} (hG : P.Good) {groups : List (List PairCert.Wave)} (hg : groups.length = 5) {T : Circ}
    {td : Dig} (hT : CircHolds P groups T td) (hB : CircBd P groups td) (β : ℕ) {rot : ℕ} (hrot : rot < P.n) :
    DirHolds P (2 * kwOf groups * P.n) (dirOf (conW P (kwOf groups)) P.con (tvOf P groups T) rot β).d (dirOf (conW P (kwOf groups)) P.con (tvOf P groups T) rot β).w
      (fun D => ndSum P (hh P groups td D) (interp P.con β).1 ((D % P.n + P.n - rot) % P.n))
      (fun D => ndSum P (hh P groups td D) (interp P.con β).2 ((D % P.n + P.n - rot) % P.n)) := by
  have hn := hG.n_pos
  have hF := hG.F_pos
  obtain ⟨ok1, ok2, ws, w8⟩ := interp_ok hG β
  obtain ⟨a0, a1, b0, b1, hk⟩ : ∃ a0 a1 b0 b1 : Node, interp P.con β = ([a0, a1], [b0, b1]) := ⟨_, _, _, _, rfl⟩
  have e1 : (interp P.con β).1 = [a0, a1] := congrArg Prod.fst hk
  have e2 : (interp P.con β).2 = [b0, b1] := congrArg Prod.snd hk
  rw [e1] at ok1
  rw [e2] at ok2 w8
  rw [e1, e2] at ws
  rw [e1, e2, dirOf_eq _ _ _ _ _ a0 a1 b0 b1 hk]
  have ha0 : NodeOK P a0 := ok1 a0 (by simp)
  have ha1 : NodeOK P a1 := ok1 a1 (by simp)
  have hb0 : NodeOK P b0 := ok2 b0 (by simp)
  have hb1 : NodeOK P b1 := ok2 b1 (by simp)
  have ht0 : b0.s / P.F < P.n := by
    obtain ⟨-, s, hs, e⟩ := hb0
    rw [e, Nat.mul_div_cancel_left _ hF]
    exact hs
  have ws' := ws
  have w8' := w8
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ws' w8'
  have h16 : 16 ≤ 2 ^ P.sw := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ P.sw := Nat.pow_le_pow_right (by norm_num) (by have := hG.sw_lo; omega)
  have hw4n : 4 * (a0.w + a1.w + (b0.w + b1.w)) ≤ 6 * 2 ^ P.sw := by omega
  have hw4 : 4 * ((a0.w : ℤ) + a1.w + (b0.w + b1.w)) ≤ 6 * 2 ^ P.sw := by exact_mod_cast hw4n
  have hM : (0 : ℤ) < 2 ^ P.sm := by positivity
  have hS : (0 : ℤ) < 2 ^ P.sw := by positivity
  have hMw := mul_le_mul_of_nonneg_left hw4 hM.le
  have hMS := mul_pos hM hS
  have hFF : (2 : ℤ) ^ P.sm * 2 ^ P.sw * 4 ≤ 2 ^ P.F := by
    calc (2 : ℤ) ^ P.sm * 2 ^ P.sw * 4 = 2 ^ (P.sm + P.sw + 2) := by rw [pow_add, pow_add]; norm_num
      _ ≤ 2 ^ P.F := pow_le_pow_right₀ (by norm_num) (by have := hG.smsw; omega)
  -- the four rows
  have R0 := (node_packs h0 h1 h2 hG hg hT hB ha0.1 (δ := (a0.s / P.F + P.n - b0.s / P.F) % P.n) (Nat.mod_lt _ hn).le).1
  have R1 := (node_packs h0 h1 h2 hG hg hT hB ha1.1 (δ := (a1.s / P.F + P.n - b0.s / P.F) % P.n) (Nat.mod_lt _ hn).le).1
  have C0 := (node_packs h0 h1 h2 hG hg hT hB hb0.1 (δ := (b0.s / P.F + P.n - b0.s / P.F) % P.n) (Nat.mod_lt _ hn).le).2
  have C1 := (node_packs h0 h1 h2 hG hg hT hB hb1.1 (δ := (b1.s / P.F + P.n - b0.s / P.F) % P.n) (Nat.mod_lt _ hn).le).2
  have hS4 := (((R0.smul a0.w).add (R1.smul a1.w)).add ((C0.smul b0.w).add (C1.smul b1.w))).congr
    (g := fun D => sdig P groups td a0 a1 b0 b1 D ((D % P.n + (a0.s / P.F + P.n - b0.s / P.F) % P.n) % P.n)
      ((D % P.n + (a1.s / P.F + P.n - b0.s / P.F) % P.n) % P.n) ((D % P.n + (b0.s / P.F + P.n - b0.s / P.F) % P.n) % P.n)
      ((D % P.n + (b1.s / P.F + P.n - b0.s / P.F) % P.n) % P.n)) (fun _ _ => rfl)
  have hSb : ∀ D < 2 * kwOf groups * P.n, 0 ≤ sdig P groups td a0 a1 b0 b1 D ((D % P.n + (a0.s / P.F + P.n - b0.s / P.F) % P.n) % P.n)
        ((D % P.n + (a1.s / P.F + P.n - b0.s / P.F) % P.n) % P.n) ((D % P.n + (b0.s / P.F + P.n - b0.s / P.F) % P.n) % P.n)
        ((D % P.n + (b1.s / P.F + P.n - b0.s / P.F) % P.n) % P.n) ∧
      sdig P groups td a0 a1 b0 b1 D ((D % P.n + (a0.s / P.F + P.n - b0.s / P.F) % P.n) % P.n)
        ((D % P.n + (a1.s / P.F + P.n - b0.s / P.F) % P.n) % P.n) ((D % P.n + (b0.s / P.F + P.n - b0.s / P.F) % P.n) % P.n)
        ((D % P.n + (b1.s / P.F + P.n - b0.s / P.F) % P.n) % P.n) < 2 ^ P.F := by
    intro D hD
    obtain ⟨z1, z2⟩ := sdig_bd (hh_bd h0 hg hB hD) (a0 := a0) (a1 := a1) (b0 := b0) (b1 := b1) ha0.1 ha1.1 hb0.1 hb1.1
      (Nat.mod_lt (D % P.n + (a0.s / P.F + P.n - b0.s / P.F) % P.n) hn) (Nat.mod_lt (D % P.n + (a1.s / P.F + P.n - b0.s / P.F) % P.n) hn)
      (Nat.mod_lt (D % P.n + (b0.s / P.F + P.n - b0.s / P.F) % P.n) hn) (Nat.mod_lt (D % P.n + (b1.s / P.F + P.n - b0.s / P.F) % P.n) hn)
    refine ⟨z1, ?_⟩
    linarith
  have hR := h2 P (kwOf groups) _ ((b0.s / P.F + P.n - rot) % P.n) _ hG hS4 hSb (Nat.mod_lt _ hn).le
  unfold DirHolds
  refine ⟨([a0, a1].map Node.w).sum, ([b0, b1].map Node.w).sum, ws, w8, ?_, ?_⟩
  · refine hR.congr fun D _ => ?_
    exact sdig_rot hn groups td a0 a1 b0 b1 rot D ht0 hrot
  · intro D hD
    exact ⟨ndSum_bd hn (hh_bd h0 hg hB hD) _ _ ok1, ndSum_bd hn (hh_bd h0 hg hB hD) _ _ ok2⟩

/- ### The cut -/

/-- Two directions added, two taken off, the shift and the mask: no carry and no borrow. -/
theorem corner_core {P : Par} (hG : P.Good) {N xa xb xc xd va vb vc vd : ℕ} {Ai Ao Bi Bo Ci Co Di Do : ℕ → ℤ}
    (ha : DirHolds P N xa va Ai Ao) (hb : DirHolds P N xb vb Bi Bo) (hc : DirHolds P N xc vc Ci Co) (hd : DirHolds P N xd vd Di Do) :
    IsPack P.F N (((xa + xb + (3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1) + 2 ^ P.sm * (vc + vd)) * rep P.F N -
        (xc + xd + 2 ^ P.sm * (va + vb) * rep P.F N)) >>> P.sw) &&& ((2 ^ (P.sm + 3) - 1) * rep P.F N))
      (fun D => (Ai D + (Bi D + (Co D + Do D)) - (Ao D + (Bo D + (Ci D + Di D))) + 2 ^ (P.sw - 1)) / 2 ^ P.sw + 3 * 2 ^ P.sm) := by
  have hF := hG.F_pos
  unfold DirHolds at ha hb hc hd
  obtain ⟨pa, qa, fa, ga, ka, ba⟩ := ha
  obtain ⟨pb, qb, fb, gb, kb, bb⟩ := hb
  obtain ⟨pc, qc, fc, gc, kc, bc⟩ := hc
  obtain ⟨pd, qd, fd, gd, kd, bd⟩ := hd
  have hM : (0 : ℤ) < 2 ^ P.sm := by positivity
  have hM1 : (1 : ℤ) ≤ 2 ^ P.sm := hM
  have hS' : (0 : ℤ) < 2 ^ (P.sw - 1) := by positivity
  have eS : (2 : ℤ) ^ P.sw = 2 * 2 ^ (P.sw - 1) := pow_pred (by have := hG.sw_lo; omega)
  have hS16 : (16 : ℤ) ≤ 2 ^ (P.sw - 1) := by
    calc (16 : ℤ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (P.sw - 1) := pow_le_pow_right₀ (by norm_num) (by have := hG.sw_lo; omega)
  have hFF : (2 : ℤ) ^ (P.sw + (P.sm + 3)) ≤ 2 ^ P.F := pow_le_pow_right₀ (by norm_num) (by have := hG.smsw; omega)
  have hbig : (2 : ℤ) ^ (P.sw + (P.sm + 3)) = 2 ^ P.sm * 2 ^ (P.sw - 1) * 16 := by
    rw [pow_add, pow_add, eS]
    ring
  have eMS : (2 : ℤ) ^ P.sm * 2 ^ P.sw = 2 * (2 ^ P.sm * 2 ^ (P.sw - 1)) := by
    rw [eS]
    ring
  have hMS0 : (0 : ℤ) < 2 ^ P.sm * 2 ^ (P.sw - 1) := mul_pos hM hS'
  have hMS1 : (2 : ℤ) ^ (P.sw - 1) ≤ 2 ^ P.sm * 2 ^ (P.sw - 1) := le_mul_of_one_le_left hS'.le hM1
  have fa' : (pa : ℤ) = 2 * 2 ^ (P.sw - 1) + qa := by rw [← eS]; exact_mod_cast fa
  have fb' : (pb : ℤ) = 2 * 2 ^ (P.sw - 1) + qb := by rw [← eS]; exact_mod_cast fb
  have fc' : (pc : ℤ) = 2 * 2 ^ (P.sw - 1) + qc := by rw [← eS]; exact_mod_cast fc
  have fd' : (pd : ℤ) = 2 * 2 ^ (P.sw - 1) + qd := by rw [← eS]; exact_mod_cast fd
  have ga' : 8 * (qa : ℤ) ≤ 2 * 2 ^ (P.sw - 1) + 16 := by rw [← eS]; exact_mod_cast ga
  have gb' : 8 * (qb : ℤ) ≤ 2 * 2 ^ (P.sw - 1) + 16 := by rw [← eS]; exact_mod_cast gb
  have gc' : 8 * (qc : ℤ) ≤ 2 * 2 ^ (P.sw - 1) + 16 := by rw [← eS]; exact_mod_cast gc
  have gd' : 8 * (qd : ℤ) ≤ 2 * 2 ^ (P.sw - 1) + 16 := by rw [← eS]; exact_mod_cast gd
  have hW : (pa : ℤ) + qa + pb + qb + pc + qc + pd + qd ≤ 11 * 2 ^ (P.sw - 1) := by linarith
  have hMW := mul_le_mul_of_nonneg_left hW hM.le
  have key : ∀ D < N, -(6 * (2 ^ P.sm * 2 ^ (P.sw - 1))) ≤ Ai D + (Bi D + (Co D + Do D)) - (Ao D + (Bo D + (Ci D + Di D))) ∧
      Ai D + (Bi D + (Co D + Do D)) - (Ao D + (Bo D + (Ci D + Di D))) ≤ 6 * (2 ^ P.sm * 2 ^ (P.sw - 1)) := by
    intro D hD
    obtain ⟨a1, a2⟩ := ba D hD
    obtain ⟨b1, b2⟩ := bb D hD
    obtain ⟨c1, c2⟩ := bc D hD
    obtain ⟨d1, d2⟩ := bd D hD
    have u1 : Ai D + (Bi D + (Co D + Do D)) - (Ao D + (Bo D + (Ci D + Di D))) ≤
        |Ai D| + |Bi D| + |Co D| + |Do D| + |Ao D| + |Bo D| + |Ci D| + |Di D| := by
      linarith [le_abs_self (Ai D), le_abs_self (Bi D), le_abs_self (Co D), le_abs_self (Do D), neg_abs_le (Ao D), neg_abs_le (Bo D), neg_abs_le (Ci D),
        neg_abs_le (Di D)]
    have u2 : -(|Ai D| + |Bi D| + |Co D| + |Do D| + |Ao D| + |Bo D| + |Ci D| + |Di D|) ≤
        Ai D + (Bi D + (Co D + Do D)) - (Ao D + (Bo D + (Ci D + Di D))) := by
      linarith [neg_abs_le (Ai D), neg_abs_le (Bi D), neg_abs_le (Co D), neg_abs_le (Do D), le_abs_self (Ao D), le_abs_self (Bo D), le_abs_self (Ci D),
        le_abs_self (Di D)]
    have u3 : 2 * (|Ai D| + |Bi D| + |Co D| + |Do D| + |Ao D| + |Bo D| + |Ci D| + |Di D|) ≤ 11 * (2 ^ P.sm * 2 ^ (P.sw - 1)) := by linarith
    constructor <;> linarith
  have hk1 := const_pack hF N (3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1) + 2 ^ P.sm * (vc + vd))
  have hk2 := const_pack hF N (2 ^ P.sm * (va + vb))
  have hsub := ((ka.add kb).add hk1).sub ((kc.add kd).add hk2) (fun D hD => by
    obtain ⟨l1, l2⟩ := key D hD
    show Ci D - Co D + 2 ^ P.sm * (vc : ℤ) + (Di D - Do D + 2 ^ P.sm * (vd : ℤ)) + ((2 ^ P.sm * (va + vb) : ℕ) : ℤ) ≤
      Ai D - Ao D + 2 ^ P.sm * (va : ℤ) + (Bi D - Bo D + 2 ^ P.sm * (vb : ℤ)) + ((3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1) + 2 ^ P.sm * (vc + vd) : ℕ) : ℤ)
    push_cast
    linarith)
  have hnum := hsub.congr (g := fun D => Ai D + (Bi D + (Co D + Do D)) - (Ao D + (Bo D + (Ci D + Di D))) + (3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1)))
    (fun D _ => by
      show Ai D - Ao D + 2 ^ P.sm * (va : ℤ) + (Bi D - Bo D + 2 ^ P.sm * (vb : ℤ)) + ((3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1) + 2 ^ P.sm * (vc + vd) : ℕ) : ℤ) -
        (Ci D - Co D + 2 ^ P.sm * (vc : ℤ) + (Di D - Do D + 2 ^ P.sm * (vd : ℤ)) + ((2 ^ P.sm * (va + vb) : ℕ) : ℤ)) =
        Ai D + (Bi D + (Co D + Do D)) - (Ao D + (Bo D + (Ci D + Di D))) + (3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1))
      push_cast
      ring)
  have up : ∀ D < N, Ai D + (Bi D + (Co D + Do D)) - (Ao D + (Bo D + (Ci D + Di D))) + (3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1)) <
      2 ^ (P.sw + (P.sm + 3)) := by
    intro D hD
    obtain ⟨l1, l2⟩ := key D hD
    rw [hbig]
    linarith
  have hm := hnum.mask hF (s := P.sw) (m := P.sm + 3)
    (fun D hD => by
      obtain ⟨l1, l2⟩ := key D hD
      show 0 ≤ Ai D + (Bi D + (Co D + Do D)) - (Ao D + (Bo D + (Ci D + Di D))) + (3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1))
      linarith)
    (fun D hD => lt_of_lt_of_le (up D hD) hFF)
    (by have := hG.smsw; omega)
    (fun D hD => up D hD)
  refine hm.congr fun D _ => ?_
  show (Ai D + (Bi D + (Co D + Do D)) - (Ao D + (Bo D + (Ci D + Di D))) + (3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1))) / 2 ^ P.sw =
    (Ai D + (Bi D + (Co D + Do D)) - (Ao D + (Bo D + (Ci D + Di D))) + 2 ^ (P.sw - 1)) / 2 ^ P.sw + 3 * 2 ^ P.sm
  have e : Ai D + (Bi D + (Co D + Do D)) - (Ao D + (Bo D + (Ci D + Di D))) + (3 * 2 ^ P.sm * 2 ^ P.sw + 2 ^ (P.sw - 1)) =
      Ai D + (Bi D + (Co D + Do D)) - (Ao D + (Bo D + (Ci D + Di D))) + 2 ^ (P.sw - 1) + 3 * 2 ^ P.sm * 2 ^ P.sw := by ring
  have hne : (2 : ℤ) ^ P.sw ≠ 0 := by positivity
  rw [e, Int.add_mul_ediv_right _ _ hne]

/- ### The corner -/

/-- The two base directions of a corner, as `cornerOf` and `cornerW` make them. -/
def lOf (K : Con) (c : CornerA) : ℕ := Nat.shiftLeft (Nat.add (Nat.add c.pos c.Al) 3145728) K.ff
def rOf (K : Con) (c : CornerA) : ℕ := Nat.shiftLeft (Nat.sub (Nat.add c.pos 9437184) c.Ac) K.ff

theorem cornerW_eq (W : ConW) (K : Con) (TV : List Var) (c : CornerA) :
    cornerW W K TV c = (((dirOf W K TV (c.pos / K.st) (lOf K c + c.Bl)).d + (dirOf W K TV (c.pos / K.st) (lOf K c - c.Bl)).d +
        (W.kg + W.bm * ((dirOf W K TV (c.pos / K.st) (rOf K c + c.Bc)).w + (dirOf W K TV (c.pos / K.st) (rOf K c - c.Bc)).w)) * W.d2 -
        ((dirOf W K TV (c.pos / K.st) (rOf K c + c.Bc)).d + (dirOf W K TV (c.pos / K.st) (rOf K c - c.Bc)).d +
          W.bm * ((dirOf W K TV (c.pos / K.st) (lOf K c + c.Bl)).w + (dirOf W K TV (c.pos / K.st) (lOf K c - c.Bl)).w) * W.d2)) >>> K.sw) &&& W.mG := rfl

theorem ndSum_cpos (P : Par) (f : ℕ → ℕ → ℤ) (K : Con) (c : CornerA) (j : ℕ) :
    ndSum P f (cornerOf K c.pos c.Al c.Bl c.Ac c.Bc c.e).pos j = ndSum P f (interp K (lOf K c + c.Bl)).1 j + (ndSum P f (interp K (lOf K c - c.Bl)).1 j +
      (ndSum P f (interp K (rOf K c + c.Bc)).2 j + ndSum P f (interp K (rOf K c - c.Bc)).2 j)) := by
  show ndSum P f (appL (interp K (lOf K c + c.Bl)).1 (appL (interp K (lOf K c - c.Bl)).1 (appL (interp K (rOf K c + c.Bc)).2 (interp K (rOf K c - c.Bc)).2))) j = _
  rw [appL_eq, appL_eq, appL_eq, ndSum_append, ndSum_append, ndSum_append]

theorem ndSum_cneg (P : Par) (f : ℕ → ℕ → ℤ) (K : Con) (c : CornerA) (j : ℕ) :
    ndSum P f (cornerOf K c.pos c.Al c.Bl c.Ac c.Bc c.e).neg j = ndSum P f (interp K (lOf K c + c.Bl)).2 j + (ndSum P f (interp K (lOf K c - c.Bl)).2 j +
      (ndSum P f (interp K (rOf K c + c.Bc)).1 j + ndSum P f (interp K (rOf K c - c.Bc)).1 j)) := by
  show ndSum P f (appL (interp K (lOf K c + c.Bl)).2 (appL (interp K (lOf K c - c.Bl)).2 (appL (interp K (rOf K c + c.Bc)).1 (interp K (rOf K c - c.Bc)).1))) j = _
  rw [appL_eq, appL_eq, appL_eq, ndSum_append, ndSum_append, ndSum_append]

/-- The digit that the statement asks for, through the node sums. -/
theorem target_digit (P : Par) (groups : List (List PairCert.Wave)) (td : Dig) (C : Corner) (rot D : ℕ) :
    wd groups P.n (fun im p i j => part im (Gint P td C p i ((j + P.n - rot) % P.n)) + 3 * 2 ^ P.sm) D =
      (ndSum P (hh P groups td D) C.pos ((D % P.n + P.n - rot) % P.n) - ndSum P (hh P groups td D) C.neg ((D % P.n + P.n - rot) % P.n) + 2 ^ (P.sw - 1)) / 2 ^ P.sw +
        3 * 2 ^ P.sm :=
  congrArg (fun z : ℤ => z + 3 * 2 ^ P.sm)
    (part_gint P td C (decide (kwOf groups ≤ D / P.n)) (waveAt2 groups (D / P.n % kwOf groups)).1 (waveAt2 groups (D / P.n % kwOf groups)).2 ((D % P.n + P.n - rot) % P.n))

/-- **`G` of a corner**, given the slots, the wide circle table and the turn. -/
theorem cornerWStmt (h0 : SlotStmt) (h1 : WideTStmt) (h2 : RotWStmt) : CornerWStmt := by
  intro P groups T td c hG hg _ hT hB hpos
  have hrot : c.pos / P.st < P.n := by
    apply Nat.div_lt_of_lt_mul
    rw [hG.st_eq]
    exact hpos
  have da := dir_holds h0 h1 h2 hG hg hT hB (lOf P.con c + c.Bl) hrot
  have db := dir_holds h0 h1 h2 hG hg hT hB (lOf P.con c - c.Bl) hrot
  have dc := dir_holds h0 h1 h2 hG hg hT hB (rOf P.con c + c.Bc) hrot
  have dd := dir_holds h0 h1 h2 hG hg hT hB (rOf P.con c - c.Bc) hrot
  have key := corner_core hG da db dc dd
  rw [cornerW_eq, mG_eq, d2_eq]
  refine key.congr ?_
  intro D _
  rw [target_digit P groups td _ (c.pos / P.st) D, ndSum_cpos, ndSum_cneg]

end

end E99Hoop.Slim.S03
