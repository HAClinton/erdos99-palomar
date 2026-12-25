module

public import E99Hoop.Cert.CircDigit
public import E99Hoop.Cert.Interp
public import E99Hoop.Cert.Spec2

@[expose] public section

/-!
# The kernel check of a circle table is right (push PAIRCERT, task H)

**`circ_R`, `circ_A`**: from `circShape = true` and `circOK = true` on pieces that cover all chunks follow the fields `tab` and `gsum` (`gs = 3/10`) of `TabOK`, for the Tables R and A.
The digits are read off the numbers of the table (`dig`), each is right to one unit (`CircDigit.lean`), and the sums of all waves are small by `gsum_R`, `gsum_A` (`CircSum.lean`).
-/

open scoped EuclideanGeometry
open Real

set_option autoImplicit false

namespace E99Hoop.PairCert.CT

noncomputable section

/- ### Digits -/

/-- The digit `i` of `x` in base `2^F`. -/
def dig (F x i : ℕ) : ℕ := x / 2 ^ (F * i) % 2 ^ F

theorem dig_lt (F x i : ℕ) : dig F x i < 2 ^ F := Nat.mod_lt _ (by positivity)

theorem dig_sum (F x n : ℕ) : ∑ i ∈ Finset.range n, dig F x i * 2 ^ (F * i) = x % 2 ^ (F * n) := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, dig, Nat.mul_succ, pow_add, Nat.mod_mul]
    ring

theorem dig_pack {F x n : ℕ} (h : x < 2 ^ (F * n)) : IsPack F n x (fun i => (dig F x i : ℤ)) := by
  have h1 := natsum_pack F n (dig F x)
  rwa [dig_sum, Nat.mod_eq_of_lt h] at h1

theorem digC_eq {F c z l x : ℕ} (hl : l < c) : digC F c z l x = dig F x (c * z + l) := by
  have e : digC F c z l x = ((x >>> (F * c * z)) &&& (2 ^ (F * c) - 1)) >>> (F * l) &&& (2 ^ F - 1) := rfl
  obtain ⟨k, rfl⟩ : ∃ k, c = l + 1 + k := ⟨c - (l + 1), by omega⟩
  rw [e, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, dig]
  have e1 : (2 : ℕ) ^ (F * (l + 1 + k)) = 2 ^ (F * l) * (2 ^ F * 2 ^ (F * k)) := by rw [← pow_add, ← pow_add]; congr 1; ring
  rw [e1, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, Nat.div_div_eq_div_mul, ← pow_add]
  congr 3
  ring

/- ### Lists -/

theorem all_zip {α β : Type} (f : α → β → Bool) (a : α) (b : β) : ∀ (l : List α) (m : List β), allL (fun x : Bool => x) (zipL f l m) = true →
    ∀ i < l.length, i < m.length → f (l.getD i a) (m.getD i b) = true := by
  intro l
  induction l with
  | nil => intro m _ i hi; exact absurd hi (Nat.not_lt_zero _)
  | cons x l ih =>
    intro m h i hi hm
    cases m with
    | nil => exact absurd hm (Nat.not_lt_zero _)
    | cons y m =>
      rw [allL_eq, zipL_eq, List.zipWith_cons_cons, List.all_cons, Bool.and_eq_true] at h
      cases i with
      | zero => exact h.1
      | succ i =>
        rw [List.getD_cons_succ, List.getD_cons_succ]
        exact ih m (by rw [allL_eq, zipL_eq]; exact h.2) i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hm)

theorem all_mem {α : Type} {f : α → Bool} {l : List α} (h : allL f l = true) {x : α} (hx : x ∈ l) : f x = true := by
  rw [allL_eq, List.all_eq_true] at h
  exact h x hx

theorem getD_mem {α : Type} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem l d hi]
  exact List.getElem_mem hi

theorem lenL_eq {α : Type} (l : List α) : lenL l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => show Nat.succ (lenL l) = _; rw [ih]; rfl

/-- The empty numbers. -/
def cw0 : CW := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def iw0 : IntWave := ⟨0, 0, (0, 0), [], []⟩

/- ### The shape -/

theorem shape_sound {P : Par} {cws : List (List CW)} {T : List IntWave} {circ : Circ} (hw : CWS cws T) (h : circShape P cws circ = true) :
    circ.length = P.mm ∧ ∀ r < P.mm, (circ.getD r []).length = 5 ∧ ∀ p < 5, ((circ.getD r []).getD p []).length = ((groupsI T).getD p []).length ∧
      ∀ i < ((groupsI T).getD p []).length, (((circ.getD r []).getD p []).getD i ⟨0, 0⟩).re < 2 ^ (P.F * P.n) ∧
        (((circ.getD r []).getD p []).getD i ⟨0, 0⟩).im < 2 ^ (P.F * P.n) := by
  obtain ⟨h1, h2⟩ := andB_true h
  have hl : circ.length = P.mm := by rw [← lenL_eq]; exact Nat.eq_of_beq_eq_true h1
  refine ⟨hl, fun r hr => ?_⟩
  have h3 := all_mem h2 (getD_mem circ [] (by rw [hl]; exact hr))
  obtain ⟨h4, h5⟩ := andB_true h3
  have hl5 : (circ.getD r []).length = 5 := by rw [← lenL_eq]; exact Nat.eq_of_beq_eq_true h4
  refine ⟨hl5, fun p hp => ?_⟩
  have h6 := all_zip _ [] [] _ _ h5 p (by rw [hw.1]; exact hp) (by rw [hl5]; exact hp)
  obtain ⟨h7, h8⟩ := andB_true h6
  have hlp : ((circ.getD r []).getD p []).length = ((groupsI T).getD p []).length := by
    rw [← (hw.2 p hp).1, ← lenL_eq, ← lenL_eq]
    exact Nat.eq_of_beq_eq_true h7
  refine ⟨hlp, fun i hi => ?_⟩
  obtain ⟨h9, h10⟩ := andB_true (all_mem h8 (getD_mem _ ⟨0, 0⟩ (by rw [hlp]; exact hi)))
  exact ⟨Nat.le_of_ble_eq_true h9, Nat.le_of_ble_eq_true h10⟩

/- ### A node -/

theorem all2_sound {f : CW → Pr → Bool} {cws : List (List CW)} {row : List (List Pr)} (h : all2 f cws row = true) {p i : ℕ} (hp : p < cws.length) (hp' : p < row.length)
    (hi : i < (cws.getD p []).length) (hi' : i < (row.getD p []).length) : f ((cws.getD p []).getD i cw0) ((row.getD p []).getD i ⟨0, 0⟩) = true :=
  all_zip f cw0 ⟨0, 0⟩ _ _ (all_zip _ [] [] _ _ h p hp hp') i hi hi'

/-- The bound for each wave of a table. -/
def GB (T : List IntWave) : Prop := ∀ (β : ℝ) (p i : ℕ), p < 5 → i < ((groupsI T).getD p []).length →
  ‖gw (changed (((groupsI T).getD p []).getD i iw0).toCoef) β‖ ≤ 3 / 10

theorem chunk_sound {P : Par} {cws : List (List CW)} {T : List IntWave} (hw : CWS cws T) (hG : GB T) (hsm : P.sm ≤ 62) (hF : P.F ≤ 128) (hL : P.L ≤ 62)
    {m r z l : ℕ} {row : List (List Pr)} (h : chunkC P cws m r z row = true) (hl : l < P.c) (hx : r + m * (P.c * z + l) < P.nn) (h5 : row.length = 5)
    {p i : ℕ} (hp : p < 5) (hlp : (row.getD p []).length = ((groupsI T).getD p []).length) (hi : i < ((groupsI T).getD p []).length) :
    DigOK P.sm (dig P.F ((row.getD p []).getD i ⟨0, 0⟩).re (P.c * z + l)) (dig P.F ((row.getD p []).getD i ⟨0, 0⟩).im (P.c * z + l))
      (gw (changed (((groupsI T).getD p []).getD i iw0).toCoef) (2 * π * ((r + m * (P.c * z + l) : ℕ) : ℝ) / P.nn)) := by
  have hmem : l ∈ iota 0 P.c := by
    rw [iota_eq, List.mem_range']
    exact ⟨l, hl, by omega⟩
  have h1 := all_mem h hmem
  have hcw := (hw.2 p hp).2 i hi
  have hlc := (hw.2 p hp).1
  have hb : ∀ y : ℕ, digC P.F P.c z l y < 2 ^ 128 := fun y => by
    rw [digC_eq hl]
    exact (dig_lt _ _ _).trans_le (Nat.pow_le_pow_right (by norm_num) hF)
  rw [← digC_eq hl, ← digC_eq hl]
  have hx' : r + m * (P.c * z + l) < 12 * 2 ^ P.L := hx
  have e2 : Nat.add r (Nat.mul m (Nat.add (Nat.mul P.c z) l)) = r + m * (P.c * z + l) := rfl
  simp only [e2] at h1
  generalize r + m * (P.c * z + l) = x at *
  have e3 : Nat.mul 2 (Nat.pow 2 P.L) = 2 * 2 ^ P.L := rfl
  rw [e3] at h1
  cases hb2 : Nat.beq (Nat.mod x (2 * 2 ^ P.L)) 0 with
  | false =>
    rw [hb2] at h1
    obtain ⟨k1, k2⟩ := andB_true h1
    have k3 := all2_sound k2 (by rw [hw.1]; exact hp) (by rw [h5]; exact hp) (by rw [hlc]; exact hi) (by rw [hlp]; exact hi)
    exact waveC_sound (nodeX_ok hL hx') hcw hsm (hb _) (hb _) k1 (hG _ p i hp hi) k3
  | true =>
    rw [hb2] at h1
    have k3 := all2_sound h1 (by rw [hw.1]; exact hp) (by rw [h5]; exact hp) (by rw [hlc]; exact hi) (by rw [hlp]; exact hi)
    have hQ : 0 < 2 * 2 ^ P.L := by positivity
    have hm : x % (2 * 2 ^ P.L) = 0 := Nat.eq_of_beq_eq_true hb2
    have ha : x / (2 * 2 ^ P.L) < 6 := by
      rw [Nat.div_lt_iff_lt_mul hQ]
      omega
    have k4 := waveZ_sound ha hcw hsm (hb _) (hb _) k3
    have hβ : π / 3 * ((x / (2 * 2 ^ P.L) : ℕ) : ℝ) = 2 * π * (x : ℝ) / (P.nn : ℝ) := by
      have h6 : x = 2 * 2 ^ P.L * (x / (2 * 2 ^ P.L)) := by
        have := Nat.mod_add_div x (2 * 2 ^ P.L)
        omega
      have h7 : (x : ℝ) = 2 * 2 ^ P.L * ((x / (2 * 2 ^ P.L) : ℕ) : ℝ) := by exact_mod_cast h6
      have h8 : (P.nn : ℝ) = 12 * 2 ^ P.L := by unfold Par.nn; push_cast; ring
      rw [h8]
      generalize ((x / (2 * 2 ^ P.L) : ℕ) : ℝ) = y at *
      rw [h7]
      field_simp
      ring
    rw [hβ] at k4
    exact k4

/- ### All chunks -/

/-- The pieces `(a, k)`, in order, cover `s, …, e - 1`. -/
def cover : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], s, e => decide (e ≤ s)
  | x :: l, s, e => decide (x.1 ≤ s) && cover l (x.1 + x.2) e

theorem cover_sound : ∀ (l : List (ℕ × ℕ)) (s e : ℕ), cover l s e = true → ∀ t, s ≤ t → t < e → ∃ x ∈ l, x.1 ≤ t ∧ t < x.1 + x.2
  | [], s, e, h, t, h1, h2 => by
    simp only [cover, decide_eq_true_eq] at h
    omega
  | x :: l, s, e, h, t, h1, h2 => by
    simp only [cover, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases h3 : t < x.1 + x.2
    · exact ⟨x, by simp, by omega, h3⟩
    · obtain ⟨y, hy, h4⟩ := cover_sound l (x.1 + x.2) e h.2 t (by omega) h2
      exact ⟨y, by simp [hy], h4⟩

/-- The digits of a table, without their bias. -/
def tdOf (P : Par) (circ : Circ) : Dig := fun r p i j =>
  ((dig P.F (((circ.getD r []).getD p []).getD i ⟨0, 0⟩).re j : ℤ) - 2 ^ P.sm, (dig P.F (((circ.getD r []).getD p []).getD i ⟨0, 0⟩).im j : ℤ) - 2 ^ P.sm)

theorem mm_mul {P : Par} (hP : P.Good) : P.mm * P.n = P.nn := Nat.div_mul_cancel hP.nodes

theorem all_digits {P : Par} {cws : List (List CW)} {T : List IntWave} {circ : Circ} (hw : CWS cws T) (hG : GB T) (hP : P.Good) (hsm : P.sm ≤ 62) (hF : P.F ≤ 128)
    (hL : P.L ≤ 62) (hsh : circShape P cws circ = true) {cuts : List (ℕ × ℕ)} (hc : ∀ x ∈ cuts, circOK P cws circ x.1 x.2 = true)
    (hcov : cover cuts 0 (P.mm * P.nc) = true) {r p i j : ℕ} (hr : r < P.mm) (hp : p < 5) (hi : i < ((groupsI T).getD p []).length) (hj : j < P.n) :
    DigOK P.sm (dig P.F (((circ.getD r []).getD p []).getD i ⟨0, 0⟩).re j) (dig P.F (((circ.getD r []).getD p []).getD i ⟨0, 0⟩).im j)
      (gw (changed (((groupsI T).getD p []).getD i iw0).toCoef) (2 * π * ((r + P.mm * j : ℕ) : ℝ) / P.nn)) := by
  obtain ⟨-, h2⟩ := shape_sound hw hsh
  obtain ⟨h5, h6⟩ := h2 r hr
  have hc0 := hP.c_pos
  have hn : P.n = P.c * P.nc := rfl
  have hz : j / P.c < P.nc := by
    rw [Nat.div_lt_iff_lt_mul hc0, mul_comm, ← hn]
    exact hj
  have ht : r * P.nc + j / P.c < P.mm * P.nc := by
    calc r * P.nc + j / P.c < r * P.nc + P.nc := Nat.add_lt_add_left hz _
      _ = (r + 1) * P.nc := by ring
      _ ≤ P.mm * P.nc := Nat.mul_le_mul_right _ hr
  obtain ⟨x, hx, hx1, hx2⟩ := cover_sound cuts 0 _ hcov _ (Nat.zero_le _) ht
  have h7 := all_mem (hc x hx) (x := r * P.nc + j / P.c) (by
    rw [iota_eq, List.mem_range']
    exact ⟨r * P.nc + j / P.c - x.1, by omega, by omega⟩)
  have d1 : Nat.div (r * P.nc + j / P.c) P.nc = r := by
    show (r * P.nc + j / P.c) / P.nc = r
    rw [mul_comm, Nat.mul_add_div hP.nc_pos, Nat.div_eq_of_lt hz, add_zero]
  have d2 : Nat.mod (r * P.nc + j / P.c) P.nc = j / P.c := by
    show (r * P.nc + j / P.c) % P.nc = _
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]
  have d3 : Nat.div (Nat.mul 12 (Nat.pow 2 P.L)) (Nat.mul P.c P.nc) = P.mm := rfl
  simp only [d1, d2, d3, nthL_eq] at h7
  have hjj : P.c * (j / P.c) + j % P.c = j := Nat.div_add_mod j P.c
  have hlt : r + P.mm * j < P.nn := by
    rw [← mm_mul hP]
    calc r + P.mm * j < P.mm + P.mm * j := Nat.add_lt_add_right hr _
      _ = P.mm * (j + 1) := by ring
      _ ≤ P.mm * P.n := Nat.mul_le_mul_left _ hj
  have := chunk_sound hw hG hsm hF hL h7 (Nat.mod_lt j hc0) (by rw [hjj]; exact hlt) h5 hp (h6 p hp).1 hi
  rwa [hjj] at this

/- ### The two fields -/

theorem waveNum_eq (T : List IntWave) {p : ℕ} : waveNum (wavesOf (groupsW T)) p = ((groupsI T).getD p []).length := by
  unfold waveNum wavesOf
  have h : ∀ (Ws : List (List WaveCoef)) (f : WaveCoef → Wave), ((Ws.map fun g : List WaveCoef => g.map f).getD p []).length = (Ws.getD p []).length := by
    intro Ws f
    have := List.getD_map Ws [] (n := p) (fun g : List WaveCoef => g.map f)
    rw [List.map_nil] at this
    rw [this, List.length_map]
  rw [h, groupsW_getD, List.length_map]

theorem waveAt_eq (T : List IntWave) {p i : ℕ} (hi : i < ((groupsI T).getD p []).length) :
    waveAt (groupsW T) p i = changed (((groupsI T).getD p []).getD i iw0).toCoef := by
  unfold waveAt
  rw [groupsW_getD, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map, List.getD_eq_getElem _ _ hi]

theorem GB_of {T : List IntWave} (h : ∀ β : ℝ, ((groupsW T).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 3 / 10) : GB T := by
  intro β p i hp hi
  refine le_trans (List.single_le_sum (fun x hx => ?_) _ ?_) (h β)
  · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
    exact norm_nonneg _
  · rw [groupsW_flatten, List.map_map]
    refine List.mem_map.2 ⟨((groupsI T).getD p []).getD i iw0, ?_, rfl⟩
    exact List.mem_flatten.2 ⟨_, getD_mem _ [] (by simpa [groupsI] using hp), getD_mem _ iw0 hi⟩

theorem re_im_le (z : ℂ) : |z.re| + |z.im| ≤ 3 / 2 * ‖z‖ := by
  have h1 : ‖z‖ ^ 2 = |z.re| ^ 2 + |z.im| ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, sq_abs]; ring
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [sq_nonneg (|z.re| - |z.im|)]

/-- **The circle table from the checks of the kernel.** -/
theorem circ_of {T : List IntWave} {cws : List (List CW)} (hw : CWS cws T) (hWs : WavesOK (groupsW T))
    (hS : ∀ β : ℝ, ((groupsW T).flatten.map fun w : WaveCoef => ‖gw w β‖).sum ≤ 3 / 10) (P : Par) (circ : Circ) (cuts : List (ℕ × ℕ)) (hP : P.Good)
    (hpar : P.sm ≤ 62 ∧ P.F ≤ 128 ∧ P.L ≤ 62) (hsh : circShape P cws circ = true) (hc : ∀ x ∈ cuts, circOK P cws circ x.1 x.2 = true)
    (hcov : cover cuts 0 (P.mm * P.nc) = true) :
    (∃ td : Dig, CircHolds P (wavesOf (groupsW T)) circ td ∧ CircBd P (wavesOf (groupsW T)) td ∧ CircOK P (groupsW T) td) ∧
      ∀ i : ℕ, ((groupsW T).flatten.map fun w : WaveCoef => ‖gw w (2 * π * i / P.nn)‖).sum ≤ 3 / 10 := by
  obtain ⟨hsm, hF, hL⟩ := hpar
  have hG := GB_of hS
  have hd := fun {r p i j : ℕ} (hr : r < P.mm) (hp : p < 5) (hi : i < ((groupsI T).getD p []).length) (hj : j < P.n) =>
    all_digits hw hG hP hsm hF hL hsh hc hcov hr hp hi hj
  refine ⟨⟨tdOf P circ, ?_, ?_, ?_⟩, fun i => hS _⟩
  · obtain ⟨h1, h2⟩ := shape_sound hw hsh
    refine ⟨h1, fun r hr => ⟨(h2 r hr).1, fun p hp => ?_⟩⟩
    obtain ⟨h3, h4⟩ := (h2 r hr).2 p hp
    rw [waveNum_eq]
    refine ⟨h3, fun i hi => ⟨?_, ?_⟩⟩
    · exact (dig_pack (h4 i hi).1).congr fun j _ => by simp [tdOf]
    · exact (dig_pack (h4 i hi).2).congr fun j _ => by simp [tdOf]
  · intro r hr j hj
    set β : ℝ := 2 * π * ((r + P.mm * j : ℕ) : ℝ) / P.nn with hβ
    have hp0 : (0 : ℝ) < 2 ^ P.sm := by positivity
    -- one wave
    have h1 : ∀ p ∈ Finset.range 5, ∀ i ∈ Finset.range ((groupsI T).getD p []).length,
        (|((tdOf P circ r p i j).1 : ℝ)| + |((tdOf P circ r p i j).2 : ℝ)|) ≤ 2 ^ P.sm * (3 / 2 * ‖gw (waveAt (groupsW T) p i) β‖) + 2 := by
      intro p hp i hi
      have hi' := Finset.mem_range.1 hi
      obtain ⟨a, b⟩ := hd hr (Finset.mem_range.1 hp) hi' hj
      rw [waveAt_eq T hi']
      rw [← hβ] at a b
      generalize gw (changed (((groupsI T).getD p []).getD i iw0).toCoef) β = G at *
      have g := mul_le_mul_of_nonneg_left (re_im_le G) hp0.le
      have key : ∀ x y : ℝ, |x - 2 ^ P.sm * y| ≤ 1 → |x| ≤ 2 ^ P.sm * |y| + 1 := by
        intro x y hxy
        have e : x = 2 ^ P.sm * y + (x - 2 ^ P.sm * y) := by ring
        calc |x| = |2 ^ P.sm * y + (x - 2 ^ P.sm * y)| := by rw [← e]
          _ ≤ |2 ^ P.sm * y| + |x - 2 ^ P.sm * y| := abs_add_le _ _
          _ ≤ _ := by rw [abs_mul, abs_of_pos hp0]; linarith
      have a' := key _ _ a
      have b' := key _ _ b
      simp only [tdOf]
      push_cast
      linarith
    have h2 := Finset.sum_le_sum fun p hp => Finset.sum_le_sum (h1 p hp)
    have hlen : ∀ p < 5, ((groupsI T).getD p []).length ≤ 9 := fun p hp => by
      have := (hWs.2 p hp).1
      rwa [groupsW_getD, List.length_map] at this
    have h3 : ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range ((groupsI T).getD p []).length, (2 ^ P.sm * (3 / 2 * ‖gw (waveAt (groupsW T) p i) β‖) + 2) ≤
        2 ^ P.sm * (3 / 2 * (3 / 10)) + 90 := by
      have h4 := sum_groups (groupsW T) (fun w : WaveCoef => ‖gw w β‖) ⟨0, 0, 0, 0, fun _ => 0, fun _ => 0⟩
      rw [hWs.1] at h4
      have h5 : ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range ((groupsI T).getD p []).length, ‖gw (waveAt (groupsW T) p i) β‖ ≤ 3 / 10 := by
        refine le_trans (le_of_eq ?_) (hS β)
        rw [← h4]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [show ((groupsW T).getD p []).length = ((groupsI T).getD p []).length by rw [groupsW_getD, List.length_map]]
        rfl
      have h6 : ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range ((groupsI T).getD p []).length, (2 : ℝ) ≤ 90 := by
        calc _ ≤ ∑ p ∈ Finset.range 5, (18 : ℝ) := Finset.sum_le_sum fun p hp => by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              have : (((groupsI T).getD p []).length : ℝ) ≤ 9 := by exact_mod_cast hlen p (Finset.mem_range.1 hp)
              linarith
          _ = 90 := by rw [Finset.sum_const, Finset.card_range]; norm_num
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 3 / 2)) hp0.le
      linarith
    have h7 := h2.trans h3
    have h20 : (2 : ℝ) ^ 20 ≤ 2 ^ P.sm := pow_le_pow_right₀ (by norm_num) hP.sm_lo
    have h8 : (2 : ℝ) * ∑ p ∈ Finset.range 5, ∑ i ∈ Finset.range ((groupsI T).getD p []).length, (|((tdOf P circ r p i j).1 : ℝ)| + |((tdOf P circ r p i j).2 : ℝ)|) ≤
        2 ^ P.sm := by
      norm_num at h20
      linarith
    simp only [waveNum_eq]
    exact_mod_cast h8
  · intro r hr p hp i hi j hj
    rw [groupsW_getD, List.length_map] at hi
    rw [waveAt_eq T hi]
    obtain ⟨a, b⟩ := hd hr hp hi hj
    simp only [tdOf]
    push_cast at a b ⊢
    exact ⟨a, b⟩

end

end E99Hoop.PairCert.CT

namespace E99Hoop.PairCert

/-- **The circle table for Table R.** -/
theorem circ_R (P : Par) (circ : Circ) (cuts : List (ℕ × ℕ)) (hP : P.Good) (hpar : P.sm ≤ 62 ∧ P.F ≤ 128 ∧ P.L ≤ 62) (hsh : circShape P cwR circ = true)
    (hc : ∀ x ∈ cuts, circOK P cwR circ x.1 x.2 = true) (hcov : CT.cover cuts 0 (P.mm * P.nc) = true) :
    (∃ td : Dig, CircHolds P (wavesOf (groupsW tableR)) circ td ∧ CircBd P (wavesOf (groupsW tableR)) td ∧ CircOK P (groupsW tableR) td) ∧
      ∀ i : ℕ, ((groupsW tableR).flatten.map fun w : WaveCoef => ‖gw w (2 * π * i / P.nn)‖).sum ≤ 3 / 10 :=
  CT.circ_of CT.cwR_ok wavesOK_R CT.gsum_R P circ cuts hP hpar hsh hc hcov

/-- **The circle table for Table A.** -/
theorem circ_A (P : Par) (circ : Circ) (cuts : List (ℕ × ℕ)) (hP : P.Good) (hpar : P.sm ≤ 62 ∧ P.F ≤ 128 ∧ P.L ≤ 62) (hsh : circShape P cwA circ = true)
    (hc : ∀ x ∈ cuts, circOK P cwA circ x.1 x.2 = true) (hcov : CT.cover cuts 0 (P.mm * P.nc) = true) :
    (∃ td : Dig, CircHolds P (wavesOf (groupsW tableA)) circ td ∧ CircBd P (wavesOf (groupsW tableA)) td ∧ CircOK P (groupsW tableA) td) ∧
      ∀ i : ℕ, ((groupsW tableA).flatten.map fun w : WaveCoef => ‖gw w (2 * π * i / P.nn)‖).sum ≤ 3 / 10 :=
  CT.circ_of CT.cwA_ok wavesOK_A CT.gsum_A P circ cuts hP hpar hsh hc hcov

end E99Hoop.PairCert
