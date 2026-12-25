module

public import E99Hoop.Wall.FamilyCheck

@[expose] public section

/-!
# Families near a lattice direction, what the checker gives (Lean push HWALL, helper F)

If `checkWin` accepts a window, then for every `q` the run `runL q` is 1-separated, keeps its levels at most `lam`, has its places in `[lo, hi + 4kNK q]`, and every
site of level at most 0 that is nearer than 1 to one of its points is in `runZ q`. All in integers.
-/

namespace E99Hoop

namespace Fam

/-- the period in point coordinates, and in site coordinates -/
def perU (a b K : ℤ) (w : FWin) : ℤ × ℤ := (w.k * (2 * a + b) * K, w.k * b * K)
def perP (a b : ℤ) (w : FWin) : ℤ × ℤ := (w.k * a, w.k * b)

/-- The points of the run of length `q`. -/
def runL (a b K : ℤ) (w : FWin) (q : ℕ) : List (ℤ × ℤ) :=
  w.E ++ ((List.range q).flatMap fun j => w.A.map (sh (perU a b K w) j)) ++ w.F.map (sh (perU a b K w) q)

/-- The sites it takes out. -/
def runZ (a b : ℤ) (w : FWin) (q : ℕ) : List (ℤ × ℤ) :=
  w.ZE ++ ((List.range q).flatMap fun j => w.ZA.map (sh (perP a b w) j)) ++ w.ZF.map (sh (perP a b w) q)

theorem length_mid (u : ℤ × ℤ) (l : List (ℤ × ℤ)) (q : ℕ) : ((List.range q).flatMap fun j => l.map (sh u j)).length = q * l.length := by
  induction q with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp
    ring

theorem length_runL (a b K : ℤ) (w : FWin) (q : ℕ) : (runL a b K w q).length = w.E.length + q * w.A.length + w.F.length := by
  simp only [runL, List.length_append, length_mid, List.length_map]

theorem length_runZ (a b : ℤ) (w : FWin) (q : ℕ) : (runZ a b w q).length = w.ZE.length + q * w.ZA.length + w.ZF.length := by
  simp only [runZ, List.length_append, length_mid, List.length_map]

theorem mem_run {u : ℤ × ℤ} {E A F : List (ℤ × ℤ)} {q : ℕ} {c : ℤ × ℤ} :
    c ∈ E ++ ((List.range q).flatMap fun j => A.map (sh u j)) ++ F.map (sh u q) ↔
      c ∈ E ∨ (∃ j < q, ∃ z ∈ A, sh u j z = c) ∨ ∃ z ∈ F, sh u q z = c := by
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map, or_assoc]

theorem sh_sh (u : ℤ × ℤ) (i j : ℕ) (p : ℤ × ℤ) : sh u i (sh u j p) = sh u (i + j) p := by
  ext <;> simp only [sh] <;> push_cast <;> ring

theorem sh_inj {u : ℤ × ℤ} {i : ℕ} {p q : ℤ × ℤ} (h : sh u i p = sh u i q) : p = q := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [sh] at h1 h2
  ext <;> linarith

theorem sh_zero (u p : ℤ × ℤ) : sh u 0 p = p := by ext <;> simp [sh]

theorem pw_iff {α : Type} {r : α → α → Bool} {l : List α} : pw r l = true ↔ l.Pairwise (fun p q => r p q = true) := by
  induction l with
  | nil => simp [pw]
  | cons p l ih => simp [pw, ih, List.pairwise_cons]

theorem all2_iff {r : ℤ × ℤ → ℤ × ℤ → Bool} {l l' : List (ℤ × ℤ)} : all2 r l l' = true ↔ ∀ p ∈ l, ∀ q ∈ l', r p q = true := by
  simp [all2, List.all_eq_true]

/-- distance at least 1, as a statement -/
def Far (K : ℤ) (p q : ℤ × ℤ) : Prop := 4 * (K * K) ≤ (q.1 - p.1) * (q.1 - p.1) + 3 * ((q.2 - p.2) * (q.2 - p.2))

theorem farAll_sound {a b K : ℤ} (hN : 0 < nm a b) {u : ℤ × ℤ} (hu : 0 ≤ pl4 a b u) (n : ℕ) (d : ℤ × ℤ) (h : farAll a b K u n d = true) (j : ℕ) :
    4 * (K * K) ≤ (d.1 + j * u.1) * (d.1 + j * u.1) + 3 * ((d.2 + j * u.2) * (d.2 + j * u.2)) := by
  induction n generalizing d j with
  | zero => simp [farAll] at h
  | succ n ih =>
    simp only [farAll, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · simp only [tail, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, h2⟩ := h
      have hj : 0 ≤ (j : ℤ) * pl4 a b u := mul_nonneg (by positivity) hu
      have h3 : pl4 a b d * pl4 a b d ≤ (pl4 a b d + j * pl4 a b u) * (pl4 a b d + j * pl4 a b u) := by nlinarith
      have h4 : 4 * nm a b * ((d.1 + j * u.1) * (d.1 + j * u.1) + 3 * ((d.2 + j * u.2) * (d.2 + j * u.2))) =
          (pl4 a b d + j * pl4 a b u) * (pl4 a b d + j * pl4 a b u) +
            3 * ((2 * a + b) * (d.2 + j * u.2) - b * (d.1 + j * u.1)) ^ 2 := by
        simp only [nm, pl4]
        ring
      have h5 : 4 * nm a b * (4 * (K * K)) ≤ 4 * nm a b * ((d.1 + j * u.1) * (d.1 + j * u.1) + 3 * ((d.2 + j * u.2) * (d.2 + j * u.2))) := by
        rw [h4]
        nlinarith [sq_nonneg ((2 * a + b) * (d.2 + j * u.2) - b * (d.1 + j * u.1))]
      exact le_of_mul_le_mul_left h5 (by linarith)
    · cases j with
      | zero =>
        simp only [far, decide_eq_true_eq] at h1
        simpa using h1
      | succ j =>
        have := ih _ h2 j
        push_cast
        convert this using 2 <;> ring

theorem near_cand {K : ℤ} (hK : 0 < K) {p c : ℤ × ℤ}
    (h : (p.1 - (2 * c.1 + c.2) * K) * (p.1 - (2 * c.1 + c.2) * K) + 3 * ((p.2 - c.2 * K) * (p.2 - c.2 * K)) < 4 * (K * K)) : c ∈ cand K p := by
  have hy : |p.2 - c.2 * K| < 2 * K := abs_lt_of_sq_lt_sq (by nlinarith [mul_self_nonneg (p.1 - (2 * c.1 + c.2) * K), mul_self_nonneg (p.2 - c.2 * K)]) (by linarith)
  have hx : |p.1 - (2 * c.1 + c.2) * K| < 2 * K := abs_lt_of_sq_lt_sq (by nlinarith [mul_self_nonneg (p.2 - c.2 * K)]) (by linarith)
  rw [abs_lt] at hx hy
  have e1 := Int.emod_add_mul_ediv p.2 K
  have r1 := Int.emod_nonneg p.2 hK.ne'
  have r2 := Int.emod_lt_of_pos p.2 hK
  have e2 := Int.emod_add_mul_ediv (p.1 - c.2 * K) (2 * K)
  have r3 := Int.emod_nonneg (p.1 - c.2 * K) (show 2 * K ≠ 0 by linarith)
  have r4 := Int.emod_lt_of_pos (p.1 - c.2 * K) (show 0 < 2 * K by linarith)
  have j1 : c.2 - p.2 / K < 3 := lt_of_mul_lt_mul_left (show K * (c.2 - p.2 / K) < K * 3 by linarith) hK.le
  have j2 : -2 < c.2 - p.2 / K := lt_of_mul_lt_mul_left (show K * (-2) < K * (c.2 - p.2 / K) by linarith) hK.le
  have i1 : c.1 - (p.1 - c.2 * K) / (2 * K) < 2 :=
    lt_of_mul_lt_mul_left (show 2 * K * (c.1 - (p.1 - c.2 * K) / (2 * K)) < 2 * K * 2 by linarith) (by linarith)
  have i2 : -1 < c.1 - (p.1 - c.2 * K) / (2 * K) :=
    lt_of_mul_lt_mul_left (show 2 * K * (-1) < 2 * K * (c.1 - (p.1 - c.2 * K) / (2 * K)) by linarith) (by linarith)
  simp only [cand, List.mem_flatMap]
  refine ⟨c.2 - p.2 / K, ?_, ?_⟩
  · have : c.2 - p.2 / K = -1 ∨ c.2 - p.2 / K = 0 ∨ c.2 - p.2 / K = 1 ∨ c.2 - p.2 / K = 2 := by omega
    simpa using this
  · have e3 : p.2 / K + (c.2 - p.2 / K) = c.2 := by ring
    rw [e3]
    have : c.1 = (p.1 - c.2 * K) / (2 * K) ∨ c.1 = (p.1 - c.2 * K) / (2 * K) + 1 := by omega
    rcases this with h | h
    · exact List.mem_cons.2 (Or.inl (Prod.ext h rfl))
    · exact List.mem_cons.2 (Or.inr (List.mem_singleton.2 (Prod.ext h rfl)))

theorem nearOK_sound {a b K : ℤ} (hK : 0 < K) {cov : ℤ × ℤ → Bool} {p : ℤ × ℤ} (h : nearOK a b K cov p = true) {c : ℤ × ℤ}
    (hc : (p.1 - (2 * c.1 + c.2) * K) * (p.1 - (2 * c.1 + c.2) * K) + 3 * ((p.2 - c.2 * K) * (p.2 - c.2 * K)) < 4 * (K * K))
    (hl : a * c.2 - b * c.1 ≤ 0) : cov c = true := by
  have h1 := List.all_eq_true.1 h c (near_cand hK hc)
  simp only [far, Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with (h1 | h1) | h1
  · omega
  · omega
  · exact h1

theorem up_sound {Z : List (ℤ × ℤ)} {P : ℤ × ℤ} (n : ℕ) (c z : ℤ × ℤ) (h : up Z P n c z = true) :
    ∃ m : ℕ, c = sh P m z ∧ ∀ m' ≤ m, sh P m' z ∈ Z := by
  induction n generalizing z with
  | zero => simp [up] at h
  | succ n ih =>
    simp only [up, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at h
    obtain ⟨h1, h2 | h2⟩ := h
    · refine ⟨0, by rw [sh_zero, h2], fun m' hm' => ?_⟩
      rw [Nat.le_zero.1 hm', sh_zero]
      exact h1
    · obtain ⟨m, hm, hZ⟩ := ih _ h2
      have e : ∀ i : ℕ, sh P i (z.1 + P.1, z.2 + P.2) = sh P (i + 1) z := by
        intro i
        ext <;> simp only [sh] <;> push_cast <;> ring
      refine ⟨m + 1, by rw [hm, e], fun m' hm' => ?_⟩
      cases m' with
      | zero => rwa [sh_zero]
      | succ i => rw [← e]; exact hZ i (by omega)

theorem dn_sound {Z : List (ℤ × ℤ)} {P : ℤ × ℤ} (n : ℕ) (c z : ℤ × ℤ) (h : dn Z P n c z = true) :
    ∃ m : ℕ, 1 ≤ m ∧ z = sh P m c ∧ ∀ m', 1 ≤ m' → m' ≤ m → ∃ y ∈ Z, z = sh P m' y := by
  induction n generalizing z with
  | zero => simp [dn] at h
  | succ n ih =>
    simp only [dn, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    have e : ∀ (i : ℕ) (y : ℤ × ℤ), (z.1 - P.1, z.2 - P.2) = sh P i y → z = sh P (i + 1) y := by
      intro i y hy
      have e1 := congrArg Prod.fst hy
      have e2 := congrArg Prod.snd hy
      simp only [sh] at e1 e2
      ext <;> simp only [sh] <;> push_cast <;> linarith
    have one : z = sh P 1 (z.1 - P.1, z.2 - P.2) := e 0 _ (sh_zero _ _).symm
    rcases h2 with h2 | h2
    · refine ⟨1, le_rfl, by rw [h2]; exact one, fun m' h3 h4 => ?_⟩
      obtain rfl : m' = 1 := le_antisymm h4 h3
      exact ⟨_, h1, one⟩
    · obtain ⟨m, -, hm, hZ⟩ := ih _ h2
      refine ⟨m + 1, by omega, e _ _ hm, fun m' h3 h4 => ?_⟩
      rcases Nat.lt_or_ge 1 m' with h5 | h5
      · obtain ⟨y, hy, hy'⟩ := hZ (m' - 1) (by omega) (by omega)
        refine ⟨y, hy, ?_⟩
        have := e _ _ hy'
        rwa [Nat.sub_add_cancel h3] at this
      · obtain rfl : m' = 1 := le_antisymm h5 h3
        exact ⟨_, h1, one⟩

theorem covE_sound {a b : ℤ} {w : FWin} {c : ℤ × ℤ} (h : covE w (perP a b w) c = true) (q : ℕ) : c ∈ runZ a b w q := by
  simp only [covE, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at h
  rw [runZ, mem_run]
  rcases h with h | ⟨z, hz, h⟩
  · exact Or.inl h
  · obtain ⟨m, hm, hZ⟩ := up_sound _ _ _ h
    rcases Nat.lt_or_ge m q with h1 | h1
    · exact Or.inr (Or.inl ⟨m, h1, z, hz, hm.symm⟩)
    · refine Or.inr (Or.inr ⟨_, hZ (m - q) (by omega), ?_⟩)
      rw [sh_sh, hm]
      congr 1
      omega

theorem covF_sound {a b : ℤ} {w : FWin} {c : ℤ × ℤ} (h : covF w (perP a b w) c = true) (q : ℕ) : sh (perP a b w) q c ∈ runZ a b w q := by
  simp only [covF, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true] at h
  rw [runZ, mem_run]
  rcases h with h | ⟨z, hz, h⟩
  · exact Or.inr (Or.inr ⟨c, h, rfl⟩)
  · obtain ⟨m, hm1, hm, hZ⟩ := dn_sound _ _ _ h
    rcases Nat.lt_or_ge q m with h1 | h1
    · obtain ⟨y, hy, hy'⟩ := hZ (m - q) (by omega) (by omega)
      left
      have : sh (perP a b w) (m - q) (sh (perP a b w) q c) = sh (perP a b w) (m - q) y := by
        rw [sh_sh, ← hy', hm]
        congr 1
        omega
      rw [sh_inj this]
      exact hy
    · refine Or.inr (Or.inl ⟨q - m, by omega, z, hz, ?_⟩)
      rw [hm, sh_sh]
      congr 1
      omega

theorem covA_sound {a b : ℤ} {w : FWin} {c : ℤ × ℤ} (h : covA w (perP a b w) c = true) {q j : ℕ} (hj : j < q) :
    sh (perP a b w) j c ∈ runZ a b w q := by
  simp only [covA, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h
  rw [runZ, mem_run]
  obtain ⟨z, hz, (h | h) | h⟩ := h
  · exact Or.inr (Or.inl ⟨j, hj, z, hz, by rw [h]⟩)
  · obtain ⟨m, hm, hZ⟩ := up_sound _ _ _ h
    have hc : c = sh (perP a b w) (m + 1) z := by
      have e1 := congrArg Prod.fst hm
      have e2 := congrArg Prod.snd hm
      simp only [sh] at e1 e2
      ext <;> simp only [sh] <;> push_cast <;> linarith
    rcases Nat.lt_or_ge (j + (m + 1)) q with h1 | h1
    · exact Or.inr (Or.inl ⟨_, h1, z, hz, by rw [hc, sh_sh]⟩)
    · refine Or.inr (Or.inr ⟨_, hZ (j + (m + 1) - q) (by omega), ?_⟩)
      rw [hc, sh_sh, sh_sh]
      congr 1
      omega
  · obtain ⟨m, hm1, hm, hZ⟩ := dn_sound _ _ _ h
    rcases Nat.lt_or_ge j m with h1 | h1
    · obtain ⟨y, hy, hy'⟩ := hZ (m - j) (by omega) (by omega)
      left
      have : sh (perP a b w) (m - j) (sh (perP a b w) j c) = sh (perP a b w) (m - j) y := by
        rw [sh_sh, ← hy', hm]
        congr 1
        omega
      rw [sh_inj this]
      exact hy
    · refine Or.inr (Or.inl ⟨j - m, by omega, z, hz, ?_⟩)
      rw [hm, sh_sh]
      congr 1
      omega

/-- What the checker gives for one window, for every length `q` of the run. -/
structure WinOK (a b K : ℤ) (w : FWin) : Prop where
  sep : ∀ q, (runL a b K w q).Pairwise (Far K)
  lev : ∀ q, ∀ p ∈ runL a b K w q, lev2 a b p ≤ 2 * w.lam
  pl : ∀ q : ℕ, ∀ p ∈ runL a b K w q, w.lo ≤ pl4 a b p ∧ pl4 a b p ≤ w.hi + 4 * w.k * nm a b * K * q
  near : ∀ q, ∀ p ∈ runL a b K w q, ∀ c : ℤ × ℤ,
    (p.1 - (2 * c.1 + c.2) * K) * (p.1 - (2 * c.1 + c.2) * K) + 3 * ((p.2 - c.2 * K) * (p.2 - c.2 * K)) < 4 * (K * K) →
    a * c.2 - b * c.1 ≤ 0 → c ∈ runZ a b w q

theorem checkWin_sound {a b K : ℤ} (hK : 0 < K) (hN : 0 < nm a b) {w : FWin} (h : checkWin a b K w = true) : WinOK a b K w := by
  simp only [checkWin, Bool.and_eq_true, pw_iff, all2_iff, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨sE, sA⟩, sF⟩, sEA⟩, sEF⟩, sAA⟩, sAF⟩, hE⟩, hF⟩, hA⟩ := h
  have hu4 : pl4 a b (perU a b K w) = 4 * w.k * nm a b * K := by
    simp only [pl4, perU, nm]
    ring
  have hu0 : 0 ≤ 4 * (w.k : ℤ) * nm a b * K := by positivity
  have hu : 0 ≤ pl4 a b (perU a b K w) := by rw [hu4]; exact hu0
  have hlu : lev2 a b (perU a b K w) = 0 := by
    simp only [lev2, perU]
    ring
  have lsh : ∀ (j : ℕ) p, lev2 a b (sh (perU a b K w) j p) = lev2 a b p := by
    intro j p
    have : lev2 a b (sh (perU a b K w) j p) = lev2 a b p + j * lev2 a b (perU a b K w) := by
      simp only [lev2, sh]
      ring
    rw [this, hlu]
    ring
  have psh : ∀ (j : ℕ) p, pl4 a b (sh (perU a b K w) j p) = pl4 a b p + j * (4 * w.k * nm a b * K) := by
    intro j p
    rw [← hu4]
    simp only [pl4, sh]
    ring
  -- distances
  have far0 : ∀ p q, far K (q.1 - p.1, q.2 - p.2) = true → Far K p q := fun p q h => by simpa [far, Far] using h
  have farsh : ∀ (j : ℕ) p q, Far K p q → Far K (sh (perU a b K w) j p) (sh (perU a b K w) j q) := by
    intro j p q h
    simp only [Far, sh] at h ⊢
    convert h using 3 <;> ring
  have farj : ∀ p q, farAll a b K (perU a b K w) 20 (q.1 - p.1, q.2 - p.2) = true → ∀ j : ℕ, Far K p (sh (perU a b K w) j q) := by
    intro p q h j
    have := farAll_sound hN hu _ _ h j
    simp only [Far, sh]
    convert this using 3 <;> ring
  have farj' : ∀ p q, farAll a b K (perU a b K w) 20 (q.1 - p.1 + (perU a b K w).1, q.2 - p.2 + (perU a b K w).2) = true →
      ∀ i j : ℕ, i < j → Far K (sh (perU a b K w) i p) (sh (perU a b K w) j q) := by
    intro p q h i j hij
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have := farAll_sound hN hu _ _ h t
    simp only [Far, sh]
    push_cast
    convert this using 3 <;> ring
  refine ⟨fun q => ?_, fun q p hp => ?_, fun q p hp => ?_, fun q p hp c hc hl => ?_⟩
  · rw [runL, List.pairwise_append, List.pairwise_append]
    refine ⟨⟨sE.imp (far0 _ _), ?_, ?_⟩, ?_, ?_⟩
    · rw [List.pairwise_flatMap]
      refine ⟨fun j _ => ?_, ?_⟩
      · rw [List.pairwise_map]
        exact sA.imp fun h => farsh _ _ _ (far0 _ _ h)
      · refine List.pairwise_lt_range.imp fun {i j} hij x hx y hy => ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hy
        exact farj' _ _ (sAA p hp p' hp') i j hij
    · intro p hp y hy
      obtain ⟨j, -, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hy
      exact farj _ _ (sEA p hp p' hp') j
    · rw [List.pairwise_map]
      exact sF.imp fun h => farsh _ _ _ (far0 _ _ h)
    · intro x hx y hy
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hy
      rcases List.mem_append.1 hx with hx | hx
      · exact farj _ _ (sEF x hx p' hp') q
      · obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        exact farj' _ _ (sAF p hp p' hp') j q (List.mem_range.1 hj)
  · rw [runL, mem_run] at hp
    rcases hp with hp | ⟨j, -, z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · exact (hE p hp).1.1.1
    · rw [lsh]
      exact (hA z hz).1.1.1
    · rw [lsh]
      exact (hF z hz).1.1.1
  · rw [runL, mem_run] at hp
    rcases hp with hp | ⟨j, hj, z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · have h1 := hE p hp
      have : 0 ≤ 4 * (w.k : ℤ) * nm a b * K * q := by positivity
      exact ⟨h1.1.1.2, by linarith [h1.1.2]⟩
    · have h1 := hA z hz
      rw [psh]
      have h2 : ((j : ℤ) + 1) * (4 * w.k * nm a b * K) ≤ q * (4 * w.k * nm a b * K) := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hu0
      have h3 : 0 ≤ (j : ℤ) * (4 * w.k * nm a b * K) := by positivity
      exact ⟨by linarith [h1.1.1.2], by linarith [h1.1.2]⟩
    · have h1 := hF z hz
      rw [psh]
      have h3 : 0 ≤ (q : ℤ) * (4 * w.k * nm a b * K) := by positivity
      exact ⟨by linarith [h1.1.1.2], by linarith [h1.1.2]⟩
  · -- a site near a shifted point is a shifted site near the point
    have back : ∀ (j : ℕ) (z : ℤ × ℤ) (cov : ℤ × ℤ → Bool), nearOK a b K cov z = true → p = sh (perU a b K w) j z →
        ∃ c', cov c' = true ∧ c = sh (perP a b w) j c' := by
      intro j z cov hn hz
      refine ⟨(c.1 - j * (w.k * a), c.2 - j * (w.k * b)), nearOK_sound hK hn ?_ ?_, ?_⟩
      · rw [hz] at hc
        simp only [sh, perU] at hc
        convert hc using 3 <;> ring
      · have : a * (c.2 - j * (w.k * b)) - b * (c.1 - j * (w.k * a)) = a * c.2 - b * c.1 := by ring
        rw [this]
        exact hl
      · ext <;> simp only [sh, perP] <;> ring
    rw [runL, mem_run] at hp
    rcases hp with hp | ⟨j, hj, z, hz, h⟩ | ⟨z, hz, h⟩
    · exact covE_sound (nearOK_sound hK (hE p hp).2 hc hl) q
    · obtain ⟨c', h1, rfl⟩ := back j z _ (hA z hz).2 h.symm
      exact covA_sound h1 hj
    · obtain ⟨c', h1, rfl⟩ := back q z _ (hF z hz).2 h.symm
      exact covF_sound h1 q

end Fam

end E99Hoop
