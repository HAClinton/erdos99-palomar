module

public import E99Hoop.Lattice.Statements
public import E99Hoop.Lattice.Plane0

@[expose] public section

/-!
# One lattice on a clean disk: shifts and averages as a commutative algebra (Lean push HD2)

Polynomials in the three commuting shifts act on functions of the nodes: `act p φ`. `avg m j` is the mean over the first `m` steps along `E j`,
`KK m` the double mean along all three directions (it takes the place of the smoothing kernel of the text).
- `bd_law`: `(X (i+1) - X (i+2))² KK m` maps functions bounded by `M` to functions bounded by `16M/m²`.
- `L1_act_avg`, `L1_act_KK`: averages don't increase sums of absolute values, up to the size of the hexagon.
-/

open Real

namespace E99Hoop.Lat

noncomputable section

/-- Finite combinations of shifts. -/
abbrev Sh := AddMonoidAlgebra ℂ G

/-- The shifts as operators on functions of the nodes. -/
def shHom : Multiplicative G →* Module.End ℂ (G → ℂ) where
  toFun h := { toFun := fun φ n => φ (n + h.toAdd), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_one' := by
    refine LinearMap.ext fun φ => funext fun n => ?_
    simp
  map_mul' g h := by
    refine LinearMap.ext fun φ => funext fun n => ?_
    simp [add_assoc]

/-- The action of a combination of shifts. -/
def act : Sh →ₐ[ℂ] Module.End ℂ (G → ℂ) := AddMonoidAlgebra.lift ℂ _ G shHom

/-- The shift along `E j`. -/
def X (j : Fin 3) : Sh := AddMonoidAlgebra.single (E j) 1

theorem act_X_pow (j : Fin 3) (t : ℕ) (φ : G → ℂ) (n : G) : act (X j ^ t) φ n = φ (n + t • E j) := by
  rw [X, AddMonoidAlgebra.single_pow, act, AddMonoidAlgebra.lift_single]
  simp [shHom]

theorem act_X (j : Fin 3) (φ : G → ℂ) (n : G) : act (X j) φ n = φ (n + E j) := by
  have h := act_X_pow j 1 φ n
  rwa [pow_one, one_smul] at h

theorem act_mul (p q : Sh) (φ : G → ℂ) : act (p * q) φ = act p (act q φ) := by
  rw [map_mul]
  rfl

theorem act_sub (p q : Sh) (φ : G → ℂ) (n : G) : act (p - q) φ n = act p φ n - act q φ n := by
  rw [map_sub]
  rfl

theorem act_sub_right (p : Sh) (φ ψ : G → ℂ) : act p (φ - ψ) = act p φ - act p ψ := map_sub _ _ _

theorem act_one (φ : G → ℂ) : act 1 φ = φ := by
  rw [map_one]
  rfl

/-- The mean over the first `m` steps along `E j`. -/
def avg (m : ℕ) (j : Fin 3) : Sh := (1 / (m : ℂ)) • ∑ t ∈ Finset.range m, X j ^ t

theorem act_avg (m : ℕ) (j : Fin 3) (φ : G → ℂ) (n : G) :
    act (avg m j) φ n = (1 / (m : ℂ)) * ∑ t ∈ Finset.range m, φ (n + t • E j) := by
  rw [avg, map_smul, map_sum]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply, act_X_pow, smul_eq_mul]

/-- The double mean along all three directions. -/
def KK (m : ℕ) : Sh := (avg m 0 * avg m 1 * avg m 2) ^ 2

/- ### Bounds -/

/-- `p` maps functions bounded by `M` to functions bounded by `B M`. -/
def Bd (p : Sh) (B : ℝ) : Prop := ∀ (φ : G → ℂ) (M : ℝ), 0 ≤ M → (∀ n, ‖φ n‖ ≤ M) → ∀ n, ‖act p φ n‖ ≤ B * M

theorem Bd.mul {p q : Sh} {A B : ℝ} (hp : Bd p A) (hq : Bd q B) (hB : 0 ≤ B) : Bd (p * q) (A * B) := by
  intro φ M hM h n
  rw [act_mul, mul_assoc]
  exact hp _ _ (mul_nonneg hB hM) (hq φ M hM h) n

theorem Bd.sub {p q : Sh} {A B : ℝ} (hp : Bd p A) (hq : Bd q B) : Bd (p - q) (A + B) := by
  intro φ M hM h n
  rw [act_sub, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hp φ M hM h n) (hq φ M hM h n))

theorem bd_avg {m : ℕ} (hm : 1 ≤ m) (j : Fin 3) : Bd (avg m j) 1 := by
  intro φ M hM h n
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [act_avg, norm_mul, norm_div, norm_one, Complex.norm_natCast, one_mul]
  have h1 : ‖∑ t ∈ Finset.range m, φ (n + t • E j)‖ ≤ m * M := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun t _ => h _).trans ?_
    simp
  calc 1 / (m : ℝ) * _ ≤ 1 / (m : ℝ) * (m * M) := by gcongr
    _ = M := by field_simp

theorem bd_diff_avg {m : ℕ} (hm : 1 ≤ m) (j : Fin 3) : Bd ((X j - 1) * avg m j) (2 / m) := by
  intro φ M hM h n
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e1 : (X j - 1) * avg m j = (1 / (m : ℂ)) • (X j ^ m - 1) := by
    rw [avg, mul_smul_comm, mul_comm, geom_sum_mul]
  have e2 : act ((X j - 1) * avg m j) φ n = (1 / (m : ℂ)) * (φ (n + m • E j) - φ n) := by
    rw [e1, map_smul, LinearMap.smul_apply, Pi.smul_apply, act_sub, act_X_pow, act_one, smul_eq_mul]
  rw [e2, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have h1 : ‖φ (n + m • E j) - φ n‖ ≤ 2 * M := (norm_sub_le _ _).trans (by linarith [h n, h (n + m • E j)])
  calc 1 / (m : ℝ) * _ ≤ 1 / (m : ℝ) * (2 * M) := by gcongr
    _ = 2 / m * M := by ring

theorem KK_eq (m : ℕ) (i : Fin 3) : KK m = (avg m i * (avg m (i + 1) * avg m (i + 2))) ^ 2 := by
  rw [KK]
  fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, zero_add] <;> ring

/-- The second difference across direction `i` of the double mean is small. -/
theorem bd_law {m : ℕ} (hm : 1 ≤ m) (i : Fin 3) : Bd ((X (i + 1) - X (i + 2)) ^ 2 * KK m) (16 / m ^ 2) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set D := (X (i + 1) - 1) * avg m (i + 1) * avg m (i + 2) - (X (i + 2) - 1) * avg m (i + 2) * avg m (i + 1) with hD
  have e : (X (i + 1) - X (i + 2)) ^ 2 * KK m = (avg m i * avg m i) * (D * D) := by
    rw [KK_eq m i, hD]
    ring
  have b1 : Bd D (4 / m) := by
    have h := ((bd_diff_avg hm (i + 1)).mul (bd_avg hm (i + 2)) zero_le_one).sub
      ((bd_diff_avg hm (i + 2)).mul (bd_avg hm (i + 1)) zero_le_one)
    have h2 : 2 / (m : ℝ) * 1 + 2 / m * 1 = 4 / m := by ring
    rwa [h2] at h
  have b2 := ((bd_avg hm i).mul (bd_avg hm i) zero_le_one).mul (b1.mul b1 (by positivity)) (by positivity)
  rw [e]
  have h2 : (1 : ℝ) * 1 * (4 / m * (4 / m)) = 16 / m ^ 2 := by
    field_simp
    norm_num
  rwa [h2] at b2

/- ### Sums of absolute values -/

/-- The sum of the absolute values over a hexagon. -/
def L1 (φ : G → ℂ) (r : ℝ) : ℝ := ∑ n ∈ HX r, ‖φ n‖

theorem L1_nonneg (φ : G → ℂ) (r : ℝ) : 0 ≤ L1 φ r := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem L1_mono (φ : G → ℂ) {r s : ℝ} (h : r ≤ s) : L1 φ r ≤ L1 φ s :=
  Finset.sum_le_sum_of_subset_of_nonneg (HX_mono h) fun _ _ _ => norm_nonneg _

theorem L1_add (φ ψ : G → ℂ) (r : ℝ) : L1 (φ + ψ) r ≤ L1 φ r + L1 ψ r := by
  rw [L1, L1, L1, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => norm_add_le _ _

theorem L1_sub (φ ψ : G → ℂ) (r : ℝ) : L1 (φ - ψ) r ≤ L1 φ r + L1 ψ r := by
  rw [L1, L1, L1, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => norm_sub_le _ _

theorem L1_tri (φ ψ χ : G → ℂ) (r : ℝ) : L1 (φ - χ) r ≤ L1 (φ - ψ) r + L1 (ψ - χ) r := by
  have h : φ - χ = (φ - ψ) + (ψ - χ) := by abel
  rw [h]
  exact L1_add _ _ _

theorem L1_act_avg {m : ℕ} (hm : 1 ≤ m) (j : Fin 3) (φ : G → ℂ) (r : ℝ) : L1 (act (avg m j) φ) r ≤ L1 φ (r + 2 * m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [L1]
  have h1 : ∀ n ∈ HX r, ‖act (avg m j) φ n‖ ≤ 1 / (m : ℝ) * ∑ t ∈ Finset.range m, ‖φ (n + t • E j)‖ := by
    intro n _
    rw [act_avg, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    gcongr
    exact norm_sum_le _ _
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∑ t ∈ Finset.range m, ∑ n ∈ HX r, ‖φ (n + t • E j)‖ ≤ m * L1 φ (r + 2 * m) := by
    have h3 : ∀ t ∈ Finset.range m, ∑ n ∈ HX r, ‖φ (n + t • E j)‖ ≤ L1 φ (r + 2 * m) := by
      intro t ht
      have ht' : (t : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.1 ht).le
      exact sum_shift_E (f := fun n => ‖φ n‖) (fun _ => norm_nonneg _) t j (by linarith)
    refine (Finset.sum_le_sum h3).trans ?_
    simp
  calc 1 / (m : ℝ) * _ ≤ 1 / (m : ℝ) * (m * L1 φ (r + 2 * m)) := by gcongr
    _ = _ := by field_simp

theorem act_KK (m : ℕ) (φ : G → ℂ) :
    act (KK m) φ = act (avg m 0) (act (avg m 1) (act (avg m 2) (act (avg m 0) (act (avg m 1) (act (avg m 2) φ))))) := by
  rw [KK, sq, act_mul, act_mul, act_mul, act_mul, act_mul]

theorem L1_act_KK {m : ℕ} (hm : 1 ≤ m) (φ : G → ℂ) (r : ℝ) : L1 (act (KK m) φ) r ≤ L1 φ (r + 12 * m) := by
  rw [act_KK]
  refine (L1_act_avg hm _ _ _).trans ((L1_act_avg hm _ _ _).trans ((L1_act_avg hm _ _ _).trans ((L1_act_avg hm _ _ _).trans
    ((L1_act_avg hm _ _ _).trans ((L1_act_avg hm _ _ _).trans (le_of_eq ?_))))))
  congr 1
  ring

theorem bd_KK {m : ℕ} (hm : 1 ≤ m) : Bd (KK m) 1 := by
  intro φ M hM h
  rw [act_KK, one_mul]
  have b : ∀ (j : Fin 3) (ψ : G → ℂ), (∀ n, ‖ψ n‖ ≤ M) → ∀ n, ‖act (avg m j) ψ n‖ ≤ M := fun j ψ hψ n => by
    have := bd_avg hm j ψ M hM hψ n
    rwa [one_mul] at this
  exact b _ _ (b _ _ (b _ _ (b _ _ (b _ _ (b _ _ h)))))

end

end E99Hoop.Lat
