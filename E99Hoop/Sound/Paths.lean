module

public import E99Hoop.Cert.Statement

@[expose] public section

/-!
# Paths with two derivatives, and the walk along a line (push HSOUND)

* `Path2 I f f1 f2`: on the set `I` of parameters `f` has the derivative `f1`, and `f1` has the derivative `f2`; sums, products, `e ∘ t`;
* `Path2.le_interp`: if `S'' ≥ -M` inside `[a, b]` and `S` is continuous on `[a, b]`, then
  `S(x) ≤ (linear interpolation of the ends) + M(x - a)(b - x)/2` (`cert/CERT_READY.md`, 3).
-/

open scoped EuclideanGeometry
open Real

namespace E99Hoop.Sound

noncomputable section

/-- On `I` the function `f` has the derivative `f1` and `f1` has the derivative `f2`. -/
structure Path2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (I : Set ℝ) (f f1 f2 : ℝ → F) : Prop where
  d1 : ∀ s ∈ I, HasDerivAt f (f1 s) s
  d2 : ∀ s ∈ I, HasDerivAt f1 (f2 s) s

namespace Path2

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Set ℝ}

theorem const (c : F) : Path2 I (fun _ : ℝ => c) (fun _ : ℝ => 0) (fun _ : ℝ => 0) :=
  ⟨fun s _ => hasDerivAt_const s c, fun s _ => hasDerivAt_const s 0⟩

theorem add {f f1 f2 g g1 g2 : ℝ → F} (hf : Path2 I f f1 f2) (hg : Path2 I g g1 g2) :
    Path2 I (fun s : ℝ => f s + g s) (fun s : ℝ => f1 s + g1 s) (fun s : ℝ => f2 s + g2 s) :=
  ⟨fun s hs => (hf.d1 s hs).add (hg.d1 s hs), fun s hs => (hf.d2 s hs).add (hg.d2 s hs)⟩

theorem sub {f f1 f2 g g1 g2 : ℝ → F} (hf : Path2 I f f1 f2) (hg : Path2 I g g1 g2) :
    Path2 I (fun s : ℝ => f s - g s) (fun s : ℝ => f1 s - g1 s) (fun s : ℝ => f2 s - g2 s) :=
  ⟨fun s hs => (hf.d1 s hs).sub (hg.d1 s hs), fun s hs => (hf.d2 s hs).sub (hg.d2 s hs)⟩

theorem neg {f f1 f2 : ℝ → F} (hf : Path2 I f f1 f2) :
    Path2 I (fun s : ℝ => -f s) (fun s : ℝ => -f1 s) (fun s : ℝ => -f2 s) :=
  ⟨fun s hs => (hf.d1 s hs).neg, fun s hs => (hf.d2 s hs).neg⟩

theorem const_smul {f f1 f2 : ℝ → F} (c : ℝ) (hf : Path2 I f f1 f2) :
    Path2 I (fun s : ℝ => c • f s) (fun s : ℝ => c • f1 s) (fun s : ℝ => c • f2 s) :=
  ⟨fun s hs => (hf.d1 s hs).const_smul c, fun s hs => (hf.d2 s hs).const_smul c⟩

/-- A function times a vector function. -/
theorem smul {a a1 a2 : ℝ → ℝ} {f f1 f2 : ℝ → F} (ha : Path2 I a a1 a2) (hf : Path2 I f f1 f2) :
    Path2 I (fun s : ℝ => a s • f s) (fun s : ℝ => a s • f1 s + a1 s • f s)
      (fun s : ℝ => a s • f2 s + (2 * a1 s) • f1 s + a2 s • f s) := by
  refine ⟨fun s hs => (ha.d1 s hs).smul (hf.d1 s hs), fun s hs => ?_⟩
  have h := ((ha.d1 s hs).smul (hf.d2 s hs)).add ((ha.d2 s hs).smul (hf.d1 s hs))
  refine h.congr_deriv ?_
  rw [two_mul, add_smul]
  abel

/-- The product of two real functions. -/
theorem mul {a a1 a2 b b1 b2 : ℝ → ℝ} (ha : Path2 I a a1 a2) (hb : Path2 I b b1 b2) :
    Path2 I (fun s : ℝ => a s * b s) (fun s : ℝ => a1 s * b s + a s * b1 s) (fun s : ℝ => a2 s * b s + 2 * a1 s * b1 s + a s * b2 s) := by
  refine ⟨fun s hs => (ha.d1 s hs).mul (hb.d1 s hs), fun s hs => ?_⟩
  refine (((ha.d2 s hs).mul (hb.d1 s hs)).add ((ha.d1 s hs).mul (hb.d2 s hs))).congr_deriv ?_
  ring

/-- `s ↦ c₀ + c₁·s`. -/
theorem lin (c₀ c₁ : ℝ) : Path2 I (fun s : ℝ => c₀ + c₁ * s) (fun _ : ℝ => c₁) (fun _ : ℝ => 0) :=
  ⟨fun s _ => by simpa using ((hasDerivAt_id s).const_mul c₁).const_add c₀, fun s _ => hasDerivAt_const s c₁⟩

theorem mono {I' : Set ℝ} {f f1 f2 : ℝ → F} (hf : Path2 I f f1 f2) (h : I' ⊆ I) : Path2 I' f f1 f2 :=
  ⟨fun s hs => hf.d1 s (h hs), fun s hs => hf.d2 s (h hs)⟩

/-- The names of the functions may be changed (values on an open set). -/
theorem congr {f f1 f2 g : ℝ → F} (hf : Path2 I f f1 f2) (hI : IsOpen I) (h : ∀ s ∈ I, g s = f s) : Path2 I g f1 f2 :=
  ⟨fun s hs => (hf.d1 s hs).congr_of_eventuallyEq (by filter_upwards [hI.mem_nhds hs] with x hx using h x hx), hf.d2⟩

/-- The same function in another form. -/
theorem congr' {f f1 f2 g : ℝ → F} (hf : Path2 I f f1 f2) (h : ∀ s : ℝ, g s = f s) : Path2 I g f1 f2 := by
  rw [show g = f from funext h]
  exact hf

theorem congr_deriv {f f1 f2 g1 g2 : ℝ → F} (hf : Path2 I f f1 f2) (h1 : ∀ s : ℝ, g1 s = f1 s) (h2 : ∀ s : ℝ, g2 s = f2 s) :
    Path2 I f g1 g2 := by
  have e1 : g1 = f1 := funext h1
  have e2 : g2 = f2 := funext h2
  rw [e1, e2]
  exact hf

/-- A smooth function of one variable along a path. -/
theorem comp {φ φ1 φ2 : ℝ → F} {t t1 t2 : ℝ → ℝ} (hφ : ∀ x : ℝ, HasDerivAt φ (φ1 x) x) (hφ1 : ∀ x : ℝ, HasDerivAt φ1 (φ2 x) x)
    (ht : Path2 I t t1 t2) :
    Path2 I (fun s : ℝ => φ (t s)) (fun s : ℝ => t1 s • φ1 (t s)) (fun s : ℝ => (t1 s ^ 2) • φ2 (t s) + t2 s • φ1 (t s)) := by
  refine ⟨fun s hs => (hφ (t s)).scomp s (ht.d1 s hs), fun s hs => ?_⟩
  have h := (ht.d2 s hs).smul ((hφ1 (t s)).scomp s (ht.d1 s hs))
  refine h.congr_deriv ?_
  rw [smul_smul, sq]
  rfl

theorem sin {t t1 t2 : ℝ → ℝ} (ht : Path2 I t t1 t2) : Path2 I (fun s : ℝ => Real.sin (t s)) (fun s : ℝ => t1 s * Real.cos (t s))
    (fun s : ℝ => t2 s * Real.cos (t s) - t1 s ^ 2 * Real.sin (t s)) := by
  refine (comp (φ := Real.sin) (φ1 := Real.cos) (φ2 := fun x : ℝ => -Real.sin x) Real.hasDerivAt_sin Real.hasDerivAt_cos ht).congr_deriv
    (fun s => rfl) fun s => ?_
  simp only [smul_eq_mul]
  ring

theorem cos {t t1 t2 : ℝ → ℝ} (ht : Path2 I t t1 t2) : Path2 I (fun s : ℝ => Real.cos (t s)) (fun s : ℝ => -(t1 s * Real.sin (t s)))
    (fun s : ℝ => -(t2 s * Real.sin (t s)) - t1 s ^ 2 * Real.cos (t s)) := by
  refine (comp (φ := Real.cos) (φ1 := fun x : ℝ => -Real.sin x) (φ2 := fun x : ℝ => -Real.cos x) Real.hasDerivAt_cos
    (fun x => (Real.hasDerivAt_sin x).neg) ht).congr_deriv (fun s => ?_) fun s => ?_
  · simp only [smul_eq_mul]
    ring
  · simp only [smul_eq_mul]
    ring

theorem _root_.E99Hoop.Sound.hasDerivAt_e (t : ℝ) : HasDerivAt e (J (e t)) t := by
  have h1 : ∀ x : ℝ, E99Hoop.e x = Real.cos x • E99Hoop.e 0 + Real.sin x • J (E99Hoop.e 0) := fun x => by
    apply ext2 <;> simp
  have h2 : J (E99Hoop.e t) = (-Real.sin t) • E99Hoop.e 0 + Real.cos t • J (E99Hoop.e 0) := by apply ext2 <;> simp
  rw [h2]
  exact (((Real.hasDerivAt_cos t).smul_const (E99Hoop.e 0)).add ((Real.hasDerivAt_sin t).smul_const (J (E99Hoop.e 0)))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall h1)

theorem _root_.E99Hoop.Sound.hasDerivAt_J_e (t : ℝ) : HasDerivAt (fun x : ℝ => J (e x)) (-e t) t := by
  have h1 : ∀ x : ℝ, J (E99Hoop.e x) = (-Real.sin x) • E99Hoop.e 0 + Real.cos x • J (E99Hoop.e 0) := fun x => by
    apply ext2 <;> simp
  have h2 : -E99Hoop.e t = (-Real.cos t) • E99Hoop.e 0 + (-Real.sin t) • J (E99Hoop.e 0) := by apply ext2 <;> simp
  rw [h2]
  exact (((Real.hasDerivAt_sin t).neg.smul_const (E99Hoop.e 0)).add
    ((Real.hasDerivAt_cos t).smul_const (J (E99Hoop.e 0)))).congr_of_eventuallyEq (Filter.Eventually.of_forall h1)

/-- The unit vector of a moving direction. -/
theorem e {t t1 t2 : ℝ → ℝ} (ht : Path2 I t t1 t2) : Path2 I (fun s : ℝ => E99Hoop.e (t s)) (fun s : ℝ => t1 s • J (E99Hoop.e (t s)))
    (fun s : ℝ => t2 s • J (E99Hoop.e (t s)) - (t1 s ^ 2) • E99Hoop.e (t s)) := by
  refine (comp (φ := E99Hoop.e) (φ1 := fun x : ℝ => J (E99Hoop.e x)) (φ2 := fun x : ℝ => -E99Hoop.e x) hasDerivAt_e hasDerivAt_J_e
    ht).congr_deriv (fun s => rfl) fun s => ?_
  rw [smul_neg]
  abel

/-- **The walk along a line.** -/
theorem le_interp {S S1 S2 : ℝ → ℝ} {a b M : ℝ} (hab : a < b) (hc : ContinuousOn S (Set.Icc a b)) (h : Path2 (Set.Ioo a b) S S1 S2)
    (hM : ∀ s ∈ Set.Ioo a b, -M ≤ S2 s) (x : ℝ) (h0 : a ≤ x) (h1 : x ≤ b) :
    S x ≤ ((b - x) * S a + (x - a) * S b) / (b - a) + M * ((x - a) * (b - x)) / 2 := by
  have hconv : ConvexOn ℝ (Set.Icc a b) fun s : ℝ => S s + M / 2 * s ^ 2 := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) (hc.add (by fun_prop)) (f' := fun s : ℝ => S1 s + M * s)
      (f'' := fun s : ℝ => S2 s + M) ?_ ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs ⊢
      refine ((h.d1 s hs).add (((hasDerivAt_id s).pow 2).const_mul (M / 2))).hasDerivWithinAt.congr_deriv ?_
      simp
      ring
    · intro s hs
      rw [interior_Icc] at hs ⊢
      refine ((h.d2 s hs).add ((hasDerivAt_id s).const_mul M)).hasDerivWithinAt.congr_deriv ?_
      simp
    · intro s hs
      rw [interior_Icc] at hs
      linarith [hM s hs]
  have hba : 0 < b - a := by linarith
  have h2 := hconv.2 (Set.left_mem_Icc.2 hab.le) (Set.right_mem_Icc.2 hab.le)
    (div_nonneg (by linarith : 0 ≤ b - x) hba.le) (div_nonneg (by linarith : 0 ≤ x - a) hba.le) (by field_simp; ring)
  have h3 : ((b - x) / (b - a)) • a + ((x - a) / (b - a)) • b = x := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [h3] at h2
  simp only [smul_eq_mul] at h2
  have h4 : (b - x) / (b - a) * (S a + M / 2 * a ^ 2) + (x - a) / (b - a) * (S b + M / 2 * b ^ 2) - M / 2 * x ^ 2 =
      ((b - x) * S a + (x - a) * S b) / (b - a) + M * ((x - a) * (b - x)) / 2 := by
    field_simp
    ring
  linarith

end Path2

end

end E99Hoop.Sound
