module

public import E99Hoop.Slim.S12.Statements
public import E99Hoop.Block.GeoSide
public import E99Hoop.Block.RimOtherNear
public import E99Hoop.Block.Vector
public import E99Hoop.Box.SideFits
public import E99Hoop.Interfaces.WEven
public import E99Hoop.Interfaces.WallFacts

@[expose] public section

/-!
# The rim over the class of the strips, (6.8), from `RimSlab`
-/

open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory

namespace E99Hoop.Slim.S12

noncomputable section

open Block Box Price

/-- **Lemma 2.3 (ii)**: if at all small `ρ` the slab under `x` is light and half filled by the class `j`, a lattice fits it, within `σ/(Rρ)` of the direction `D`. -/
theorem Ro2.lat {G : Set ℝ²} {R D : ℕ → ℝ} {Y : ℕ → Finset ℝ²} {o : ℕ → ℝ²} {tri : ℕ → Finset (Finset ℝ²)} {μ : Measure ℝ²} [IsFiniteMeasure μ]
    (h : Lim G R Y o tri μ) (K : Classes G R Y o μ) (j : K.ι) (hD : Limit.Near R (K.dir j) D) {x : ℝ²} {φ l a c σ ε : ℝ} (hl : 0 < l) (ha : 0 < a) (hac : 2 * a < c)
    (hσ : 0 < σ) (hε : 0 < ε) (hsm : ∀ ϑ : ℝ, 0 < ϑ → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), slab x φ ((l + a / 2) * ρ) ((-c - a / 2) * ρ) ((-a + a / 2) * ρ) ⊆ G ∧
      μ.real (slab x φ ((l + a / 2) * ρ) ((-c - a / 2) * ρ) ((-a + a / 2) * ρ)) < ϑ * ρ ∧
      volume.real (slab x φ (l * ρ) (-c * ρ) (-a * ρ) \ K.E j) ≤ l * (-a - -c) * ρ ^ 2) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ d : ℕ → ℝ, (∀ᶠ n in atTop, R n * ρ * tiltDist (d n) (D n) ≤ σ) ∧ FitsSlab R Y o σ ε d x φ l (-c) (-a) ρ := by
  obtain ⟨σa, hσa, C, hC, ε₁, hε₁, hstep⟩ := Co.step latticeUnique hl ha hac
  have lim0 : ∀ C : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ), s * C ≤ σ / 2 := fun C =>
    nhdsWithin_le_nhds (((continuous_mul_const C).tendsto' 0 0 (zero_mul C)).eventually_le_const (half_pos hσ))
  obtain ⟨σ₁, hs3, hσ₁, hs2⟩ := ((lim0 C).and (Ioc_mem_nhdsGT (lt_min hσ hσa))).exists
  obtain ⟨ϑ, hϑ, hfit⟩ := collarFits l (-c) (-a) (a / 2) hl (by linarith) (by positivity) σ₁ hσ₁ (min ε ε₁) (lt_min hε hε₁)
  obtain ⟨ρ₀, hρ₀, hsm⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hsm ϑ hϑ)
  have hQ : ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∃ d, FitsSlab R Y o σ₁ (min ε ε₁) d x φ l (-c) (-a) ρ ∧ Limit.Near R d D := fun ρ hρ h1 => by
    obtain ⟨g1, g2, g3⟩ := hsm ⟨hρ, h1⟩
    obtain ⟨d, hd, hn⟩ := hfit h K x φ ρ hρ g1 g2
    exact ⟨d, hd, (hn j g3).trans (h.top.eventually_ge_atTop 0) hD⟩
  have flip : ∀ {ρ : ℝ} {d : ℕ → ℝ}, 0 < ρ → FitsSlab R Y o σ₁ (min ε ε₁) d x φ l (-c) (-a) ρ → FitsSlab R Y o σ₁ ε₁ d x (φ + π) l a c ρ :=
    fun hρ q => by simpa only [neg_neg] using fitsSlab_flip.2 (q.weaken h.top hρ.le le_rfl (min_le_right _ _) le_rfl)
  obtain ⟨d₀, h0, K₀, hK₀⟩ := hQ ρ₀ hρ₀ le_rfl
  filter_upwards [Ioc_mem_nhdsGT hρ₀, lim0 K₀] with ρ ⟨hρ, hρ'⟩ h2
  obtain ⟨d, hd, hd'⟩ := Co.halving h.top (by positivity) (fun ρ hρ h1 => (hQ ρ hρ h1).imp fun d hd => hd.1)
    (fun ρ₁ ρ₂ d₁ d₂ g1 _ g3 g4 q1 q2 => hstep h.top h.sep hσ₁.le (hs2.trans (min_le_right _ _)) g1 g3 g4 (flip g1 q1) (flip (by linarith) q2)) h0 hK₀ hρ hρ'
  refine ⟨d, hd'.mono fun n hn => ?_, hd.weaken h.top hρ.le (hs2.trans (min_le_left _ _)) (min_le_left _ _) le_rfl⟩
  have h3 := mul_le_mul_of_nonneg_left hn hρ.le
  rw [mul_add, mul_div_cancel₀ _ hρ.ne'] at h3
  linarith

set_option maxHeartbeats 1000000 in
/-- **The rim over the class of the strips**, (6.8). The frame of the stretch, of length `(2 - 12η)ρ√D`, is that of the side `l` nearest to `x`, turned by 180°. -/
theorem rimOwn_of (h : RimSlab) : RimOwn := by
  obtain ⟨C, hC, η₁, hη₁, h⟩ := h
  refine ⟨4 + 5 / 2 * C, by positivity, min η₁ (1 / 100), by positivity, fun τ₀ hτ₀ η hη hη0 => ?_⟩
  have hη1 := hη0.trans (min_le_right _ _)
  obtain ⟨r, hr, R₁, h⟩ := h (-τ₀) (noCoincidence_neg hτ₀) η hη (hη0.trans (min_le_left _ _))
  refine ⟨r / 2, by positivity, fun S ι θ τ B x D W B₀ hι hx hD hθ hB hW1 hW => ge_of_tendsto hD ?_⟩
  have hs0 := Real.sqrt_pos.2 hη
  have hηs : η ≤ √η := Real.le_sqrt_of_sq_le (by nlinarith)
  have hK := Ge.K₁_nonneg S
  obtain ⟨x1, x2, -, -⟩ := hx.mem
  set X := pos 0 S.φ x
  have hlat := Ro2.lat B.lim B.K B.p (D := fun n => S.β n - τ n) (B.near.trans (.of_forall fun n => (Ge.R_pos S n).le) ⟨B₀, .of_forall fun n => by
    have := hB n
    rwa [tiltDist, show τ n - (S.β n - θ n) = θ n - (S.β n - τ n) by ring] at this⟩) two_pos hη (c := 5 * η) (by linarith) hη (mul_pos hη hs0)
    fun ϑ hϑ => Ro.collar_small hx two_pos hη (by linarith) hϑ
  have sm : ∀ u : ℝ, 0 < u → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < u := fun u hu => nhdsWithin_le_nhds (eventually_lt_nhds hu)
  filter_upwards [hlat, Ro.ball_sub hx, self_mem_nhdsWithin, sm 1 one_pos, sm (X / 4) (by linarith), sm ((S.lam - X) / 4) (by linarith),
    sm (η / (2 * (Ge.K₁ S + 1))) (by positivity)] with ρ ⟨d, h1, h2⟩ h3 (hρ : 0 < ρ) r1 r2 r3 r4
  rw [lt_div_iff₀ (by positivity)] at r4
  obtain ⟨n, e1, ⟨oL, e2⟩, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := (h1.and (h2.and ((Ro.exIn_lt B hρ.le (mul_pos hs0 hρ) h3 (.of_forall fun n => subset_rfl)).and
    (hW.and ((Ge.near S S.lam_pos (κ := η * ρ / 100) (by positivity)).and ((Ge.ev_N S hρ).and ((Ge.turn_in S).and
    ((Ge.under_hull S (M := S.lam + 2) (by linarith) (half_pos hρ)).and ((Ge.ev_R S (1000 / (η * ρ))).and ((Ge.ev_R S (R₁ / (η * ρ))).and
    (Ge.ev_R S (B₀ / (r / 2))))))))))))).exists
  have hR := Ge.R_pos S n
  set R := S.R n
  set H := S.H n
  rw [div_le_iff₀ (by positivity)] at e9 e10 e11
  obtain ⟨Y, hY⟩ : ∃ Y, Y = R * ρ := ⟨_, rfl⟩
  have y1 : 1000 ≤ η * Y := by subst hY; linarith
  have y2 : η * Y ≤ 1 / 100 * Y := mul_le_mul_of_nonneg_right hη1 (by subst hY; positivity)
  have y3 : Y ≤ R := by subst hY; exact mul_le_of_le_one_right hR.le r1.le
  have x3 : 4 * Y ≤ R * X := by subst hY; linarith [mul_lt_mul_of_pos_left r2 hR]
  have x4 : R * X + 4 * Y ≤ S.lam * R := by subst hY; linarith [mul_lt_mul_of_pos_left r3 hR]
  have x5 : S.lam * R - Y ≤ S.N n := by subst hY; linarith [(abs_le.1 e6).1]
  obtain ⟨m, m1, m2⟩ : ∃ m : ℕ, (m : ℝ) ≤ R * X ∧ R * X < m + 1 := ⟨_, Nat.floor_le (by linarith), Nat.lt_floor_add_one _⟩
  obtain ⟨s, s1, s2⟩ : ∃ s : ℕ, Y + 20 ≤ s ∧ (s : ℝ) < Y + 20 + 1 := ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by linarith)⟩
  have ms : s < m := by exact_mod_cast (by linarith : (s : ℝ) < m)
  have msN : m + s ≤ S.N n := by exact_mod_cast (by linarith : (m : ℝ) + s ≤ S.N n)
  obtain ⟨l, hl⟩ : ∃ l : ℤ, l = S.a n + S.N n - m := ⟨_, rfl⟩
  have hl' : (S.a n + S.N n : ℝ) - l = m := by rw [hl]; push_cast; ring
  obtain ⟨n1, -, n3⟩ := e5 l (by rw [abs_sub_comm, hl', Nat.abs_cast]; linarith)
  rw [hl', show η * ρ / 100 * R = η * Y / 100 by rw [hY]; ring] at n3
  obtain ⟨n3, n4⟩ := Ge.coords n3
  obtain ⟨φ', hφ'⟩ : ∃ φ', φ' = H.α l - π := ⟨_, rfl⟩
  have f1 : e φ' = -e (H.α l) := by rw [← neg_eq_iff_eq_neg, ← e_add_pi, hφ', sub_add_cancel]
  have f2 : φ' + π / 2 = H.α l - π / 2 := by rw [hφ']; ring
  set z₀ := H.c l
  have row : ∀ j : ℤ, -s ≤ j → j ≤ s → |pos z₀ φ' (H.c (l - j)) - j| ≤ η ∧ |lvl z₀ φ' (H.c (l - j))| ≤ η := fun j j1 j2 => by
    have k1 := Ge.chain_abs (f := H.c) (u := e (H.α l)) (p := l) (q := l - j) fun i hi => by
      rw [H.c_step]
      exact (dist_e_le _ _).trans (e7 i l (by omega) (by omega) (by omega) (by omega))
    rw [Int.cast_sub, sub_sub_cancel_left, neg_smul, ← smul_neg, ← f1, abs_neg] at k1
    refine Ge.coords (k1.trans ?_)
    have k2 : |(j : ℝ)| ≤ s := abs_le.2 ⟨by exact_mod_cast j1, by exact_mod_cast j2⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ hR]
    refine (mul_le_mul_of_nonneg_left (k2.trans (by linarith : _ ≤ 2 * Y)) hK).trans ?_
    subst hY
    linarith [mul_lt_mul_of_pos_right r4 hR, mul_pos hR hρ]
  have sh : ∀ b z, pos (S.o n + R • x) b z = pos (S.o n) b z - R * pos 0 b x := fun b z => by
    rw [pos, pos, pos, sub_zero, ← real_inner_smul_left, ← inner_sub_left, sub_sub]
  have L : ∀ z, lvl (S.o n + R • x) S.φ z = lvl (S.o n) S.φ z := fun z =>
    (sh _ z).trans (by rw [show pos 0 (S.φ + π / 2) x = 0 from hx.rim, mul_zero, sub_zero]; rfl)
  have FR : ∀ {l a c}, l ≤ 2 * Y → -(2 * Y) ≤ a → c ≤ 2 * Y →
      slab z₀ φ' l a c ⊆ slab (S.o n + R • x) S.φ (l + η * Y / 2) (a - η * Y / 2) (c + η * Y / 2) := fun hl ha hc z hz => by
    obtain ⟨z1, z2, z3⟩ := mem_slab.1 hz
    have k := mem_ball_of_slab hz ha hc (by linarith : _ ≤ 4 * Y)
    have fr : ∀ a b, ‖e a - e b‖ ≤ η * ρ / 100 → |pos z₀ a z - (pos (S.o n) b z - pos (S.o n) b z₀)| ≤ η * Y / 25 := fun a b h => by
      rw [Ge.pos_sub, pos, ← inner_sub_right]
      refine ((abs_real_inner_le_norm _ _).trans (mul_le_mul (mem_closedBall_iff_norm.1 k) h (norm_nonneg _) (by linarith))).trans ?_
      linarith [mul_le_mul_of_nonneg_left r1.le (by linarith : 0 ≤ η * Y)]
    have k1 := abs_le.1 (fr φ' S.φ (by rwa [f1, ← neg_add', norm_neg]))
    have k2 : |lvl z₀ φ' z - (lvl (S.o n) S.φ z - lvl (S.o n) S.φ z₀)| ≤ _ := fr (φ' + π / 2) (S.φ + π / 2) (by rwa [f2, Ge.norm_e_half])
    rw [mem_slab, L, sh, abs_le]
    rw [abs_le] at z1 k2 n3 n4
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨u, k, u1, u2⟩ := exists_offset (τ n) τ₀
  have hang : tiltDist (d n - φ') (-(τ₀ + u)) ≤ tiltDist (d n) (S.β n - τ n) + tiltDist (H.α l) (S.β n) := by
    rw [← tiltDist_add_int _ _ (k - 3), tiltDist, show d n - φ' + ((k - 3 : ℤ) : ℝ) * (π / 3) - -(τ₀ + u) = (d n - (S.β n - τ n)) - (H.α l - S.β n) by
      rw [u1, hφ']; push_cast; ring, AddCircle.coe_sub]
    exact norm_sub_le _ _
  have fit := e2.mono (m' := η * √η * Y ^ 2) ((FR (l := (2 - 12 * η) * Y / 2 + 10) (a := 9 - 4 * (η * Y)) (c := -(2 * (η * Y) + 1)) (by linarith) (by linarith)
    (by linarith)).trans (slab_mono (by subst hY; linarith) (by subst hY; linarith) (by subst hY; linarith))) le_rfl (by rw [hY])
  have key := h (S.A n) H.tri z₀ φ' ((2 - 12 * η) * Y) (η * Y) _ (d n) (-(τ₀ + u)) 0 oL H.hoop.sep H.del H.adm (by subst hY; linarith) (by linarith)
    (by positivity) (fun z hz _ => ?_) (fun z hz => ?_) fit (fun j hj => ?_) ?_ ?_
  rotate_left
  · rw [lvl, f2]
    linarith [H.side_normal l (left_mem_segment ℝ _ _) hz]
  · obtain ⟨z1, z2, z3⟩ := mem_slab.1 hz
    obtain ⟨u1, u2⟩ := row (-s) le_rfl (by omega)
    obtain ⟨w1, w2⟩ := row s (by omega) le_rfl
    push_cast at u1 w1
    obtain ⟨y, y4, y5⟩ : ∃ y, pos z₀ φ' y = pos z₀ φ' z ∧ lvl z₀ φ' y = -Y := ⟨_, pos_pt _ _ _ _, lvl_pt _ _ _ _⟩
    have g := mem_slab.1 (FR (by linarith) (by linarith) (by linarith) (mem_slab.2 ⟨y4 ▸ z1, y5.ge, y5.le⟩))
    rw [L, sh, abs_le] at g
    obtain ⟨⟨g1, g2⟩, g3, g4⟩ := g
    rw [abs_le] at z1 u1 u2 w1 w2
    have hc := convex_convexHull ℝ (S.A n : Set ℝ²)
    obtain ⟨t, t0, t1, hs, hsx⟩ := Rim.exists_at_pos (z₀ := z₀) (φ := φ') (x := pos z₀ φ' z) hc (H.c_mem_hull (l - -s)) (H.c_mem_hull (l - s))
      (by linarith) (by linarith)
    refine Rim.mem_of_between hc (e8 y (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith) (by subst hY; linarith)) hs y4 hsx (by linarith)
      (z3.trans ?_)
    rw [Rim.lvl_comb]
    linarith [mul_le_mul_of_nonneg_left u2.1 (sub_nonneg.2 t1), mul_le_mul_of_nonneg_left w2.1 t0]
  · rw [add_zero] at hj ⊢
    have hj' := abs_le.1 (hj.trans (by linarith : _ ≤ (s : ℝ)))
    obtain ⟨k1, k2⟩ := row j (by exact_mod_cast hj'.1) (by exact_mod_cast hj'.2)
    exact ⟨_, H.c_mem _, H.c_frontier _, k1, (abs_le.1 k2).1⟩
  · rw [show -(τ₀ + u) - -τ₀ = -u by ring, abs_neg, ← u2]
    linarith [tiltDist_triangle (τ n) (S.β n - θ n) τ₀, hθ n, le_of_mul_le_mul_left ((hB n).trans e11) hR]
  · have k2 := (tiltDist_le_abs (H.α l) (S.β n)).trans (e7 l (S.i n) (by omega) (by omega) (S.lo n) (S.hi n))
    rw [le_div_iff₀ hR] at k2
    rw [le_div_iff₀ (by linarith)]
    refine (mul_le_mul hang (by linarith : _ ≤ 2 * Y) (by linarith) (add_nonneg (tiltDist_nonneg _ _) (tiltDist_nonneg _ _))).trans ?_
    subst hY
    linarith [mul_le_mul_of_nonneg_right k2 hρ.le]
  replace key := key.trans (add_le_add (Rim.exIn_mono' (V := disk R (S.o n) x ρ) H.del H.adm fun z _ hz => mem_ball_of_slab (k := 4 * (η * Y) + 1 + η * Y / 2)
    (FR (by linarith) (by linarith) (by linarith) hz) (by linarith) (by linarith) (by subst hY; linarith)) le_rfl)
  rw [eRim_neg, ← eRim_periodic.int_mul k, ← u1, show η * √η * Y ^ 2 / (η * Y) = √η * Y by field_simp] at key
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ hR
  have q1 := mul_le_mul_of_nonneg_right hηs (by linarith : 0 ≤ Y)
  have q2 := mul_le_mul_of_nonneg_right e4 (by linarith : 0 ≤ (2 - 12 * η) * Y)
  have q3 := mul_le_mul_of_nonneg_right hW1 (by linarith : 0 ≤ η * Y)
  have q4 : C * (√η * ((2 - 12 * η) * Y) + √η * Y + η * Y + 1) ≤ C * (5 * (√η * Y)) :=
    mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hs0.le (by linarith : 0 ≤ η * Y)]) hC
  change exIn H.tri _ < _ at e3
  subst hY
  linarith

end

end E99Hoop.Slim.S12
